"""Order-nine odd roots. Exact histograms in the raw (unsplit) flag bases."""
from functools import cache
from itertools import combinations, permutations
from math import factorial

import numpy as np
import scipy.sparse as sp

from .certificate import require
from .colored_flags import Block, graphs, orders, pairs, relabel, tally
from .root5 import five_blocks


def adjacency(nine=None):
    """Recover labelled representatives directly from Nine's pointed codes."""
    n = 8 if nine is None else 9
    masks = np.asarray(graphs(8), np.int32)
    if nine is not None:
        marked = np.asarray(nine.reps, np.int32)
        masks = masks[marked // 256]
    a = np.zeros((n, n, len(masks)), np.int32)
    for i, (u, v) in enumerate(pairs(8)):
        a[u, v] = a[v, u] = (masks >> i) & 1
    if nine is not None:
        for i in range(8):
            a[i, 8] = a[8, i] = (marked >> i) & 1
    return a


@cache
def flag_map(r, k):
    """Canonicalize a labelled flag by permuting the k free vertices only.

    The key has r-bit neighbourhoods (earliest first) then the internal
    edges in lexicographic pair order, exactly as in Layer.flag_keys.
    """
    bits = len(pairs(k))
    codes = np.arange(1 << (r*k + bits), dtype=np.int32)
    pat, edges = unpack(codes, r, k)
    def pack(order):
        z = 0
        for j in order:
            z = (z << r) + pat[j]
        for i, j in pairs(len(order)):
            z = 2*z + edges[order[i], order[j]]
        return z
    return np.minimum.reduce([pack(p) for p in orders(k)])


def unpack(keys, r, k):
    bits = len(pairs(k))
    pat = [(keys >> (bits + r*(k-1-i))) % (1 << r) for i in range(k)]
    edges = {}
    for t, (i, j) in enumerate(pairs(k)):
        edges[i, j] = edges[j, i] = (keys >> (bits-1-t)) & 1
    return pat, edges


def histograms(adj, r, k):
    """Ordered roots, unordered halves, restoring k! (n-r-k)! multiplicity."""
    n, _, cols = adj.shape
    groups = {g: ([], [], []) for g in graphs(r)}
    for root in permutations(range(n), r):
        mask = sum((adj[root[i], root[j]] << t for t, (i, j) in enumerate(pairs(r))),
                   start=np.zeros(cols, np.int32))
        rest = sorted(set(range(n)) - set(root))
        left = np.array(list(combinations(rest, k)))
        right = np.array([sorted(set(rest)-set(row)) for row in left])
        def codes(rows):
            z = 0
            for v in rows.T:
                z = (z << r) + sum(adj[u, v] << t for t, u in enumerate(root))
            for i, j in pairs(rows.shape[1]):
                z = 2*z + adj[rows[:, i], rows[:, j]]
            return flag_map(r, rows.shape[1])[z]
        x = codes(left)
        y = x[::-1] if k*2 == n-r else codes(right)
        for g, (u, v, js) in groups.items():
            j = np.flatnonzero(mask == g).astype(np.int32)
            u.append(x[:, j].ravel())
            v.append(y[:, j].ravel())
            js.append(np.tile(j, len(left)))
    for g, parts in groups.items():
        x, y, j = map(np.concatenate, parts)
        a, i = np.unique(x, return_inverse=True)
        b, l = np.unique(y, return_inverse=True)
        m = tally(i*len(b)+l, j, (len(a)*len(b), cols))
        m.data *= factorial(k)*factorial(n-r-k)
        yield g, a, b, m


def drop_one(keys, r, k, short):
    """Count every deletion on the second flag, including equal images."""
    pat, edges = unpack(keys, r, k)
    rows = []
    for order in combinations(range(k), k-1):
        z = 0
        for i in order:
            z = (z << r) + pat[i]
        for i, j in combinations(order, 2):
            z = 2*z + edges[i, j]
        codes = flag_map(r, k-1)[z]
        idx = np.searchsorted(short, codes)
        require(np.array_equal(short[idx], codes), "missing shortened flag")
        rows.append(idx)
    return tally(np.concatenate(rows), np.tile(np.arange(len(keys)), k), (len(short), len(keys)))


def small_roots(nine, r):
    require(r in (1, 3), "expected one or three roots")
    k = (9-r)//2
    upper = histograms(adjacency(nine), r, k)
    lower = histograms(adjacency(), r, k)
    for (g, a, b, m), (h, c, short, small) in zip(upper, lower, strict=True):
        require(g == h and np.array_equal(a, b) and np.array_equal(a, c), "flag labels")
        d = len(a)
        require(r != 1 or d == 35, "one-root dimension")
        require(not (m - m[np.arange(d*d).reshape(d, d).T.ravel()]).nnz, "asymmetry")
        drop = sp.kron(sp.eye(d, dtype=np.int64), drop_one(a, r, k, short), format="csr")
        require(not (drop @ m - k*(small @ nine.proj)).nnz, "order-eight projection")
        yield Block((r, g, (0,)*r), d, a, m)


def odd_blocks(nine, roots=(1, 3, 5)):
    for r in roots:
        total = np.zeros(nine.size, np.int64)
        for b in five_blocks(nine) if r == 5 else small_roots(nine, r):
            orbit = len(np.unique(relabel(r, b.root[1])))
            total += orbit*np.asarray(b.counts.sum(axis=0)).ravel()
            yield b
        require((total == nine.denom).all(), "wrong root mass")
