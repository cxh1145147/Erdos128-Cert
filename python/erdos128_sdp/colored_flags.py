"""With-replacement flag products. Columns are *unlabelled* probabilities.

A labelled sample is an ordering of the positions of an unlabelled pullback,
including when some sampled vertices coincide. Averaging all n! permutations
therefore introduces no injectivity correction. Colour names are fixed.
"""
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import combinations, permutations, product
from math import factorial

import numpy as np
import scipy.sparse as sp


@cache
def pairs(n):
    return tuple(combinations(range(n), 2))


@cache
def orders(n):
    return np.array(list(permutations(range(n))), dtype=np.int32)


def relabel(n, g):
    """All images of edge mask g, in orders(n) order."""
    adj = np.zeros((n, n), np.int32)
    for i, (x, y) in enumerate(pairs(n)):
        adj[x, y] = adj[y, x] = (g >> i) & 1
    p = orders(n)
    out = np.zeros(len(p), np.int32)
    for i, (x, y) in enumerate(pairs(n)):
        out |= adj[p[:, x], p[:, y]] << i
    return out


@cache
def graphs(n):
    """Extend the last vertex by each independent neighbourhood, then quotient."""
    if n == 0:
        return (0,)
    result = set()
    seen = set()
    for h in graphs(n-1):
        edges = [(x, y) for i, (x, y) in enumerate(pairs(n-1)) if h >> i & 1]
        g = sum(1 << pairs(n).index(e) for e in edges)
        for s in range(1 << (n-1)):
            if any((s >> x) & (s >> y) & 1 for x, y in edges):
                continue
            m = g + sum(1 << pairs(n).index((j, n-1)) for j in range(n-1) if s >> j & 1)
            if m not in seen:
                orbit = relabel(n, m)
                result.add(int(orbit.min()))
                seen.update(orbit.tolist())
    return tuple(sorted(result))


@cache
def representatives(q, n):
    """Break colour ties only under automorphisms of the canonical graph."""
    out = []
    for g in graphs(n):
        if q == 1:
            out.append((g, (0,) * n))
            continue
        aut = orders(n)[relabel(n, g) == g]
        seen = set()
        for c in product(range(q), repeat=n):
            if c in seen:
                continue
            out.append((g, c))
            seen.update(map(tuple, np.array(c, dtype=np.int8)[aut].tolist()))
    return tuple(out)


@dataclass
class Block:
    root: tuple
    dim: int
    keys: np.ndarray
    # Row i*dim+j, denominator n!, symmetric with BOTH entries present.
    counts: sp.csr_matrix


def tally(row, column, shape, weights=None):
    if weights is None:
        weights = np.ones(len(row), dtype=np.int64)
    mat = sp.coo_matrix((np.asarray(weights, dtype=np.int64), (row, column)), shape=shape).tocsr()
    mat.eliminate_zeros()
    mat.sort_indices()
    return mat


class Layer:
    def __init__(self, q, n):
        self.q, self.n = q, n
        self.reps = representatives(q, n)
        self.size, self.denom = len(self.reps), factorial(n)
        self.host = np.repeat(np.arange(self.size, dtype=np.int32), self.denom)
        images = {g: relabel(n, g) for g in graphs(n)}
        self.mask = np.stack([images[g] for g, _ in self.reps]).ravel()
        self.colors = np.array([c for _, c in self.reps], dtype=np.int8)[:, orders(n)].reshape(-1, n).T.copy()
        self.edge = {(x, y): ((self.mask >> i) & 1).astype(np.int8)
                     for i, (x, y) in enumerate(pairs(n))}
        self.edge.update({(y, x): a for (x, y), a in self.edge.items()})

    def code(self, vertices, mapping=None, idx=slice(None)):
        q = self.q if mapping is None else max(mapping) + 1
        key = np.zeros_like(self.mask[idx])
        if q > 1:
            for x in vertices:
                c = self.colors[x, idx]
                if mapping is not None:
                    c = np.asarray(mapping, np.int32)[c]
                key = q * key + c
        for x, y in combinations(vertices, 2):
            key = 2 * key + self.edge[x, y][idx]
        return key

    def projection(self, q, n, mapping=None):
        """Push forward to a smaller sample, with denominator self.denom."""
        if mapping is None:
            mapping = (0,) * self.q if q == 1 else tuple(range(self.q))
        if len(mapping) != self.q or set(mapping) != set(range(q)) or n > self.n:
            raise ValueError("Invalid marginal")
        lut = lookup(q, n)
        ids = lut[self.code(range(n), mapping)]
        assert ids.min() >= 0
        return tally(ids, self.host, (len(representatives(q, n)), self.size))

    def roots(self, r, g, colors):
        keep = np.ones(len(self.host), dtype=bool)
        if colors is not None and self.q > 1:
            for i, c in enumerate(colors):
                keep &= self.colors[i] == c
        for i, pair in enumerate(pairs(r)):
            keep &= self.edge[pair] == ((g >> i) & 1)
        return np.flatnonzero(keep)

    def pattern(self, r, v, idx, colored=True):
        out = self.colors[v, idx].astype(np.int32) << r if colored else np.zeros(len(idx), np.int32)
        for i in range(r):
            out |= self.edge[i, v][idx].astype(np.int32) << i
        return out

    def flag_keys(self, r, extra, idx):
        # Roots fixed pointwise. Permute only the free vertices.
        def key(vs):
            k = np.zeros(len(idx), np.int32)
            for x in vs:
                k = k * (self.q << r) + self.pattern(r, x, idx)
            for x, y in combinations(vs, 2):
                k = 2 * k + self.edge[x, y][idx]
            return k
        return np.minimum.reduce([key(vs) for vs in permutations(extra)])

    def blocks(self):
        n = self.n
        for r in range(n % 2, n, 2):
            h = (n + r) // 2
            for g, colors in representatives(self.q, r):
                idx = self.roots(r, g, colors)
                u = self.flag_keys(r, range(r, h), idx)
                v = self.flag_keys(r, range(h, n), idx)
                keys, i = np.unique(u, return_inverse=True)
                j = np.searchsorted(keys, v)
                d = len(keys)
                mat = tally(d*i + j, self.host[idx], (d*d, self.size))
                assert (mat != mat[np.arange(d*d).reshape(d, d).T.ravel()]).nnz == 0
                yield Block((r, g, colors), d, keys, mat)


@cache
def lookup(q, n):
    layer = Layer(q, n)
    lut = np.full((1 << len(pairs(n))) * q**n, -1, np.int32)
    codes = layer.code(range(n))
    lut[codes] = layer.host
    assert np.array_equal(lut[codes], layer.host)
    return lut


SPECS = {(1, 6): (38, 10, 604), (2, 5): (212, 18, 1648),
         (3, 5): (1251, 49, 10236), (2, 6): (1031, 63, 18998),
         (1, 7): (107, 18, 4481)}
JOINT = ((3, 5), (2, 6), (1, 7))


def checked_blocks(layer):
    blocks = list(layer.blocks())
    dims = Counter(b.dim for b in blocks)
    total = sum(d*(d+1)//2 * count for d, count in dims.items())
    actual = (layer.size, len(blocks), total)
    if actual != SPECS[layer.q, layer.n]:
        raise ArithmeticError((layer.q, layer.n, actual))
    return blocks


def marginals(a, b, u):
    """Integer equations in local coordinates. The common (1,5) follows by composition."""
    ab = a.projection(2, 5, (0, 1, 1))
    bb = b.projection(2, 5)
    bu = b.projection(1, 6)
    uu = u.projection(1, 6)
    for m, layer in ((ab, a), (bb, b), (bu, b), (uu, u)):
        assert np.all(m.sum(axis=0) == layer.denom)
    return ((ab * (b.denom // a.denom), -bb), (bu * (u.denom // b.denom), -uu))


if __name__ == "__main__":
    for spec in SPECS:
        layer = Layer(*spec)
        blocks = checked_blocks(layer)
        print(spec, SPECS[spec], sorted(Counter(b.dim for b in blocks).items()))
    print([m[0].shape[0] for m in marginals(*(Layer(*s) for s in JOINT))])
