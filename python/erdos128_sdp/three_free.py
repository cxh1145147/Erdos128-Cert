"""Six conditioned positions and three free draws in the Nine atlas.

Let I,J be disjoint independent sets, D their complement, h=1/2-|I|.
If beta >= T > 0, neither independent set has mass >= 1/2. Fill I by
a fraction h/|D| of D and bound the edges inside D by weighted Mantel.
Then 16 T |D| <= 16 h e(I,D) + 4 h^2 |D| (ordered I-to-D edges).
"""
from fractions import Fraction as F
from itertools import combinations

import numpy as np

from .certificate import require
from .nine import graphs, orders, pairs, relabel
from .primal import product


def extensions():
    """Index a labelled six-root extended by a seventh pattern."""
    masks = {}
    for g in graphs(7):
        for j, u in enumerate(relabel(7, g)):
            masks[int(u)] = (g, j)
    return masks


def tensors(h, nums):
    """Third pattern z joins the root, x and y retain their mutual edge."""
    decoder = extensions()
    v = np.asarray(nums[410:], object)
    eight = np.asarray(nums[:410], object)
    cache = {g: (keys, product(m, v), product(e, v))
             for (_, g), (keys, m, e) in h.nine.data.items()}
    for g in graphs(6):
        keys, m, e = h.data[6, g]
        n = len(keys)
        base = sum(1 << pairs(7).index(pair) for i, pair in enumerate(pairs(6)) if (g >> i) & 1)
        m3 = np.zeros((n, n, n), object)
        e3 = np.zeros_like(m3)
        for z, pat in enumerate(keys):
            mask = base + sum(int((pat >> j) & 1) << pairs(7).index((j, 6)) for j in range(6))
            root, j = decoder[mask]
            lab, mass, edge = cache[root]
            perm = orders(7)[j]
            kept = sum(((lab >> perm[t]) & 1) << t for t in range(6))
            i = np.searchsorted(keys, kept)
            require(np.array_equal(keys[i], kept), "seven-to-six relabelling")
            rows = np.add.outer(n*i, i).ravel()
            np.add.at(m3[z].ravel(), rows, mass)
            np.add.at(e3[z].ravel(), rows, edge)
        for table, lower in ((m3, m), (e3, e)):
            require(np.array_equal(table.sum(axis=0).ravel(), 9*product(lower, eight)),
                    "three-free marginal")
        require(np.array_equal(m3, m3.transpose(1, 2, 0)), "three-free symmetry")
        yield keys, m3, e3


def completions(h, nums):
    """I is a neighbourhood or a two-of-three majority. J is another minus I."""
    floor, count = None, 0
    for keys, mass, edge in tensors(h, nums):
        bits = [(keys >> i) & 1 for i in range(6)]
        masks = bits + [(sum(triple) >= 2).astype(int) for triple in combinations(bits, 3)]
        masks = np.unique(masks, axis=0)
        marg = mass.sum(axis=(1, 2))
        for x in masks:
            if not x.any():
                continue
            rest = np.unique(np.vstack([1-x, (1-x)*(1-masks)]), axis=0)
            # Contract the three slots in (z,x,y) order. All entries are
            # Python integers, including in these matrix products.
            u = (1-2*x).astype(object)
            a = 8*(u @ (edge @ x.astype(object))) + (u @ (mass @ u))
            for p, q in zip(rest @ a, 16*(rest @ marg)):
                require(q > 0, "empty remainder")
                ratio = F(p, q)
                floor = ratio if floor is None else min(floor, ratio)
                count += 1
    return dict(count=count, min_ratio=str(floor))
