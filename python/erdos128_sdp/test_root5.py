"""Independent checks for the additional order-nine roots."""
from fractions import Fraction as F
from itertools import permutations, product
from math import comb
import unittest

import numpy as np

from .band import Band
from .certificate import read
from .colored_flags import pairs
from .nine import Nine
from .odd_flags import adjacency, odd_blocks
from .route_b_root5 import project
from .route_b_root5_replay import OUT, one_kernel, upper


def bipartite_counts(b):
    """Fix the first sampled vertex on side zero, then sample iid bits."""
    r, g, _ = b.root
    k = (9-r)//2
    v = np.zeros(b.dim, np.int64)
    for rest in product((0, 1), repeat=r+k-1):
        color = (0, *rest)
        if sum((color[i]^color[j]) << t for t, (i, j) in enumerate(pairs(r))) != g:
            continue
        def key(free):
            z = 0
            for i in free:
                z = (z << r) + sum((color[i]^color[j]) << j for j in range(r))
            for i, j in pairs(k):
                z = 2*z + (color[free[i]]^color[free[j]])
            return z
        z = min(key(p) for p in permutations(range(r, r+k)))
        v[list(b.keys).index(z)] += 1
    return v


class TestExtraFlags(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.h = Nine()
        cls.blocks = list(odd_blocks(cls.h))

    def test_collisions(self):
        # K2 with replacement. Of 256 bit strings starting at zero,
        # C(9,i) give K_{i,9-i}, 0 <= i <= 4.
        a = adjacency(self.h)
        expected = a[0, :, None, :] ^ a[0, None, :, :]
        weights = np.zeros(self.h.size, np.int64)
        for i in np.flatnonzero((a == expected).all(axis=(0, 1))):
            k = int(a[0, :, i].sum())
            weights[i] = comb(9, min(k, 9-k))
        self.assertEqual(sum(weights), 256)
        self.assertEqual(len(self.blocks), 18)
        for b in self.blocks:
            v = bipartite_counts(b)
            observed = (b.counts @ weights).reshape(b.dim, b.dim)
            np.testing.assert_array_equal(observed, self.h.denom*np.outer(v, v))
            if b.root[0] == 1:
                self.assertEqual(b.dim, 35)
                k = one_kernel(b, F(1, 2))
                np.testing.assert_array_equal(observed @ k, 0)

    def test_projection(self):
        rng = np.random.default_rng(128)
        x = rng.normal(size=self.h.size)
        for b in self.blocks:
            v = rng.integers(-4, 5, (5, b.dim))
            sub = project(b, v)
            w = v / np.sqrt((v*v).sum(axis=1))[:, None]
            actual = (sub.counts @ x).reshape(5, 5)
            expected = w @ (b.counts @ x).reshape(b.dim, b.dim) @ w.T
            np.testing.assert_allclose(actual, expected, rtol=1.e-10, atol=1.e-8)

    def test_integer_lift(self):
        h = Band(nine=self.h)
        h.base = len(h.pool)
        h.pool.extend((1, b) for b in self.blocks)
        d = read(OUT / "smallfixed_upper.json.gz")
        checked = upper(h, d)
        self.assertEqual(checked, d["checked"])
        self.assertLess(F(checked["bound"]), F(1, 43))
        # Leave the claimed bound and the projected factors intact. A
        # corrupted lift must fail the actual column test, even past int64.
        d["basis"][0][1][0][0] += 10**20
        with self.assertRaisesRegex(ValueError, "failed strict negativity"):
            upper(h, d)


if __name__ == "__main__":
    unittest.main()
