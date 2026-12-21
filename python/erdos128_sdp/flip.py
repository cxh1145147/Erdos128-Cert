"""Separation of §7.3 for fixed ordered root events. Complements identified."""
from functools import cache

import numpy as np
import scipy.sparse as sp

from .colored_flags import representatives, tally
from .linear import Family, compact


@cache
def cut_table(d):
    i, j = np.triu_indices(d, 1)
    masks = np.arange(1, 1 << (d-1), dtype=np.int32)
    return (((masks[:, None] >> i) ^ (masks[:, None] >> j)) & 1).astype(np.int8)


class Flips:
    def __init__(self, layer, maxroots=3):
        assert layer.q == 2
        self.oracles = []
        self.size = layer.size
        for r in range(1, maxroots+1):
            for g, colors in representatives(2, r):
                ix = layer.roots(r, g, colors)
                x = layer.pattern(r, r, ix)
                y = layer.pattern(r, r+1, ix)
                labels, i = np.unique(x, return_inverse=True)
                d = len(labels)
                j = np.searchsorted(labels, y)
                keep = (i < j) & (layer.edge[r, r+1][ix] > 0)
                a = np.where((x >> r) == (y >> r), -1, 1)
                lut = np.zeros((d, d), np.int32)
                lut[np.triu_indices(d, 1)] = np.arange(d*(d-1)//2)
                m = tally(lut[i[keep], j[keep]], layer.host[ix[keep]],
                          (d*(d-1)//2, layer.size), a[keep])
                self.oracles.append((r, d, m))

    def count(self):
        return sum((1 << (d-1))-1 for _, d, _ in self.oracles)

    def seed(self):
        """Single-root flips and recolourings determined by adjacency alone."""
        cuts = []
        for k, (r, d, _) in enumerate(self.oracles):
            if r == 1:
                cuts.extend((k, m) for m in range(1, 1 << (d-1)))
            else:
                a = (1 << (d//2))-1
                cuts.extend((k, (a ^ m) | (m << (d//2))) for m in range(1, 1 << (d//2-1)))
        # Warm start from separation on the hard slices. These are just mask
        # IDs, interpreted by rows() from the actual ordered-root histograms.
        active = {
            3: [66], 9: [28686,12300,20490,4104],
            10: [21546,21538,21514,20490,17442,21506],
            12: [112,624,80,96,592,608,236,346],
            13: [112,624,80,96,592,608,116,114,628,626],
            14: [280], 15: [1533],
            16: [1022,1014,1006,990,998,982,766,894,758,886],
            18: [136,260,292,168,92,84,88,80], 19: [292,260,124,170,294],
            20: [170,294], 22: [260,124,325,201], 23: [201,325],
        }
        cuts.extend((k,m) for k,v in active.items() for m in v)
        return cuts

    def separate(self, p, tol=1e-9, limit=10):
        found = []
        worst = 0.
        for k, (_, d, m) in enumerate(self.oracles):
            cost = cut_table(d) @ (m @ p)
            worst = min(worst, cost.min())
            ids = np.flatnonzero(cost < -tol)
            for j in ids[np.argsort(cost[ids])[:limit]]:
                found.append((k, int(j)+1))
        return found, worst

    def rows(self, choices):
        rows = []
        for k, mask in choices:
            if not 0 <= k < len(self.oracles):
                raise ValueError("Invalid root type")
            r, d, m = self.oracles[k]
            if not 0 < mask < (1 << (d-1)):
                raise ValueError("Invalid flip mask")
            rows.append(sp.csr_matrix(cut_table(d)[mask-1].astype(np.int64)) @ m)
        return Family('flip', compact(sp.vstack(rows), True))
