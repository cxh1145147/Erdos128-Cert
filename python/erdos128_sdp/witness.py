"""Exact rooted completions and (4). All densities of edges here are ordered."""
from fractions import Fraction as F

import numpy as np
import scipy.sparse as sp

from .colored_flags import pairs, tally
from .linear import Family, compact


ETAS = tuple(F(1, i) for i in (64, 16, 8, 4, 2))
MATCHING = (1 << pairs(4).index((0, 1))) | (1 << pairs(4).index((2, 3)))


class Cells:
    """Joint histogram of an edge bit and the free positions' cell IDs."""
    def __init__(self, layer, r, g, colors=None):
        self.r = r
        idx = layer.roots(r, g, colors)
        k = min(4, layer.n-r)
        pats = [layer.pattern(r, v, idx, colors is not None) for v in range(r, r+k)]
        self.labels, ids = np.unique(np.stack(pats), return_inverse=True)
        m = len(self.labels)
        key = layer.edge[r, r+1][idx].astype(np.int64)
        for x in ids:
            key = key*m + x
        keys, rows = np.unique(key, return_inverse=True)
        self.counts = tally(rows, layer.host[idx], (len(keys), layer.size))
        self.ids = []
        for _ in range(k):
            keys, x = np.divmod(keys, m)
            self.ids.insert(0, x)
        self.e = keys

    def moment(self, a):
        return (self.counts.T @ np.broadcast_to(a, self.e.shape))

    def bits(self, mask):
        return [(mask >> x) & 1 for x in self.ids]

    def independent(self):
        # Non-empty intersections of neighbourhoods and any subsets thereof.
        return [sum(1 << j for j, x in enumerate(self.labels) if x & (1 << i))
                for i in range(self.r)]

    def subsets(self):
        return sorted({s for a in self.independent() for s in range(1, a+1) if a & s == s})

    def completion(self, i, j, target):
        """Fill I with a uniform fraction of the remainder outside I and J.
        I,J are disjoint with masses <= 1/2. Denominator cleared by 4 d².
        """
        x, y, z, t = self.bits(i)
        a, b, c, h = self.bits(j)
        dx, dy, dz, dt = 1-x-a, 1-y-b, 1-z-c, 1-t-h
        fx = 2*x*dz + (1-2*z)*dx
        fy = 2*y*dt + (1-2*t)*dy
        return self.moment(target.denominator*self.e*fx*fy - 8*target.numerator*dz*dt)

    def split_parts(self, mask, target, hi=None):
        """Return four B's and A,C for B + eta*A + C/eta >= 0.
        Scale is 4 * target.denominator * (hi.denominator if reduced else 1).
        For three free positions use kappa+1/(4 eta) >= 0 to replace rho*s².
        """
        x, y, z, *tail = self.bits(mask)
        e = self.e
        h = hi.denominator if hi is not None else 1
        p, q = target.numerator, target.denominator
        s = 1-2*z
        if hi is None:
            t = 1-2*tail[0]
            srho2 = e*s*t
        else:
            srho2 = hi.numerator*(1-2*x)*(1-2*y)
        s2 = (1-2*x)*(1-2*y)
        base = 2*q*h*e*(x*y+(1-x)*(1-y)) - 8*p*h*(1+s2)
        delta = 2*q*h*e*(x+y-1+s)
        kappa = 2*q*(h*e*s*(x+y-1) + srho2)
        b = [self.moment(base+w) for w in (delta, -delta, kappa, -kappa)]
        return np.stack(b), self.moment(h*(q*e-8*p)), self.moment(q*srho2-8*p*h*s2)


def small_masks(cells):
    return range(1, 1 << (len(cells.labels)-1))


def matching_masks(cells):
    groups = [sum(1 << i for i, m in enumerate(cells.labels) if m.bit_count() == k)
              for k in (0, 1, 2)]
    # U (four intersections), individual intersections, and their unions.
    u = groups[2]
    return sorted({s for s in range(1, u+1) if s & u == s} | set(groups))


def seed_eta():
    # U has mask 432 in increasing order of legal four-bit patterns.
    vals = {F(i,200) for i in range(20,50)} | {F(1,i) for i in (6,7,12,20,24,32)}
    return [(3,432,x.numerator,x.denominator) for x in sorted(vals- set(ETAS))]


def split_rows(cells, masks, target, hi=None, etas=ETAS):
    rows = []
    for mask in masks:
        b, a, c = cells.split_parts(mask, target, hi)
        for eta in etas:
            i, j = eta.numerator, eta.denominator
            if hi is not None and 2*i > j:
                raise ValueError("Reduced split requires eta <= 1/2")
            rows.extend(i*j*b + i*i*a + j*j*c)
    return compact(rows, True)


def split_cells(layer):
    for r,g in ((1,0),(2,1),(2,0),(4,MATCHING)):
        if r == 4 and layer.n < 7:
            continue
        c = Cells(layer, r, g)
        yield c, (matching_masks(c) if r == 4 else small_masks(c))


def separate_eta(layer, x, target, hi, tol=1e-10):
    found = []
    worst = 0.
    for j,(c,masks) in enumerate(split_cells(layer)):
        for m in masks:
            b,a,d = c.split_parts(m, target, hi if c.r==4 else None)
            A,C = (a@x), (d@x)
            upper = .5 if c.r == 4 else 1.
            eta = upper if A <= 0 else np.clip(np.sqrt(max(0., C/A)), 1/256, upper)
            rat = F(float(eta)).limit_denominator(256)
            u = float(rat)
            raw = b + u*a + d/u
            gap = min((raw@x)/np.maximum(1., np.max(abs(raw),axis=1)))
            worst = min(worst, gap)
            if gap < -tol:
                found.append((j, int(m), rat.numerator, rat.denominator))
    return found, worst


def basic(layer, target, hi, matching=True, extra=()):
    out = []
    for r, g in ((1, 0), (2, 1), (2, 0)):
        c = Cells(layer, r, g)
        ind = c.subsets()
        candidates = [(i, j) for i in ind for j in [0]+ind if not i & j]
        rows = [c.completion(i, j, target) for i, j in candidates]
        out.append(Family(f'fill_{r}_{g}', compact(rows, True)))
        out.append(Family(f'split_{r}_{g}', split_rows(c, small_masks(c), target)))
    if layer.n == 7 and matching:
        c = Cells(layer, 4, MATCHING)
        out.append(Family('matching', split_rows(c, matching_masks(c), target, hi)))
    if extra:
        cells = list(split_cells(layer))
        rows = []
        for j,m,p,q in extra:
            c,masks = cells[j]
            if m not in masks or not 1 <= p <= q <= 256:
                raise ValueError("Invalid eta cut")
            rows.append(split_rows(c, [m], target, hi if c.r==4 else None, [F(p,q)]))
        out.append(Family('adapt_eta', sp.vstack(rows,format='csr')))
    return out


def colored_fills(layer, target):
    out = []
    for color in range(layer.q):
        c = Cells(layer, 1, 0, (color,))
        ind = c.subsets()
        rows = [c.completion(i, j, target) for i in ind for j in [0]+ind if not i & j]
        out.append(Family('colored_fill', compact(rows, True)))
    return out
