"""Round 2 ablations. Use colour 0 for a globally cheapest half on the double."""
from fractions import Fraction as F
from types import SimpleNamespace

import numpy as np
import scipy.sparse as sp

from .colored_flags import Layer, checked_blocks, representatives
from .linear import Family, events, compact, global_rows
from .model import lift, cap_for
from .witness import Cells, basic, colored_fills, small_masks, split_rows


def replacement(layer):
    # For P in S, Q outside S use S - 2 |Q| P + 2 |P| Q, masses normalized.
    for r in (1, 2):
        for g, colors in representatives(2, r):
            c = Cells(layer, r, g, colors)
            u = len(c.labels)//2
            side = [np.asarray(x < u, np.int64) for x in c.ids]
            rows = []
            for i in range(1, 1 << u):
                p = c.bits(i)
                for j in range(1, 1 << u):
                    q = c.bits(j << u)
                    x, y = [side[k] + 2*(q[k]*p[k+2] - p[k]*q[k+2]) for k in (0, 1)]
                    rows.append(c.moment(c.e*(x*y-side[0]*side[1])))
            yield Family('replace', compact(rows, True))


def extensions(layer, target):
    # Full completion and split polynomials require four fresh positions.
    r = layer.n-4
    for g, colors in representatives(layer.q, r):
        c = Cells(layer, r, g, colors)
        ind = c.subsets()
        rows = [c.completion(i, j, target) for i in ind for j in [0]+ind if not i & j]
        yield Family('fill_extra', compact(rows, True))
        yield Family('split_extra', split_rows(c, small_masks(c), target))


def three_extra(layer, target, hi):
    """Two coloured roots in five positions, leaving only three fresh draws.

    Disjoint I,J in single neighbourhoods, D the remainder, h=1/2-|I|.
    T |D| <= h e(I,D) + h^2 |D|/4 by weighted Mantel on D.
    """
    assert (layer.q, layer.n) == (3,5)
    if not (0<target<=F(1,16) and 0<hi<=F(1,2) and
            target.denominator<=50000 and hi.denominator<=1000):
        raise ValueError("reduce denominators")
    for g, colors in representatives(3,2):
        c = Cells(layer, 2, g, colors)
        sets = set()
        for side in c.independent():
            for colorset in range(1,8):
                mask = sum(1<<i for i,x in enumerate(c.labels)
                           if colorset >> (int(x)>>2) & 1)
                sets.add(side & mask)
        sets.discard(0)
        rows = []
        p,q = target.as_integer_ratio()
        for i in sorted(sets):
            x,y,z = c.bits(i)
            for j in [0]+sorted(sets):
                if i & j:
                    continue
                _,b,d = c.bits(j)
                rows.append(c.moment(q*(8*(1-2*z)*x*(1-y-b)*c.e +
                                         (1-2*x)*(1-2*y)*(1-z-d))-16*p*(1-z-d)))
        yield Family('three_fill', compact(rows,True))
        # Include the unions of neighbourhoods, or their complements,
        # independently in each colour.
        universe = (1<<len(c.labels))-1
        masks = set()
        for side in [*c.independent(), c.independent()[0] | c.independent()[1]]:
            for colorset in range(8):
                flip = sum(1<<i for i,x in enumerate(c.labels)
                           if colorset >> (int(x)>>2) & 1)
                mask = side ^ flip
                masks.add(min(mask,universe ^ mask))
        yield Family('three_split', split_rows(c,sorted(masks),target,hi))


class Half:
    def __init__(self):
        b, u = self.layers = [Layer(2, 6), Layer(1, 7)]
        self.size = b.size+u.size
        self.offsets = [0, b.size]
        self.blocks = [(k, bl) for k, layer in enumerate(self.layers)
                       for bl in checked_blocks(layer)]
        self.marg = sp.hstack((7*b.projection(1, 6), -u.projection(1, 6)), format='csr')
        self.swap = list(replacement(b))
        self.extras = {}

    def system(self, lo, hi, target, level=1):
        b, u = self.layers
        cap = cap_for(target)
        eq, ge, names = [self.marg], [], []
        def add(k, family):
            f = family
            if f.name in ('smaller_X', 'vertex_flip') or (lo == hi and f.name == 'rho_hi'):
                return
            m = lift(f.rows, self.offsets[k], self.size)
            if f.eq or (lo == hi and f.name == 'rho_lo'):
                eq.append(m)
            else:
                ge.append(m)
                names.extend([f.name]*m.shape[0])

        for k, l in enumerate(self.layers):
            for f in global_rows(l, lo, hi, cap, target):
                add(k, f)
            v = l.n-1
            inside = sum(l.edge[i,v] for i in range(3)) >= 2
            add(k, Family('independent', events(l, range(v), cap.numerator - cap.denominator*inside)))
        for f in basic(u, target, hi):
            add(1, f)
        s = (b.colors == 0).astype(np.int64)
        e = b.edge
        add(0, Family('balanced', events(b, range(5), 2*s[5]-1), True))
        add(0, Family('order', events(b, range(5), (e[1,5]-e[0,5])*s[5],
                                      (s[0]==1) & (s[1]==0))))
        w = e[4,5]*s[4]*s[5]
        add(0, Family('min_half', events(b, range(4), target.denominator*w-2*target.numerator)))
        add(0, Family('complement', events(b, range(4), e[4,5]*(1-s[4]-s[5]))))
        if level >= 1:
            for f in self.swap + colored_fills(b, target):
                add(0, f)
        if level >= 2:
            if target not in self.extras:
                self.extras[target] = [(k,f) for k,l in enumerate(self.layers)
                                       for f in extensions(l, target)]
            for k,f in self.extras[target]:
                add(k,f)
        cost = [np.pad(w.reshape(-1,b.denom).sum(axis=1), (0,u.size))]
        den = [2*b.denom]
        # As in v1, include the edge-root average, valid when beta >= target.
        x = u.edge[0,1].astype(np.int64)
        sq = x*u.edge[2,3]
        cycle = sq*u.edge[1,2]*u.edge[3,0]
        p,q = target.as_integer_ratio()
        a,h = lo.as_integer_ratio()
        vec = h*q*(sq-2*cycle)-8*h*p*x+8*a*p
        cost.append(np.pad(vec.reshape(-1,u.denom).sum(axis=1), (b.size,0)))
        den.append(8*a*q*u.denom)
        return SimpleNamespace(engine=self, eq=sp.vstack(eq,format='csr'),
                               ge=sp.vstack(ge,format='csr'), target=target,
                               norm=np.r_[np.zeros(b.size,int),np.ones(u.size,int)],
                               cost=np.array(cost), denoms=np.array(den), names=names)
