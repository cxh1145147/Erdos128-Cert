"""Integer system for the joint counterexample SDP at a fixed rational T."""
from fractions import Fraction as F

import numpy as np
import scipy.sparse as sp

from .colored_flags import JOINT, Layer, checked_blocks, marginals
from .flip import Flips
from .linear import global_rows, swaps, events
from .witness import basic, colored_fills


BANDS = {F(1, 42): (228, 373), F(1, 43): (221, 377), F(23, 1000): (218, 379),
         F(1, 44): (215, 381), F(1, 45): (209, 385)}


def cap_bound(a):
    if not F(1,4) <= a <= F(1,2):
        raise ValueError("Cap outside §6.2 domain")
    return F(9,32)-5*a/4+3*a*a/2 if a<=F(3,8) else a*(F(1,2)-a)/2


def cap_for(t):
    if t in BANDS:
        return F(BANDS[t][1],1000)
    return next(F(i,1000) for i in range(250,501) if cap_bound(F(i,1000))<=t)


def lift(m, offset, size):
    m = m.tocoo()
    return sp.csr_matrix((m.data, (m.row, m.col + offset)), shape=(m.shape[0], size))


class Engine:
    def __init__(self):
        self.layers = a, b, u = [Layer(*s) for s in JOINT]
        self.offsets = [0, a.size, a.size + b.size]
        self.size = sum(x.size for x in self.layers)
        self.blocks = [(k, bl) for k, layer in enumerate(self.layers) for bl in checked_blocks(layer)]
        (a5, b5), (b6, u6) = marginals(a, b, u)
        self.marg = sp.vstack([lift(a5, 0, self.size)+lift(b5, a.size, self.size),
                               lift(b6, a.size, self.size)+lift(u6, self.offsets[2], self.size)])
        self.flips = Flips(b)
        self.swap = swaps(a)
        self.proj6 = u.projection(1, 6)

    def system(self, lo, hi, target, cap, flips=(), regression=False, etas=()):
        if not (0 < lo <= hi <= F(1,2) and 0 < target <= F(1,16)):
            raise ValueError("Invalid counterexample parameters")
        if cap_bound(cap)>target:
            raise ValueError("§6.2 does not justify this cap")
        # With eta denominators <=256 and at most 5040 permutations this bounds
        # even the unreduced integer split rows by < 2**63.
        if (max(lo.denominator,hi.denominator)*target.denominator > 10**8
                or cap.denominator > 10**8):
            raise OverflowError("Reduce denominators before int64 tensor construction")
        a, b, u = self.layers
        eq = [self.marg]
        ge = []
        names = []
        if regression:
            from .regression_order6 import NUM, DEN
            v = np.asarray(NUM, np.int64)
            m = DEN*self.proj6 - sp.csr_matrix(np.tile(v[:,None]*u.denom, (1,u.size)))
            eq.append(lift(m, self.offsets[2], self.size))
        for k, l in enumerate(self.layers):
            fs = global_rows(l, lo, hi, cap, target)
            if l.q == 3:
                fs += [self.swap]
            if l.q == 2 and flips:
                fs += [self.flips.rows(flips)]
            if l.q == 1:
                fs += basic(l, target, hi, extra=etas)
            else:
                fs += colored_fills(l, target)
            for f in fs:
                if lo == hi and f.name == 'rho_hi':
                    continue
                m = lift(f.rows, self.offsets[k], self.size)
                if f.eq or (lo == hi and f.name == 'rho_lo'):
                    eq.append(m)
                else:
                    ge.append(m)
                    names.extend([f.name]*m.shape[0])
        # Uniform half of Y is a competitor for the minimum C in Y.
        y = a.colors != 0
        cc = (a.colors[0]==2) & (a.colors[1]==2)
        w = a.edge[0,1]*(y[0]*y[1] - 4*cc*y[2]*y[3])
        m = events(a, (4,), w)
        ge.append(lift(m, 0, self.size))
        names.extend(['uniform_Y']*m.shape[0])
        # Any two vertices adjacent to >=2 of three roots share a neighbour.
        # This independent set need not be contained in one neighbourhood.
        for k, layer in enumerate(self.layers):
            v = layer.n-1
            inside = sum(layer.edge[i,v] for i in range(3)) >= 2
            m = events(layer, range(v), cap.numerator - cap.denominator*inside)
            ge.append(lift(m, self.offsets[k], self.size))
            names.extend(['independent_triple']*m.shape[0])
        sys = System(self, sp.vstack(eq,format='csr'), sp.vstack(ge,format='csr'), names, target, lo)
        sys.fixed = lo if lo == hi else None
        return sys


class System:
    """All rows homogeneous, except sum p^(1,7) = 1. Marginals imply the other sums."""
    def __init__(self, engine, eq, ge, names, target, lo):
        self.engine, self.eq, self.ge, self.names = engine, eq, ge, names
        self.target = target
        a = engine.layers[0]
        self.cost = []
        for v in (True, False):
            w = ((a.colors[0] == 2) == v) & ((a.colors[1] == 2) == v) & (a.edge[0,1] > 0)
            self.cost.append(np.pad(w.reshape(-1, a.denom).sum(axis=1), (0, engine.size-a.size)))
        self.denoms = [2*a.denom]*2
        # §5.1. For beta>=T and rho>=lo, 8 lo (beta-T) <= rho²-2t(C4)-8 T rho.
        u = engine.layers[2]
        e = u.edge
        x = e[0,1].astype(np.int64)
        sq = x * e[2,3]
        cycle = sq * e[1,2] * e[3,0]
        p,q = target.as_integer_ratio()
        l,h = lo.as_integer_ratio()
        w = h*q*(sq-2*cycle) - 8*h*p*x + 8*l*p
        self.cost.append(np.pad(w.reshape(-1, u.denom).sum(axis=1), (engine.offsets[2],0)))
        self.denoms.append(8*l*q*u.denom)
        self.cost = np.array(self.cost)
        self.denoms = np.array(self.denoms)
        self.norm = np.zeros(engine.size, np.int64)
        self.norm[engine.offsets[2]:] = 1
