"""Sparse integer constraints. Row scales are arbitrary positive integers."""
from dataclasses import dataclass

import numpy as np
import scipy.sparse as sp

from .colored_flags import tally


def compact(m, unique=False):
    m = sp.csr_matrix(m, dtype=np.int64)
    m.sum_duplicates()
    m.eliminate_zeros()
    m.sort_indices()
    m = m[np.diff(m.indptr) > 0]
    if m.shape[0]:
        d = np.gcd.reduceat(m.data, m.indptr[:-1])
        m.data //= np.repeat(np.abs(d), np.diff(m.indptr))
    if unique:
        seen = set()
        keep = []
        for i, (s, t) in enumerate(zip(m.indptr, m.indptr[1:])):
            key = (m.indices[s:t].tobytes(), m.data[s:t].tobytes())
            if key not in seen:
                keep.append(i)
                seen.add(key)
        m = m[keep]
    return m


@dataclass
class Family:
    name: str
    rows: sp.csr_matrix
    eq: bool = False


def events(layer, vertices, weight, subset=None):
    """Condition on every labelled event, retaining one copy of equal rows."""
    if subset is None:
        subset = slice(None)
    key = layer.code(vertices, idx=subset)
    _, ids = np.unique(key, return_inverse=True)
    m = tally(ids, layer.host[subset], (ids.max()+1, layer.size), weight[subset])
    return compact(m, unique=True)


def global_rows(layer, lo, hi, cap, target, condition=True):
    n, q = layer.n, layer.q
    e = layer.edge
    c = layer.colors
    a = e[0, n-1].astype(np.int64)
    out = []
    def add(name, vertices, w, eq=False, mask=None):
        out.append(Family(name, events(layer, vertices, w, mask), eq))

    add('max_degree', range(n-1), cap.numerator - cap.denominator*a)
    edge = e[n-2, n-1].astype(np.int64)
    ev = range(n-2) if condition else ()
    add('rho_lo', ev, lo.denominator*edge - lo.numerator)
    add('rho_hi', ev, hi.numerator - hi.denominator*edge)
    if q > 1:
        same = (c[0] == 0) == (c[n-1] == 0)
        add('vertex_flip', range(n-1), np.where(same, -a, a))
        # Orient the cut X=A, Y=B+C, with |X| <= |Y|.
        add('smaller_X', range(n-1), np.where(c[n-1] == 0, -1, 1))
    if q == 3:
        add('mass_C', range(n-1), np.where(c[n-1] == 2, 1, -1), True)
        for side in (True, False):
            both = ((c[n-2] == 2) == side) & ((c[n-1] == 2) == side)
            add('half_C' if side else 'half_AB', ev,
                target.denominator*edge*both - 2*target.numerator)
        # d_C(B) >= d_C(C), conditioning on any other sampled positions.
        diff = e[1, n-1] - e[0, n-1]
        add('vertex_swap', range(n-1), diff * (c[n-1] == 2),
            mask=(c[0] == 2) & (c[1] == 1))
    return out


def swaps(layer):
    # f=C+2(P_z Q_x - Q_z P_x), evaluate f_x f_y using independent z,t.
    assert (layer.q, layer.n) == (3, 5)
    rows = []
    for color in range(3):
        ix = layer.roots(1, 0, (color,))
        pats = np.stack([layer.pattern(1, i, ix) for i in range(1, 5)])
        edge = layer.edge[1, 2][ix]
        for pm in (1, 2, 3):
            for qm in (1, 2, 3):
                p = ((pm << 4) >> pats) & 1
                q = ((qm << 2) >> pats) & 1
                c = (pats >= 4).astype(np.int32)
                f = c[0] + 2*(p[2]*q[0]-q[2]*p[0])
                g = c[1] + 2*(p[3]*q[1]-q[3]*p[1])
                w = edge * (f*g - c[0]*c[1])
                row = np.zeros(layer.size, np.int64)
                np.add.at(row, layer.host[ix], w)
                rows.append(row)
    return Family("subset_swap", compact(rows, True))
