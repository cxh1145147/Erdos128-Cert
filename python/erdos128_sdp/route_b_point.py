"""Rational lower witnesses for finite Route B relaxations.

The integer checks do not use the conic solver, its status or its residuals.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations
from types import SimpleNamespace

import numpy as np
import scipy.sparse as sp

from .certificate import read, require, save
from .colored_flags import graphs, pairs
from .eight import transforms
from .linear import compact
from .primal import product
from .profile import terms
from .replay import positive
from .root5 import five_blocks
from .route_b import OUT, build, canonical, cuts_from, system


def five_row(h):
    """A single square outside Band.pool, in root5.five_blocks key order.

    Start with a negative eigenvector at the fixed-density point and round,
    minimizing the maximum quadratic value over nine points by coordinate
    changes. Only this final integer vector is needed to reproduce the row.
    """
    (b,) = five_blocks(h.nine, selected=[126])
    z = np.zeros(105, np.int64)
    z[[0, 1, 6, 20, 21, 23, 56, 57, 58, 59, 60, 63]] = [-3,-2,2,-1,2,-1,1,-1,1,-2,1,-3]
    z[[64, 68, 70, 72, 80, 88, 91, 94, 98, 101, 103, 104]] = [1,-1,-2,2,2,2,2,-1,2,-1,-1,2]
    # Each column of counts sums to at most 9!, and |z_i z_j| <= 9.
    return np.outer(z, z).ravel() @ b.counts


def extra_square(h, s):
    row = sp.csr_matrix(np.pad(five_row(h), (410, 0)))
    s.ge = sp.vstack([s.ge[:s.start], row, s.ge[s.start:]], format="csr")
    s.start += 1


def caps(h, cap):
    """Condition on seven positions, leaving the eighth for a degree or set."""
    a, b = cap.as_integer_ratio()
    degree, triples = [], []
    for (r, _), (keys, m, e) in h.data.items():
        if r != 6:
            continue
        eye = sp.eye(len(keys), dtype=np.int64)
        marginal = sp.kron(eye, np.ones((1, len(keys)), np.int64))
        degree.append(marginal @ (a*m-b*e))
        for group in combinations(range(r), 3):
            inside = sum((keys >> i) & 1 for i in group) >= 2
            if inside.any():
                triples.append(sp.kron(eye, a-b*inside) @ m)
    return [compact(sp.vstack(rows), True) for rows in (degree, triples)]


def kernels(block, rho):
    """Symmetrise (edge-rho) times a flag on the remaining positions."""
    p, q = rho.as_integer_ratio()
    r = block.root[0]
    if r == 0:
        cols = []
        for g in graphs(4):
            edges = [(g >> i) & 1 for i in range(6)]
            cols.append([sum((q*x-p)*y for x, y in zip(edges, weights))
                         for weights in ([1]*6, edges[::-1])])
        return np.array(cols, np.int64)
    if r == 2:
        # The three edges are stored in descending bit order. The edge
        # opposite free vertex i thus occupies bit i.
        z = block.keys
        pats = [(z >> (7-2*i)) & 3 for i in range(3)]
        return np.stack([sum((pats[i] == k)*(q*((z >> i) & 1)-p) for i in range(3))
                         for k in np.unique(pats)], axis=1)
    if r == 4:
        return (q*(block.keys & 1)-p)[:, None]
    return np.zeros((block.dim, 0), np.int64)


def snap(m, x):
    """Snap to homogeneous density equations using well-conditioned pivots."""
    from math import lcm
    from scipy.linalg import qr
    n = m.shape[0]
    scaled = m.toarray().astype(float)
    scaled /= np.max(abs(scaled), axis=1)[:,None]
    pivots = qr(scaled, mode="economic", pivoting=True)[2][:n]
    v = np.array([round(float(t)*1.e19) for t in x], object)
    a = np.column_stack((m[:,pivots].toarray().astype(object), -product(m, v)))
    prev = 1
    for i in range(n-1):
        j = i+np.flatnonzero(a[i:, i])[0]
        a[[i,j]] = a[[j,i]]
        z = a[i,i]*a[i+1:,i+1:] - a[i+1:,i,None]*a[i,i+1:]
        require(not (z % prev).any(), "inexact elimination")
        a[i+1:,i+1:] = z//prev
        prev = a[i,i]
    u = [F(0)]*n
    for i in reversed(range(n)):
        u[i] = (F(a[i,n])-sum(a[i,j]*u[j] for j in range(i+1,n))) / a[i,i]
    v[pivots] += np.asarray(u, object)
    den = lcm(*(w.denominator for w in u))
    return [int(t*den) for t in v]


def check_point(h, data):
    lo, hi, t = (F(data[k]) for k in ("lo", "hi", "target"))
    s = h.system(lo, hi, t, data["ids"], data["cuts"], data["extra"])
    if data.get("five"):
        extra_square(h, s)
    nums = data["nums"]
    require(len(nums) == s.engine.size and all(type(a) is int and a > 0 for a in nums),
            "invalid weights")
    z = np.array(nums, object)
    den = sum(nums[:410])
    require(not product(s.eq, z).any(), "equality")
    slack = product(s.ge, z)
    require(min(slack) > 0, f"inequality {np.argmin(slack)}, value {min(slack)/den}")
    blocks = 0
    if data["ids"][:sum(k == 0 for k, _ in h.pool)] == [i for i,(k,_) in enumerate(h.pool) if k == 0]:
        for b in h.raw:
            m = product(b.counts, z[:410]).reshape(b.dim, b.dim)
            if lo == hi:
                k = kernels(b, lo).astype(object)
                require(not (m @ k).any(), "kernel")
                m += (k @ k.T)*den
            try:
                positive(m)
            except ValueError as err:
                raise ValueError(f"raw block {b.root[:2]}") from err
            blocks += 1
        rest = [i for i in data["ids"] if h.pool[i][0]]
    else:
        rest = data["ids"]
    for i in rest:
        layer, b = h.pool[i]
        m = product(b.counts, z[410:] if layer else z[:410])
        try:
            positive(m.reshape(b.dim, b.dim))
        except ValueError as err:
            raise ValueError(f"split block {i}") from err
        blocks += 1
    extra = []
    if data.get("cap"):
        for a in caps(h, F(data["cap"])):
            require(min(product(a, z[:410])) > 0, "cap violation")
            extra.append(a.shape[0])
    ratios = []
    for c in s.cuts + s.extra:
        v, atlas = (z[410:], h.nine.data) if c[0] == 7 else (z[:410], h.data)
        A, B = terms(atlas, c, hi)
        a, b = A.astype(object) @ v, B.astype(object) @ v
        require(b > 0, "nonpositive B")
        ratios.append(F(a, b))
    require(min(ratios) > t, "threshold")
    rho = F(sum(w*g.bit_count() for w, g in zip(nums, graphs(8))), 28*den)
    result = dict(den=den, rho=str(rho), blocks=blocks, splits=len(ratios),
                  eq=s.eq.shape[0], density=s.start, caps=extra, min_ratio=str(min(ratios)))
    if data.get("five"):
        result.update(density=s.start-1, five=str(F(slack[s.start-1], den*h.nine.denom)))
    return result


def find(h, s, cushion, use_caps):
    """Push inward on the orthogonal complement of the forced nullspace."""
    import clarabel as cl
    a = s.ge[s.start:]
    num = SimpleNamespace(**vars(s))
    num.ge, num.cost = s.ge[:s.start], a.toarray()
    num.denoms = abs(a).max(axis=1).toarray().ravel()
    if use_caps:
        cap = sp.vstack(caps(h, F(377, 1000)))
        num.ge = sp.vstack([num.ge, sp.hstack([cap, sp.csr_matrix((cap.shape[0], s.engine.size-410))])], format="csr")
    A, rhs, c, cones, _, _ = canonical(num, "clarabel")
    cs = [cl.ZeroConeT(cones["z"]), cl.NonnegativeConeT(cones["l"])]
    i = cones["z"]
    rhs[i:i+s.engine.size] -= cushion*500
    rhs[i+s.engine.size:i+s.engine.size+s.start] -= cushion*500
    i += cones["l"]
    by_id = {}
    if s.lo == s.hi:
        for b in h.raw:
            k = kernels(b, s.lo)
            for T in transforms(b):
                # T has orthogonal rows of possibly different lengths.
                # Express the known kernel in these coordinates.
                by_id[len(by_id)] = (T @ k) / (T @ T.T).diagonal()[:,None]
    weights = np.ones(A.shape[0])
    for bid, (layer, b) in zip(s.ids, s.engine.blocks):
        d = b.dim
        cs.append(cl.PSDTriangleConeT(d))
        P = np.eye(d)
        if bid in by_id:
            k = by_id[bid]
            if k.size:
                P -= k @ np.linalg.pinv(k)
        u, v = np.tril_indices(d)
        j = i + len(u)
        rhs[i:j] -= cushion*(.1 if layer else 1)*P[u, v]*np.where(u == v, 1, np.sqrt(2))
        weights[i:j] = 1500 if layer else 100
        i = j
    cfg = cl.DefaultSettings()
    cfg.max_threads, cfg.verbose, cfg.max_iter = 1, False, 90
    cfg.tol_gap_abs = cfg.tol_gap_rel = cfg.tol_feas = 1.e-10
    A = A[:,:-1]
    c = np.zeros(len(c)-1)
    rhs[cones['z']+s.engine.size+s.start:cones['z']+cones['l']] -= cushion*200
    sol = cl.DefaultSolver(sp.csc_matrix((len(c),len(c))), c, A.multiply(weights[:,None]).tocsc(),
                           rhs*weights, cs, cfg).solve()
    print(sol.status, -sol.obj_val, -sol.obj_val_dual, sol.solve_time, sol.r_prim, flush=True)
    x = np.array(sol.x)
    require(np.isfinite(x).all() and abs(s.norm @ x - 1) < .001, "no normalized primal")
    if len(x) == 410:
        return snap(s.eq, x) if s.eq.shape[0] else [round(v*1.e18) for v in x]
    if s.lo == s.hi:
        p = snap(s.eq[-107:,410:].tocsr(), x[410:])
    else:
        p = [round(v*1.e18) for v in x[410:]]
    return product(h.nine.proj, np.array(p, object)).tolist() + [9*v for v in p]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("name")
    ap.add_argument("source")
    ap.add_argument("--target", type=F, default=F(1,43))
    ap.add_argument("--cushion", type=float, default=1.e-10)
    ap.add_argument("--caps", action="store_true")
    ap.add_argument("--five", action="store_true", help="add one five-root square to order nine")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--more", nargs="*", default=[])
    args = ap.parse_args()
    src = read(OUT / (args.source+".json.gz"))
    h, _ = build(9 if src["extra"] else 8)
    cuts = list(dict.fromkeys(c for name in [args.source]+args.more for c in cuts_from(name)))
    ids = list(range(len(h.pool))) if args.all else src["ids"]
    s = system(h, F(src["lo"]), F(src["hi"]), args.target, ids, cuts)
    if args.five:
        require(hasattr(h, "nine"), "the extra square requires order nine")
        extra_square(h, s)
    nums = find(h, s, args.cushion, args.caps)
    data = dict(lo=src["lo"], hi=src["hi"], target=str(args.target), ids=ids, cuts=s.cuts,
                extra=s.extra, nums=nums, cap="377/1000" if args.caps else None)
    if args.five:
        data["five"] = True
    data["checked"] = check_point(h, data)
    save(OUT / (args.name+".json.gz"), data)
    print(data["checked"], float(F(data["checked"]["min_ratio"])))


if __name__ == "__main__":
    main()
