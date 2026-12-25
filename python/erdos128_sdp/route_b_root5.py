"""Numerical discovery of order-nine certificates in adaptive flag spaces."""
import argparse
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter

import numpy as np
import scipy.sparse as sp

from .certificate import read, require
from .colored_flags import Block
from .odd_flags import odd_blocks
from .route_b import (OUT as OLD, TARGETS, build, checkpoint, cuts_from, numeric,
                      separate, system, tangent)


def atlas(roots):
    h, _ = build(9)
    h.base = len(h.pool)
    h.pool.extend((1, b) for b in odd_blocks(h.nine, roots))
    return h


def normalized(v):
    return v / np.linalg.norm(v, axis=1, keepdims=True)


def project(b, v):
    """Form the lower triangle only. The exact checker never uses this table."""
    w = normalized(v)
    k = len(v)
    a, c = np.tril_indices(k)
    m = np.empty((len(a), b.counts.shape[1]))
    # Avoid a dense k^2 x d^2 Kronecker product.
    for start in range(0, len(a), 12):
        s = slice(start, start+12)
        outer = np.einsum("ai,aj->ija", w[a[s]], w[c[s]])
        m[s] = (b.counts.T @ outer.reshape(b.dim**2, -1)).T
    idx = np.empty((k, k), int)
    idx[a, c] = idx[c, a] = np.arange(len(a))
    return Block(b.root, k, np.arange(k), sp.csr_matrix(m[idx.ravel()]))


def factors(s, dual):
    """Recover floating Gram square roots in solver coordinates."""
    pos = 1 + s.eq.shape[0] + s.engine.size + s.ge.shape[0]
    result = {}
    for i, (_, b) in zip(s.ids, s.engine.blocks):
        a, c = np.tril_indices(b.dim)
        m = np.zeros((b.dim, b.dim))
        m[a, c] = m[c, a] = dual[pos:pos+len(a)] / np.where(a == c, 1, np.sqrt(2))
        pos += len(a)
        w, z = np.linalg.eigh(m)
        result[i] = (np.sqrt(np.maximum(w, 0))[:, None] * z.T)[::-1]
    require(pos == len(dual), "wrong dual length")
    return result


def enrich(h, x, size, old, dual, scale):
    """Keep lifted dual-active directions, then separate on the new primal."""
    basis = {}
    for i in range(h.base, len(h.pool)):
        _, b = h.pool[i]
        r = b.root[0]
        if r == 1:
            continue
        k = size[r]
        mat = (b.counts @ x[410:]).reshape(b.dim, b.dim)
        w, u = np.linalg.eigh(mat)
        # Skip repeated eigenvalues from root symmetries.
        new = u.T[np.r_[True, np.diff(w) > 1.e-8*abs(w[0])]]
        candidates = list(new)
        if i in dual:
            active = dual[i] @ normalized(old[i])
            keep = k//2
            candidates = [*active[:keep], *new[:k-keep], *active[keep:], *new[k-keep:]]
        rows = []
        for z in candidates:
            if rows:
                q = normalized(np.array(rows))
                z = z - q.T @ np.linalg.lstsq(q.T, z, rcond=None)[0]
            if np.linalg.norm(z) < 1.e-6:
                continue
            rows.append(np.rint(z * (scale/max(abs(z)))).astype(np.int64))
            if len(rows) >= k:
                break
        basis[i] = np.array(rows)
    return basis


def projected_system(h, lo, hi, t, ids, cuts, basis):
    s = system(h, lo, hi, t, ids, cuts)
    for j, i in enumerate(ids):
        if i in basis:
            level, b = h.pool[i]
            s.engine.blocks[j] = (level, project(b, basis[i]))
    return s


def initial(name):
    src = read(OLD / (name+".json.gz"))
    if "nums" in src:
        return np.asarray(src["nums"], float) / sum(src["nums"][:410])
    return np.asarray(src["x"])


def local_splits(data, x, t, hi, old, limit):
    """Warm-start discrete coordinate sweeps on previously active masks."""
    pools = {}
    for r, g, z, _ in old:
        if r == 7 and isinstance(z, tuple):
            pools.setdefault((r, g), []).append(z)
    out = []
    for root, masks in pools.items():
        keys, m, e = data[root]
        n = len(keys)
        M = (m @ x).reshape(n, n)
        if M.sum() < 1.e-7:
            continue
        E = (e @ x).reshape(n, n) / M.sum()
        M /= M.sum()
        d = (E-hi*M).sum(axis=1)
        z = np.array(masks, float).T/10
        for step in range(7):
            v = (z*(M @ z)).sum(axis=0)
            eta = np.sqrt(np.maximum(.0001, v))
            w = (hi-8*t)/eta-8*t
            for i in range(n) if step % 2 else reversed(range(n)):
                diag = E[i, i]+w*M[i, i]
                off = E[i]@z+w*(M[i]@z)+d[i]-diag*z[i]
                z[i] = np.rint(np.clip(-10*off/np.maximum(diag, 1.e-14), -10, 10))/10
        signs = np.unique(np.rint(z.T*10).astype(int), axis=0)
        z = signs.T/10
        v = (z*(M @ z)).sum(axis=0)
        y = np.rint(1000*np.sqrt(np.maximum(0, v))).clip(10, 1000).astype(int)
        eta = np.array([tangent(int(j)) for j in y])
        val = ((z+1)*(E @ (z+1))).sum(axis=0) - 2*hi*(M @ z).sum(axis=0)
        val += (hi-8*t)*(eta+v/eta) - 8*t*(1+v)
        for j in np.argsort(val)[:limit]:
            if val[j] < -1.e-7:
                out.append((float(val[j]), (*root, tuple(signs[j].tolist()), int(y[j]))))
    return out


def solve(h, args, lo, hi, name):
    ids = [i for i, (level, b) in enumerate(h.pool)
           if i >= h.base or b.dim <= (args.d9 if level else args.d8)]
    cuts = list(dict.fromkeys(c for seed in args.seed for c in cuts_from(seed)))
    ref = initial(args.reference)
    t = args.target
    hist, basis, dual = [], {}, {}
    if args.resume:
        src = read(args.resume)
        require(src["roots"] == args.roots, "incompatible checkpoint families")
        ref = np.array(src["x"])
        basis = {i: np.array(v) for i, v in src["basis"]}
        ids = src["ids"] if args.same else ids
        cuts = [(r, g, z if isinstance(z, int) else tuple(z), y) for r, g, z, y in src["cuts"]]
        if args.advance:
            old = projected_system(h, F(src["lo"]), F(src["hi"]), F(src["target"]),
                                   src["ids"], cuts, basis)
            dual = factors(old, np.asarray(src["y"]))
            del old
    elif args.advance:
        raise ValueError("--advance requires a checkpoint")
    for j in range(args.rounds):
        tm = perf_counter()
        if j or not args.resume or args.advance:
            basis = enrich(h, ref, {3: args.k3, 5: args.k5}, basis, dual, args.scale)
        s = projected_system(h, lo, hi, t, ids, cuts, basis)
        print(name, j, "setup", perf_counter()-tm, len(cuts), "cuts", len(ids), "blocks", flush=True)
        x, y, stats = numeric(h, s, args.threads, args.eps, ref)
        require(stats["rp"] < 1.e-3 and stats["rd"] < 1.e-4, "unstable search iterate")
        dual = factors(s, y)
        print(name, j, stats, flush=True)
        hist.append(stats)
        cuts = s.cuts+s.extra
        checkpoint(args.work / f"{name}_{j}.json.gz",
                   dict(lo=str(lo), hi=str(hi), target=str(t), ids=ids, cuts=cuts,
                        basis=[[i, v.tolist()] for i, v in basis.items()], roots=args.roots,
                        x=x.tolist(), y=y.tolist(), history=hist))
        if j+1 == args.rounds:
            return
        beta = stats["next_estimate"]
        if beta and args.pad is not None:
            t = F(float(np.clip(beta+args.pad, .020, .027))).limit_denominator(3000)
        start = 1+s.eq.shape[0]+len(x)+s.start
        if args.keep:
            cuts = [cuts[i] for i in np.argsort(-y[start:start+len(cuts)])[:args.keep]]
        if args.limit:
            for r, data, v in [(6, h.data, x[:410]), (7, h.nine.data, x[410:])]:
                found = separate(data, v, beta or float(t), float(hi), 128+j,
                                 args.limit, args.starts)
                if args.refine and r == 7:
                    found.extend(local_splits(data, v, beta or float(t), float(hi), cuts, args.limit))
                    found.sort()
                used = set(cuts)
                more = list(dict.fromkeys(c for _, c in found if c not in used))
                cuts.extend(more)
                print("separated", r, len(more), found[0][0] if found else None, flush=True)
        ref = x


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("name")
    ap.add_argument("interval", help="lo[,hi] with optional + between cases")
    ap.add_argument("--seed", nargs="+", default=["best9"])
    ap.add_argument("--reference", default="plus5")
    ap.add_argument("--target", type=F, default=TARGETS[0])
    ap.add_argument("--d8", type=int, default=30)
    ap.add_argument("--d9", type=int, default=18)
    ap.add_argument("--k5", type=int, default=8)
    ap.add_argument("--k3", type=int, default=10)
    ap.add_argument("--scale", type=int, default=128)
    ap.add_argument("--rounds", type=int, default=4)
    ap.add_argument("--limit", type=int, default=3)
    ap.add_argument("--starts", type=int, default=6)
    ap.add_argument("--threads", type=int, default=1)
    ap.add_argument("--eps", type=float, default=1.e-8)
    ap.add_argument("--keep", type=int, default=2000)
    ap.add_argument("--pad", type=float, default=1.e-5)
    ap.add_argument("--resume", type=Path)
    ap.add_argument("--advance", action="store_true", help="refresh from checkpoint dual before solve")
    ap.add_argument("--refine", action="store_true", help="locally optimize retained fractional masks")
    ap.add_argument("--same", action="store_true")
    ap.add_argument("--work", type=Path, default=Path("probe_tmp"))
    args = ap.parse_args()
    if (not args.name.isidentifier() or min(args.k3, args.k5, args.limit, args.keep) < 0 or
            min(args.scale, args.rounds, args.threads, args.starts) < 1 or
            args.target.denominator > 3000):
        ap.error("check name, sizes and threshold denominator (<=3000)")
    args.roots = [1] + ([3] if args.k3 else []) + ([5] if args.k5 else [])
    args.work.mkdir(exist_ok=True, parents=True)
    h = atlas(args.roots)
    for part in args.interval.split("+"):
        endpoints = list(map(F, part.split(",")))
        if len(endpoints) not in (1, 2):
            ap.error("expected a density or two endpoints")
        name = args.name
        if "+" in args.interval:
            name += part.replace(".", "").replace(",", "_").replace("/", "of")
        solve(h, args, endpoints[0], endpoints[-1], name)


if __name__ == "__main__":
    main()
