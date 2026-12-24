"""Cutting planes for the uncoloured Band problems. Run with python -B -m."""
import argparse
from collections import Counter
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from time import perf_counter
from types import SimpleNamespace

import numpy as np
import scipy.sparse as sp

from .band import Band
from .certificate import read, save
from .nine import Nine
from .profile import terms
from .solve_probe import canonical

ROOT = Path(__file__).with_name("evidence")
OUT = ROOT / "route_b"
TARGETS = (F(1, 43), F(23, 1000), F(1, 44), F(1, 45))


def memory():
    import psutil
    m = psutil.Process().memory_info()
    return dict(rss=m.rss, peak=getattr(m, "peak_wset", None))


def checkpoint(path, data):
    """Allow other searches to read a complete pool while this one is running."""
    pending = path.with_suffix(".part")
    try:
        save(pending, data)
        pending.replace(path)
    finally:
        pending.unlink(missing_ok=True)


def build(order):
    t = perf_counter()
    nine = Nine() if order == 9 else None
    init = dict(nine_s=perf_counter()-t, nine_mem=memory()) if nine else {}
    h = Band(order=order, nine=nine)
    init.update(total_s=perf_counter()-t, **memory())
    print("init", init, flush=True)
    return h, init


def size(h, ids):
    out = []
    for level in (0, 1):
        dims = Counter(h.pool[i][1].dim for i in ids if h.pool[i][0] == level)
        out.append(dict(count=sum(dims.values()), dims=dict(sorted(dims.items())),
                        triangle=sum(n*d*(d+1)//2 for d, n in dims.items())))
    return out


@cache
def tangent(y):
    return float(max(F(1, 100), F(y, 1000).limit_denominator(100)))


def separate(data, x, t, hi, seed, limit=3, starts=8):
    """Multi-start box coordinate descent, then rescore rounded signs and eta."""
    rng = np.random.default_rng(seed)
    out = []
    for (r, g), (keys, m, e) in data.items():
        if r < 6:
            continue
        n = len(keys)
        M = (m @ x).reshape(n, n)
        mass = M.sum()
        if mass < 1.e-7:
            continue
        E = (e @ x).reshape(n, n) / mass
        M /= mass
        d = (E - hi*M).sum(axis=1)
        eta = np.tile([.012, .025, .04, .055, .07, .09, .12, .16, .22, .32], starts)
        z = rng.choice([-1., 1.], size=(n, len(eta)))
        for step in range(27):
            if step >= 9 and step % 3 == 0:
                eta = np.sqrt(np.maximum(.0001, ((M @ z)*z).sum(axis=0)))
            w = (hi-8*t)/eta - 8*t
            for i in rng.permutation(n):
                diag = E[i, i] + w*M[i, i]
                off = E[i] @ z + w*(M[i] @ z) + d[i] - diag*z[i]
                z[i] = np.clip(-off/np.maximum(diag, 1.e-14), -1, 1)
        signs = np.unique(np.rint(z.T*10).astype(int), axis=0)
        z = signs.T / 10
        v = ((M @ z)*z).sum(axis=0)
        y = np.clip(np.rint(1000*np.sqrt(np.maximum(0, v))), 10, 1000).astype(int)
        eta = np.array([tangent(int(j)) for j in y])
        val = ((E @ (z+1))*(z+1)).sum(axis=0) - 2*hi*(M @ z).sum(axis=0)
        val += (hi-8*t)*(eta+v/eta) - 8*t*(1+v)
        # Ignore equal-value siblings (usually root automorphisms).
        keep = []
        for j in np.argsort(val):
            if val[j] >= -1.e-7 or len(keep) == limit:
                break
            if not keep or keep[-1]-val[j] < -1.e-9:
                keep.append(val[j])
                out.append((float(val[j]), (r, g, tuple(signs[j].tolist()), int(y[j]))))
    return sorted(out)


def cuts_from(name):
    path = OUT / (name+".json.gz")
    if not path.exists():
        path = ROOT / "round2" / (name+".json.gz")
    d = read(path)
    return [(r, g, z if isinstance(z, int) else tuple(z), y)
            for r, g, z, y in d["cuts"] + d.get("extra", [])]


def system(h, lo, hi, t, ids, cuts):
    return h.system(lo, hi, t, ids, [c for c in cuts if c[0] <= 6],
                    [c for c in cuts if c[0] == 7])


def numeric(h, s, threads=1, eps=1.e-8, reference=None):
    """Band.optimize's max-min problem with iteration and Newton diagnostics."""
    import clarabel as cl
    a = s.ge[s.start:]
    scale = abs(a).max(axis=1).toarray().ravel()
    def at(point):
        values = [terms(h.data, cut, s.hi)[1] @ point[:410] for cut in s.cuts]
        values.extend(terms(h.nine.data, cut, s.hi)[1] @ point[410:] for cut in s.extra)
        return np.array(values)*s.target.denominator

    original = scale
    if reference is not None:
        scale = np.maximum(scale*1.e-4, at(reference))
    num = SimpleNamespace(**vars(s))
    num.ge, num.cost, num.denoms = s.ge[:s.start], a.toarray(), scale
    A, b, c, cones, _, _ = canonical(num, "clarabel")
    cs = [cl.ZeroConeT(cones["z"]), cl.NonnegativeConeT(cones["l"])]
    cs.extend(cl.PSDTriangleConeT(d) for d in cones["s"])
    cfg = cl.DefaultSettings()
    cfg.max_threads, cfg.verbose, cfg.max_iter = threads, False, 70
    cfg.tol_gap_abs = cfg.tol_gap_rel = cfg.tol_feas = eps
    start = perf_counter()
    solver = cl.DefaultSolver(sp.csc_matrix((len(c), len(c))), c, A, b, cs, cfg)
    sol = solver.solve()
    dt = perf_counter()-start
    x, y = np.array(sol.x[:-1]), np.array(sol.z)
    P, D = -sol.obj_val, -sol.obj_val_dual
    offset = cones["z"] + len(x) + s.start
    weights = y[offset:offset+len(scale)]
    # For a stable active set, dP/dT = -sum dual_i * q * B_i(x)/scale_i.
    # Use it only to choose where to solve next.
    slopes = at(x)
    slope = weights @ (slopes/scale)
    # Band.recover divides by original, so undo numerical rescaling.
    weights *= original/scale
    if not np.isfinite(P+D+slope) or abs(s.norm @ x-1) > .001:
        raise ArithmeticError(str(sol.status))
    beta = float(s.target) + P/slope if slope > 0 else None
    stats = dict(target=str(s.target), cuts=len(s.cuts), extra=len(s.extra),
                 status=str(sol.status), primal=P, dual=D, next_estimate=beta,
                 rp=sol.r_prim, rd=sol.r_dual, iterations=sol.iterations,
                 seconds=dt, method=solver.get_info().linsolver.name, **memory())
    stats["scaled"] = reference is not None
    stats["min_ratio"] = float(s.target) + float(np.min((a @ x)/slopes)) if min(slopes)>0 else None
    return x, y, stats


def record(h, s, y):
    cert, checked = h.recover(s, y)
    return dict(lo=str(s.lo), hi=str(s.hi), target=str(s.target), ids=s.ids,
                cuts=s.cuts, extra=s.extra, cert=cert, checked=checked)


def run(h, init, args, lo, hi):
    ids = h.select(args.d8, args.d9)
    if args.full9:
        ids = [i for i,(k,b) in enumerate(h.pool) if (b.dim <= (args.d9 if k else args.d8))]
    cuts = list(dict.fromkeys(c for name in args.seed for c in cuts_from(name)
                              if c[0] < args.order-1))
    hist = []
    name = args.name
    t = args.target
    reference = np.array(read(OUT / (args.reference+".json.gz"))["x"]) if args.reference else None
    if args.screen:
        if reference is None:
            raise ValueError("screening needs a reference")
        def score(c):
            r = c[0]
            A, B = terms(h.data if r < 7 else h.nine.data, c, hi)
            v = reference[:410] if r < 7 else reference[410:]
            m = B @ v
            return (A @ v)/m if m > 0 else -1
        cuts = sorted(cuts, key=score)[:args.screen]
    for j in range(args.rounds):
        s = system(h, lo, hi, t, ids, cuts)
        x, y, stats = numeric(h, s, args.threads, args.eps, reference)
        if args.reference:
            reference = x
        beta = stats["next_estimate"]
        print(name, j, stats, flush=True)
        if stats["dual"] < 0:
            try:
                rec = record(h, s, y)
                stats["checked"] = rec["checked"]
                print("exact", float(F(rec["checked"]["bound"])), flush=True)
                checkpoint(OUT / (name+"_cert.json.gz"), rec)
            except ValueError as err:
                stats["recovery_error"] = str(err)
                print(str(err), flush=True)
        hist.append(stats)
        checkpoint(OUT / (name+".json.gz"), dict(lo=str(lo), hi=str(hi), ids=ids,
             init=init, dimensions=size(h, ids), cuts=s.cuts, extra=s.extra,
             history=hist, x=x.tolist(), options=vars(args) | {"target": str(args.target)}))
        if j+1 == args.rounds:
            break
        if args.follow and beta:
            t = F(float(np.clip(beta+args.pad, .018, .03))).limit_denominator(3000)
        tm = perf_counter()
        if args.prune:
            offset = 1+s.eq.shape[0]+len(x)+s.start
            weights = y[offset:offset+len(cuts)]
            order = s.cuts+s.extra
            cuts = [order[i] for i in np.argsort(-weights)[:args.prune]]
        for r, data, v in [(6, h.data, x[:410])] + (
                [(7, h.nine.data, x[410:])] if args.order == 9 else []):
            found = separate(data, v, float(t), float(hi), args.rng+j, args.limit, args.starts)
            old = set(cuts)
            more = [c for _, c in found if c not in old]
            cuts.extend(more)
            stats["new"+str(r)] = len(more)
            stats["worst"+str(r)] = found[0][0] if found else None
        stats["separation_s"] = perf_counter()-tm
        print("added", stats.get("new6"), stats.get("new7"), stats["separation_s"], flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("name")
    ap.add_argument("order", type=int, choices=[8, 9])
    ap.add_argument("interval", help="lo or lo,hi, optionally joining cases with +")
    ap.add_argument("--seed", nargs="+", default=["obstruction43"])
    ap.add_argument("--target", type=F, default=TARGETS[0])
    ap.add_argument("--d8", type=int, default=38)
    ap.add_argument("--d9", type=int, default=16)
    ap.add_argument("--rounds", type=int, default=5)
    ap.add_argument("--limit", type=int, default=3)
    ap.add_argument("--starts", type=int, default=8)
    ap.add_argument("--threads", type=int, default=1)
    ap.add_argument("--rng", type=int, default=128)
    ap.add_argument("--eps", type=float, default=1.e-8)
    ap.add_argument("--follow", action="store_true", help="move T to the estimated zero plus pad")
    ap.add_argument("--reference", help="run name supplying the initial primal for row scaling")
    ap.add_argument("--prune", type=int, help="keep this many high-weight cuts before separation")
    ap.add_argument("--screen", type=int, help="start with this many low-ratio cuts at the reference")
    ap.add_argument("--full9", action="store_true", help="include roots with >48 patterns")
    ap.add_argument("--pad", type=float, default=2.e-6)
    args = ap.parse_args()
    if min(args.starts, args.rounds, args.limit, args.threads) < 1:
        ap.error("starts, rounds, limit and threads must be positive")
    if not args.name.isidentifier():
        ap.error("use a simple identifier for the run name")
    if any(n is not None and n < 1 for n in (args.prune, args.screen)):
        ap.error("screen and prune counts must be positive")
    OUT.mkdir(exist_ok=True)
    h, init = build(args.order)
    for part in args.interval.split("+"):
        endpoints = list(map(F, part.split(",")))
        if len(endpoints) > 2:
            ap.error("expected a point or two interval endpoints")
        opts = argparse.Namespace(**vars(args))
        if "+" in args.interval:
            opts.name += part.replace(".", "").replace(",", "_").replace("/", "of")
            opts.interval = part
        run(h, init, opts, endpoints[0], endpoints[-1])


if __name__ == "__main__":
    main()
