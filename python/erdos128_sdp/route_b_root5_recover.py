"""Compress search checkpoints and test the result with the integer replay."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path

import numpy as np

from .certificate import read, require, save
from .route_b import system
from .route_b_root5 import factors, normalized, project, projected_system
from .route_b_root5_replay import OUT, tables, upper


def load(h, src):
    """Translate the search's optional family order to stable replay ids."""
    d = read(src)
    mapping = list(range(h.base))
    for r in d["roots"]:
        mapping.extend(i for i in range(h.base, len(h.pool)) if h.pool[i][1].root[0] == r)
    ids = [mapping[i] for i in d["ids"]]
    basis = {mapping[i]: np.array(v, np.int64) for i, v in d["basis"]}
    return d, ids, basis


def weights(s, y):
    """Undo scalar scaling. Marginal multipliers vanish under substitution."""
    a = s.eq[410:]
    eq = y[411:411+a.shape[0]]
    start = 1+s.eq.shape[0]+s.engine.size
    ge = np.maximum(0., y[start:start+s.ge.shape[0]])
    for m, vals in [(a, eq), (s.ge, ge)]:
        if m.shape[0]:
            vals /= abs(m).max(axis=1).toarray().ravel()
    return eq, ge


def correction(a, slack, residual, drive=False):
    """Least-norm stationarity correction, leaving the common slack free."""
    normal = a.T @ a
    diag = np.diag_indices(len(slack))
    normal[diag] += slack**2
    normal[diag] += 1.e-14*np.maximum(normal[diag], 1.e-6)
    z, shift = np.linalg.solve(normal, np.column_stack((-residual, np.ones(len(slack))))).T
    common = sum(z)
    if drive:
        print("linearized", -common/sum(shift), common, flush=True)
        # Follow the uniform descent direction with a bounded step.
        common -= np.clip(common - 1.e-6*sum(shift), -4.e6, 0)
    return z - shift*(common/sum(shift))


def rebalance(values, slack, target, free):
    """Correct stationarity by small *relative* changes in ray weights.

    Include the implicit nonnegative-variable rays as a diagonal term.
    Regularize the normal equations and clip every positive multiplier.
    This is numerical search only, including when the residual looks tiny.
    """
    weights = np.ones(len(values))
    for _ in range(6):
        residual = values.sum(axis=0) + slack
        residual -= residual.mean()
        if max(abs(residual)) < target*.05:
            break
        z = correction(values, slack, residual)
        step = 1 + values @ z
        step[free:] = np.maximum(step[free:], 0.)
        slack *= np.maximum(1+slack*z, 0.)
        weights *= step
        values *= step[:, None]
    return weights


def expand(h, s, basis, f, x, grow):
    """Extend an active direction toward the residual M(x) v."""
    for j, i in enumerate(s.ids):
        if i not in basis or i not in f:
            continue
        b = h.pool[i][1]
        v = normalized(basis[i])
        m = (b.counts @ x).reshape(b.dim, b.dim)
        w, u = np.linalg.eigh(m)
        residual = ((f[i] @ v @ u)*(w/(abs(w)+abs(w[0])*.25))) @ u.T
        residual -= (residual @ v.T) @ np.linalg.solve(v @ v.T, v)
        dirs = np.linalg.svd(residual, full_matrices=False)[2]
        rows = list(basis[i])
        for r in [*dirs, *u.T[:2*grow]]:
            if len(rows) >= len(v)+grow:
                break
            q = normalized(np.array(rows))
            r = r-q.T @ np.linalg.lstsq(q.T, r, rcond=None)[0]
            if np.linalg.norm(r) > 1.e-5:
                rows.append(np.rint(r*(2048/max(abs(r)))).astype(np.int64))
        basis[i] = np.array(rows)
        s.engine.blocks[j] = (1, project(b, basis[i]))
        f[i] = np.pad(f[i], ((0, 0), (0, len(rows)-len(v))))


def polish(h, s, values, eq, ge, sos, labels, slack, sizes, growth):
    """Drop weak rays and adjust surviving factors by Gauss-Newton steps."""
    ncuts, nsos = sizes
    a, b = len(eq)+s.start, len(eq)+len(ge)
    norm = np.max(abs(values), axis=1)
    selected = np.r_[np.arange(a), a+np.argsort(-norm[a:b])[:ncuts]]
    rows = values[selected]
    arms = defaultdict(list)
    for pos in np.argsort(-norm[b:])[:nsos]:
        i, j = labels[pos]
        arms[i].append(j)
    factors = {i: sos[i][js] for i, js in arms.items()}
    maps = {}
    if growth:
        basis, x, grow = growth
        expand(h, s, basis, factors, x[410:], grow)
        for i, (level, blk) in zip(s.ids, s.engine.blocks):
            if i not in factors:
                continue
            part = x[410:] if level else x[:410]
            m = (blk.counts @ part).reshape(blk.dim, blk.dim)/s.engine.layers[level].denom
            w, u = np.linalg.eigh(m)
            norms = np.linalg.norm(factors[i], axis=1)
            maps[i] = (u, np.sqrt(1.e-7/(abs(w)+1.e-9+1.e-7/(norms[:, None]**2+1.e-9))))
    blocks = dict(zip(s.ids, s.engine.blocks))
    weights = np.ones(len(selected))
    for iteration in range(40 if growth else 6):
        total = rows.sum(axis=0)
        tangent = [rows]
        scales = {}
        for i, f in factors.items():
            level, block = blocks[i]
            d = block.dim
            # d(f M f^t) = 2 df M f^t. Both flag orders are present.
            m = block.counts.reshape((d, -1))
            jac = (f @ m).reshape(len(f)*d, -1) / s.engine.layers[level].denom
            if not level:
                jac = (jac @ h.nine.proj)/9
            total += f.ravel() @ jac
            if growth:
                u, scale = maps[i]
                jac = (u.T @ jac.reshape(len(f), d, -1)).reshape(len(f)*d, -1)
                jac *= 2*scale.reshape(-1, 1)
            else:
                scales[i] = np.linalg.norm(f, axis=1, keepdims=True)/np.sqrt(d)
                jac *= np.repeat(2*scales[i], d, axis=0)
            tangent.append(jac)
        print("polish", iteration, max(total), flush=True)
        if max(total) < 0:
            multipliers = np.zeros(b)
            multipliers[selected] = weights
            return eq*multipliers[:len(eq)], ge*multipliers[len(eq):], factors
        residual = total+slack
        z = correction(np.vstack(tangent), slack, residual if growth else residual-residual.mean(),
                       bool(growth) and iteration < 35)
        step = 1+rows @ z
        step[len(eq):] = np.maximum(0., step[len(eq):])
        slack *= np.maximum(0., 1+slack*z)
        rows *= step[:, None]
        weights *= step
        for (i, f), jac in zip(factors.items(), tangent[1:]):
            if growth:
                u, scale = maps[i]
                f += ((jac @ z).reshape(f.shape)*scale) @ u.T
            else:
                f += scales[i]*(jac @ z).reshape(f.shape)
    raise ValueError("no strict polish")


def trim(h, s, y, fraction, price=None, thin=False, growth=None, hi=None):
    """Greedy contribution deletion with a shared column budget."""
    eq, ge = weights(s, y.copy())
    goal = y[0]
    if price or hi is not None:
        target, goal = price or (s.target, 1.e-6)
        if hi is None:
            hi = s.hi
        else:
            require(s.lo < s.hi and s.lo < hi, "repricing requires a nontrivial interval")
        new = system(h, s.lo, hi, target, s.ids, s.cuts+s.extra)
        if hi != s.hi:
            # Density rows get independent gcd reductions. Preserve their
            # solver scales and compensate for the common split denominator.
            require(s.start == new.start, "changed density row count")
            def scales(m):
                return abs(m.ge[:m.start]).max(axis=1).toarray().ravel()
            ge[:s.start] *= scales(s)/scales(new)
            ge[s.start:] *= s.hi.denominator/hi.denominator
        ge[s.start:] *= s.target.denominator/target.denominator
        s.ge, s.target, s.hi = new.ge, target, hi
    labels, parts = [], []
    for m, vals in [(s.eq[410:], eq), (s.ge, ge)]:
        if len(vals):
            a = m.multiply(vals[:, None]).tocsr()
            parts.append((a[:, 410:]+(a[:, :410]@h.nine.proj)/9).toarray())
    sos = factors(s, y)
    for i, (level, b) in zip(s.ids, s.engine.blocks):
        v = sos[i]
        a = np.einsum("ij,ik->ijk", v, v).reshape(len(v), -1) @ b.counts
        a /= s.engine.layers[level].denom
        parts.append(a if level else (a @ h.nine.proj)/9)
        labels.extend((i, j) for j in range(len(v)))
    values = np.vstack(parts)
    del parts
    total = values.sum(axis=0)
    print("unrounded max", max(total), flush=True)
    if goal > 0 or growth:
        off = 1+s.eq.shape[0]
        p = y[off:off+s.engine.size]
        slack = p[410:]+(p[:410] @ h.nine.proj)/9
        if thin:
            return polish(h, s, values, eq, ge, sos, labels, slack, thin, growth)
        scale = rebalance(values, slack, goal, len(eq))
        eq *= scale[:len(eq)]
        ge *= scale[len(eq):len(eq)+len(ge)]
        for w, (i, j) in zip(scale[len(eq)+len(ge):], labels):
            sos[i][j] *= np.sqrt(w)
        total = values.sum(axis=0)
        print("rebalanced max", max(total), flush=True)
    require(max(total) < 0, "no strict upper at this target")
    ceiling = max(total) * fraction
    keep = np.any(values, axis=1)
    for i in np.argsort(np.max(abs(values), axis=1)):
        if np.max(total-values[i]) < ceiling:
            total -= values[i]
            keep[i] = False
    eq *= keep[:len(eq)]
    ge *= keep[len(eq):len(eq)+len(ge)]
    live = defaultdict(list)
    for use, (i, j) in zip(keep[len(eq)+len(ge):], labels):
        if use:
            live[i].append(sos[i][j])
    return eq, ge, live


def pack(s, basis, selected, D):
    eq, ge, live = selected
    cuts, extra, scalar, squares = [], [], [], []
    for i, w in enumerate(ge):
        z = round(float(w)*D*D)
        if not z:
            continue
        j = i
        if i >= s.start:
            j = s.start+len(cuts)+len(extra)
            if i-s.start < len(s.cuts):
                cuts.append(s.cuts[i-s.start])
            else:
                extra.append(s.extra[i-s.start-len(s.cuts)])
        scalar.append([j, z])
    for i, rows in live.items():
        a = np.asarray(rows)
        if i in basis:
            a = a / np.linalg.norm(basis[i], axis=1)
        z = [[round(float(x)*D) for x in v] for v in a]
        z = [v for v in z if any(v)]
        if z:
            squares.append([i, z])
    cert = dict(D=D, eq=[[410+i, round(float(w)*D*D)] for i, w in enumerate(eq)
                         if round(float(w)*D*D)], ge=scalar, cost=[], sos=squares)
    return dict(lo=str(s.lo), hi=str(s.hi), target=str(s.target), cuts=cuts, extra=extra,
                basis=[[i, v.tolist()] for i, v in basis.items() if i in live], cert=cert)


def recover(h, src, fraction=.45, powers=(11, 12, 13), pad=None, thin=False, grow=0,
            target=None, new_hi=None):
    d, ids, basis = load(h, src)
    lo, hi, t = (F(d[k]) for k in ("lo", "hi", "target"))
    s = projected_system(h, lo, hi, t, ids, d["cuts"], basis)
    price = None
    if target is not None:
        price = target, 1.e-6
    elif pad is not None:
        last = d["history"][-1]
        estimate = last["next_estimate"]
        # Nearest rounding can go below the estimate near a low-denominator
        # target such as 1/43. Round the padded value up instead.
        target = min(F(int(np.ceil((estimate+pad)*q)), q) for q in range(1, 3001))
        slope = last["primal"]/(estimate-float(t))
        price = target, slope*(float(target)-estimate)+last["primal"]-last["dual"]
    growth = (basis, np.array(d["x"]), grow) if grow else None
    selected = trim(h, s, np.asarray(d["y"]), fraction, price, thin, growth, new_hi)
    for power in powers:
        result = pack(s, basis, selected, 10**power)
        try:
            result["checked"] = upper(h, result)
        except ValueError as err:
            print("rejected", power, err, flush=True)
            continue
        print(src, power, result["checked"], float(F(result["checked"]["bound"])), flush=True)
        return result
    raise ArithmeticError("no checked recovery")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("sources", nargs="+", help="name=checkpoint.json.gz")
    ap.add_argument("--fraction", type=float, default=.45)
    ap.add_argument("--powers", type=int, nargs="+", default=[11, 12, 13])
    ap.add_argument("--pad", type=float, help="reprice at the estimated zero plus this margin")
    ap.add_argument("--thin", type=int, nargs=2, metavar=("CUTS", "FACTORS"))
    ap.add_argument("--grow", type=int, default=0)
    ap.add_argument("--target", type=F)
    ap.add_argument("--hi", type=F, help="reprice an interval checkpoint at a different upper endpoint")
    args = ap.parse_args()
    if args.grow < 0 or (args.grow and not args.thin) or (args.thin and min(args.thin) < 1):
        ap.error("use positive support sizes with --grow")
    if args.target and args.pad is not None:
        ap.error("choose a target or a pad")
    h = tables()
    OUT.mkdir(exist_ok=True)
    for pair in args.sources:
        name, src = pair.split("=")
        require(name.isidentifier(), "invalid name")
        result = recover(h, Path(src), args.fraction, args.powers, args.pad, args.thin,
                         args.grow, args.target, args.hi)
        save(OUT/(name+"_upper.json.gz"), result)


if __name__ == "__main__":
    main()
