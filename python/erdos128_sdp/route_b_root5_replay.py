"""Solver-free replay of exact order-nine witnesses, including odd-root lifts."""
import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

import numpy as np
import scipy.sparse as sp

from .band import Band
from .certificate import read, require
from .colored_flags import Block
from .eight import transforms
from .linear import compact
from .odd_flags import odd_blocks, unpack
from .primal import product
from .profile import terms
from .replay import positive
from .route_b_point import check_point

OUT = Path(__file__).with_name("evidence") / "route_b_root5"
TARGETS = (F(1, 43), F(23, 1000), F(1, 44), F(1, 45))


def tables():
    h = Band(order=9)
    h.base = len(h.pool)
    h.pool.extend((1, b) for b in odd_blocks(h.nine))
    require(h.base == 574 and len(h.pool) == 592, "unexpected block order")
    return h


def one_kernel(b, rho):
    """(edge-rho) on a disjoint pair times a two-free-vertex flag."""
    p, q = rho.as_integer_ratio()
    pat, e = unpack(b.keys.astype(np.int64), 1, 4)
    flags = (0, 1, 2, 3, 6)
    cols = np.zeros((b.dim, len(flags)), np.int64)
    for i, j in combinations(range(4), 2):
        u, v = sorted({0, 1, 2, 3}-{i, j})
        key = 4*np.minimum(pat[i], pat[j])+2*np.maximum(pat[i], pat[j])+e[i, j]
        cols += (q*e[u, v]-p)[:, None] * (key[:, None] == flags)
    return cols


def cap_rows(h, cap):
    """Condition on eight positions. Each majority set is independent."""
    a, b = cap.as_integer_ratio()
    degree, sets = [], []
    for (r, _), (keys, m, e) in h.nine.data.items():
        eye = sp.eye(len(keys), dtype=np.int64)
        marginal = sp.kron(eye, np.ones((1, len(keys)), np.int64), format="csr")
        degree.append(marginal @ (a*m-b*e))
        for triple in combinations(range(r), 3):
            inside = sum((keys >> i) & 1 for i in triple) >= 2
            if inside.any():
                sets.append(sp.kron(eye, a-b*inside, format="csr") @ m)
    return [compact(sp.vstack(rows), True) for rows in (degree, sets)]


def integers(rows, d):
    require(rows and all(len(z) == d and all(type(x) is int for x in z) for z in rows),
            "invalid integer matrix")
    return np.asarray(rows, object)


def spaces(h, data):
    result = {}
    for i, v in data["basis"]:
        require(type(i) is int and h.base < i < len(h.pool) and i not in result,
                "basis id")
        result[i] = integers(v, h.pool[i][1].dim)
    return result


def upper(h, data):
    """Lift all coordinates over Z *before* forming Gram matrices."""
    lo, hi, t = (F(data[k]) for k in ("lo", "hi", "target"))
    basis = spaces(h, data)
    s = h.system(lo, hi, t, list(range(len(h.pool))), data["cuts"], data["extra"])
    cert = data["cert"]
    require(not cert["cost"] and all(i >= 410 for i, _ in cert["eq"]), "unexpected multiplier")
    raw = []
    ranks, blocks = Counter(), Counter()
    entries = peak = 0
    seen = set()
    for i, rows in cert["sos"]:
        require(type(i) is int and 0 <= i < len(h.pool) and i not in seen, "bad block id")
        seen.add(i)
        b = h.pool[i][1]
        require(i <= h.base or i in basis, "missing basis")
        if i in basis:
            z = integers(rows, len(basis[i])) @ basis[i]
        else:
            z = integers(rows, b.dim)
        raw.append([i, z.tolist()])
        entries += z.size
        peak = max(peak, max(abs(z.ravel())))
        key = str(b.root[0])
        ranks[key] += len(z)
        blocks[key] += 1
    # Band.verify multiplies the two raw tables by 9! / n!, substitutes
    # 9 p8 = proj p9, and requires every resulting coefficient to be < 0.
    result = h.verify(s, dict(cert, sos=raw))
    require(result["columns"] == 1897 and result["max_coeff"] < 0, "failed host check")
    result.update(by_root={r: [blocks[r], ranks[r]] for r in ranks},
                  entries=entries, factor_bits=int(peak).bit_length(),
                  scalar_bits=max(abs(w).bit_length() for _, w in cert["eq"]+cert["ge"]),
                  splits=sum(i >= s.start for i, _ in cert["ge"]))
    return result


def point(h, data):
    """All standard cones plus the full one-root and each declared projection."""
    basis = spaces(h, data)
    lo, hi = F(data["lo"]), F(data["hi"])
    old = dict(lo=data["lo"], hi=data["hi"], target=data["target"],
               ids=list(range(h.base)), cuts=data["cuts"], extra=data["extra"],
               nums=data["nums"], five=data.get("five", False))
    result = check_point(h, old)
    z = np.asarray(data["nums"][410:], object)
    for i in [h.base, *basis]:
        b = h.pool[i][1]
        m = product(b.counts, z).reshape(b.dim, b.dim)
        if i in basis:
            v = basis[i]
            m = (v @ m) @ v.T
        elif lo == hi:
            k = one_kernel(b, lo).astype(object)
            require(not (m @ k).any(), "one-root kernel")
            m += (k @ k.T)*sum(z)
        try:
            positive(m)
        except ValueError as err:
            raise ValueError(f"odd block {b.root[:2]}") from err
        result["blocks"] += 1
    if "cap9" in data:
        for a in cap_rows(h, F(data["cap9"])):
            require(min(product(a, z)) >= 0, "cap violation")
            result["caps"].append(a.shape[0])
    if data.get("three"):
        from .three_free import completions
        result["three"] = completions(h, data["nums"])
        require(F(result["three"]["min_ratio"]) >= F(result["min_ratio"]), "three-free cut")
    return result


def matching(u, p):
    require((u["lo"], u["hi"]) == (p["lo"], p["hi"]), "different slices")
    require(all(dict(p["basis"]).get(i) == v for i, v in u["basis"]),
            "different subspace")
    for key in ("cuts", "extra"):
        def choices(d):
            return {(r, g, z if type(z) is int else tuple(z), y) for r, g, z, y in d[key]}
        require(choices(u) <= choices(p), "missing split")
    require(F(p["checked"]["min_ratio"]) <= F(u["checked"]["bound"]), "reversed bracket")


def check_omission(h, u, p):
    """A control for one family. The original upper uses the omitted cones."""
    for key in ("lo", "hi", "cuts", "extra"):
        require(u[key] == p[key], "changed control rows or endpoints")
    other = {i: v for i, v in u["basis"] if h.pool[i][1].root[0] != 3}
    require(len(other) < len(u["basis"]) and other == dict(p["basis"]),
            "control must omit just the three-root cones")


def challenge(h, p, u):
    """Which actual factors or cuts of a stronger proof reject this point?"""
    lo, hi, t = (F(u[k]) for k in ("lo", "hi", "target"))
    require((lo, hi) == (F(p["lo"]), F(p["hi"])), "different challenge slices")
    require(F(p["checked"]["min_ratio"]) >= t, "point below challenge target")
    s = h.system(lo, hi, t, list(range(h.base)), u["cuts"], u["extra"])
    z = np.asarray(p["nums"], object)
    splits = sum(product(s.ge[s.start:], z) < 0)
    basis = spaces(h, u)
    failed = Counter()
    for i, rows in u["cert"]["sos"]:
        if i not in basis:
            continue
        b = h.pool[i][1]
        m = product(b.counts, z[410:]).reshape(b.dim, b.dim)
        v = basis[i]
        small = (v @ m) @ v.T
        f = integers(rows, len(v))
        for value in ((f @ small)*f).sum(axis=1):
            if value < 0:
                failed[b.root[0]] += 1
    require(splits or failed, "no rejecting term in strict certificate")
    return dict(target=str(t), splits=int(splits), negative_squares=dict(failed))


def footprint(h, data):
    """True raw widths after undoing even the standard involution splits."""
    if not hasattr(h, "lifts"):
        roots = [Block((r, g, (0,)*r), len(keys), keys, m)
                 for (r, g), (keys, m, _) in h.nine.data.items()]
        h.lifts = [t.toarray().astype(object) for b in h.raw+roots for t in transforms(b)]
        require(len(h.lifts) == h.base, "incomplete transforms")
        for r in (1, 3, 5):
            blocks = [b for _, b in h.pool if b.root[0] == r]
            print("Raw", r, "dimension", sum(b.dim for b in blocks), "Gram entries",
                  sum(b.dim**2 for b in blocks), "ordered nonzeros", sum(b.counts.nnz for b in blocks))
    lifts = spaces(h, data)
    counts, ranks, peak, entries = set(), Counter(), 0, 0
    for i, rows in data["cert"]["sos"]:
        z = np.asarray(rows, object)
        if i < h.base:
            z = z @ h.lifts[i]
        elif i in lifts:
            z = z @ lifts[i]
        key = h.pool[i][1].root[:2]
        counts.add(key)
        ranks[key[0]] += len(z)
        peak = max(peak, max(abs(z.ravel())))
        entries += z.size
    c = data["checked"]
    roots = Counter(r for r, _ in counts)
    print("Raw blocks/factors", [(r, roots[r], ranks[r]) for r in sorted(ranks)],
          "entries", entries, "bits", int(peak).bit_length(), c["scalar_bits"],
          "splits", c["splits"], "other scalar", c["scalar"]-c["splits"], flush=True)


def archived_ratios(h, p):
    """Evaluate the distinct legacy splits at this point's upper density."""
    from .route_b import OUT as old, cuts_from
    z = np.asarray(p["nums"], object)
    choices = {c for path in old.glob("*.json.gz") for c in cuts_from(path.name.split(".")[0])}
    for c in choices:
        v, data = (z[410:], h.nine.data) if c[0] == 7 else (z[:410], h.data)
        a, b = terms(data, c, F(p["hi"]))
        js = np.flatnonzero(a | b)
        den = b[js].astype(object) @ v[js]
        require(den > 0, "nonpositive slope in union")
        yield F(a[js].astype(object) @ v[js], den), c


def stress(h, p):
    """Optional out-of-pool diagnostics. Only integer signs count."""
    z = np.asarray(p["nums"], object)
    x = z[410:].astype(float)/sum(p["nums"][410:])
    violations = Counter()
    for i, _ in p["basis"]:
        b = h.pool[i][1]
        # Search outside V. Verify each suggested negative direction at
        # the exact point, without trusting the computed eigenvalue.
        mat = (b.counts @ x).reshape(b.dim, b.dim)
        v = np.linalg.eigh(mat)[1][:, 0]
        w = np.rint(v * (1024/max(abs(v)))).astype(np.int64)
        # Each column has mass <= 9!, so this row fits in int64.
        row = np.outer(w, w).ravel() @ b.counts
        if row.astype(object) @ z[410:] < 0:
            violations[b.root[0]] += 1
    print("Raw blocks with a rejecting integer square", dict(violations), flush=True)
    ratios = [r for r, _ in archived_ratios(h, p)]
    floor = min(F(p["checked"]["min_ratio"]), min(ratios))
    print("After adding", len(ratios), "old splits", floor, float(floor), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("names", nargs="*")
    parser.add_argument("--stress", action="store_true")
    parser.add_argument("--footprint", action="store_true")
    parser.add_argument("--challenge", nargs=2, action="append", default=[],
                        metavar=("POINT", "UPPER"), help="test another proof against a point")
    args = parser.parse_args()
    h = tables()
    names = dict.fromkeys(args.names + [s for pair in args.challenge for s in pair])
    files = [OUT/(name+".json.gz") for name in names] or sorted(OUT.glob("*.json.gz"))
    require(files, "no certificates")
    evidence = {}
    for path in files:
        d = read(path)
        lower = "nums" in d
        result = point(h, d) if lower else upper(h, d)
        require(result == d["checked"], f"stale result {path}")
        key = "min_ratio" if lower else "bound"
        value = F(result[key])
        print(path.name, key, value, float(value), result.get("max_coeff", ""), flush=True)
        evidence[path.name.split(".")[0]] = d
        if lower and args.stress:
            stress(h, d)
        if not lower and args.footprint:
            footprint(h, d)
    for name, p in evidence.items():
        if "nums" not in p:
            continue
        if "omit3" in p:
            src = p["omit3"]+"_upper"
            require(src in evidence, f"include {src} to verify control")
            check_omission(h, evidence[src], p)
            low = F(p["checked"]["min_ratio"])
            print(name, "without r=3", *("P" if low >= t else "?" for t in TARGETS))
            continue
        paired = p.get("paired", name.removesuffix("_point"))+"_upper"
        u = evidence.get(paired)
        if not names:
            require(u is not None, f"missing upper for {name}")
        if u:
            matching(u, p)
            low, high = F(p["checked"]["min_ratio"]), F(u["checked"]["bound"])
            print(name, *("U" if high < t else "P" if low >= t else "?" for t in TARGETS))
    for p, u in args.challenge:
        print(p, "against", u, challenge(h, evidence[p], evidence[u]))
    print("Verified", len(files), "files")


if __name__ == "__main__":
    main()
