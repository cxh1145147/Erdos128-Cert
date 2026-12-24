"""Replay all Route B integer evidence, independent of Clarabel and floating solutions."""
import argparse
from collections import Counter
from fractions import Fraction as F
from math import factorial, lcm

import numpy as np

from .band import Band
from .certificate import read, require
from .colored_flags import graphs
from .export_lean import scale
from .primal import product
from .profile import terms
from .replay import verify_point
from .route_b import ROOT, OUT, TARGETS, size, cuts_from
from .route_b_cover import TARGET
from .route_b_point import check_point, five_row


GRID = (
    (".215", ".215", "b2_215", None),
    (".280", ".280", "s9_280", "p9_280"),
    (".300", ".300", "fixpeak", "peak_point9"),
    (".305", ".305", "s9_305", "p9_305"),
    (".3125", ".3125", "s9_3125", "p9_3125"),
    (".340", ".340", "s9_340", "p9_340"),
    (".381", ".381", "s9_381", None),
    (".300", ".305", "best9", "best_point9"),
    (".300", ".310", "wstrong9", "wide_point9"),
)


def targets(h, results):
    """Match lower and upper witnesses and demand an exact decision for every T."""
    for lo, hi, proof, point in GRID + ((".300", ".300", "b1_300", "tight8"),):
        name = proof + "_cert"
        data = read(OUT / (name+".json.gz"))
        require((F(data["lo"]), F(data["hi"])) == (F(lo), F(hi)), "wrong slice")
        upper = F(results[name]["bound"])
        lower = F(0)
        if point:
            p = read(OUT / (point+".json.gz"))
            require((p["lo"], p["hi"]) == (data["lo"], data["hi"]), "point mismatch")
            require(set(data["ids"]) <= set(p["ids"]), "weaker point cones")
            require(set(cuts_from(name)) <= set(cuts_from(point)), "missing split")
            lower = F(results[point]["min_ratio"])
            require(lower <= upper, "inconsistent bounds")
        decisions = []
        for t in TARGETS:
            if upper < t:
                # If the slope calculation crosses T, verify directly at T too.
                old = F(data["target"])
                if old > t:
                    s = h.system(F(lo), F(hi), t, data["ids"], data["cuts"], data["extra"])
                    c = data["cert"]
                    q = t.denominator
                    cert = dict(c, D=q*c["D"], eq=[[i,w*q*q] for i,w in c["eq"]],
                                ge=[[i,w*q*(q if i<s.start else old.denominator)] for i,w in c["ge"]],
                                sos=[[i, [[q*a for a in z] for z in rows]] for i,rows in c["sos"]])
                    h.verify(s, cert)
                decisions.append("upper")
            else:
                require(lower >= t, f"undecided {proof} at {t}")
                decisions.append("point")
        print(proof, *decisions)


def stress(h, results, choices):
    """Price all distinct archived splits at each of the four main rational points."""
    for name in ("tight8", "peak_point9", "best_point9", "wide_point9"):
        p = read(OUT / (name+".json.gz"))
        v = np.asarray(p["nums"], object)
        hi = F(p["hi"])
        floor = F(results[name]["min_ratio"])
        count = 0
        for c in choices:
            if c[0] == 7 and len(v) == 410:
                continue
            part, atlas = (v[410:], h.nine.data) if c[0] == 7 else (v[:410], h.data)
            a, b = terms(atlas, c, hi)
            support = np.flatnonzero(a | b)
            z = part[support]
            den = b[support].astype(object) @ z
            require(den > 0, "nonpositive slope")
            floor = min(floor, F(a[support].astype(object) @ z, den))
            count += 1
        print("Union", name, count, floor, float(floor), flush=True)
        require(floor > TARGETS[0], "additional row cuts the point at 1/43")


def five_test(h):
    row = five_row(h).astype(object)
    for name in ("peak_point9", "best_point9", "wide_point9", "narrow_point9",
                 "fixed_point9", "obstruction9", "p9_280", "p9_305", "p9_3125"):
        x = np.array(read(OUT / (name+".json.gz"))["nums"][410:], object)
        value = F(row @ x, sum(x)*h.nine.denom)
        require(value < 0, "expected the five-root square to cut "+name)
        print("Five-root square", name, float(value))


def verify(h, data):
    lo, hi, t = (F(data[k]) for k in ("lo", "hi", "target"))
    ids = data["ids"]
    require(len(set(ids)) == len(ids) and all(type(i) is int and 0 <= i < len(h.pool)
                                             for i in ids), "bad block list")
    if "nums" in data:
        checked = check_point(h, data)
    else:
        s = h.system(lo, hi, t, ids, data["cuts"], data["extra"])
        checked = h.verify(s, data["cert"])
        require(checked["columns"] == (1897 if data["extra"] else 410), "column count")
    require(checked == data["checked"], "stale exact result")
    return checked


def old_witness(raw):
    old = read(ROOT / "round2" / "obstruction43.json.gz")
    print("Round 2", verify_point(raw, old))
    s = raw.system(F(".300"), F(".305"), F(1,43), list(range(48)), old["cuts"], [])
    v = product(s.ge, np.array(old["nums"], object))
    bad = (sum(v[:s.start] < 0), sum(v[s.start:] < 0))
    require(bad == (2, 202), "unexpected old-point violations")
    print("Rejected density and profile rows on [300,305]", bad)


def quantize(h, d):
    """Test the 40-bit factor limit after clearing the scalar denominators."""
    s = h.system(F(d["lo"]), F(d["hi"]), TARGET, d["ids"], d["cuts"], [])
    for power in range(5, 9):
        cert = scale(d["cert"], 10**power)
        try:
            stats = h.verify(s, cert)
        except ValueError:
            continue
        # Same scalar normalization as export_lean.blocks, restricted to r=6.
        den = 1
        for j, w in cert["ge"]:
            endpoint, divisor = s.hi, 1
            if j < s.start:
                endpoint = (s.lo, s.hi)[j//38]
                _, m, e = h.data[6, graphs(6)[j % 38]]
                v = endpoint.denominator*e.sum(axis=0)-endpoint.numerator*m.sum(axis=0)
                divisor = int(np.gcd.reduce(np.asarray(v).ravel()))
            den = lcm(den, F(w*40320*endpoint.denominator, 1000*divisor).denominator)
        factor = next(i for i in range(1, den+1) if not i*i % den)
        peak = max(abs(x)*factor for _, rows in cert["sos"] for row in rows for x in row)
        return power, stats["max_coeff"], factor, peak.bit_length()
    raise ArithmeticError("no smaller scale found")


def footprint(h):
    """Compare event and nonzero counts, folding unordered pairs as in export_lean."""
    nraw, merged, maxmult, maxloc, maxentries = [], [], [], [], []
    by_root = Counter()
    raw_dims = {b.root[:2]: b.dim for b in h.raw}
    for data, r in ((h.data, 6), (h.nine.data, 7)):
        columns = 410 if r == 6 else 1897
        raw = np.zeros(columns, np.int64)
        records = np.zeros(columns, np.int64)
        mult = 0
        for (k, g), (keys, m, e) in data.items():
            if k != r:
                continue
            raw += np.asarray(m.sum(axis=0)).ravel()//2
            d = len(keys)
            raw_dims[r,g] = d
            u, v = np.triu_indices(d)
            for t in (e, m-e):
                z = t[u*d+v].tocsr()
                z.eliminate_zeros()
                by_root[r,g] += z.nnz
                records += np.bincount(z.indices, minlength=columns)
                # A diagonal event is counted in both orders in the histogram.
                weights = z.data//np.repeat(1+(u == v).astype(int), np.diff(z.indptr))
                mult = max(mult, int(max(weights)))
        if r == 6:
            for b in h.raw:
                k = b.root[0]
                if k == 6:
                    continue
                raw += np.asarray(b.counts.sum(axis=0)).ravel()//(2*factorial((8-k)//2)**2)
                u, v = np.triu_indices(b.dim)
                records += np.bincount(b.counts[u*b.dim+v].indices, minlength=columns)
        nraw.append(int(raw.sum()))
        merged.append(int(records.sum()))
        maxmult.append(mult)
        maxloc.append(int(max(raw)))
        maxentries.append(int(max(records)))
    require(nraw[0] == 988416 and merged[0] == 221790, "order-eight trace count")
    def terms_in(data):
        return sum(by_root[r,g] for r,g,_,_ in data["cuts"]+data["extra"])
    narrow = read(OUT / "best9_trim.json.gz")
    entries = sum(raw_dims[h.pool[narrow["ids"][i]][1].root[:2]]*len(rows)
                  for i, rows in narrow["cert"]["sos"])
    print("Narrow lifted factor entries and split evaluations", entries, terms_in(narrow))
    print("Cover split evaluations", sum(terms_in(read(p)) for p in OUT.glob("cover_*.json.gz")))
    return dict(raw=nraw, weighted=merged, max_mult=maxmult, max_raw=maxloc,
                max_weighted=maxentries, marginal_nnz=h.nine.proj.nnz,
                gram_entries=[sum(b.dim**2 for b in h.raw),
                              sum(len(keys)**2 for keys, _, _ in h.nine.data.values())])


def replay(union=False):
    h = Band(order=9)
    raw = Band(h.raw, h.data, order=8, original=True)
    old_witness(raw)
    print("Replay work estimates", footprint(h))
    for a, b in [(28,32), (38,20), (38,30), (58,48)]:
        print("select", a, b, size(h, h.select(a,b)))
    print("all", size(h, range(len(h.pool))))
    end, totals, powers, bounds = F(".221"), Counter(), Counter(), []
    for path in sorted(OUT.glob("cover_*.json.gz")):
        d = read(path)
        require(F(d["lo"]) == end < F(d["hi"]) and F(d["target"]) == TARGET, "gap or wrong T")
        end = F(d["hi"])
        require(d["original"] and not d["extra"] and all(c[0] == 6 for c in d["cuts"]), "cover model")
        stats = verify(raw, d)
        power, worst, factor, bits = quantize(raw, d)
        require(bits <= 40, "factor width")
        powers[power] += 1
        bounds.append(F(stats["bound"]))
        totals.update({k:stats[k] for k in ("factors", "scalar", "blocks", "columns")})
        print(path.name, stats["max_coeff"], power, worst, factor, bits)
    require(end == F(".377"), "incomplete cover")
    print("Cover", len(bounds), TARGET, totals, powers, max(bounds))
    results, choices = {}, set()
    for path in sorted(OUT.glob("*.json.gz")):
        if union:
            choices.update(cuts_from(path.name.split(".")[0]))
        if path.name.startswith("cover_"):
            continue
        d = read(path)
        if "nums" not in d and "cert" not in d:
            continue
        result = verify(h, d)
        print(path.name, result, flush=True)
        results[path.name.split(".")[0]] = result
    targets(h, results)
    five_test(h)
    if union:
        stress(h, results, choices)
    print("Replayed", len(results), "probe files and", len(bounds), "cover slices")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--union", action="store_true", help="also price every archived split")
    replay(parser.parse_args().union)
