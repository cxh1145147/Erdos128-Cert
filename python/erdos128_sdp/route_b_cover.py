"""Intermediate order-eight fallback. Reuse the raw-block LP and check every column."""
import argparse
from fractions import Fraction as F

from .band import Band
from .certificate import save
from .reduce8 import dictionary, package, sparsify
from .route_b import OUT, build, cuts_from, numeric, separate

TARGET = F(5, 211)
KNOTS = (221, 270, 285, 292, 297, 301, 305, 310, 315, 322, 330, 340, 352, 370, 377)
SEED = ("wide8", "b1_221", "b1_260", "b1_280", "b1_300", "b1_310",
        "b1_320", "b1_340", "b1_360", "b1_377")


def search(h, original, index, a, b):
    lo, hi = F(a, 1000), F(b, 1000)
    cuts = list(dict.fromkeys(c for name in SEED for c in cuts_from(name) if c[0] == 6))
    history = []
    for j in range(2):
        s = h.system(lo, hi, TARGET, h.select(58), cuts, [])
        x, y, stats = numeric(h, s, eps=3.e-9)
        history.append(stats)
        print(a, b, stats, flush=True)
        if stats["dual"] < 0:
            try:
                d = package(s, sparsify(h, s, y, index))
                ids = list(range(len(original.raw)))
                raw = original.system(lo, hi, TARGET, ids, d["cuts"], [])
                d.update(checked=original.verify(raw, d["cert"]), history=history,
                         ids=ids, extra=[], original=True)
                print("verified", a, b, d["checked"], flush=True)
                save(OUT / f"cover_{a}_{b}.json.gz", d)
                return
            except (ArithmeticError, ValueError) as err:
                print(err, flush=True)
        if stats["primal"] > .00004 and b-a > 2:
            break
        more = separate(h.data, x, float(TARGET), float(hi), 118+j, 6, 20)
        cuts = list(dict.fromkeys(cuts + [c for _, c in more]))
    if b-a <= 1:
        raise ArithmeticError((a,b))
    mid = (a+b)//2
    search(h, original, index, a, mid)
    search(h, original, index, mid, b)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--shard", type=int, default=0)
    ap.add_argument("--parts", type=int, default=1)
    args = ap.parse_args()
    h, _ = build(8)
    original = Band(h.raw, h.data, order=8, original=True)
    index = dictionary(h.raw)
    for i, (a,b) in enumerate(zip(KNOTS, KNOTS[1:])):
        if i % args.parts == args.shard:
            search(h, original, index, a, b)


if __name__ == "__main__":
    main()
