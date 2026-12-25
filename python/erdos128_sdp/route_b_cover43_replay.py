"""Replay the closed 1/43 cover using only the integer flag and split tables.

Block numbers are local to the tier. Order eight uses the 48 raw blocks.
Both order-nine tiers use Band's 574 standard block numbers. The last tier
also permits the 18 raw r=1,3,5 blocks in odd_blocks order. Any projected
odd factors have already been lifted to raw integer coordinates on disk.
"""
from fractions import Fraction as F
from pathlib import Path

import numpy as np

from .band import Band
from .certificate import read, require
from .colored_flags import Block
from .eight import transforms
from .odd_flags import odd_blocks

OUT = Path(__file__).with_name("evidence") / "cover43"
LEFT, RIGHT, TARGET = F(221, 1000), F(377, 1000), F(1, 43)
TIERS = ("order8", "order9_r7", "order9_odd")


def endpoints(data):
    require(data["tier"] in TIERS, "unknown tier")
    require(data["target"] == "1/43", "wrong target")
    require(all(type(data[k]) is str for k in ("lo", "hi")), "rational strings required")
    lo, hi = F(data["lo"]), F(data["hi"])
    require(0 < lo < hi <= F(1, 2), "invalid interval")
    return lo, hi


def coverage(intervals):
    """Check a left-to-right chain of closed intervals, including both ends."""
    require(intervals and intervals[0][0] <= LEFT, "missing left endpoint")
    for lo, hi in intervals:
        require(lo < hi, "empty or reversed slice")
    for (lo, hi), (a, b) in zip(intervals, intervals[1:]):
        require(lo <= a and hi <= b, "out-of-order slices")
        require(a <= hi, f"uncovered gap ({hi}, {a})")
    require(intervals[-1][1] >= RIGHT, "missing right endpoint")


class Replay:
    def __init__(self):
        self.band9 = Band(order=9)
        self.band8 = Band(self.band9.raw, self.band9.data, order=8, original=True)
        roots = [Block((r, g, (0,)*r), len(keys), keys, m)
                 for (r, g), (keys, m, _) in self.band9.nine.data.items()]
        # Only used for reporting raw sizes. Verification evaluates the
        # equivalent signed sums in the standard Band histograms.
        self.lifts = [u.toarray().astype(object)
                      for b in self.band9.raw + roots for u in transforms(b)]
        self.base = len(self.band9.pool)
        self.band9.pool.extend((1, b) for b in odd_blocks(self.band9.nine))
        require(len(self.band8.pool) == 48 and self.base == len(self.lifts) == 574
                and len(self.band9.pool) == 592, "unexpected flag atlas")

    def check(self, data):
        lo, hi = endpoints(data)
        tier = data["tier"]
        small = tier == "order8"
        h = self.band8 if small else self.band9
        count = self.base if tier == "order9_r7" else len(h.pool)
        cuts, extra, cert = data["cuts"], data["extra"], data["cert"]
        require(set(data) == {"tier", "lo", "hi", "target", "cuts", "extra", "cert", "checked"},
                "unexpected proof fields")
        require(set(cert) == {"D", "ge", "sos", "eq", "cost"}
                and type(cert["D"]) is int and cert["D"] > 0
                and cert["eq"] == cert["cost"] == [], "unexpected multiplier")
        require(not (small and extra), "upper split at order eight")
        for rows, r in ((cuts, 6), (extra, 7)):
            for k, mask, _, _ in rows:
                require(type(k) is int and k == r and type(mask) is int, "invalid split root")
        # Band builds density rows and validates signs and tangent parameters.
        # At q=43 and endpoint denominators <=1000, 43*A-B fits int64
        # (|A|, |B| <= 32*1000*10^6*9!). Multipliers, Gram products and
        # column sums use unbounded integers.
        system = h.system(lo, hi, TARGET, list(range(count)), cuts, extra)
        require(system.start == (76 if small else 290), "wrong density prefix")
        ge = cert["ge"]
        require(ge and all(type(i) is int and type(w) is int and w > 0 for i, w in ge),
                "invalid scalar")
        indices = [i for i, _ in ge]
        splits = [i for i in indices if i >= system.start]
        require(indices == sorted(set(indices))
                and splits == list(range(system.start, system.ge.shape[0])),
                "missing or repeated row")
        seen = set()
        roots = set()
        entries = bits = 0
        for i, rows in cert["sos"]:
            require(type(i) is int and 0 <= i < count and i not in seen, "invalid block")
            seen.add(i)
            b = h.pool[i][1]
            roots.add(b.root[0])
            require(rows and all(len(v) == b.dim and all(type(x) is int for x in v)
                                 and any(v) for v in rows), "invalid factor")
            raw = np.asarray(rows, object)
            if not small and i < self.base:
                raw = raw @ self.lifts[i]
            entries += raw.size
            bits = max(bits, max(abs(x).bit_length() for x in raw.flat))
        require(small or 7 in roots, "missing seven-root factors")
        require(tier != "order9_odd" or {1, 3, 5} <= roots, "missing odd factors")
        # No solver input, numerical iterates, PSD tests or claimed coefficients.
        # Band.verify forms 9*C9 + proj.T*C8 at order nine and computes
        # the first zero on lowering the target among positive-slope columns.
        result = h.verify(system, cert)
        require(result["columns"] == (410 if small else 1897)
                and result["max_coeff"] < 0, "failed strict column test")
        bound = F(result["bound"])
        require(bound < TARGET and bound + F(result["margin"]) == TARGET, "failed bound")
        require(result == data["checked"], "stale check data")
        return dict(result, lo=lo, hi=hi, tier=tier, bound=bound, entries=entries,
                    splits=len(splits), factor_bits=bits,
                    scalar_bits=max(w.bit_length() for _, w in ge))


def upward(x, digits=12):
    n = -(-x.numerator * 10**digits // x.denominator)
    return f"{n // 10**digits}.{n % 10**digits:0{digits}d}"


def main():
    files = [(read(p), p) for p in OUT.glob("*.json.gz")]
    files.sort(key=lambda item: endpoints(item[0]))
    coverage([endpoints(d) for d, _ in files])
    replay = Replay()
    print("lo hi tier columns max_coeff upper_ceil factors rows bits(F/S) exact_bound")
    results = []
    for d, path in files:
        try:
            r = replay.check(d)
        except Exception as err:
            raise ValueError(f"{path.name}: {err}") from err
        results.append(r)
        print(r["lo"], r["hi"], r["tier"], r["columns"], r["max_coeff"],
              upward(r["bound"]), r["factors"], r["scalar"],
              f"{r['factor_bits']}/{r['scalar_bits']}", r["bound"], flush=True)
    print("Verified", len(results), "slices on", LEFT, "through", RIGHT)
    for tier in (*TIERS, "Total"):
        group = [r for r in results if tier == "Total" or r["tier"] == tier]
        totals = {k: sum(r[k] for r in group)
                  for k in ("columns", "factors", "entries", "scalar", "splits")}
        print(tier, len(group), "slices", totals, "max raw factor / scalar bits",
              max((r["factor_bits"] for r in group), default=0), "/",
              max((r["scalar_bits"] for r in group), default=0))
    worst = max(results, key=lambda r: r["bound"])
    print("Weakest", worst["lo"], worst["hi"], worst["bound"], "<", TARGET,
          "margin", TARGET - worst["bound"])


if __name__ == "__main__":
    main()
