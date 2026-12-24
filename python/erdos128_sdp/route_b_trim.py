"""Remove small scalar and Gram contributions from an order-nine interval proof.

Only the final integer verification is authoritative. Row numbers refer to the
repacked lists in the output, with the density prefix unchanged.
"""
import argparse
from collections import defaultdict
from fractions import Fraction as F

import numpy as np

from .certificate import read, require, save
from .export_lean import scale
from .route_b import OUT, build


def trim(h, d):
    lo, hi, t = (F(d[k]) for k in ("lo", "hi", "target"))
    ids = d["ids"]
    s = h.system(lo, hi, t, ids, d["cuts"], d["extra"])
    c = d["cert"]
    check = h.verify(s, c)
    require(lo < hi and not c["eq"] and check["columns"] == 1897, "need an interval proof")
    den = float(c["D"])
    labels = []
    vectors = []
    for k, rows in c["sos"]:
        level, block = s.engine.blocks[k]
        factors = np.array(rows, float)/den
        outer = np.einsum("ij,ik->ijk", factors, factors)
        rays = (outer.reshape(len(rows), -1) @ block.counts)/s.engine.layers[level].denom
        if not level:
            rays = (rays @ h.nine.proj)/9
        labels.extend((k, r) for r in rows)
        vectors.extend(rays)
    for j, w in c["ge"]:
        a = s.ge.getrow(j).toarray().ravel().astype(float)
        vectors.append((a[410:]+a[:410] @ h.nine.proj/9)*(w/den**2))
        labels.append((-1, (j,w)))
    values = np.array(vectors)
    total = values.sum(axis=0)
    require(max(total) < 0, "inaccurate floating sum")
    # A small residual guard allows a separate integer requantization test.
    ceiling = max(total)/5
    keep = np.ones(len(labels), bool)
    for i in np.argsort(np.max(abs(values), axis=1)):
        if np.max(total-values[i]) < ceiling:
            total -= values[i]
            keep[i] = False
    blocks = defaultdict(list)
    ge = []
    indices = []
    for use, (k, row) in zip(keep, labels):
        if not use:
            continue
        if k >= 0:
            blocks[k].append(row)
        else:
            i,w = row
            if i >= s.start:
                indices.append(i-s.start)
                i = s.start+len(indices)-1
            ge.append([i,w])
    require(indices == sorted(indices), "unexpected split order")
    cuts = [s.cuts[i] for i in indices if i < len(s.cuts)]
    extra = [s.extra[i-len(s.cuts)] for i in indices if i >= len(s.cuts)]
    short = h.system(lo, hi, t, ids, cuts, extra)
    small = dict(c, ge=ge, sos=list(blocks.items()))
    for power in range(8, 14):
        cert = scale(small, 10**power)
        try:
            checked = h.verify(short, cert)
        except ValueError:
            continue
        return dict(lo=str(lo), hi=str(hi), target=str(t), ids=ids, cuts=cuts, extra=extra,
                    cert=cert, checked=checked)
    raise ArithmeticError("pruning lost strict negativity")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("names", nargs="+")
    args = ap.parse_args()
    h, _ = build(9)
    for name in args.names:
        d = trim(h, read(OUT / (name+"_cert.json.gz")))
        save(OUT / (name+"_trim.json.gz"), d)
        print(name, d["cert"]["D"], d["checked"], flush=True)


if __name__ == "__main__":
    main()
