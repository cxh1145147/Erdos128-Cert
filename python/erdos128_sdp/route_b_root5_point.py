"""Seek strictly positive integer primal witnesses for the projected models."""
import argparse
from fractions import Fraction as F
from pathlib import Path

import numpy as np

from .certificate import read, require, save
from .route_b import cuts_from
from .route_b_point import extra_square, find
from .route_b_root5 import project, projected_system
from .route_b_root5_recover import load
from .route_b_root5_replay import OUT, archived_ratios, one_kernel, point, tables


def seek(h, d, basis, target, cuts, cushion, cap, square, three):
    lo, hi = F(d["lo"]), F(d["hi"])
    basis = {i: v for i, v in basis.items() if i > h.base}
    ids = [*range(h.base+1), *basis]
    s = projected_system(h, lo, hi, target, ids, cuts, basis)
    if lo == hi:
        b = h.pool[h.base][1]
        k = one_kernel(b, lo)
        q = np.linalg.qr(k, mode="complete")[0]
        # Numerical complement only. Replay proves the kernel and PSD on
        # the original 35 x 35 integer table.
        s.engine.blocks[h.base] = (1, project(b, q[:, k.shape[1]:].T))
    if square:
        extra_square(h, s)
    print("search", lo, hi, target, len(cuts), s.start, flush=True)
    nums = find(h, s, cushion, False)
    result = dict(lo=str(lo), hi=str(hi), target=str(target), cuts=s.cuts, extra=s.extra,
                  basis=[[i, v.tolist()] for i, v in basis.items()], nums=nums)
    if cap:
        result["cap9"] = str(cap)
    if square:
        result["five"] = True
    if three:
        result["three"] = True
    result["checked"] = point(h, result)
    print(result["checked"], float(F(result["checked"]["min_ratio"])), flush=True)
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("name")
    source = ap.add_mutually_exclusive_group()
    source.add_argument("--source", type=Path, help="search checkpoint (default: matching upper)")
    source.add_argument("--screen", help="add low-ratio archived splits to an existing point")
    source.add_argument("--omit3", help="test an upper stem with its three-root cones removed")
    ap.add_argument("--count", type=int, default=800, help="number of extra splits for --screen")
    ap.add_argument("--target", type=F, default=F(1, 43))
    ap.add_argument("--cap", type=F)
    ap.add_argument("--square", action="store_true")
    ap.add_argument("--three", action="store_true")
    ap.add_argument("--cushion", type=float, default=1.e-11)
    ap.add_argument("--more", nargs="*", default=[])
    args = ap.parse_args()
    require(args.name.isidentifier() and args.count > 0, "bad name or count")
    if args.omit3:
        require(args.omit3.isidentifier() and not args.more, "keep the upper's split pool")
    h = tables()
    if args.source:
        d, _, basis = load(h, args.source)
        choices = d["cuts"]
    else:
        if args.screen:
            require(args.screen.isidentifier(), "bad point name")
            d = read(OUT/(args.screen+"_point.json.gz"))
        else:
            d = read(OUT/((args.omit3 or args.name)+"_upper.json.gz"))
        basis = {i: np.array(v) for i, v in d["basis"]}
        if args.omit3:
            basis = {i: v for i, v in basis.items() if h.pool[i][1].root[0] != 3}
        choices = d["cuts"]+d["extra"]
    cuts = [(r, g, z if isinstance(z, int) else tuple(z), y) for r, g, z, y in choices]
    cuts.extend(c for seed in args.more for c in cuts_from(seed))
    if args.screen:
        used = set(cuts)
        ranked = sorted(archived_ratios(h, d), key=lambda rc: (rc[0], repr(rc[1])))
        cuts.extend([c for _, c in ranked if c not in used][:args.count])
    p = seek(h, d, basis, args.target, list(dict.fromkeys(cuts)), args.cushion, args.cap,
             args.square, args.three)
    if args.screen:
        p["paired"] = d.get("paired", args.screen)
    if args.omit3:
        p["omit3"] = args.omit3
    OUT.mkdir(exist_ok=True)
    save(OUT/(args.name+"_point.json.gz"), p)


if __name__ == "__main__":
    main()
