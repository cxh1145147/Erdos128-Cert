"""Solver-free integer checks for Phase 2 Round 2 (run as a module)."""
from fractions import Fraction as F
from pathlib import Path
import json

import numpy as np

from .band import Band
from .certificate import read, require
from .eight import graphs
from .model import BANDS
from .primal import product

ROOT = Path(__file__).with_name("evidence") / "round2"
TARGET = F(1,42)
SLICES = ("228","280","300","310","320","330","340","350")


def verify_upper(engine, data):
    lo,hi,t = (F(data[k]) for k in ("lo","hi","target"))
    require(t==TARGET,"wrong threshold")
    s = engine.system(lo,hi,t,list(range(len(engine.raw))),data["cuts"],[])
    stats = engine.verify(s,data["cert"])
    require(stats["columns"]==410 and stats["max_coeff"]<0,"nonnegative host")
    return stats


def positive(a):
    """Integer lower Schur complements, sufficient for strict PD.

    Replace a Schur complement by subtracting the entrywise floor of
    the rank-one correction and an additional k I (k remaining rows).
    The difference from the exact complement is symmetric diagonally
    dominant with nonnegative diagonal. No divisibility assumption.
    """
    require((a==a.T).all(),"asymmetric moment matrix")
    while len(a):
        p=a[0,0]
        require(p>0,"strict positive definiteness not certified")
        v=a[0,1:]
        a=a[1:,1:]-np.outer(v,v)//p
        a[np.diag_indices(len(a))]-=len(a)


def verify_point(engine, data):
    nums=data["nums"]
    require(len(nums)==410 and all(type(x) is int and x>0 for x in nums),"invalid mass")
    v=np.array(nums,dtype=object)
    s=engine.system(F(".30"),F(".31"),F(1,43),list(range(len(engine.raw))),data["cuts"],[])
    require(not s.eq.shape[0] and min(product(s.ge,v))>0,"nonpositive linear row")
    for b in engine.raw:
        positive(product(b.counts,v).reshape(b.dim,b.dim))
    rho=F(sum(w*g.bit_count() for w,g in zip(nums,graphs(8))),28*sum(nums))
    return dict(denominator=sum(nums),rho=str(rho),cuts=len(data["cuts"]),blocks=len(engine.raw))


def verify_all(engine):
    expected = json.loads((ROOT/"coverage.json").read_text(encoding="utf-8"))
    left,right = (F(a,1000) for a in BANDS[TARGET])
    end = left
    point=read(ROOT/"obstruction43.json.gz")
    masks={json.dumps(c) for c in point["cuts"]}
    for name in (*SLICES,"fixed"):
        data=read(ROOT/(name+".json.gz"))
        lo,hi=F(data["lo"]),F(data["hi"])
        if name=="fixed":
            require(lo==hi==F(5,16),"wrong fixed slice")
        else:
            require(lo==end and hi>lo,"gap or reversed endpoints")
            end=hi
        require(all(json.dumps(c) in masks for c in data["cuts"]),"mask missing from point")
        result=verify_upper(engine,data)
        print(name,result,flush=True)
        # Statistics are compared after proof reconstruction.
        require(result==expected[name]["checked"],"stale summary")
        require((str(lo),str(hi))==(expected[name]["lo"],expected[name]["hi"]),"stale range")
    require(end==right,"incomplete band")
    print("1/43 relaxed point",verify_point(engine,point))
    print("verified",left,right,TARGET)


if __name__=="__main__":
    verify_all(Band(order=8,original=True))
