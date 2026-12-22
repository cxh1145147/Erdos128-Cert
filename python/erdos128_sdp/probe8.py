"""Exploratory order-eight solver."""
from fractions import Fraction as F
from types import SimpleNamespace
from pathlib import Path
import pickle
import numpy as np
import scipy.sparse as sp
from .eight import Eight, Layer, split_blocks
from .witness import basic, seed_eta
from .linear import global_rows, compact, events
from .model import cap_for
from .solve_probe import solve


def separate(data, x, t, hi, limit=4):
    rng = np.random.default_rng(777)
    new = []
    for (r,g), (keys,m,e) in data.items():
        n = len(keys)
        M = (m @ x).reshape(n,n)
        E = (e @ x).reshape(n,n)
        if M.sum()<1e-9:
            continue
        d = (E-hi*M).sum(axis=1)
        h = np.array([.015,.04,.07,.11,.15,.2,.25,.34,.45,.6])
        s = np.tile(h, 20)
        z = (rng.integers(0,2,(n,len(s)))*2-1).astype(float)
        for step in range(12):
            changed = False
            for i in rng.permutation(n):
                v = E[i]@z-E[i,i]*z[i]+d[i]+((hi-8*t)/s-8*t)*(M[i]@z-M[i,i]*z[i])
                a = np.where(v>0,-1.,1.)
                if np.any(a!=z[i]):
                    z[i]=a
                    changed=True
            if not changed:
                break
        z = np.unique(z.T,axis=0).T
        dev = np.sqrt(np.maximum(0,((M@z)*z).sum(axis=0)/M.sum()))
        y = np.clip(np.rint(dev*1000),1,1000).astype(int)
        delta = (((E@(z+1))*(z+1)).sum(axis=0)-2*hi*(M@z).sum(axis=0))/M.sum()
        deficit = delta-8*t*(1+dev**2)+(hi-8*t)*(y*.001+dev**2/(y*.001))
        for j in np.argsort(deficit)[:limit]:
            if deficit[j] < -1e-6:
                mask = sum(1<<k for k,a in enumerate(z[:,j]) if a>0)
                new.append((float(deficit[j]), (r,g,mask,int(y[j]))))
    return sorted(new)


def profile(data, cuts, t, hi):
    rows = []
    p,q = t.as_integer_ratio()
    a,b = hi.as_integer_ratio()
    for r,g,mask,y in cuts:
        keys,m,e = data[r,g]
        if isinstance(mask,int):
            z = np.array([2*((mask>>i)&1)-1 for i in range(len(keys))],np.int64)
            l = 1
            i,j = y,1000
        else:
            z = np.array(mask,np.int64)
            l = 10
            i,j = F(y,1000).limit_denominator(100).as_integer_ratio()
        v = np.outer(z,z).ravel()
        w = np.outer(z+l,z+l).ravel()
        left = b*q*(w@e)-(8*p*b*(l*l+v)+a*q*(w-v-l*l))@m
        rows.append(i*j*left+(a*q-8*p*b)*((i*i*l*l+j*j*v)@m))
    return compact(rows, True)


class Search:
    def __init__(self, mode=0):
        with Path(__file__).with_name('devblocks.tmp').open('rb') as f:
            raw,self.proj = pickle.load(f)
        with Path(__file__).with_name('devrows.tmp').open('rb') as f:
            self.data = pickle.load(f)
        self.size = 410
        self.layers = [SimpleNamespace(denom=40320,size=410)]
        self.offsets = [0]
        self.blocks = [(0,b) for b in split_blocks(raw)
                       if mode==1 or (b.root[:2]!=(4,0) and (b.root[0]<6 or b.dim<=30))]
        self.u = Layer(1,7)

    def system(self,lo,hi,t):
        l = self.u
        cap = cap_for(t)
        eq,ge,names = [],[],[]
        for f in global_rows(l,lo,hi,cap,t) + basic(l,t,hi,extra=seed_eta()):
            if lo==hi and f.name=='rho_hi':
                continue
            m = compact(f.rows @ self.proj,True)
            if lo==hi and f.name=='rho_lo':
                eq.append(m)
            else:
                ge.append(m)
                names.extend([f.name]*m.shape[0])
        x = l.edge[0,1].astype(np.int64)
        sq = x*l.edge[2,3]
        cycle = sq*l.edge[1,2]*l.edge[3,0]
        p,q = t.as_integer_ratio()
        a,h = lo.as_integer_ratio()
        vec = h*q*(sq-2*cycle)-8*h*p*x+8*a*p
        row = vec.reshape(-1,l.denom).sum(axis=1) @ self.proj
        return SimpleNamespace(engine=self,eq=sp.vstack(eq,format='csr') if eq else sp.csr_matrix((0,self.size),dtype=np.int64),
                  ge=sp.vstack(ge,format='csr'),norm=np.ones(self.size,int),
                  cost=row[None,:],denoms=np.array([8*a*q*l.denom*40320]),target=t,names=names)


def run(h,lo,hi,t,cuts=None,rounds=6):
    if cuts is None:
        cuts=[]
    s = h.system(lo,hi,t)
    start = s.ge
    for turn in range(rounds):
        if cuts:
            s.ge = sp.vstack([start,profile(h.data,cuts,t,hi)],format='csr')
        print('solve',turn,lo,hi,t,len(cuts),flush=True)
        x,y,r=solve(s,eps=1e-7)
        print(r,flush=True)
        if r['primal'] is None:
            break
        more=separate(h.data,x[:-1],float(t),float(hi))
        print(len(more),more[:5],flush=True)
        extra=sorted(set(c for _,c in more)-set(cuts))
        if not extra:
            break
        cuts.extend(extra)
    return s,x,y,cuts
