from .probe8 import *
from .fractemp import fractional
from .nine import Nine
from .colored_flags import Block


class Lifted:
    def __init__(self,h,l,mode=0):
        self.size=410+l.size
        self.layers=h.layers+[l]
        self.offsets=[0,410]
        self.h,self.l=h,l
        self.blocks=[(k,b) for k,b in h.blocks if b.dim<=mode or not mode]
        self.marg=sp.hstack([9*sp.eye(410,dtype=np.int64),-l.proj],format='csr')

    def system(self,lo,hi,t,cuts,extra):
        s=self.h.system(lo,hi,t)
        s.engine=self
        s.cost=np.pad(s.cost,((0,0),(0,self.l.size)))
        s.norm=np.pad(s.norm,(0,self.l.size))
        def pad(m):
            return sp.hstack([m,sp.csr_matrix((m.shape[0],self.l.size),dtype=np.int64)],format='csr')
        s.eq=sp.vstack([self.marg,pad(s.eq)],format='csr')
        rows=[]
        lower=[]
        for (r,g),(keys,m,e) in self.l.data.items():
            a=np.asarray(e.sum(axis=0)).ravel()
            b=np.asarray(m.sum(axis=0)).ravel()
            lower.append(lo.denominator*a-lo.numerator*b)
            if lo<hi:
                rows.append(hi.numerator*b-hi.denominator*a)
        if lo<hi:
            rows+=lower
        else:
            s.eq=sp.vstack([s.eq,sp.hstack([sp.csr_matrix((len(lower),410),dtype=np.int64),compact(lower)])],format='csr')
        if extra:
            rows.extend(profile(self.l.data,extra,t,hi).toarray())
        base=sp.vstack([s.ge,profile(self.h.data,cuts,t,hi)],format='csr')
        s.ge=sp.block_diag([base,compact(rows,True)],format='csr') if rows else pad(base)
        return s


def trial(h,lo,hi,t,cuts,extra,name,rounds=5):
    for turn in range(rounds):
        s=h.system(lo,hi,t,cuts,extra)
        print('nine',name,turn,lo,hi,t,s.ge.shape,flush=True)
        x,y,stats=solve(s,eps=3e-7,iterations=55)
        print(stats,flush=True)
        with open('erdos128_sdp/dev'+name+'.tmp','wb') as f:
            pickle.dump((x,y,cuts,extra),f)
        if stats['primal']==None:break
        f=fractional(h.l.data,x[410:-1],float(t),float(hi))
        print(len(f),[r[0] for r in f[:5]],flush=True)
        if not f or f[0][0]>-1e-4:break
        extra+=sorted(set(c for v,c in f if v< -1e-5)-set(extra))
    return extra
