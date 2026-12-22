"""Round-two max-min feasibility problems and integer proof reconstruction."""
from fractions import Fraction as F
from types import SimpleNamespace
import numpy as np
import scipy.sparse as sp

from .certificate import rounded, coefficients, require
from .colored_flags import Block
from .eight import Eight, split_blocks
from .nine import Nine
from .profile import density, partition_rows, samples, terms


class Band:
    def __init__(self, raw=None, data=None, nine=None, *, order=9, original=False):
        if raw is None:
            l=Eight()
            raw=list(l.raw_blocks())
            data=samples(l,(4,5,6))
            del l
        self.data=data
        self.raw=raw
        self.pool=[(0,b) for b in (raw if original else split_blocks(raw))]
        if order==8:
            return
        self.nine=nine if nine is not None else Nine()
        roots=[Block((r,g,(0,)*r),len(keys),keys,m)
               for (r,g),(keys,m,e) in self.nine.data.items()]
        self.pool.extend((1,b) for b in split_blocks(roots))

    def select(self,d8=38,d9=30):
        return [i for i,(k,b) in enumerate(self.pool) if
                (k==0 and b.dim<=d8) or (k==1 and b.dim<=d9 and len(self.nine.data[b.root[:2]][0])<=48)]

    def system(self,lo,hi,t,ids,cuts,extra):
        if not extra and all(self.pool[i][0]==0 for i in ids):
            eng=SimpleNamespace(size=410,layers=[SimpleNamespace(size=410,denom=40320)],
                                offsets=[0],blocks=[self.pool[i] for i in ids])
            m=density(self.data,lo,hi,6)
            eq=sp.csr_matrix((0,410),dtype=np.int64)
            if lo==hi:
                m,eq=eq,m
            a=partition_rows(self.data,cuts,t,hi)
            return SimpleNamespace(engine=eng,eq=eq,ge=sp.vstack([m,a],format='csr'),start=m.shape[0],
                                   cost=[],denoms=[],norm=np.ones(410,int),
                                   target=t,lo=lo,hi=hi,cuts=cuts,extra=extra,ids=ids)
        L=self.nine
        n=410+L.size
        eng=SimpleNamespace(size=n,layers=[SimpleNamespace(size=410,denom=40320),L],
                            offsets=[0,410],blocks=[self.pool[i] for i in ids])
        eq=sp.hstack([9*sp.eye(410,dtype=np.int64),-L.proj],format='csr')
        m=sp.block_diag([density(self.data,lo,hi,6),density(L.data,lo,hi,7)],format='csr')
        if lo==hi:
            eq=sp.vstack([eq,m],format='csr')
            m=sp.csr_matrix((0,n),dtype=np.int64)
        a=sp.block_diag([partition_rows(self.data,cuts,t,hi),
                         partition_rows(L.data,extra,t,hi)],format='csr')
        return SimpleNamespace(engine=eng,eq=eq,ge=sp.vstack([m,a],format='csr'),start=m.shape[0],
                               cost=[],denoms=[],norm=np.r_[np.ones(410,int),np.zeros(L.size,int)],
                               target=t,lo=lo,hi=hi,cuts=cuts,extra=extra,ids=ids)

    def optimize(self,s,eps=1e-8,limit=55):
        from .solve_probe import solve
        a=s.ge[s.start:]
        scale=abs(a).max(axis=1).toarray().ravel()
        num=SimpleNamespace(**vars(s))
        num.ge=s.ge[:s.start]
        num.cost=a.toarray()
        num.denoms=scale
        return solve(num,eps=eps,iterations=limit)

    def verify(self,s,cert):
        require(not cert['cost'],'unexpected objective')
        parts,_=coefficients(s,cert)
        # Substitute p8 = projection(p9)/9. No marginal multiplier needed.
        def project(parts):
            if len(parts)==1:
                return parts[0]
            a,b=parts
            host=self.nine.proj.tocoo()
            out=9*b
            np.add.at(out,host.col,host.data.astype(object)*a[host.row])
            return out
        combined=project(parts)
        gap=-max(combined)
        require(gap>0,f'failed strict negativity: {-gap}')
        p,q=s.target.as_integer_ratio()
        B=np.zeros(s.engine.size,dtype=object)
        for i,w in cert['ge']:
            j=i-s.start
            if j<0:
                continue
            if j<len(s.cuts):
                z=terms(self.data,s.cuts[j],s.hi)[1]
                B[:410]+=z.astype(object)*w
            else:
                z=terms(self.nine.data,s.extra[j-len(s.cuts)],s.hi)[1]
                B[410:]+=z.astype(object)*w
        slope=project(np.split(B,s.engine.offsets[1:]))
        # A-T B is evaluated as q A-p B. Moving T down to the first
        # zero column gives a rigorous weak upper bound (positive slopes).
        margin=min(F(-int(v),q*int(w)*s.engine.layers[-1].denom) for v,w in zip(combined,slope) if w>0)
        return dict(columns=len(combined),max_coeff=int(-gap),bound=str(s.target-margin),
                    margin=str(margin),blocks=len(cert['sos']),
                    factors=sum(len(u) for _,u in cert['sos']),
                    scalar=len(cert['ge'])+len(cert['eq']))

    def recover(self,s,y):
        c=rounded(s,y,'clarabel',D=10**13,drop=1e-11)
        if len(s.engine.layers)>1:
            c['eq']=[[j,w] for j,w in c['eq'] if j>=410]
        return c,self.verify(s,c)
