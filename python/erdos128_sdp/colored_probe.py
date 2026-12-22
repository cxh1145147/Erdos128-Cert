"""Old-cut ablation with additional valid coloured and uncoloured competitors."""
from fractions import Fraction as F

import numpy as np
import scipy.sparse as sp

from .autopsy import FILES, read
from .half import three_extra, extensions
from .model import Engine, lift, cap_for
from .primal import product
from .witness import seed_eta


def families(l,t,hi):
    return three_extra(l,t,hi) if l.q==3 else extensions(l,t)


def violations(eng,name):
    d=read(FILES/(name+'.json.gz'))
    t,hi=F(d['target']), F(d['hi'])
    counts={}
    bad=[]
    for k,l in enumerate(eng.layers):
        i=eng.offsets[k]
        v=np.array(d['nums'][i:i+l.size],object)
        for f in families(l,t,hi):
            values=product(f.rows,v)
            a,b=counts.get((k,f.name),(0,0))
            counts[k,f.name]=(a+len(values),b+int((values<0).sum()))
            bad.extend((values<0).tolist())
    return counts,np.array(bad)


SLICES = (('5/16','5/16'),('.30','.31'),('.31','.32'),('.32','.33'),('.28','.30'))


def ablate(slices=SLICES):
    from .solve_probe import solve
    eng=Engine()
    old=[violations(eng,n) for n in ('fixed_density','band_point')]
    for counts,_ in old:
        print(counts,flush=True)
    select=old[0][1] | old[1][1]
    t=F(1,42)
    for a,b in slices:
        lo,hi=F(a),F(b)
        s=eng.system(lo,hi,t,cap_for(t),eng.flips.seed(),etas=seed_eta())
        rows=sp.vstack([lift(f.rows,eng.offsets[k],eng.size)
                        for k,l in enumerate(eng.layers) for f in families(l,t,hi)],format='csr')
        x,_,r=solve(s,eps=1e-7)
        print(a,'baseline',r,flush=True)
        mask=select | (rows@x[:-1] < -1e-7*abs(rows).max(axis=1).toarray().ravel())
        s.ge=sp.vstack([s.ge,rows[mask]],format='csr')
        print(a,'added',int(mask.sum()),solve(s,eps=1e-7)[2],flush=True)


if __name__=='__main__':
    ablate()
