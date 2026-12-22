"""Two-free-vertex flags at five fixed roots, via the order-nine atlas."""
import numpy as np
from .nine import graphs, orders, pairs, relabel, independent
from .colored_flags import Block,tally


def five_blocks(nine, selected=None):
    # A labelled seven-graph determines a canonical seven-root table and a
    # relabelling. Keep roots 0..4, fold the other two into the first flag.
    host = np.full(1<<21,-1,np.int32)
    perm = np.zeros_like(host)
    for g in graphs(7):
        masks=relabel(7,g)
        host[masks]=g
        perm[masks]=np.arange(len(masks))
    p=orders(7)
    code=np.arange(128)
    retain=sum(((code>>p[:,k,None])&1)<<k for k in range(5))
    for g in graphs(5):
        if selected is not None and g not in selected:
            continue
        base=sum(1<<pairs(7).index(pair) for i,pair in enumerate(pairs(5)) if (g>>i)&1)
        patterns=independent(g,5)
        keys=np.array([64*x+2*y+a for x in patterns for y in patterns if x<=y
                       for a in range(1+int(not(x&y)))])
        d=len(keys)
        idx=[]
        cols=[]
        vals=[]
        for i,key in enumerate(keys):
            x,y,e=key>>6,(key>>1)&31,key&1
            u=base+(e<<20)
            for k in range(5):
                u+=((x>>k)&1)<<pairs(7).index((k,5))
                u+=((y>>k)&1)<<pairs(7).index((k,6))
            h=int(host[u])
            lab,m,a=nine.data[7,h]
            z=retain[perm[u],lab]
            v=np.minimum.outer(z,z)*64+np.maximum.outer(z,z)*2
            for t,s in enumerate((m-a,a)):
                b=s.tocoo()
                j=np.searchsorted(keys,v.ravel()[b.row]+t)
                assert np.array_equal(keys[j],v.ravel()[b.row]+t)
                idx.append((i*d+j).astype(np.int32))
                cols.append(b.col)
                vals.append(b.data*(1+int(x!=y)))
        mat=tally(np.concatenate(idx),np.concatenate(cols),(d*d,nine.size),np.concatenate(vals))
        if (mat!=mat[np.arange(d*d).reshape(d,d).T.ravel()]).nnz:
            raise ArithmeticError('asymmetric nine-point root block')
        yield Block((5,g,(0,)*5),d,keys,mat)
