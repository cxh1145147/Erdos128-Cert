"""Order nine via vertex deletion. No factorial-size array of nine-tuples."""
from functools import cache
from itertools import combinations

import numpy as np
import scipy.sparse as sp

from .colored_flags import graphs, orders, pairs, relabel, tally


def independent(g,n):
    v = np.arange(1<<n,dtype=np.int32)
    for i,(x,y) in enumerate(pairs(n)):
        if (g>>i)&1:
            v = v[~((v>>x)&(v>>y)&1).astype(bool)]
    return v


class Nine:
    n,q,denom = 9,1,362880

    def __init__(self):
        # perm[p,a] transports neighbourhood a from canonical to local labels.
        values = np.arange(256,dtype=np.int32)
        p = orders(8)
        perm = np.zeros((len(p),256),np.uint8)
        for j in range(8):
            perm |= (((values >> p[:,j,None]) & 1)<<j).astype(np.uint8)
        ip = np.argsort(p,axis=1)
        rev = np.zeros_like(perm)
        for j in range(8):
            rev |= (((values >> ip[:,j,None])&1)<<j).astype(np.uint8)
        masks, hosts, labels, cand, pat = [], [], [], [], []
        canon = np.zeros((410,256),np.int32)
        for j,g in enumerate(graphs(8)):
            images = relabel(8,g)
            m,idx = np.unique(images,return_index=True)
            masks.append(m)
            hosts.append(np.full(len(m),j,np.int32))
            labels.append(idx.astype(np.int32))
            canon[j] = j*256+perm[images==g].min(axis=0).astype(np.int32)
            nb = np.unique(canon[j,independent(g,8)]%256)
            cand.extend([g]*len(nb))
            pat.extend(nb)
        masks = np.concatenate(masks)
        order = np.argsort(masks)
        masks = masks[order]
        hosts = np.concatenate(hosts)[order]
        labels = np.concatenate(labels)[order]

        def decode(g,a):
            idx = np.searchsorted(masks,g)
            if not np.array_equal(masks[idx],g):
                raise ArithmeticError("missing deletion")
            host = hosts[idx]
            return host,canon[host,rev[labels[idx],a]]

        # A pointed graph is an eight-type and an orbit of its neighbourhood.
        # Minimise the pointed code over all nine choices of the marked vertex.
        cand,pat = np.array(cand,np.int32),np.array(pat,np.int32)
        edge = {}
        for i,pair in enumerate(pairs(8)):
            edge[pair]=(cand>>i)&1
        for j in range(8):
            edge[j,8]=(pat>>j)&1
        codes, projections = [], []
        for v in range(9):
            rest = [i for i in range(9) if i!=v]
            h = sum(edge[pair]<<i for i,pair in enumerate(combinations(rest,2)))
            a = sum(edge[min(v,i),max(v,i)]<<t for t,i in enumerate(rest))
            host,c = decode(h,a)
            codes.append(c)
            projections.append(host)
        mapping = np.full(410*256,-1,np.int32)
        reps,ids = np.unique(np.min(codes,axis=0),return_inverse=True)
        mapping[codes[-1]] = ids
        if not np.all(mapping[np.stack(codes)]==ids):
            raise ArithmeticError("inconsistent pointed codes")
        self.size = len(reps)
        if self.size!=1897:
            raise ArithmeticError(self.size)
        self.reps = tuple(map(int,reps))
        col = np.arange(self.size,dtype=np.int32)
        where = np.searchsorted(codes[-1],reps)
        self.proj = tally(np.stack(projections)[:,where].ravel(),np.tile(col,9),(410,self.size))
        # Root events are labelled, including repetitions. Multiplicity of a
        # labelled mask H in its column equals |Aut H|. Compute that from
        # the size of its marked-vertex orbit and the marked stabilizer.
        weight = np.zeros(self.size,np.int64)
        for j,g in enumerate(graphs(8)):
            pos = np.flatnonzero(reps//256==j)
            if not len(pos):
                continue
            a = reps[pos]%256
            aut = perm[relabel(8,g)==g]
            stab = (aut[:,a]==a).sum(axis=0)
            orbit = (np.stack(codes)[:,where[pos]]==reps[pos]).sum(axis=0)
            weight[pos] = stab*orbit
        self.data = {}
        check = sp.csr_matrix((410,self.size),dtype=np.int64)
        for g in graphs(7):
            keys = independent(g,7)
            n = len(keys)
            i,j = np.indices((n,n)).reshape(2,-1)
            keep = (keys[i]&keys[j])==0
            e = np.r_[np.zeros(len(i),np.int32),np.ones(keep.sum(),np.int32)]
            i,j = np.r_[i,i[keep]], np.r_[j,j[keep]]
            base = sum(1<<pairs(8).index(pair) for k,pair in enumerate(pairs(7)) if (g>>k)&1)
            h = base+sum(((keys[i]>>k)&1)<<pairs(8).index((k,7)) for k in range(7))
            host,c = decode(h,keys[j]+128*e)
            cols = mapping[c]
            if cols.min()<0:
                raise ArithmeticError("missing extension")
            w = weight[cols]
            m = tally(i*n+j,cols,(n*n,self.size),w)
            a = tally(i*n+j,cols,(n*n,self.size),w*e)
            self.data[7,g] = keys,m,a
            orbit = len(np.unique(relabel(7,g)))
            check += tally(host,cols,(410,self.size),w*orbit)
        if (check-40320*self.proj).nnz:
            raise ArithmeticError("order-nine marginal inconsistency")
