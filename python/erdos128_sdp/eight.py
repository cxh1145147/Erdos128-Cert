"""Uncoloured order eight. Integer counts on orbits of labelled pullbacks."""
from itertools import combinations
from functools import cache

import numpy as np
import scipy.sparse as sp

from .colored_flags import (Block, Layer, graphs, lookup, orders, pairs,
                            relabel, tally)


class Eight(Layer):
    def __init__(self):
        self.n, self.q, self.denom = 8, 1, 40320
        self.reps = tuple((g,(0,)*8) for g in graphs(8))
        self.size = len(self.reps)
        if self.size != 410:
            raise ArithmeticError("incomplete orbit list")
        images = [np.unique(relabel(8,g)) for g,_ in self.reps]
        lengths = np.array(list(map(len,images)))
        assert not np.any(self.denom % lengths)
        self.host = np.repeat(np.arange(self.size,dtype=np.int32), lengths)
        self.mult = (self.denom//lengths)[self.host]
        self.mask = np.concatenate(images)
        self.edge = {(x,y): ((self.mask >> i)&1).astype(np.int8)
                     for i,(x,y) in enumerate(pairs(8))}
        self.edge.update({(y,x):v for (x,y),v in self.edge.items()})
        self.colors = np.broadcast_to(np.int8(0), (8,len(self.mask)))

    def projection(self, q, n, mapping=None):
        assert q==1 and n<=7 and mapping is None
        ids = lookup(1,n)[self.code(range(n))]
        assert ids.min()>=0
        return tally(ids,self.host,(len(graphs(n)),self.size),self.mult)

    def raw_blocks(self):
        for r in (0,2,4,6):
            h = (8+r)//2
            root = self.code(range(r))
            for g in graphs(r):
                code = sum(((g >> i)&1) << (len(pairs(r))-1-i) for i in range(len(pairs(r))))
                idx = np.flatnonzero(root == code)
                if not r:
                    lut = lookup(1,4)
                    i,j = (lut[self.code(v)] for v in (range(4),range(4,8)))
                    keys = np.arange(len(graphs(4)))
                else:
                    u = self.flag_keys(r,range(r,h),idx)
                    v = self.flag_keys(r,range(h,8),idx)
                    keys,i = np.unique(u,return_inverse=True)
                    j = np.searchsorted(keys,v)
                    assert np.array_equal(keys[j],v)
                d = len(keys)
                mat = tally(i*d+j,self.host[idx],(d*d,self.size),self.mult[idx])
                assert (mat!=mat[np.arange(d*d).reshape(d,d).T.ravel()]).nnz==0
                yield Block((r,g,(0,)*r),d,keys,mat)


def transforms(b):
    """Simultaneous signed sums for commuting root permutations.

    Every projection is itself a legal family of flags. No assertion of
    completeness of the decomposition is needed for a certificate.
    """
    r,g,_ = b.root
    if r not in (2,4,6,7):
        yield sp.eye(b.dim,dtype=np.int64,format='csr')
        return
    group = [np.arange(r)]
    autos = orders(r)[relabel(r,g)==g]
    for p in autos:
        if r==4 and g==0 and np.any(p==group[0]):
            continue
        if not np.array_equal(p[p], group[0]) or any(np.array_equal(p,q) for q in group):
            continue
        if all(np.array_equal(p[q],q[p]) for q in group):
            group += [p[q] for q in group]
    k = 1 if r==7 else (8-r)//2
    bits = len(pairs(k))
    perm = []
    for p in group:
        lut = [sum(((a>>j)&1)<<int(p[j]) for j in range(r)) for a in range(1<<r)]
        mapping = []
        for x in b.keys:
            v = [(int(x) >> (bits+r*(k-1-i))) % (1<<r) for i in range(k)]
            adj = {(i,j): (int(x)>>(bits-t-1))&1 for t,(i,j) in enumerate(pairs(k))}
            def pack(order):
                key = 0
                for i in order:
                    key = (key << r) + lut[v[i]]
                for i,j in pairs(k):
                    a,c = sorted((order[i],order[j]))
                    key = 2*key + adj[a,c]
                return key
            mapping.append(min(pack(o) for o in orders(k)))
        idx = np.searchsorted(b.keys,mapping)
        assert np.array_equal(b.keys[idx],mapping)
        perm.append(idx)
    perm = np.array(perm)
    for character in range(len(group)):
        signs = [(-1)**((character&i).bit_count()) for i in range(len(group))]
        rows = []
        for i, indices in enumerate(perm.T):
            if min(indices)!=i:
                continue
            row = np.zeros(b.dim,np.int64)
            np.add.at(row,indices,signs)
            if row[i]:
                rows.append(row//row[i])
        if not rows:
            continue
        if r!=4 or g!=0:
            yield sp.csr_matrix(rows)
            continue
        # On the empty four-root use the Klein four first. A transposition
        # preserving the character gives a further pair of projections.
        a = np.array(rows)
        for p in autos:
            if np.count_nonzero(p!=group[0])!=2:
                continue
            lut = np.array([sum(((x>>j)&1)<<int(p[j]) for j in range(4)) for x in range(16)])
            x,y = lut[b.keys>>5],lut[(b.keys>>1)%16]
            perm2 = np.searchsorted(b.keys,32*np.minimum(x,y)+2*np.maximum(x,y)+(b.keys&1))
            v = a[:,perm2]
            reps = (a!=0).argmax(axis=1)
            signed = v[:,reps]
            if not np.array_equal(signed@a,v):
                continue
            js = (signed!=0).argmax(axis=1)
            for sign in (1,-1):
                keep = (js>np.arange(len(a))) | (np.diag(signed)==sign)
                z = (a+sign*v)[keep]
                if len(z):
                    yield sp.csr_matrix(z//np.max(abs(z),axis=1)[:,None])
            break
        else:
            raise ArithmeticError("missing involution")


def split_blocks(raw):
    for b in raw:
        s = 0
        for transform in transforms(b):
            m = sp.kron(transform,transform,format='csr') @ b.counts
            d = transform.shape[0]
            s += d
            yield Block(b.root,d,np.arange(d),m.tocsr())
        if s != b.dim:
            raise ArithmeticError("bad projection dimensions")
