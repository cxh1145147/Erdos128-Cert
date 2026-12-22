"""Two fresh positions suffice for a rooted sparse-half inequality.

Notation: s(x) in [-1,1], U=(1+s)/2, S=mean(s), E=edge bit.
A=E[(1+s1)(1+s2) E] - H E[s1+s2] + H*(eta+S^2/eta)
B=8*(1+S^2+eta+S^2/eta)
Then A - T B >= 0 if beta >= T and rho <= H.
This also holds with repeated roots, and uses no independence-number cap.
"""
from fractions import Fraction as F

import numpy as np
import scipy.sparse as sp

from .colored_flags import graphs, tally
from .linear import compact


def samples(layer, roots):
    """Histogram with denominator n!, including every root ordering."""
    out = {}
    for r in roots:
        code = layer.code(range(r))
        for g in graphs(r):
            ix = int(f'{g:0{r*(r-1)//2}b}'[::-1], 2)
            idx = np.flatnonzero(code==ix)
            keys,i = np.unique(layer.pattern(r,r,idx),return_inverse=True)
            j = np.searchsorted(keys,layer.pattern(r,r+1,idx))
            n = len(keys)
            weights = layer.mult[idx] if hasattr(layer,'mult') else np.ones(len(idx),np.int64)
            m = tally(i*n+j,layer.host[idx],(n*n,layer.size),weights)
            e = tally(i*n+j,layer.host[idx],(n*n,layer.size),weights*layer.edge[r,r+1][idx])
            out[r,g] = keys,m,e
    return out


def signed(mask,n):
    if type(mask) is int:
        if not 0<=mask<1<<n:
            raise ValueError("invalid binary selection")
        return np.array([2*((mask>>i)&1)-1 for i in range(n)],np.int64),1
    if not (len(mask)==n and all(type(x) is int and -10<=x<=10 for x in mask)):
        raise ValueError("invalid fractional selection")
    return np.array(mask,np.int64),10


def terms(data, choice, hi):
    r,g,mask,y = choice
    keys,m,e = data[r,g]
    z,l = signed(mask,len(keys))
    if type(y) is not int or not 1<=y<=1000:
        raise ValueError("invalid tangent parameter")
    eta = F(y,1000)
    if l!=1:
        eta = max(F(1,100),eta.limit_denominator(100))
    i,j = eta.as_integer_ratio()
    a,b = hi.as_integer_ratio()
    if not 0 < hi <= F(1,2) or b>1000:
        raise ValueError("invalid upper density")
    v = np.outer(z,z).ravel()
    w = np.outer(z+l,z+l).ravel()
    u = i*i*l*l+j*j*v
    # |each coefficient| <= 32 * b * (l*j)^2 * 9! < 2^54.
    A = i*j*b*(w@e) + (a*(u-i*j*(w-v-l*l)))@m
    B = (8*b*(i*j*(l*l+v)+u))@m
    return A,B


def partition_rows(data,cuts,t,hi):
    if not cuts:
        return sp.csr_matrix((0,next(iter(data.values()))[1].shape[1]),dtype=np.int64)
    if not 0<t<=F(1,16) or t.denominator>3000:
        raise ValueError("bad threshold")
    rows=[]
    for cut in cuts:
        A,B=terms(data,cut,hi)
        # A <= 6*b*(l*j)^2*n!, B <= 32*b*(l*j)^2*n! in absolute value.
        rows.append(t.denominator*A-t.numerator*B)
    return sp.csr_matrix(np.array(rows))


def density(data, lo, hi, r):
    if not (0<lo<=hi<=F(1,2) and max(lo.denominator,hi.denominator)<=1000):
        raise ValueError("invalid density interval")
    low,high = [],[]
    for (k,g),(_,m,e) in data.items():
        if k!=r:
            continue
        a=np.asarray(e.sum(axis=0)).ravel()
        b=np.asarray(m.sum(axis=0)).ravel()
        low.append(lo.denominator*a-lo.numerator*b)
        if lo<hi:
            high.append(hi.numerator*b-hi.denominator*a)
    return compact(low+high)
