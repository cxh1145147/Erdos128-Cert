"""Numerical sparsification for the order-eight proofs. Never used at replay."""
from collections import defaultdict
import math
import numpy as np
from scipy.optimize import linprog

from .certificate import rounded
from .eight import transforms


def dictionary(raw):
    return [(k,T) for k,b in enumerate(raw) for T in transforms(b)]


def sparsify(h,s,y,index):
    # Treat each approximate rank-one square as a separate scalar ray.
    # The LP searches only. Every multiplier and factor is rounded again.
    if len(s.engine.layers)!=1:
        raise ValueError('this compression is for the order-eight proof')
    c=rounded(s,y,'clarabel',D=10**11,drop=1e-10)
    dirs=[]
    labels=[]
    bounds=[]
    for family,m in [('eq',s.eq),('ge',s.ge)]:
        scale=abs(m).max(axis=1).toarray().ravel()
        for j,w in c[family]:
            if family=='ge' and w*int(scale[j])<10**13:
                continue
            dirs.append(m.getrow(j).toarray().ravel()/scale[j])
            labels.append((family,j,float(scale[j])))
            bounds.append((None if family=='eq' else 0.,None))
    for k,rows in c['sos']:
        b=s.engine.blocks[k][1]
        for z in np.asarray(rows,float):
            z=z/np.linalg.norm(z)
            v=np.outer(z,z).ravel()@b.counts
            scale=abs(v).max()
            if scale==0:
                continue
            dirs.append(v/scale)
            labels.append(('sos',k,z*np.sqrt(40320/scale)))
            bounds.append((0.,None))
    # The cost favours a sparse positive combination. Equality multipliers
    # are unrestricted. Force every host coefficient strictly below zero.
    cost=np.array([0. if f=='eq' else 1. for f,j,_ in labels])
    sol=linprog(cost,A_ub=np.array(dirs).T,b_ub=-np.ones(410),bounds=bounds,
                method='highs-ds',options={'time_limit':45.})
    if not sol.success:
        raise ArithmeticError(sol.message)
    matrix=defaultdict(list)
    D=10**11
    out=dict(eq=[],ge=[],sos=[],cost=[],D=D)
    for (family,k,v),t in zip(labels,sol.x):
        if not t:
            continue
        if family=='sos':
            bid,T=index[s.ids[k]]
            factor=[round(float(x)*math.sqrt(t)*D) for x in v@T]
            if any(factor):
                matrix[bid].append(factor)
        else:
            z=round(t*D*D/v)
            if z:
                out[family].append([k,z])
    out['sos']=[[k,v] for k,v in sorted(matrix.items())]
    return out


def package(s,cert):
    # Discard unused masks and replace row numbers by their new positions.
    choices=[]
    ge=[]
    for i,w in cert['ge']:
        if i>=s.start:
            choices.append(s.cuts[i-s.start])
            i=s.start+len(choices)-1
        ge.append([i,w])
    return dict(lo=str(s.lo),hi=str(s.hi),target=str(s.target),
                cuts=choices,cert=dict(cert,ge=ge))
