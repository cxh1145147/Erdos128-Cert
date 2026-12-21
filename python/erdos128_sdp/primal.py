"""Exact obstruction tests for the lifted model, independent of float residuals."""
from collections import Counter
from fractions import Fraction as F
from math import gcd, lcm

import numpy as np

from .certificate import require
from .witness import split_cells


def integer_kernel(m, x, scale=10**15):
    """Sparse fraction-free elimination followed by rational back substitution."""
    # First spread small equation residuals across columns, to avoid spending
    # all the strict slack in a handful of pivots. The later solve is exact.
    from scipy.sparse.linalg import lsmr
    a = m.multiply(1./abs(m).max(axis=1).toarray()).tocsr()
    x = x - lsmr(a, a@x, atol=1e-14, btol=1e-14, maxiter=5000)[0]
    rows = []
    for a, b in zip(m.indptr, m.indptr[1:]):
        rows.append(dict(zip(m.indices[a:b].tolist(), m.data[a:b].tolist())))
    pivots = []
    while rows:
        degree = Counter(j for row in rows for j in row)
        row = min(rows, key=len)
        j = min(row, key=lambda k: (degree[k], abs(row[k]), k))
        pivots.append((j, row))
        rest = []
        for r in rows:
            if j not in r:
                rest.append(r)
                continue
            if r is row:
                continue
            a,b = row[j], r[j]
            rr = {k:a*r.get(k,0)-b*row.get(k,0) for k in row.keys() | r.keys()}
            h = gcd(*rr.values())
            if h:
                rest.append({k:v//h for k,v in rr.items() if v})
        rows = rest
    v = [F(round(float(z)*scale)) for z in x]
    for j,row in reversed(pivots):
        v[j] = -sum((a*v[k] for k,a in row.items() if j!=k),F(0))/row[j]
    den = lcm(*(a.denominator for a in v))
    nums = [int(a*den) for a in v]
    g = gcd(*nums)
    return [z//g for z in nums]


def product(m, v):
    """CSR times arbitrary-precision integers, including possible empty rows."""
    out = np.zeros(m.shape[0], dtype=object)
    a = np.flatnonzero(np.diff(m.indptr))
    vals = m.data.astype(object)*v[m.indices]
    out[a] = np.add.reduceat(vals,m.indptr[a])
    return out


def psd_rank(a):
    """Bareiss on a principal submatrix. Zero pivots must have zero row."""
    prev = 1
    rank = 0
    for i in range(len(a)):
        h = a[i,i]
        if h == 0:
            require(not a[i,i+1:].any(), 'nonzero off-diagonal at zero pivot')
            continue
        require(h>0, 'negative pivot')
        sub = h*a[i+1:,i+1:] - np.outer(a[i+1:,i], a[i,i+1:])
        require(not (sub%prev).any(), 'non-exact division')
        a[i+1:,i+1:] = sub//prev
        prev = h
        rank += 1
    return rank


def all_flips(eng, v):
    """Exact Gray-code update for all cuts, with one fixed unflipped cell."""
    worst = None
    cnt = 0
    for _,d,mat in eng.flips.oracles:
        values = product(mat, v)
        w = np.zeros((d,d),dtype=object)
        w[np.triu_indices(d,1)] = values
        w += w.T.copy()
        delta = w.sum(axis=1).tolist()
        signs = [1]*d
        cost = 0
        for mask in range(1,1<<(d-1)):
            i = (mask & -mask).bit_length()-1
            cost += delta[i]
            delta[i] = -delta[i]
            signs[i] *= -1
            for j in range(d-1):
                delta[j] += 2*signs[i]*signs[j]*w[i,j]
            if worst is None or cost < worst:
                worst = cost
            cnt += 1
    return cnt, worst


def verify_point(sys, nums, target, hi):
    eng = sys.engine
    require(len(nums)==eng.size and all(type(v) is int and v>=0 for v in nums), 'negative mass')
    v = np.asarray(nums,dtype=object)
    parts = np.split(v,eng.offsets[1:])
    den = sum(parts[0])
    require(den>0 and all(sum(x)==den for x in parts), 'mass normalisation')
    require(not product(sys.eq,v).any(), 'equality violation')
    vals = product(sys.ge,v)
    require(min(vals)>=0, f'negative {sys.names[np.argmin(vals)]} row')
    cost = [F(w,int(d)*den) for w,d in zip(sys.cost@v,sys.denoms)]
    require(min(cost)>=target, f'cost {min(cost)} below target')
    flips, slack = all_flips(eng,parts[1])
    require(slack>=0, f'flip violation {slack}/{den}')
    # Stronger than a finite grid. Even for the reduced matching row the
    # quadratic is checked on all eta>0 (we only use its valid range).
    count = 0
    for c,masks in split_cells(eng.layers[-1]):
        for mask in masks:
            b,a,d = c.split_parts(mask,target,hi if c.r==4 else None)
            A,C = a@parts[2],d@parts[2]
            require(min(A,C)>=0,'negative AM-GM coefficient')
            for B in b@parts[2]:
                require(B>=0 or B**2<=4*A*C, f'eta violation at {c.r}, {mask}')
                count += 1
    corank = 0
    for k, block in eng.blocks:
        mat = product(block.counts,parts[k]).reshape(block.dim,block.dim)
        require((mat==mat.T).all(),'asymmetric block')
        corank += block.dim - psd_rank(mat)
    rho = F(sum(g.bit_count()*p for (g,_),p in zip(eng.layers[-1].reps,parts[-1])),21*den)
    return dict(den=den, rho=str(rho), min_cost=str(min(cost)), corank=corank,
                blocks=len(eng.blocks), flips=flips, eta_polynomials=count, min_mass=min(nums))
