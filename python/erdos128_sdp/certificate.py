"""Round dual multipliers, then rebuild §10 coefficients with unbounded integers.

The checker ignores floating solutions, residuals, objective values and PSD tests.
The three normalising equations are interchangeable modulo the two marginals.
"""
from fractions import Fraction as F
from math import lcm
import gzip
import json

import numpy as np


def rounded(sys, dual, solver, D=10**10, drop=1e-11):
    if not np.isfinite(dual).all():
        raise ValueError("No finite dual")
    eng = sys.engine
    y = dual
    i = 1
    def take(n):
        nonlocal i
        v = y[i:i+n]
        i += n
        return v

    def linear(m, positive):
        scale = abs(m).max(axis=1).toarray().ravel()
        vals = take(m.shape[0])/scale
        # Threshold eigenvalues only. A tiny multiplier on a large integer
        # split row can change the final coefficient by several decimal places.
        return [[j, round(float(v)*D*D)] for j, v in enumerate(vals)
                if (v>0 or not positive) and round(float(v)*D*D)]

    eq = linear(sys.eq, False)
    i += eng.size  # p >= 0 is applied directly to the final coefficients
    ge = linear(sys.ge, True)
    obj = [max(0, round(float(x)*D*D)) for x in take(len(sys.cost))]
    sos = []
    for bid, (k, block) in enumerate(eng.blocks):
        d = block.dim
        a, b = np.triu_indices(d) if solver == 'scs' else np.tril_indices(d)
        u = np.zeros((d,d))
        u[a,b] = take(len(a)) / np.where(a==b, 1., 2.**.5)
        u[b,a] = u[a,b]
        w, v = np.linalg.eigh(u)
        use = w > drop
        factors = np.sqrt(w[use, None]) * v.T[use]
        if len(factors):
            sos.append([bid, [[round(float(x)*D) for x in row] for row in factors]])
    if len(y) != i:
        raise ValueError("Wrong dual length")
    return dict(D=D, eq=eq, ge=ge, cost=obj, sos=sos)


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def accumulate(out, matrix, terms, positive, mul=1):
    for i, w in terms:
        require(type(i) is int and 0 <= i < matrix.shape[0], 'bad scalar row')
        require(type(w) is int and (w >= 0 or not positive), 'bad scalar multiplier')
        a, b = matrix.indptr[i:i+2]
        js = matrix.indices[a:b]
        out[js] += matrix.data[a:b].astype(object) * (w*mul)


def coefficients(sys, cert):
    eng = sys.engine
    denom = lcm(*map(int, sys.denoms), *(l.denom for l in eng.layers))
    coeff = np.zeros(eng.size, dtype=object)
    accumulate(coeff, sys.eq, cert['eq'], False, denom)
    accumulate(coeff, sys.ge, cert['ge'], True, denom)
    obj = cert['cost']
    require(len(obj)==len(sys.cost) and all(type(v) is int and v>=0 for v in obj), 'bad cost')
    for w, c, d in zip(obj, sys.cost, sys.denoms):
        coeff += c.astype(object) * (w*(denom//int(d)))
    for bid, rows in cert['sos']:
        require(type(bid) is int and 0 <= bid < len(eng.blocks), 'bad block')
        k, block = eng.blocks[bid]
        require(all(len(r)==block.dim and all(type(v) is int for v in r) for r in rows),
                'bad integer factor')
        z = np.asarray(rows, dtype=object)
        gram = (z.T @ z).ravel()
        m = block.counts.tocoo()
        a = eng.offsets[k]
        # m has both orders (i,j), including exactly one copy of each diagonal.
        vals = gram[m.row]*m.data.astype(object)*(denom//eng.layers[k].denom)
        np.add.at(coeff, a + m.col, vals)
    parts = np.split(coeff, eng.offsets[1:])
    return parts, denom*sum(obj)


def polish(sys, cert):
    """§10.2 max-min refinement. Fix all squares and costs, reweight the
    linear inequalities and equalities, then retain the better *integer* result."""
    import scipy.sparse as sp
    import clarabel as cl
    total = sum(cert['cost'])
    if not total:
        return cert
    trial = dict(cert, ge=[], eq=[])
    v, w = coefficients(sys, trial)
    m = sp.vstack([sys.ge,sys.eq],format='csr')
    scale = abs(m).max(axis=1).toarray().ravel()
    layer = sp.block_diag([np.ones((len(p),1)) for p in v])
    a = sp.hstack((m.multiply(1./scale[:,None]).T, -layer))
    cost = np.zeros(m.shape[0]+3)
    cost[-3:] = 1
    n = sys.ge.shape[0]
    bounds = -sp.eye(n, m.shape[0]+3)
    aa = sp.vstack([a,bounds],format='csc')
    bb = np.r_[-np.concatenate(v).astype(float)/w, np.zeros(n)]
    cfg = cl.DefaultSettings()
    cfg.verbose = False
    cfg.max_threads = 2
    cfg.tol_gap_abs = cfg.tol_gap_rel = cfg.tol_feas = 1e-10
    sol = cl.DefaultSolver(sp.csc_matrix((len(cost),len(cost))),cost,aa,bb,
                           [cl.NonnegativeConeT(len(bb))],cfg).solve()
    if not np.all(np.isfinite(sol.x)):
        return cert
    for i,x in enumerate(sol.x[:-3]/scale):
        z = round(float(x)*total)
        if i < n and z>0:
            trial['ge'].append([i,z])
        elif i >= n and z:
            trial['eq'].append([i-n,z])
    old = coefficients(sys,cert)[0]
    new = coefficients(sys,trial)[0]
    return trial if sum(map(max,new)) < sum(map(max,old)) else cert


def check(sys, cert, threshold):
    """If beta >= threshold, sum lower bounds gives <= sum of layer maxima.
    Shift each layer by its own maximum plus 1/3 of the slack. After clearing
    3*threshold.denominator every single coefficient must be strictly negative.
    """
    require(threshold>=sys.target, 'probe assumption is stronger than claimed threshold')
    parts, w = coefficients(sys, cert)
    maxima = [max(a) for a in parts]
    p, q = threshold.as_integer_ratio()
    gap = p*w - q*sum(maxima)
    worst = max(max(3*q*(a-m)-gap) for a, m in zip(parts, maxima))
    require(worst < 0 and worst == -gap, f"Failed strict negativity: {worst}")
    return dict(max_coeff=int(worst), columns=sum(map(len, parts)),
                bound=str(F(sum(maxima), w)) if w else None,
                margin=str(F(gap, q*w)) if w else None,
                factors=sum(len(v) for _,v in cert['sos']),
                blocks=len(cert['sos']), scalar=len(cert['eq'])+len(cert['ge']))


def save(path, data):
    with gzip.GzipFile(filename=str(path), mode='wb', mtime=0) as f:
        f.write(json.dumps(data, separators=(',', ':')).encode())


def read(path):
    with gzip.open(path,'rt', encoding='utf-8') as f:
        return json.load(f)
