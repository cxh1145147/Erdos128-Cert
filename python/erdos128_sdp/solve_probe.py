"""Numerical front end for the joint counterexample program."""
if not __package__:  # Also support python path/to/this_script.py
    import sys
    from pathlib import Path as _Path
    sys.path.insert(0, str(_Path(__file__).resolve().parents[1]))
    __package__ = "erdos128_sdp"

import os
if __name__ == '__main__':
    os.environ['OPENBLAS_NUM_THREADS'] = '1'
    os.environ['OMP_NUM_THREADS'] = '1'

import argparse
from pathlib import Path
import json
from fractions import Fraction as F
from time import perf_counter

import numpy as np
import scipy.sparse as sp

from .model import Engine, lift, cap_for
from .witness import seed_eta, separate_eta
from .certificate import rounded, coefficients, check, save, read, polish
from .primal import integer_kernel, verify_point


def normalize(m):
    s = 1/np.asarray(abs(m).max(axis=1).toarray()).ravel()
    return m.multiply(s[:, None]).tocsr(), s


def interior_projector(block, layer, rho):
    """Known kernels due to fixed mass and/or density. Only used to find points."""
    r = block.root[0]
    ident = np.eye(block.dim)
    ker = []
    free = (layer.n-r)//2
    if layer.q == 3 and r == 3:
        ker.append(np.where(block.keys//8 == 2, 1., -1.)[:,None])
    if layer.q == 3 and r == 1:
        a,b = np.divmod(block.keys//2, 6)
        ker.append(np.eye(6)[a]*np.where(b>=4,1.,-1.)[:,None]
                   +np.eye(6)[b]*np.where(a>=4,1.,-1.)[:,None])
    if rho is not None and free == 2:
        ker.append(((block.keys & 1) - float(rho))[:,None])
    if rho is not None and free == 3:
        base = layer.q << r
        pats = block.keys >> 3
        ker.append(sum(np.eye(base)[(pats//base**(2-i))%base]
                       * (((block.keys >> i)&1)-float(rho))[:,None] for i in range(3)))
    if not ker:
        return ident
    v, _ = np.linalg.qr(np.hstack(ker))
    return ident - v@v.T


def canonical(sys, solver, center=None):
    eng = sys.engine
    n = eng.size
    eq, es = normalize(sys.eq)
    ge, gs = normalize(sys.ge)
    m = sp.vstack((sys.norm[None,:], eq, sp.eye(n), ge, sys.cost / sys.denoms[:,None]),format='csr')
    col = np.zeros(m.shape[0])
    col[-len(sys.cost):] = -1
    if center is not None:
        m = m.tolil()
        m[-len(sys.cost):] = sys.cost/sys.denoms[:,None] - float(center)*sys.norm
        col[1+eq.shape[0]:] = -0.001
    aa = [sp.hstack((m, col[:,None]))]
    dims = []
    for k, block in eng.blocks:
        d = block.dim
        # SCS packs the lower triangle by column. Clarabel packs the upper.
        i, j = np.triu_indices(d) if solver == 'scs' else np.tril_indices(d)
        scale = np.where(i==j, 1., 2.**0.5)
        b = block.counts[i*d+j].multiply(scale[:,None])
        mat = lift(b, eng.offsets[k], n+1)/eng.layers[k].denom
        if center is not None:
            proj = interior_projector(block,eng.layers[k],sys.fixed)
            mat = sp.hstack([mat[:,:-1],(-.00005*scale*proj[i,j])[:,None]])
        aa.append(mat)
        dims.append(d)
    A = -sp.vstack(aa,format='csc')
    b = np.zeros(A.shape[0])
    b[0] = -1
    c = np.zeros(n+1)
    c[-1] = -1
    cones = dict(z=eq.shape[0]+1,l=n+ge.shape[0]+len(sys.cost),s=dims)
    return A,b,c,cones,es,gs


def solve(sys, solver='clarabel', eps=5e-9, iterations=100, verbose=False, center=None):
    t = perf_counter()
    A,b,c,cones,es,gs = canonical(sys, solver, center)
    if verbose:
        print(A.shape,A.nnz,flush=True)
    if solver == 'scs':
        import scs
        result = scs.solve(dict(A=A,b=b,c=c), cones, verbose=verbose,
                           eps_abs=eps,eps_rel=eps,max_iters=iterations)
        info = result['info']
        x,y = result['x'],result['y']
        status,primal,dual = info['status'],-info['pobj'],-info['dobj']
    else:
        import clarabel as cl
        cs = [cl.ZeroConeT(cones['z']),cl.NonnegativeConeT(cones['l'])]
        cs.extend(cl.PSDTriangleConeT(d) for d in cones['s'])
        settings = cl.DefaultSettings()
        settings.max_threads = 4
        settings.verbose = verbose
        settings.tol_gap_abs = settings.tol_gap_rel = settings.tol_feas = eps
        settings.max_iter = iterations
        result = cl.DefaultSolver(sp.csc_matrix((len(c),len(c))),c,A,b,cs,settings).solve()
        x,y = np.array(result.x), np.array(result.z)
        status,primal,dual = str(result.status),-result.obj_val,-result.obj_val_dual
    dt = perf_counter()-t
    stats = dict(status=status, seconds=dt, primal=None, dual=None, eig=None)
    if np.isfinite(x).all() and abs(sys.norm @ x[:-1] - 1)<1e-3:
        xx = x[:-1]
        eig = []
        for k,blk in sys.engine.blocks:
            l = sys.engine.layers[k]
            offset = sys.engine.offsets[k]
            mat = (blk.counts @ xx[offset:offset+l.size]).reshape(blk.dim,blk.dim)/l.denom
            eig.append(np.linalg.eigvalsh(mat)[0])
        stats.update(primal=primal,dual=dual,eig=min(eig),min_p=min(xx),
                     ge=min(sys.ge@xx*gs, default=0.),eq=max(abs(sys.eq@xx*es), default=0.))
    return x,y,stats


def recover(sys, y, solver):
    """Round the full dual. Farkas rays can dispense with the objective."""
    cert = rounded(sys, y, solver)
    if y[0] > 0:
        cert['cost'] = [0]*len(sys.cost)
    elif solver == 'clarabel':
        cert = polish(sys, cert)
    parts, w = coefficients(sys,cert)
    if w:
        exact = F(sum(max(a) for a in parts),w)
        goal = max(sys.target, F(1 + exact*10**8//1,10**8))
    else:
        goal = sys.target
    return goal,cert,check(sys,cert,goal)


def replay(eng, data):
    lo, hi, t, cap = (F(data[k]) for k in ('lo','hi','target','cap'))
    if 'nums' in data:
        return verify_point(eng.system(lo,hi,t,cap),data['nums'],t,hi)
    fixed = data['regression']
    if fixed:
        from .regression_order6 import LO,HI,TARGET,CAP
        if (lo,hi,t,cap)!=(LO,HI,TARGET,CAP):
            raise ValueError('Wrong regression assumptions')
    sys = eng.system(lo,hi,t,cap,data['cuts'],fixed,data['etas'])
    return check(sys,data['cert'],F(data['goal']))


def probe(eng,lo,hi,t,*,solver='clarabel',eps=5e-9,iterations=None,rounds=4,
          verbose=False,center=False,regression=False):
    if center and regression:
        raise ValueError('Cannot save a free primal with the regression marginal fixed')
    if rounds < 1:
        raise ValueError('At least one solve is required')
    cap = cap_for(t)
    if regression:
        from .regression_order6 import LO,HI,TARGET,CAP
        lo,hi,t,cap = LO,HI,TARGET,CAP
    meta = dict(lo=str(lo),hi=str(hi),target=str(t),cap=str(cap))
    cuts,etas = eng.flips.seed(),seed_eta()
    # Retain previously separated rows when revisiting the two endpoint cases.
    if (lo,hi,t)==(F('.36'),F('.373'),F(1,44)):
        cuts.extend((8,x) for x in (488,490,492,504))
        cuts.extend((13,x) for x in (1028,1533,1540,2045))
        cuts.extend((16,x) for x in (160,168,272,280))
    if (lo,hi,t)==(F('.30'),F('.31'),F('.026')):
        etas += [(2,1,28,225),(3,432,40,197)]
    history = []
    for step in range(rounds):
        sys = eng.system(lo,hi,t,cap,cuts,regression,etas)
        x,y,stats = solve(sys,solver,eps,iterations or (15000 if solver=='scs' else 100),
                          verbose,t if center else None)
        history.append(stats)
        extra,eta = [],[]
        if stats['primal'] is not None:
            i,j = eng.offsets[1:]
            more,w = eng.flips.separate(x[i:j],tol=1e-6,limit=80)
            add,z = separate_eta(eng.layers[2],x[j:-1],t,hi,tol=1e-8)
            extra,eta = sorted(set(more)-set(cuts)),sorted(set(add)-set(etas))
            stats.update(flip_min=w/720,eta_min=z,new_flips=len(extra),new_etas=len(eta))
        print(json.dumps(stats),flush=True)
        if step+1==rounds or not (extra or eta):
            break
        cuts.extend(extra)
        etas.extend(eta)
    if center:
        if stats['primal'] is None:
            raise ArithmeticError("No primal to reconstruct")
        nums = integer_kernel(sys.eq,x[:-1])
        data = dict(**meta,nums=nums)
        result = verify_point(sys,nums,t,hi)
    else:
        goal,cert,result = recover(sys,y,solver)
        data = dict(**meta,cuts=cuts,etas=etas,cert=cert,goal=str(goal),regression=regression)
    return data,dict(**meta,solver=solver,history=history,checked=result)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('lo',type=F,nargs='?',default=F('.31'))
    ap.add_argument('hi',type=F,nargs='?',default=F('.32'))
    ap.add_argument('T',type=F,nargs='?',default=F(1,42))
    ap.add_argument('--solver',choices=['scs','clarabel'],default='clarabel')
    ap.add_argument('--iter',type=int)
    ap.add_argument('--rounds',type=int,default=4)
    ap.add_argument('--eps',type=float,default=5e-9)
    ap.add_argument('--verbose',action='store_true')
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument('--verify',type=Path,nargs='+')
    mode.add_argument('--center',action='store_true',help='seek a rational primal obstruction')
    mode.add_argument('--regression',action='store_true',help='fix the §8.1 marginal')
    ap.add_argument('--out',type=Path)
    args = ap.parse_args()
    if args.rounds < 1:
        ap.error('--rounds must be positive')
    eng = Engine()
    if args.verify:
        for path in args.verify:
            data = read(path)
            result = replay(eng,data)
            kind = 'primal' if 'nums' in data else ('regression' if data['regression'] else 'upper')
            print(path.name,kind,data['lo'],data['hi'],data.get('goal',data['target']),result)
        return
    data, report = probe(eng,args.lo,args.hi,args.T,solver=args.solver,eps=args.eps,
                         iterations=args.iter,rounds=args.rounds,verbose=args.verbose,
                         center=args.center,regression=args.regression)
    if args.out:
        save(args.out,data)
    print(json.dumps(report['checked']))


if __name__ == '__main__':
    main()
