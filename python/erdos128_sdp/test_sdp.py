"""Independent finite-graph sanity checks, including collisions in all layers."""
if not __package__:  # Also support python path/to/this_script.py
    import sys
    from pathlib import Path as _Path
    sys.path.insert(0, str(_Path(__file__).resolve().parents[1]))
    __package__ = "erdos128_sdp"

from fractions import Fraction as F
import unittest

import numpy as np

from .colored_flags import Layer, checked_blocks, lookup, pairs
from .model import Engine
from .primal import verify_point
from .certificate import check, read
from .experiments import DATA
from .solve_probe import canonical
from . import regression_order6 as regression
from .witness import Cells


def c5(layer):
    # Five parts of size two. Split part 4 between B and C.
    base = np.array([0,1,2,3,4,4])
    sizes = np.array([2,2,2,2,1,1])
    colors = np.array([0,2,0,2,1,2])
    if layer.q == 2:
        colors = (colors != 0).astype(int)
    elif layer.q == 1:
        colors *= 0
    n = layer.n
    t = np.indices((6,)*n).reshape(n,-1)
    key = np.zeros(t.shape[1], np.int32)
    for i in range(n):
        key = key*layer.q + colors[t[i]]
    for i,j in pairs(n):
        key = 2*key + np.isin((base[t[i]]-base[t[j]]) % 5, (1,4))
    h = lookup(layer.q,n)[key]
    assert h.min()>=0
    mass = np.zeros(layer.size, np.int64)
    np.add.at(mass, h, np.prod(sizes[t],axis=0))
    return mass*10**(7-n)


class TestSampling(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.engine = Engine()

    def test_six(self):
        self.assertEqual(regression.check(), F(4688093,15000000))

    def test_named_colors(self):
        self.assertEqual(len(checked_blocks(Layer(2,5))), 18)

    def test_constant_splits(self):
        layer = Layer(1,6)
        rho = F(2,5)
        target = F(1,50)
        c = Cells(layer,1,0)
        # w=0 and w=1, then the constant half. Check (4) before AM-GM.
        for w in (F(0), F(1), F(1,2)):
            s = 1-2*w
            r,d = rho*w*w,rho*(1-w)**2
            for delta,kappa in [(F(i,2),F(j,2)) for i,j in ((1,0),(-1,0),(0,1),(0,-1))]:
                rhs = ((r+d)/2 + (delta+kappa*s)*(r-d+s*rho)
                       + (rho/2-4*target)*abs(s))
                self.assertGreaterEqual(rhs, 2*target*(1+s*s))
            if w.denominator == 1:
                b,a,h = c.split_parts(int(w)*3,target)
                self.assertTrue(np.array_equal(h,a))
                self.assertTrue(np.all(b==b[0]))

    def test_real_point(self):
        e = self.engine
        rho = F(2,5)
        target = F(1,50)
        s = e.system(rho,rho,target,rho)
        a,b,u = e.layers
        v = [c5(l) for l in e.layers]
        x = a.projection(1,5) @ v[0]
        self.assertTrue(np.array_equal(x*6,b.projection(1,5)@v[1]))
        self.assertTrue(np.array_equal(x*42,u.projection(1,5)@v[2]))
        res = verify_point(s,np.concatenate(v).tolist(),target,rho)
        self.assertEqual(res['flips'],146904)
        self.assertEqual(res['blocks'],130)
        self.assertEqual(F(res['min_cost']),target)

    def test_triangle_packing(self):
        e = self.engine
        s = e.system(F('.31'),F('.32'),F(1,42),F('.373'))
        # Deliberately non-constant data distinguishes the two triangle orders.
        x = np.arange(e.size+1, dtype=float)
        for solver in ('clarabel','scs'):
            a,_,_,cones,_,_ = canonical(s,solver)
            start = cones['z']+cones['l']
            values = -a@x
            for k,blk in e.blocks:
                offset = e.offsets[k]
                layer = e.layers[k]
                mat = (blk.counts @ x[offset:offset+layer.size]).reshape(blk.dim,blk.dim)/layer.denom
                for j in range(blk.dim):
                    vec = mat[:j+1,j].copy() if solver=='clarabel' else mat[j:,j].copy()
                    vec *= np.sqrt(2)
                    vec[-1 if solver=='clarabel' else 0] = mat[j,j]
                    np.testing.assert_allclose(values[start:start+len(vec)],vec)
                    start += len(vec)
            self.assertEqual(start,len(values))

    def test_reject_corruption(self):
        d = read(DATA/'310.json.gz')
        e = self.engine
        s = e.system(F(d['lo']),F(d['hi']),F(d['target']),F(d['cap']),
                     flips=d['cuts'],etas=d['etas'])
        self.assertLess(check(s,d['cert'],F(d['goal']))['max_coeff'],0)
        with self.assertRaises(ValueError):
            check(s,d['cert'],F(1,42))
        d['cert']['ge'][0][1] = -1
        with self.assertRaises(ValueError):
            check(s,d['cert'],F(d['goal']))


if __name__ == '__main__':
    unittest.main()
