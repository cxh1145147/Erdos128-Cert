"""§8.1 exact obstruction. No eigensolver or SDP solver is needed."""
if not __package__:  # Also support python path/to/this_script.py
    import sys
    from pathlib import Path as _Path
    sys.path.insert(0, str(_Path(__file__).resolve().parents[1]))
    __package__ = "erdos128_sdp"

from fractions import Fraction as F
from math import comb

import numpy as np

from .colored_flags import Layer, checked_blocks
from .linear import global_rows
from .witness import Cells, basic, small_masks

MASKS = (0, 1, 3, 7, 15, 31, 36, 37, 44, 45, 60, 61, 102,
         106, 110, 120, 121, 122, 126, 238, 246, 254, 510,
         656, 657, 659, 684, 692, 693, 700, 920, 922,
         954, 956, 1880, 1884, 2012, 4060)
NUM = (22623, 32506, 65744, 45279, 26823, 20609,
       14123, 40609, 18975, 76499, 3700, 60702,
       22399, 36423, 41544, 5114, 35389, 20583,
       60332, 23381, 19920, 27860, 14243, 1408,
       0, 38399, 7842, 417, 39218, 38908,
       2504, 21360, 40436, 40132, 3334, 9169, 16015, 5478)
DEN = 10**6
LO, HI, CAP, TARGET = map(F, ('.312', '.313', '.361', '1/39'))


def positive_definite(matrix):
    """Bareiss elimination. Each pivot is the next leading principal minor."""
    a = matrix.astype(object)
    prev = 1
    for i in range(len(a)):
        h = a[i, i]
        if h <= 0:
            return False
        t = h*a[i+1:, i+1:] - np.outer(a[i+1:, i], a[i, i+1:])
        assert not (t % prev).any()
        a[i+1:, i+1:] = t // prev
        prev = h
    return True


def check():
    layer = Layer(1, 6)
    assert tuple(g for g, _ in layer.reps) == MASKS
    assert min(NUM) >= 0 and sum(NUM) == DEN
    p = np.asarray(NUM, np.int64)
    rho = F(sum(x.bit_count()*v for x, v in zip(MASKS, NUM)), DEN*comb(6, 2))
    assert LO <= rho <= HI
    for b in checked_blocks(layer):
        assert positive_definite((b.counts @ p).reshape(b.dim, b.dim)), b.root
    fs = global_rows(layer, LO, HI, CAP, TARGET, condition=False) + basic(layer, TARGET, HI)
    for f in fs:
        values = f.rows @ p
        assert values.min() >= 0, (f.name, values.min(), values.argmin())
    for r, g in ((1, 0), (2, 1), (2, 0)):
        c = Cells(layer, r, g)
        for m in [0, *small_masks(c), (1 << len(c.labels))-1]:
            b, a, d = c.split_parts(m, TARGET)
            A, C = int(a @ p), int(d @ p)
            assert min(A, C) >= 0
            for v in b @ p:
                assert v >= 0 or int(v)**2 <= 4*A*C, (r, g, m, v)
    return rho


if __name__ == "__main__":
    rho = check()
    print(f"rho={rho} ({float(rho):.12f}), 10 positive definite blocks, all scalar checks passed")
