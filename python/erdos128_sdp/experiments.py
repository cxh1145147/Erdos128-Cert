"""Reproduce the report's slice probes and exact obstruction checks."""
if not __package__:  # Also support python path/to/this_script.py
    import sys
    from pathlib import Path as _Path
    sys.path.insert(0, str(_Path(__file__).resolve().parents[1]))
    __package__ = "erdos128_sdp"

from .solve_probe import Engine, probe, replay
from .certificate import read, save, require
from .model import BANDS, cap_for
from .primal import verify_point
from fractions import Fraction as F
from pathlib import Path
import argparse
import json

HERE = Path(__file__).resolve().parent
DATA = HERE/'evidence'
# Endpoints are thousandths of the ordered density. The floor T is a
# counterexample assumption for a conditional upper bound max(T, rounded dual).
SLICES = {
    '310': (310,320,'0.026'), '300': (300,310,'0.026'),
    '320': (320,330,'0.0255'), '280': (280,300,'0.026'),
    '330': (330,350,'0.025'), '250': (250,280,'0.026'),
    '312': (312,313,'0.0259'), '299': (299,301,'0.026'),
    '260': (250,260,'0.025'), '360': (360,373,'1/42'),
    '250a': (250,280,'0.025'), '280a': (280,300,'0.025'),
    '360a': (360,373,'1/44'), '299a': (299,301,'1/39'),
    '300a': (300,310,'0.026'),
}


def run(engine, name, out, rounds):
    l,h,t = SLICES[name]
    print(name,flush=True)
    # 300 retains the earlier cut set, 300a continues until separation.
    data,report = probe(engine,F(l,1000),F(h,1000),F(t),rounds=1 if name=='300' else rounds)
    print(name, data['goal'],report['checked'],flush=True)
    report['goal'] = data['goal']
    save(out/(name+'.json.gz'),data)
    (out/(name+'.json')).write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')


def obstruction(engine):
    point = read(DATA/'fixed_density.json.gz')
    require(F(point['lo'])==F(point['hi'])==F(5,16),'wrong pinned density')
    print('fixed', replay(engine,point),flush=True)
    lo = hi = F(5,16)
    for t in BANDS:
        s = engine.system(lo,hi,t,cap_for(t))
        result = verify_point(s,point['nums'],t,hi)
        print(t,'feasible at',result['rho'],'minimum objective component',
              float(F(result['min_cost'])),flush=True)


def verify_archive(engine):
    """Rebuild every model from its parameters. Never read coefficients from logs."""
    for name in ('band_point','reject_order6',*SLICES):
        data = read(DATA/(name+'.json.gz'))
        if name == 'band_point':
            require('nums' in data and
                    tuple(F(data[k]) for k in ('lo','hi','target','cap')) ==
                    (F('.31'),F('.32'),F('.02598'),F('.359')), 'wrong band point')
        if name == 'reject_order6':
            require(data.get('regression') is True and 'cert' in data,'wrong regression proof')
        if name in SLICES:
            l,h,t = SLICES[name]
            require(not data['regression'] and
                    (F(data['lo']),F(data['hi']),F(data['target']))==
                    (F(l,1000),F(h,1000),F(t)), 'mismatched slice')
            require(F(data['cap'])==cap_for(F(t)), 'wrong cap')
        result = replay(engine,data)
        if name in SLICES:
            report = json.loads((DATA/(name+'.json')).read_text(encoding='utf-8'))
            require(result == report['checked'] and data['goal']==report['goal'],
                    'mismatched report')
            print(name, 'upper', data['goal'], 'max integer', result['max_coeff'],flush=True)
        else:
            print(name,result,flush=True)
    obstruction(engine)


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('names',nargs='*')
    ap.add_argument('--out',type=Path,default=HERE/'rerun')
    ap.add_argument('--rounds',type=int,default=2)
    ap.add_argument('--targets',action='store_true')
    ap.add_argument('--verify-all',action='store_true')
    args = ap.parse_args()
    engine = Engine()
    if args.verify_all:
        verify_archive(engine)
    elif args.targets:
        obstruction(engine)
    else:
        args.out.mkdir(exist_ok=True)
        for tag in args.names or SLICES:
            run(engine,tag,args.out,args.rounds)
