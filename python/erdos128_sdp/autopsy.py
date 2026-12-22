"""Recompute the old points, keeping both pair denominators distinct."""
from fractions import Fraction as F
from pathlib import Path

import numpy as np

from .certificate import read, require
from .colored_flags import Layer
from .profile import samples, terms

FILES = Path(__file__).with_name('evidence')


def inspect(name):
    d = read(FILES / (name+'.json.gz'))
    a = Layer(3,5)
    l = Layer(1,7)
    aa = np.array(d['nums'][:a.size],dtype=object)
    p = np.array(d['nums'][-l.size:],dtype=object)
    require(sum(p)==sum(aa)>0, 'inconsistent masses')

    def mean(layer,v,w):
        return F(w.reshape(-1,layer.denom).sum(axis=1)@v, sum(v)*layer.denom)

    c = a.colors
    masses = [mean(a,aa,c[0]==i) for i in range(3)]
    def matrix(edge):
        return [[mean(a,aa,((c[0]==i)&(c[1]==j))*edge) for j in range(3)] for i in range(3)]
    pair,edge = matrix(1),matrix(a.edge[0,1])
    cond = [[x/y for x,y in zip(v,w)] for v,w in zip(edge,pair)]
    e = l.edge
    deg = [mean(l,p,np.prod([e[0,j] for j in range(1,i+1)],axis=0)) for i in range(1,7)]
    cycle = mean(l,p,e[0,1]*e[1,2]*e[2,3]*e[3,0])
    matching = mean(l,p,e[0,1]*e[2,3])
    stars = mean(l,p,e[0,1]*e[0,2]*e[3,4]*e[3,5])
    choice=(5,20,599,114 if name=='fixed_density' else 45)
    data=samples(l,[5])
    keys,m,_ = data[choice[:2]]
    A,B=terms(data,choice,F(d['hi']))
    den=B@p
    require(den>0 and 45*(A@p)<den, 'missing five-root contradiction')
    require(pair[0][0]!=masses[0]**2 and stars!=deg[1]**2, 'expected product defects')
    return dict(mass=masses,pair=pair,edges=edge,conditional=cond,
                cut=edge[0][1]+edge[0][2],C=edge[2][2]/2,
                AB=(edge[0][0]+2*edge[0][1]+edge[1][1])/2,
                degrees=deg,variance=deg[1]-deg[0]**2,C4=cycle,
                AA_gap=pair[0][0]-masses[0]**2,rho_gap=matching-deg[0]**2,
                star_gap=stars-deg[1]**2,edge_bound=(matching-2*cycle)/(8*deg[0]),
                patterns=[int(x) for i,x in enumerate(keys) if choice[2]>>i&1],
                five_bound=F(A@p,den))


if __name__=='__main__':
    def fmt(x):
        if isinstance(x,list):
            return [fmt(y) for y in x]
        return float(x)
    for name in ('fixed_density','band_point'):
        print(name)
        for k,v in inspect(name).items():
            print(k,fmt(v),str(v) if k=='five_bound' else '')
