"""Exact rational cross-checks for a transverse edge joining two stars.

All pressure calls enumerate genuine spin-boundary states via Support141; the
Narayana formula and resummed central-bond response are computed independently.
The binomial folding check compares a full (edge-parity) transfer, row by row.
"""
from fractions import Fraction as Fr
from math import comb
from itertools import product
from pathlib import Path
import hashlib
import json
import networkx as nx
from Support141 import K, u, pressure

def path(orders):
    graph = nx.path_graph(len(orders)+1)
    for i,m in enumerate(orders):
        graph[i][i+1]['m'] = m
    return pressure(graph)

def narayana(n):
    if not n: return K.one
    return sum((comb(n,j)*comb(n,j+1)*u**j/n for j in range(n)), K.zero)

def central_series(n):
    """Expand d(R+d)=uc² and the proposed H through degree n in c²."""
    zero = K.zero
    R = 1-u
    def const(x): return [x]+[zero]*n
    def add(*x): return [sum(t,zero) for t in zip(*x)]
    def scale(x,f): return [v*f for v in x]
    def mul(x,y):
        return [sum((x[j]*y[k-j] for j in range(k+1)),zero) for k in range(n+1)]
    def inv(x):
        y=[1/x[0]]
        for k in range(1,n+1):
            y.append(-sum((x[j]*y[k-j] for j in range(1,k+1)),zero)/x[0])
        return y
    d=const(zero)
    for k in range(1,n+1):
        d[k]=((u if k==1 else zero)-mul(d,d)[k])/R
    P=add(const(R**2*(1+5*u+u**2)),scale(d,2*R*(1+8*u+u**2)),
          scale(mul(d,d),1+14*u+u**2))
    G=add(const(R),scale(d,2))
    D=scale(mul(add(const(R),d),mul(G,mul(G,G))),R**2)
    return scale(mul(mul(d,P),inv(D)),1+u)

def fold(p,q):
    """Compare every grouped transfer entry from every raw source parity state."""
    a,b,c,v=map(Fr,('2/7','3/8','4/9','1/5'))
    def bin_weight(p,i,j,x):
        return sum(comb(i,h)*comb(p-i,j-h)*x**(i+j-2*h)
                   for h in range(max(0,j-(p-i)),min(i,j)+1))
    states=list(product(range(1<<p),range(1<<q),range(2)))
    for i,j,z in states:
        h,k=i.bit_count(),j.bit_count()
        half=(h+k+((h+z)%2)+((k+z)%2))//2
        groups={}
        for I,J,Z in states:
            key=I.bit_count(),J.bit_count(),Z
            dest=v**half*a**((i^I).bit_count())*b**((j^J).bit_count())*c**(z^Z)
            groups[key]=groups.get(key,0)+dest
        for (H,K,Z),value in groups.items():
            assert value==v**half*c**(z^Z)*bin_weight(p,h,H,a)*bin_weight(q,k,K,b)
    return len(states)

def main():
    paths={}
    for L in range(1,6):
        exact=path([2]*L)
        assert exact==u*narayana(2*L-2)/(1-u)**(2*L-1)
        paths[L]=str(exact)
    central={}
    for k,h in enumerate(central_series(4)[1:],start=1):
        assert h==path([2,2*k,2])
        closed=(-1)**(k-1)*k*comb(2*k,k)*u**k*(1+u)*((k+1)*(1+u)**2+6*u)/(2*(k+1)*(1-u)**(2*k+3))
        assert h==closed
        central[k]=str(h)
    graph=nx.cycle_graph(4)
    nx.set_edge_attributes(graph,1,'m')
    square=pressure(graph)
    assert square==(1+u)*(1+8*u+u**2)/(1-u)**3
    folding={f'{p},{q}':fold(p,q) for p,q in [(1,1),(2,1),(1,3),(2,2),(3,2)]}
    print('full rational path/central-bond/square checks and every folded row: passed')
    root=Path(__file__).resolve().parent
    data={'checked_path_lengths':paths,'checked_central_repetitions_n_in_c^(2n)':central,
          'square':str(square),'compared_raw_row_counts':folding}
    for f in ['StarGlue142.lean','Support141.py','StarGlue142.py']:
        data.setdefault('source_sha256',{})[f]=hashlib.sha256((root/f).read_bytes()).hexdigest()
    (root/'StarGlue142.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf-8')
if __name__=='__main__': main()
