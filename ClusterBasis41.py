"""Recover a noncrossing cluster-star basis by linear programming; verify it over rationals."""
from itertools import combinations
from fractions import Fraction as F
from random import Random
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from Six41 import state
from Perron41 import endpoints,I

def partitions(n):
    if n==0:yield ();return
    for P in partitions(n-1):
        yield P+(1<<(n-1),)
        for j,b in enumerate(P):yield P[:j]+(b|(1<<(n-1)),)+P[j+1:]
def noncross(P):
    tag=[next(i for i,b in enumerate(P) if b>>k&1) for k in range(6)]
    return not any(tag[i]==tag[k] and tag[j]==tag[l] and tag[i]!=tag[j] for i,j,k,l in combinations(range(6),4))
def system():
    masks=[s for s in range(64) if s.bit_count()%2==0]
    cols=[P for P in partitions(6) if noncross(P)]
    M=np.array([[int(all((s&b).bit_count()%2==0 for b in P)) for P in cols] for s in masks])
    return masks,cols,M
def find():
    masks,cols,M=system()
    v=state(1,2,20);o=(0,1,2,5,4,3)
    actual=[sum(1<<o[i] for i in range(6) if s>>i&1) for s in masks]
    rnd=Random(41)
    for c in [F(9,10),F(19,20),F(99,100)]:
        rhs=np.array([float(F(v[s],v[0])/c**i.bit_count()) for s,i in zip(actual,masks)])
        for _ in range(10):
            opt=linprog([rnd.random() for _ in cols],A_eq=M,b_eq=rhs,method='highs')
            if not opt.success:continue
            used=np.where(opt.x>1e-10)[0]
            if len(used)!=32:continue
            J=sp.Matrix(M[:,used]).inv()
            hull=endpoints(1,2,20)
            target=[hull[s] for s in actual]
            den=sp.ilcm(*[x.q for x in J])
            mat=[[int(x*den) for x in J.row(i)] for i in range(32)]
            scaled=[v*(c.denominator**s.bit_count()*c.numerator**(6-s.bit_count())) for s,v in zip(masks,target)]
            bounds=[sum(v*x for v,x in zip(scaled,row)) for row in mat]
            if min(v.lo for v in bounds)>0:
                print('arms',c,'det-inverse denominator',den,'min weight LB',float(min(v.lo for v in bounds)/(den*c.numerator**6*(1<<150))))
                return [cols[j] for j in used],mat,int(den),c
    raise RuntimeError('No basis found')
if __name__=='__main__':find()
