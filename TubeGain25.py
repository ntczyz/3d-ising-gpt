"""Limiting packing bounds for a 2x2 tube with independent and exact face weights."""
from itertools import product
from math import cosh, exp, log, log1p, tanh
import numpy as np


def bound(K, corrected):
    states=list(product((-1,1),(-1,1),(0,1)))
    matrix=np.zeros((8,8))
    u=tanh(2*K)
    for i,(a,b,p) in enumerate(states):
        for j,(c,d,q) in enumerate(states):
            active=(c==d)+(a==c)+(b==d)
            weight=4*exp(K*(c+d))*cosh(2*K)**active
            if q:
                weight*=int(a==b==c==d)*u**(2 if corrected and p else 4)
            matrix[i,j]=weight
    rho=max(abs(np.linalg.eigvals(matrix)))
    return log(rho)/4+log(cosh(K))


if __name__=='__main__':
    K=0.221654626
    old,new=bound(K,False),bound(K,True)
    u=tanh(2*K)
    gain=log1p(u**6*(1-u*u)/(1+u**4)**2)/256
    assert old+gain < new
    print('independent, full, guaranteed lower increment:', old,new,gain)
