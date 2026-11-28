"""Floating-point cross-check of the two finite, variational bulk upper bounds."""
from itertools import product
from math import atanh, log, tanh
import numpy as np


def pressure(J, delta):
    R = 2
    plane = [(x,y,0) for x,y in product(range(-R,R+1),repeat=2) if abs(x)+abs(y)<=R]
    upper = [(x,y,z) for x,y,z in product(range(-R,R+1),range(-R,R+1),range(1,R+1))
             if abs(x)+abs(y)+z<=R]
    sites = plane + upper
    A = np.array(list(product((-1,1),repeat=len(plane))),dtype=float)
    B = np.array(list(product((-1,1),repeat=len(upper))),dtype=float)
    surface = np.zeros(len(A))
    inside = np.zeros(len(B))
    links = np.zeros((len(plane),len(upper)))
    for i,p in enumerate(sites):
        for j,q in enumerate(sites[:i]):
            if sum(abs(a-b) for a,b in zip(p,q))!=1:
                continue
            k = J
            if {p,q}=={(1,0,0),(2,0,0)}: k+=delta
            if {p,q}=={(0,0,0),(1,0,0)}: k-=delta
            if i<len(plane): surface+=k*A[:,i]*A[:,j]
            elif j>=len(plane): inside+=k*B[:,i-len(plane)]*B[:,j-len(plane)]
            else: links[j,i-len(plane)]=k
    W=np.exp(0.5*surface)*np.exp(A@links@B.T + inside).sum(axis=1)
    return log(W@W)/25


if __name__=='__main__':
    K=0.221654626
    J=25*K/12
    t=tanh(J)
    delta=atanh(t**3/2)
    D=(1-t*t)*t**6/((1+t**4)*(4-t**6))
    old,new=pressure(J,0),pressure(J,delta)
    assert new<old+log(1-D)/25<old
    print('K, J, uniform upper, shifted upper, guaranteed drop',K,J,old,new,-log(1-D)/25)
