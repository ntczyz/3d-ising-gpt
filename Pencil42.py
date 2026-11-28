"""Reconstruct the four-step feedback matrices at a prime, independently of the Lean seed computations."""
from Delay42 import entry,ORB,orbit
import numpy as np
from sympy import GF, Matrix
from sympy.polys.matrices import DomainMatrix

def solve(p,q,prime=101):
    t=p*pow(q,-1,prime)%prime
    A=np.array([[sum(c*pow(t,k,prime) for k,c in enumerate(entry(s,r)))%prime for r in ORB] for s in ORB],dtype='int64')
    ids=[i for i,r in enumerate(ORB) if any(s&~117==0 for s in orbit(r))]
    seeds=np.eye(51,dtype='int64')[:,ids]
    V=seeds;m=[]
    for _ in range(8):m.append(V[ids]); V=A@V%prime
    G=np.block([[m[i+j] for j in range(4)] for i in range(4)])
    H=np.block([m[4:8]])
    F=DomainMatrix.from_Matrix(Matrix(G)).convert_to(GF(prime))
    C=H@np.array(F.inv().to_Matrix()).astype('int64')%prime
    V=seeds;history=[]
    for _ in range(24):
        current=V[ids]
        if len(history)==4:
            assert (C@np.vstack(history)%prime==current).all()
            history.pop(0)
        history.append(current)
        V=A@V%prime
    return int(F.det()),C
if __name__=='__main__':
    for p,q in [(7,32),(1,2),(41,188)]:
        print(p,q,'det mod 101',solve(p,q)[0])
