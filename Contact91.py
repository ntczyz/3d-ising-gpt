"""Exact Fourier contact projection on an 8x8 torus over F_65537.

The time coordinate is x+y+z. Seven or fewer directed steps cannot wrap
this torus into the chosen endpoint from the origin.
"""
from itertools import permutations
import numpy as np
from Renewal91 import renewal


def contact_counts(goals):
    p,L=65537,8
    root=pow(3,(p-1)//L,p)
    assert pow(root,L,p)==1 and pow(root,L//2,p)!=1
    N=L*L
    invN,inv6,inv3=(pow(j,-1,p) for j in (N,6,3))
    k,q=np.ogrid[:N,:N]
    phases=np.array([pow(root,j,p) for j in range(L)],dtype=np.int64)
    def wave(a,pos,sign=1):
        return phases[(sign*((a//L)*pos[0]+(a%L)*pos[1]))%L]
    ports=((1,0),(0,1),(0,0))
    one=(1+wave(np.arange(N),ports[0])+wave(np.arange(N),ports[1]))%p
    out=[0]*len(goals)
    for P in range(N):
        r=L*((P//L-k//L-q//L)%L)+(P%L-k%L-q%L)%L
        w=one[k]*one[q]%p*one[r]%p
        g=sum(wave(k,i)*wave(q,j)%p*wave(r,l)%p for i,j,l in permutations(ports))*inv6%p
        for n in range(max(map(sum,goals))-1):
            for ix,v in enumerate(goals):
                if n!=sum(v)-2: continue
                end=[(v[0]-a,v[1]-b) for a,b in ports]
                phase=wave(k,end[0],-1)*wave(q,end[1],-1)%p*wave(r,end[2],-1)%p
                out[ix]=(out[ix]+int(np.sum(g*phase%p)))%p
            free=w*g%p
            row=(free.sum(axis=1)%p)*invN%p
            phi=(row-2*inv3*(int(row.sum())*invN%p))%p
            g=(free-phi[k]-phi[q]-phi[r])%p
            assert np.all(g.sum(axis=1)%p==0)
    return [(v*6*pow(invN,3,p))%p for v in out]


if __name__=='__main__':
    goals=[(1,1,1),(2,1,1),(2,2,1),(2,2,2)]
    got=contact_counts(goals)
    assert got==[renewal(v)[1]%65537 for v in goals]
    print(got)
