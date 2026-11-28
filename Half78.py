"""Build the half matrix from physical spin orbits, then check its whole polynomial."""
import numpy as np
from flint import nmod_mat,nmod_poly
from sympy import sqrt_mod

from Memory76 import grid
from Paired78 import pair_data


def half(p):
    t=5*pow(23,-1,p)%p
    edges=grid(3,4)
    def refl(s,h,v):
        return sum(1<<((2-i//4 if v else i//4)*4+(3-i%4 if h else i%4))
                   for i in range(12) if s>>i&1)
    def orbit(s):
        return sorted({refl(s,h,v)^flip for h in (0,1) for v in (0,1) for flip in (0,4095)})
    os=sorted({tuple(orbit(s)) for s in range(4096)})
    key={s:i for i,o in enumerate(os) for s in o}
    mask=sum(1<<i for i in range(12) if (i//4+i%4)%2)
    bar=[key[o[0]^mask] for o in os]
    keep=np.array([i for i,j in enumerate(bar) if i<j])
    mates=np.array([bar[i] for i in keep])
    assert len(keep)==288 and all(i!=j for i,j in enumerate(bar))
    reps=np.array([o[0] for o in os])
    cut=[sum(((s>>i)^(s>>j))&1 for i,j in edges) for s in map(int,reps)]
    D=np.array([pow(1+t,17-e,p)*pow(1-t,e,p)%p for e in cut])
    step=np.array([pow(1+t,12-d,p)*pow(1-t,d,p)*pow(2,-12,p)%p for d in range(13)])
    pc=np.array([s.bit_count() for s in range(4096)])
    T=D[:,None]*np.stack([step[pc[reps[:,None]^np.array(o)]].sum(axis=1)
                          for o in os],axis=1)%p
    j=D*(1-2*(pc[reps]%2))%p
    e=int(sqrt_mod(pow(1-t*t,17,p),p))
    for eta in (e,p-e):
        weights=np.array([eta*pow(int(x),-1,p)%p for x in j[keep]])
        def extend(rows):
            return (T[np.ix_(rows,keep)]+T[np.ix_(rows,mates)]*weights)%p
        H=(extend(keep)+((j[keep]*pow(eta,-1,p)%p)[:,None])*extend(mates))%p
        g=nmod_mat(H.tolist(),p).charpoly()
        assert g==pair_data(p)[2]
    print("both 288-dimensional blocks match the physical paired polynomial modulo",p)


if __name__=="__main__":
    for p in (1013,1021,1033): half(p)
