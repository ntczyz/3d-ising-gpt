"""Physical Perron vectors of diagonal simple-cubic tubes with two open y sites."""
from itertools import product
import numpy as np


def check(n,K):
    x=np.array(list(product((-1,1),repeat=n)),dtype=float)
    M=np.exp(K*((x+np.roll(x,-1,axis=1))@x.T))
    H=np.exp(K*(x@x.T))
    F=np.ones_like(H)
    for _ in range(1000):
        Fnew=H*(M@F@M.T)
        scale=np.linalg.norm(Fnew)
        Fnew/=scale
        if np.max(np.abs(F-Fnew))<3e-15: break
        F=Fnew
    F=Fnew
    assert np.linalg.norm((H*(M@F@M.T))/scale-F)<2e-12
    eig=np.linalg.eigvalsh(F)
    diag=np.diag(F)
    cor=F/np.sqrt(diag[:,None]*diag[None,:])
    dist=(n-x@x.T)/2
    assert np.max(cor-np.exp(-2*K*dist))<2e-12
    assert np.linalg.eigvalsh(cor)[0]>=(1-np.exp(-2*K))**n-2e-12
    assert eig[0]>0
    if n<=3:
        # Independent enumeration: actual grid edges from the lower slice
        # to the upper, plus all y bonds in the upper slice.
        states=list(product(range(len(x)),repeat=2))
        T=np.empty((len(states),len(states)))
        for i,(a,b) in enumerate(states):
            for j,(c,d) in enumerate(states):
                E=sum(x[a,k]*x[b,k]+sum(x[t,k]*x[u,k]+x[t,(k+1)%n]*x[u,k]
                      for t,u in ((a,c),(b,d))) for k in range(n))
                T[i,j]=np.exp(K*E)
        assert np.linalg.norm(T@F.ravel()/scale-F.ravel())<2e-12
    prob=eig[::-1]**2/(eig@eig)
    rho=(F@F.T)/np.sum(F*F)
    assert abs(np.sum(rho*rho)-prob@prob)<1e-12
    kept=np.searchsorted(np.cumsum(prob),.99)+1
    print(n,len(eig),float(scale),float(eig[0]),int(kept),float(prob@prob))


if __name__=="__main__":
    for n in range(2,7):
        check(n,.25)
