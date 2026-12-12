"""Float verification of the deleted-row responses against a direct spectral readout."""
import os
for key in ("OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","OMP_NUM_THREADS"):
    os.environ[key]="1"
import numpy as np
from scipy.optimize import brentq
from itertools import product
from pathlib import Path
import json


def blocks(w,n,t,site):
    states=np.arange(2**w)
    spins=1-2*((states[:,None]>>np.arange(w))&1)
    V=np.prod((1+t*spins[:,None,:]*spins[None,:,:])/2,axis=2)
    D=np.prod(1+t*spins[:,:-1]*spins[:,1:],axis=1)
    K=C=np.ones((1,1))
    wire=np.ones((len(states),1))
    for k in range(n):
        K=np.kron(V,K)
        b=np.zeros_like(K)
        g=len(C)
        for i in states:
            u=slice(i*g,(i+1)*g)
            b[u,u]=D[i]*wire[i,:,None]*C*wire[i,None,:]
        C=K@b@K.T
        wire=((V*D[None,:])[:,:,None]*wire[None,:,:]).reshape(len(states),-1)
    wt=wire[0]
    labels=np.arange(len(C))
    mask=1<<(w*(n-1)+site)
    left=labels[(labels&mask)==0]
    right=left^mask
    a=np.r_[left,right]
    S=C*np.sqrt(np.outer(wt,wt))
    norm=np.max(np.sum(S,axis=1))
    S=S[np.ix_(a,a)]/norm
    A=C[np.ix_(left,left)]/norm
    B=C[np.ix_(right,right)]/norm
    r=(1+t)/2
    s=(1-t)/2
    P=(r*r*A-s*s*B)/(r**4-s**4)
    Q=(r*r*B-s*s*A)/(r**4-s**4)
    return S,wt[left],wt[right],P,Q


def stats(w,n,t,site):
    S,f,g,P,Q=blocks(w,n,t,site)
    m=len(f)
    I=np.eye(m)
    r,s=(1+t)/2,(1-t)/2
    A,B,C=S[:m,:m],S[m:,m:],S[:m,m:]
    zmax=1/np.linalg.eigvalsh(A)[-1]
    levels=np.rint(np.log(f/g)/(2*np.arctanh(t))).astype(int)
    nodes={k:np.exp(2*k*np.arctanh(t)) for k in sorted(set(levels))}
    cuts={k:np.flatnonzero(levels!=k) for k in nodes}
    J=len(nodes)
    def deleted(z):
        L=s*s*np.linalg.solve(I-z*t*P*f,P)+r*r*np.linalg.solve(I+z*t*Q*f,Q)
        traces=[]
        for k,a in [(None,0.),*nodes.items()]:
            act=cuts[k] if k is not None else np.arange(m)
            h=z*(f[act]-a*g[act])
            V=np.linalg.solve(np.eye(len(h))-h[:,None]*L[np.ix_(act,act)],
                              h[:,None]*L[act,:])
            diag=np.diag(L)+np.sum(L[:,act]*V.T,axis=1)
            traces.append(z*g@diag)
        x=np.array([0.,*nodes.values()])
        vals=np.array(traces)
        for j in range(1,J+1):
            if j==J:
                E=vals[0]*np.prod(1+x[:j])
            vals=(vals[:-1]-vals[1:])/(x[j:]-x[:-j])
        return float(vals[0]*np.prod(1+x)),float(E)
    def direct(z):
        mu=np.linalg.eigvalsh(z*B+z*z*C.T@np.linalg.solve(I-z*A,C))
        v=mu.copy()
        for a in nodes.values():
            u=v
            v=v*(1+a)*mu/(1+a*mu)
        return np.sum(v),np.sum(u)
    # Derive zL and zU from reduced matrices, without the spectrum of S.
    trial=zmax/2
    while deleted(trial)[0]<=1: trial=(trial+zmax)/2
    zL=brentq(lambda z: deleted(z)[0]-1,0.,trial,xtol=1.e-14)
    D,E=deleted(zL)
    last=list(nodes.values())[-1]
    L=D/((1+last)*E-last*D)
    while (lambda x,y:x<=y)(*deleted(trial)): trial=(trial+zmax)/2
    zU=brentq(lambda z: (lambda x,y:x-y)(*deleted(z)),zL*.999,trial,xtol=1.e-14)
    zExact=1/np.linalg.eigvalsh(S)[-1]
    err=max(abs(a-b) for z in (zL,zU) for a,b in zip(deleted(z),direct(z)))
    assert err<1.e-7 and zL/zExact<1+1.e-8 and zU/zExact>1-1.e-8
    assert L<zL/zExact+1.e-8
    return dict(width=w,n=n,site=site,t=t,size=2*m,reduced_sizes=[len(x) for x in cuts.values()],
                J=J,zExact=zExact,zL=zL,zU=zU,lower_rel=1-zL/zExact,
                upper_rel=zU/zExact-1,gap=1-L,max_abs_check=err)


if __name__=="__main__":
    rows=[stats(w,n,t,i) for w,n,i in ((2,1,0),(2,2,0),(3,2,1),(4,2,1))
          for t in (.08,.15,.25,.5,.67)]
    for d in rows:
        print(d["width"],d["n"],d["t"],d["J"],
              *(f"{d[k]:.4g}" for k in ("lower_rel","upper_rel","gap","max_abs_check")))
    Path(__file__).with_suffix(".json").write_text(json.dumps(rows,indent=2)+"\n",encoding="utf8")

