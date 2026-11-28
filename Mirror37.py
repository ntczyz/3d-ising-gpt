import numpy as np
from itertools import product
from fractions import Fraction

def layout(h,m):
    n=h*m
    es=[(r*m+j,r*m+j+1) for r in range(h) for j in range(m-1)]
    es+=[(r*m+j,(r+1)*m+j) for r in range(h-1) for j in range(m)]
    return n,es,[r*m for r in range(h)]

def example(h,m,cut,it=180,save=False):
    n,es,center=layout(h,m)
    nn=1<<n
    s=np.arange(nn,dtype=int)[:,None]
    z=np.arange(nn,dtype=int)[None,:]
    pop=np.array([i.bit_count() for i in range(nn)])
    mask=(pop[s]<=cut)&(pop[s]%2==0)&(pop[s&z]%2==0)
    scale=4**n*8**len(es)*2**h
    def run(f):
        for i in center: f=f*np.where(z&(1<<i),1,2)
        for i,j in es:
            toggle=(1<<i)|(1<<j)
            equal=((z>>i)^(z>>j))%2==0
            f=np.where(equal,5*f+3*f[(s[:,0]^toggle),:],4*f)
        for i in range(n):
            f=np.where(s&(1<<i),3*f,5*f+4*f[:,(z[0,:]^(1<<i))])
        return np.where(mask,f,0)
    f=mask.astype(float)
    for j in range(it):
        f=run(f)
        f/=float(f.max())
    # Check integer witness at 10^-13 resolution; only the iterations above use float.
    witness=np.maximum(np.rint(f*10**17).astype('int64'),1)
    witness=np.where(mask,witness,0).astype(object)
    if save:
        from pathlib import Path
        Path(__file__).with_name(f"Mirror37Witness{h}x{2*m}_{cut}.dat").write_text(" ".join(map(str,witness[mask].tolist())),encoding="ascii")
    value=run(witness)
    num=value[mask]; den=witness[mask]*scale
    lower=min(Fraction(int(v),int(w)) for v,w in zip(num,den))
    upper=max(Fraction(int(v),int(w)) for v,w in zip(num,den))
    return lower,upper
if __name__=='__main__':
    for h,m in ((3,1),(3,2)):
        for k in range(0,h*m+1,2):
            lo,hi=example(h,m,k,save=(m==2))
            print(h,2*m,k,float(lo),float(hi))

