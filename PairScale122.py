import numpy as np
from fractions import Fraction
from scipy.linalg import eigh

def sample(h,w):
    N=h*w; idx=np.arange(1<<N,dtype=np.int64)
    inter=np.zeros_like(idx)
    for x in range(N):
        for y in ([x+w] if x+w<N else [])+([x+1] if x%w<w-1 else []):
            inter+=((idx>>x)^(idx>>y))&1
    count=h*(w-1)+w*(h-1)
    wt=np.array([61**(count-e)*39**e for e in map(int,inter)],dtype=object)
    for j in range(N):
        block=wt.reshape(-1,2,1<<j)
        u=block[:,0,:].copy();v=block[:,1,:].copy()
        block[:,0,:]=u+v;block[:,1,:]=u-v
    den=wt[0]
    pairs=[(1<<i)+(1<<j) for i in range(N) for j in range(i)]
    ii=np.array(pairs)
    gg=wt[ii];C=wt[np.bitwise_xor.outer(ii,ii)]*den-np.outer(gg,gg)
    v=gg.copy();moment=[]
    for n in range(5):
        moment.append(Fraction(int(gg@v),N*den**(2*n+2)))
        v=C@v
    chi=max(sum(wt[(1<<i)^(1<<j)] for j in range(N)) for i in range(N))/den
    radius=eigh(np.array(C/den**2,float),eigvals_only=True)[-1]
    print(h,w,'first five moments/area',[round(float(x),9) for x in moment],'spectral radius',round(radius,8),'finite row bound',round(chi**2,8))
if __name__=='__main__':
    for h,w in [(2,3),(3,3),(3,4),(4,4)]:sample(h,w)
