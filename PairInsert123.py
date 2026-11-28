from fractions import Fraction as Q
import numpy as np
from scipy.linalg import eigh
def table(h,w):
    A=h*w; size=1<<A
    Es=[(k,k+w) for k in range(A-w)]+[(k,k+1) for k in range(A) if k%w<w-1]
    def wt(s):
        k=sum(((s>>i)^(s>>j))&1 for i,j in Es)
        return 61**(len(Es)-k)*39**k
    G=np.array([wt(s) for s in range(size)],dtype=object)
    for j in range(A):
        v=G.reshape(-1,2,1<<j);a=v[:,0,:].copy();b=v[:,1,:].copy()
        v[:,0,:]=a+b;v[:,1,:]=a-b
    g=np.array([Q(s,G[0]) for s in G],dtype=object)
    s=[i for i in range(size) if i.bit_count()==2]; f=[i for i in range(size) if i.bit_count()==4]
    v=g[s];b=g[f]
    C=g[np.bitwise_xor.outer(s,s)]-np.outer(v,v)
    B=g[np.bitwise_xor.outer(s,f)]-np.outer(v,b)
    u=C@v;norm=v@v
    end=B@b-norm*u
    D=B@B.T-np.outer(u,u)-norm*(C@C)
    hist=[v]
    for n in range(1,5):
        val=2*(end@hist[-1])+sum(hist[k]@D@hist[n-2-k] for k in range(n-1))
        hist.append(C@hist[-1])
        print(h,w,n,float(v@hist[-1]/A),float(val/A))
if __name__=='__main__':
    table(2,3);table(3,3)
