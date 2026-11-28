"""Independent exact finite-field tests of thickness recurrences at four grades."""
import numpy as np
import sympy as sp
P=1009
def run(h,w):
    A=h*w;nstate=1<<A
    idx=np.arange(nstate,dtype=np.int64)
    edges=[(i,i+w) for i in range(A-w)]+[(i,i+1) for i in range(A) if i%w<w-1]
    E=sum(((idx>>i)^(idx>>j))&1 for i,j in edges)
    p=np.array([pow(39,int(k),P)*pow(61,len(edges)-int(k),P)%P for k in E],dtype=np.int64)
    p=p*pow(int(sum(p))%P,-1,P)%P
    signs=np.array([[(-1)**((s&x).bit_count()) for x in range(nstate)] for s in range(nstate)],dtype=np.int64)
    g=signs@p%P
    S=[s for s in range(nstate) if s.bit_count()==2]
    C=np.array([[(g[i^j]-g[i]*g[j])%P for j in S] for i in S],dtype=np.int64)
    denom=np.array([int(x)%P for x in sp.Matrix(C.tolist()).charpoly().all_coeffs()],dtype=np.int64)
    nmax=4*len(S)+24; M=nmax+6
    # Contract the physical even Walsh transfer with all source sectors, including six sources.
    even=[s for s in range(nstate) if s.bit_count()%2==0]
    G=g[np.bitwise_xor.outer(even,even)]
    f=np.zeros((len(even),M+1),dtype=np.int64); f[0,0]=1
    logs=[np.zeros(M+1,dtype=np.int64)]
    js=np.arange(M+1)
    for n in range(1,nmax+2):
        tmp=G@f%P
        for i,s in enumerate(even):
            shift=s.bit_count()//2; f[i]=0; f[i,shift:]=tmp[i,:M+1-shift]
        raw=g[even]@f%P
        log=np.zeros(M+1,dtype=np.int64)
        for k in range(1,M+1):
            log[k]=(raw[k]-int((js[1:k]*log[1:k])@raw[k-1:0:-1])*pow(k,-1,P))%P
        logs.append(log)
    D=np.array([1],dtype=np.int64)
    for r in range(4):
        D=np.convolve(D,denom)%P
        seq=[0]+[int((logs[n+1][n+1+r]+logs[n-1][n+1+r]-2*logs[n][n+1+r])%P) for n in range(1,nmax+1)]
        check=np.convolve(seq,D)%P
        # Only testing coefficients whose full input is present (not padding).
        start=len(D)+r+4
        assert not np.any(check[start:nmax+1])
        print(h,w,r,len(D)-1,start,nmax,seq[1:4],flush=True)
if __name__=='__main__':
    for h,w in [(2,2),(2,3)]:run(h,w)

