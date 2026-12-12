"""Block elimination. Every product, sum, and remainder fits the exact integer range."""
import sys
sys.dont_write_bytecode=True
import numpy as np
import json
from pathlib import Path
import Bridge159Interpolation as I
from Bridge159Common import P,rank


def mod(A):
    # Centered modular reduction. Nearest integer multiples keep all values small.
    assert np.max(np.abs(A),initial=0) < (1<<49)
    return A - np.rint(A/P)*P


def fast_rank(A,width=48):
    """Exact arithmetic, 65537 prime. Select independent rows in a narrow panel."""
    m,n=A.shape
    B=mod(A.astype(float))
    assert max(m,n)<10000
    total=0
    while m and n:
        w=min(width,n)
        col=B[:,:w].copy()
        rows=np.arange(m)
        piv=[]
        r=0
        for j in range(w):
            nz=np.flatnonzero(col[r:,j])
            if not len(nz):
                continue
            i=r+nz[0]
            if r!=i:
                col[[r,i]]=col[[i,r]]
                rows[[r,i]]=rows[[i,r]]
            piv.append(j)
            k=pow(int(col[r,j]),-1,P)
            col[r,j:]=mod(k*col[r,j:])
            col[r+1:,j:]=mod(col[r+1:,j:] - col[r+1:,j,None]*col[r,j:])
            r+=1
        if not r:
            B=B[:,w:]
        else:
            # Pivot rows in original order form a nonsingular square minor.
            M=np.hstack([B[rows[:r]][:,piv],np.eye(r)])
            for j in range(r):
                assert M[j,j]
                M[j,j:]=mod(M[j,j:]*pow(int(M[j,j]),-1,P))
                f=M[:,j].copy()
                f[j]=0
                M[:,j:]=mod(M[:,j:]-f[:,None]*M[j,j:])
            assert np.array_equal(M[:,:r],np.eye(r))
            inv=M[:,r:]
            lower=mod(B[rows[r:]][:,piv]@inv)
            B=mod(B[rows[r:],w:]-lower@B[rows[:r],w:])
        total+=r
        n-=w
        m-=r
    return total


def test(n,c,i,k,j):
    A=I.node(n,c,i)
    H=I.node(n,c,k)
    x=I.seed(len(A),j)
    return mod(I.krylov(A,H@x%P) - mod(H.astype(float)@I.krylov(A,x).astype(float))).astype(np.int64)%P


def checks():
    for size in (15,54,78):
        A=np.arange(size*size,dtype=np.int64).reshape(size,size)
        A=((A**3+21)%P)**3%P
        A[:,3]=A[:,0]+A[:,1]
        A[:,7]=0
        assert rank(A%P)==fast_rank(A)


if __name__=='__main__':
    checks()
    I.rank=fast_rank
    I.test=test
    data=[]
    for n,d in [(2,12),(3,1),(3,2)]:
        for c in [None,0,1,2]:
            z=I.run(n,c,d,limit=2)
            print(z,flush=True)
            data.append(z)
            Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
