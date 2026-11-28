"""Complementary source Schur pivots from exact, independently summed spin laws."""
from pathlib import Path
from tempfile import gettempdir
import sys
sys.path.append(str(Path(gettempdir()) / "ising-flint97"))
from flint import fmpq, fmpq_mat


def moment_law(n,edges,sign):
    # Edge tuple (i,j,b,a) means tanh(K_e)=b/a.
    weights = []
    for s in range(1<<n):
        weight = 1
        for i,j,b,a in edges:
            equal = ((s>>i)^(s>>j))&1 == 0
            weight *= a + sign*b*(1 if equal else -1)
        weights.append(weight)
    Z = sum(weights)
    c = [fmpq(sum(w*(-1)**((s&m).bit_count()) for s,w in enumerate(weights)),Z)
         for m in range(1<<n)]
    return Z,c


def gram(c,rows,cols):
    return fmpq_mat([[c[i^j] for j in cols] for i in rows])


def pivot(n,k,c,level):
    low = [m for m in range(1<<n) if m.bit_count()<k and (m.bit_count()-k)%2==0]
    block = gram(c,level,level)
    if not low: return block
    cross = gram(c,level,low)
    return block-cross*gram(c,low,low).solve(cross.transpose())


def verify(label,n,edges,part=None,full_gram=True):
    N = 1<<n
    zp,cp = moment_law(n,edges,1)
    zm,cm = moment_law(n,edges,-1)
    product = 1
    for _,_,b,a in edges: product *= a*a-b*b
    scalar = fmpq(N*N*product,zp*zm)
    allm = list(range(N))
    identity = lambda k: fmpq_mat([[int(i==j) for j in range(k)] for i in range(k)])
    if full_gram:
        assert gram(cp,allm,allm)*gram(cm,allm,allm) == scalar*identity(N)
        D = fmpq_mat(N,N)
        Dc = fmpq_mat(N,N)
        for i in allm:
            D[i,i] = fmpq(1,2)**i.bit_count()
            Dc[i,i] = fmpq(1,2)**(n-i.bit_count())
        M = D*gram(cp,allm,allm)*D
        H = Dc*gram(cm,allm,allm)*Dc
        delta = scalar*fmpq(1,4)**n
        eye = identity(N)
        assert H*M == delta*eye
        s = fmpq(-3,2)
        assert (H-(delta/s)*eye).inv() == -(s/delta)*eye - (s*s/delta)*(M-s*eye).inv()
    if part is not None:
        assert all(cm[m]==(-1)**((m&part).bit_count())*cp[m] for m in allm)
    same = []
    for k in range(n+1):
        ids = [m for m in allm if m.bit_count()==k]
        flip = [N-1-m for m in ids]
        p = pivot(n,n-k,cp,flip)
        q = pivot(n,k,cm,ids)
        assert p*q == scalar*identity(len(ids))
        if part is not None:
            signs = fmpq_mat([[(-1)**((m&part).bit_count()) if m==j else 0
                               for j in ids] for m in ids])
            assert q == signs*pivot(n,k,cp,ids)*signs
        same.append(p*pivot(n,k,cp,ids)==scalar*identity(len(ids)))
    print(label,"tiers",list(range(n+1)),"scalar",scalar,
          "unchanged-sign uncorrected product",same)
    if part is None:
        assert not all(same)
        # Already on the single-spin tier no diagonal sign change fixes
        # the triangle: a diagonal sign gauge must preserve entry magnitudes.
        assert abs(cm[3]) != abs(cp[3])
        print("nearest pair signed correlations",cp[3],cm[3])


if __name__ == "__main__":
    for height in [2,3]:
        edges = []
        for j in range(height):
            for i in range(3):
                v=3*j+i
                if i<2: edges.append((v,v+1,1,5))
                if j+1<height: edges.append((v,v+3,2,7))
        part = sum(1<<i for i in range(0,height*3,2))
        verify(f"{height}x3 open anisotropic",height*3,edges,part,full_gram=height==2)
    verify("triangle",3,[(0,1,1,5),(1,2,2,7),(2,0,3,11)])
