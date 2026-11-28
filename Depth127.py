"""Check whether the checkerboard seam continues to cancel when the slab is deeper."""
from pathlib import Path
from tempfile import gettempdir
import sys
sys.path.append(str(Path(gettempdir()) / "ising-flint97"))
from flint import fmpz_mat

def probe(m,length,depth,aligned=4):
    n=m*length
    d=1<<n
    edges=[(i,i+length) for i in range(2*n-length)]
    edges.extend((i,i+1) for i in range(2*n) if i%length+1<length)
    layer=[aligned**sum(((s>>i)^(s>>j))&1==0 for i,j in edges) for s in range(d*d)]
    f=layer.copy()
    for _ in range(depth-1):
        for i in range(2*n):
            bit=1<<i
            for s in range(d*d):
                if s&bit: continue
                a,b=f[s],f[s^bit]
                f[s],f[s^bit]=aligned*a+b,a+aligned*b
        f=[a*b for a,b in zip(f,layer)]
    def reflect(s):
        return sum(((s>>(c*length+y))&1)<<((m-1-c)*length+y)
                   for c in range(m) for y in range(length))
    A=fmpz_mat([[f[reflect(i)|(j<<n)] for j in range(d)] for i in range(d)])
    checker=sum(1<<i for i in range(n) if (i//length+i%length)%2)
    B=fmpz_mat([[(-1)**((i.bit_count()+j.bit_count())%2)*A[i^checker,j^checker]
                for j in range(d)] for i in range(d)])
    M=A*B
    bad=next(((i,j,int(M[i,j]-(M[0,0] if i==j else 0))) for i in range(d)
              for j in range(d) if M[i,j]!=(M[0,0] if i==j else 0)),None)
    return bad

if __name__=="__main__":
    for m,l in [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2)]:
        print(m,l,[probe(m,l,n) for n in (m,m+1,m+2)])
