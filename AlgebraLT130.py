"""Integer minors for all coordinatewise-maximal excluded bidegrees."""
from pathlib import Path
import re,sys
from tempfile import gettempdir
sys.path.append(str(Path(gettempdir())/"ising-flint97"))
from flint import fmpz_mat
text=Path(__file__).with_name("BrickLT130.lean").read_text(encoding="utf-8-sig")
q=list(map(int,re.search(r'def expected.*?#\[([0-9,\s-]+)\]',text,re.S).group(1).split(",")))[::2]
N=len(q)
def cols(a,b):
    seq=[1]+[0]*(N-1)
    v=[]
    for j in range(b+1):
        v.extend([[0]*i+seq[:N-i] for i in range(a+1)])
        seq=[sum(x*y for x,y in zip(seq[:n+1],q[n::-1])) for n in range(N)]
    return v
def witness(a,b):
    rows=list(zip(*cols(a,b)))
    basis={}
    piv=[]
    for i,row in enumerate(rows):
        r=[v%1009 for v in row]
        for k,u in sorted(basis.items()):
            m=r[k]; r=[(v-m*w)%1009 for v,w in zip(r,u)]
        k=next((k for k,x in enumerate(r) if x),None)
        if k is None: continue
        basis[k]=[v*pow(r[k],-1,1009)%1009 for v in r];piv.append(i)
    if len(basis)!=len(rows[0]): return
    M=fmpz_mat([rows[i] for i in piv])
    d=M.det()
    assert d%1009
    return piv,d,M
def best():
    good=[(a,b) for a in range(N) for b in range(1,10) if (a+1)*(b+1)<=N and witness(a,b)]
    return [(a,b) for a,b in good if not any(c>=a and d>=b and (c,d)!=(a,b) for c,d in good)]
if __name__=='__main__':
    for a,b in best():
        rows,d,M=witness(a,b); print(a,b,rows,d%1009)
