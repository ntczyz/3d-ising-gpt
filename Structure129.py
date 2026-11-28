"""Symbolic checker defect for 2 x 3 x 2. Each aligned physical bond weighs a=exp(2K)."""
from itertools import permutations
from pathlib import Path
from tempfile import gettempdir
import sys
sys.path.append(str(Path(gettempdir())/"ising-flint97"))
from flint import fmpz_poly as P

def mv(A,B): return [[sum((a*b for a,b in zip(row,col)),P([])) for col in zip(*B)] for row in A]
def det3(M): return sum((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))*M[0][p[0]]*M[1][p[1]]*M[2][p[2]] for p in permutations(range(3)))
def terms(c,r,s):
    rev=(s&1)*4+(s&2)+(s>>2)
    return [(s,1),(7^s,c),(rev,r),(7^rev,c*r)]
def block(A,c,r):
    cols=[]
    for s in range(8):
        d={k:sum(v for u,v in terms(c,r,s) if u==k) for k in range(8)}
        if d[s]>0 and s==min(k for k in range(8) if d[k]):
            cols.append((s,[d[k]//d[s] for k in range(8)]))
    return [[sum(A[i][k]*v[k] for k in range(8)) for _,v in cols] for i,_ in cols]

def compute():
    a=P([0,1])
    edges=[(0,3),(1,4),(2,5),(0,1),(1,2),(3,4),(4,5)]
    floor=[sum(((i>>u)^(i>>v))&1==0 for u,v in edges) for i in range(64)]
    power=[a**i for i in range(21)]
    def amp(t): return sum(power[floor[t]+floor[s]+6-(t^s).bit_count()] for s in range(64))
    A=[[amp(i+8*j) for j in range(8)] for i in range(8)]
    B=[[(-1)**((i.bit_count()+j.bit_count())%2)*A[i^2][j^2] for j in range(8)] for i in range(8)]
    M=mv(A,B)
    E=block(M,1,1)
    g=block(M,1,-1)[0][0]
    s=sum(E[i][i] for i in range(3))
    t=sum(E[i][i]*E[j][j]-E[i][j]*E[j][i] for i in range(3) for j in range(i+1,3))
    d=det3(E)
    disc=s*s*t*t-4*t**3-4*s**3*d-27*d*d+18*s*t*d
    atg=g**3-s*g*g+t*g-d
    for p in [disc,atg]:
        co=list(p(P([1,1])))
        i=next(i for i,x in enumerate(co) if x)
        print(p.degree(),i, len(co)-i, min(co[i:]),max(co[i:])>0,all(x>0 for x in co[i:]),all(x<0 for x in co[i:]))
        print([(q.degree(),e) for q,e in p.factor()[1]])
    print('g(a)=',g.factor())
    return E,g,disc,atg
if __name__=='__main__':compute()
