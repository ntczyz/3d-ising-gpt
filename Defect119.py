"""Exact series at rational vertical and rung couplings, all spin states."""
import sympy as S
from itertools import product
from pathlib import Path
R=S.Rational
a,b,p=R(13,20),R(5,16),R(13,17)

def spin(x,j):return 1-2*((x>>j)&1)
def col(x,j):return (x>>(2*j))&3
def odd(x):return spin(x,0)!=spin(x,1)
def weight(x):return R(25,52) if odd(x) else 1
def right(x):return R(4,5) if odd(x) else 1
P=S.Matrix([[R(3,2)**(2-(x^y).bit_count())*R(1,2)**(x^y).bit_count()*weight(y)*right(y)/right(x)/R(40,13) for y in range(4)] for x in range(4)])
U=S.Matrix([[1,int(not odd(x))-p,(spin(x,0)+spin(x,1))//2,(spin(x,0)-spin(x,1))//2] for x in range(4)])
def kron(M,w):
    out=S.Matrix([[1]])
    for _ in range(w):out=S.kronecker_product(out,M)
    return out

def solve(w,n):
    N=4**w;one=S.ones(N,1);zero=S.zeros(N,1)
    V=kron(P,w); basis=kron(U,w); inv=kron(U.inv(),w)
    eigs=[S.prod([1,a*b,a,b][col(x,j)] for j in range(w)) for x in range(N)]
    H=[one]+[zero.copy() for _ in range(n)]
    for k in range(2*w-2):
        v=S.Matrix([spin(x,k)*spin(x,k+2) for x in range(N)])
        for j in range(n,0,-1):H[j]+=v.multiply_elementwise(H[j-1])
    M=[V*S.diag(*h) for h in H]
    lam=[1]; f=[one]; logs=[zero]
    for j in range(1,n+1):
        raw=sum((M[i]*f[j-i] for i in range(1,j+1)),zero)
        lam.append((inv[0,:]*raw)[0])
        raw-=sum((lam[i]*f[j-i] for i in range(1,j)),zero)
        spec=inv*raw
        f.append(basis*S.Matrix([0]+[spec[i]/(1-eigs[i]) for i in range(1,N)]))
        logs.append(f[j]-sum((k*logs[k].multiply_elementwise(f[j-k]) for k in range(1,j)),zero)/j)
    return M,lam,f,logs

def fused(M,lam,f,a,sg,n):
    N=16;zero=S.zeros(N,1)
    op=S.eye(N)-a*M[0]
    obs=S.Matrix([R(spin(x,2)+sg*spin(x,3),2) for x in range(N)])
    g=[]; u=[]
    for j in range(n+1):
        rhs=sum((lam[i]*f[j-i].multiply_elementwise(obs) for i in range(j+1)),zero)
        rhs+=sum(((a*M[i]-lam[i]*S.eye(N))*g[j-i] for i in range(1,j+1)),zero)
        g.append(op.inv()*rhs)
        u.append(g[j]-sum((f[i].multiply_elementwise(u[j-i]) for i in range(1,j+1)),zero))
    return g,u

def cert(name,v):
    def lit(x):
        r=R(x);return f'({r.p}/{r.q}:Rat)'
    def arr(row):return '#['+', '.join(lit(x) for x in row)+']'
    return 'def '+name+' : Array (Array Rat) := #['+',\n'.join(arr(row) for row in v)+']\n'
def observe(v,i,j):
    return sum(spin(x,i)*spin(x,j)*t for x,t in enumerate(v))/len(v)

if __name__=='__main__':
    M,lam,f,_=solve(2,3)
    out=cert('f',f)+cert('lam',[lam]);values=[]
    for name,k,sg in [('plus',a,1),('minus',b,-1)]:
        g,u=fused(M,lam,f,k,sg,3)
        values.append(sum(spin(x,0)*t for x,t in enumerate(u[3]))/16)
        out+=cert(name,g)+cert(name+'Quotient',u)
    _,L,V,Z=solve(3,4)
    full=[observe(Z[4],0,k) for k in (4,5)]
    assert full==[2*(values[0]+sg*values[1]) for sg in (1,-1)]
    out+=cert('full',V)+cert('eig',[L])+cert('logFull',Z)
    Path('DefectData119.lean').write_text('import Mathlib.Data.Rat.Lemmas\nnamespace DefectData119\n'+out+'end DefectData119\n',encoding='utf8')
    for x in full:print(x,float(x))
