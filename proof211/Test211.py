"""Test the one-kernel lift against Arisue-Fujiwara Table I.
Read only the literal table in ../proof209/Check209.py, not its code.
Use exact integers. Run with python -B proof211/Test211.py.
"""
import ast
from fractions import Fraction
from math import comb
from pathlib import Path

src = (Path(__file__).resolve().parents[1]/"proof209"/"Check209.py").read_text("utf8")
data = next(n for n in ast.walk(ast.parse(src)) if isinstance(n,ast.List)
            and len(n.elts)==23 and isinstance(n.elts[0],ast.Constant))
table = list(map(Fraction,ast.literal_eval(data)))
N = 2*len(table)
g = [0]*(N+1)
for i,f in enumerate(table,1):
    g[2*i] = int(f*2*i)
    assert g[2*i] == f*2*i

def halfwalk(k):
    # k unordered pairs of opposite moves distributed over x,y,z
    R = comb(2*k,k)*sum((comb(k,x)*comb(k-x,y))**2
                      for x in range(k+1) for y in range(k-x+1))
    assert R%2 == 0
    return R//2

R = [0]+[halfwalk(i) for i in range(1,N+1)]
def B(n):
    return 3*(-1)**(n-1)-sum(R[k]*(-1)**(n-k)*(
        comb(n+k,2*k)+comb(n+k-1,2*k)) for k in range(1,n+1))

def expint(b):
    # P from theta P=b*P
    p=[1]
    for n in range(1,len(b)):
        q = sum(b[i]*p[n-i] for i in range(1,n+1))
        assert q%n == 0
        p.append(q//n)
    return p

b = [0]+[B(i) for i in range(1,N+1)]
G,A = expint(g), expint(b)
Q = expint([x-y for x,y in zip(g,b)])
assert all(sum(A[i]*Q[n-i] for i in range(n+1))==G[n] for n in range(N+1))
assert all(x%2==0 for x in Q[1:])
U=[0]+[x//2 for x in Q[1:]]
miss=[]
for n in range(1,N+1):
    d=n&-n
    assert (g[n]-b[n])%(2*d)==0
    high=((g[n]-b[n])//(2*d))%2
    assert high == (U[n]+(U[n//2] if n%2==0 else 0))%2
    if high: miss.append(n)
    if n<=8 or n%8==0:
        print('index, modulus, predicted, actual, high:',n,2*d,b[n]%(2*d),g[n]%(2*d),high)
print('extra-bit failures:',miss)
print('odd coefficients of (G/A-1)/2:',[i for i,x in enumerate(U) if x%2])
print('first g, B:',g[:8],b[:8])
