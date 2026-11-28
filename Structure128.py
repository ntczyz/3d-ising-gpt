import sympy as sp
from itertools import product

def flip(i): return i^7
def rev(i): return (i%2)*4+(i&2)+(i>>2)
def rows(c,r):
    basis=[]
    for i in range(8):
        if i!=min(i,rev(i),flip(i),rev(flip(i))): continue
        v=sp.zeros(8,1)
        for j,t in [(i,1),(flip(i),c),(rev(i),r),(rev(flip(i)),r*c)]: v[j]+=t
        if v[i]: basis.append(v/v[i])
    return sp.Matrix.hstack(*basis)
J=sp.Matrix(8,8,lambda i,j: (-1)**int(i).bit_count()*int(int(i)^2==int(j)))
def actual(a,depth=2):
    edges=[(0,3),(1,4),(2,5),(0,1),(1,2),(3,4),(4,5)]
    floor=[a**sum(((s>>i)^(s>>j))&1==0 for i,j in edges) for s in range(64)]
    v=floor
    for _ in range(depth-1):
        v=[floor[t]*sum(v[s]*a**(6-(s^t).bit_count()) for s in range(64)) for t in range(64)]
    return sp.Matrix(8,8,lambda i,j: v[int(i)+8*int(j)])
def block(M,c,r):
    P=rows(c,r)
    return (P.T*P).inv()*P.T*M*P
if __name__=='__main__':
 A=actual(2)
 B=J*A*J.T
 M=A*B
 for c,r in product([1,-1],repeat=2):
    N=block(M,c,r)
    print(c,r,N,sp.factor(N.charpoly().as_expr()),sep='\n')
