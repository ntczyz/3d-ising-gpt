"""Exact five-edge double star and finite-distance transfer of its two branching caps."""
from itertools import product, combinations
from math import comb, factorial
from collections import Counter
from pathlib import Path
import json
import networkx as nx
from sympy import QQ
from sympy.polys.fields import field
from Support141 import K, u, pressure, phase

def cap_from_rails():
    """Resolvent of the true even and center-spin-flipped three-rail transfers."""
    F,U,w=field('u,w',QQ)
    zero=(0,0)
    inds=sorted(product(range(3),repeat=2),key=sum)
    def sub(a,b): return tuple(j-k for j,k in zip(a,b))
    def fit(a,b): return all(k<=j for j,k in zip(a,b))
    def par(a): return tuple(j%2 for j in a)
    def even(a): return U if any(par(a)) else F.one
    def odd(a): return U if par(a)==(1,1) else F.one
    def toggles(a,table):
        return sum((table[sub(a,d)] for d in ((0,1),(1,0),(1,1)) if fit(a,d)),F.zero)
    def conv(a,A,B):
        return sum((v*B[sub(a,i)] for i,v in A.items() if fit(a,i) and sub(a,i) in B),F.zero)
    V={zero:F.one}; lam={zero:F.one}
    for a in inds[1:]:
        lower=toggles(a,V)
        if any(par(a)): V[a]=(even(a)*lower-conv(a,lam,V))/(1-even(a))
        else: V[a]=F.zero;lam[a]=lower
    X={}; G={}
    for a in inds:
        X[a]=(conv(a,lam,V)+w*odd(a)*toggles(a,X)-conv(a,lam,X))/(1-w*odd(a))
    left={a:v/even(a) for a,v in V.items()}
    A={a:conv(a,left,X) for a in inds if not any(par(a))}
    B={a:conv(a,left,V) for a in inds if not any(par(a))}
    for a in A: G[a]=A[a]-conv(a,B,G)
    R=1-U
    P=cap_numerators(U)
    candidate=(4*U**2/(1-U*w)+sum((v/(1-w)**(i+1) for i,v in enumerate(P)),F.zero))/R**4
    assert G[(2,2)]==candidate
    return G[(2,2)]

def cap_numerators(U):
    R=1-U
    return [2*U*(U-2)*(U+1),2*U*(U**2-2*U+4)*R,
            2*(3*U**2-5*U+1)*R**2,2*(3*U-2)*R**3,2*R**4]

def actual(length):
    tree=nx.path_graph(length+1)
    tree.add_edges_from([(0,'a'),(0,'b'),(length,'p'),(length,'q')])
    nx.set_edge_attributes(tree,2,'m')
    return pressure(tree)

def embeddings():
    by_chords=Counter();by_horizontal=Counter()
    for vertical in (False,True):
        for left in combinations([(-1,0),(0,1),(0,-1)],2):
            for right in combinations([(2,0),(1,1),(1,-1)],2):
                edges=[((0,0),(1,0))]+[((0,0),p) for p in left]+[((1,0),p) for p in right]
                points=set(p for e in edges for p in e)
                adj=sum(abs(x-X)+abs(y-Y)==1 for (x,y),(X,Y) in combinations(points,2))
                by_chords[adj-5]+=1
                nh=sum(e[0][0]!=e[1][0] for e in edges)
                by_horizontal[5-nh if vertical else nh]+=1
    assert by_chords=={0:4,1:12,2:2} and by_horizontal=={1:1,2:8,3:8,4:1}
    return dict(by_chords),dict(by_horizontal)

def repeated(x,n):
    return sum((k*x**i for i,k in enumerate(n)),0)

def laurent(f):
    A=1+u;g=f;n=0
    while not g.denom(-1):
        g=g*A;n+=1
    vals=[]
    for j in range(n):
        s=g.numer(-1)/g.denom(-1)
        vals.append(s);g=(g-s)/A
    return vals

def basis_product(i,j):
    """Newton-binomial product in the shifted basis binom(r+i,i)."""
    for k in range(min(i,j)+1):
        c=factorial(i+j-k)//(factorial(k)*factorial(i-k)*factorial(j-k))
        yield i+j-k,(-1)**k*c

def gluing_one(U):
    """Independent indefinite sum over terminal separations r at a single bridge."""
    p=cap_numerators(U);c=4*U**2;R=1-U
    pairs=sum(p[i]*p[j]*sum(c0/R**(d+1) for d,c0 in basis_product(i,j))
              for i in range(5) for j in range(5))
    mixed=2*c*sum(p[i]/(1-U**2)**(i+1) for i in range(5))
    return (pairs+mixed+c**2/(1-U**3))/R**8

def series(n,N):
    """a_0,...,a_N for expansion of (1-y)^(-n)."""
    return [1]+[comb(n+r-1,r) if n else 0 for r in range(1,N+1)]

def cap_bridge_length(U,L):
    """Exact constant term, fixed physical rational U, arbitrary positive bridge length L.
    For the product of two coefficients in r the only modes are 1,U^r,U^(2r).
    Known maximal degrees bound the rational Hadamard denominators, so a
    finite initial segment determines the exact infinite sum."""
    m=L-1;R=1-U
    def conv(A,B,N):
        return [sum(A[j]*B[k-j] for j in range(k+1)) for k in range(N+1)]
    # S(y) has polynomial part in r of degree 4+2m and one U^r mode.
    # Q(y)^2/(1-y)^(2m) has degrees 9+2m,1 at the modes 1,U^r.
    # The remaining factor (1-y)^(-2m) has degree 2m-1 when m>0.
    roots=[(1,9+4*m),(U,5+2*m),(U**2,1)]
    D=[1]
    for x,e in roots:
        for _ in range(e): D=[d-(D[i-1]*x if i else 0) for i,d in enumerate(D+[0])]
    N=len(D)-2
    p=cap_numerators(U)
    q=[(4*U**2*U**r+sum(v*comb(r+i,i) for i,v in enumerate(p)))/R**4 for r in range(N+1)]
    ext=series(2*m,N)
    S=conv(q,ext,N)
    T=conv(conv(q,q,N),ext,N)
    a=[S[r]**2-T[r]*ext[r] for r in range(N+1)]
    P=[sum(D[j]*a[r-j] for j in range(r+1)) for r in range(N+1)]
    return R**(2*m)*repeated(U,P)/repeated(U,D)

def run():
    cap=cap_from_rails()
    chords,horiz=embeddings()
    lengths={}
    numer=[1,27,197,754,1825,3015,3550,3015,1825,754,197,27,1]
    G=4*u**2*repeated(u,numer)/((1-u)**9*(1+u)**5*(1+u+u**2))
    assert G==gluing_one(u)
    for ell in (1,2,3):
        f=actual(ell); ls=laurent(f)
        if ell==1: assert G==f
        assert len(ls)==2*ell+3 and ls[0]==QQ(1,2**(2*ell+3))
        assert phase(f)==(len(ls),sum(ls))
        for val in (QQ(1,4),QQ(2,3)):
            assert cap_bridge_length(val,ell)==f.numer(val)/f.denom(val)
        lengths[ell]={'exact_q_u':str(f),'laurent_most_singular_first':list(map(str,ls)),
                      'alternating_constant':str(sum(ls))}
    out={'actual_graph_and_separate_cap_check':lengths,'cap_resolvent':str(cap),
         'embeddings_by_extra_edges':chords,'embeddings_by_horizontal_edges':horiz}
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    print('Cap/actual transfer, Laurent, embedding, component permutations checked.')
if __name__=='__main__': run()
