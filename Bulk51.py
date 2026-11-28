"""Symbolic pure-q pressure via finite active-site linked subtraction."""
from functools import cache
from itertools import combinations,permutations
from math import comb
from Repeated48 import F,h
from Animals44 import animals,norm,nbr
from sympy import factor,cyclotomic_poly, symbols

@cache
def finite(n,edges,m):
    masks=range(1<<n)
    d=[h**(2*s.bit_count()-sum(s&e==e for e in edges)) for s in masks]
    f={(0,k): F.one if k==0 else F.zero for k in range(m+1)}
    lam=[F.one];log=[F.zero]
    for k in range(m+1):
        if k:
            lam.append(sum((f[s,k-s.bit_count()] for s in masks if 0<s.bit_count()<=k),F.zero))
            log.append(lam[k]-sum(i*log[i]*lam[k-i] for i in range(1,k))/k)
        for s in range(1,1<<n):
            if s.bit_count()+k>m:continue
            rhs=sum((f[u,k-(u&~s).bit_count()] for u in masks if u!=s and (u&~s).bit_count()<=k),F.zero)
            f[s,k]=(d[s]*rhs-sum(lam[i]*f[s,k-i] for i in range(1,k+1)))/(1-d[s])
    return log[m]

def pressure(m):
    linked={};total=F.zero
    for group in animals(m):
        for pts in group:
            n=len(pts)
            edges=tuple((1<<i)|(1<<j) for i,j in combinations(range(n),2) if pts[i] in nbr(*pts[j]))
            edges=min(tuple(sorted((1<<perm[i])|(1<<perm[j]) for i,j in combinations(range(n),2) if ((1<<i)|(1<<j)) in edges)) for perm in permutations(range(n)))
            val=finite(n,edges,m)-sum(linked.get(norm(u),F.zero) for k in range(1,n) for u in combinations(pts,k))
            linked[pts]=val;total+=val
    return total,linked

def cleared_at(value,n):
    from sympy import Poly,QQ
    t=symbols('h'); modulus=Poly(cyclotomic_poly(n,t),t,domain=QQ)
    a,b=((1-h**n)*value).as_expr().as_numer_denom()
    A,B=(Poly(z,t,domain=QQ) for z in (a,b))
    return (A*B.invert(modulus)).rem(modulus).as_expr()

if __name__=='__main__':
    from sympy import Rational
    root=symbols("h")
    expected=[1,-Rational(2,3),Rational(3,8),-(34*root**3+34*root**2+56)/5,Rational(73,648)]
    for m in range(1,6):
        total,terms=pressure(m)
        assert cleared_at(total,m+1)==expected[m-1]
        print(m,'pole value',cleared_at(total,m+1),flush=True)
        predicted=F.zero
        for pts,val in terms.items():
            adj=tuple(sum(1<<j for j,u in enumerate(pts) if u in nbr(*p)) for p in pts)
            if len(pts)==m and sum(a.bit_count() for a in adj)==2*(m-1):
                # Implement exact field arithmetic in the rooted tree top product.
                def visit(i,parent):
                    size=1;top=F.one
                    for j in range(m):
                        if j!=parent and adj[i]>>j&1:
                            k,c=visit(j,i);size+=k;top*=c
                    if parent>=0:
                        g=h**size
                        top*= -g*(1-h)/((1-g)*(1-h*g))
                    return size,top
                top=visit(0,-1)[1]
                guess=top**2/(1-h**(m+1))
                predicted+=guess
            else:guess=F.zero
            residual=cleared_at(val-guess,m+1)
            is_tripod=len(pts)==4 and max(x.bit_count() for x in adj)==3
            assert residual==(Rational(1,324) if m==5 and is_tripod else 0)
            if residual!=0: print('extra',pts,residual,flush=True)
        assert cleared_at(total-predicted,m+1)==(Rational(1,81) if m==5 else 0)
        print('total extra',cleared_at(total-predicted,m+1),flush=True)

    for arms in (3,4):
        k=arms+2
        star=lambda j:finite(j+1,tuple(1|(1<<i) for i in range(1,j+1)),k)
        cluster=sum((-1)**(arms-j)*comb(arms,j)*star(j) for j in range(arms+1))
        kernel=(h/(1-h**2))**arms*sum((-1)**j*comb(arms,j)*h**(2+j)/(1-h**(2+j)) for j in range(arms+1))
        assert cleared_at(cluster-kernel**2/(1-h**(2*arms)),2*arms)==0
        print('star',arms,'cleared amplitude',cleared_at(kernel/(1-h**(2*arms)),2*arms))
