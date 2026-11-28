"""Corner-to-boundary tensor: exact spin enumeration and independent triangle sweep."""
from itertools import product
from math import prod
from fractions import Fraction
from sympy import Matrix, eye


def check(m,L,ah,av,asite):
    # Actual exp(K_sigma) are integer parameters. Computation uses weights
    # multiplied by exp(K_sigma) per physical edge, for integral arithmetic.
    q=1<<L
    states=list(product(range(q),repeat=m))
    index={s:i for i,s in enumerate(states)}
    def bond(s,t,a): return a**(2*(L-(s^t).bit_count()))
    def local(s): return prod(asite**(2*int(((s>>j)^(s>>(j+1)))&1==0))
                              for j in range(L-1))
    def triangle(side,sweep):
        # prefix length r is already frozen; the remainder is the current
        # upper-triangle row. All diagonal-column local weights go in D.
        out=eye(q**m)
        for r in range(m):
            diagonal = [prod(local(s[k]) for k in range(r+1,m))*
                        prod(bond(s[k],s[k+1],side) for k in range(r,m-1))
                        for s in states]
            gate=Matrix(len(states),len(states),lambda i,j:
                diagonal[i]*int(states[i][:r+1]==states[j][:r+1])*
                prod(bond(states[i][k],states[j][k],sweep) for k in range(r+1,m)))
            out=out*gate
        return out
    diag=Matrix.diag(*(prod(local(t) for t in s) for s in states))
    upper,lower=triangle(ah,av),triangle(av,ah)
    factored=upper*diag*lower.T
    values=[[0]*len(states) for _ in states]
    for conf in product(range(q),repeat=m*m):
        top=conf[:m]
        left=conf[::m]
        wt=prod(local(s) for s in conf)
        wt*=prod(bond(conf[r*m+c],conf[r*m+c+1],ah)
                 for r in range(m) for c in range(m-1))
        wt*=prod(bond(conf[r*m+c],conf[(r+1)*m+c],av)
                 for r in range(m-1) for c in range(m))
        values[index[top]][index[left]]+=wt
    assert factored==Matrix(values)
    N=len(states)
    scale=(ah*av)**(m*(m-1)*L)*asite**(m*m*(L-1))
    det_true=Fraction(int(factored.det()),scale**N)
    def detW(a): return (a*a-Fraction(1,a*a))**(L*q//2)
    det_pred=(detW(ah)*detW(av))**(m*(m-1)*q**(m-1)//2)
    assert det_true==det_pred
    assert det_true>0
    seam = Matrix(len(states),len(states),lambda i,j:
                  prod(bond(s,t,ah) for s,t in zip(states[i],states[j])))
    full = factored*seam*factored.T
    scale_full = scale**2*ah**(m*L)
    Nspins=m*L
    power=Nspins*2**(Nspins-1)
    physical=lambda a: a*a-Fraction(1,a*a)
    prediction=physical(ah)**(m*power)*physical(av)**((m-1)*power)
    assert Fraction(int(full.det()),scale_full**N)==prediction
    if m*m*L<=4:
        # Enumerate every spin in the doubled box. The left and right
        # terminal indices both run from the seam towards the outer wall.
        data=[[0]*len(states) for _ in states]
        for conf in product(range(q),repeat=2*m*m):
            width=2*m
            lft=conf[0:m][::-1]
            rgt=conf[m:width]
            wt=prod(local(s) for s in conf)
            wt*=prod(bond(conf[r*width+c],conf[r*width+c+1],ah)
                     for r in range(m) for c in range(width-1))
            wt*=prod(bond(conf[r*width+c],conf[(r+1)*width+c],av)
                     for r in range(m-1) for c in range(width))
            data[index[lft]][index[rgt]]+=wt
        assert full==Matrix(data)
    print((m,L,ah,av,asite),f"{N}x{N} tensor",f"full-rank={N}")


if __name__=="__main__":
    for sample in [(1,2,2,3,5),(2,1,2,3,5),(3,1,2,3,5),
                   (2,2,2,3,5),(2,2,3,3,2),(4,1,2,3,5)]:
        check(*sample)
