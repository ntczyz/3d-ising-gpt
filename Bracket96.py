"""Exact inequalities for the growth of the two-column diagonal cubic tube."""
from fractions import Fraction
from itertools import product
import numpy as np


def run(n,depth=1):
    q=Fraction(5,4)
    rows=list(product((-1,1),repeat=n))
    ell=[tuple(s[i]+s[(i+1)%n] for i in range(n)) for s in rows]
    A=[[q**sum(x*y for x,y in zip(f,s)) for s in rows] for f in ell]
    H=[[q**sum(a*b for a,b in zip(s,t)) for t in rows] for s in rows]
    ub=[[q**(-2*sum(x!=y for x,y in zip(s,t))) for t in rows] for s in rows]
    lb=[]
    for i,f in enumerate(ell):
        row=[]
        for j,g in enumerate(ell):
            delta=sum(abs(x-y) for x,y in zip(f,g))
            row.append(2*ub[i][j]/(q**delta+q**(-delta)))
        lb.append(row)

    def test(P,lower):
        # Floating point only selects a positive test vector.
        a,p=np.array(A,float),np.array(P,float)
        x=np.ones(len(rows))
        h=np.asarray(H,float)
        for _ in range(80):
            y=p*np.outer(x,x)
            for _ in range(depth):
                y=h*(a@y@a.T)
            x=np.sqrt(np.diag(y))
            x/=x.max()
        w=[max(1,round(t*10**8)) for t in x]
        mat=np.array(A,dtype=object)
        y=np.array(P,dtype=object)*np.outer(np.array(w,dtype=object),w)
        for _ in range(depth): y=np.array(H,dtype=object)*(mat@y@mat.T)
        ratios=[val/weight**2 for val,weight in zip(y.diagonal(),w)]
        return min(ratios) if lower else max(ratios)
    lo,hi=test(lb,True),test(ub,False)
    assert lo<=hi
    def floor_root(x):
        lhs=x.numerator*1000**depth
        a,b=0,1
        while b**depth*x.denominator<=lhs: b*=2
        while b-a>1:
            v=(a+b)//2
            if v**depth*x.denominator<=lhs: a=v
            else: b=v
        return a
    return floor_root(lo),floor_root(hi)+1


if __name__=="__main__":
    for n in (2,3,4,5):
        print(n,run(n),"in units of 1/1000")
    print("four steps, n=4:",run(4,4))
