"""Exact vertical bond correlation on a 3x3x4 box with free or all-plus exterior."""
from fractions import Fraction as F
from math import prod,gcd
from functools import reduce
def correlation(t,u,plus):
    # z=1 at each half's cut; cut bond marked is at transverse site 4.
    n=9
    edges=[(i,j) for i in range(9) for j in (i+1,i+3) if j<9 and (j==i+3 or i//3==j//3)]
    def weights(v,tot,bad):
        return (v.denominator+v.numerator)**(tot-bad)*(v.denominator-v.numerator)**bad
    def horizontal(s):
        bad=sum(((s>>i)^(s>>j))&1 for i,j in edges)
        extra=sum(((s>>j)&1)*(4-sum(j in e for e in edges)) for j in range(n)) if plus else 0
        return weights(t,12+(12 if plus else 0),bad+extra)
    def transfer(a,z,omit=False):
        for k in range(9):
            if omit and k==4:continue
            eq=z.denominator+z.numerator; op=z.denominator-z.numerator
            a=[eq*x+op*a[i^(1<<k)] for i,x in enumerate(a)]
        return a
    h=[horizontal(i) for i in range(512)]
    outer=[h[i]*weights(u,9,i.bit_count()) if plus else h[i] for i in range(512)]
    w=[a*b for a,b in zip(h,transfer(outer,u))]
    g=reduce(gcd,w); w=[x//g for x in w]
    o=transfer(w,u,True)
    same=(u.denominator+u.numerator)*sum(a*b for a,b in zip(w,o))
    opposite=(u.denominator-u.numerator)*sum(a*o[i^16] for i,a in enumerate(w))
    return F(same-opposite,same+opposite)
if __name__=='__main__':
    t=F(7,32)
    for u in [t-F(1,1000),t,t+F(1,1000)]:
        c=[correlation(t,u,k) for k in (False,True)]
        print(u,[float(x) for x in c],[float(u*(x-u)/(1-u*u)) for x in c])
