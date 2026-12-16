"""Cavity expansion in two independent indeterminates x, v.  Only integer arithmetic.
Compute axis coefficients from the one-site solution and the two first loops.
"""
from math import comb
from fractions import Fraction as Q
from functools import cache
from pathlib import Path
import sys,json
from Gas192 import series,lift
root=Path(__file__).resolve().parent

def choose(k,j):
    if j<0:return 0
    return comb(k,j) if k>=0 else (-1)**j*comb(j-k-1,j)

def tree(n,k,m):
    if not n:return int(m==0)*(-1)**(k+1)
    tmp=sum(choose((2*n-1)*k,m-r)*((2*r+1)*choose(k,m+r+1)+2*r*choose(k,m+r))
            for r in range(m+1))
    assert tmp%k==0
    return (-1)**(k+1+m)*(tmp//k)

def loop(n,k,m,l):
    if m<l or n<1:return 0
    b=(2*n-1)*k-l-1
    return (-1)**(k+m)*l*(choose(b,m-l)*(choose(k+l-1,m+l-1)+2*choose(k+l-1,m+l))
                             +choose(b,m-l-1)*choose(k+l-1,m+l))

@cache
def parts(n,k,m):
    return (tree(n,k,m),choose(n,2)*loop(n,k,m,4),16*choose(n,3)*loop(n,k,m,6))

def axis(j,k,m):
    return tuple(sum((-1)**(j-n)*choose(j,n)*parts(n,k,m)[i] for n in range(j+1))
                 for i in range(3))

def first(j,k):
    return Q((-1)**(k+j+1)*2**j*k**j*choose(k-1,j),j+1)

def second(j,k):
    return Q((-1)**(k+j)*2**(j-1)*j*k**(j-1)*choose(k,j+2)*((2*j+4)*k-j-5),j+3)

def square(j,k):
    if j<2:return 0
    return 4*choose(j,2)*(2*k)**(j-2)*(-1)**(k+j)*(choose(k+3,j+5)+2*choose(k+3,j+6))

def hexagon(j,k):
    if j<3:return 0
    return 96*choose(j,3)*(2*k)**(j-3)*(-1)**(k+j+1)*(choose(k+5,j+8)+2*choose(k+5,j+9))

def build():
    if not __debug__:raise RuntimeError('assertions required')
    gas=json.loads((root/'Gas192.json').read_bytes())['axis_a_dB']
    fld=json.loads((root/'Field192.json').read_bytes())['axis_rows']
    checks=dict(gas=0,field=0,first=0,second=0,square=0,hexagon=0)
    for j in range(1,11):
        for k in range(1,81):
            for m in range(j,j+4):
                terms=axis(j,k,m)
                val=sum(terms)
                if j<=3 and m<=6:
                    assert val==series(gas[m-1][j-1],k),(j,k,m,val,terms,series(gas[m-1][j-1],k))
                    checks['gas']+=1
                if j<=3 and k<=7:
                    assert val==lift(fld[k-1][j],m)
                    checks['field']+=1
                if m==j:
                    assert terms==(first(j,k),0,0)
                    checks['first']+=1
                if m==j+1:
                    assert terms==(second(j,k),0,0),(j,k,terms,second(j,k))
                    checks['second']+=1
                if m==j+2:
                    assert terms[1:]==(square(j,k),0)
                    checks['square']+=1
                if m==j+3:
                    assert terms[2]==hexagon(j,k)
                    checks['hexagon']+=1
    rows=[dict(k=k,m=m,parts=axis(3,k,m),actual=lift(fld[k-1][3],m)) for k in range(4,8)
          for m in range(3,8)]
    diffs=[r['actual']-sum(r['parts']) for r in rows if r['m']==7]
    print(checks,'next residual m=7 k=4..7',diffs)
    return dict(checks=checks,rows=rows,residual=diffs)

if __name__=='__main__':
    r=build()
    out=root/'Cavity192.json'
    blob=(json.dumps(r,indent=2)+'\n').encode()
    if sys.argv[1:]==['--init'] and not out.exists():out.write_bytes(blob)
    if out.read_bytes()!=blob:raise ValueError('cavity check changed')
