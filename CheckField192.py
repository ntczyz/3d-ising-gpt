"""Check density and pair jets directly by eliminating one site.
No enumeration of animals, pressure derivative or logarithm in this calculation.
"""
from pathlib import Path
from functools import cache
from itertools import product
from fractions import Fraction as Q
from math import comb
import sys,json

root=Path(__file__).resolve().parent
@cache
def neighbours(x):
    return tuple(x[:i]+(x[i]+d,)+x[i+1:] for d in (-1,1) for i in range(len(x)))

def multiply(p,q):
    n=len(p)
    return [sum(p[i-j]*q[j] for j in range(i+1)) for i in range(n)]

def density(x,k,deleted,marked,R):
    # marked[y] counts how often the activity of site y has been multiplied by R.
    a=R**marked.get(x,0)
    if k==1:return [0,a]
    old=deleted|{x}; new=marked.copy()
    v=[a]+[0]*(k-1)
    for y in neighbours(x):
        if y in old:continue
        t=density(y,k-1,old,new,R)
        t=[1]+[(R-1)*b for b in t[1:]]
        v=multiply(v,t)
        new[y]=new.get(y,0)+1
    d=[0]
    # odds O=x*v, density d=O/(1+O).
    for j in range(1,k+1):
        d.append(v[j-1]-sum(v[j-i-1]*d[i] for i in range(1,j)))
    return d

def pair(n,k,R):
    x=(0,)*n;y=(1,)+x[1:]
    p=density(x,k,set(),{},R)
    # Given x occupied, the activities of all of its neighbours change.
    c=density(y,k-1,{x},{i:1 for i in neighbours(x)},R)+[0]
    h=multiply(p,c)
    return p[1:],[4*(h[i]-p[i]) for i in range(1,k+1)]

def value(P,r):
    return sum(c*r**i for i,c in enumerate(P))

def build():
    if not __debug__:raise RuntimeError('assertions required')
    a=json.loads((root/'Field192.json').read_bytes())
    checks=0
    sizes={}
    for n in range(1,6):
        v=a['cubic'] if n==3 else a['dim_'+str(n)]['values']
        k=len(v)
        # Every occupied pair supplies at most one factor R. With k occurrences
        # the degree is at most binomial(k,2), even in repeated-site terms.
        count=comb(k,2)+1
        for r in range(count):
            p,q=pair(n,k,r)
            for j,w in enumerate(v):
                assert p[j]==value(w['klog'],r),(n,j,r,p[j],w)
                assert q[j]==value(w['bond'],r),(n,j,r,q[j],w)
            checks+=2*k
        sizes[n]=dict(last=k,arguments=count)
        print('checked',n,k,count,flush=True)
    vals=[]
    for k,row in enumerate(a['axis_rows'],1):
        v=row[3]
        y=[sum(v[j]*comb(j,d) for j in range(d,len(v))) for d in range(len(v))]
        vals.append(y)
    assert vals[3]==[0,0,0,128]
    print('coefficients tested',checks, 'third-axis rows in R-1',vals)
    return {'checks':checks,'grids':sizes,'klog_axis3_v':vals}

if __name__=='__main__':
    r=build()
    out=root/'FieldTest192.json'
    data=(json.dumps(r,indent=2)+'\n').encode()
    if sys.argv[1:]==['--init'] and not out.exists():out.write_bytes(data)
    if out.read_bytes()!=data:raise ValueError('changed cavity table')
