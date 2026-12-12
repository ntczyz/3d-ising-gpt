"""Direct bond-percolation bound for the strict even/odd transfer gap."""
from fractions import Fraction
from pathlib import Path
import json
import numpy as np
from Fold149Orbit import star,grid
from Fold149Rates import physical_T


def shortest(n,edges):
    d=np.full((n,n),n,dtype=int)
    np.fill_diagonal(d,0)
    for i,j in edges:d[i,j]=d[j,i]=1
    for k in range(n):
        d=np.minimum(d,d[:,k,None]+d[None,k,:])
    return int(d.max())


def worst_bridge(n,edges,t):
    p=t*t
    a,b=p.numerator,p.denominator
    conn=np.zeros((n,n),dtype=object)
    for mask in range(1<<len(edges)):
        comps=[{i} for i in range(n)]
        for k,(i,j) in enumerate(edges):
            if (mask>>k)&1:
                c=comps[i]|comps[j]
                for h in c:comps[h]=c
        m=mask.bit_count()
        w=a**m*(b-a)**(len(edges)-m)
        for i,row in enumerate(comps):
            for j in row:conn[i,j]+=w
    den=b**len(edges)
    assert all(conn[i,i]==den for i in range(n))
    return Fraction(int(conn.min()),den)


def check(data):
    n,E,B,_=data
    t=Fraction(9,41)
    D=shortest(n,E)
    p=worst_bridge(n,E,t)
    assert 0<t**(2*D)<=p<1
    T=physical_T(n,E)
    M=np.array(T,dtype=float)/float(20**len(E)*41**n)
    L=(1<<n)//2
    a=M[:L,:L]
    b=M[:L,::-1][:,:L]
    even=np.linalg.eigvalsh(a+b)[::-1]
    odd=np.linalg.eigvalsh(a-b)[::-1]
    ratio=even[0]*even[1]/(odd[0]**2)
    assert ratio<float(1-p)
    return {'vertices':n,'diameter':D,'edges':E,'t':'9/41',
            'diameter_collision':str(t**(2*D)),'worst_pair_collision':str(p),
            'strict_ratio_upper_bound':str(1-p),'numerical_even_odd_ratio':ratio,
            'numerical_upper_bound':float(1-p)}


if __name__=='__main__':
    out={name:check(data) for name,data in [
        ('path2',grid(1,2)),('star',star()),('plus5',(5,[(0,i) for i in range(1,5)],1,None)),
        ('2x3',grid(2,3)),('2x4',grid(2,4)),('3x3',grid(3,3))]}
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    for k,v in out.items():
        print(k,v['diameter'],v['numerical_even_odd_ratio'],v['numerical_upper_bound'])
