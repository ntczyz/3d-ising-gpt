"""Eliminate the auxiliary field order. The interaction is v=R-1 and
a=x/(1+x). Propagate occupancy in v at integer a, then interpolate.
Only standard-library integer and Fraction arithmetic is used.
"""
from CheckField192 import neighbours,multiply
from math import comb,factorial
from fractions import Fraction as Q
from pathlib import Path
from functools import cache
import json,sys
root=Path(__file__).resolve().parent

def density(x,m,deleted,marks,a):
    if not m or a==0:return [a]+[0]*m
    h=marks.get(x,0)
    # Ratio of odds to the reference odds, (1+v)^h * product(1+v*rho).
    t=[comb(h,j) for j in range(m+1)]
    next_deleted=deleted|{x}
    fields=marks.copy()
    for y in neighbours(x):
        if y in next_deleted:continue
        f=density(y,m-1,next_deleted,fields,a)
        t=multiply(t,[1]+f)
        fields[y]=fields.get(y,0)+1
    p=[a]
    for j in range(1,m+1):
        p.append(a*(t[j]-sum(t[i]*p[j-i] for i in range(1,j+1))))
    return p

def evaluation(n,m,a):
    x=(0,)*n;y=(1,)+x[1:]
    p=density(x,m,set(),{},a)
    c=density(y,m-1,{x},{b:1 for b in neighbours(x)},a)+[0]
    bit=multiply(p,c)
    return p,[int(i==0)+4*(bit[i]-p[i]) for i in range(m)]

def trim(p):
    while len(p)>1 and p[-1]==0:p.pop()
    return p

def fit(y):
    v=[0]*len(y);basis=[1]
    for i in range(len(y)):
        c=Q(y[0],factorial(i))
        for j,w in enumerate(basis):v[j]+=c*w
        basis=[(basis[k-1] if k else 0)-(i*basis[k] if k<len(basis) else 0)
               for k in range(len(basis)+1)]
        y=[b-a for a,b in zip(y,y[1:])]
    assert all(c.denominator==1 for c in v)
    return trim(list(map(int,v)))

def series(f,k):
    return (f[0] if k==0 else 0)+sum(c*(-1)**(k+j)*comb(k,j) for j,c in enumerate(f) if j>0)

def occupancy(f,k):
    if k==0:return f[0]
    return sum(c*(-1)**(k-j)*comb(k-1,j-1) for j,c in enumerate(f) if j<=k and j>0)

def lift(f,k):return sum(comb(j,k)*c for j,c in enumerate(f))

def paths(x,k,removed):
    if k==0:return [1]
    row=[0]*k
    for y in neighbours(x):
        if y in removed:continue
        a=paths(y,k-1,removed|{x})
        for i,t in enumerate(a):row[i]+=t
    out=[1]
    for j in range(1,k+1):out.append(sum(row[i]*out[j-1-i] for i in range(j)))
    return out

def axis(v,j):return trim([sum((-1)**(j-d)*comb(j,d)*(v[d][i] if i<len(v[d]) else 0)
                   for d in range(j+1)) for i in range(max(map(len,v)))])

def bulk(n,M,field):
    table=[evaluation(n,M,a) for a in range(2*M+3)]
    klog=[fit([p[m] for p,q in table]) for m in range(M+1)]
    bond=[fit([q[m] for p,q in table]) for m in range(M)]
    H=paths((0,)*n,M,set())
    B=[[0]]
    for m in range(1,M+1):
        f=klog[m]
        assert len(f)==2*m+2 and f[-1]==(-1)**m*H[m]
        t=[0]
        for j in range(1,2*m+1):t.append(sum(f[:j+1]))
        assert t[-1]==-f[-1]
        B.append(t)  # [a^j] a d/da B_m
    for m,f in enumerate(bond):
        assert len(f)==2*m+3 and n*f[-1]==2*(-1)**m*H[m+1]
        for j in range(len(f)):
            def coef(l):return Q(B[l][j],j) if 0<j<len(B[l]) else 0
            assert Q(4,n)*((m+1)*coef(m+1)+m*coef(m))-4*(klog[m][j] if j<len(klog[m]) else 0)+int(j==0 and m==0)==f[j]
    for k,w in enumerate(field,1):
        for m,f in enumerate(klog):assert occupancy(f,k)==lift(w['klog'],m)
        for m,f in enumerate(bond):assert occupancy(f,k)==lift(w['bond'],m)
    return dict(density=klog,bond=bond,matching=H,a_dB=B)

def check_recurrence(f,raw=False):
    d=len(f)-1-int(raw)
    v=[occupancy(f,k+1) if raw else series(f,k) for k in range(81)]
    for k in range(80-d):
        assert sum(comb(d+1,i)*v[k+i] for i in range(d+2))==0
        assert sum(comb(d,i)*v[k+i] for i in range(d+1))==(-1)**k*f[-1]

def build():
    if not __debug__:raise RuntimeError('assertions required')
    field=json.loads((root/'Field192.json').read_bytes())
    M=6; data={}
    for n in range(1,4):
        u=field['cubic'] if n==3 else field['dim_'+str(n)]['values']
        v=bulk(n,M,u)
        for f in v['density'][1:]+v['bond']:check_recurrence(f,True)
        data[n]=v
        print(n,v['matching'],flush=True)
    out=[]
    for m in range(1,M+1):
        f=[[0]]+[data[d]['a_dB'][m] for d in range(1,4)]
        row=[]
        for j in range(1,4):
            z=axis(f,j)
            if m<j:assert z==[0]
            else:
                assert len(z)==2*m+1 and (-1)**(m+1)*z[-1]>0
                check_recurrence(z)
            for k,line in enumerate(field['axis_rows'],1):
                assert series(z,k)==lift(line[j],m)
            if m==j:
                for k in range(1,81):
                    assert (j+1)*series(z,k)==(-1)**(k+j+1)*2**j*k**j*comb(k-1,j)
            row.append(z)
        out.append(row)
    print('third axis: a*dB/da',out[2][2],out[3][2])
    return {'bulk':data,'axis_a_dB':out}

if __name__=='__main__':
    r=build()
    out=root/'Gas192.json'
    data=(json.dumps(r,indent=2)+'\n').encode()
    if sys.argv[1:]==['--init'] and not out.exists():out.write_bytes(data)
    if out.read_bytes()!=data:raise ValueError('changed interaction table')
