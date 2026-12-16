"""Remove cut vertices by inverting the site odds at fixed density.
Recover the original coefficients by Lagrange inversion.
No fitted parameters, no floating point."""
from fractions import Fraction as Q
from math import comb,factorial
from pathlib import Path
from Gas192 import fit,occupancy,trim
from OrbitGas192 import extract
import json,sys
root=Path(__file__).resolve().parent

def div(a,b):
    q,r=divmod(a,b)
    if r:raise ValueError((a,b))
    return q

def logjet(y):
    assert y[0]==1
    f=[0]
    for m in range(1,len(y)):
        f.append(m*y[m]-sum(f[i]*y[m-i] for i in range(1,m)))
    return f

def invert(rho,p):
    # a=p+O(v) solves rho(a,v)=p. Keep [v^r]a^i in w[r][i].
    M=len(rho)-1
    D=2*M+1
    a=[p];w=[[p**i for i in range(D+1)]]
    for m in range(1,M+1):
        a.append(-sum(c*w[m-j][i] for j in range(1,m+1) for i,c in enumerate(rho[j])))
        w.append([0])
        for i in range(1,D+1):
            w[m].append(sum(a[d]*w[m-d][i-1] for d in range(m+1)))
    z=logjet([1]+[div(b,p-1) for b in a[1:]])
    y=logjet([1]+[div(b,p) for b in a[1:]])
    return [b-c for b,c in zip(z,y)]

def transform(rho):
    M=len(rho)-1
    ev=[invert(rho,p) for p in range(2,2*M+4)]
    # extrapolate m f_m'(p) from integer p>=2 back to 0 and 1 by finite differences
    out=[[0]]
    for m in range(1,M+1):
        d=2*m
        y=[e[m] for e in ev]
        for _ in range(2):
            y.insert(0,sum((-1)**i*comb(d+1,i+1)*y[i] for i in range(d+1)))
        v=fit(y[:d+1])
        assert all(sum(c*p**i for i,c in enumerate(v))==t for p,t in enumerate(y))
        assert len(v)<=2*m+1
        out.append(v)
    return out

def axis(H,j,m):
    return trim([sum((-1)**(j-n)*comb(j,n)*(H[n][m][i] if i<len(H[n][m]) else 0)
        for n in range(1,j+1)) for i in range(2*m+1)])

def reconstruct(H,M,k,c):
    # e_m=m! [v^m]exp(k sum f'_i v^i), omitting i>c (keep i=1).
    e=[[1]]
    vals=[(-1)**(k+1)]
    for m in range(1,M+1):
        t=[0]*min(k,2*m+1)
        for i in range(1,min(m,max(1,c))+1):
            scale=div(factorial(m-1),factorial(m-i))
            for r,b in enumerate(H[i]):
                if not b:continue
                for s,a in enumerate(e[m-i]):
                    if r+s>=len(t):break
                    t[r+s]+=scale*b*a
        e.append(trim([k*v for v in t]))
        vals.append(Q(sum((-1)**(k+1+i)*comb(k,i+1)*v for i,v in enumerate(e[m])),k*factorial(m)))
    return vals

def half(u,m):
    return sum(Q(c,m*(i+1)*2**(i+1)) for i,c in enumerate(u))

def build(d):
    if not __debug__:raise RuntimeError('assertions required')
    A={int(n):v for n,v in json.loads((root/('AxisGas'+str(d)+'-192.json')).read_bytes())['density'].items()}
    M=d+4
    H={n:transform(u) for n,(_,u) in A.items()}
    cols={j:[axis(H,j,m) for m in range(1,M+1)] for j in range(1,d+1)}
    for j in range(1,d+1):
        for m,t in enumerate(cols[j],1):
            if j>1 and 2*j>m:assert t==[0],(j,m,t)
    assert cols[1][0]==[0,2]
    assert cols[1][1]==[0,0,-6,4]
    # Recover all known rows, then deliberately cut the exponent at 2h.
    checks=0
    fail=[]
    for k in range(1,2*M+3):
        for h in range(M//2+1):
            vals={n:reconstruct(H[n],M,k,2*h) for n in range(1,d+1)}
            for j in range(1,d+1):
                m=j+h
                if m>M:continue
                expected=occupancy(extract(A,j,m),k)
                value=sum((-1)**(j-n)*comb(j,n)*vals[n][m] for n in range(1,j+1))
                assert value==expected,(j,k,m,expected,value)
                checks+=1
        for n in range(1,d+1):
            v=reconstruct(H[n],M,k,M)
            assert all(v[m]==occupancy(A[n][1][m],k) for m in range(1,M+1))
    for j in range(2,min(d,M//2)+1):
        k=2*j
        test={n:reconstruct(H[n],2*j,k,2*j-1) for n in range(1,j+1)}
        actual=occupancy(extract(A,j,2*j),k)
        left=sum((-1)**(j-n)*comb(j,n)*test[n][2*j] for n in range(1,j+1))
        assert left!=actual
        fail.append(dict(axes=j,m=2*j,k=k,missing=str(actual-left)))
    vals=[str(half(u,m)) for m,u in enumerate(cols[3],1)]
    print('checks',checks,'sharp failures',fail,'3-axis at p=1/2',vals)
    return dict(degree=M,checks=checks,whole=d*(2*M+2)*M,axis_m_fprime=cols,
                half3=vals,shorter=fail)

if __name__=='__main__':
    d=next((int(s) for s in sys.argv[1:] if s.isdigit()),6)
    r=build(d)
    out=root/('Legendre'+str(d)+'-192.json')
    data=(json.dumps(r,indent=2)+'\n').encode()
    if '--init' in sys.argv[1:] and not out.exists():out.write_bytes(data)
    if out.read_bytes()!=data:raise ValueError('Legendre check changed')
