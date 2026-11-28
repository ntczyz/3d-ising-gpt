"""Independent Perron perturbation using every terminal spin assignment."""
import itertools
import sympy as S
from RationalStrip118 import a,b,pi,coeff
R=S.Rational

def physical(d, export=False):
    W=d+1; N=4**W
    states=list(itertools.product(range(4),repeat=W))
    parity=lambda x: ((x>>1)^x)&1
    spin=lambda x,j: 1-2*((x>>j)&1)
    D=[1 if not parity(x) else R(25,52) for x in range(4)]
    right=[1 if not parity(x) else R(4,5) for x in range(4)]
    def entry(x,y):
        dist=(int(x)^int(y)).bit_count()
        return (R(3,2)**(2-dist)*R(1,2)**dist*D[y]*right[y]/right[x])/R(40,13)
    P=S.Matrix(4,4,entry)
    U=S.Matrix([[1,int(not parity(x))-pi,(spin(x,0)+spin(x,1))//2,
                  (spin(x,0)-spin(x,1))//2] for x in range(4)])
    inv=U.inv(); ev=[1,a*b,a,b]
    assert P*U==U*S.diag(*ev)
    def transform(M,v):
        for j in range(W):
            stride=4**j
            tmp=list(v)
            for base in range(0,N,4*stride):
                for k in range(stride):
                    at=[base+k+i*stride for i in range(4)]
                    col=M*S.Matrix([v[i] for i in at])
                    for i,z in zip(at,col):tmp[i]=z
            v=tmp
        return v
    H=[]
    for x in states:
        poly=[1]+[0]*d
        for s,t in zip(x,x[1:]):
            for j in range(2):
                sign=spin(s,j)*spin(t,j)
                poly=[poly[0]]+[poly[i]+sign*poly[i-1] for i in range(1,d+1)]
        H.append(poly)
    eig=[S.prod(ev[i] for i in x) for x in states]
    fs=[[1]*N];ls=[1];logs=[[0]*N]
    for n in range(1,d+1):
        src=[sum(H[i][k]*fs[n-k][i] for k in range(1,n+1)) for i in range(N)]
        inp=transform(inv,src)
        ls.append(inp[0])
        known=transform(inv,[sum(ls[k]*fs[n-k][i] for k in range(1,n)) for i in range(N)])
        out=[0]+[(eig[i]*inp[i]-known[i])/(1-eig[i]) for i in range(1,N)]
        f=transform(U,out)
        fs.append(f)
        logs.append([f[i]-sum(k*logs[k][i]*fs[n-k][i] for k in range(1,n))*R(1,n) for i in range(N)])
    if export:
        from pathlib import Path
        def literal(x):
            v=S.Rational(x)
            return f'({v.p}/{v.q}:Rat)'
        def arr(v): return '#['+', '.join(literal(x) for x in v)+']'
        out='import Mathlib.Data.Rat.Lemmas\nnamespace StripCertificate118\n'
        out+='def eig := '+arr(ls)+'\n'
        out+='def first := '+arr(fs[1])+'\ndef second := '+arr(fs[2])+'\n'
        Path('StripCertificate118.lean').write_text(out+'end StripCertificate118\n',encoding='utf8')
    # Exact rationals including zero values in the initial conditions.
    vals=[sum(v*spin(x[0],0)*spin(x[-1],j) for x,v in zip(states,logs[d]))/N for j in range(2)]
    up=coeff(a,b,pi,d);dn=coeff(b,a,1-pi,d)
    expect=[R(2)**(d-2)*(up+dn),R(2)**(d-2)*(up-dn)]
    assert vals==expect,(vals,expect)
    return vals

if __name__=='__main__':
    for d in [2,3,4]: print(d,physical(d),flush=True)



