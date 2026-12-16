"""Transform the fixed-density derivatives to the pair variable lambda.
Compare against all available dimensions. The last step recovers U from the
constant term in w, with no input from the known zero-field coefficients."""
from fractions import Fraction as Q
from math import comb,factorial
from pathlib import Path
import json,sys
root=Path(__file__).resolve().parent

def invariant(u,m):
    # Integrate m*f'_m with f_m(0)=0, then express it in s=p(1-p).
    a=[Q(0)]+[Q(c,m*(i+1)) for i,c in enumerate(u)]+[Q(0)]*(2*m+1)
    P={}
    for r in range(1,m+1):
        if a[r]:
            b=a[r];P[r]=b
            for i in range(r+1):a[i+r]-=b*(-1)**i*comb(r,i)
    assert not any(a)
    return P

def convert(P,M):
    # v=lambda*(4+w)/(1-lambda)^2, s=1/(4+w)
    out={t:{} for t in range(1,M+1)}
    for m,A in P.items():
        for r,b in A.items():
            for t in range(m,M+1):
                for i in range(m-r+1):
                    z=b*comb(t+m-1,t-m)*comb(m-r,i)*4**(m-r-i)
                    out[t][i]=out[t].get(i,0)+z
    return {t:{i:str(v) for i,v in A.items() if v} for t,A in out.items() if any(A.values())}

def build():
    if not __debug__:raise RuntimeError('assertions required')
    old=json.loads((root/'Legendre6-192.json').read_bytes())
    L=old['axis_m_fprime'];M=old['degree']
    back=json.loads((root/'Back6-192.json').read_bytes())
    y={};bydim={}
    c=[0,1]
    for j in range(2,M//2+1):
        c.append((j-1)*sum(c[i]*c[j-i] for i in range(1,j)))
        P={m:invariant(u,m) for m,u in enumerate(L[str(j)],1) if u!=[0]}
        lead=2**(j-2)*factorial(j-1)*c[j]
        assert P[2*j]=={2*j:lead}
        T=convert(P,M)
        assert T[2*j]=={0:str(lead)}
        assert Q(old['shorter'][j-2]['missing'])==2*j*lead
        y[j]=dict(raw={m:{r:str(b) for r,b in pol.items()} for m,pol in P.items()},centered=T)
    for n in range(1,7):
        def c0(m):
            return sum((comb(n,j)*Q(data['centered'].get(m,{}).get(0,'0'))
                        for j,data in y.items()),Q(0))
        result=[int(m==1)+Q(1,n)*((m+1)*c0(m+1)-(m-1)*c0(m-1)) for m in range(M)]
        assert result==back[str(n)]['t']
        bydim[n]=list(map(int,result))
    cubic=y[3]['centered']
    assert cubic[6]=={0:'16'} and cubic[7]=={1:'12'} and cubic[8]=={0:'174'}
    assert cubic[9]=={1:'332',2:'8'} and cubic[10]=={0:'1944',1:'-348',2:'162'}
    print('Cubic fixed-density residues',cubic)
    return dict(axes=y,recovered=bydim)

if __name__=='__main__':
    r=build()
    out=root/'Irreducible192.json'
    data=(json.dumps(r,indent=2)+'\n').encode()
    if '--init' in sys.argv[1:] and not out.exists():out.write_bytes(data)
    if out.read_bytes()!=data:raise ValueError('irreducible coefficients changed')
