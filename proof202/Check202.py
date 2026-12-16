"""Exact checks of the new frequency weights, using frozen inputs and a finite cube."""
from pathlib import Path
from fractions import Fraction as Q
from hashlib import sha256
import json, math,sys
here=Path(__file__).resolve().parent
root=here.parent

def fejer(N,mu):  # mu[k] is k*a_k
    return sum(Q((N-k)*(N+1-k),N*(N+1)*k)*mu[k] for k in range(1,N))
def telescope(N,mu):
    s=Q()
    for n in range(2,N+1):
        b=1-2*sum((1-Q(k,n))*mu[k] for k in range(1,n))
        assert 0<=b<=Q(5,2)
        s+=(1-b)/(n*n-1)
    assert s==fejer(N,mu)
    return s

def cube(x,N):
    # 8 vertices. A crossed edge costs q, a configuration with k minuses
    # weights z^k q^cut. Here q is the input e^(-2K).
    v=8
    edges=[(i,i^d) for i in range(v) for d in (1,2,4) if i<(i^d)]
    c=[Q(0)]*(v+1)
    for mask in range(1<<v):
        c[mask.bit_count()]+=x**sum(((mask>>a)^(mask>>b))&1 for a,b in edges)
    assert c[0]==1 and c==c[::-1]
    mu=[Q()]
    for k in range(1,N):
        poly=k*c[k] if k<=v else 0
        mu.append((poly-sum(v*c[i]*mu[k-i] for i in range(1,min(k,v)+1)))/v)
    value=telescope(N,mu)
    T=(Q(1,N)+Q(1,N+1))/2
    err=math.log(float(sum(c)))/v-float(value)
    assert -1.5*float(T)<err<float(T)
    return dict(q=str(x),N=N,Z=str(sum(c)),F=str(value),log_difference_float=err)

def build():
    src=[root/'proof196'/'Cubic196.json',root/'Field192.json',root/'Eight192.json']
    u,field,last=[json.loads(p.read_bytes()) for p in src]
    mags=[row['klog'] for row in field['cubic']]+[last['klog8']]
    rows=u['input']
    assert len(mags)==len(rows)==8
    def moments(x):
        out=[Q()]
        for k,(g,mag) in enumerate(zip(rows,mags),1):
            assert g[0]==0 and len(g)==3*k+1
            # k times the integral of (3/4)*(1-U)_k dx/x, no constant term
            m=[Q()]+[Q(3*k*c,4*j) for j,c in enumerate(g) if j]
            assert m==[Q()]*(len(g)-len(mag))+mag[::-1]
            out.append(sum(c*x**i for i,c in enumerate(m)))
        return out
    r=dict(sources={p.name:sha256(p.read_bytes()).hexdigest() for p in src})
    r['cubic']=[]
    for t in (Q(0),Q(1,8),Q(109,500),Q(1,2)):
        x=((1-t)/(1+t))**2
        mu=moments(x)
        Fs=[telescope(n,mu) for n in range(1,10)]
        M=2
        rho=Q(1,64*M*M)
        probe=0 if (1+rho)*x>1 else 1+4*(Fs[M**3-1]-telescope(M**3,moments((1+rho)*x)))/(3*rho)
        r['cubic'].append(dict(t=str(t),x=str(x),F9=str(Fs[-1]),probe_M2=str(probe),probe_float=float(probe)))
    r['cube']=[cube(Q(391,609),32),cube(Q(1),32)]
    return r

if __name__=='__main__':
    if not __debug__: raise RuntimeError('assertions required')
    d=build()
    raw=(json.dumps(d,indent=2)+'\n').encode()
    p=here/'Check202.json'
    if sys.argv[1:]==['--init']:
        with p.open('xb') as f:f.write(raw)
    if p.read_bytes()!=raw:raise RuntimeError('evidence mismatch')
    print('8 coefficient comparisons, exact frequency weights and cube checks passed')
    print([(i['t'],i['probe_float']) for i in d['cubic']])
    print([(i['q'],i['log_difference_float']) for i in d['cube']])
