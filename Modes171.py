"""Full mixed-sector transfer and all-frustrated trace.
A factor exp(K) has been extracted from each physical bond; z=exp(-2K)=b/a.
Store a per agreeing bond and b per disagreeing bond. All arithmetic is exact.
"""
import hashlib,json
from pathlib import Path
from collections import Counter

def fw(u):
    a=u[:]
    h=1
    while h<len(a):
        for i in range(0,len(a),2*h):
            for k in range(i,i+h):
                x,y=a[k],a[k+h]
                a[k],a[k+h]=x+y,x-y
        h*=2
    return a

def product_apply(a,b,u):
    t=u[:]
    h=1
    while h<len(t):
        for i in range(0,len(t),2*h):
            for k in range(i,i+h):
                x,y=t[k],t[k+h]
                t[k],t[k+h]=a*x+b*y,b*x+a*y
        h*=2
    return t

def spans(masks):
    v=[0]
    for m in masks:v += [x^m for x in v]
    return v

def basis(w,h):
    bit=lambda i,j:1<<((i%w)*h+(j%h))
    faces=[];edges=[];q0=0
    for i in range(w):
        for j in range(h):
            x,y,z,t=bit(i,j),bit(i+1,j),bit(i+1,j+1),bit(i,j+1)
            if (i+j)%2:
                faces.append((x,y,z,t))
            if i%2 and j%2:q0|=x
            edges.extend((x^y,x^t))
    checked=Counter(a^b for f in faces for a,b in zip(f,f[1:]+f[:1]))
    assert Counter(edges)==checked
    piv={};S=[];H=[]
    masks=[sum(f) for f in faces]
    for v in range(w*h):
        t=1<<v
        b=sum(((z>>v)&1)<<j for j,z in enumerate(masks))
        while b:
            i=b.bit_length()-1
            if i not in piv:
                piv[i]=(t,b)
                S.append(t)
                break
            d,e=piv[i];b^=e;t^=d
        if not b:H.append(t)
    assert len(S)==w*h//2-1
    return faces,edges,q0,spans(S),spans(H)

def divexact(v,k):
    assert v%k==0
    return v//k

def verify(w,h,a,b):
    N=w*h
    faces,edges,q,S,H=basis(w,h)
    R,M=len(S),len(H)
    idx=[q^s^x for s in S for x in H]
    assert sorted(idx)==list(range(1<<N))
    W=[a**(2*N-d)*b**d for d in range(2*N+1)]
    U=[a**(N-d)*b**d for d in range(N+1)]
    horiz=[W[sum((m&e).bit_count()==1 for e in edges)] for m in range(1<<N)]
    assert all(horiz[q^x]==(a*b)**N for x in H)
    D=[fw([horiz[q^s^x] for x in H]) for s in S]
    V=[fw([U[(s^x).bit_count()] for x in H]) for s in S]
    assert D[0]==[(a*b)**N*M]+[0]*(M-1)
    # Numerical check on longitudinal eigenvalues by enumerating a dual Ising spin field.
    P=N//2
    dual=spans([sum(face) for face in faces[:-1]])
    assert len(set(dual))==R
    ds=[a+b,a-b]
    def mode(t):
        return sum(((t&g).bit_count()%2)<<l for l,g in enumerate(H[1<<j] for j in range(M.bit_length()-1)))
    reps={}
    for t in range(1<<N):
        reps.setdefault(mode(t),t)
        if len(reps)==M:break
    assert len(reps)==M
    for k,t in reps.items():
        v=sum(ds[0]**(N-(t^x).bit_count())*ds[1]**((t^x).bit_count()) for x in dual)
        assert v==R*V[0][k]
    # Full operator on a vector with all cosets occupied. Compare a sitewise direct product.
    F=[(j*j+3*j+17*(j^93))%79-39 for j in range(1<<N)]
    direct=[d*t for d,t in zip(horiz,product_apply(a,b,F))]
    Fhat=[fw([F[q^s^x] for x in H]) for s in S]
    after=[[0]*M for _ in S]
    for k in range(M):
        Pk=fw([v[k] for v in V])
        Qk=fw([v[k] for v in Fhat])
        for i,x in enumerate(fw([p*r for p,r in zip(Pk,Qk)])):
            after[i][k]=divexact(x,R)
    out=[]
    for d,v in zip(D,after):
        # Fourier of the horizontal weight acts by XOR convolution, with 1/M.
        row=fw([x*y for x,y in zip(fw(d),fw(v))])
        out+= [divexact(t,M**3) for t in fw(row)]
    assert out==[direct[t] for t in idx]
    # Direct closed paths in the all-negative-plaquette block.
    vec=[1]+[0]*(M-1)
    kernel=[U[x.bit_count()] for x in H]
    traces=[]
    for L in range(1,11):
        vec=[sum(kernel[i^j]*x for j,x in enumerate(vec)) for i in range(M)]
        tr=M*vec[0]
        assert tr==sum(z**L for z in V[0])
        traces.append(tr*(a*b)**(N*L))
    print((w,h,a,b),M,R,len(set(V[0])),max(V[0]),min(V[0]),flush=True)
    return dict(width=w,height=h,a=a,b=b,sector_size=M,sector_count=R,full_entries=len(out),
       full_action_sha256=hashlib.sha256(repr(out).encode()).hexdigest(),eigen_multiplicity=sorted(Counter(V[0]).items()),restricted_traces=traces)

if __name__=='__main__':
    checks=[verify(*s) for s in [(2,2,2,1),(4,2,2,1),(4,2,1,2),(4,4,2,1),(4,4,1,1)]]
    Path(__file__).with_suffix('.json').write_text(json.dumps(checks,indent=1)+'\n')

