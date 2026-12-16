"""Physical spin across one vertical edge. Independent radial fugacities.
Exact infinite-height Walsh iteration, no projected-band inputs.
Digits of a tag: (vertical s, horizontal w_1,...,w_R).
"""
from collections import defaultdict,Counter
from itertools import product
BITS=6
def decode(x,R):
    assert x>>(BITS*(R+1))==0
    return tuple((x>>(BITS*j))%64 for j in range(R+1))

def radial_edges(R):
    pts=sorted(((x,y) for x in range(-R,R+1) for y in range(-R,R+1)
          if abs(x)+abs(y)<=R), key=lambda v: (abs(v[0])+abs(v[1]),v))
    ix={p:1<<i for i,p in enumerate(pts)}
    assert ix[0,0]==1
    return [(ix[x,y]^ix[q],1<<(BITS*(abs(x)+abs(y)+1)))
        for x,y in pts for q in ((x+1,y),(x,y+1),(x-1,y),(x,y-1))
        if q in ix and abs(q[0])+abs(q[1])>abs(x)+abs(y)]

def Dterms(R,N):
    cols=[defaultdict(int) for p in range(N-1)]
    cols[0][0,0]=1
    for e,t in radial_edges(R):
        for j in range(N-2,0,-1):
            table=cols[j]
            for (m,a),v in cols[j-1].items():
                z=e^m
                if j+z.bit_count()//2<=N-1:
                    table[z,a+t]+=v
    return [{(m,t):v for (m,t),v in row.items() if j+3*m.bit_count()//2<=N+1}
            for j,row in enumerate(cols)]

def compute(R,N,active=None):
    # Finite horizontal diamond, but vertical bonds only in the inner diamond.
    # Both the vacuum and the measured central bit lie in the active set.
    if active is None:active=R
    assert 0<=active<=R
    limit=1<<(1+2*active*(active+1))
    assert N%2 and 3<=N<64
    D=Dterms(R,N)
    f=[{(0,0):1}]
    alpha=[{0:1}]
    eta=[{} for i in range(N-1)]
    eta[0]=f[0]
    for i in range(1,N-1):
        w=defaultdict(int)
        for j in range(i+1):
            if not eta[i-j]:continue
            for (x,t),v in D[j].items():
                for (y,u),a in eta[i-j].items():
                    m=x^y
                    if m<limit and i+3*m.bit_count()//2<=N+1:
                        w[m,t+u]+=v*a
        alpha.append({a:k for (m,a),k in w.items() if not m})
        for j in range(1,i):
            for t,v in alpha[j].items():
                for (m,u),a in f[i-j].items():
                    if m<limit and i+3*m.bit_count()//2<=N+1:w[m,t+u]-=v*a
        row={(m,a):k for (m,a),k in w.items() if m and k}
        f.append(row)
        for (m,a),v in row.items():
            h=m.bit_count()
            if i+h<=N-2:eta[i+h][m,a+h]=v
    by_mask=defaultdict(list)
    for i,row in enumerate(f):
        for (m,t),v in row.items():by_mask[m].append((i,t,v))
    den=[Counter() for _ in range(N+1)]
    num=[Counter() for _ in range(N+1)]
    for m,items in by_mask.items():
        for (i,a,v),(j,b,u) in product(items,repeat=2):
            for P,h in ((num,(m^1).bit_count()),(den,m.bit_count())):
                if i+j+h<=N:P[i+j+h][a+b+h]+=u*v
    assert den[0]=={0:1}
    for i in range(1,N+1):
        for j in range(1,i+1):
            for a,v in den[j].items():
                for b,u in num[i-j].items():num[i][a+b]-=v*u
    out={decode(k,R):v for row in num for k,v in row.items() if v}
    assert all((key[0]%2==1 and all(j%2==0 for j in key[1:])) for key in out)
    return out

def simple(key):
    return all(a<=2 for a in key[1:])

if __name__=='__main__':
    from time import perf_counter
    start=perf_counter()
    for r in range(1,5):
        data=compute(r,9)
        print(r,round(perf_counter()-start,3),len(data),flush=True)
        print({k:v for k,v in sorted(data.items()) if k[-1]},flush=True)
        print('total',[sum(v for k,v in data.items() if sum(k)==d) for d in range(1,10,2)])
