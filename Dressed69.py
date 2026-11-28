"""Independent planar insertions, source-space Rayleigh bounds and perturbative gaps."""
from fractions import Fraction as F
from itertools import combinations
from math import prod
import numpy as np


def check(rows,cols):
    n=rows*cols
    states=range(1<<n)
    even=[a for a in states if a.bit_count()%2==0]
    edges=[(i,i+1) for i in range(n) if i%cols+1<cols]+[(i,i+cols) for i in range(n-cols)]
    ws=[2**(len(edges)-sum(((s>>i)^(s>>j))&1 for i,j in edges)) for s in states]
    Z=sum(ws)
    def sign(s,a):
        return (-1)**((s&a).bit_count())
    c={a:F(sum(w*sign(s,a) for s,w in enumerate(ws)),Z) for a in even}
    M=[(1<<i)|(1<<(cols+i)) for i in range(cols)]
    terms=[(sum(es),prod((c[e] for e in es),start=F(1))) for k in range(cols+1)
           for es in combinations(M,k)]
    def residual(a):
        return sum((-1)**(d.bit_count()//2)*v*c[a^d] for d,v in terms if d&a==d)
    def basis(p,u):
        return {d^p:v*u**(d.bit_count()//2+(p&d).bit_count()) for d,v in terms}
    pairs=[0]+[p for p in even if p.bit_count()==2]
    u=F(1,3)
    cols69=[basis(p,u) for p in pairs]
    wtilt=[F(w,Z)*prod((1+u*u*c[e]*sign(s,e))**2 for e in M) for s,w in enumerate(ws)]
    tilt={a:sum(w*sign(s,a) for s,w in enumerate(wtilt)) for a in even}
    h=[[u**((p.bit_count()+q.bit_count())//2)*tilt[p^q] for q in pairs] for p in pairs]
    gram=[[sum(x*D.get(i,0) for i,x in C.items()) for D in cols69] for C in cols69]
    for j,C in enumerate(cols69):
        for k,D in enumerate(cols69):
            assert h[j][k]==sum(x*y*u**((a.bit_count()+b.bit_count())//2)*c[a^b]
                                  for a,x in C.items() for b,y in D.items())
    # Explicit rational trial: match the entire order-u pair component.
    coef=[F(1)]+[u*residual(p) for p in pairs[1:]]
    def quad(m):
        return sum(coef[i]*coef[j]*m[i][j] for i in range(len(coef)) for j in range(len(coef)))
    bound=quad(h)/quad(gram)
    def largest(u,m):
        mat=np.array([[float(c[a^b])*u**((a.bit_count()+b.bit_count())//2)
                       for b in even] for a in even])
        ps=[a for a in even if a.bit_count()<=2*m]
        B=np.array([[float(basis(p,u).get(a,0)) for p in ps] for a in even])
        Q=np.linalg.qr(B)[0]
        return np.linalg.eigvalsh(mat)[-1],np.linalg.eigvalsh(Q.T@mat@Q)[-1]
    exact,ritz=largest(float(u),1)
    assert float(bound)<=ritz+1e-13<=exact+2e-13
    gap=sum(residual(a)**2 for a in even if a.bit_count()==4)
    a,b=largest(.025,1)
    assert abs((a-b)/(.025**4)-float(gap))<.015
    print(rows,cols,bound,float(bound),ritz,exact,'quartet gap',gap)
    if cols==2:
        import mpmath as mp
        with mp.workdps(55):
            mpq=lambda f:mp.mpf(f.numerator)/f.denominator
            errs=[]
            for vv in (mp.mpf(1)/10,mp.mpf(1)/20,mp.mpf(1)/40):
                amps=[F(27,41),F(3,41)]  # at t=1/3
                terms2=[(sum(M[j] for j in js),prod((amps[j] for j in js),start=F(1)))
                        for k in range(3) for js in combinations(range(2),k)]
                mat=mp.matrix([[mpq(c[i^j])*vv**((i.bit_count()+j.bit_count())//2)
                                for j in even] for i in even])
                N=mp.matrix(len(even),len(pairs))
                for j,p in enumerate(pairs):
                    for e,vv0 in terms2:
                        N[even.index(p^e),j]=mpq(vv0)*vv**(e.bit_count()//2+(p&e).bit_count())
                R=mp.cholesky(N.T*N)**-1
                projected=R*N.T*mat*N*R.T
                errs.append(mp.eigsy(mat,eigvals_only=True)[len(even)-1]-
                            mp.eigsy(projected,eigvals_only=True)[len(pairs)-1])
            print('tuned square successive gap ratios',*[float(a/b) for a,b in zip(errs,errs[1:])])
    if cols==3:
        aug=[a for a in even if a.bit_count()<=2 or
             (a.bit_count()==4 and any(a&e==e for e in M))]
        mat=[[u**((a.bit_count()+b.bit_count())//2)*c[a^b] for b in even] for a in even]
        def cert(ps):
            B=[[basis(p,u).get(a,0) for p in ps] for a in even]
            N=np.asarray(B,dtype=float)
            Q,R=np.linalg.qr(N)
            _,vec=np.linalg.eigh(Q.T@np.asarray(mat,dtype=float)@Q)
            coeff=np.linalg.solve(R,vec[:,-1])
            v=[sum(b*int(round(x*10**10)) for b,x in zip(row,coeff)) for row in B]
            return sum(a*b*h for a,row in zip(v,mat) for b,h in zip(v,row))/sum(a*a for a in v)
        for ps in (pairs,aug):
            lower=cert(ps)
            assert lower > F(1189067721 if ps==pairs else 1190379201,10**9)
            print(len(ps),'certified lower rounded down', (lower*10**9).__floor__())
        _,fullvec=np.linalg.eigh(np.asarray(mat,dtype=float))
        v=[abs(round(x*10**10)) for x in fullvec[:,-1]]
        assert min(v)>0
        upper=max(sum(x*y for x,y in zip(row,v))/w for w,row in zip(v,mat))
        assert upper < F(1190379263,10**9)
        print('certified full upper rounded up',(upper*10**9).__ceil__())

if __name__=='__main__':
    check(2,2)
    check(2,3)
