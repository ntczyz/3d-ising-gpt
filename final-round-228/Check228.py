"""Read BoxResult228.json and test identities in Ising-Galois, revision supplied.
No floats in any pass/fail comparison. Python standard library only.
"""
from fractions import Fraction as F
from math import isqrt, comb, log, sqrt
import sys, json, hashlib
from pathlib import Path
here=Path(__file__).resolve().parent
raw=(here/'BoxResult228.json').read_bytes()
data=json.loads(raw)
N,G,P=data['order'],data['G'],data['Pal']
assert N==12 and data['boxes']==67 and len(G)==len(P)==N+1
print('sha256 input:',hashlib.sha256(raw).hexdigest())
print('N =',N,'  sorted boxes =',data['boxes'])
assert G[1:4]==[[0,0,0,-1],[0]*5+[-6,7],[0]*7+[-45,108,-64]]
assert P[1:4]==[[1,1,1],[3,6,9,8,7],[10,30,60,85,105,84,64]]
print('A.20-21 explicit rows 1-3 match')
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):r[i+j]+=u*v
    return r
def negpow(n):
    return [(-1)**k*comb(n,k) for k in range(n+1)]
def add(a,b,c=1):
    v=max(len(a),len(b))
    a=a+[0]*(v-len(a))
    for k,x in enumerate(b):a[k]+=x*c
    return a
def evalp(a,y):
    v=0
    for x in reversed(a):v=v*y+x
    return v
C=[[]]+[mul(P[n],negpow(n)) for n in range(1,N+1)]
for n in range(1,N+1):
    assert len(P[n])==2*n+1 and P[n][0]==comb(2*n,n)//2
    assert all(abs(v)*3**j<227**n*2**j for j,v in enumerate(P[n]))
    inv=[(-1)**n]
    forward=[comb(2*n,n)//2]
    for j in range(1,n+1):
        c,r=divmod(n*comb(n+j-1,n-j),j)
        assert r==0
        inv=add(inv,C[j],(-1)**(n-j)*c)
        forward=add(forward,G[j],comb(2*n,n+j))
    assert inv==G[n] and forward==C[n]
    for M in {2**(9*n),2**(9*N)}:
        R=2**(9*n)
        W=evalp(P[n],M)
        for k,b in enumerate(P[n]):
            j=(2*W+M**k)//(2*M**k)
            assert (j+R//2)%R-R//2==b
print('4.26, 6.6 and B.4/B.10 all',sum(map(len,P)),'coefficients pass')
# Reference from older connected support counts, not used to build the table.
if (here.parent/'proof196'/'Cubic196.json').is_file():
    sys.path.insert(0,str(here.parent/'proof225'))
    from Series225 import legacy
    old=legacy()
    for n,g in enumerate(old[1:N+1],1):
        assert {k:-x for k,x in enumerate(G[n]) if x}==g
    print('independent support table from 192/196 agrees through',min(N,len(old)-1))
else:
    print('older 196 file unavailable, optional internal check skipped')
# v = tanh K; U_n = v^n sum_k a_n,k*(1-v)^(2k)/(1+v)^(2k+2n).
press=[0]+[F(3*(-1)**(r+1),r) for r in range(1,N+1)]
chi=[1]+[0]*N
chi4=[-2]+[0]*N
for n in range(1,N+1):
    for k,v in enumerate(P[n]):
        q=mul(negpow(2*k),[(-1)**j*comb(2*n+2*k+j-1,j) for j in range(N+1-n)])
        for j in range(n,N+1):
            d=v*q[j-n]
            press[j]-=F(d,n)
            chi[j]+=2*d
            chi4[j]-=4*(3*n+1)*d
assert press[1::2]==[0]*6
# Arisue-Fujiwara Table I, hep-lat/0209002, with powers of v.
assert press[2::2]==[0,3,22,F(375,2),1980,24044]
# Butera-Comi p.2, hep-lat/0006009.
assert chi==[1,6,30,150,726,3510,16710,79494,375174,1769686,8306862,38975286,182265822]
assert [-2*x for x in mul([1,12,78],mul(chi,chi))[:3]]==chi4[:3]
print('HT reduced pressure v^2,v^4,...,v^12:',' '.join(map(str,press[2::2])))
print('HT chi2 v^0,...,v^12:',chi)
print('HT chi4 v^0,...,v^12:',chi4)
# Bhanot-Creutz-Lacki Table I, hep-lat/9206020, y=exp(-4K).
lt=[0]
for s in range(1,17):
    m=isqrt(s**3//27)
    assert m<=N
    a=-sum(F(G[j][s],j) for j in range(1,m+1) if s<len(G[j]))
    lt.append(4*s*a)
assert lt==[0,0,0,12,0,60,-84,420,-1056,3756,-11220,37356,-118164,389220,-1261932,4163592,-13680288]
print('LT energy y^0,...,y^16:',list(map(int,lt)))
# Equation (8.8) checked by integrating the polynomial, not numerical quadrature.
for n in (1,2,3):
    r=n*n
    I=sum(F(2*a,4**r*(n+k+1)) for k,a in enumerate(C[r]))
    v=F(8*(n+1)*(n+2),4**r)*sum(F(a,comb(r+n+k+1,r+1)) for k,a in enumerate(P[r]))
    assert 4*(r+1)*(n+1)*(n+2)*I==v>0
    print(f'8.8 n={n} power={v}, root approx={float(v)**(1/(n+2)):.10f}')
# X=1+sum m_n. Bound the LARGEST root via positive-variable transform.
# For x=(hi+t)/(1+t), bound the coefficients of (1+t)^d * X(x)
# individually by (n+1)^(1/4) times those of (1+t)^d.
def right_coeffs(X,h):
    d=len(X)-1
    return [sum(X[j]*sum(comb(j,a)*h**(j-a)*comb(d-j,i-a)
                          for a in range(max(0,i-(d-j)),min(j,i)+1))
                for j in range(d+1)) for i in range(d+1)]
X=[1]
for n in range(1,N+1):
    X=add(X,C[n],F(2,4**n))
    def sg(y):return evalp(X,y)**4-(n+1)
    lo,hi=F(0),F(1)
    for _ in range(42):
        mid=(lo+hi)/2
        if sg(mid)>0:lo=mid
        else:hi=mid
    # 1+t positive, all homogeneous coefficients are means below the threshold.
    assert sg(lo)>0>=sg(hi)
    for i,c in enumerate(right_coeffs(X,hi)):
        assert c<=0 or c**4<(n+1)*comb(len(X)-1,i)**4,(n,i)
    if n in (1,2,4,8,12):
        T=-4/log(float(hi))/sqrt(1-1/sqrt(n+1))
        print(f'8.2 n={n} bracket [{lo},{hi}] y~{float(hi):.11f} 8.3 single bound~{T:.7f}')
print('PASS')
