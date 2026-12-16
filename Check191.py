"""Two independent checks of the common-endpoint calculation, with integer arithmetic."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
from functools import cache
from collections import defaultdict
import json
import sys

root=Path(__file__).resolve().parent
@cache
def B(n,k):
    if n==1:return 1
    return sum(comb(k,i)**2*B(n-1,i) for i in range(k+1))

def diff(k):
    d=2*k+1
    return sum(comb(d,j)*(3**j*4**(d-j)-3**(d-j)*4**j) for j in range(k+1))

def closed_check(k):
    # Direct multiplication of the two tilted linear forms.
    return sum(comb(h,j)*comb(2*k-h,k-j)*4**(k-h+2*j)*3**(k+h-2*j)
        for h in range(2*k+1) for j in range(max(0,h-k),min(h,k)+1))

def cert():
    beta=Q(1033,1000)
    t=Q(109,500);s=Q(3,4);p=t*beta
    y=p*p*s; w=(p/(4*(1+5*y)))**2;g=(1-y)/(1+5*y)
    assert 441*w<1 and y<Q(1,25)
    low=g*sum(B(3,j)*comb(2*j,j)*(12*w)**j for j in range(96))
    hi=low+g*B(3,96)*comb(192,96)*(12*w)**96/(1-432*w)
    f=g**2*(sum(B(3,j)*diff(j)*w**j for j in range(96))
         +7*B(3,96)*(49*w)**96/(1-441*w))
    assert Q(111,100)<low<hi<Q(1117,1000)
    assert f<Q(436,100)
    assert all(diff(j)==closed_check(j) for j in range(41))
    assert all(diff(j)<=7*49**j and B(3,j+1)<=9*B(3,j) for j in range(97))
    def cost(c,f=f,lo=low,hi=hi):
        a=(1+c*c-2*c*(1+5*y)/(3*p*(1+s)))/(1-y)**2
        b=2*c/(3*p*(1+s)*(1-y))
        assert a>0 and b>0
        return Q(2,5)*(a*f+b*hi-((1+5*lo)/6)**2)
    vals={'N_lo':low,'N_hi':hi,'F_hi':f,'C_hi':(hi-1)*(1-5*y)/(1-y),
          'J_plus_hi':cost(p),'J_minus_hi':cost(p*s)}
    for name,c in [('plus',p),('minus',p*s)]:
        v=cost(c,Q(436,100),Q(111,100),Q(1117,1000))
        assert 0<v<Q(24,25)
        vals['round_J_'+name+'_hi']=v
    assert vals['C_hi']<3*(beta-1)
    return {k:int(v*10**12)+(0 if k.endswith('_lo') else 1) for k,v in vals.items()}

def cube(n,order,ban=None):
    # Stream over actual directed walks. Keep all endpoints and the last direction.
    O=(0,)*n
    counts=[{O:1}]; state={(O,None):1}
    for l in range(order):
        cur=defaultdict(int); tab=defaultdict(int)
        for (x,back),a in state.items():
            for d in range(2*n):
                if d==back or (l==0 and d==ban):continue
                v=1 if d%2==0 else -1
                i=d//2; y=x[:i]+(x[i]+v,)+x[i+1:]
                z=(4 if v==1 else 3)*a
                cur[y,d^1]+=z
                tab[y]+=z
        counts.append(tab); state=cur
    N=[counts[l].get(O,0) for l in range(0,order+1,2)]
    F=[sum(a*counts[k-i].get(x,0) for i in range(k+1)
               for x,a in counts[i].items()) for k in range(0,order+1,2)]
    return N,F

def walks(n,R):
    l=12*(2*n-1)
    def rational(k,p):
        # [z^(2k)] (1-12z^2)^p/(1+l z^2)^(p+2j) times row j and z^(2j).
        def row(j):
            return B(n,j)*(comb(2*j,j)*12**j if p==1 else diff(j))
        return sum(comb(p,h)*(-12)**h*row(j)*comb(2*j+p+q-1,q)*(-l)**q
            for j in range(k+1) for h in range(min(p,k-j)+1) for q in [k-j-h])
    N,F=cube(n,2*R)
    assert N==[rational(k,1) for k in range(R+1)]
    assert F==[rational(k,2) for k in range(R+1)]
    rows={'full_return':N,'full_pair':F}
    for ban,c in enumerate((4,3)):
        A,E=cube(n,2*R,ban)
        assert all(2*n*a==(2*n-1)*u+(k==0) for k,(a,u) in enumerate(zip(A,N)))
        for k in range(R+1):
            lhs=E[k]-(24*E[k-1] if k else 0)+(144*E[k-2] if k>=2 else 0)
            rhs=F[k]+(c*c*F[k-1] if k else 0)
            cross=F[k]-N[k]+(l*F[k-1]+12*N[k-1] if k else 0)
            assert 7*n*(rhs-lhs)==2*c*cross
        rows['missing_'+str(c)]=E
    return rows

def build():
    if not __debug__:raise RuntimeError('assertions required')
    tables={'outward_rounding_1e12':cert()}
    for n,r in [(2,9),(3,9),(4,5)]:tables[str(n)]=walks(n,r)
    return tables

if __name__=='__main__':
    result=build()
    path=root/'Checks191.json'
    payload=(json.dumps(result,indent=2)+'\n').encode()
    if sys.argv[1:]==['--init'] and not path.exists():path.write_bytes(payload)
    if payload!=path.read_bytes():raise ValueError('table differs')
    print(result['outward_rounding_1e12'])
    print('verified',sum(len(result[str(i)]['full_pair'])*4 for i in (2,3,4)),'walk coefficients')
