"""Independent replication of the central continuation in sec. 8.3 and app. D.
No curve fit to Monte Carlo points. Inputs are published zero-field expansions
and the manuscript's printed estimates for Tc and alpha. Needs mpmath only.
Run: python -B Heat228.py
"""
from fractions import Fraction as F
from math import comb
from mpmath import mp
# [v^(2n)] log Z / V after subtracting log 2 + 3 log cosh K.
# Arisue and Fujiwara, hep-lat/0209002, table I, n = 1,...,17.
HT=list(map(F,["0","3","22","375/2","1980","24044","319170","18059031/4","201010408/3","5162283633/5","16397040750","266958797382","4437596650548","525549581866326/7","6448284363491202/5","179577198475709847/8","395251648062268272"]))
# [y^n] of log Z / V - 3K, y = exp(-4K).
# D. Andren 0706.3116 table 2, column a with index 2n.
LT=list(map(F,["0","0","0","1","0","3","-7/2","15","-33","313/3","-561/2","849","-9847/4","7485","-45069/2","346966/5","-427509/2","666750","-12520405/6","6583341","-83409453/4","464980286/7","-424819905/2","682202205","-17588511087/8","35552605353/5","-46131904167/2","675410878105/9","-979227570369/4","800606679471","-13121625909861/5","8621219166681","-113517616531821/4"]))

def coefficients():
    # d/dK = (1-v^2) d/dv above Tc and -4y d/dy below Tc.
    h=[F(0)]*19
    for n,r in enumerate(HT,1):
        b=2*n*(r+F(3,2*n))
        h[n-1]+=(2*n-1)*b
        h[n]-=4*n*b
        h[n+1]+=(2*n+1)*b
    l=[16*n*n*r for n,r in enumerate(LT)]
    assert h[:2]==[3,33] and l[:4]==[0,0,0,144]
    assert all(a.denominator==1 for a in h[:17]+l)
    return list(map(int,h[:17])),list(map(int,l))

def pade(w,c,alpha,delta,j,degree):
    # Expand (1-z)^(1+alpha) z^(-j) W'(z) in u=1-(1-z)^delta.
    D=len(w)-2-j
    assert D==sum(degree)
    d=[k*w[k]*c**k for k in range(1+j,len(w))]
    a=[mp.mpf(0)]*(D+1)
    for i in range(D+1):
        b=mp.fsum((-1)**i*comb(k,i)*d[k] for k in range(i,D+1))
        p=(1+alpha+i)/delta
        for k in range(D+1):
            a[k]+=b
            b*=(k-p)/(k+1)
    P,Q=mp.pade(a,*degree)
    assert max(abs(mp.fsum(Q[j]*a[n-j] for j in range(min(n,len(Q)-1)+1))
                   -(P[n] if n<len(P) else 0)) for n in range(D+1)) < mp.mpf('1e-24')
    # Lower bound by convex hull of Bernstein coefficients, with subdivisions.
    # These are high-precision numerical guards, not interval proofs.
    def test(q,depth):
        if min(q)>0:return min(q)
        assert depth>0
        a,b=[q[0]],[q[-1]]
        while len(q)>1:
            q=[(r+s)/2 for r,s in zip(q,q[1:])]
            a.append(q[0]); b.append(q[-1])
        return min(test(a,depth-1),test(b[::-1],depth-1))
    n=len(Q)-1
    lower=test([mp.fsum(Q[i]*comb(k,i)/comb(n,i) for i in range(k+1))
                for k in range(n+1)],20)
    return (lambda u:mp.polyval(P[::-1],u)/mp.polyval(Q[::-1],u)),lower

def run(nodes,end,dps,T='4.51151873',exponent='0.11015'):
    mp.dps=dps
    Kc=1/mp.mpf(T); vc=mp.tanh(Kc); yc=mp.exp(-4*Kc)
    al=mp.mpf(exponent); delta=mp.mpf('0.52')
    H,L=coefficients()
    above,hb=pade(H,vc**2,al,delta,0,(7,8))
    below,lb=pade(L,yc,al,delta,2,(14,15))
    # z=1-exp(-t). Integrate from the regular end to the critical end.
    # dW = exp(alpha*t) A(t) dt. Subtract A(infinity) for the finite part.
    gh,gl=above(mp.mpf(1)),below(mp.mpf(1))
    x,w=mp.gauss_quadrature(nodes,'legendre')
    grid=list(zip([(t+1)/2 for t in x],[t/2 for t in w]))
    def points(upper):
        left=0
        for right in (mp.mpf('0.5'),3,10,25,60,upper):
            b=min(right,upper)
            for u,v in grid:
                if not left:yield b*u**4,4*b*u**3*v
                else:yield left+(b-left)*u,(b-left)*v
            if b>=upper:break
            left=b
    def kernels(t):
        z=-mp.expm1(-t)
        r=mp.exp(-delta*t)
        return z,above(1-r),z*z*below(1-r),z**32,r,mp.exp(-t)
    # Three matches in the order pressure, d/dK, and regular part of W.
    p=[mp.log(2)+3*Kc**2/2-3*Kc,3*Kc-3,3-(gh-gl)/al]
    C=mp.matrix(3,3)
    C[2,0]=-1/al
    for t,wgt in points(end):
        z,A,B,c,r,e=kernels(t)
        dh=Kc-mp.atanh(vc*mp.sqrt(z))
        dl=-mp.log(z)/4
        v=wgt*mp.exp(al*t)
        p[0]+=v*(dh**2*A-dl**2*B)/2
        p[1]+=v*(dh*A+dl*B)
        p[2]+=v*((A-gh)-(B-gl))
        for j,f in enumerate((1,r,e)):
            u=c*f
            C[0,j]+=v*dl**2*u/2
            C[1,j]-=v*dl*u
            C[2,j]+=v*(u-(j==0))
    coeff=mp.lu_solve(C,mp.matrix(p))
    assert mp.norm(C*coeff-mp.matrix(p))<mp.mpf('1e-32')
    def heat(temperature):
        K=mp.mpf(temperature)/1000
        hi=K<Kc
        z=(mp.tanh(K)/vc)**2 if hi else mp.exp(-4*K)/yc
        result=3 if hi else 0
        for t,wgt in points(-mp.log1p(-z)):
            z,A,B,c,r,e=kernels(t)
            val=A if hi else B+c*(coeff[0]+coeff[1]*r+coeff[2]*e)
            result+=wgt*mp.exp(al*t)*val
        return result*K*K
    print('quadrature nodes, t cutoff, decimal digits =',nodes,end,dps)
    print('Padé denominator lower estimates',mp.nstr(hb,9),mp.nstr(lb,9))
    print('low correction',*[mp.nstr(b,14) for b in coeff])
    # Only now consult the validation sample.
    return [heat(k) for k,_,_ in sample]

# Feng and Blote, arXiv:0912.1467, Table III.
# Data encoded as [1000*K, 100000*c_MC, 100000*quoted uncertainty].
sample=[
    [120,5212,4],[140,7736,5],[150,9382,13],[160,11381,4],[166,12812,8],
    [170,13882,5],[172,14458,10],[178,16391,12],[180,17094,12],[190,21445,35],
    [195,24361,31],[200,27950,110],[205,32850,93],[208,36500,100],[210,39573,114],
    [214,48216,165],[215,51335,261],[216,54767,157],[217,58500,200],[227,211009,675],
    [228,201738,323],[229,195000,1000],[230,187829,300],[232,176800,150],[235,164500,1000],
    [238,152800,300],[240,146600,200],[250,123138,41],[260,106294,31],[270,93268,200],
    [280,82520,60],[290,73597,94],[300,66021,72],[310,59383,85],[350,39923,39],
    [360,36325,36],[370,33045,24],[380,30110,20],[390,27460,20],[400,25058,25],
    [420,20890,20],[440,17428,13],[450,15910,20],[460,14567,12],[480,12158,10],
    [500,10160,10],[550,6470,15],[600,4109,10],[650,2593,8],[700,1632,4],]

if __name__=='__main__':
    p=run(38,92,65)
    q=run(60,126,82)
    err=max(abs(x-y) for x,y in zip(p,q))
    print('largest difference on refinement:',mp.nstr(err,5))
    assert err<mp.mpf('1e-11')
    assert len(sample)==50
    print('K  c_cont  relative_error_percent  absolute_error/quoted_error')
    passed=[0,0]
    ratios=[]
    for (k,mc,s),h in zip(sample,q):
        r=(h*100000-mc)/mc
        z=abs(h*100000-mc)/s
        print('%5.3f %.10f %+.7f %.5f %s'%(k/1000,h,100*r,z,'' if z<=1 else 'outside'))
        ratios.append((abs(100*r),k))
        passed[k>=222]+=int(z<=1)
    r,k=max(ratios)
    print('in bounds:',sum(passed),'/ 50, high-T',passed[0],'/ 19, low-T',passed[1],'/ 31')
    print('maximum relative discrepancy %s%% at K=%.3f'%(mp.nstr(r,10),k/1000))
