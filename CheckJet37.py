"""High-precision spectral check, computed independently from the exact template expansion."""
from mpmath import mp
from Jet36 import evaluate,ladder
from Direct37 import solve

def check(w,t):
    h=[mp.mpf(0)]*4**w
    h[0]=1
    for i,j in ladder(w):
        edge=(1<<i)|(1<<j)
        h=[v+t*h[s^edge] for s,v in enumerate(h)]
    states=[i for i in range(4**w) if not i.bit_count()%2]
    matrix=mp.matrix([[t**((s.bit_count()+r.bit_count())//2)*h[s^r] for r in states] for s in states])
    eigen,vec=mp.eigsy(matrix)
    exact=solve(w)
    for j,(b,c,d) in enumerate(evaluate(w),1):
        k=2*j
        mass=sum(vec[0,i]**2 for i,v in enumerate(eigen) if t**(k+1)<v<t**(k-1))
        estimated=(mass/t**(2*k)-b-c*t*t-d*t**4)/t**6
        print(w,k,mp.nstr(estimated,18),exact[j])
        assert abs(estimated-exact[j])<mp.mpf('0.001')

if __name__=='__main__':
    mp.dps=110
    for width in (1,2,3): check(width,mp.mpf('0.0001'))
