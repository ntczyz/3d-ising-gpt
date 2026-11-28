"""Independent double-matching counts and a high-precision free-boundary band check."""
from functools import lru_cache
from mpmath import mp

def edges(w):
    return [(2*j,2*j+1) for j in range(w)]+[(i,i+2) for i in range(2*w-2)]

def counts(w):
    es=edges(w)
    @lru_cache(None)
    def matching(s):
        if not s: return 1
        i=(s&-s).bit_length()-1
        return sum(matching(s ^ (1<<a) ^ (1<<b)) for a,b in es
                   if i in (a,b) and s&(1<<a) and s&(1<<b))
    return [sum(matching(s)**2 for s in range(4**w) if s.bit_count()==2*j)
            for j in range(w+1)]

def check_bands(w,t):
    es=edges(w)
    states=[s for s in range(4**w) if s.bit_count()%2==0]
    horizontal=[mp.mpf(0)]*(4**w)
    horizontal[0]=mp.mpf(1)
    for a,b in es:
        e=(1<<a)|(1<<b)
        horizontal=[h+t*horizontal[s^e] for s,h in enumerate(horizontal)]
    S=mp.matrix([[t**((a.bit_count()+b.bit_count())//2)*horizontal[a^b]
                  for b in states] for a in states])
    roots,U=mp.eigsy(S)
    predicted=counts(w)
    for j in range(w+1):
        k=2*j
        measured=sum(U[0,i]**2 for i,r in enumerate(roots) if t**(k+1)<r<t**(k-1))
        ratio=measured/t**(2*k)
        print('width,source size,scaled weight,limit:', w,k,mp.nstr(ratio,12),predicted[j])
        assert abs(ratio-predicted[j]) < mp.mpf('0.001')

if __name__=='__main__':
    print('B5 coefficients',counts(5))
    assert counts(5)==[1,13,64,148,160,64]
    mp.dps=85
    for width in (1,2,3): check_bands(width,mp.mpf('0.0001'))
