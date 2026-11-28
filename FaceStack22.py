"""2x2xn cube chain: exact corner/face transfer in four spin orbits."""
from fractions import Fraction



groups=((0,15),(1,2,4,8,7,11,13,14),(3,6,12,9),(5,10))
def layer(s):
    return sum((s>>i^s>>((i+1)%4))&1 for i in range(4))
def run(q,n):
    H=[q**(4-layer(s)) for s in range(16)]
    T=[[q**(4-(s^v).bit_count())*H[v] for v in range(16)] for s in range(16)]
    old=H[:]
    blocks=[[sum(T[g[0]][v] for v in h) for h in groups] for g in groups]
    assert all([sum(T[s][v] for v in h) for h in groups]==b for g,b in zip(groups,blocks) for s in g)
    small=[sum(H[s] for s in g) for g in groups]
    for _ in range(n-1):
        old=[sum(w*r[j] for w,r in zip(old,T)) for j in range(16)]
        small=[sum(w*r[j] for w,r in zip(small,blocks)) for j in range(4)]
    assert sum(small)==sum(old)
    return sum(small)
if __name__=='__main__':
    for n in (2,4,8,16,32): run(Fraction(25,16),n)
    print('symbolic orbit construction checked against 16-state transfer for five heights')

