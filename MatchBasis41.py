"""Positive common-order planar basis test using consecutive noncrossing matchings."""
from fractions import Fraction as F
from Six41 import state

def solve(v,c,order):
    weights=[]
    for s in sorted(range(64),key=int.bit_count,reverse=True):
        nodes=[j for j in range(6) if s>>j&1]
        if len(nodes)%2:continue
        es=[(1<<i)|(1<<j) for i,j in zip(nodes[::2],nodes[1::2])]
        residual=F(v[sum(1<<order[j] for j in nodes)],v[0])
        for _,e,w in weights:
            if all((edge&s) in [0,edge] for edge in e) and s & ~sum(e)==0:
                residual-=w*c**(len(nodes)//2)
        weights.append((s,es,residual/c**(len(nodes)//2)))
    assert sum(w for _,_,w in weights)==1
    return weights
if __name__=='__main__':
    for p,q in [(7,32),(1,2)]:
        for depth in (2,20):
            for c in [F(1,2),F(3,4),F(99,100)]:
                tab=solve(state(p,q,depth),c,(0,1,2,5,4,3))
                print(p,q,depth,c,len([w for _,_,w in tab if w<0]),float(min(w for _,_,w in tab)))
