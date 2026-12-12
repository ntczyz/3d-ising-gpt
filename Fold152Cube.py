"""Round 152. 2x2x2 nearest-neighbour cube. Integer weights with q=exp K=a/b."""
from itertools import permutations,product
from math import log
import json
from pathlib import Path
from fractions import Fraction
import argparse

def orbits():
    maps=[]
    for ax in permutations(range(3)):
        direct=[sum(((i>>a)&1)<<j for j,a in enumerate(ax)) for i in range(8)]
        for off in range(8):
            maps.append(tuple(i ^ off for i in direct))
    seen=set()
    for ks in product(range(4),repeat=8):
        if ks in seen:
            continue
        o={tuple(ks[i] for i in perm) for perm in maps}
        o|={tuple(3-k for k in a) for a in o}
        assert seen.isdisjoint(o)
        seen.update(o)
        yield ks, len(o)
    assert len(seen)==4**8

def compute(a,b):
    assert a>b>0
    edges=[(i,i+(1<<j)) for i in range(8) for j in range(3) if not (i>>j)&1]
    bits=[tuple(i for i in range(8) if (x>>i)&1) for x in range(256)]
    inside=[sum(((x>>i)^(x>>j))&1 for i,j in edges) for x in range(256)]
    scale=[a**(2*(36-m))*b**(2*m) for m in range(37)]
    def moments(k):
        # Multiplication by (ab)^36 gives integer weights because the cube
        # has 12 internal and 24 external nearest-neighbour bonds.
        u=sum(k)
        ff=[scale[inside[x]+u+sum(3-2*k[i] for i in bits[x])] for x in range(256)]
        for l in range(8):
            d=1<<l
            for i in range(0,256,2*d):
                for j in range(i,i+d):
                    ff[j],ff[j+d]=ff[j]+ff[j+d],ff[j]-ff[j+d]
        return ff

    H=moments((0,)*8)
    assert min(H)>0
    # Validate the full even-product envelope and the stronger pair inequality.
    maxima={}
    n=N=0
    for ks,size in orbits():
        n+=1;N+=size
        v=moments(ks)
        assert v[0]>0
        for A in range(1,256):
            ids=bits[A]
            s=sum(H[1<<i] for i in ids)
            r=sum(v[1<<i] for i in ids)
            if len(ids)%2:
                assert abs(v[A])*H[0]<=H[A]*v[0]
                assert H[A]<=s
                continue
            d=H[A]*v[0]-v[A]*H[0]
            den=H[0]*v[0]
            assert d>=0
            assert 2*den*d <= (s*v[0])**2-(r*H[0])**2
            diagonal=sum((H[1<<i]*v[0])**2-(v[1<<i]*H[0])**2 for i in ids)
            assert 0<=diagonal
            assert 2*den*d+diagonal <= (s*v[0])**2-(r*H[0])**2
            tag='even_'+str(len(ids))
            if len(ids)==2:
                i,j=ids
                assert den*d <= H[1<<i]*H[1<<j]*(v[0]**2)-v[1<<i]*v[1<<j]*(H[0]**2)
                tag='pair_L1_'+str((i^j).bit_count())
            if tag not in maxima or maxima[tag][0]*den < d*maxima[tag][1]:
                maxima[tag]=(d,den,A,ks)
    return dict(q=f'{a}/{b}',K=log(a/b), profiles=N, orbits=n, even_count=N*127,
                odd_count=N*128,pair_count=N*28, plus_m=H[1]/H[0],
                plus_adjacent=H[3]/H[0], even_edge_bound=2*(H[1]/H[0])**2,
                max_gap={key:dict(delta=num/den,mask=A,exterior_negative_counts=k)
                        for key,(num,den,A,k) in sorted(maxima.items())})

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--q',type=Fraction,default=Fraction(2349,1882))
    args=parser.parse_args()
    r=compute(args.q.numerator,args.q.denominator)
    text=json.dumps(r,indent=2)
    print(text)
    Path('Fold152Cube.json').write_text(text+'\n',encoding='utf-8')

