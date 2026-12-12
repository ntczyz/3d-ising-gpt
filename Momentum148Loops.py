"""Length 8 test on a contact-free momentum using the log of the even graph sum."""
from collections import Counter
from pathlib import Path
import json
from math import comb

D = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
A, B = (0,0,0), (0,1,0)
base = (A,B)

def add(x,d):
    return tuple(a+b for a,b in zip(x,d))

def edge(x,y):
    return tuple(sorted((x,y)))

def squares(e):
    x,y=e
    for d in D:
        if sum((b-a)*j for a,b,j in zip(x,y,d)):
            continue
        p,q=add(x,d),add(y,d)
        yield frozenset((e,edge(x,p),edge(p,q),edge(q,y)))

def polygons(path):
    x=path[-1]
    for d in D:
        y=add(x,d)
        if y==A and len(path)>2:
            yield frozenset(edge(x,y) for x,y in zip(path,path[1:]+[A]))
        elif y not in path and len(path)+sum(map(abs,y))<=8:
            yield from polygons(path+[y])

def phase(e):
    # twice the cosine at P=(pi,2*pi/3) on a y-directed bond in layer 1
    (u,v,w),q=e
    if w!=1 or q!=(u,v+1,w):
        return 0
    return (1 if u%2==0 else -1)*(2 if v%3==0 else -1)

def transfer_check():
    from Orders148Momentum import getSigs, transverse_transfer
    signatures=getSigs()
    terms,compute=transverse_transfer(4,10)
    vals=sum(c*compute(sig,top) for (sig,top),c in signatures.items())
    assert all(isinstance(x,int) for x in vals.flat)
    pieces=[vals[1:,terms.index(key)].tolist() for key in ((0,4),(1,2),(2,0))]
    actual=list(map(sum,zip(*pieces)))
    effective=[]
    for n,v in enumerate(actual,1):
        m=n+1
        eff=34*comb(m,2)-18*comb(m,3)+4*comb(m,4)
        assert v==eff-6*n*n-20*n-32
        assert 6*v==n**4-20*n**3+65*n*n+2*n-192
        effective.append(eff)
    return {'support_signatures':len(signatures),'n':'1..10',
            'transverse4':pieces[0],'vertical2_transverse2':pieces[1],
            'vertical4':pieces[2],'actual_t4_times_eight':actual,
            'effective_t4_times_eight':effective}

def main():
    counts,weights=Counter(),Counter()
    for loop in polygons([A,B]):
        counts[len(loop)]+=1
        weights[len(loop)]+=sum(phase(e) for e in loop)
    pairset={frozenset((p,q)) for p in squares(base) for e in p for q in squares(e) if q!=p}
    overlap=0
    for p,q in pairset:
        # Mixed derivative of two plaquette monomials sharing an edge.
        overlap+=((base in p)+(base in q))*(sum(map(phase,p))+sum(map(phase,q)))
    repeated=2*weights[4]
    log8=weights[8]-overlap-repeated
    series8=[weights[4],weights[6]-2*weights[4],log8-2*weights[6]+weights[4]]
    assert series8[:2]==[2,-10]
    out={'P_over_pi':['1','2/3'],'n':1,'simple_loops':dict(counts),
         'loops_weighted_by_twice_phase':dict(weights),'distinct_square_pairs':len(pairset),
         'distinct_square_pair_weight':overlap,'repeat_square_weight':repeated,
         'log_even_mixed_derivative_length8':log8,
         'eight_times_response_t0_t2_t4':series8,'quadratic_effective_t4_times_eight':34}
    out['finite_support']=transfer_check()
    assert series8[-1]==out['finite_support']['actual_t4_times_eight'][0]
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
    print(out)
if __name__=='__main__':
    main()
