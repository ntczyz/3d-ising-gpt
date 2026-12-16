"""Low-dimensional data only in predict(). Target dimensions are read for
verification after the predictions have been computed."""
from pathlib import Path
from fractions import Fraction as Q
from math import comb
import sys,json
from Gas192 import occupancy,lift,trim
from Legendre192 import reconstruct,transform
from OrbitGas192 import extract
root=Path(__file__).resolve().parent

def predict(available,j,h,orders):
    r=max(1,h);cut=max(1,2*h)
    assert set(available)==set(range(1,r+1))
    assert all(len(v)==cut+1 for v in available.values())
    H={n:transform(v) for n,v in available.items()}
    # degree in the lattice dimension is <=r; at n=0 there is no interaction
    newton={}
    for b in range(1,r+1):
        rows=[[0]]
        for m in range(1,cut+1):
            q=[0]*(2*m+1)
            for n in range(1,b+1):
                for i,t in enumerate(H[n][m]):
                    q[i]+=(-1)**(b-n)*comb(b,n)*t
            if b>max(1,m//2): assert not any(q)
            rows.append(trim(q))
        newton[b]=rows
    table={}
    for n in range(1,j+1):
        row=[[0]]
        for m in range(1,cut+1):
            f=[0]*(2*m+1)
            for b in range(1,r+1):
                for i,t in enumerate(newton[b][m]):f[i]+=comb(n,b)*t
            row.append(trim(f))
        table[n]=row
    m=j+h
    return [sum((-1)**(j-n)*comb(j,n)*reconstruct(H,m,k,cut)[m] for n,H in table.items()) for k in orders]

def build():
    if not __debug__:raise RuntimeError('assertions required')
    src=json.loads((root/'AxisGas6-192.json').read_bytes())['density']
    answers=[]
    for j in range(2,7):
        for h in range(min(j-1,10-j)+1):
            r=max(1,h);cut=max(1,2*h)
            training={n:src[str(n)][1][:cut+1] for n in range(1,r+1)}
            assert r<j
            guesses=predict(training,j,h,range(1,23))
            assert all(q.denominator==1 for q in guesses)
            answers.append(dict(j=j,h=h,m=j+h,last_dimension=r,last_order=cut,
                                by_k=list(map(int,guesses))))
    # Deliberately under-supply the sixth-order contribution, using the
    # one- and two-axis coefficients for all m<=6 (including m=6).
    small={n:transform(src[str(n)][1][:7]) for n in (1,2)}
    low={}
    for n in (1,2,3):
        low[n]=[[0]]
        for m in range(1,7):
            f=[0]*(2*m+1)
            for a,g in ((n-2*comb(n,2),small[1]),(comb(n,2),small[2])):
                for i,v in enumerate(g[m]):f[i]+=a*v
            low[n].append(trim(f))
    partial=sum((-1)**(3-n)*comb(3,n)*reconstruct(low[n],6,6,6)[6] for n in (1,2,3))
    assert partial==2664
    # Independent targets use rows of strictly larger dimension.
    oracle={int(k):v for k,v in src.items()}
    actual=occupancy(extract(oracle,3,6),6)
    assert actual==2760 and actual-partial==96
    count=0
    for g in answers:
        row=extract(oracle,g['j'],g['m'])
        for k,v in enumerate(g['by_k'],1):
            assert occupancy(row,k)==v
            count+=1
    ext=json.loads((root/'Eight192.json').read_bytes())['klog8']
    for m,a in enumerate(oracle[3][1]):
        assert occupancy(a,8)==lift(ext,m)
    print(count,'predictions,',len(answers),'rows. Examples',
          [(g['j'],g['h'],g['last_dimension'],g['by_k'][g['j']]) for g in answers])
    return {'checks':count,'nonzero':sum(x!=0 for g in answers for x in g['by_k']),
            'eight':11,'test6':dict(lower=int(partial),actual=actual,missing=int(actual-partial)),'predictions':answers}

if __name__=='__main__':
    r=build()
    out=root/'Transfer192.json'
    data=(json.dumps(r,indent=2)+'\n').encode()
    if '--init' in sys.argv[1:] and not out.exists():out.write_bytes(data)
    if out.read_bytes()!=data:raise ValueError('cross-dimension verification changed')
