"""Recompute the round 189 tables before reading any earlier result.
Python stdlib only. From a clean directory within this project:
python -B -X utf8 Build189.py
"""
from pathlib import Path
import json,hashlib
from math import comb
from Project189 import expansion, newton, merge, evalpower, readrow, disk
from Radial189 import mixed,layers
from Mode189 import kernel,kernel_terms
from Angle189 import physical
from Height189 import test
from Physical189 import compute
def labelled(data):
    return {','.join(map(str,k)):v for k,v in sorted(data.items())}
def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def save(stem,data):
    path=Path(stem+'189.json')
    b=(json.dumps(data,indent=1,sort_keys=True)+'\n').encode()
    if path.exists() and path.read_bytes()!=b:
        raise RuntimeError(path.name+' changed')
    path.write_bytes(b)
    print(path,sha(path),flush=True)
def project():
    rows={}
    bands={}
    for R in (1,2,3,4):
        Z=expansion(disk(R),3)
        W=rows[R]=newton(Z)
        # No old Ising results in this computation.
        for n in list(range(10))+[23,100]:
            assert evalpower(Z,n)=={ij:readrow(v,n) for ij,v in W.items() if readrow(v,n)}
        assert all((i+j)%2==0 and i!=1 for i,j in W)
        cap={1:3,2:3,3:2,4:2}[R]
        assert newton(expansion(disk(R),cap,True))=={
            ij:z for ij,z in W.items() if sum(ij)<=2*cap}
        bands[R]=dict(split=labelled(W),univariate=[merge(W,i) for i in range(4)],
                      full_depth=cap,raw=labelled(Z))
    for R in (2,3,4):
        lo,hi=rows[R-1],rows[R]
        assert all(hi.get(k)==lo.get(k) for k in lo.keys()|hi.keys() if k[1]<2*(R-1))
    save('Band',bands)
    return rows
def radial(rows):
    checks={}
    cases=0
    for R in range(2,13):
        F=layers(R,36)
        result=[mixed(F,n) for n in range(33)]
        for n,(top,exterior,core) in enumerate(result):
            if R<=4:
                v=(0,2*R-2)
                assert top==readrow(rows[R][v],n)-readrow(rows[R-1][v],n)
            if R<=3:
                v=(2,2*R-2)
                assert core+exterior==readrow(rows[R][v],n)-readrow(rows[R-1][v],n)
                cases+=1
        checks[R]=dict(contacts=F,results=result)
    # Hole tests, comparing a transfer on actual grids with a chain computation.
    holes=[]
    for R in (2,3):
        z=disk(R-1)
        extra=sorted(disk(R)-z)
        for cut in (extra[:1],extra[2:3],extra[1::3],extra[1:6],extra[::2]):
            F=layers(R,17,z|set(cut))
            we=newton(expansion(z|set(cut),R))
            for n in range(14):
                top,ex,cor=mixed(F,n)
                a,b=(0,2*R-2),(2,2*R-2)
                assert top==readrow(we.get(a,[]),n)-readrow(rows[R-1][a],n)
                assert cor+ex==readrow(we.get(b,[]),n)-readrow(rows[R-1][b],n)
                cases+=1
            holes.append(dict(R=R,extra=cut,delta=mixed(F,0)))
    tags={k:labelled(v) for k,v in kernel_terms().items()}
    save('Mode',dict(tags=tags,first=checks,holes=holes,mixed_checks=cases))
    return checks
def spins():
    check=test(20)
    tags=compute(4,9)
    short=compute(1,31)
    assert not any(a[1]==4 for a in short)
    assert all(short[m,2]==4 for m in range(1,30,2))
    for m in range(1,26,2):
        def h(i):return sum((-1)**k*(k+1)*comb(i-k+4,4) for k in range(i+1))
        assert short.get((m,6),0)==-4*sum(c*h((m-3)//2-j)
                               for j,c in enumerate([11,48,70,48,11]))
    for i in range(1,5):
        for j in range(5-i):
            key=(2*j+1,)+(2,)*i+(0,)*(4-i)
            assert tags.get(key,0)==check['triangle'][i][j]
    cols={}
    for k,t in tags.items():
        r=sum(k)//2
        extra=sum(max(0,j//2-1) for j in k[1:])
        col=cols.setdefault(r,[0]*4)
        col[extra]+=t
    exact=[sum(cols[r]) for r in range(5)]
    assert [cols[r][0] for r in range(5)]==physical(4)
    save('Spin',dict(direct=labelled(tags),star=labelled(short),excess=cols,
                     exact=exact,renewal=check))
    return exact
def compare(rows,front,exact):
    # Old files are read only now, after all new tables have been produced.
    from Evaluate188 import J
    for r,check in front.items():
        for n,(v,_,_) in enumerate(check['results']):
            assert v==J(r-1,n)
    def read(name):return json.loads(Path(name+'188.json').read_bytes())
    last=read('Next')
    assert merge(rows[2],2)==last['inner_Newton']
    assert merge(rows[3],2)==last['bulk_Newton']
    assert exact==[read('Loop')['u'][str(i)] for i in (1,3,5,7,9)]
    print('Verified against planar shell formula, two old Newton rows and independent cycles.')
def main():
    if not __debug__:raise ValueError('assertions required')
    grid=project()
    outside=radial(grid)
    u=spins()
    compare(grid,outside,u)
if __name__=='__main__':main()
