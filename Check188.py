"""Cross-checks for round 188. No fitting to the target 776 or to c0.
Run from a directory containing the frozen JSON files, Python >=3.10,
with numpy and numba. The solver uses only Taylor coefficients at t=0.
"""
from pathlib import Path
import json
import hashlib
from math import comb
from Fast188 import from_graph
from Neighborhood188 import a,b,neighbors,shell2,rectangle,bit_graph,low_pairs,predict

def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def frozen(k,hash_):
    p=k+"188.json"
    assert sha(p)==hash_,p
    return json.loads(Path(p).read_bytes())
def data(k):
    return json.loads(Path(k+"188.json").read_bytes())

def D(x,k,i=0):
    assert i+k<len(x)
    return sum((-1)**j*comb(k,j)*x[i+j] for j in range(k+1))
def eval_newton(w,n):
    return sum(comb(n,j)*z for j,z in enumerate(w))
def coordinates(y,m,k):
    w=[(-1)**j*D(y,j,m) for j in range(k+1)]
    for _ in range(m):
        for j in range(k-1,-1,-1):
            w[j]-=w[j+1]
    return w

def localrow(g,n):
    """Exact formula for A2 via tiny cores and radial excursions."""
    p,u,v,q,x,y,s=g
    m=p+q
    c=comb(p,2)+comb(q,2)
    return (eval_newton([-4,-1,1],n)
        + m*eval_newton([0,-1,-4,0,2],n)
        + c*eval_newton([0,0,2,4,2],n)
        + p*q*eval_newton([0,1,7,12,6],n)
        + s*eval_newton([-2,0,12,16,6],n)
        + (u+x)*comb(n+3,4)+(v+y-u-x)*(comb(n+4,4)-n-1))

def closed(g,n):
    X,Y,Z=predict(*g)['raw_coefficients']
    return X+(n+3)*Y+comb(n+3,2)*Z

def short(j,k):
    # Complete core. Input [t^6]c1, [t^8]c2.
    a,b=j+6,k-72
    assert (2*b-7*a)%3==0
    U,V=b-4*a,(2*b-7*a)//3
    return dict(U=U,V=V,XYZ=[584,-304+4*(V-U),192+4*(U+V)],
                Q0=16*k-56*j-1240)

def probe(points,r,last):
    root,edges=bit_graph(points)
    return from_graph(len(points),edges,{'root':root},2*r,last,True)['root']

def examine(g,t,with_sixth=True):
    # independent identities, for a single root, n starts at zero
    pred=predict(*g)
    L=pred['leading']
    assert all(z[0]==1 for z in t)
    assert all(z[1]==-1-n+(g[0]+g[3])*comb(n+1,2) for n,z in enumerate(t))
    assert all(z[2]==localrow(g,n) for n,z in enumerate(t)),(g,t[1:3])
    a2=[z[2] for z in t]
    M=D(a2,4,1)
    N=-4*D(a2,3,1)-10*M
    p,u,v,q,x,y,s=g
    assert M==(p+q)**2+4*p*q+p+q+6*s+v+y
    assert N==4*(2*(-p-q+2*p*q+4*s+v+y)+(p+q)*(p+q-1)+v+y-u-x+2*s)-2*M
    if (p,q,s)==(3,3,2):
        w=short(a2[1],a2[2])
        assert [w['U'],w['V']]==[u+x,v+y]
        assert w['XYZ']==pred['raw_coefficients']==[584,120+N-6*M,14*M-952-N]
        assert w['Q0']==24*M-1912==closed(g,0)
    cols=list(zip(*t))
    assert D(cols[4],9)==L and D(cols[5],11,1)==L
    assert D(cols[5],11)+11*L==closed(g,0)
    if with_sixth:
        assert D(cols[6],13,1)+13*L==closed(g,1)
    for r,col in enumerate(cols):
        for i in range(max(0,r-3),len(col)-(2*r+1)):
            assert D(col,2*r+1,i)==0,(g,i,r)
    return dict(patch=g,low_6_8=[a2[1],a2[2]],M=M,N=N,mass=L,
                Q0=closed(g,0),Q1=closed(g,1),D9=D(cols[4],9),
                D11=[D(cols[5],11,i) for i in range(2)],
                D13_at_1=D(cols[6],13,1) if with_sixth else None)

def check_boxes(tube,tail,fast):
    runs={}
    copies=0
    for k,box in fast['boxes'].items():
        w,h=map(int,k.split('x'))
        roots={}
        edges=[(1<<i)^(1<<(i+delta)) for i in range(w*h)
               for delta,ok in ((1,i%w+1<w),(w,i//w+1<h)) if ok]
        for xy,orb in box['orbits'].items():
            x,y=map(int,xy.split(','))
            roots[xy]=3<<(x+w*y)
        # Add n=0 from a fresh computation, never in the frozen positive arrays.
        zero=from_graph(w*h,edges,roots,10,0,True)
        for xy,orb in box['orbits'].items():
            x,y=map(int,xy.split(','))
            g=low_pairs(rectangle(w,h,x,y))
            row0=zero[xy][0]
            if k in tube['boxes']:
                tl=tail['boxes'][k]['orbits'][xy]
                tb=tube['boxes'][k]['orbits'][xy]
                assert tl['multiplicity']==tb['multiplicity']==orb['multiplicity']
                assert tl['M'][:14]==tb['M']==[z[:6] for z in orb['M']]
                examine(g,[row0]+tl['M'],False)
                copies+=1
            # D13 starts at 1, so the order-12 entry of row zero isn't required.
            test=examine(g,[row0]+orb['M'],False)
            col=[z[6] for z in orb['M']]
            raw=D(col,13)
            assert raw+13*test['mass']==test['Q1']
            test['D13_at_1']=raw
            test['c0']=row0
            runs[k+':'+xy]=test
    assert copies==50 and len(runs)==80
    return runs

def shapes():
    cases={}
    for name,leaves in [
        ('root',[]),('one',[(-1,0)]),('same',[(-1,0),(0,1)]),
        ('different',[(-1,0),(2,0)]),('rail',[(0,1),(1,1)]),('core',neighbors)]:
        pts={a,b,*leaves}
        small=probe(pts,2,6)
        g=low_pairs(pts)
        assert all(r[2]==localrow(g,n) for n,r in enumerate(small))
        cases[name]=dict(points=sorted(pts),patch=g,row=[r[2] for r in small])
    return cases

def counterexample():
    common={a,b,(-1,0),(0,1),(0,-1),(1,-1)}
    pairs=[({a,b,(-1,0),(0,1),(2,0)},[(-2,0),(3,0)]),
           (common|{(-1,-1)},[(0,-2),(1,-2)])]
    examples=[]
    for k,(root,ends) in enumerate(pairs):
        sides=[]
        for z in ends:
            P=root|{z}
            rows=probe(P,6,17)
            g=low_pairs(P)
            checks=examine(g,rows)
            sides.append(dict(points=sorted(P),M=rows,checks=checks))
        L,R=sides
        assert all(x[:3]==y[:3] for x,y in zip(L['M'],R['M']))
        assert L['checks']['Q0']!=R['checks']['Q0']
        if k:
            assert all(x[:5-n]==y[:5-n] for n,(x,y) in enumerate(zip(L['M'],R['M'])) if n<5)
        examples.append(sides)
    return examples

def main():
    tube=frozen('Tube','fca8c78efa58780371b4e2d8b47b070e6b3fd73d3e33287d060fb839b45a7e86')
    tail=frozen('Tail','92292f5a02cbb8d40b2e61c54424fa24d59af385aa0c6cfdf5a5d2e25bf0e953')
    fast=frozen('Fast','ea525f5b34ea1e725593bd87d5278dc9d6f4fa545e7e50a12046366fa4f7bcbf')
    assert tube['source_sha256']==tail['source_sha256']==sha('Tube188.py')
    assert fast['source_sha256']==sha('Fast188.py')
    assert tube['M']==tail['M'][:14]==[r[:6] for r in fast['M']]
    g=low_pairs({a,b,*neighbors,*shell2})
    assert data('Neighborhood')['bulk_inputs']==g
    assert data('Band')['bulk']['raw_coefficients']==predict(*g)['raw_coefficients']
    pos=list(zip(*tail['M']))
    raw4=-D([0]+list(pos[4]),9)
    raw5=-D([0]+list(pos[5]),11)
    raw6=D([z[6] for z in fast['M']],13)
    low=short(pos[2][0],pos[2][1])
    p,q=g[0],g[3]
    L=4*(comb(p,2)+comb(q,2))
    z0=[1]+[data('Loop')['c0'][str(2*r)] for r in range(1,6)]
    assert raw4+L==z0[4]
    assert raw5+low['Q0']-11*L==z0[5]
    assert raw6+13*L==closed(g,1)
    bulk=examine(g,[z0]+tail['M'],False)
    bulk.update(D13_at_1=raw6,positive_recovery=[raw4,raw5],c0=z0,short=low)
    newton=[]
    for r in range(6):
        start=max(1,r-3)
        # Never use n=0 even to fit the constant, including for r=0.
        w=coordinates([0]+list(pos[r]),start,2*r)
        for n,v in enumerate([z0[r]]+list(pos[r])):
            correction={(4,0):L,(5,0):low['Q0'],(5,1):L}.get((r,n),0)
            assert v==eval_newton(w,n)+correction,(r,n)
        newton.append(w)
    print('bulk from positive data and local counts:',bulk,flush=True)
    boxes=check_boxes(tube,tail,fast)
    print('matched all 50 common orbits, all 80 local predictions through D13',flush=True)
    cases=shapes()
    ex=counterexample()
    print('asymmetric counterexamples:',[[c['checks']['Q0'] for c in pair] for pair in ex])
    res=dict(description='Exact integer cross-checks. n=0 is used only for testing.',
             bulk=bulk,newton=newton,tiny=cases,boxes=boxes,counterexamples=ex)
    out=Path('Check188.json')
    raw=(json.dumps(res,indent=1)+'\n').encode()
    if out.exists() and out.read_bytes()!=raw: raise ValueError('saved check differs')
    out.write_bytes(raw)
    print('sha256',sha(out))

if __name__=='__main__':
    if not __debug__:
        raise ValueError("assertions are required")
    main()
