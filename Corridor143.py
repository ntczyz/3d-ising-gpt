"""Spin-level checks for a minimally crossed corridor with arbitrary finite reservoirs."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import json
from pathlib import Path

import numpy as np


def histories(height):
    return list(product((-1, 1), repeat=height))


def marginal(height, count, edges, v, attachment=0):
    """Exact spin histogram on one column of a finite reservoir, free longitudinal ends."""
    words = histories(height)
    weights = {word: 0 for word in words}
    for columns in product(words, repeat=count):
        p = 1
        for tape in columns:
            for a, b in zip(tape, tape[1:]):
                p *= v.denominator + v.numerator*a*b
        for x, y, t in edges:
            for a, b in zip(columns[x], columns[y]):
                p *= t.denominator + t.numerator*a*b
        weights[columns[attachment]] += p
    total = sum(weights.values())
    return [F(p, total) for p in weights.values()]


def connected_from_spins(words, left, bare, right, length):
    pair = [[(sum(x*y for x, y in zip(a, b))**2-len(a))//2 for b in words] for a in words]
    moments, connected = {}, {}
    for mask in range(1 << length):
        cur = left[:]
        for i in range(length):
            law = right if i+1 == length else bare
            cur = [p*sum(a*pair[j][k] for j, a in enumerate(cur)) for k, p in enumerate(law)] if mask >> i & 1 else [p*sum(cur) for p in law]
        moments[mask] = sum(cur)
        if mask:
            bit = mask & -mask
            connected[mask] = moments[mask]-sum(connected[sub]*moments[mask ^ sub]
                for sub in connected if sub & bit and (sub & mask) == sub)
    return connected[(1 << length)-1]


def through_covariances(words, left, bare, right, length):
    obs = [[a[i]*a[j] for a in words] for i, j in combinations(range(len(words[0])), 2)]
    def dot(x,y): return sum(a*b for a,b in zip(x,y))
    means = [dot(bare,p) for p in obs]
    kernel = [[sum(w*a*b for w,a,b in zip(bare,x,y))-mx*my for y,my in zip(obs,means)]
              for x,mx in zip(obs,means)]
    h = [dot(right,p) for p in obs]
    for _ in range(length-1):
        h = [dot(row,h) for row in kernel]
    return dot([dot(left,p) for p in obs],h)


def finite_checks():
    tests=0
    for h in (3,4):
        w=histories(h)
        v=F(2,7)
        bare=marginal(h,1,[],v)
        left=marginal(h,3,[(0,1,F(1,5)),(0,2,F(2,9))],v)
        edges=[(0,1,F(1,6)),(1,2,F(1,3)),(2,3,F(1,7)),(3,0,F(2,11))]
        right=marginal(h,4,edges,v) if h==3 else marginal(h,2,[(0,1,F(2,11))],v)
        for a,b in ((left,right),(left,left),(right,bare)):
            for length in range(1,7):
                assert connected_from_spins(w,a,bare,b,length)==through_covariances(w,a,bare,b,length)
                tests+=1
    return tests


def cap_modes(count, edges, v, attachment=0):
    """Symmetric longitudinal transfer, with no integration over a relay column."""
    rows=np.asarray(histories(count))
    intra=np.prod([1+t*rows[:,i]*rows[:,j] for i,j,t in edges],axis=0) if edges else np.ones(len(rows))
    tr=np.sqrt(intra[:,None]*intra[None,:])*np.prod(1+v*rows[:,None,:]*rows[None,:,:],axis=2)
    eig, basis=np.linalg.eigh(tr)
    w=(basis.T @ (rows[:,attachment]*basis[:,-1]))**2
    return [(r/eig[-1],p) for r,p in zip(eig,w) if p>1e-14]


def verify_infinite(v,z,ma,mb):
    theta=(np.arange(2048)+.5)*np.pi/2048
    cen=1+v*v
    d=cen-2*v*np.cos(theta)
    source=lambda modes: sum(p*r*np.sin(theta)/(1+r*r-2*r*np.cos(theta)) for r,p in modes)
    quadrature=2*np.mean(source(ma)*source(mb)/(1-z*((1-v*v)/d)**2))
    c=(1-v*v)*np.sqrt(z)
    rad=lambda a: np.sqrt(a*a-4*v*v)
    xi=rad(cen-c)+rad(cen+c)
    h=(2*cen-xi)/(4*v)
    g=(1-2*cen/xi)/(2*v)
    prod=h*h-c*c*g*g
    def mode(r,s):
        A=(1-r*h)**2-(r*c*g)**2
        B=(1-s*h)**2-(s*c*g)**2
        return r*s/(1-r*s)*(1-c*c*g*(1-r*s*prod)/(v*A*B))
    quartic=sum(p*q*mode(r,s) for r,p in ma for s,q in mb)
    # Build the positive-lag kernel from actual overlaps of two intervals,
    # separately from sine diagonalization and the common quartic.
    N=44
    def entry(n,m):
        return sum(v**(n+m-2*(min(n,j+m)-max(0,j)))-v**(n+m) for j in range(1-m,n))
    kernel=np.array([[entry(n,m) for m in range(1,N+1)] for n in range(1,N+1)])
    n=np.arange(1,N+1)
    a=sum(p*r**n for r,p in ma)
    b=sum(q*s**n for s,q in mb)
    direct=a @ np.linalg.solve(np.eye(N)-z*kernel,b)
    err=max(abs(quadrature-quartic),abs(quartic-direct))
    assert err<1e-11, (quadrature,quartic,direct)
    return err


def embedding_counts(max_length):
    """Anchor and orient the unique path connecting the two degree-three vertices."""
    offsets=((1,0),(-1,0),(0,1),(0,-1))
    def neighbors(x):
        return [(x[0]+a,x[1]+b) for a,b in offsets]
    counts=[0]*(max_length+1)
    directed=[0]*(max_length+1)
    walk=[(0,0)]
    visited=set(walk)
    def visit():
        n=len(walk)-1
        if n:
            a=set(neighbors(walk[0]))-visited
            b=set(neighbors(walk[-1]))-visited
            d=len(a&b)
            available=comb(len(a),2)*comb(len(b),2)-d*(len(a)-1)*(len(b)-1)+comb(d,2)
            counts[n]+=available
            axis=int(walk[1][0]==0)
            if (walk[1][axis]==1 and walk[-1][axis]-walk[-2][axis]==1
                    and all(y[axis]>=x[axis] for x,y in zip(walk,walk[1:]))):
                assert available==9
                directed[n]+=available
        if n<max_length:
            for p in neighbors(walk[-1]):
                if p not in visited:
                    visited.add(p)
                    walk.append(p)
                    visit()
                    walk.pop()
                    visited.remove(p)
    visit()
    assert all(s%2==0 for s in counts)
    series=[1,1]
    for n in range(2,max_length):
        series.append(2*series[-1]+series[-2])
    assert directed[1:]==[18*x for x in series[:max_length]]
    return [s//2 for s in counts[1:]],directed[1:]


def fork_sector(t,v,counts,directed):
    theta=(np.arange(2048)+.5)*np.pi/2048
    k=((1-v*v)/(1+v*v-2*v*np.cos(theta)))**2
    f=np.zeros_like(k)
    for size,mult in ((1,1),(2,-2),(3,1)):
        for r,p in cap_modes(size,[(0,i,t) for i in range(1,size)],v):
            f+=mult*p*r*np.sin(theta)/(1+r*r-2*r*np.cos(theta))
    x=t*t*k
    norm=2*np.mean(f*f)
    first=sum(t*t*number*2*np.mean(f*f*x**i) for i,number in enumerate(counts))
    part=sum(t*t*number*2*np.mean(f*f*x**i) for i,number in enumerate(directed))
    ray=18*t*t*2*np.mean(f*f*(1-x)/(1-2*x-x*x))
    gamma=3*t*t*((1+v)/(1-v))**2
    tail=18*t*t*norm*gamma**len(counts)/(1-gamma)
    assert 0<=part<=ray+1e-16 and ray<=first+tail+1e-16
    return dict(t=t,v=v,first_lengths=float(first),directed_closed=float(ray),
                norm_squared=float(norm),tail_bound_evaluated=float(tail),gamma=gamma)


if __name__=='__main__':
    data={'finite_exact':finite_checks()}
    errors=[]
    for v in (.16,.218,.31):
        a=cap_modes(3,[(0,1,.18),(0,2,.22)],v)
        b=cap_modes(4,[(0,1,.24),(1,2,.12),(2,3,.16),(3,0,.2)],v)
        for z in (.02,.075,.15):
            errors.append(float(verify_infinite(v,z,a,b)))
    data.update(infinite_tests=len(errors),max_abs_error=max(errors))
    counts,directed=embedding_counts(12)
    data.update(embeddings=counts,directed_embeddings=directed,
                fork_sectors=[fork_sector(t,t,counts,directed) for t in (.2,.218,.25)])
    Path(__file__).with_suffix('.json').write_text(json.dumps(data,indent=2)+'\n')
    print(data)
