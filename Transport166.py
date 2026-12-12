"""Shifted x/y cube axes on even-by-even tube tori. Integer coefficient checks."""
from collections import defaultdict
from itertools import product
import json
from pathlib import Path
from random import Random
from Gate165 import cube, parity, add, mul

W, B = cube(1), cube(-1)


def reflected(z,d):
    for a,b in [(d,2+d),(7-d,5-d)]:
        if ((z>>a)^(z>>b))&1:
            z ^= (1<<a)|(1<<b)
    return z


def local():
    out = []
    for d in range(2):
        lo,hi = 5<<d,160>>d
        corner = (3,0)[d]
        active = zero = 0
        for z in range(256):
            r = reflected(z,d)
            assert W[r]==W[z]
            sign = (-1)**(((z>>corner)^(z>>(7-corner)))&1)
            assert B[r]==tuple(sign*a for a in B[z])
            if (z&lo).bit_count()==(z&hi).bit_count()==1:
                assert r==z^lo^hi
                assert W[z]==W[z^lo^hi] and W[z^lo]==W[z^hi]
                active += int(z.bit_count()%2==0)
            if z==r and sign<0 and z.bit_count()%2==0:
                assert not any(B[z])
                zero += 1
        out.append(dict(d=d,balanced=active,zero=zero))
    x = (0,0,1)
    def prodpoly(*args):
        p = (1,)
        for a in args:
            p = mul(p,a)
        return p
    u,v = (1,0,-1),(1,0,1)
    assert add(W[0],W[165],-1)==prodpoly(u,u,u,v,v,(1,0,0))
    det = add(mul(W[0],W[165]),mul(W[5],W[160]),-1)
    assert det==prodpoly(x,u,u,u,u,v,v,(1,0,3),(1,0,3),(1,0,0,0,0,0,0))
    assert add(W[195],W[198],-1)==prodpoly(x,u,u,u,u,(1,0,0))
    assert W[198]==W[165]
    corners = [3,6,12,9]
    rev = lambda z: sum((1<<(7-i)) for i in range(4) if z>>i&1)
    for i,j in product(corners,repeat=2):
        assert W[i|rev(j)]==W[195 if i==j else 198]
    return out


def kernel(graph):
    piv = {}
    cycles = []
    for j,(a,b) in enumerate(graph):
        r = (1<<a)^(1<<b)
        x = 1<<j
        while r:
            i = r.bit_length()
            if i not in piv:
                piv[i] = (r,x)
                break
            s,y = piv[i]
            r ^= s
            x ^= y
        if not r:
            cycles.append(x)
    return cycles


def dim_components(graph):
    comps = [{v} for v in sorted({v for pair in graph for v in pair})]
    for a,b in graph:
        A = next(c for c in comps if a in c)
        B0 = next(c for c in comps if b in c)
        if A != B0:
            comps.remove(B0)
            A.update(B0)
    return sorted(map(len,comps))


def geometry(m,n,p):
    assert m%2==n%2==0 and p>=2
    gates = []
    all_wires = defaultdict(list)
    for axis,i,j,k in product(range(2),range(m),range(n),range(p)):
        gate = []
        for side in range(2):
            ring = []
            for b,h in [(0,0),(1,0),(1,1),(0,1)]:
                wire = ((2*i+side,2*j+b,2*k+h) if not axis else
                        ((2*i+1+b)%(2*m),(2*j+1+side)%(2*n),(2*k+1+h)%(2*p)))
                ring.append(wire)
                all_wires[wire].append(2*len(gates)+side)
            gate += ring if not side else list(reversed(ring))
        gates.append(gate)
    assert all(len(z)==2 for z in all_wires.values())
    def tube(w):
        x,y,_ = w
        return ((x-1)//2%m,y//2)
    def selected(w):
        return sum(w)%2==sum(tube(w))%2
    follow = defaultdict(list)
    for w,(a,b) in all_wires.items():
        if selected(w):
            follow[a].append((w,b))
            follow[b].append((w,a))
    assert len(follow)==2*len(gates) and all(len(g)==2 for g in follow.values())
    tracks,labels = [],{}
    for start in sorted(follow):
        if start in labels:
            continue
        track = []
        t = start
        prev = None
        while t not in labels:
            labels[t] = len(tracks)
            w,v = next(e for e in follow[t] if e[0]!=prev)
            track.append((t,w))
            t,prev = v,w
        assert t==start and len(track)==(4*p if p%2 else 2*p)
        assert len({tube(w) for _,w in track})==1
        tracks.append(track)
    lifted = [(labels[2*g],labels[2*g+1]) for g in range(len(gates))]
    diag = []
    for gate in gates:
        s = sum(selected(w)<<i for i,w in enumerate(gate))
        assert s in [165,90]
        diag.append(0 if s==165 else 1)
    return gates,tracks,lifted,diag,all_wires


def verify(m,n,p):
    gates,tracks,edges,diag,wires = geometry(m,n,p)
    comp = dim_components(edges)
    assert comp==[m*n]*(1 if p%2 else 2)
    basis = kernel(edges)
    r = len(basis)
    assert r==len(gates)-(m*n-1)*len(comp)
    checker = {w:sum(w)%2 for w in wires}
    rng = Random(4873)
    cases = list(range(1<<r)) if r<=12 else [0]+[1<<i for i in range(r)]+[rng.getrandbits(r) for _ in range(256)]
    def mask(w,gate):
        return sum(w[t]<<i for i,t in enumerate(gate))
    trials = 0
    for bits in cases:
        q = 0
        for i,b in enumerate(basis):
            if bits>>i&1:
                q ^= b
        z = checker.copy()
        for track in tracks:
            y = 0
            for face,w in track:
                y ^= (q>>(face//2))&1
                z[w] ^= y
            assert y==0
        for g,gate in enumerate(gates):
            a = mask(z,gate)
            assert a.bit_count()%2==0 and parity(a)==((q>>g)&1)
            if not parity(a):
                assert not any(B[a])
                trials += 1
    # Arbitrary complementary wires subject to the two face parities agreeing.
    free = list(wires)
    for track in tracks:
        for _,w in track:
            free.remove(w)
    fbas = kernel([(wires[w][0]//2,wires[w][1]//2) for w in free])
    for j in range(40):
        z = {w:w[2]%2 for tr in tracks for _,w in tr}
        u = 0
        for v in fbas:
            if rng.randrange(2):
                u ^= v
        z.update({w:(u>>i)&1 for i,w in enumerate(free)})
        for g,gate in enumerate(gates):
            a = mask(z,gate)
            d = diag[g]
            assert a.bit_count()%2==0
            lo,hi = 5<<d,160>>d
            assert W[a]==W[a^lo^hi] and W[a^lo]==W[a^hi]
    potts = 0
    if p%2:
        for i in range(40):
            colors = [rng.randrange(4) for _ in tracks]
            tu = {((w[0]-1)//2%m,w[1]//2):j for j,tr in enumerate(tracks) for _,w in tr}
            selected = {w for tr in tracks for _,w in tr}
            vals = {w:(w[2]%2)^((colors[tu[((w[0]-1)//2%m,w[1]//2)]]>>int(w in selected))&1)
                    for w in wires}
            for gate,(a,b) in zip(gates,edges):
                assert W[mask(vals,gate)]==W[195 if colors[a]==colors[b] else 198]
                potts += 1
    return dict(m=m,n=n,p=p,cubes=len(gates),tracks=len(tracks),components=comp,potts=potts,
                full_rank_bits=len(gates)-m*n+1,triangular_rank_bits=r,
                histories=len(cases),zero_certificates=trials,complement_free_bits=len(fbas))


if __name__=="__main__":
    out = dict(local=local(),tori=[verify(*a) for a in
        [(2,2,2),(2,2,3),(2,2,4),(2,4,3),(4,4,4),(4,4,5)]])
    Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
    print(out)
