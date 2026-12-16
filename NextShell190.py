"""Compute [t^(2r+3)] of the free-bond-ball increment.
A pair of arms, a single inward step or two extra mid-plane crossings,
and all shortcut chords of the shortest paths. No temperature fitting.
"""
from collections import defaultdict
from functools import cache
from itertools import combinations
from CheckOrbit190 import save,cubic
from Lens190 import density
from fractions import Fraction as F
import sys

def records(n,R):
    x=(0,)*n;y=(1,)+(0,)*(n-1)
    @cache
    def mates(a):
        return (1-a[0],)+a[1:] if a[0] in (0,1) else None
    @cache
    def shell(a):return min(abs(a[0]),abs(a[0]-1))+sum(map(abs,a[1:]))
    @cache
    def nbr(a):
        return frozenset(a[:i]+(a[i]+k,)+a[i+1:] for i in range(n) for k in (-1,1))
    @cache
    def up(a):return tuple(z for z in nbr(a) if shell(z)>shell(a))
    @cache
    def dn(a):return tuple(z for z in nbr(a) if shell(z)<shell(a))
    @cache
    def canon(a,b):
        # Signed transverse axes can be sorted simultaneously for the two arms.
        cols=sorted(max((c,d),(-c,-d)) for c,d in zip(a[1:],b[1:]))
        return (a[0],)+tuple(c for c,d in cols),(b[0],)+tuple(d for c,d in cols)
    def choices(a,excluded,room):
        yield a,0
        u=mates(a)
        if room and u is not None and u not in excluded:yield u,1
    def leave(a,b,h,fa=0,fb=0):
        for c,j in choices(a,(b,),h and not fa):
            for d,k in choices(b,(a,c),h-j and not fb):
                yield c,d,j,k
    def end(a,b):
        return 0 if a==b else (1 if mates(a)==b else 10)
    def connected(Z,x):
        if x is None:return 0
        return sum(z in nbr(x) for z in Z)
    # B alone makes the exceptional zigzag. For later shells its reflection gives a second copy.
    def extra(a,b,room):
        for c,d,j,k in leave(a,b,room):
            h=j+k
            old=(a,b,c,d)
            for u in up(d):
                for v,l in choices(u,(),room-h):
                    for w in dn(v):
                        if w in old:continue
                        for g,i in choices(w,old,room-h-l):
                            t=h+l+i
                            for s in up(c):
                                if s==u or s==v:continue
                                for z in up(g):
                                    if z==u or z==v:continue
                                    fa=room>t and mates(s) in (u,v)
                                    fb=room>t and mates(z) in (u,v)
                                    yield s,z,t,fa,fb
    G={(x,y,0):[1,0,0,0]}
    J={}
    ans={}
    for r in range(1,R+1):
        P=defaultdict(lambda:[0,0,0,0])
        Q=defaultdict(int)
        one=three=zig=chords=0
        for (a,b,h,fa,fb),mult in J.items():
            for c,d,j,k in leave(a,b,1-h,fa,fb):
                for s in up(c):
                    for z in up(d):
                        ht=h+j+k
                        if ht+end(s,z)==1:zig+=mult
                        if s!=z:Q[(*canon(s,z),ht,False,False)]+=mult
        for (a,b,h),(mult,bill,la,lb) in G.items():
            for c,d,j,k in leave(a,b,3-h):
                ht=h+j+k
                cell=frozenset((a,b,c,d))
                local=sum(mates(u) in cell for u in cell)//2-j-k
                for s in up(c):
                    for z in up(d):
                        charge=0
                        if ht<=1:
                            cross=connected(cell,s)+(connected(cell,z) if s!=z else 0)-2
                            assert local>=0 and cross>=0
                            charge=bill+la*j+lb*k+(local+cross)*mult
                        steps=ht+end(s,z)
                        if steps==1:
                            one+=mult
                            chords+=charge
                        if steps==3:three+=mult
                        if s==z:continue
                        out=P[(*canon(s,z),ht)]
                        out[0]+=mult
                        if ht<=1:
                            out[1]+=charge
                            if not ht:
                                out[2]+=mult*connected(cell,mates(s))
                                out[3]+=mult*connected(cell,mates(z))
            if h<=1:
                for s,z,t,fa,fb in extra(a,b,1-h):
                    if h+t+end(s,z)==1:zig+=mult
                    if s!=z:Q[(*canon(s,z),h+t,fa,fb)]+=2*mult
        ans[r]=[one,three,zig,chords,three+zig-chords]
        print(n,r,ans[r],len(P),len(Q),flush=True)
        G,J=P,Q
        canon.cache_clear()
    for f in [mates,nbr,shell,up,dn,canon]:f.cache_clear()
    return ans

def explicit(n,r):
    x=(0,)*n;y=(1,)+(0,)*(n-1)
    @cache
    def h(a):return min(abs(a[0]),abs(a[0]-1))+sum(map(abs,a[1:]))
    @cache
    def nbr(a):
        return frozenset(a[:i]+(a[i]+k,)+a[i+1:] for i in range(n) for k in (-1,1))
    @cache
    def remain(a):return abs(a[0]-1)+sum(map(abs,a[1:]))
    seen={x}
    counts=[0]*4
    L=2*r+3
    def go(a,k,visited,horizontal):
        if a==y:
            if not visited:return
            if k==L-2:
                counts[0]+=1
                counts[3]+=sum(len(nbr(z)&seen) for z in seen)//2-k
            else:
                assert k==L and horizontal in (1,3)
                counts[1 if horizontal==3 else 2]+=1
            return
        if k+remain(a)>L or (not visited and k+2*r-h(a)>L):return
        for z in nbr(a):
            if z in seen or h(z)>r:continue
            seen.add(z)
            go(z,k+1,visited or h(z)==r,horizontal+(h(z)==h(a)))
            seen.remove(z)
    go(x,0,False,0)
    return counts+[counts[1]+counts[2]-counts[3]]

def test(long=False):
    rows={}
    cases={2:(7,5),3:(8,3),4:(4,2),5:(3,2)} if not long else {2:(15,3),3:(15,2)}
    for n,(R,K) in cases.items():
        z=records(n,R)
        guide=density(n,R)
        for r in range(1,R+1):
            assert z[r][0]==guide[r][2]
            if r<=K:
                direct=explicit(n,r)
                assert direct==z[r],(n,r,z[r],direct)
        assert z[1][-1]==-2*(n-1)
        if n==3:
            assert z[2][-1]==108
        rows[n]=dict(direct=K,series=z)
    save('NextShellLong' if long else 'NextShell',rows)
if __name__=='__main__':test('--long' in sys.argv)
