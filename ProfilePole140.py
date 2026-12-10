"""Separate the physical 2x2 tube into seam-profile classes before reducing in u."""
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import comb
from itertools import combinations
from pathlib import Path
import json
import sympy as sy


EDGES = (3, 6, 12, 9)
REPS = (0, 3, 5, 15)
HALF = (0, 1, 1, 2)
ORBITS = {}


def orbit(s):
    if ORBITS:
        return ORBITS[s]
    if s in (0, 15):
        return 3 if s else 0
    return 1 if s in EDGES else 2


def grid(a,b):
    global EDGES,REPS,HALF,ORBITS
    sites=[(x,y) for y in range(b) for x in range(a)]
    ident={s:i for i,s in enumerate(sites)}
    EDGES=tuple((1<<ident[x])|(1<<ident[y]) for x,y in combinations(sites,2)
                if sum(abs(i-j) for i,j in zip(x,y))==1)
    maps=[]
    for swap in range(1+int(a==b)):
        for flipx in range(2):
            for flipy in range(2):
                def transform(p):
                    x,y=p[::-1] if swap else p
                    return (a-1-x if flipx else x,b-1-y if flipy else y)
                maps.append([ident[transform(p)] for p in sites])
    canonical={}
    for mask in range(1<<len(sites)):
        if mask.bit_count()%2==0:
            canonical[mask]=min(sum(1<<pi[i] for i in range(len(sites)) if mask>>i&1)
                                for pi in maps)
    REPS=tuple(sorted(set(canonical.values())))
    ORBITS={s:REPS.index(rep) for s,rep in canonical.items()}
    HALF=tuple(s.bit_count()//2 for s in REPS)
    local.cache_clear()
    moves.cache_clear()


@cache
def local(i):
    ans = Counter()
    for d in range(min(8,len(EDGES))+1):
        for subset in combinations(EDGES, d):
            dest = REPS[i]
            for e in subset:
                dest ^= e
            ans[orbit(dest), d] += 1
    return ans


@cache
def moves(s,budget):
    # s is a sorted tuple of single-replica orbit labels.
    modes = Counter({((), 0): 1})
    for mode in s:
        nxt = Counter()
        for (prev,h), ways in modes.items():
            for (target,cost), mult in local(mode).items():
                if h+cost+sum(HALF[i] for i in prev)+HALF[target]<=budget:
                    nxt[tuple(sorted(prev+(target,))),h+cost] += ways*mult
        modes=nxt
    return [(t, sum(HALF[i] for i in t), d, mult)
            for (t,d),mult in modes.items() if d]


def physical(q, h):
    vacuum=(0,)*q
    layers=[Counter() for _ in range(h+1)]
    # q-state, total variation so far, maximum so far, powers of positive runs
    layers[0][vacuum,0,0,(0,0,0,0)] = 1
    terms=defaultdict(Counter)
    for used in range(h):
        for (state,variation,peak,exps),count in layers[used].items():
            last=sum(HALF[i] for i in state)
            for target,k,cost,mult in moves(state,h-used):
                degree=used+cost
                vnew=variation+abs(last-k)
                if degree>h or k+vnew>h or k>h-degree:
                    continue
                if not k:
                    if degree==h:
                        terms[vnew,peak][exps] += count*mult
                    continue
                if degree==h:
                    continue
                nexps=tuple(e+int(i==k) for i,e in enumerate(exps,1))
                layers[degree][target,vnew,max(peak,k),nexps]+=mult*count
    return terms


def terms_for_grid(h):
    maxq=h//2
    terms=defaultdict(Counter)
    for q in range(1,maxq+1):
        weight=Fraction((-1)**(q-1)*comb(maxq,q),q)
        for key,monomials in physical(q,h).items():
            for powers,n in monomials.items():
                terms[key][powers]+=n*weight
    return terms


def reduce_terms(terms):
    u=sy.Symbol('u')
    result={}
    # Clear the denominator before adding; each insertion uses at least one
    # actual horizontal edge, so every exponent is at most h-1.
    for key,poly in sorted(terms.items()):
        active={p:c for p,c in poly.items() if c}
        if not active:
            continue
        upper=[max(p[i] for p in active) for i in range(4)]
        factors=[sy.Poly(1-u**i,u) for i in range(1,5)]
        one=sy.Poly(1,u)
        den=one
        for fac,n in zip(factors,upper):
            den*=fac**n
        num=sy.Poly(0,u)
        for powers,c in active.items():
            term=sy.Poly(c*u**sum((i+1)*e for i,e in enumerate(powers)),u)
            for i,e in enumerate(powers):
                term*=factors[i]**(upper[i]-e)
            num+=term
        g=num.gcd(den)
        num=num.exquo(g);den=den.exquo(g)
        pole=0
        while not den.eval(-1):
            den=den.exquo(sy.Poly(1+u,u))
            pole+=1
        value=num.eval(-1)/den.eval(-1)
        principal=[]
        shift=sy.Poly(u-1,u)
        nseries=num.compose(shift)
        dseries=den.compose(shift)
        for j in range(pole):
            c=(nseries.nth(j)-sum(dseries.nth(i)*principal[j-i]
                 for i in range(1,j+1)))/dseries.nth(0)
            principal.append(c)
        result[str(key)]=dict(pole=pole,leading=str(value),principal=list(map(str,principal)),
                              monomials=[[str(c),*p] for p,c in sorted(active.items())],
                              rational=str(sy.factor(num.as_expr()/((1+u)**pole*den.as_expr()))))
    return result


def rectangle_weights(h):
    # A connected projected even horizontal multigraph of h edges has
    # span_x+span_y <= h/2. Two second differences count exact spans.
    w=Counter()
    for a in range(1,h//2+2):
        for b in range(1,h//2+3-a):
            for i,di in enumerate((1,-2,1)):
                for j,dj in enumerate((1,-2,1)):
                    if a>i and b>j:
                        w[tuple(sorted((a-i,b-j)))] += di*dj
    return {k:v for k,v in w.items() if v}


def verify(result):
    from Profile139 import direct, jumps
    def compositions(n):
        if n==0:
            yield ()
        for first in range(1,n+1):
            for rest in compositions(n-first):
                yield (first,)+rest
    u=sy.Symbol('u')
    for h in (6,8):
        classes=result['2x2'][str(h)]
        exact={k:sy.series(sy.sympify(v['rational']),u,0,6).removeO().expand()
               for k,v in classes.items()}
        for n in range(1,6):
            rows=Counter()
            for profile in compositions(n):
                if max(profile)<=h//2:
                    key=str((sum(abs(z) for z in jumps(profile)),max(profile)))
                    rows[key]+=direct(2,2,profile,h)
            assert all(rows[k]==p.coeff(u,n) for k,p in exact.items())
            assert not any(v for k,v in rows.items() if k not in exact)
    total=sy.factor(sum(sy.sympify(row['rational']) for row in result['bulk']['6'].values()))
    expected=(2*(4*u**6+161*u**5+887*u**4+1426*u**3+882*u**2+165*u+3)/
              (3*(1-u)**5*(1+u)))
    assert sy.cancel(total-expected)==0
    total8=sy.factor(sum(sy.sympify(row['rational']) for row in result['bulk']['8'].values()))
    assert sy.cancel((1-u**2)**3*total8).subs(u,-1)==17
    print('Independent 2x2 single-copy log check: all 31 ordered compositions for both degrees.'
          ' Known bulk sixth function and eighth cubic normalization agree.')


if __name__=='__main__':
    out={}
    weights={h:rectangle_weights(h) for h in (6,8)}
    bulk={h:defaultdict(Counter) for h in (6,8)}
    boxes=sorted(set(weights[6])|set(weights[8])|{(2,2),(2,3)})
    for a,b in boxes:
        grid(a,b)
        for h in (6,8):
            scale=weights[h].get((a,b),0)
            if not scale and (a,b) not in ((2,2),(2,3)): continue
            terms=terms_for_grid(h)
            if scale:
                for key,pol in terms.items():
                    for powers,c in pol.items():
                        bulk[h][key][powers] += scale*c
            if (a,b) in ((2,2),(2,3)):
                out.setdefault(f"{a}x{b}",{})[str(h)]=reduce_terms(terms)
    out["bulk"]={str(h):reduce_terms(bulk[h]) for h in (6,8)}
    for h,rows in out["bulk"].items():
        print(h,{key:v["principal"] for key,v in rows.items()},flush=True)
    verify(out)
    Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=2)+"\n")
