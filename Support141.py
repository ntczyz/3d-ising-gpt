"""Connected transverse bond multisets of degree eight, and their individual logarithmic coefficients."""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from pathlib import Path
import json
import networkx as nx
from sympy.polys.fields import field
from sympy import QQ


def rooted():
    dirs=((0,1),(1,0),(0,-1),(-1,0))
    supports=set()
    def walk(x,y,trail):
        if len(trail)==8:
            if x==0 and y==0:
                dx=min(a for e in trail for a,b in e)
                dy=min(b for e in trail for a,b in e)
                supports.add(tuple(sorted(tuple(sorted((a-dx,b-dy) for a,b in e)) for e in trail)))
            return
        for a,b in dirs:
            if abs(x+a)+abs(y+b)<=7-len(trail):
                walk(x+a,y+b,trail+[((x,y),(x+a,y+b))])
    walk(0,0,[])
    return supports


def classify():
    groups=defaultdict(list)
    for shape in sorted(rooted()):
        g=nx.Graph()
        for (a,b),m in Counter(shape).items():
            g.add_edge(a,b,m=m)
        signature=(g.number_of_edges(),tuple(sorted(dict(g.degree()).values())),tuple(sorted(Counter(shape).values())))
        row=next((r for r in groups[signature] if nx.is_isomorphic(g,r[0],edge_match=lambda x,y:x['m']==y['m'])),None)
        if row is None:
            row=(g,Counter())
            groups[signature].append(row)
        row[1][sum(a[0]!=b[0] for a,b in shape)]+=1
    return [row for key in sorted(groups) for row in groups[key]]


K,u=field('u',QQ)
def pressure(g):
    sites={v:i for i,v in enumerate(g.nodes())}
    edges=[((1<<sites[a])|(1<<sites[b]),w['m']) for a,b,w in g.edges(data=True)]
    m=tuple(w for _,w in edges)
    subs=list(product(*[range(d+1) for d in m]))
    steps=[p for p in product((0,1),repeat=len(m)) if any(p)]
    zero=(0,)*len(m)
    v={zero:K.one}
    eig={zero:K.one}
    logs={}
    for p in subs[1:]:
        def prev(s):return tuple(a-b for a,b in zip(p,s))
        def fits(s):return all(a>=b for a,b in zip(p,s))
        rhs=sum((v[prev(s)] for s in steps if fits(s)),K.zero)
        idx=0
        for (edge,_),n in zip(edges,p):
            if n%2:idx^=edge
        old=[s for s in eig if s!=zero and s!=p and fits(s)]
        if idx:
            w=u**(idx.bit_count()//2)
            v[p]=(w*rhs-sum((eig[s]*v[prev(s)] for s in old),K.zero))/(1-w)
        else:
            v[p]=K.zero
            eig[p]=rhs
            logs[p]=rhs-sum((eig[s]*(sum(p)-sum(s))*logs[prev(s)] for s in old),K.zero)/sum(p)
    return logs[m]


def phase(f):
    d=f.denom
    n=f.numer
    z=u.numer+1
    h=0
    while not d(-1):
        d=d.exquo(z)
        h+=1
    leading=[]
    for _ in range(h):
        c=n(-1)/d(-1)
        leading.append(c)
        n=(n-c*d).exquo(z)
    # coeff(u^j)(1+u)^(-k) = (-1)^j binom(j+k-1,k-1), whose polynomial constant is 1.
    return h, sum(leading,QQ(0))


if __name__=='__main__':
    groups=classify()
    print('embedded, abstract',sum(sum(w.values()) for _,w in groups),len(groups),flush=True)
    results=[]
    totals=Counter()
    for g,w in groups:
        h,c=phase(pressure(g))
        results.append(dict(edges=[[list(a),list(b),k['m']] for a,b,k in g.edges(data=True)],
                            embeddings=dict(w),pole_order=h,alternating_constant=str(c)))
        for i,n in w.items():totals[i]+=n*c
    print('by horizontal degree',dict(sorted((i,str(n)) for i,n in totals.items())),flush=True)
    assert [totals[i] for i in (0,2,4,6,8)]==[0,QQ(1,8),QQ(-1,4),QQ(1,8),0]
    Path(__file__).with_suffix('.json').write_text(json.dumps(results,indent=2)+'\n')
