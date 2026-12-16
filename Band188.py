"""Round 188. Local four-spin band through relative order t^2.
No c_0 or c_n inputs. Pure integer arithmetic unless self-checking.
Python 3.10+. Prints diagnostic JSON to standard output.
"""
import json
from collections import Counter
from itertools import combinations

def submasks(s):
    f = s
    while True:
        yield f
        if not f: break
        f = (f-1)&s

def plane(radius, height=None):
    nodes = {}
    if height is not None:
        pts = [(x,y) for x in range(radius) for y in range(height)]
        start = ((radius-2)//2, (height-1)//2)
    else:
        pts = [(x,y) for x in range(-radius, radius+2)
               for y in range(-radius, radius+1)
               if min(abs(x),abs(x-1))+abs(y)<=radius]
        start = (0,0)
    for a in pts: nodes[a] = 1<<len(nodes)
    edges = [nodes[x,y]^nodes[b] for x,y in nodes
             for b in ((x+1,y),(x,y+1)) if b in nodes]
    return nodes[start]^nodes[start[0]+1,start[1]], edges

def inverse(seed, edges):
    # u_j here = 16*[t^j]U. The constant-order Walsh mask of eta is 1.
    u = [Counter() for _ in range(3)]
    def go(turn, s, f, shift, corr):
        if turn==2:
            assert 0<=shift<=2
            weight = (-2)**shift
            u[shift][s] += weight
            if shift==0:
                u[2][s] += corr*weight
            return
        for g in submasks(s):
            ff=f^g
            delta=[e for e in edges if (e&ff).bit_count()==1]
            base=shift-s.bit_count()
            for k in range(len(delta)+1):
                r=base+k
                if turn and r>2: break
                c=corr+s.bit_count()-2*g.bit_count()+2*len(delta)-k
                for chosen in combinations(delta,k):
                    z=s
                    for edge in chosen: z ^= edge
                    if not turn and r-z.bit_count()>2: continue
                    go(turn+1,z,ff,r,c)
    go(0,seed,0,4,0)
    for row in u:
        assert all(x%16==0 for x in row.values())
    return [Counter({s:w//16 for s,w in row.items() if w}) for row in u]

def dot(a,b):
    return sum(v*b.get(s,0) for s,v in a.items())

def add(*vs):
    w=Counter()
    for v in vs: w.update(v)
    return w

def count(seed, edges):
    u=inverse(seed,edges)
    def proj(v,h=4):
        return Counter({s:a for s,a in v.items() if s.bit_count()==h})
    def J(v,h=4):
        r=Counter()
        for s,a in v.items():
            for e in edges:
                b=s^e
                if b.bit_count()==h:r[b]+=a
        return r
    def A(v):
        r=Counter()
        for s,a in v.items():
            for e,f in combinations(edges,2):
                b=s^e^f
                if b.bit_count()==4:r[b]+=a
        return r
    # F=I+tH+t^2 B, d=F U4+(t J4H+t^2 A4H)U_H
    v=proj(u[0])
    g=J(v); l=J(v,2)
    B=dot(v,A(v))-dot(l,l)
    C=dot(g,g)
    p=proj(u[1]); z=J(proj(u[0],6))
    d1=add(p,g,z)
    d02=[dot(v,proj(u[2])),dot(g,p),B,
         dot(v,J(proj(u[1],6))),dot(v,A(proj(u[0],6)))]
    # Q_{2,1}(n)=d.d' corrections + (n+3)*(2<d1,Hv>+<v,Bv>) + binom(n+3,2)*||Hv||².
    X=dot(d1,d1)+2*sum(d02)
    Y=2*dot(d1,g)+B
    Z=C
    return dict(mask_counts=[Counter(s.bit_count() for s in row) for row in u],
          leading=dot(v,v),leading6=dot(proj(u[0],6),proj(u[0],6)),
          dot_A=dot(v,A(v)),dot_L=dot(l,l), dot_B=B, dot_H2=C,
          dot_g_d1=dot(g,d1),dot_d1=dot(d1,d1),dot_v_d2=d02,
          raw_coefficients=[X,Y,Z], Q_at_zero=X+3*Y+3*Z, delta_Q_at_zero=Y+3*Z)

def two_band(seed, edges):
    # H_2=J22, B_2=A22 - J20 J02
    def J(src,h):
        z=Counter()
        for v,c in src.items():
            for e in edges:
                if (v^e).bit_count()==h:z[v^e]+=c
        return z
    def B(src):
        z=Counter()
        for v,c in src.items():
            for e,f in combinations(edges,2):
                if (v^e^f).bit_count()==2:z[v^e^f]+=c
        z.subtract(J(J(src,0),2))
        return z
    x=Counter({seed:1})
    g=J(x,2)
    h=J(g,2)
    M=dot(h,h)
    tail=dot(h,B(x))
    middle=dot(g,B(g))
    N=4*(2*tail+middle)-2*M
    return dict(M=M,tail=tail,middle=middle,N=N)

def primitive(seed, edges):
    a=count(seed,edges)
    b=two_band(seed,edges)
    return [b['M'],b['tail'],b['middle'],b['N'],a['dot_A'],a['dot_L'],
            a['dot_H2'],a['dot_g_d1'],a['dot_d1'],*a['dot_v_d2'],*a['raw_coefficients']]

def all_shapes():
    core=[(0,0),(1,0),(-1,0),(2,0),(0,1),(0,-1),(1,1),(1,-1)]
    outer=[(-2,0),(3,0),(0,2),(0,-2),(1,2),(1,-2),(-1,1),(-1,-1),(2,1),(2,-1)]
    def compute(mask):
        nodes={v:1<<i for i,v in enumerate(core+outer)
               if i<len(core) or ((mask>>(i-len(core)))&1)}
        edges=[nodes[x,y]^nodes[b] for x,y in nodes
               for b in ((x+1,y),(x,y+1)) if b in nodes]
        return primitive(nodes[0,0]^nodes[1,0],edges)
    base=compute(0)
    one=[compute(1<<i) for i in range(10)]
    assert all(v==one[0] for v in one[:6]) and all(v==one[6] for v in one[6:])
    single=[v-w for v,w in zip(one[0],base)]
    double=[v-w for v,w in zip(one[6],base)]
    profiles=set()
    for mask in range(1<<10):
        r=(mask&63).bit_count()
        k=(mask>>6).bit_count()
        actual=compute(mask)
        expected=[a+r*b+k*c for a,b,c in zip(base,single,double)]
        assert actual==expected,(mask,actual,expected)
        M,_,_,N=actual[:4]
        X,Y,Z=actual[-3:]
        assert (X,Y,Z)==(584,120+N-6*M,14*M-952-N)
        assert X+3*Y+3*Z==24*M-1912
        profiles.add(tuple(actual))
    assert len(profiles)==35
    return dict(columns=["M","tail","middle","N","dot_A","dot_L","dot_H2","dot_g_d1","dot_d1",
                 "part1","part2","part3","part4","part5","X","Y","Z"],
                base=base,single=single,double=double,
                outer_coordinates=outer,one_site_tables=one,sets_checked=1<<10,
                distinct_profiles=len(profiles))

if __name__=='__main__':
    bulk=count(*plane(2))
    assert bulk==count(*plane(3))
    assert primitive(*plane(2))==primitive(*plane(3))
    print(json.dumps(dict(bulk=bulk,tube4x3=count(*plane(4,3)),
                          bulk_two=two_band(*plane(2)),profiles=all_shapes()),indent=2))

