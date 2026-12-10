"""True finite stack transfer versus the three fourth-interplane-activity groups."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path
import json
import sympy as sy

def plane(n,edges):
    out=[]
    for s in range(1<<n):
        w=1
        for i,j,p,q in edges:w*=q+(1-2*(((s>>i)^(s>>j))&1))*p
        out.append(w)
    return out

def qlog(n,H,W):
    m=1<<n;binp=[]
    for d in range(n+1):
        binp.append([sum((-1)**j*comb(d,j)*comb(n-d,k-j)
                       for j in range(k+1) if j<=d and k-j<=n-d) for k in range(5)])
    tab=[[w,0,0,0,0] for w in W]
    for _ in range(H-1):
        nxt=[[0]*5 for _ in W]
        for x in range(m):
            for y in range(m):
                p=binp[(x^y).bit_count()]
                for j in range(5):
                    nxt[y][j]+=W[y]*sum(tab[x][k]*p[j-k] for k in range(j+1))
        tab=nxt
    Z=[sum(row[j] for row in tab) for j in range(5)]
    assert Z[1]==Z[3]==0 and Z[0]==sum(W)**H
    return F(Z[4],Z[0])-F(Z[2],Z[0])**2/2

def parts(n,W):
    p=list(combinations(range(n),2));s0=sum(W)
    def g(iset):
        mask=0
        for i in iset:mask^=1<<i
        return F(sum(w*(-1)**((mask&s).bit_count()) for s,w in enumerate(W)),s0)
    C={A:g(A) for A in p}
    same=0
    for a,b,c,d in combinations(range(n),4):
        same+=g((a,b,c,d))**2-sum((C[x]*C[y])**2 for x,y in
             [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))])
    adjacent=sum(C[x]*C[y]*(g(x+y)-C[x]*C[y]) for x in p for y in p)
    repeat=-sum(a**4 for a in C.values())/2
    repeat-=sum(C[x]**2*C[y]**2 for x,y in combinations(p,2) if set(x)&set(y))
    return same,adjacent,repeat

def run():
    configs=[('2x2',4,[(0,1,1,3),(2,3,1,3),(0,2,2,5),(1,3,2,5)]),
             ('2x3',6,[(0,1,1,3),(1,2,1,3),(3,4,1,3),(4,5,1,3),
                       (0,3,2,5),(1,4,2,5),(2,5,2,5)])]
    result={}
    for name,n,edges in configs:
        W=plane(n,edges);same,adj,rep=parts(n,W);rows=[]
        for H in [2,3,4,5]:
            raw=qlog(n,H,W); via=(H-1)*(same+rep)+(H-2)*adj
            assert raw==via
            rows.append({'layers':H,'true_log4':str(raw)})
        result[name]={'same':str(same),'adjacent':str(adj),'repetitions':str(rep),'stacks':rows}
    u,z=sy.symbols('u z')
    G1=4*u**3*(1+u+u**2)**2/((1-u)**7*(1+u)**3)
    G2=4*u**4*(1+u**2)**2/((1-u)**3*(1-u**2)**3*(1-u**3))
    result['line_errors']={}
    for name,r in [('same',2*G1),('adjacent',2*G1+4*G2),('both',4*(G1+G2))]:
        result['line_errors'][name]={'rational':str(sy.factor(r)),
                'at_z=1+u':str(sy.series(r.subs(u,z-1),z,0,1))}
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf-8')
    print('8 finite true-spin stack checks passed')
    print(result['line_errors'])
if __name__=='__main__':run()
