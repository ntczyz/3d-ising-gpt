"""Check the doubled polygon formula with finite spin seams and a separate bulk transfer."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
import json
import networkx as nx
import sympy as s
from Support141 import pressure, u
from TreeCumul143 import block_log


def stack_check(m, layers, plane_edges):
    """An arbitrary zero-field plane; enumerate spins on each slice before ring gluing."""
    n=1<<layers
    spin=[[1-2*((x>>i)&1) for i in range(layers)] for x in range(n)]
    weights=[prod(q+p*r[i]*r[j] for i,j,p,q in plane_edges) for r in spin]
    norm=sum(weights)
    weights=[F(w,norm) for w in weights]
    def moment(ids): return sum(w*prod(r[i] for i in ids) for w,r in zip(weights,spin))
    pairs=list(combinations(range(layers),2))
    G=s.Matrix(layers,layers,lambda i,j:moment([i,j]))
    b=s.Matrix([moment(p) for p in pairs]); n2=len(pairs)
    ga=s.Matrix(n2,n2,lambda i,j:moment(pairs[i]+pairs[j])-b[i]*b[j])
    def minor(i,j):
        a,b=pairs[i]; c,d=pairs[j]
        return G[a,c]*G[b,d]-G[a,d]*G[b,c]
    W=s.Matrix(n2,n2,minor)
    answer=m*(b.T*ga**(m-1)*b)[0]-(G**(2*m)).trace()/2
    feedback=(ga**m).trace()-(W**m).trace()
    assert all(ga[i,j]>=abs(W[i,j]) for i in range(n2) for j in range(n2))
    assert feedback>=0
    # Plane spin ring transfer, independently expand every seam factor through degree two.
    # The matrix of k-selected seam bonds is weighted by the probability of the next plane.
    kernel=[]
    for k in range(3):
        kernel.append(s.Matrix(n,n,lambda x,y:weights[y]*sum(
            prod(spin[x][i]*spin[y][i] for i in ids) for ids in combinations(range(layers),k))))
    raw=[]
    for mask in range(1<<m):
        mat=s.eye(n)
        for j in range(m): mat*=kernel[2 if mask & (1<<j) else 0]
        raw.append(mat.trace())
    odd=(kernel[1]**m).trace()
    actual=block_log(raw,m)-odd**2/2
    assert odd==(G**m).trace() and actual==answer+feedback
    return dict(cycle=m,plane=plane_edges,spin_log=str(actual),exterior_feedback=str(feedback))


def run():
    results=[]
    for m,n in [(3,3),(4,3),(5,3),(4,4)]:
        e=[(j,j+1,2,5) for j in range(n-1)]
        results.append(stack_check(m,n,e))
        assert results[-1]['exterior_feedback']=='0'
    e=[(0,1,2,5),(1,3,1,3),(3,2,2,5),(2,0,1,3)]
    results.append(stack_check(3,4,e));results.append(stack_check(4,4,e))
    assert all(s.Rational(r['exterior_feedback'])>0 for r in results[-2:])
    v=u.as_expr(); X=(1+v)/(1-v); bulk={}
    for m in [3,4,5,6]:
        cycle=nx.cycle_graph(m);nx.set_edge_attributes(cycle,2,'m')
        formula=-((3*m-3)*s.legendre(2*m-1,X)+m*s.legendre(2*m-3,X))/(2*(4*m-3))
        rational=s.factor(formula)
        assert s.cancel(pressure(cycle).as_expr()-rational)==0
        assert rational.subs(v,-1)==0
        bulk[m]=str(rational)
    paths={}
    for m in [2,3,4,5]:
        path=nx.path_graph(m+1);nx.set_edge_attributes(path,2,'m')
        formula=(s.legendre(2*m-1,X)-s.legendre(2*m-3,X))/(2*(4*m-3))
        rational=s.factor(formula)
        assert s.cancel(pressure(path).as_expr()-rational)==0
        assert rational.subs(v,-1)==0
        paths[m]=str(rational)
    Path(__file__).with_suffix('.json').write_text(json.dumps(dict(finite=results,bulk=bulk,paths=paths),indent=2)+'\n')
    print('6 finite spin transfers, 4 bulk cycle transfers, and 4 bulk open path transfers agree.')


if __name__=='__main__':run()
