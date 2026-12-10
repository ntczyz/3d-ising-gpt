"""Exact Q(u) vacuum jets of the compressed star matrix and edge-toggle checks."""
from math import comb
import json
from pathlib import Path

import networkx as nx
from Support141 import K, QQ, u, phase, pressure


def log_star(m, hmax):
    # Number of target masks of weight j at fixed distance d from an i-mask.
    row = [[] for _ in range(m+1)]
    for i in range(m+1):
        for j in range(m+1):
            for common in range(max(0, i+j-m), min(i,j)+1):
                d = i+j-2*common
                multiplicity = comb(i,common)*comb(m-i,j-common)
                if d:
                    row[i].append((j,d,multiplicity))
    eig = [K.one]
    logs = [K.zero]
    f = [[K.one] + [K.zero for _ in range(m)]]
    for n in range(1,hmax+1):
        rhs = [sum((mult*f[n-d][j] for j,d,mult in row[i] if d<=n),K.zero)
               for i in range(m+1)]
        eig.append(rhs[0])
        fn = [K.zero]
        for i in range(1,m+1):
            w = u**((i+1)//2)
            feedback = sum((eig[k]*f[n-k][i] for k in range(1,n+1)),K.zero)
            fn.append((w*rhs[i]-feedback)/(1-w))
        f.append(fn)
        logs.append(eig[n]-sum((eig[k]*(n-k)*logs[n-k] for k in range(1,n)),
                               K.zero)/n)
    return logs


def compare_multiplicities(n):
    result = K.zero
    # Every bridge is crossed evenly in an Eulerian horizontal projection.
    for i in range(2,n-3,2):
        for j in range(2,n-i-1,2):
            k=n-i-j
            if k<2:
                continue
            graph = nx.Graph()
            for leaf,multiplicity in enumerate((i,j,k),1):
                graph.add_edge(0,leaf,m=multiplicity)
            result += pressure(graph)
    return result


if __name__ == "__main__":
    jets = [log_star(m,24) for m in range(4)]
    rows = []
    for h in range(2,25,2):
        full = 4*(jets[3][h]-3*jets[2][h]+3*jets[1][h]-jets[0][h])
        if h <= 10:
            assert full == 4*compare_multiplicities(h)
        p,c = phase(full)
        regularized=full*(1+u)**p
        leading = regularized.numer(-1)/regularized.denom(-1) if p else QQ(0)
        rows.append({"h":h,"pole":p,"alternating_constant":str(c),"highest_pole_coefficient":str(leading),
                     "coefficient":str(full)})
        if h in (6,8):
            assert p==1 and c=={6:QQ(1,2),8:QQ(3,8)}[h]
        if h % 6 == 0:
            j=h//6
            binomial=QQ(1)
            for i in range(j):
                binomial *= (QQ(1,2)-i)/(i+1)
            assert p==2*j-1 and leading==QQ(4)**(1-j)*binomial
        print(h,p,c,leading)
    Path(__file__).with_suffix(".json").write_text(json.dumps(rows,indent=2)+"\n")
