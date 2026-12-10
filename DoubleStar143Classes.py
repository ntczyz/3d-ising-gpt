"""Exact symbolic Φ3-primary part of every connected degree-ten transverse class."""
from collections import Counter
from pathlib import Path
import json

import networkx as nx
import sympy as sp
from BondJets141 import group, shapes
from Support141 import pressure


def main():
    groups = group(shapes(10))
    assert len(groups)==85 and sum(map(len,groups))==2248
    u=sp.Symbol("u")
    phi=sp.Poly(u**2+u+1,u,domain=sp.QQ)
    rows=[]
    total=0
    by_axis=Counter()
    for idx,members in enumerate(groups):
        graph=nx.Graph()
        for (a,b),mult in Counter(members[0]).items():
            graph.add_edge(a,b,m=mult)
        val=pressure(graph)
        num,den=(sp.Poly(z,u,domain=sp.QQ) for z in val.as_expr().as_numer_denom())
        order=0
        while den.rem(phi).is_zero:
            den=den.exquo(phi)
            order+=1
        assert not sp.gcd(num,den).degree()
        principal=sp.Integer(0)
        if order:
            mod=phi**order
            w=(num*den.invert(mod)).rem(mod)
            principal=w.as_expr()/mod.as_expr()
        axis=Counter(sum(a[1]==b[1] for a,b in shape) for shape in members)
        row=dict(index=idx,representative=members[0],embeddings=len(members),
                 directions=axis,degree_sequence=sorted(d for _,d in graph.degree()),
                 pole_order=order,primary_part=str(principal))
        rows.append(row)
        total+=len(members)*principal
        for j,m in axis.items():
            by_axis[j]+=m*principal
        if order:
            print(idx,len(members),row["degree_sequence"],order,principal,flush=True)
    result={"degrees":10,"number_of_classes":len(rows),"embeddings":sum(map(len,groups)),
            "counts_by_pole_order":dict(Counter(r["pole_order"] for r in rows)),
            "full_primary_part":str(sp.factor(total)),
            "primary_part_by_axis":{k:str(sp.factor(v)) for k,v in sorted(by_axis.items())},
            "classes":rows}
    assert sp.cancel(total-sp.Rational(32,27)*(u+2)/(u**2+u+1))==0
    Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=2)+"\n")
    print(result["counts_by_pole_order"],result["full_primary_part"],flush=True)


if __name__=="__main__":
    main()
