"""Exact polynomial minor on the isotropic line, after removing c^{|B|}."""
from collections import Counter
from functools import cache
from pathlib import Path
import json

from flint import fmpz_poly as Poly
from ChargeScan144 import DIR, placements


def assemble(data):
    reps=data["representatives"]
    presets={}
    matrix=[]
    total_shift=0
    for r in data["basis_rows"]:
        f=frozenset(tuple(p) for p in r["flip"])
        neg=frozenset(tuple(p) for p in r["negative_sites"])
        if f not in presets:
            presets[f]=placements(reps,tuple((x,y,1) for x,y in f))
        d=sum(1 if ((x,y) in neg)==((x+dx,y+dy) in neg) else -1
              for x,y in f for dx,dy in DIR if (x+dx,y+dy) not in f)
        entries=[]
        for terms in presets[f]:
            e=Counter()
            for b,j in terms:
                sign=(-1)**len(b&neg)
                e[-j]+=sign
                e[d-j]-=(-1)**j*sign
            entries.append({k:v for k,v in e.items() if v})
        offset=5+max(0,-d)
        total_shift+=offset
        matrix.append([Poly([e.get(i-offset,0) for i in range(max(e,default=-offset-1)+offset+1)])
                       for e in entries])
    return matrix,total_shift


def bareiss(mat,with_inverse=False):
    n=len(mat)
    if with_inverse:
        mat=[r+[Poly([int(i==j)]) for j in range(n)] for i,r in enumerate(mat)]
    width=len(mat[0])
    perm=list(range(n))
    previous=Poly([1])
    sign=1
    for k in range(n-1):
        pick=min(((i,j) for i in range(k,n) for j in range(k,n) if mat[i][j]),
                 key=lambda pos:mat[pos[0]][pos[1]].degree())
        i,j=pick
        if i!=k:
            mat[i],mat[k]=mat[k],mat[i]
            sign=-sign
        if j!=k:
            for row in mat:row[j],row[k]=row[k],row[j]
            perm[j],perm[k]=perm[k],perm[j]
            sign=-sign
        pivot=mat[k][k]
        for i in range(k+1,n):
            entry=mat[i][k]
            for j in range(k+1,width):
                a=mat[i][j]*pivot-entry*mat[k][j]
                if a:
                    a,rem=divmod(a,previous)
                    assert not rem
                mat[i][j]=a
        previous=pivot
    d=mat[-1][n-1]
    if not with_inverse:return sign*d
    v=[[Poly([]) for j in range(n)] for i in range(n)]
    for i in reversed(range(n)):
        for j in range(n):
            z=d*mat[i][j+n]-sum((mat[i][k]*v[k][j] for k in range(i+1,n)),Poly([]))
            v[i][j],rem=divmod(z,mat[i][i])
            assert not rem
    left=[None]*n
    for i,j in enumerate(perm):left[j]=v[i]
    g=d
    for r in left:
        for z in r:
            if z:g=g.gcd(z)
    return sign*d,d//g,[[z//g for z in row] for row in left]


def main():
    data=json.loads(Path(__file__).with_name("ChargeScan144.json").read_text())
    a,shift=assemble(data)
    det,den,left=bareiss(a,True)
    print("degree",det.degree(),"shift",shift,flush=True)
    x=Poly([0,1])
    unit,factors=det.factor()
    result=[]
    for f,e in factors:
        shifted=f(x+1)
        signs={1 if c>0 else -1 for c in shifted if c}
        print('factor',f.degree(),e,'signs',sorted(signs),flush=True)
        result.append({"coefficients":list(map(str,f)),"exponent":e,
                       "positive_shift_single_sign":len(signs)==1})
    output={"monomial_row_shift":shift,"determinant_degree":det.degree(),
            "content":str(unit),"factors":result}
    Path(__file__).with_suffix(".json").write_text(json.dumps(output,indent=1)+"\n")
    encoded={"d":list(map(int,den)),"inv":[[list(map(int,p)) for p in row] for row in left],
             "a":[[[[k,int(x)] for k,x in enumerate(p) if x] for p in row] for row in a]}
    Path(__file__).with_name("ChargeScan144IsoInverse.json").write_text(json.dumps(encoded,separators=(",",":"))+"\n")


if __name__=="__main__":
    main()
