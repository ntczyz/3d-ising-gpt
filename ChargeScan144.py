"""Physical local balance rows for translation and D4 invariant real Pauli sums."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import random


CROSS=((-1,0),(0,-1),(0,0),(0,1),(1,0))
SQUARE=((0,0),(0,1),(1,0),(1,1))
DIR=((-1,0),(0,-1),(0,1),(1,0))
MOD=101


def oriented(word, swap, sx, sy):
    points=[(sx*(y if swap else x),sy*(x if swap else y),l) for x,y,l in word]
    x0=min(x for x,y,l in points)
    y0=min(y for x,y,l in points)
    return tuple(sorted((x-x0,y-y0,l) for x,y,l in points))


def orbit(word):
    return sorted({oriented(word,w,x,y) for w in (0,1) for x in (-1,1) for y in (-1,1)})


def catalogue():
    words=set()
    flips=set()
    for shape in [CROSS,SQUARE]:
        for labels in product(range(4),repeat=len(shape)):
            if not any(labels) or sum(x&1 for x in labels)%2 or labels.count(3)%2:
                continue
            word=tuple((x,y,l) for (x,y),l in zip(shape,labels) if l)
            words.add(orbit(word)[0])
        for size in range(1,len(shape)+1):
            for chosen in combinations(shape,size):
                flips.add(orbit(tuple((x,y,1) for x,y in chosen))[0])
    return sorted(words,key=lambda w:(len(w),w)),sorted(flips,key=lambda w:(-len(w),w))


def placements(words, flip):
    f=frozenset((x,y) for x,y,_ in flip)
    fx,fy=min(f)
    columns=[]
    for word in words:
        terms=[]
        for orient in orbit(word):
            for ox,oy,_ in orient:
                placed=tuple((x+fx-ox,y+fy-oy,l) for x,y,l in orient)
                b=frozenset((x,y) for x,y,l in placed if l&1)
                c=frozenset((x,y) for x,y,l in placed if l&2)
                toggled=f^c
                if toggled<=b:
                    terms.append((b,len(toggled)))
        columns.append(terms)
    return columns


def sign(mask):
    return 1-2*(mask.bit_count()%2)


def prepare(words, flip):
    f=frozenset((x,y) for x,y,_ in flip)
    cut=[((x,y),(x+dx,y+dy)) for x,y in sorted(f) for dx,dy in DIR if (x+dx,y+dy) not in f]
    columns=placements(words,flip)
    sites=sorted({p for e in cut for p in e}|{p for col in columns for b,_ in col for p in b})
    idx={s:1<<i for i,s in enumerate(sites)}
    cut=[idx[x]+idx[y] for x,y in cut]
    rows=[]
    c=5*pow(4,-1,MOD)%MOD
    s=3*pow(4,-1,MOD)%MOD
    for terms in columns:
        rows.append([(sum(idx[x] for x in b),j,c**(len(b)-j)*s**j%MOD)
                     for b,j in terms])
    return sites,cut,rows


def balance_row(cut,columns,spins):
    d=sum(sign(spins&pair) for pair in cut)
    qd=pow(5*pow(3,-1,MOD)%MOD,d,MOD)
    factors=[1-qd,1+qd]
    return [sum(sign(spins&b)*coeff*factors[j%2] for b,j,coeff in col)%MOD for col in columns]


def independent(row,basis):
    target=row.copy()
    for i in sorted(basis):
        v=target[i]
        if v:
            target=[(r-v*z)%MOD for r,z in zip(target,basis[i])]
    lead=next((i for i,x in enumerate(target) if x),None)
    if lead is None:
        return False
    inv=pow(target[lead],-1,MOD)
    basis[lead]=[(x*inv)%MOD for x in target]
    return True


def inverse(matrix):
    size=len(matrix)
    rows=[r.copy()+[int(i==j) for j in range(size)] for i,r in enumerate(matrix)]
    for i in range(size):
        pivot=next(k for k in range(i,size) if rows[k][i])
        rows[i],rows[pivot]=rows[pivot],rows[i]
        scale=pow(rows[i][i],-1,MOD)
        rows[i]=[x*scale%MOD for x in rows[i]]
        for k in range(size):
            if k!=i and rows[k][i]:
                v=rows[k][i]
                rows[k]=[(x-v*y)%MOD for x,y in zip(rows[k],rows[i])]
    return [row[size:] for row in rows]


def lean_data(result):
    def array(row):return '#['+','.join(map(str,row))+']'
    def mask(points):
        assert all(-2<=x<=5 and -2<=y<=5 for x,y in points)
        return sum(1<<(x+2+8*(y+2)) for x,y in points)
    reps=[sum(l<<(2*(x+3*y)) for x,y,l in word) for word in result['representatives']]
    data=result['basis_rows']
    configs=[f'({mask(r["flip"])},{mask(r["negative_sites"])})' for r in data]
    matrix=[r["row"] for r in data]
    output=['namespace ChargeScan144','def reps : Array Nat := '+array(reps),
            'def configs : Array (Nat × Nat) := '+array(configs)]
    output.append('def unpack (r : Nat) : Array Nat := ((List.range 75).map (fun j => (r >>> (7*j))%128)).toArray')
    for name,mat in [('rows',matrix),('invRows',inverse(matrix))]:
        packed=[sum(z<<(7*i) for i,z in enumerate(row)) for row in mat]
        output.append('def '+name+' : Array (Array Nat) := ('+array(packed)+
                      ' : Array Nat).map unpack')
    output.append('end ChargeScan144')
    Path(__file__).with_name('ChargeScan144Data.lean').write_text('\n\n'.join(output)+'\n',encoding='utf-8')


def main():
    words,flips=catalogue()
    roots=[]
    basis={}
    randomizer=random.Random(144)
    for flip in flips:
        sites,cut,columns=prepare(words,flip)
        previous=len(basis)
        spins=[0]+[1<<k for k in range(len(sites))]
        spins.extend(randomizer.randrange(1<<len(sites)) for _ in range(3*len(words)))
        for config in spins:
            row=balance_row(cut,columns,config)
            if independent(row,basis):
                roots.append({"flip":[(x,y) for x,y,_ in flip],
                              "negative_sites":[s for i,s in enumerate(sites) if config>>(i)&1],
                              "row":row})
        print('flip',len(flip),'rank',previous,'->',len(basis))
    print('catalogue',len(words),'rank',len(basis),'by support',dict(Counter(map(len,words))))
    result={"p":MOD,"labels":["I","X","Z","J=XZ"],"representatives":words,
            "rank":len(basis),"basis_rows":roots}
    Path(__file__).with_suffix(".json").write_text(json.dumps(result,indent=1)+"\n")
    lean_data(result)
    return result


if __name__=="__main__":
    main()
