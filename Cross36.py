"""Three-row zero-excess double-matching cut, in the row-reflection and colour-even sector."""
from collections import Counter
import sympy as sp
def local(h,inc):
    for out in range(2**h):
        for r in range(2**(h-1)):
            deg=[((inc>>i)&1)+((out>>i)&1)+((r>>i)&1)+(0 if i==0 else ((r>>(i-1))&1)) for i in range(h)]
            if max(deg)<=1:
                yield out,sum(d<<i for i,d in enumerate(deg)),(-1)**(out.bit_count()+r.bit_count())
def transitions(h,pa,pb):
    grouped=Counter()
    for a,m,s in local(h,pa):
        for b,n,t in local(h,pb):
            if m==n:grouped[a,b,m.bit_count()]+=s*t
    return {k:v for k,v in grouped.items() if v}
def orbit(a,b):
    flip=lambda v: ((v&1)<<2)|(v&2)|((v&4)>>2)
    return min((a,b),(b,a),(flip(a),flip(b)),(flip(b),flip(a)))
if __name__=="__main__":
    keys=sorted({orbit(a,b) for a in range(8) for b in range(8) if (a.bit_count()-b.bit_count())%2==0})
    y,E=sp.symbols('y E')
    M=sp.zeros(len(keys))
    for i,(a,b) in enumerate(keys):
        for (u,v,j),c in transitions(3,a,b).items():
            M[i,keys.index(orbit(u,v))]+=c*y**j
    p=M.charpoly(E).as_expr()
    print(keys)
    print(sp.factor(p.subs(E,y**2)))
    print(sp.factor(p))
    # Independently reconstruct the full parity-even 32-state integer witness.
    from pathlib import Path
    keys=[(a,b) for a in range(8) for b in range(8) if (a.bit_count()-b.bit_count())%2==0]
    test=sp.eye(32)
    for i,(a,b) in enumerate(keys):
        for (u,v,_),c in transitions(3,a,b).items():
            test[i,keys.index((u,v))]-=c
    assert test.det(method="domain-ge")==-12
    certificate=12*test.inv()
    assert all(z.q==1 for z in certificate)
    text="namespace CrossInv36\ndef witness : Array (Array Int) := #[\n"+",\n".join(" #["+ ",".join(map(str,certificate[i,:]))+"]" for i in range(32))+"\n]\nend CrossInv36\n"
    assert Path(__file__).with_name("CrossInv36.lean").read_text(encoding="utf-8")==text

