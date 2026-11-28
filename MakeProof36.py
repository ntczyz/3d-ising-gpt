from pathlib import Path
from Family36 import families36
from LocalFeedback35 import build
from collections import Counter
import json
import sympy as sp

def make():
    out=Path(__file__).with_name("ProofTable36.dat").open("w",encoding="ascii",newline="\n")
    for idx,(c,d,a,b) in enumerate(families36()):
        T,t,states=build(a,b,True)
        if idx: out.write("\n\n")
        out.write(f"{c} {d} {t}")
        blocks={}
        for st,row in zip(states,T):
            def height(col):return col[0][1]+sum(2*u-cut.bit_count() for cut,u,delta in col[1:])
            # block code is 0..15 for an active cut, 16 for an unfinished stub.
            inactive=any(cut for col in st for cut,used,delta in col[1:])
            k=16 if inactive else st[0][0][0]+4*st[1][0][0]
            out.write("\n"+" ".join([str(height(st[0])+height(st[1])),str(k),str(blocks.setdefault(tuple((col[0][1],col[1:]) for col in st),len(blocks)))]+
                [str(((j*3+h)*256+abs(v))*2+int(v<0)) for j,h,v in row]))
            assert all(abs(v)<256 for _,_,v in row)
    out.close()
    rows=json.loads(Path(__file__).with_name("Family36Coefficients.json").read_text())["rows"]
    csv=["width,"+",".join(f"band_{2*j}" for j in range(11))]
    for w,row in enumerate(rows[:11]):
        padded=(row+[0]*(w+1))[:w+1]
        csv.append(",".join([str(w)]+list(map(str,padded))+[""]*(10-w)))
    Path(__file__).with_name("Width1to10-36.csv").write_text("\n".join(csv)+"\n",encoding="utf8")
    x,z=sp.symbols("x z")
    D=1-(1+2*x)*z-(x+2*x**2)*z**2+x**3*z**3
    Q=sp.Poly(D**3*(1-x*z),z)
    def residual(n):
        r=Counter()
        for (i,),p in Q.terms():
            if i<=n:
                for (j,),v in sp.Poly(p,x).terms():
                    for k,c in enumerate(rows[n-i]):r[j+k]+=int(v)*c
        return [r[j] for j in range(max((j for j,v in r.items() if v),default=-1)+1)]
    pol=[residual(i) for i in range(len(rows))]
    assert all(not p for p in pol[11:])
    N=sum(sum(v*x**j for j,v in enumerate(p))*z**i for i,p in enumerate(pol[:11]))
    assert sp.cancel(N.subs(z,1/x)+64*(x+1)**2/x**3)==0
    assert sp.gcd(N,Q.as_expr())==1
    lines=['namespace Numerator36','def numerator : Array (Array Int) := #[']
    lines.append(',\n'.join(' #['+','.join(map(str,p))+']' for p in pol[:11]))
    lines+= [']','end Numerator36']
    Path(__file__).with_name("Numerator36.lean").write_text('\n'.join(lines)+'\n',encoding='utf8')
    print('N gcd Q = 1; residue on z=1/x:',sp.factor(N.subs(z,1/x)))
if __name__=="__main__": make()


