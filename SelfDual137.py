"""Exact finite-square-plane contact coefficient at tanh(K)=sqrt(2)-1."""
from pathlib import Path
import json
from sympy import QQ, sqrt

field = QQ.algebraic_field(sqrt(2))
t = field.from_sympy(sqrt(2)-1)


def walsh(values):
    values = list(values)
    step = 1
    while step < len(values):
        for start in range(0,len(values),2*step):
            for i in range(start,start+step):
                a,b = values[i],values[i+step]
                values[i],values[i+step] = a+b,a-b
        step *= 2
    return values


def contact(width,height):
    n = width*height
    edges = [(i,i+1) for i in range(n) if (i+1)%width]
    edges += [(i,i+width) for i in range(n-width)]
    powers = [t**j for j in range(len(edges)+1)]
    weights = [powers[sum(((s>>a)^(s>>b))&1 for a,b in edges)] for s in range(1<<n)]
    moments = walsh(weights)
    z = moments[0]
    def obs(k):
        return walsh([m if i.bit_count()==k else field.zero for i,m in enumerate(moments)])
    A,B = obs(2),obs(4)
    a = sum(w*x for w,x in zip(weights,A))
    Y = [z*z*y-a*x for x,y in zip(A,B)]
    def variance_numerator(v):
        return z*sum(w*x*x for w,x in zip(weights,v))-sum(w*x for w,x in zip(weights,v))**2
    h = (2*variance_numerator(Y)-variance_numerator(A)**2)/(2*z**8)
    return field.to_sympy(h)


if __name__ == "__main__":
    out = {}
    for w,h in [(2,2),(3,2),(3,3)]:
        v = contact(w,h)
        assert (v==0) == (w==2 and h==2)
        out[f"{w}x{h}"] = {"exact":str(v),"value":str(v.evalf(15))}
        print(w,h,v,v.evalf(12))
    Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
