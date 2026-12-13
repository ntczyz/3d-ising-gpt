"""Turn shell gains into corrections to h at the order of two extra pairs.
Only the final comparison uses the older independent pressure-based coefficients.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
from Shell182 import calc
base=Path(__file__).resolve().parent
def read(n):return json.loads((base/n).read_text())
def power(a,n,d):
    y=[1]+[0]*d
    for _ in range(n):
        y=[sum(a[j]*y[i-j] for j in range(i+1)) for i in range(d+1)]
    return y
def finite_h(D,n):
    # In this range (through t^22), W^{-1}(u)=u+O(u^3) with u=O(t^8).
    # [q^n](1-q)^16 / D^16.
    den=power(D,16,n)
    a=[]
    for i in range(n+1):
        a.append((-1)**i*comb(16,i)-sum(den[j]*a[i-j] for j in range(1,i+1)))
    return a[n]
def main():
    rows=read('Shell182.json')
    D=read('Check182.json')['D']
    rows['6']=calc(6,1)
    rows['7']=calc(7,0)
    print('Closure from outer layers', rows['6'],rows['7'],flush=True)
    result=[]
    for m in range(2,6):
        n,a,b=rows[str(m)]
        n1,a1=rows[str(m+1)][:2]
        n2=rows[str(m+2)][0]
        log1=a+n1
        log2=F(b+a1+n2)-(F(n*n,2) if m==2 else 0)
        delta=16*(log2-16*log1+72*n)+(128*n*n if m==2 else 0)
        assert delta.denominator==1
        raw=finite_h(D[str(m-1)],m+2)
        corrected=raw-int(delta)
        result.append(dict(m=m,R=m-1,degree=8+2*(m+2),L0=n,L1=log1,L2=str(log2),
                      finite=raw,delta=int(delta),corrected=corrected))
    old={v['degree']:v['h'] for v in read('Signed179.json')['rows']}
    for v in result:
        assert old[v['degree']]==v['corrected']
        print(v)
    (base/'Feedback182.json').write_text(json.dumps(dict(shells=rows,feedback=result),indent=2)+'\n')
if __name__=='__main__':main()
