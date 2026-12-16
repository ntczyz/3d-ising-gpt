"""Build a finite algebraic certificate from the frozen high-field data."""
from pathlib import Path
from math import comb
from fractions import Fraction as F
from hashlib import sha256
import json,sys

here=Path(__file__).resolve().parent
root=here.parent
def build():
    older=[root/'Field192.json',root/'Eight192.json']
    signed=[row['bond'] for row in json.loads(older[0].read_bytes())['cubic']]
    signed+=[json.loads(older[1].read_bytes())['bond8']]
    basis=[None]
    for k,line in enumerate(signed,1):
        v=[0]*(3*k+1)
        for j,b in enumerate(line):
            assert j<=3*k and type(b)==int
            v[3*k-j]=-b
        basis.append(v)
    data=dict(sources={p.name:sha256(p.read_bytes()).hexdigest() for p in older})
    data['input']=basis[1:]
    out=['import Kernel196','import Mathlib.Data.Real.Basic','import Mathlib.Tactic.NormNum',
         'import Mathlib.Tactic.Positivity','namespace Cubic196','open Kernel196 Finset',
         'open scoped BigOperators','noncomputable section','set_option maxHeartbeats 4000000',
         'set_option maxRecDepth 4096','',
         'def old (x : ℝ) : ℕ → ℝ']
    for k in range(1,9):
        poly=' + '.join('('+str(u)+')*x^'+str(j) for j,u in enumerate(basis[k]) if u)
        out.append(f'  | {k} => {poly}')
    out+=['  | _ => 0','','def term (n : ℕ) (x : ℝ) :=',
          '  ∑ k ∈ range (n+1),old x k*(ballot n k:ℝ)','']
    q=F(391,609)
    acc=F(0)
    data['t']='109/500'
    data['rows']=[]
    for n in range(1,9):
        a=[0]*(3*n+1)
        for k in range(1,n+1):
            num=k*comb(2*n,n-k)
            assert num%n==0
            for j,b in enumerate(basis[k]):a[j]+=b*(num//n)
        d=3*n
        b=[sum(a[j]*comb(d-j,i-j) for j in range(i+1)) for i in range(d+1)]
        assert all(w>=0 for w in b)
        assert [i for i,w in enumerate(b) if w]==list(range(3,2*n+2))
        s=sum(F(w)*q**(2*i)*(1-q*q)**(d-i) for i,w in enumerate(b))/4**n
        acc+=s
        poly=' +\n      '.join(f'{w}*x^{i}*(1-x)^{d-i}' for i,w in enumerate(b) if w)
        out += [f'theorem row{n} (x : ℝ) : term {n} x =',f'      {poly} := by',
                '  norm_num [term,sum_range_succ,old,ballot]',*(['  ring'] if n>1 else []),
                f'theorem pos{n} (x : ℝ) (h : 0≤x) ({"u" if n>1 else "_u"} : x≤1) : 0≤term {n} x := by',
                *(['  have hp := sub_nonneg.mpr u'] if n>1 else []),f'  rw [row{n}]','  positivity',
                f'#print axioms row{n}',f'#print axioms pos{n}','']
        data['rows'].append(dict(n=n,power=a,positive=b,term=str(s),bond_partial=str(1-acc),decimal=float(1-acc)))
    out+=['end','end Cubic196','']
    return data,'\n'.join(out)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    data,code=build()
    for name,raw in [('Cubic196.json',json.dumps(data,indent=2)+'\n'),('Cubic196.lean',code)]:
        p=here/name
        if sys.argv[1:]==['--init']:
            with p.open('x',encoding='utf8',newline='\n') as f:f.write(raw)
        if p.read_bytes()!=raw.encode():raise ValueError('different '+name)
    print('t',data['t'],[round(x['decimal'],9) for x in data['rows']])
