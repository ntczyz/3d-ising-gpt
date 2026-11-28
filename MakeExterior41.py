"""Generate explicit six-index Pfaffian identities over an arbitrary commutative ring."""
from itertools import combinations
from pathlib import Path
from Six41 import S,pairs,fours,comp,sign

def expr(a,s):
    if not s:return '1'
    i,*tail=s
    return '('+' '.join(('+' if k%2==0 and k else '-' if k%2 else '')+
        a[i,j]+('*'+expr(a,tail[:k]+tail[k+1:]) if len(tail)>1 else '') for k,j in enumerate(tail))+')'

def dual(a):return {s:('(-'+expr(a,comp(s))+')' if sign(s,comp(s))<0 else expr(a,comp(s))) for s in pairs}
v={s:'v'+''.join(map(str,s)) for s in pairs}
adj=dual(v)
arg=' '.join(v.values())
header='import Collective39\nnamespace Exterior41\nvariable {R : Type*} [CommRing R]\n'
code=header
for label,lhs,rhs in [('adj_twice_01',dual(adj)[0,1],expr(v,S)+'*v01'),('adj_pf',expr(adj,S),expr(v,S)+'^2')]:
    code+=f'theorem {label} ({arg} : R) :\n  {lhs} = {rhs} := by ring\n'
code+='end Exterior41\n'
Path('Exterior41.lean').write_text(code,encoding='utf8')
