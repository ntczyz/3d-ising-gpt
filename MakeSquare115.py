from SquareSearch115 import orbit_data,find
from pathlib import Path
from math import gcd
can,reps,energy=orbit_data()
modes=find()
v=next(v for _,k,v in modes if k==6)
def conjugate(v): return {r:a for r in reps if (a:=(-1)**r.bit_count()*v.get(can[r^0xa5a5],0))}
for _,k,b in modes:
    if k!=8:continue
    jb=conjugate(b)
    z={r:a for r in reps if (a:=b.get(r,0)-jb.get(r,0))}
    if z: break
g=gcd(*z.values())
z={r:a//g for r,a in z.items()}
def emit(v):
    return '#['+', '.join(f'({r}, {a})' for r,a in sorted(v.items()))+']'
Path('SquareWitness115.lean').write_text('import Lean\nnamespace SquareWitness115\ndef plus : Array (Nat × Int) := '+emit(v)+'\ndef center : Array (Nat × Int) := '+emit(z)+'\nend SquareWitness115\n',encoding='utf8')
