from pathlib import Path
from MakeExterior41 import expr,dual,S,pairs,comp,sign,v,arg,header
a={s:'a'+''.join(map(str,s)) for s in pairs}
av=' '.join(a.values())
mixed={s:'('+a[s]+'+u*'+v[s]+')' for s in pairs}
def dot(b,c):
    d=dual(c)
    return '('+'+'.join(b[s]+'*'+d[s] for s in pairs)+')'
p=Path('Exterior41.lean')
s=p.read_text().split('end Exterior41')[0]
s+=f'theorem six_shift ({av} {arg} u : R) :\n  {expr(mixed,S)} = {expr(a,S)}+u*{dot(v,a)}+u^2*{dot(a,v)}+u^3*{expr(v,S)} := by ring\n'
p.write_text(s+'end Exterior41\n',encoding='utf8')
