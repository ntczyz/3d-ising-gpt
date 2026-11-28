"""Serialize the signed quartic families for an independent check by Lean's chart solver."""
from pathlib import Path
from Family36 import families36
def render(a):
    l,steps,_=a
    return '('+str(l)+',['+','.join(f'({h},{d})' for h,d in steps)+'])'
rows=[f'  ({c},{d},{render(a)},{render(b)})' for c,d,a,b in families36()]
out='set_option maxHeartbeats 3000000\nnamespace Jet36Data\nabbrev Spec := Nat × List (Nat × Int)\ndef terms : List (Int × Int × Spec × Spec) := [\n'+',\n'.join(rows)+']\nend Jet36Data\n'
Path(__file__).with_name('Jet36Data.lean').write_text(out,encoding='utf-8')

