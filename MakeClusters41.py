from pathlib import Path
from ClusterBasis41 import find
p=Path('ClusterBasis41.lean')
code=p.read_text(encoding='utf-8-sig').split('def matrix',1)[1] if p.exists() and 'def matrix' in p.read_text(encoding='utf-8-sig') else ''
parts,J,d,c=find()
assert d==24 and c.numerator==9 and c.denominator==10
p.write_text('import Basis41\nnamespace ClusterBasis41\nopen Perron41 Basis41\n'+'def groups : List (List Nat) := '+str([list(x) for x in parts])+'\ndef adjRows : List (List Int) := '+str(J)+'\n'+('def matrix'+code if code else ''),encoding='utf8')
