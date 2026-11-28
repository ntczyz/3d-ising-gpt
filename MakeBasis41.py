from pathlib import Path
from BasisDesign41 import basis
edges,matching=basis()
masks=sorted(edges)
def show(x):
    if isinstance(x,int):return str(x) if x>=0 else '('+str(x)+')'
    return '['+','.join(map(show,x))+']'
M=[[int((s&~z)==0 and all((s&e) in [0,e] for e in edges[z])) for z in masks] for s in masks]
J=[[0]*32 for _ in masks]
for i in range(31,-1,-1):
    for j in range(32):J[i][j]=int(i==j)-sum(M[i][k]*J[k][j] for k in range(i+1,32))
data='import Perron41\nnamespace Basis41\n'
data+='def masks : List Nat := '+show(masks)+'\n'
data+='def edges : List (List Nat) := '+show([sorted(edges[s]) for s in masks])+'\n'
data+='def inverseRows : List (List Int) := '+show(J)+'\n'
data+='def merges : List (List Nat) := '+show([[masks.index(a),masks.index(b)] for b,a in matching.items()])+'\n'
target=Path('Basis41.lean')
old=target.read_text(encoding='utf-8-sig') if target.exists() else ''
suffix=old[old.index('open Perron41'):] if 'open Perron41' in old else ''
target.write_text(data+suffix,encoding='utf8')
