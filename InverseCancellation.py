"""Select four cube ports and a Pfaffian order by testing the exact polynomial."""
from itertools import combinations
from collections import Counter
import numpy as np

edges = [2**i+2**(i^(1<<k)) for i in range(8) for k in range(3) if not i&(1<<k)]
h = np.zeros((256,13), dtype=np.int64)
h[0,0]=1
for e in edges:
    h[:,1:] += h[np.arange(256)^e,:-1]
def mask(s):
    return sum(2**i for i in s)
def edge_energy(s):
    a,b,c,d=s
    return [np.convolve(h[mask((a,x))], h[mask(tuple(i for i in s if i not in (a,x)))])
            for x in (b,c,d)]
def search():
    result=Counter()
    for s in combinations(range(8),4):
        p=edge_energy(s)
        base=np.convolve(h[0],h[mask(s)])-sum(p)
        zero=[i for i in range(3) if not (base+2*p[i]).any()]
        face=any(len({(i>>k)&1 for i in s})==1 for k in range(3))
        result[(face,len(zero))]+=1
    return result

def log_search():
    result=Counter()
    for s in combinations(range(8),4):
        visible=set(s)
        todo=set(range(8))-visible
        sees_all=False
        while todo:
            stack=[todo.pop()]
            boundary=set()
            while stack:
                v=stack.pop()
                for j in range(3):
                    w=v^(1<<j)
                    if w in visible: boundary.add(w)
                    elif w in todo:
                        todo.remove(w)
                        stack.append(w)
            sees_all |= (boundary==visible)
        rows=[0]*16
        for spin in range(256):
            bits=sum(((spin>>v)&1)<<i for i,v in enumerate(s))
            disagree=sum((spin&e).bit_count()==1 for e in edges)
            rows[bits]+=25**(12-disagree)*16**disagree
        even=odd=1
        for i,w in enumerate(rows):
            if i.bit_count()%2: odd*=w
            else: even*=w
        result[sees_all,(even>odd)-(even<odd)]+=1
    return result
if __name__=='__main__':
    print(search(),log_search())
