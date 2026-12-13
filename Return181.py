"""Layer update for the second omitted coefficient of the cubic lexicographic past.
No pressure or reference coefficients enter the update.
"""
from itertools import product
from functools import lru_cache
from collections import defaultdict
from pathlib import Path
import json
root=Path(__file__).resolve().parent
O=(0,0,0)

@lru_cache(None)
def nbr(x,sign):
    q=[]
    for i in range(3):
        for s in (-1,1):
            if abs(x[i]+s)-abs(x[i])==sign:
                y=x[:i]+(x[i]+s,)+x[i+1:]
                if y<O:q.append(y)
    return tuple(q)

@lru_cache(None)
def detours(a):
    return tuple((u,v,w) for u in nbr(a,1) for v in nbr(u,-1) if v!=a
                 for w in nbr(v,1) if w!=u)

def solve(M):
    # Ordered fronts (a,b). Three counts: ordinary, marked chord,
    # a single backstep on the first arm. Coincidences are terminal.
    states={(O,O):[1,0,0]}
    rows=[]
    for level in range(1,M+2):
        nxt=defaultdict(lambda:[0,0,0])
        closes=chords=single=top=0
        for (a,b),(p,c,d) in states.items():
            B=nbr(b,1)
            for u in nbr(a,1):
                for w in B:
                    if u==w:
                        if level>1:
                            closes+=p;chords+=c;single+=d
                        continue
                    l=nxt[u,w]
                    l[0]+=p
                    l[1]+=c+p*((u in B)+(w in nbr(a,1))) if level>1 else 0
                    l[2]+=d
            if p and level>1:
                for u,v,w in detours(a):
                    if v==b:continue
                    for z in B:
                        if u==z:continue
                        if w==z:top+=p
                        else:nxt[w,z][2]+=p
        assert closes%2==0 and chords%2==0 and top%2==0
        rows.append(dict(m=level,N=closes//2,chords=chords//2,
                     one_peak=single,two_peaks=top//2))
        states=nxt
    for r,s in zip(rows,rows[1:]):
        r['next_N']=s['N']
        r['B']=s['N']+r['one_peak']+r['two_peaks']-r['chords']
        r['delta_h']=16*(r['B']-16*r['N'])
    return rows[1:-1]

if __name__=='__main__':
    rows=solve(9)
    for row in rows:
        print(*row.values())
    (root/'Return181.json').write_text(json.dumps(rows,indent=2)+'\n')

