"""Cross-check without running the paired-arm recursion. Direct simple cycles in the past."""
from pathlib import Path
import json
base=Path(__file__).resolve().parent
load=lambda n:json.loads((base/n).read_text())
rows=load('Return181.json')
origin=(0,0,0)
def dist(v):return sum(map(abs,v))
def nexts(x):
    for j in range(3):
        for a in (-1,1):
            y=x[:j]+(x[j]+a,)+x[j+1:]
            if y<=origin:yield y
def simple(m):
    vals=[0]*4
    path=[origin]
    seen=set(path)
    def go(x,height):
        remaining=2*m+2-(len(path)-1)
        if dist(x)>remaining or height<m and dist(x)+remaining<2*m:return
        for y in nexts(x):
            if y==origin:
                if path[1]>=x or height<m:continue
                if len(path)==2*m:
                    vals[0]+=1
                    vals[1]+=sum(b in seen for a in path for b in nexts(a))//2-len(path)
                if len(path)==2*m+2 and height==m:
                    k=sum(dist(a)==m for a in path)
                    assert k in (1,2)
                    vals[1+k]+=1
                continue
            if remaining<2 or y in seen:continue
            seen.add(y);path.append(y)
            go(y,max(height,dist(y)))
            path.pop();seen.remove(y)
    go(origin,0)
    return vals
for m in (2,3,4):
    a=simple(m)
    assert a==[rows[m-2][k] for k in ('N','chords','one_peak','two_peaks')]
    print('simple cycle test',m,a)
runs=load('Corner180.json')['rows']
old=load('Signed179.json')['rows']
for j,r in enumerate(runs):
    m=r['radius']+1
    raw=r['h_even_from_8'][m+1]
    value=raw-rows[m-2]['delta_h']
    if j+2<len(runs):assert value==runs[j+2]['h_even_from_8'][m+1]
    assert value==old[m+1]['h']
    print('m, degree, raw, corrected',m,8+2*(m+1),raw,value)

