"""Choose a common cyclic order and pair all 32 even-source basis networks."""
from functools import lru_cache
@lru_cache(None)
def choices(s):
    if not s: return (frozenset(),)
    a=(s&-s).bit_length()-1
    out=[]
    for b in range(a+1,6):
        if not (s>>b&1):continue
        inside=s & ((1<<b)-(1<<(a+1)))
        remaining=s & ~((1<<(b+1))-1)
        for i in choices(inside):
            for j in choices(remaining):out.append(i|j|{(1<<a)+(1<<b)})
    return tuple(out)
def basis():
    even=[s for s in range(64) if s.bit_count()%2==0]
    match={}; common={}
    for a in even:
        for b in even:
            for x in choices(a):
                for y in choices(b):
                    if len(x^y)==1:common[a,b]=x,y
    def augment(a,seen):
        for b in even:
            if (a,b) not in common or b in seen:continue
            seen.add(b)
            if b not in match or augment(match[b],seen):
                match[b]=a
                return True
        return False
    for a in even:
        if a.bit_count()%4==0:augment(a,set())
    assert len(match)==16
    chosen={}
    for b,a in match.items():chosen[a],chosen[b]=common[a,b]
    return chosen,match
if __name__=='__main__':print(basis()[1])
