"""Check the rooted animal code and exact conditional cutoff on a 4x4 sheet."""
from collections import deque,Counter
from fractions import Fraction
D=((0,1),(1,0),(0,-1),(-1,0))

def code(animal):
    seen={(0,0)}
    queue=deque([((0,0),None)])
    bits=[]
    while queue:
        (x,y),parent=queue.popleft()
        for dx,dy in D:
            v=(x+dx,y+dy)
            if v==parent:
                continue
            new=v in animal and v not in seen
            bits.append(int(new))
            if new:
                seen.add(v)
                queue.append((v,(x,y)))
    assert seen==animal and len(bits)==3*len(animal)+1 and sum(bits)==len(animal)-1
    return bytes(bits)

def check_animals():
    current={frozenset([(0,0)])}
    for k in range(1,9):
        assert len(set(map(code,current)))==len(current)
        assert 4*len(current)*4**k<=3*27**k
        print(k,len(current))
        if k<8:
            current={s|{(x+dx,y+dy)} for s in current for x,y in s for dx,dy in D if (x+dx,y+dy) not in s}

def check_sheet():
    n=16
    nb=[{(i//4+dx)%4*4+(i%4+dy)%4 for dx,dy in D} for i in range(n)]
    counts=Counter()
    for mask in range(1<<n):
        left={i for i in range(n) if mask>>i&1}
        maximum=0
        while left:
            seed=left.pop()
            todo=[seed]
            size=0
            while todo:
                site=todo.pop()
                size+=1
                fresh=left & nb[site]
                left-=fresh
                todo.extend(fresh)
            maximum=max(maximum,size)
        counts[maximum,mask.bit_count()]+=1
    for k in (2,3,4):
        good=Fraction(sum(m*87**(16-j) for (h,j),m in counts.items() if h<k),88**16)
        how_many=counts[k,k]
        assert good>=(1-Fraction(1,88)**k)**how_many
        print('4x4 cutoff',k,float(good),how_many)
if __name__=='__main__':
    check_animals()
    check_sheet()
