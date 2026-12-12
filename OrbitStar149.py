"""A small certificate generator. Lean independently validates the descent."""
from pathlib import Path

def step(x,j):
    if j < 4:
        return x ^ (2<<(2*j)) if x&(1<<(2*j)) else x
    i=j-3
    if 1<=i<=3 and ((x>>1)^(x>>(2*i+1)))&1:
        return x ^ 1 ^ (1<<(2*i))
    return x

def table():
    r=[None]*256
    roots=[5,20,1,4,0,170]
    for v in roots:
        assert r[v] is None
        r[v]=0
        q=[v]
        for x in q:
            for j in range(7):
                y=step(x,j)
                assert step(y,j)==x
                if r[y] is None:
                    r[y]=r[x]+1
                    q.append(y)
        print('root',v,'size',len(q),'height',max(r[x] for x in q))
    assert None not in r
    return r

if __name__=='__main__':
    r=table()
    p=Path(__file__).with_suffix('.lean')
    src=p.read_text(encoding='utf-8')
    i=src.index('-- ranks begin')
    j=src.index('-- ranks end')
    block='-- ranks begin\n  #['+',\n    '.join(','.join(map(str,r[i:i+16])) for i in range(0,256,16))+']\n'
    p.write_text(src[:i]+block+src[j:],encoding='utf-8')

