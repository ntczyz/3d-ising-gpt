from collections import Counter,defaultdict
def explore(n,edges,black):
    full=(1<<n)-1
    def neighbors(x):
        s=x&full; f=x>>n
        for i in range(n):
            if s>>i&1:yield x^(1<<(n+i))
        for i,j in edges:
            if ((f>>i)^(f>>j))&1:yield x^(1<<i)^(1<<j)
    seen=set()
    out=defaultdict(list)
    for x in range(1<<(2*n)):
        if x in seen:continue
        s=x&full; f=x>>n
        code=(s.bit_count()%2,((s&f).bit_count()+f.bit_count()+(s&black).bit_count())%2)
        comp=[x]
        seen.add(x)
        for a in comp:
            for b in neighbors(a):
                if b not in seen:
                    seen.add(b);comp.append(b)
        out[code].append((x,len(comp)))
    return dict(out)
if __name__=='__main__':
    for n in range(4,9):
        print(n,explore(n,[(0,1),(0,2),(0,3)]+[(i,i+1) for i in range(3,n-1)],1+sum(1<<i for i in range(4,n,2))))

