"""Free rectangular planar spin-source polynomials using two independent row scans."""
from functools import cache


def source_weights(a,b,A,B):
    # Row coordinates choose the shorter side. Marks count individual edges.
    width,height=min(a,b),max(a,b)
    transpose=a<=b
    stride=(width-1)*height+1
    slot=(a-1)*(b-1)+1
    field=(1<<slot)-1
    n=1<<width
    pop=[s.bit_count() for s in range(n)]
    horizontal=[]
    for s in range(n):
        if pop[s]%2:
            horizontal.append(None)
        else:
            horizontal.append(sum((s&((1<<(i+1))-1)).bit_count()%2 for i in range(width-1)))
    parity=[tuple(s for s in range(n) if pop[s]%2==bit) for bit in range(2)]
    @cache
    def half(rows):
        if not rows: return (1,)+(0,)*(n-1)
        old=half(rows[:-1]);s=rows[-1];new=[0]*n
        for u,value in enumerate(old):
            if not value: continue
            marks=s^u
            weighted=value<<(slot*stride*pop[u])
            for v in parity[pop[marks]%2]:
                new[v]+=weighted<<(slot*horizontal[marks^v])
        return tuple(new)
    @cache
    def plane(s):
        rows=[0]*height
        while s:
            bit=s&-s
            r,c=divmod(bit.bit_length()-1,b)
            j,i=(c,r) if transpose else (r,c)
            rows[j]^=1<<i
            s-=bit
        middle=height//2
        left=half(tuple(rows[:middle]))
        right=half(tuple(reversed(rows[middle:])))
        word=sum((l*r)<<(slot*stride*pop[m]) for m,(l,r) in enumerate(zip(left,right)) if l and r)
        result={}
        for x in range(A+1):
            for y in range(B+1):
                row,col=(x,y) if transpose else (y,x)
                if row>=stride: continue
                count=(word>>(slot*(row+stride*col)))&field
                if count: result[x,y]=count
        return result
    return plane
