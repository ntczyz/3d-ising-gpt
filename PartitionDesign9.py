"""Exhaustively optimize the output-bit order for the 19-site tilted torus."""
from math import factorial
N=19
FULL=(1<<N)-1
def rotate(s,k):
    return ((s>>k)|(s<<(N-k))) & FULL
def excess(s):
    finished=s & rotate(s,1) & rotate(s,12)
    return s.bit_count()-finished.bit_count()
def optimize():
    cost=bytearray([255])*(FULL+1)
    cost[0]=0
    for s in range(1,FULL+1):
        boundary=excess(s)
        bits=s
        prev=255
        while bits:
            bit=bits & -bits
            bits-=bit
            prev=min(prev,cost[s^bit])
            if prev<=boundary:
                break
        cost[s]=max(prev,boundary)
    s=FULL
    reverse=[]
    while s:
        for i in range(N):
            if s>>i&1 and cost[s^(1<<i)]<=cost[FULL]:
                reverse.append(i)
                s^=1<<i
                break
        else:
            raise ValueError("predecessor invariant failed")
    return cost[FULL],reverse[::-1]
if __name__=='__main__':
    w,seq=optimize()
    s=0
    for j in seq:
        s|=1<<j
        assert excess(s)<=w
    assert s==FULL and w==5
    print("minimum excess",w,"order",seq)
    # Every vector with physical length <= 10 occurs inside this box.
    vs=[(x,y,-x-y) for x in range(-10,11) for y in range(-10,11)
        if (x or y) and (x-7*y)%19==0]
    length=min(sum(map(abs,v)) for v in vs)
    small=[v for v in vs if sum(map(abs,v))==length]
    count=sum(factorial(length)//factorial(abs(x))//factorial(abs(y))//factorial(abs(z))
              for x,y,z in small)
    assert (length,count)==(10,15120)
    print("shortest winding length",length,"rooted oriented walks",count)
