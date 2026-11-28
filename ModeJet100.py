"""Independent mixed axial/planar Taylor coefficients on a physical 2×3 stack."""
from itertools import product
sites=range(6)
states=range(64)
edges=((0,1),(2,3),(4,5),(0,2),(1,3),(2,4),(3,5))
adj={frozenset(e) for e in edges}
def sign(s,m): return 1-2*((s&m).bit_count()%2)
p0=[1]*64
p1=[sum(sign(s,2**a+2**b) for a,b in edges) for s in states]
p2=[(v*v-7)//2 for v in p1]
p=[p0,p1,p2]
def planar(a):
 return [[[sum(p[j][s]*a[k][h-j][s] for j in range(h+1)) for s in states] for h in range(3)] for k in range(len(a))]
def live(d,src,dst):
 cap=d+2
 a=planar([[[int(k==0 and h==0)]*64 for h in range(3)] for k in range(cap+1)])
 for layer in range(1,d+3):
  for b in sites:
   mask=1<<b
   a=[[[row[s]+row[s^mask]+(a[k-1][h][s]-a[k-1][h][s^mask] if k else 0) for s in states] for h,row in enumerate(terms)] for k,terms in enumerate(a)]
  a=planar(a)
  op=src if layer==1 else dst if layer==d+1 else 0
  if op: a=[[[u*sign(s,op) for s,u in enumerate(row)] for row in terms] for terms in a]
 denominator=64**(d+3)
 assert all(sum(row)%denominator==0 for terms in a for row in terms)
 return [[sum(row)//denominator for row in terms] for terms in a]
def ratio(N,D):
 out={}
 for i,t in enumerate(N):
  for j,n in enumerate(t):
   out[i,j]=n-sum(D[a][b]*out[i-a,j-b] for a in range(i+1) for b in range(j+1) if a or b)
 return out
if __name__=="__main__":
 for d in (1,2,3):
  D=live(d,0,0)
  assert D[0][0]==1
  for i,j in [(0,0),(2,2),(0,1),(0,3),(0,4),(0,5)]:
   ts=ratio(live(d,1<<i,1<<j),D)
   e=int(frozenset([i,j]) in adj)
   e2=sum(frozenset([i,k]) in adj and frozenset([k,j]) in adj for k in sites)
   di=int(i==j)*sum(frozenset([i,k]) in adj for k in sites)
   assert ts[d+2,1]==2*e
   assert ts[d+2,2]==(6+3*d)*e2-(6+2*d)*di
  print("checked exact 2×3 stack, d=",d)
