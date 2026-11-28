"""Two orders beyond the minimally crossing stack. All calculations use integers."""
from math import prod
states=range(64)
size=lambda i:i.bit_count()
sign=lambda s,m:(-1)**size(s&m)
bonds=[3,12,48,5,10,20,40]
by=[[m for m in states if size(m)==k] for k in range(7)]
odd=sum((by[k] for k in (1,3,5)),[])
def setup(ks):
 p=[prod(8+k*sign(s,e) for k,e in zip(ks,bonds)) for s in states]
 c=[sum(w*sign(s,m) for s,w in enumerate(p)) for m in states]
 q=c[0]; ps,qs=by[2],by[4]; S=sum(c[t]**2 for t in ps)
 tr={t:sum(c[t^r]*c[r] for r in ps) for t in ps}
 A=sum(c[t]*tr[t] for t in ps)
 L=q*A-S*S+q*q*sum(c[t]**2 for t in qs)
 v=[{0:1},{t:q*c[t] for t in ps},{**{t:q*q*tr[t]-q*S*c[t] for t in ps},**{t:q**3*c[t] for t in qs}}]
 return p,c,q,S,L,q*A,v
def caps(c,v,i):
 return [[sum(w*c[i^t^s] for t,w in row.items()) for s in states] for row in v]
def calc(dat,d,i,j):
 p,c,q,S,L,A,v=dat
 l=caps(c,v,i);r=caps(c,v,j)
 h=l
 for cut in range(d):
  krow=[[0]*64 for _ in range(3)]
  for s in odd:
   vcost=size(s)//2
   for k in range(vcost,3):
    krow[k][s]=h[k-vcost][s]*q**(2*vcost)
  if cut<d-1:
   h=[[sum(a[t]*c[t^s] for t in odd) for s in states] for a in krow]
 raw=[sum(sum(a*b for a,b in zip(krow[k-hh],r[hh])) for hh in range(k+1)) for k in range(3)]
 den1=(d+2)*S
 den2=(d+2)*L+A+(d*(d-1)//2+2*d)*S**2
 return [raw[0],raw[1]-den1*raw[0],raw[2]-den1*raw[1]+(den1**2-den2)*raw[0]]
def direct(p,d,i,j):
 cap=d+4
 a=[list(p)]+[[0]*64 for _ in range(cap)]
 for h in range(1,d+5):
  for b in range(6):
   flip=1<<b
   a=[[a[k][s]+a[k][s^flip]+(a[k-1][s]-a[k-1][s^flip] if k else 0) for s in states] for k in range(cap+1)]
  m=i if h==2 else j if h==2+d else 0
  a=[[w*p[s]*sign(s,m) for s,w in enumerate(row)] for row in a]
 return list(map(sum,a))
def patterns(dat,d,i,j):
 p,c,q,S,L,A,v=dat
 import itertools
 hits={};l=[c[i^s] for s in states];r=[c[j^s] for s in states]
 for pat in itertools.product((1,3,5),repeat=d):
  if sum(pat)!=d+4: continue
  vals={s:l[s] for s in by[pat[0]]}
  for k in pat[1:]:
   vals={t:sum(w*c[s^t] for s,w in vals.items()) for t in by[k]}
  hits[pat]=sum(w*r[s] for s,w in vals.items())
 return hits
if __name__=='__main__':
 from fractions import Fraction
 dat=setup([1,2,3,4,5,6,7])
 for d in (1,2,3):
  D=direct(dat[0],d,0,0)
  for i,j in [(1,1),(1,32),(2,4)]:
   N=direct(dat[0],d,i,j); a,b,c=calc(dat,d,i,j);q=dat[2]
   assert D[0]==q**(d+5) and N[d]==a*q**4
   assert N[d+2]*D[0]-N[d]*D[2]==q*q*b*D[0]
   assert N[d+4]*D[0]**2-N[d+2]*D[2]*D[0]+N[d]*(D[2]**2-D[0]*D[4])==c*D[0]**2
  print(d,Fraction(calc(dat,d,1,1)[2],D[0]))
  print({pat:str(Fraction(val,dat[2]**(d+1))) for pat,val in patterns(dat,d,1,1).items()})
