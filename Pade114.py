import os,sys
from pathlib import Path
sys.path.insert(0,os.environ['TEMP']+'/ising-flint77')
from flint import nmod_poly
from Fast114 import run

def make(h,w,bound,p,name):
    seq=run(h,w,2*bound+2,p)
    N=2*bound
    poly=lambda v:nmod_poly(v,p)
    S=poly(seq[:N].tolist())
    a,b=poly([0]*N+[1]),S
    u,v=poly([]),poly([1])
    while b.degree()>=bound:
        d,r=divmod(a,b)
        a,b=b,r
        u,v=v,u-d*v
    Q,P=v,b
    G,U,V=P.xgcd(Q)
    assert G==1 and Q[0]!=0 and (S*Q).truncate(N)==P
    rows=[S,Q,P,U,V]
    Path(name).write_text('\n'.join(' '.join(str(x) for x in row.coeffs()) for row in rows),encoding='ascii')
    print(h,w,p,[int(row.degree()) for row in rows],flush=True)
if __name__=='__main__':
    make(3,5,4320,65521,'Pade35_114.txt')
    make(4,4,4324,65519,'Pade44_114.txt')
