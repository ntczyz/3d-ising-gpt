"""Emit only physical cut labels, never successor rows, for the Lean edge audit."""
from pathlib import Path
from Family36 import families36
from LocalFeedback35 import build
def pack(col):
    v=0
    for line in reversed(col):
        c,u,*d=line
        delta=d[0] if d else 0
        assert 0<=c<4 and 0<=u<8 and -8<=delta<=8
        v=1024*v+c+4*u+32*(delta+8)
    return v
if __name__=='__main__':
    labels=[]
    for _,_,a,b in families36():
        _,_,states=build(a,b,True)
        labels.append(' '.join(str(pack(r))+','+str(pack(s)) for r,s in states))
    Path(__file__).with_name('Jet36Labels.dat').write_bytes('\n'.join(labels).encode('ascii'))

