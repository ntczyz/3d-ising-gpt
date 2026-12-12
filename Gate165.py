"""Integer coefficient certificate for the eight-port cube in circular face order."""
import json
from pathlib import Path
from itertools import product,combinations

def add(a,b,sign=1):
    return tuple((a[i] if i<len(a) else 0)+sign*(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j]+=x*y
    return tuple(c)

def cube(twist):
    # bottom 0,1,2,3. top 7,6,5,4. Top is reversed for a matrix element.
    edges=[(0,1),(1,2),(2,3),(3,0),(7,6),(6,5),(5,4),(4,7)]+[(i,7-i) for i in range(4)]
    out=[[0]*13 for _ in range(256)]
    for bits in range(1<<12):
        mask=0
        for i,(x,y) in enumerate(edges):
            if bits>>i&1: mask^=(1<<x)|(1<<y)
        neg=((bits>>3)^(bits>>7))&1
        out[mask][bits.bit_count()]+= twist if neg else 1
    return [tuple(p) for p in out]

def pf_test(w):
    bad=[]
    for m in range(256):
        c=m.bit_count()
        if c%2: assert not any(w[m]); continue
        if c<4:continue
        i,*rest=[1<<j for j in range(8) if m>>j&1]
        z=mul(w[0],w[m])
        for k,j in enumerate(rest):
            z=add(z,mul(w[i|j],w[m^i^j]),(-1)**(k+1))
        if any(z): bad.append((m,z))
    return bad

def parity(m):return (m&15).bit_count()%2

def run():
    w=cube(1); alt=cube(-1)
    g=[[w[m] if parity(m)==s else alt[m] for m in range(256)] for s in (0,1)]
    assert all(g[parity(m)][m]==w[m] for m in range(256))
    for name,f in zip(["physical","twisted","even","odd"],[w,alt,*g]):
        bad=pf_test(f)
        print(name,f[0],"defects",len(bad),bad[:1])
    assert not pf_test(g[0]) and not pf_test(g[1])
    return {"physical":w,"twisted":alt,"vacua":[f[0] for f in g],"defects":pf_test(w)}

if __name__=="__main__":
    out=run()
    Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=1)+"\n")
