"""Cross+center projection and conditional-corner prediction at the third layer."""
from Hidden31 import N, EDGES, A, layer, transform
CENTER = 16
KEEP=A|CENTER
def project(v,keep):
    return [[x if m & ~keep == 0 else 0 for m,x in enumerate(row)] for row in v]
def conditional(old,target,keep):
    old_vals=list(map(transform,old))
    denominator=list(map(transform,project(old,keep)))
    numerator=list(map(transform,project(target,keep)))
    # W_old(s)*W_target(a)/W_old(a), formal power series with unit constant.
    result=[]
    for k in range(len(target)):
        result.append([sum(old_vals[i][s]*numerator[k-i][s] for i in range(k+1)) -
            sum(denominator[i][s]*result[k-i][s] for i in range(1,k+1)) for s in range(N)])
    coeff=[transform(row) for row in result]
    assert all(c%N==0 for row in coeff for c in row)
    return [[x//N for x in row] for row in coeff]
def norm(v,m):
    out=[]
    for k in range(len(v)):
        out.append(v[k][m]-sum(v[i][0]*out[k-i] for i in range(1,k+1)))
    return out
def diffs(first,second):
    return [v-w for v,w in zip(first,second)]
def show():
    deg=16
    init=[[int(k==0 and m==0) for m in range(N)] for k in range(deg+1)]
    w1=layer(init);w2=layer(w1);w3=layer(w2)
    base=conditional(w1,w2,KEEP)
    repair=[row.copy() for row in base]
    for k in range(deg+1):
        for m in (3,6,9,36,72,192,288,384):
            repair[k][m]=w2[k][m]
    for tag,new in [('uniform',project(w2,KEEP)),('conditional',base),('repaired',repair)]:
        for m in (34,130,A,18,16|2|8|32):
            assert norm(w2,m)==norm(new,m)
        err=layer(new)
        for m in (34,130,A):
            print(tag,m,[(k,x) for k,x in enumerate(diffs(norm(w3,m),norm(err,m))) if x])
    for m in (34,130,A,18,58):
        print('second-input',m,norm(w2,m))
if __name__=='__main__':
    show()

