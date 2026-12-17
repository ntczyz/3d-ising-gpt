from Series225 import *
import importlib.util

spec=importlib.util.spec_from_file_location("support",root/'proof215'/'Support215.py')
S=importlib.util.module_from_spec(spec)
spec.loader.exec_module(S)
u=legacy()
v=neighbour(u)
sites=list(S.connected(6))
# Every support here contains the root. Remove all supports touching the pin.
orig,_=S.compute((0,0,0),6,sites)
loss,_=S.compute((1,0,0),6,sites)
pin=[{}]
for j in range(1,7):
    p=Counter(orig[j])
    p.subtract(loss[j])
    pin.append({a:b for a,b in p.items() if b})
assert u[:7]==orig
assert v[:7]==pin
print("Independent cubic connected supports incl repetitions, u and pinned v through j=6, all powers of x.")
print("support counts",[len(s) for s in sites])
print("v[6]",sorted(v[6].items()))
for n in [4,8]:
    for x in [Q(0),Q(1,10),Q(103,250),Q(1)]:
        assert n<=len(u)
        for r in (Q(1,8),Q(9,16),Q(31,32)):
            d=evaluate(u,x,n,r,Q(3,2),v=v)
            if x in (0,1):
                m=1-x
                assert d['magnetization'][0]<=m<=d['magnetization'][1]
                assert d['bond'][0]<=m<=d['bond'][1]
                assert abs(d['polynomial']-m)<=d['err']
                if not x:
                    assert d['polynomial']==1
            d1=evaluate(u,x,n,r,Q(3,2),v=v,w=v)
            if x in (0,1):
                assert d1['pinned'][0]<=1-x<=d1['pinned'][1]
    print("endpoint rational inclusions, n",n)
for x in (Q(0),Q(1,10),Q(103,250),Q(1)):
    t=evaluate(u,x,*setup(3))
    print("n=8 x",x,"P",round(float(t['polynomial']),8),
          "cap",round(float(t['cap']),6),
          "m",tuple(round(float(a),8) for a in t['magnetization']),
          "bond",tuple(round(float(a),8) for a in t['bond']))
print("The low-order certificate alone is loose. These are bounds, not estimates of critical exponents.")
