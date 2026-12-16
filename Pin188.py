"""Independent cross-file audit. Uses Python stdlib only.
Pin the integer inputs of all finite difference certificates, check shell
identities independently of the transfer solvers, verify the Lean records.
"""
import hashlib
import json
from pathlib import Path
from math import comb
import re
from Audit188 import audit
root=Path(__file__).resolve().parent

def digest(name):
    return hashlib.sha256((root/name).read_bytes()).hexdigest()
def js(name):
    return json.loads((root/(name+'188.json')).read_bytes())
def array(module,name):
    txt=(root/(module+'188.lean')).read_text(encoding='utf8')
    pattern=r"^def "+name+r" : List ℤ := (\[[-, 0-9]+\])"
    return json.loads(re.search(pattern,txt,flags=re.M).group(1))
def D(a,k):
    return sum((-1)**j*comb(k,j)*a[j] for j in range(k+1))
def newton(a,n):
    return sum(x*comb(n,i) for i,x in enumerate(a))

def run(creating=False):
    frozen={
        'Tube':'fca8c78efa58780371b4e2d8b47b070e6b3fd73d3e33287d060fb839b45a7e86',
        'Tail':'92292f5a02cbb8d40b2e61c54424fa24d59af385aa0c6cfdf5a5d2e25bf0e953',
        'Fast':'ea525f5b34ea1e725593bd87d5278dc9d6f4fa545e7e50a12046366fa4f7bcbf',
        'Check':'0807f99330c96dc111277bdc648c7465b0de53148a147714d88681d478cdad52',
        'Shell':'994aa537790278e4017d1e6eccb597e0417decaebb758a2b24924e0c23ebf2a6',
        'Cross':'f14d10d1fdb6d4595387310900df61838111a512d7c8463de38db2349f8813f6',
        'Next':'9cfaf4b4a9fa3dfdf6035b97869cb8f918fe3db26157bc6d4daf67d4f063bc6a'}
    for name,h in frozen.items():
        assert digest(name+'188.json')==h,name
    tb,tl,fa,ck,sh,cr,nx=[js(x) for x in frozen]
    assert digest('Tube188.py')==tb['source_sha256']==tl['source_sha256']
    assert digest('Fast188.py')==fa['source_sha256']
    assert tl['M'][:14]==tb['M']==[v[:6] for v in fa['M']]
    assert len(ck['boxes'])==80
    assert len(tl['boxes'])==21 and len(fa['boxes'])==28
    assert js('Neighborhood')['effective_shapes']==9409
    assert js('Band')['profiles']['sets_checked']==1024
    assert js('Neighborhood')['bulk_prediction']['raw_coefficients']==js('Band')['bulk']['raw_coefficients']
    assert js('Band')['bulk']['raw_coefficients']==[584,-272,336]
    assert [z['corrected'] for z in json.loads((root/'Band188Tube.json').read_bytes())['tube4x3']]==[632,1224,2104]
    for r in (4,5):
        name=str(2*r)
        w=array('Certificate','w'+name)
        assert w==ck['newton'][r]
        vals=[js('Loop')['c0'][name]]+[a[r] for a in tl['M']]
        assert vals[:3*r+2]==array('Certificate','row'+name)
        for n,a in enumerate(vals):
            gap={(4,0):24,(5,0):776,(5,1):24}.get((r,n),0)
            assert a==newton(w,n)+gap
    assert array('Certificate','diag12')==[z[6] for z in fa['M']]
    assert D(array('Certificate','diag12'),13)==1200
    assert D(array('Certificate','row8'),9)==24
    assert D(array('Certificate','row10'),11)==512

    for r in range(1,7):
        z=sh['table'][str(r)]
        assert [x+y for x,y in zip(z['inner'],z['outer'])]==[v[r] for v in fa['M']]
        assert z['outer'][0]==4*(4**r-comb(2*r,r))-2
        assert z['outer'][1]==(6*r+8)*4**r-8*(r+1)*comb(2*r,r)-4*r-2
        assert z['outer']==[sum(a['multiplicity']*a['increments'][i] for a in z['cuts'].values()) for i in range(14)]
    for k in range(1,6):
        d=cr['planar'][str(k)]
        assert d['by_n'][0]==(144*k+160)*4**k-(192*k+128)*comb(2*k,k)-32*k-16
        assert d['by_n']==[sum(v['multiplicity']*newton(v['Newton_m'],n+3)
                        for v in d['per_point'].values()) for n in range(9)]
    for name,data in nx['runs'].items():
        init=cr['three_dimensional']['runs'][name]
        assert init['D13']==data[0]['D'] and init['Q22']==data[0]['Q22']
        for i,z in enumerate(data):
            d=2*i+13
            assert z['n']==i and z['k']==d
            assert z['Q22']==z['D']+d*(168*(i+1)**2+568*(i+1)+776)-comb(d,2)*24
    bulk=cr['three_dimensional']['runs']['bulk']
    assert bulk['A6']==[-264432]+array('Certificate','diag12')
    assert D(bulk['A6'],13)==-800
    assert array('Next','raw')==[r['D'] for r in nx['runs']['[]']]
    assert array('Next','core')==nx['inner_Newton'] and array('Next','bulk')==nx['bulk_Newton']
    for n,z in enumerate(nx['bulk_via_outer']):
        inc=cr['planar']['2']['by_n'][n]
        assert inc==newton(array('Next','addRow'),n)
        assert z==newton(nx['bulk_Newton'],n)==newton(nx['inner_Newton'],n)+inc
    assert digest('Long188.json')=='e908a79848b826c8b76de50f46d4f6f8cd01d3896d91ce93dad6e8a8b21a8f43'
    extra=js('Long')
    assert extra['fast_source']==digest('Fast188.py')
    assert extra['M'][:14]==fa['M']
    assert array('Long','held')==[t[6] for t in extra['M'][14:]]
    assert array('Long','w')==extra['newton6']
    from Evaluate188 import selftest
    selftest()
    recomputed=root/'Recomputed188.json'
    status={}
    assert recomputed.is_file(), 'recompute manifest missing'
    if recomputed.is_file():
        r=js('Recomputed')
        names = {'Tube188','Tail188','Fast188','Loop188','Band188','Neighborhood188',
                 'Band188Tube','Check188','Shell188','Cross188','Next188','Long188'}
        assert set(r['tables']) == {name+'.json' for name in names}
        assert r['wide_source']==digest('Wide188.py')
        for name,v in r['tables'].items():
            assert v['source']==digest(name.replace('.json','.py'))
            assert v['equal_values'] and v['pinned']==digest(name)
            assert v['equal_bytes'] == (v['pinned']==v['recomputed'])
            status[name]=v['equal_bytes']
    targets=sorted(p.name for p in root.glob('*188*.lean'))
    for p in root.glob('*188*.md'):
        for name in re.findall(r'\]\(([^)# \n]+)',p.read_text(encoding="utf-8")):
            if creating and name=='Pinned188.json':
                continue
            if not name.startswith(('https://','http://')) and '.' in name:
                assert (root/name).is_file(),(p.name,name)
    summary=audit()
    assert summary['warnings']==0 and not summary['native']
    assert summary['targets']==len(targets)==34
    log=(root/'Verified188.log').read_text(encoding='utf-8')
    for target in ['ZeroGF188.closed','Joint188.closed','Scale188.invol',
                   'March188.output','Degree188.not_rational','Long188.recovery','Sharp188.compare']:
        assert "'"+target+"'" in log
    from State188 import test as state_check
    state=state_check()
    return dict(lean=summary,temperature_state=state,independent_runs=frozen,
         exact_tables_checked=['row8','row10','diag12','core','addRow','bulk','held','w'],
         positive_orbits=80,first_shell_comparisons=84,planar_comparisons=45,
         fourth_order_D_tests=18,evaluated_distances=21,positive_extension=extra['M'][-1][-1],
         recomputed_values=len(status),recomputed_bytes=sum(status.values()),links='ok')

if __name__=='__main__':
    if not __debug__:raise ValueError("must run with assertions")
    import argparse
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--save',action='store_true',help='write Pinned188.json after checks pass')
    save=args.parse_args().save
    result=run(creating=save)
    report=json.dumps(result,indent=2,ensure_ascii=False)
    if save:
        (root/'Pinned188.json').write_bytes((report+'\n').encode('utf-8'))
        assert result==run()
    print(report)
