"""Extend the frozen n=1..14 data to n=17 for the universal finite-difference test."""
from pathlib import Path
import json,hashlib
from Tube188 import compute

def check():
    raw=Path('Tube188.json').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='fca8c78efa58780371b4e2d8b47b070e6b3fd73d3e33287d060fb839b45a7e86'
    old=json.loads(raw)
    new=compute(last=17)
    assert new['source_sha256']==old['source_sha256']
    assert new['M'][:14]==old['M']
    for k,v in old['boxes'].items():
        z=new['boxes'][k]
        assert z['sum'][:14]==v['sum']
        for xy,p in v['orbits'].items():
            assert z['orbits'][xy]['M'][:14]==p['M']
    path=Path('Tail188.json')
    data=(json.dumps(new,indent=1)+'\n').encode()
    if path.exists(): assert data==path.read_bytes()
    path.write_bytes(data)
    print('frozen prefix matched for every root and order')
    print('extended SHA256',hashlib.sha256(data).hexdigest())
    print(new['M'][14:])

if __name__=='__main__': check()
