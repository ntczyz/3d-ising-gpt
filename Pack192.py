"""Make a self-checking source and data checkpoint, including every local Lean import."""
from hashlib import sha256
from pathlib import Path
import json
import re
import sys
import zipfile
from Audit192 import audit

root = Path(__file__).resolve().parent
extras = ['Verify136.py','Limited188.py','checkpoint.py','Resume190.md','Resume191.md',
          'Continue191.md','Prefix190.md','Literature189.md','CompactLong190.json','Dimension190.md','Loop188.md',
          'Ursell101.md','CheckOrbit190.py','Orbit190.py','Resume189.md','Series190.md']

def verify(p, dest=None):
    with zipfile.ZipFile(p) as z:
        rec = json.loads(z.read('SHA256SUMS.json'))
        if z.testzip() is not None or len(z.namelist())!=len(rec)+1:
            raise ValueError('archive layout')
        for name, expected in rec.items():
            if Path(name).name!=name or sha256(z.read(name)).hexdigest()!=expected:
                raise ValueError(name)
        if dest is not None:
            dest.mkdir(parents=True, exist_ok=False)
            for name in rec:
                (dest/name).write_bytes(z.read(name))
        print(p.name, len(rec), sha256(p.read_bytes()).hexdigest())

def build(label):
    if not re.fullmatch('[a-z0-9-]+',label):
        raise ValueError('expected a short checkpoint label')
    print(audit())
    files = {p.name for p in root.glob('*192*') if p.is_file()} | set(extras)
    index = json.loads((root/'Checked192.json').read_bytes())['sources']
    files.update(index)
    files.update(k for r in index.values() for k in r['inputs'])
    p = root/'checkpoints'/('round192-'+label+'.zip')
    p.parent.mkdir(exist_ok=True)
    with zipfile.ZipFile(p,'x',zipfile.ZIP_DEFLATED) as z:
        rec = {}
        for name in sorted(files):
            data = (root/name).read_bytes()
            rec[name] = sha256(data).hexdigest()
            z.writestr(name,data)
        z.writestr('SHA256SUMS.json',json.dumps(rec,indent=2))
    verify(p)
    return p

if __name__=='__main__':
    if len(sys.argv)==4 and sys.argv[1]=='--restore':
        verify(Path(sys.argv[2]),Path(sys.argv[3]))
    elif len(sys.argv)==2:
        build(sys.argv[1])
    else:
        raise SystemExit('Pack192.py LABEL | --restore ARCHIVE NEW_DIRECTORY')
