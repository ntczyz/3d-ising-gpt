"""Recompute the exact data in the current source directory.
Use --full for the two expensive tables of spin responses.
Audit192.py is the independent Lean-source and replay-log checker.
"""
from pathlib import Path
from hashlib import sha256
import subprocess,sys,json

root=Path(__file__).resolve().parent
jobs=[
    ('Field192.py', '', 'Field192.json'),
    ('CheckField192.py','','FieldTest192.json'),
    ('Gas192.py','','Gas192.json'),
    ('Eight192.py','','Eight192.json'),
    ('Cavity192.py','','Cavity192.json'),
    ('Branch192.py','','Branch192.json'),
    *[(job+'192.py',str(d),key+str(d)+'-192.json') for d in [5,6]
      for job,key in [('OrbitGas','AxisGas'),('Legendre','Legendre'),('Back','Back')]],
    ('Irreducible192.py','','Irreducible192.json'),
    ('Transfer192.py','','Transfer192.json')]
def digest(name):
    return sha256((root/name).read_bytes()).hexdigest()

def build(full):
    report={}
    for job,arg,out in jobs:
        if job=='OrbitGas192.py' and not full:continue
        before=digest(out)
        print(job,arg,flush=True)
        argv=[sys.executable,'-B','-X','utf8',job]+([arg] if arg else [])
        proc=subprocess.run(argv,cwd=root,check=True,stdout=subprocess.PIPE)
        if digest(out)!=before:raise RuntimeError('stored data changed')
        report[out]={'script':job,'argument':arg,'sha256':before}
    return report

if __name__=='__main__':
    if sys.argv[1:] not in ([],['--full']):raise SystemExit('Rebuild192.py [--full]')
    data=build('--full' in sys.argv)
    print('tables checked',len(data))
