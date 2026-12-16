"""Rebuild all 12 integer tables in a new directory from source alone.
Only the scripts are copied. Output comparison is a separate final step.
The clean copy remains under checkpoints/ as a secondary recovery path.
"""
from pathlib import Path
from uuid import uuid4
import hashlib, json, os, sys, subprocess, time
import numpy, numba
root=Path(__file__).resolve().parent

def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def main():
    if not __debug__: raise ValueError('assertions required')
    dst=root/'checkpoints'/('recompute188-'+uuid4().hex[:10])
    dst.mkdir(parents=True,exist_ok=False)
    names=['Tube188','Tail188','Fast188','Loop188','Band188','Neighborhood188',
           'Band188Tube','Check188','Shell188','Cross188','Next188','Long188']
    scripts=names+['Wide188']
    for name in scripts:
        p=root/(name+'.py')
        (dst/p.name).write_bytes(p.read_bytes())
    print('Clean computation',dst,flush=True)
    start=time.perf_counter()
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
    for name in names:
        proc=subprocess.run([sys.executable,'-X','utf8',name+'.py'],cwd=dst,
            env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (dst/(name+'.stdout')).write_bytes(proc.stdout)
        if proc.returncode:
            print(proc.stdout[-1600:].decode('utf8','replace'))
            raise SystemExit(proc.returncode)
        if name in ('Band188','Neighborhood188','Band188Tube'):
            (dst/(name+'.json')).write_bytes(proc.stdout)
        print(name,round(time.perf_counter()-start,1),flush=True)
    records={}
    for name in names:
        a=root/(name+'.json')
        b=dst/a.name
        if json.loads(a.read_bytes())!=json.loads(b.read_bytes()):
            raise ValueError(name+' differs')
        records[a.name]=dict(source=sha(root/(name+'.py')),pinned=sha(a),
            recomputed=sha(b),equal_values=True,equal_bytes=sha(a)==sha(b))
    for name in scripts:
        assert sha(root/(name+'.py'))==sha(dst/(name+'.py'))
    summary=dict(python=sys.version.split()[0],numpy=numpy.__version__,numba=numba.__version__,
        wide_source=sha(root/'Wide188.py'),tables=records)
    result=(json.dumps(summary,indent=2)+'\n').encode('utf8')
    (root/'Recomputed188.json').write_bytes(result)
    (dst/'Recomputed188.json').write_bytes(result)
    print('all tables agree',len(records),'exact bytes',
          sum(v['equal_bytes'] for v in records.values()),flush=True)
if __name__=='__main__': main()
