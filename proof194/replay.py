"""Replay just the chart extension using the frozen round 194 verifier, without
putting any output into the original project or changing its validation log."""
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import copy2
import json, os, subprocess, sys
here=Path(__file__).resolve().parent
root=here.parent
deps=['PairMonodromy136.lean']
if __name__=='__main__':
    test=sys.argv[1:2]==['--work']
    save=sys.argv[1:]==['--record']
    if not test and not save and len(sys.argv)>1:raise SystemExit('expected --work [modules], --record or no flags')
    cache=Path(os.getenv('ISING_CHART_CACHE','E:/Temp/ising-replay194/chart'))
    cache.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory(dir=cache) as temp:
        stage=cache/'src' if test else Path(temp)
        stage.mkdir(exist_ok=True)
        for n in ['Replay194.py','Audit194.py','Verify136.py',*deps]:copy2(root/n,stage/n)
        for f in here.glob('*.lean'):copy2(f,stage/f.name)
        env={**os.environ,'ISING_REPLAY_DIR':str(stage/'build')}
        flags=['--continue',*sys.argv[2:]] if test else []
        cmd=[sys.executable,'-B','-X','utf8']
        proc=subprocess.run([*cmd,'Replay194.py',*flags],cwd=stage,env=env)
        if proc.returncode:raise SystemExit(proc.returncode)
        if test and len(flags)>1:raise SystemExit(0)
        subprocess.run([*cmd,'Audit194.py'],cwd=stage,check=True)
        if not test:
            for name in ['Checked194.json','Verified194.log']:
                old=here/name
                if save:
                    with old.open('xb') as out:out.write((stage/name).read_bytes())
                elif old.read_bytes()!=(stage/name).read_bytes():
                    raise ValueError('replay differs from original '+name)
