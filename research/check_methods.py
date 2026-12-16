"""Small verification of two comparisons, independent of the research modules."""
from pathlib import Path
import hashlib,os,sys,tempfile
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent))
p=here/'CompareMethods.lean'
out=here/'CompareMethods.log'
with tempfile.TemporaryDirectory(prefix='ising-methods') as d:
    os.environ['ISING_REPLAY_DIR']=d
    import Verify136 as l
    l.env['LEAN_PATH']=os.pathsep.join(map(str,[l.objects,'E:/Temp/ising147-analysis/lib',*l.paths[3:]]))
    rc,msg=l.run([l.compiler,'-j','1','-s','4096',str(p)],l.root)
    if rc or any(t in msg for t in ('error:', 'warning:', 'sorryAx', 'native_decide')) or msg.count('depends on axioms')!=4:
        print(msg)
        raise SystemExit(1)
    result='sha256 '+hashlib.sha256(p.read_bytes()).hexdigest()+'\n'+msg.replace('\r\n','\n')
    if sys.argv[1:]==['--record']:
        with out.open('xb') as f:f.write(result.encode())
    if result.encode()!=out.read_bytes():raise ValueError('different replay')
    print(result)
