"""Optional low-memory single-process Lean replay for this round.
Hold the same serialization lock. Cap our own child processes in a new Windows
Job Object. Never touch an existing application's process or system settings.
"""
import ctypes as c
from ctypes import wintypes as w
from pathlib import Path
import msvcrt, subprocess, sys, time
k=c.WinDLL("kernel32", use_last_error=True)
S=c.c_size_t
class Basic(c.Structure):
    _fields_=[('perproc',c.c_longlong),('perjob',c.c_longlong),
              ('flags',w.DWORD),('minset',S),('maxset',S),('active',w.DWORD),
              ('affinity',S),('priority',w.DWORD),('scheduling',w.DWORD)]
class Limits(c.Structure):
    _fields_=[('basic',Basic),('io',c.c_ulonglong*6),
              ('mem',S),('jobmem',S),('peak',S),('jobpeak',S)]
def call(name,result,*args):
    f=getattr(k,name)
    f.restype=result
    f.argtypes=list(args)
    return f
newjob=call('CreateJobObjectW',w.HANDLE,w.LPVOID,w.LPCWSTR)
setinfo=call('SetInformationJobObject',w.BOOL,w.HANDLE,c.c_int,w.LPVOID,w.DWORD)
query=call('QueryInformationJobObject',w.BOOL,w.HANDLE,c.c_int,w.LPVOID,w.DWORD,w.LPVOID)
assign=call('AssignProcessToJobObject',w.BOOL,w.HANDLE,w.HANDLE)
me=call('GetCurrentProcess',w.HANDLE)
mem=call('GlobalMemoryStatusEx',w.BOOL,w.LPVOID)
def check(x):
    if not x:
        raise c.WinError(c.get_last_error())
def headroom():
    s=(c.c_ulonglong*8)()
    s[0]=c.sizeof(s)
    check(mem(c.byref(s)))
    return s[4]//(1<<20)
def main():
    path=Path(__file__).parent/'checkpoints'/'lean_serial.lock'
    with path.open('a+b') as f:
        if not path.stat().st_size:
            f.write(b'0')
            f.flush()
        f.seek(0)
        msvcrt.locking(f.fileno(),msvcrt.LK_LOCK,1)
        try:
            for _ in range(120):
                size=headroom()
                if size>=290:
                    break
                time.sleep(.45)
            if size<290:
                print('Lean pending: insufficient reserve for capped process',size,'MiB')
                return 75
            job=newjob(None,None)
            check(job)
            lim=Limits()
            lim.basic.flags=0x100
            lim.mem=min(320,size-112)*(1<<20)
            check(setinfo(job,9,c.byref(lim),c.sizeof(lim)))
            check(assign(job,me()))
            proc=subprocess.run(sys.argv[1:])
            if proc.returncode:
                check(query(job,9,c.byref(lim),c.sizeof(lim),None))
                print('child status',proc.returncode,'peak',lim.peak//(1<<20),'limit',lim.mem//(1<<20))
            return proc.returncode
        finally:
            f.seek(0)
            msvcrt.locking(f.fileno(),msvcrt.LK_UNLCK,1)
if __name__=='__main__':
    sys.exit(main())
