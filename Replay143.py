"""Recompile the round and record hashes and the kernel/native trust boundaries."""
import hashlib
import json
import re
import sys
from pathlib import Path
from subprocess import check_call

import Verify136 as lean


def main():
    root=Path(__file__).resolve().parent
    rc,version=lean.run([lean.compiler,"--version"],root)
    assert rc==0 and "4.8.0" in version
    targets=sorted(root.glob("*143.lean"))
    checked={}
    def verify(path):
        if path.name in checked:
            return
        body=path.read_text(encoding="utf-8-sig")
        for dep in re.findall(r"^import\s+([\w.]+)",body,re.MULTILINE):
            local=root/(dep+".lean")
            if local.is_file():
                verify(local)
        assert not re.search(r"\b(sorry|axiom|admit)\b",re.sub(r"/-[\s\S]*?-/|--[^\n]*","",body))
        rc,out=lean.run([lean.compiler,"-j","1","-o",lean.objects/(path.stem+".olean"),path.name],root)
        if rc or "error:" in out or "sorryAx" in out:
            raise RuntimeError(out.encode("ascii","backslashreplace").decode())
        checked[path.name]=dict(sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                                axioms_printed=out.count("depends on axioms"),
                                native="Lean.ofReduceBool" in out)
        print(path.name,flush=True)
    for module in targets:
        verify(module)
    for name in ("Corridor143","OddSpine143","MultiScale143"):
        check_call([sys.executable,name+".py"],cwd=root)
    (root/"Checked143.json").write_text(json.dumps(dict(compiler=version.strip(),
        targets=[p.name for p in targets],verified=checked),indent=2)+"\n",encoding="utf-8")


if __name__=="__main__":
    main()
