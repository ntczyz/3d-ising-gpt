"""Fresh replay of round 136 from project sources using the installed Lean 4.8 cache."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

root = Path(__file__).resolve().parent
cache = Path(os.environ.get("ISING_LEAN_CACHE", os.environ["TEMP"]))
scratch = Path(os.environ.get("ISING_REPLAY_DIR", "E:/Temp/ising-replay136"))
mathlib = cache / "ising-mathlib4-v4.8.0"
lake = mathlib / ".lake"
compiler = cache / "IsingLean480/lean-4.8.0-windows/bin/lean.exe"
objects = scratch/"lib"
objects.mkdir(parents=True,exist_ok=True)
overlay = Path(os.environ.get("ISING_MATHLIB_OVERLAY", "E:/Temp/ising136-mathlib/lib"))
paths = [objects, overlay, lake/"build/lib"]
paths.extend(p/".lake/build/lib" for p in (lake/"packages").iterdir() if p.is_dir())
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,paths)), TEMP=str(scratch), TMP=str(scratch))


def run(cmd, cwd):
    done = subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    return done.returncode,done.stdout.decode("utf-8",errors="replace")

def prepare_central():
    """Lean resolves a package root as one tree. Overlay just this missing module."""
    rel = Path("Mathlib/Data/Nat/Choose/Central.olean")
    if any((p/rel).is_file() for p in paths):
        return
    original = lake/"build/lib"
    for depth in range(1,len(rel.parts)):
        branch = Path(*rel.parts[:depth])
        directory = overlay/branch
        directory.mkdir(parents=True,exist_ok=True)
        for item in (original/branch).iterdir():
            destination = directory/item.name
            if item.name == rel.parts[depth] or destination.exists():
                continue
            if item.is_dir():
                if os.name == "nt":
                    subprocess.run(["cmd","/d","/c","mklink","/J",str(destination),str(item)],
                                   check=True,stdout=subprocess.DEVNULL)
                else:
                    destination.symlink_to(item,target_is_directory=True)
            elif item.suffix == ".olean":
                shutil.copy2(item,destination)
    code,output = run([compiler,"-j","1","-o",overlay/rel,rel.with_suffix(".lean")],mathlib)
    if code:
        raise SystemExit(output)


def main():
    code,version = run([compiler,"--version"],root)
    if code or "4.8.0" not in version:
        raise SystemExit(version)
    prepare_central()
    targets = sys.argv[1:] or [p.stem for p in sorted(root.glob("*136*.lean"))]
    report = "Verify136-supplemental" if sys.argv[1:] else "Verify136"
    if not all((root/(s+".lean")).exists() and re.fullmatch(r"\w+",s) for s in targets):
        raise SystemExit("Expected local Lean module names")
    finished = {}
    log = [version.strip()]

    def verify(name):
        if name in finished:
            return
        src = root/(name+".lean")
        body = src.read_text(encoding="utf-8-sig")
        for dep in re.findall(r"^import\s+([\w.]+)",body,re.MULTILINE):
            if (root/(dep+".lean")).exists():
                verify(dep)
        rc,output = run([compiler,"-j","1","-o",objects/(name+".olean"),src.name],root)
        log.append(f"\n{name}  exit={rc}\n{output}")
        (root/(report+".log")).write_text("\n".join(log),encoding="utf-8")
        if rc or "sorryAx" in output or re.search(r"\b(sorry|admit|axiom)\b",re.sub(r"/-[\s\S]*?-/|--[^\n]*","",body)):
            raise SystemExit(f"Failed audit in {name}. See Verify136.log")
        finished[name] = {"sha256":hashlib.sha256(src.read_bytes()).hexdigest(),
                          "uses_native_decision":"Lean.ofReduceBool" in output}
        print(name,flush=True)

    for name in targets:
        verify(name)
    (root/(report+".json")).write_text(json.dumps({"lean":version.strip(),"targets":targets,
          "source_dependencies_and_targets":finished},indent=2)+"\n",encoding="utf-8")


if __name__ == "__main__":
    main()
