"""Replay the round's Lean sources with the installed, read-only Lean 4.8 cache."""
from pathlib import Path
import hashlib
import os
import subprocess
import tempfile

project = Path(__file__).resolve().parent
cache = Path(tempfile.gettempdir())
lean = Path(os.getenv("ISING_LEAN", cache / "IsingLean480/lean-4.8.0-windows/bin/lean.exe"))
lake = Path(os.getenv("ISING_MATHLIB", cache / "ising-mathlib4-v4.8.0")) / ".lake"
out = Path(os.getenv("ISING_BUILD135", project.anchor + "Temp/ising135-lean"))
out.mkdir(parents=True, exist_ok=True)
libraries = [out, cache / "ising-replay131-v1/lib", lake / "build/lib",
             *sorted((lake / "packages").glob("*/.lake/build/lib"))]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libraries)),
           TMP=str(out), TEMP=str(out))
sources = [project / "PortInverse134.lean", *sorted(project.glob("*135*.lean"))]
with (project / "Verify135.log").open("w", encoding="utf-8") as log:
    log.write(subprocess.check_output([lean, "--version"], text=True, env=env))
    for source in sources:
        result = subprocess.run([lean, "-j", "1", "-o", out / (source.stem + ".olean"),
                                 source.name], cwd=project, env=env,
                                capture_output=True, encoding="utf-8")
        output = result.stdout + result.stderr
        digest = hashlib.sha256(source.read_bytes()).hexdigest()
        label = f"{source.name} exit={result.returncode} sha256={digest}"
        print(label, flush=True)
        log.write(label + "\n" + output)
        log.flush()
        if result.returncode or "sorryAx" in output or "uses 'sorry'" in output:
            raise RuntimeError(output)
