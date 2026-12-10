"""Recheck the new standalone Lean modules using the existing local Lean 4.8 cache."""
from pathlib import Path
import hashlib
import os
import subprocess
import tempfile


project = Path(__file__).resolve().parent
cache = Path(tempfile.gettempdir())
lean = Path(os.getenv("ISING_LEAN", cache / "IsingLean480/lean-4.8.0-windows/bin/lean.exe"))
mathlib = Path(os.getenv("ISING_MATHLIB", cache / "ising-mathlib4-v4.8.0"))
lake = mathlib / ".lake"
libs = [lake / "build/lib", *sorted((lake / "packages").glob("*/.lake/build/lib"))]
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)))
names = "PortSubsetTransfer FirstPoleAlgebra FirstPoleTail ModFourPairing CliffordFrontier CliffordGramBound PortHankel133 HopSupport133 HardCoreFront133".split()
with (project / "Verify133.log").open("w", encoding="utf8") as log:
    log.write(subprocess.check_output([lean, "--version"], text=True))
    for name in names:
        path = project / (name + ".lean")
        result = subprocess.run([lean, "-j", "1", path.name], cwd=project, env=env,
                                capture_output=True, encoding="utf8")
        output = result.stdout + result.stderr
        log.write(f"{name} exit={result.returncode} sha256={hashlib.sha256(path.read_bytes()).hexdigest()}\n")
        log.write(output)
        log.flush()
        if result.returncode or "sorryAx" in output or "uses 'sorry'" in output:
            raise RuntimeError(output)
