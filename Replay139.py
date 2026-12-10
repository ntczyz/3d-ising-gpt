"""Replay the finite certificates with the previously installed Lean 4.8 tree."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

import Verify136 as lean


def main():
    root = Path(__file__).resolve().parent
    rc, version = lean.run([lean.compiler, "--version"], root)
    if rc or "4.8.0" not in version:
        raise RuntimeError(version)
    audit = {}
    for source in sorted(root.glob("*139.lean")):
        module = source.stem
        code = source.read_text(encoding="utf-8-sig")
        actual = re.sub(r"/-[\s\S]*?-/|--[^\n]*", "", code)
        if re.search(r"\b(sorry|admit|axiom)\b", actual):
            raise ValueError(f"Unexpected declaration in {source.name}")
        rc, output = lean.run([lean.compiler, "-j", "1", "-o",
                               lean.objects / (module+".olean"), source.name], root)
        if rc or "sorryAx" in output or "error:" in output:
            raise RuntimeError(module+"\n"+output)
        (root / (module+".log")).write_text(output, encoding="utf-8")
        audit[module] = dict(sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                             native_decide="Lean.ofReduceBool" in output)
        print(module, flush=True)
    checks = {}
    for name in ("Defect139", "PairCorrection139", "BulkFour139", "PathCaps139", "FluxCaps139",
                 "AllSeams139", "Profile139", "SixthSeams139"):
        result = subprocess.run([sys.executable, name+".py"], cwd=root, check=True,
                                capture_output=True, encoding="utf-8", errors="replace")
        checks[name] = result.stdout.strip()
        print(name, flush=True)
    (root/"Checked139.json").write_text(json.dumps(dict(lean=version.strip(), modules=audit,
        exact_programs=checks), ensure_ascii=False, indent=2)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
