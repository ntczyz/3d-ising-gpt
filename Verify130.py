"""Rebuild this round and every local Lean module it imports, in dependency order."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory, gettempdir
import argparse
import os
import re
import subprocess
import sys


def main():
    temp = Path(gettempdir())
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=Path, default=temp / "IsingLean480/lean-4.8.0-windows/bin/lean.exe")
    parser.add_argument("--mathlib", type=Path, default=temp / "ising-mathlib4-v4.8.0")
    parser.add_argument("--jobs", type=int, default=3)
    parser.add_argument("--round", type=int, default=130, dest="round_number")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    sources = {p.stem: p for p in root.glob("*.lean")}
    deps = {}
    hashes = {}

    def visit(name):
        if name in deps:
            return
        data = sources[name].read_bytes()
        hashes[name] = sha256(data).hexdigest()
        imports = re.findall(r"^import\s+([^\r\n]+)", data.decode("utf-8-sig"), re.M)
        deps[name] = {m for line in imports for m in line.split() if m in sources}
        for module in deps[name]:
            visit(module)

    round_suffix = str(args.round_number)
    targets = sorted(name for name in sources if name.endswith(round_suffix))
    if not targets:
        parser.error(f"no modules found for round {round_suffix}")
    for target in targets:
        visit(target)
    lake = args.mathlib / ".lake"
    libraries = [lake / "build/lib", *(p / "build/lib" for p in (lake / "packages").glob("*/.lake"))]
    version = subprocess.check_output([args.lean, "--version"], encoding="utf8").strip()
    passed = set()
    reports = {}
    with TemporaryDirectory(prefix=f"ising-verify{round_suffix}-") as build:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([build, *map(str, libraries)]))

        def compile_module(name):
            result = subprocess.run(
                [args.lean, "-o", str(Path(build) / (name + ".olean")), str(sources[name])],
                cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            output = result.stdout.decode("utf8", errors="replace").strip()
            if sha256(sources[name].read_bytes()).hexdigest() != hashes[name]:
                raise RuntimeError(f"{name} changed during its build")
            return result.returncode, output

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            todo = set(deps)
            active = {}
            while True:
                if not todo and not active:
                    additions = [p for p in root.glob(f"*{round_suffix}.lean") if p.stem not in deps]
                    if not additions:
                        break
                    for path in additions:
                        sources[path.stem] = path
                        targets.append(path.stem)
                        visit(path.stem)
                    todo.update(set(deps) - reports.keys())
                for name in sorted(todo):
                    if deps[name] <= passed:
                        active[pool.submit(compile_module, name)] = name
                        todo.remove(name)
                if not active:
                    break
                for future in wait(active, return_when=FIRST_COMPLETED).done:
                    name = active.pop(future)
                    code, output = future.result()
                    reports[name] = f"{name}.lean exit={code} sha256={hashes[name]}" + ("\n"+output if output else "")
                    if code == 0:
                        passed.add(name)
                    else:
                        print(reports[name], flush=True)
    missing = sorted(set(deps) - passed)
    count = f"{len(targets)} round-{round_suffix} files, {len(deps)} including all local dependencies, {len(passed)} passed"
    lines = [version, count, *(reports[n] for n in sorted(reports))]
    if missing:
        lines.append("Failed or dependent on failed modules: " + ", ".join(missing))
    (root / f"Verify{round_suffix}.log").write_text("\n".join(lines) + "\n", encoding="utf8")
    print(count)
    return int(bool(missing))


if __name__ == "__main__":
    sys.exit(main())
