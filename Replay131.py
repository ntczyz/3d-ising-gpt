"""Replay a research round with a private build and content-checked incremental retries."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
from pathlib import Path
from tempfile import gettempdir
import argparse
import json
import os
import re
import subprocess
import sys


def digest(data):
    return sha256(data).hexdigest()


def main():
    sys.stdout.reconfigure(encoding="utf8", errors="replace")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--round", type=int, default=131, dest="round_number")
    args = parser.parse_args()
    project = Path(__file__).resolve().parent
    temp = Path(gettempdir())
    lean = temp / "IsingLean480/lean-4.8.0-windows/bin/lean.exe"
    mathlib = temp / "ising-mathlib4-v4.8.0"
    work = temp / "ising-replay131-v1"
    src = work / "src"
    lib = work / "lib"
    src.mkdir(parents=True, exist_ok=True)
    lib.mkdir(exist_ok=True)
    lake = mathlib / ".lake"
    libs = [lib, lake / "build/lib", *(p / "build/lib" for p in (lake / "packages").glob("*/.lake"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)))
    version = subprocess.check_output([lean, "--version"], encoding="utf8").strip()
    chain = digest(lean.read_bytes()) + digest((mathlib / "lake-manifest.json").read_bytes())
    manifest = work / "verified.json"
    saved = json.loads(manifest.read_text("utf8")) if manifest.exists() else {}

    while True:
        contents = {p.stem: p.read_bytes() for p in project.glob("*.lean")}
        fixtures = {p.name: p.read_bytes() for p in project.iterdir()
                    if p.is_file() and p.suffix in {".csv", ".dat", ".txt"}}
        for name, data in fixtures.items():
            (src / name).write_bytes(data)
        fixture_key = digest("".join(n + digest(data) for n, data in sorted(fixtures.items())).encode())
        suffix = str(args.round_number)
        targets = {n for n in contents if n.endswith(suffix)}
        if not targets:
            parser.error(f"No Lean modules ending in {suffix}")
        deps, keys = {}, {}

        def visit(n):
            if n not in keys:
                imports = re.findall(r"^import\s+([^\r\n]+)", contents[n].decode("utf-8-sig"), re.M)
                deps[n] = {m for line in imports for m in line.split() if m in contents}
                uses_data = any(marker in contents[n] for marker in [b"readFile", b"include_str", b"include_bin"])
                keys[n] = digest((chain + (fixture_key if uses_data else "") + digest(contents[n]) +
                                  "".join(visit(m) for m in sorted(deps[n]))).encode())
            return keys[n]

        for n in targets:
            visit(n)
        done, messages = set(), {}
        for n, key in keys.items():
            out = lib / f"{n}.olean"
            last = saved.get(n, {})
            if last.get("key") == key and out.exists() and digest(out.read_bytes()) == last["olean"]:
                done.add(n)
                messages[n] = last["output"]
        initial = len(done)
        todo = set(keys) - done
        for n in todo:
            (src / f"{n}.lean").write_bytes(contents[n])

        def compile_one(n):
            out = lib / f"{n}.olean"
            result = subprocess.run([lean, "-j", "1", "-o", out, f"{n}.lean"], cwd=src, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            return result.returncode, result.stdout.decode("utf8", "replace").strip()

        active = {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while todo or active:
                ready = sorted(n for n in todo if deps[n] <= done)
                for n in ready[:max(0, args.jobs - len(active))]:
                    active[pool.submit(compile_one, n)] = n
                    todo.remove(n)
                if not active:
                    break
                for task in wait(active, return_when=FIRST_COMPLETED).done:
                    n = active.pop(task)
                    code, messages[n] = task.result()
                    if code:
                        print(f"{n} exit={code}\n{messages[n]}", flush=True)
                    else:
                        done.add(n)
                        saved[n] = dict(key=keys[n], olean=digest((lib / f"{n}.olean").read_bytes()),
                                        output=messages[n])
                        manifest.write_text(json.dumps(saved), encoding="utf8")
        if any((project / f"{n}.lean").read_bytes() != contents[n] for n in keys) or (
            {p.stem for p in project.glob(f"*{suffix}.lean")} != targets
        ) or any((project / n).read_bytes() != data for n, data in fixtures.items()):
            continue
        status = f"{len(targets)} round-{suffix} targets; {len(done)}/{len(keys)} local modules verified"
        lines = [version, status, "Private dependency-ordered replay. Compiled snapshots match current source SHA-256."]
        for n in sorted(done):
            lines.append(f"{n}.lean exit=0 sha256={digest(contents[n])}")
            if messages[n]:
                lines.append(messages[n])
        for n in sorted(set(keys)-done):
            lines.append(f"{n}: failed or waiting for a dependency\n{messages.get(n, '')}")
        (project / f"Verify{suffix}.log").write_text("\n".join(lines)+"\n", encoding="utf8")
        print(f"{status} ({initial} already replayed in this private build)", flush=True)
        return int(done != set(keys))


if __name__ == "__main__":
    raise SystemExit(main())
