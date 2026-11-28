"""Create and verify a recoverable research snapshot without altering existing ones."""
from datetime import datetime, timezone
from hashlib import sha256
import json
from pathlib import Path
from tempfile import NamedTemporaryFile
from uuid import uuid4
from zipfile import ZIP_DEFLATED, ZipFile


def snapshot(root):
    dest = root / "checkpoints"
    dest.mkdir(exist_ok=True)
    skip = {".git", ".lake", "__pycache__", "checkpoints"}
    files = sorted(p for p in root.rglob("*") if p.is_file()
                   and not skip.intersection(p.relative_to(root).parts))
    timestamp = datetime.now(timezone.utc)
    final = dest / f"ising3d-{timestamp:%Y%m%dT%H%M%SZ}-{uuid4().hex[:8]}.zip"
    manifest = {}
    with NamedTemporaryFile(dir=dest, suffix=".partial", delete=False) as handle:
        partial = Path(handle.name)
    try:
        with ZipFile(partial, "w", compression=ZIP_DEFLATED) as archive:
            for p in files:
                name = p.relative_to(root).as_posix()
                data = p.read_bytes()
                manifest[name] = sha256(data).hexdigest()
                archive.writestr(name, data)
            archive.writestr("SHA256SUMS.json", json.dumps(manifest, indent=2))
        with ZipFile(partial) as archived:
            recorded = json.loads(archived.read("SHA256SUMS.json"))
            if set(archived.namelist()) != set(recorded) | {"SHA256SUMS.json"}:
                raise ValueError("Archive contents differ from manifest")
            for name, digest in recorded.items():
                if sha256(archived.read(name)).hexdigest() != digest:
                    raise ValueError(f"Archive verification failed for {name}")
                if sha256((root/name).read_bytes()).hexdigest() != digest:
                    raise ValueError(f"Source changed while archiving: {name}")
        partial.rename(final)
        print(f"{final} ({len(files)} files, {sum(n.endswith('.lean') for n in manifest)} Lean sources)")
    finally:
        partial.unlink(missing_ok=True)


if __name__ == "__main__":
    snapshot(Path(__file__).resolve().parent)
