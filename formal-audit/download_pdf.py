import json, pathlib, time, urllib.request, hashlib, random, sys

ROOT = pathlib.Path(__file__).resolve().parent
rows = json.loads((ROOT / "corpus_classified.json").read_text(encoding="utf-8"))
order = {"甲": 0, "乙": 1, "丙": 2}
rows.sort(key=lambda r: (order[r["tier"]], r["published"]), reverse=False)
rows.sort(key=lambda r: (order[r["tier"]],), reverse=False)

FOLDER = {"甲": "tierA_claimed_solutions", "乙": "tierB_rigorous_results", "丙": "tierC_numerical_methods"}
manifest = ROOT / "pdf_manifest.jsonl"
done = set()
if manifest.exists():
    for line in manifest.read_text(encoding="utf-8").splitlines():
        try:
            d = json.loads(line)
            if d.get("status") == "ok":
                done.add(d["arxiv"])
        except Exception:
            pass
print("already ok:", len(done), flush=True)

def safe(name):
    return name.replace("/", "_").replace("\\", "_")

for i, r in enumerate(rows, 1):
    aid = r["arxiv"]; tier = r["tier"]
    if aid in done:
        continue
    d = ROOT / FOLDER[tier] / "pdf"
    d.mkdir(parents=True, exist_ok=True)
    path = d / (safe(aid) + ".pdf")
    if path.exists() and path.stat().st_size > 10000 and path.read_bytes()[:4] == b"%PDF":
        continue
    url = "https://arxiv.org/pdf/" + aid
    ok = False
    for attempt in range(1, 6):
        try:
            req = urllib.request.Request(url, headers={
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120 Safari/537.36",
                "Accept": "application/pdf,*/*"})
            with urllib.request.urlopen(req, timeout=90) as resp:
                data = resp.read()
            if not data.startswith(b"%PDF"):
                raise RuntimeError("not a PDF, len=%d" % len(data))
            path.write_bytes(data)
            rec = {"arxiv": aid, "tier": tier, "path": str(path), "size": len(data),
                   "sha256": hashlib.sha256(data).hexdigest(), "status": "ok",
                   "time": time.strftime("%Y-%m-%d %H:%M:%S")}
            manifest.open("a", encoding="utf-8").write(json.dumps(rec, ensure_ascii=False) + "\n")
            ok = True
            break
        except Exception as e:
            code = getattr(e, "code", None)
            wait = 30 if code in (429, 403, 503) else 8
            print(f"[{i}/{len(rows)}] {aid} attempt {attempt} failed: {e}; wait {wait}s", flush=True)
            time.sleep(wait * attempt)
    if not ok:
        rec = {"arxiv": aid, "tier": tier, "status": "fail", "time": time.strftime("%Y-%m-%d %H:%M:%S")}
        manifest.open("a", encoding="utf-8").write(json.dumps(rec, ensure_ascii=False) + "\n")
    if i % 20 == 0:
        print(f"[{i}/{len(rows)}] done", flush=True)
    time.sleep(3 + random.random())
print("ALL DONE", flush=True)
