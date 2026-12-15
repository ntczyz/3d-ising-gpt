import json, pathlib, time, urllib.request, hashlib, threading, sys
import concurrent.futures as cf

ROOT = pathlib.Path(__file__).resolve().parent
rows = json.loads((ROOT / "corpus_classified.json").read_text(encoding="utf-8"))
FOLDER = {"甲": "tierA_claimed_solutions", "乙": "tierB_rigorous_results", "丙": "tierC_numerical_methods"}
manifest = ROOT / "pdf_manifest.jsonl"
lock = threading.Lock()
last_start = [0.0]

def safe(name): return name.replace("/", "_").replace("\\", "_")

ok_ids = set()
if manifest.exists():
    for line in manifest.read_text(encoding="utf-8").splitlines():
        try:
            d = json.loads(line)
            if d.get("status") == "ok": ok_ids.add(d["arxiv"])
        except Exception: pass

pending = [r for r in rows if r["arxiv"] not in ok_ids]
print("ok:", len(ok_ids), "pending:", len(pending), flush=True)

def fetch_one(r):
    aid, tier = r["arxiv"], r["tier"]
    path = ROOT / FOLDER[tier] / "pdf" / (safe(aid) + ".pdf")
    if path.exists() and path.stat().st_size > 10000 and path.read_bytes()[:4] == b"%PDF":
        with lock:
            manifest.open("a", encoding="utf-8").write(json.dumps(
                {"arxiv": aid, "tier": tier, "path": str(path), "size": path.stat().st_size,
                 "status": "ok", "note": "pre-existing"}, ensure_ascii=False) + "\n")
        return True
    path.parent.mkdir(parents=True, exist_ok=True)
    url = "https://arxiv.org/pdf/" + aid
    for attempt in range(5):
        with lock:
            now = time.time()
            wait = 10.0 - (now - last_start[0])
            if wait > 0: time.sleep(wait)
            last_start[0] = time.time()
        try:
            req = urllib.request.Request(url, headers={
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120 Safari/537.36",
                "Accept": "application/pdf,*/*"})
            with urllib.request.urlopen(req, timeout=600) as resp:
                data = resp.read()
            if not data.startswith(b"%PDF"):
                raise RuntimeError("not pdf")
            path.write_bytes(data)
            rec = {"arxiv": aid, "tier": tier, "path": str(path), "size": len(data),
                   "sha256": hashlib.sha256(data).hexdigest(), "status": "ok",
                   "time": time.strftime("%Y-%m-%d %H:%M:%S")}
            with lock:
                manifest.open("a", encoding="utf-8").write(json.dumps(rec, ensure_ascii=False) + "\n")
            return True
        except Exception as e:
            code = getattr(e, "code", None)
            if code in (404, 400, 410):
                break
            time.sleep((120 if code in (429, 403, 503) else 15) * (attempt + 1))
    rec = {"arxiv": aid, "tier": tier, "status": "fail", "time": time.strftime("%Y-%m-%d %H:%M:%S")}
    with lock:
        manifest.open("a", encoding="utf-8").write(json.dumps(rec, ensure_ascii=False) + "\n")
    return False

done = 0; good = 0
t0 = time.time()
with cf.ThreadPoolExecutor(max_workers=1) as ex:
    futs = {ex.submit(fetch_one, r): r for r in pending}
    for fut in cf.as_completed(futs):
        done += 1
        try:
            if fut.result(): good += 1
        except Exception: pass
        if done % 25 == 0:
            rate = done / max(1e-9, time.time() - t0)
            print(f"done {done}/{len(pending)} good={good} rate={rate:.2f}/s eta_min={(len(pending)-done)/max(rate,1e-9)/60:.0f}", flush=True)
print("ALL DONE good=", good, "of", len(pending), flush=True)
