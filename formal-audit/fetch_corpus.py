import json, time, urllib.request, urllib.parse, pathlib, re, csv, sys
import xml.etree.ElementTree as ET

OUT = pathlib.Path(__file__).resolve().parent
NS = {"a": "http://www.w3.org/2005/Atom", "arx": "http://arxiv.org/schemas/atom"}
QUERY = 'abs:"Ising" AND abs:"three-dimensional"'
BASE = "https://export.arxiv.org/api/query?"

def fetch(start, maxr):
    q = urllib.parse.urlencode({
        "search_query": QUERY, "start": start, "max_results": maxr,
        "sortBy": "submittedDate", "sortOrder": "descending"})
    url = BASE + q
    for attempt in range(4):
        try:
            with urllib.request.urlopen(url, timeout=60) as r:
                return r.read()
        except Exception as e:
            print("retry", attempt, e, flush=True)
            time.sleep(5)
    raise RuntimeError("fetch failed " + url)

entries = []
total = None
start = 0
while True:
    raw = fetch(start, 100)
    root = ET.fromstring(raw)
    if total is None:
        total = int(root.find("{http://a9.com/-/spec/opensearch/1.1/}totalResults").text)
    es = root.findall("a:entry", NS)
    if not es:
        break
    for e in es:
        d = {
            "arxiv": e.find("a:id", NS).text.split("/abs/")[-1],
            "title": re.sub(r"\s+", " ", e.find("a:title", NS).text).strip(),
            "summary": re.sub(r"\s+", " ", e.find("a:summary", NS).text).strip(),
            "published": e.find("a:updated", NS).text[:10],
            "authors": "; ".join(a.find("a:name", NS).text for a in e.findall("a:author", NS)),
            "cats": "; ".join(c.get("term") for c in e.findall("a:category", NS)),
        }
        jr = e.find("arx:journal_ref", NS)
        d["journal_ref"] = jr.text.strip() if jr is not None and jr.text else ""
        cm = e.find("arx:comment", NS)
        d["comment"] = re.sub(r"\s+", " ", cm.text).strip() if cm is not None and cm.text else ""
        entries.append(d)
    print("got", len(entries), "/", total, flush=True)
    start += len(es)
    if start >= total:
        break
    time.sleep(3)

# dedupe by arxiv id (keeping first)
seen = {}
for d in entries:
    seen.setdefault(d["arxiv"], d)
entries = list(seen.values())
(OUT / "corpus_raw.json").write_text(json.dumps(entries, ensure_ascii=False, indent=1), encoding="utf-8")
print("saved entries:", len(entries), "total reported:", total)
