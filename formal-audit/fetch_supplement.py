import json, time, urllib.request, urllib.parse, pathlib, re
import xml.etree.ElementTree as ET

OUT = pathlib.Path(__file__).resolve().parent
NS = {"a": "http://www.w3.org/2005/Atom", "arx": "http://arxiv.org/schemas/atom"}
IDS = ["2612.02396","2610.20701","2611.16943","2611.31872","2611.37518","2610.17797",
       "1209.3247","2412.10412","2606.18635","2611.35889","2601.10749","2512.16935",
       "2501.01997","2402.18531","1912.02694","1707.00520"]
url = "https://export.arxiv.org/api/query?" + urllib.parse.urlencode({"id_list": ",".join(IDS), "max_results": 50})
for attempt in range(4):
    try:
        raw = urllib.request.urlopen(url, timeout=60).read(); break
    except Exception as e:
        print("retry", e); time.sleep(5)
root = ET.fromstring(raw)
entries = []
for e in root.findall("a:entry", NS):
    def txt(tag):
        x = e.find(tag, NS); return re.sub(r"\s+", " ", x.text).strip() if x is not None and x.text else ""
    entries.append({
        "arxiv": e.find("a:id", NS).text.split("/abs/")[-1],
        "title": txt("a:title"), "summary": txt("a:summary"),
        "published": e.find("a:updated", NS).text[:10],
        "authors": "; ".join(a.find("a:name", NS).text for a in e.findall("a:author", NS)),
        "cats": "; ".join(c.get("term") for c in e.findall("a:category", NS)),
        "journal_ref": txt("arx:journal_ref"), "comment": txt("arx:comment"),
    })
(OUT / "corpus_supplement.json").write_text(json.dumps(entries, ensure_ascii=False, indent=1), encoding="utf-8")
print("supplement entries:", len(entries))
