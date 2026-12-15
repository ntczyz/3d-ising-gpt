import json, pathlib, csv, re

OUT = pathlib.Path(__file__).resolve().parent
data = json.loads((OUT / "corpus_raw.json").read_text(encoding="utf-8"))

NEG = ["no exact solution", "not exactly solvable", "no closed-form", "no closed form",
       "without exact solution", "exact solutions are known", "only in two dimensions",
       "exactly solvable in two", "no exact solutions", "not known", "remains open",
       "remains unsolved", "no known exact"]

def norm(e):
    t = e["title"].lower()
    s = e["summary"].lower()
    return t, s

def classify(e):
    t, s = norm(e)
    text = t + " " + s
    authors = e["authors"].lower()
    flags = []
    # scope flags
    two_d = (("two-dimensional" in t or "2d" in t or "2-dimensional" in t)
             and ("three-dimensional" not in t and "3d" not in t))
    quantum = ("transverse field" in text or "transverse-field" in text or "quantum ising" in text)
    if two_d:
        flags.append("2D")
    if quantum:
        flags.append("quantum")
    # --- tier A: claimed exact solution ---
    claim_title = any(k in t for k in [
        "exact solution", "exact solutions", "exact partition", "exact expression",
        "closed-form", "closed form", "conjectures on exact", "exactly solved",
    ])
    claim_abs = any(k in s for k in [
        "exact solution of the three-dimensional ising", "exact solution for the three-dimensional ising",
        "exact solution to the three-dimensional ising", "exact solution of the 3d ising",
        "exact solution for the 3d ising", "exact solution to the 3d ising",
        "we solve the three-dimensional ising", "exactly solve the three-dimensional ising",
        "we present an exact solution", "exact partition function of the three-dimensional ising",
    ])
    neg = any(k in text for k in NEG)
    three_d = ("three-dimensional" in text or "3d" in text)
    known = ("zhang" in authors or "kocharovsky" in authors or "wei" in authors
             or "liivand" in authors or "szasz" in authors)
    if (claim_title or claim_abs) and three_d and not (neg and not known):
        if not (two_d or quantum):
            return "甲", "title/abstract claims exact solution of 3D Ising" + ("; known author" if known else ""), flags
    if known and three_d and ("exact" in text) and not (two_d or quantum):
        return "甲", "known exact-solution author with exact claim", flags
    if "conjectures on exact solution" in t:
        return "甲", "conjecture/exact-solution claim", flags
    if "comment on" in t and "exact solution" in t:
        return "甲", "comment on exact-solution claim", flags
    if "reply to comment" in t and "exact solution" in t:
        return "甲", "reply on exact-solution claim", flags
    # --- tier B: rigorous ---
    rigorous = [k for k in ["we prove", "we rigorously", "rigorous", "rigorously", "theorem",
                            "we establish", "scaling limit", "certified", "computer-assisted proof",
                            "rigorous bounds", "exact bounds", "differential transcendence",
                            "non-holonomic", "is proved", "proof of", "mathematically"]
                if k in text]
    if rigorous and not two_d:
        return "乙", "rigorous/proof signals: " + ",".join(rigorous[:3]), flags
    if two_d:
        return "丙", "2D study (out of scope)", flags
    if quantum:
        return "丙", "quantum Ising (out of scope)", flags
    return "丙", "no exact-solution claim / no rigorous-proof signal", flags

rows = []
for e in data:
    tier, reason, flags = classify(e)
    e2 = dict(e)
    e2["tier"] = tier
    e2["tier_reason"] = reason
    e2["flags"] = "; ".join(flags)
    rows.append(e2)

from collections import Counter
print(Counter(r["tier"] for r in rows))
print("--- A list ---")
for r in rows:
    if r["tier"] == "甲":
        print(r["arxiv"], "|", r["published"], "|", r["title"][:120], "|", r["tier_reason"])
print("--- B count ---")
print(sum(1 for r in rows if r["tier"] == "乙"))

cols = ["arxiv", "title", "published", "authors", "tier", "tier_reason", "flags",
        "journal_ref", "cats", "summary"]
with open(OUT / "corpus_all.csv", "w", encoding="utf-8-sig", newline="") as f:
    w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
    w.writeheader()
    for r in rows:
        w.writerow(r)
for tier, folder in [("甲", "tierA_claimed_solutions"), ("乙", "tierB_rigorous_results"), ("丙", "tierC_numerical_methods")]:
    sub = [r for r in rows if r["tier"] == tier]
    with open(OUT / folder / f"list_{folder}.csv", "w", encoding="utf-8-sig", newline="") as f:
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        for r in sub:
            w.writerow(r)
    print(tier, len(sub))
(OUT / "corpus_classified.json").write_text(json.dumps(rows, ensure_ascii=False, indent=1), encoding="utf-8")
