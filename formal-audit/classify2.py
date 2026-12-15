import json, pathlib, csv, re
from collections import Counter

OUT = pathlib.Path(__file__).resolve().parent
raw = json.loads((OUT / "corpus_raw.json").read_text(encoding="utf-8"))
sup = json.loads((OUT / "corpus_supplement.json").read_text(encoding="utf-8"))

def base(i): return i.split("v")[0] if re.search(r"v\d+$", i) else i
merged = {}
for e in raw + sup:
    merged.setdefault(base(e["arxiv"]), e)
print("merged unique:", len(merged))

A_CURATED = {
 "0705.1045": "Zhang 2007: conjectured exact solution of 3D orthorhombic Ising lattices",
 "1209.3247": "Zhang 2012: response in the claimed-solution dispute",
 "1209.0731": "Perk: refutation of Zhang's claimed 3D solution",
 "0812.2330": "Response to comment on a conjectured 3D Ising solution",
 "1305.2956": "Zhang 2013: mathematical structure of the 3D Ising model",
 "2302.10139": "Degang Zhang: reply on claimed exact solution",
 "2110.11233": "Degang Zhang 2021: claimed exact solution of the 3D Ising model",
 "2202.03136": "Perk: comment showing fatal errors in Degang Zhang's claimed solution",
 "2202.11303": "Wang-Hazzard: exact solution of a 3D classical Ising model (imaginary couplings)",
 "1510.07327": "Kocharovsky: claimed exact general solution of the 3D Ising model",
 "1510.07341": "Kocharovsky: claimed general solution (microscopic theory of phase transitions)",
 "2512.06000": "Zhidong Zhang: claimed exact solution of 3D spinless fermions (3D Ising mapped)",
 "1805.01366": "Wei: 'exact solution' of finite-size Ising partition function (direct sum)",
 "hep-th/0104214": "Ozdemir? exact solution to a 3D Ising model and dimensional reductions",
 "2610.17797": "Liivand 2026: claimed exact nu = 2^(1/3)/2",
 "2606.18635": "Symplectic Bootstrap: claimed non-perturbative closure of the 3D Ising model",
 "2412.10412": "Zhidong Zhang: claimed exact solution of 3D Z2 lattice gauge theory (related)",
}
B_CURATED = {
 "2612.02396": "Li-Li-Qi-Sun: differential transcendence / non-holonomicity of 3D Ising (rigorous)",
 "2610.20701": "Reehorst: first mathematically rigorous conformal-bootstrap bounds",
 "2611.16943": "Laslier-Lubetzky: GFF scaling limit for 3D Ising interfaces",
 "2611.31872": "rigorous upper/lower bounds on the 3D Ising critical point",
 "2611.35889": "universal rotational invariance of two-point functions (proof + Lean)",
 "2611.37518": "cyclotomic resonances / generic non-D-finiteness of 3D Ising",
 "2309.07718": "non-integrability of the 3D Ising model",
 "2303.10242": "dynamical Ising-Kac model in 3D converges to Phi^4_3",
 "2109.13583": "metastability of Ising/Potts models at low temperature",
 "1501.01776": "scale invariance implies conformal invariance in 3D Ising",
 "1707.00520": "lectures on Ising and Potts models on the hypercubic lattice",
 "2503.21147": "percolation of both signs above Tc in a 3D Ising model",
 "2611.17433": "fast mixing / thermal phases from strong decay of correlations",
 "2610.21326": "critical Ising model on the periodic cubic lattice",
 "2101.05139": "delocalisation and absolute-value-FKG in SOS",
 "2601.06010": "slow mixing / one-form symmetries in 3D Z2 gauge",
 "math-ph/9804008": "rigidity of interfaces (Falicov-Kimball)",
 "2407.12603": "CLT for critical systems",
 "2310.06817": "Gibbs states for area-tilted Brownian lines",
 "2202.11303": "exact-solution model at imaginary couplings",  # already A but harmless
}

NEG = ["no exact solution", "not exactly solvable", "no closed form", "no closed-form",
       "exact solutions are known", "only in two dimensions", "remains open", "remains unsolved",
       "no known exact", "no accepted exact"]

def has_any(s, ks): return any(k in s for k in ks)

rows = []
for aid, e in merged.items():
    t = e["title"].lower(); s = e["summary"].lower(); text = t + " " + s
    flags = []
    two_d = (("two-dimensional" in t or "2d" in t or "2-dimensional" in t)
             and ("three-dimensional" not in t and "3d" not in t))
    quantum = ("transverse field" in text or "transverse-field" in text or "quantum ising" in text)
    quasi = has_any(t, ["chain", "strip", "ladder", "quasi", "2 x 2", "2x2", "2$\\times$2", "tube", "nanowire"])
    if two_d: flags.append("2D")
    if quantum: flags.append("quantum")
    if quasi: flags.append("quasi-lowD")
    if aid in A_CURATED:
        tier, reason, method = "甲", A_CURATED[aid], "curated"
    elif aid in B_CURATED:
        tier, reason, method = "乙", B_CURATED[aid], "curated"
    else:
        claim = (has_any(t, ["exact solution", "exact partition", "closed-form", "closed form",
                             "conjectures on exact", "exactly solved"])
                 and ("three-dimensional" in text or "3d" in text))
        neg = has_any(text, NEG)
        rigorous = [k for k in ["we prove", "we rigorously", "rigorous", "rigorously", "theorem",
                                 "we establish", "scaling limit", "certified", "computer-assisted proof",
                                 "rigorous bounds", "exact bounds", "differential transcendence",
                                 "non-holonomic", "is proved", "proof of"] if k in text]
        if claim and not neg and not two_d and not quantum and not quasi:
            tier, reason, method = "甲", "title/abstract claims exact solution", "rule"
        elif rigorous and not two_d and not quantum:
            tier, reason, method = "乙", "rigorous signals: " + ",".join(rigorous[:3]), "rule"
        else:
            tier, reason, method = "丙", "no exact-solution claim / no rigorous signal", "rule"
    rows.append({"arxiv": e["arxiv"], "title": e["title"], "published": e["published"],
                 "authors": e["authors"], "tier": tier, "tier_reason": reason, "method": method,
                 "flags": "; ".join(flags), "journal_ref": e.get("journal_ref", ""),
                 "cats": e["cats"], "summary": e["summary"]})

rows.sort(key=lambda r: r["published"], reverse=True)
cnt = Counter(r["tier"] for r in rows)
print("tiers:", dict(cnt))
print("curated A:", sum(1 for r in rows if r["tier"] == "甲" and r["method"] == "curated"))
print("curated B:", sum(1 for r in rows if r["tier"] == "乙" and r["method"] == "curated"))
cols = ["arxiv","title","published","authors","tier","tier_reason","method","flags","journal_ref","cats","summary"]
with open(OUT / "corpus_all.csv", "w", encoding="utf-8-sig", newline="") as f:
    w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore"); w.writeheader(); w.writerows(rows)
for tier, folder in [("甲","tierA_claimed_solutions"),("乙","tierB_rigorous_results"),("丙","tierC_numerical_methods")]:
    sub = [r for r in rows if r["tier"] == tier]
    with open(OUT / folder / f"list_{tier}.csv", "w", encoding="utf-8-sig", newline="") as f:
        w = csv.DictWriter(f, fieldnames=cols, extrasaction="ignore"); w.writeheader(); w.writerows(sub)
    print(tier, len(sub))
(OUT / "corpus_classified.json").write_text(json.dumps(rows, ensure_ascii=False, indent=1), encoding="utf-8")
print("--- A titles ---")
for r in rows:
    if r["tier"] == "甲":
        print(r["arxiv"], "|", r["published"], "|", r["method"], "|", r["title"][:100])
