"""Cross-validate the 26-continent census against Zenodo (text classification only).

Zenodo exposes no controlled categories, only keywords/descriptions. This sweep
looks for a DOMAIN CLUSTER in Zenodo text that is not covered by the 26 continents.
"""
import urllib.request, urllib.parse, json, re, collections, time
from pathlib import Path

OUT = Path(__file__).parent
UA = {"User-Agent": "census-zenodo/1.0 (mailto:research@example.com)"}
QUERIES = [
    "P vs NP", "P versus NP", "NP-complete", "computational complexity",
    "proof complexity", "circuit lower bounds", "natural proofs", "algebrization",
    "average-case complexity", "meta-complexity", "Boolean satisfiability",
    "hardness magnification", "derandomization", "one-way functions", "Turing machine",
]
CONTINENT_KEYS = {
    1: ["complexity", "np", "circuit", "satisfiability", "sat solver", "lower bound", "magnification", "turing", "hardness", "p vs"],
    2: ["logic", "frege", "proof system", "bounded arithmetic", "tautology", "proof"],
    3: ["algorithm", "graph algorithm", "computation", "clingo", "answer set programming", "solver"],
    4: ["quantum", "qubit", "quantum computing"],
    5: ["combinatoric", "graph theory", "random restriction"],
    6: ["algebraic geometry", "representation theory", "gct", "permanent"],
    7: ["machine learning", "learning", "neural", "boosting"],
    8: ["probability", "statistics", "random sampling"],
    9: ["cryptograph", "encryption", "one-way function", "witness"],
    10: ["physics", "statistical mechanic", "thermodynamic"],
    11: ["number theory"],
    12: ["linguistic", "numerical", "history of"],
    13: ["optimization", "programming", "convex"],
    14: ["network", "social"],
    15: ["control", "systems theory", "signal"],
    16: ["topolog", "homology", "geometry of"],
    17: ["computational geometry"],
    18: ["game theory", "economic", "finance", "equilibr"],
    19: ["chemistr", "molecular", "biology"],
    20: ["statistical learning", "statistical machine"],
    21: ["astrophys", "galax", "cosmolog"],
    22: ["database", "architecture", "operating system", "software"],
    23: ["algebra", "analysis", "functional analysis"],
    24: ["category theory"],
    25: ["metric geometry", "metric space"],
    26: ["nonlinear", "dynamical system", "chaos"],
}
STOP = set("the a an of and or in on for with to from by is are as at that this it be we our their using new study approach results paper based".split())


def fetch(q, page, size=25):
    u = "https://zenodo.org/api/records?" + urllib.parse.urlencode({"q": q, "size": size, "page": page})
    return json.loads(urllib.request.urlopen(urllib.request.Request(u, headers=UA), timeout=40).read())


records = {}
for q in QUERIES:
    for page in range(1, 5):
        try:
            d = fetch(q, page)
            hits = d.get("hits", {}).get("hits", [])
            for h in hits:
                md = h.get("metadata", {}) or {}
                text = " ".join([md.get("title") or "", re.sub("<[^>]+>", " ", md.get("description") or ""), " ".join(md.get("keywords") or [])]).lower()
                records[str(h.get("id"))] = {"q": q, "text": text[:4000], "title": md.get("title") or ""}
            if page == 1:
                print(q, "total", d.get("hits", {}).get("total"), "page1", len(hits))
        except Exception as exc:
            print("FAIL", q, page, type(exc).__name__, str(exc)[:50])
        time.sleep(1.1)

NOISE = ["biodiversity", "taxonomy", "species", "heritage", "biodiversitylibrary", "plazi", "aedeagus", "drosophila", "animalia"]
counts = collections.Counter()
unmatched = []
noise = 0
for r in records.values():
    if any(k in r["text"] for k in NOISE):
        noise += 1
        continue
    hits = [n for n, kws in CONTINENT_KEYS.items() if any(k in r["text"] for k in kws)]
    if hits:
        for n in hits:
            counts[n] += 1
    else:
        unmatched.append(r)

print("\nUNIQUE RECORDS:", len(records), "NOISE (Zenodo full-text artifacts):", noise,
      "MATCHED:", len(records) - noise - len(unmatched), "UNMATCHED:", len(unmatched))
for n, c in counts.most_common():
    print("continent", n, c)
tok = collections.Counter()
for r in unmatched:
    for w in re.findall(r"[a-z]{4,}", r["text"]):
        if w not in STOP:
            tok[w] += 1
print("\nTOP TOKENS IN UNMATCHED (possible new continent):")
for w, c in tok.most_common(60):
    print(" ", w, c)

with open(OUT / "zenodo_crosscheck.json", "w", encoding="utf-8") as f:
    json.dump({"unique": len(records), "counts": dict(counts), "unmatched": len(unmatched),
               "unmatched_sample": [r["title"] for r in unmatched[:40]],
               "top_unmatched_tokens": tok.most_common(80)}, f, ensure_ascii=False, indent=1)
