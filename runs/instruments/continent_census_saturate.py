"""Saturation test: archive-wide sweeps with complexity-SPECIFIC terms.

Stop when a complete pass over all 20 arXiv archives adds no new category.
This bounds the empirical continent search: after saturation, any further
continent must come from outside arXiv (uncensused here).
"""
import urllib.request, urllib.parse, xml.etree.ElementTree as ET, collections, json, time
from pathlib import Path

NS = {"a": "http://www.w3.org/2005/Atom"}
OUT = Path(__file__).parent
ARCHIVES = [
    "astro-ph.*", "cond-mat.*", "cs.*", "econ.*", "eess.*", "gr-qc",
    "hep-ex", "hep-lat", "hep-ph", "hep-th", "math.*", "math-ph",
    "nlin.*", "nucl-ex", "nucl-th", "physics.*", "q-bio.*", "q-fin.*",
    "quant-ph", "stat.*",
]
TERMS = '(all:"NP-complete" OR all:"polynomial-time" OR all:"Turing machine" OR all:"computational complexity" OR all:"P = NP" OR all:"complexity class" OR all:"Boolean satisfiability")'


def fetch(q, maximum=200):
    url = "http://export.arxiv.org/api/query?" + urllib.parse.urlencode({
        "search_query": q, "start": 0, "max_results": maximum, "sortBy": "relevance"})
    req = urllib.request.Request(url, headers={"User-Agent": "census-saturate/1.0 (mailto:research@example.com)"})
    return ET.fromstring(urllib.request.urlopen(req, timeout=50).read()).findall("a:entry", NS)


known = set()
history = []
for p in range(1, 4):
    tally = collections.Counter()
    failed = []
    for arc in ARCHIVES:
        q = "cat:" + arc + " AND " + TERMS
        try:
            entries = fetch(q)
            for e in entries:
                for c in e.findall("a:category", NS):
                    tally[c.get("term")] += 1
            print("pass", p, arc, len(entries))
        except Exception as exc:
            failed.append(arc)
            print("FAIL", arc, type(exc).__name__, str(exc)[:50])
        time.sleep(3.2)
    cats = set(tally)
    new = sorted(cats - known)
    history.append({"pass": p, "categories": len(cats), "new": new, "failed": failed})
    print("\nPASS", p, "categories", len(cats), "NEW", len(new))
    for c in new:
        print("  NEW", c, tally[c])
    known |= cats
    if not new and not failed:
        print("\nSATURATED: complete pass added no new category")
        break

with open(OUT / "continent_saturation.json", "w", encoding="utf-8") as f:
    json.dump({"history": history, "final_categories": sorted(known)}, f, indent=1)
print("\nFINAL CATEGORY COUNT:", len(known))
