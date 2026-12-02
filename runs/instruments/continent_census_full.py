"""Saturation census: sweep every arXiv archive until a full pass adds no new category.

Discovery only. Categories are not continents; they are the empirical evidence used
to declare that a continent exists in the boundary.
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
TERMS = '(all:"NP-hard" OR all:"P vs NP" OR all:"computational complexity" OR all:"lower bound" OR all:"satisfiability")'

KNOWN = set("""cs.CC math.LO cs.LO cs.DS quant-ph cs.DM math.CO cs.AI math.AG cs.LG math.RT math.PR
cs.IT cond-mat.stat-mech cs.CR math.GR cs.CL math.NA math.NT cs.FL math-ph hep-th econ.EM cs.OH
math.HO physics.hist-ph physics.gen-ph cond-mat.dis-nn math.ST cs.DC math.OC physics.soc-ph cs.SI
stat.ML eess.SY math.DG math.DS cs.NE cs.CG econ.GN cs.GT q-bio.QM math.AT eess.SP q-bio.MN cs.CY
math.GT nlin.AO q-bio.GN q-bio.PE astro-ph.CO astro-ph.SR""".split())


def fetch(q, maximum=200):
    url = "http://export.arxiv.org/api/query?" + urllib.parse.urlencode({
        "search_query": q, "start": 0, "max_results": maximum, "sortBy": "relevance"})
    req = urllib.request.Request(url, headers={"User-Agent": "census-full/1.0 (mailto:research@example.com)"})
    root = ET.fromstring(urllib.request.urlopen(req, timeout=50).read())
    return root.findall("a:entry", NS)


tally = collections.Counter()
seen_archives = set()
for arc in ARCHIVES:
    q = "cat:" + arc + " AND " + TERMS
    try:
        entries = fetch(q)
        seen_archives.add(arc)
        for e in entries:
            for c in e.findall("a:category", NS):
                tally[c.get("term")] += 1
        print(arc, len(entries))
    except Exception as exc:
        print("FAIL", arc, type(exc).__name__, str(exc)[:60])
    time.sleep(3.2)

allcats = set(tally)
new = sorted(allcats - KNOWN)
print("\nARCHIVES SWEPT:", len(seen_archives), "/", len(ARCHIVES))
print("CATEGORIES IN THIS SWEEP:", len(allcats))
print("NEW CATEGORIES NOT IN PRIOR CENSUS:", len(new))
for c in new:
    print("  NEW", c, tally[c])
print("CATEGORIES WITH ZERO HITS:", sorted(set(ARCHIVES) - seen_archives))

with open(OUT / "arxiv_category_tally.json", "w", encoding="utf-8") as f:
    json.dump({"archives_swept": sorted(seen_archives), "tally": dict(tally.most_common()), "new_vs_prior": new}, f, indent=1)
