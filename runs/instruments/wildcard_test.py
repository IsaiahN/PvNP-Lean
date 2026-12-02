import urllib.request, urllib.parse, xml.etree.ElementTree as ET
NS = {"a": "http://www.w3.org/2005/Atom"}
for q in ['cat:math.* AND all:"NP-hard"', 'cat:q-bio.* AND all:"complexity"', 'cat:astro-ph.* AND all:"NP"', 'cat:cs.* AND all:"P vs NP"']:
    u = "http://export.arxiv.org/api/query?" + urllib.parse.urlencode({"search_query": q, "start": 0, "max_results": 3})
    try:
        req = urllib.request.Request(u, headers={"User-Agent": "census/1.0 (mailto:research@example.com)"})
        root = ET.fromstring(urllib.request.urlopen(req, timeout=30).read())
        entries = root.findall("a:entry", NS)
        cats = sorted({c.get("term") for e in entries for c in e.findall("a:category", NS)})
        print(q, len(entries), cats[:6])
    except Exception as exc:
        print("FAIL", q, type(exc).__name__, str(exc)[:60])
