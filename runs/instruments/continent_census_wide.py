"""Widening sweep: look for continents outside the first declared boundary. Discovery only."""
import urllib.request, urllib.parse, xml.etree.ElementTree as ET, collections, time

NS = {"a": "http://www.w3.org/2005/Atom"}
QUERIES = [
    'all:"NP-hard" AND all:"optimization"',
    'all:"P vs NP" AND all:"category theory"',
    'all:"computational complexity" AND all:"systems biology"',
    'all:"complexity theory" AND all:"economics"',
    'all:"lower bounds" AND all:"continuous optimization"',
    'all:"NP" AND all:"differential geometry"',
    'all:"computational complexity" AND all:"quantum field theory"',
    'all:"Boolean satisfiability" AND all:"neural networks"',
    'all:"computational complexity" AND all:"control theory"',
    'all:"P versus NP" AND all:"philosophy"',
    'all:"hardness" AND all:"cryptography"',
    'all:"derandomization" AND all:"statistics"',
    'all:"complexity" AND all:"network science"',
    'all:"NP-complete" AND all:"chemistry"',
]
tally = collections.Counter()
total = 0
seen_titles = set()
for q in QUERIES:
    url = "http://export.arxiv.org/api/query?" + urllib.parse.urlencode({
        "search_query": q, "start": 0, "max_results": 100, "sortBy": "relevance"})
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "census-wide/1.0 (mailto:research@example.com)"})
        root = ET.fromstring(urllib.request.urlopen(req, timeout=45).read())
        entries = root.findall("a:entry", NS)
        total += len(entries)
        for e in entries:
            for c in e.findall("a:category", NS):
                tally[c.get("term")] += 1
            t = (e.findtext("a:title", "", NS) or "").strip().lower()
            seen_titles.add(t)
        print(q, len(entries))
    except Exception as exc:
        print("FAIL", q, type(exc).__name__, str(exc)[:60])
    time.sleep(3.2)
print("entries:", total, "unique titles:", len(seen_titles))
for k, v in tally.most_common(40):
    print(k, v)
