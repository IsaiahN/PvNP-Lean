"""Empirical continent census: broad arXiv sweeps, category tally. Discovery only."""
import urllib.request, urllib.parse, xml.etree.ElementTree as ET, collections, time

NS = {"a": "http://www.w3.org/2005/Atom"}
QUERIES = [
    'all:"P vs NP"',
    'all:"P versus NP"',
    'all:"circuit lower bounds"',
    'all:"proof complexity" AND all:"NP"',
    'all:"average-case complexity" AND all:"NP"',
]
tally = collections.Counter()
total = 0
for q in QUERIES:
    url = "http://export.arxiv.org/api/query?" + urllib.parse.urlencode({
        "search_query": q, "start": 0, "max_results": 200, "sortBy": "relevance"})
    try:
        req = urllib.request.Request(url, headers={"User-Agent": "census/1.0 (mailto:research@example.com)"})
        root = ET.fromstring(urllib.request.urlopen(req, timeout=45).read())
        entries = root.findall("a:entry", NS)
        total += len(entries)
        for e in entries:
            for c in e.findall("a:category", NS):
                tally[c.get("term")] += 1
        print(q, len(entries))
    except Exception as exc:
        print("FAIL", q, type(exc).__name__, str(exc)[:60])
    time.sleep(3.2)
print("total entries:", total)
for k, v in tally.most_common(30):
    print(k, v)
