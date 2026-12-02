import urllib.request, urllib.parse, json
UA = {"User-Agent": "census-zenodo/1.0 (mailto:research@example.com)"}
u = "https://zenodo.org/api/records?" + urllib.parse.urlencode({"q": "P vs NP", "size": 3})
d = json.loads(urllib.request.urlopen(urllib.request.Request(u, headers=UA), timeout=30).read())
for h in d["hits"]["hits"]:
    md = h.get("metadata", {})
    print("KEYS:", sorted(md.keys()))
    print("TITLE:", md.get("title"))
    print("SUBJECTS:", [s.get("subject") for s in md.get("subjects", [])][:8])
    print("CATEGORIES:", md.get("categories"))
    print("COMMUNITIES:", [c.get("id") for c in h.get("communities", [])][:5])
    print("RESOURCE:", md.get("resource_type", {}).get("type"))
    print()
