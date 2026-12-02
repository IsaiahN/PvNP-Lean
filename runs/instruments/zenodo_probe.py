import urllib.request, urllib.parse, json
UA = {"User-Agent": "census-zenodo/1.0 (mailto:research@example.com)"}
for size in [2, 5, 10, 20, 25]:
    u = "https://zenodo.org/api/records?" + urllib.parse.urlencode({"q": "P vs NP", "size": size})
    try:
        d = json.loads(urllib.request.urlopen(urllib.request.Request(u, headers=UA), timeout=30).read())
        h = d.get("hits", {})
        print("size", size, "OK, returned", len(h.get("hits", [])), "total", h.get("total"))
    except Exception as e:
        print("size", size, "FAIL", type(e).__name__, str(e)[:70])
for page in [1, 2, 3]:
    u = "https://zenodo.org/api/records?" + urllib.parse.urlencode({"q": "P vs NP", "size": 5, "page": page})
    try:
        d = json.loads(urllib.request.urlopen(urllib.request.Request(u, headers=UA), timeout=30).read())
        ids = [h.get("id") for h in d.get("hits", {}).get("hits", [])]
        print("page", page, "OK", ids[:3])
    except Exception as e:
        print("page", page, "FAIL", type(e).__name__, str(e)[:70])
