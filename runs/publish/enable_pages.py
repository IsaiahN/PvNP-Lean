"""Enable GitHub Pages for IsaiahN/PvNP-Lean from main /docs, using the stored
git credential (the same one publish_repo.py uses)."""
import json
import subprocess
import urllib.request

r = subprocess.run(['git', 'credential', 'fill'], input='protocol=https\nhost=github.com\n\n',
                   capture_output=True, text=True)
token = None
for line in r.stdout.splitlines():
    if line.startswith('password='):
        token = line.split('=', 1)[1]
assert token, 'no stored github.com credential'

def api(path, data=None, method='GET'):
    req = urllib.request.Request(
        'https://api.github.com' + path,
        data=json.dumps(data).encode() if data is not None else None,
        headers={'Authorization': 'Bearer ' + token,
                 'Accept': 'application/vnd.github+json',
                 'User-Agent': 'pvnp-lean-sync'},
        method=method)
    try:
        with urllib.request.urlopen(req) as resp:
            return resp.status, json.loads(resp.read() or b'{}')
    except Exception as e:
        return getattr(e, 'code', 0), str(e)

status, out = api('/repos/IsaiahN/PvNP-Lean/pages',
                  {'source': {'branch': 'main', 'path': '/docs'}}, method='POST')
print('pages enable:', status, str(out)[:200])
status, out = api('/repos/IsaiahN/PvNP-Lean/pages')
print('pages status:', status, str(out)[:300])
