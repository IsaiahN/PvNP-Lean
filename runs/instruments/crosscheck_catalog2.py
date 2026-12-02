import sys, json
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

rows = [json.loads(l) for l in Path('record/data/shape_catalog_results.jsonl').read_text(encoding='utf-8').splitlines()]
s12 = [r for r in rows if r['s'] == 12][0]
A_cat = set(s12['A'])

d = json.load(open('record/data/rung12_certificate.json'))
on_pts = set(d['on_points'])
off_pts = set(d['off_points'])
a12w = on_pts | off_pts
print('recorded s=12 certificate:', len(d['on_points']), 'ON +', len(d['off_points']), 'OFF =', len(a12w), 'points')
print('catalog s=12 A-set:', len(A_cat))

both = a12w & A_cat
print('certificate points present in the catalog rung-s=12 set:', len(both), 'of', len(a12w))
if a12w <= A_cat:
    print('FULL CONTAINMENT: the certified 51-point certificate is a subset of the catalog rung-s=12 set')
else:
    print('MISSING:', sorted(a12w - A_cat)[:10])

# the ON/OFF-label consistency: the catalog's set carries the toy-labels via the recorded ON-list
cat_on = [x for x in A_cat if x in on_pts]
print('the certificate\'s ON-points among the catalog set:', len(cat_on))
