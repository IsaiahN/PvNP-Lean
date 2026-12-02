import sys, json
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path

# the catalog's s=12 set vs the certified A12w (the 51-point subset)
rows = [json.loads(l) for l in Path('record/data/shape_catalog_results.jsonl').read_text(encoding='utf-8').splitlines()]
s12 = [r for r in rows if r['s'] == 12][0]
A_cat = set(s12['A'])
print('catalog s=12: A size', len(A_cat), '| min cover', s12['min_cover'], '| verdict', s12['verdict'])

# A12w's structure from Statement.lean: wpts12 (18 ON) ++ off12 (33 OFF) - parse the defs
import re
st = Path('LeanReceipts/LeanReceipts/Statement.lean').read_text(encoding='utf-8')
def parse_def(name):
    i = st.find('def ' + name)
    j = st.find(']', i)
    block = st[i:j]
    pts = re.findall(r'(true|false)(?= ::)', block)
    # each point = 10 bits; split by the ':: []' terminators
    toks = re.findall(r'true|false', block)
    pts_list = [toks[k:k+10] for k in range(0, len(toks), 10)]
    return [''.join('1' if b == 'true' else '0' for b in p) for p in pts_list]

wpts = parse_def('wpts12')
offp = parse_def('off12')
print('A12w: wpts12', len(wpts), 'ON + off12', len(offp), 'OFF =', len(wpts) + len(offp))

a12w = set(wpts) | set(offp)
in_both = a12w & A_cat
print('A12w points present in the catalog s=12 A-set:', len(in_both), 'of', len(a12w))
missing = a12w - A_cat
if missing:
    print('MISSING from catalog:', sorted(missing)[:5])
else:
    print('FULL CONTAINMENT: the certified 51-point certificate is a subset of the catalog rung-s=12 set')
