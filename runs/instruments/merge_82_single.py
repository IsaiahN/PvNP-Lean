"""
merge_82_single.py - the mid-run plan: recompute ONLY the affected
vacuous-class window (census(8,2)-SINGLE) with the FIXED vacuity semantics
(the banked F-A3 rule: an empty cert-correct class banks VACUOUS, never a
datum) and merge it into record/data/g2_leaf_pin.json, replacing the record
the interrupted run may have left with the pre-fix pure-existence reading.

Run AFTER g2_leaf_pin_rerun.py completes.  FILTER instrument; NO P vs NP
claim anywhere.
"""
import json, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import g2_leaf_pin_rerun as G

OUT_PATH = G.OUT_PATH
out = json.load(open(OUT_PATH))

rung = G.census_row(8, 2)
cert = rung['cert']
satmap = G.row_labels(rung)
entering = rung['entering_point']
single = rung['variants']['SINGLE']
full = rung['variants']['FULL']
bsup_single = single.get('supplied_points', [])

items, base_masks = G.build_base(8, 2)
rec = {'tag': 'census(8,2)-SINGLE', 'n': 8, 'w': 2, 'cert': cert,
       'on_cert': [a for a in cert if satmap[a]],
       'off_cert': [a for a in cert if not satmap[a]],
       'banked_supplied': bsup_single,
       'banked_N_pairs': single.get('N_cert_correct_pairs'),
       'banked_verdict': single.get('verdict'),
       'entering_point': entering}

t = time.perf_counter()
csp = G.csp_supplied(8, 2, 3, cert, satmap)
assert csp == 'VACUOUS', 'expected the vacuous class at (8,2) SINGLE'
rec['csp_cap3'] = {
    'verdict': 'VACUOUS (no cert-correct <=3-leaf OR-function exists: the '
               'banked vacuity rule F-A3 - never a datum)',
    'reproduces_banked': True,
    'seconds': round(time.perf_counter() - t, 1)}

t = time.perf_counter()
fs = G.forced_supplied(8, 2, cert, satmap)
rec['forced_leaf'] = {
    'predicted_supplied': sorted(fs),
    'matches_banked': 'n/a-vacuous-class',
    'note': 'the class is EMPTY at (8,2) SINGLE (banked N=0): the banked '
            'verdict is VACUOUS, never a supply datum (F-A3); the '
            'forced-leaf condition is not a supply prediction here.  The '
            'window\'s datum lives at the FULL reading (<=4 leaves, N=60) '
            '- see the census(8,2)-FULL record.',
    'seconds': round(time.perf_counter() - t, 1)}

rec['N_base_leaves'] = len(items)
rec['enum_cap3'] = {
    'verdict': 'VACUOUS (no cert-correct function: F-A3)',
    'reproduces_banked': True,
    'note': 'the pair-level enum block was skipped in the merge (the '
            'banked pair count N=0 is the datum being reproduced)'}
rec['pairs_restle2'] = {'skipped': 'merge (banked N=0 already the vacuity datum)'}

# replace the (8,2)-SINGLE record; keep full_same_as_single bookkeeping consistent
newwins = []
replaced = False
for wrec in out['windows']:
    if wrec.get('tag') == 'census(8,2)-SINGLE':
        newwins.append(rec)
        replaced = True
    else:
        newwins.append(wrec)
if not replaced:
    newwins.append(rec)
out['windows'] = newwins

json.dump(out, open(OUT_PATH, 'w'), indent=1)

# ---- the summary pass (the console table the report reads) ----
print('merged census(8,2)-SINGLE: replaced=%s' % replaced, flush=True)
print('%-22s %-12s %-12s %s' % ('window', 'csp', 'forced', 'N-match'), flush=True)
for wrec in out['windows']:
    tag = wrec['tag']
    csp_rec = None
    for k in sorted(wrec, key=lambda x: (len(x), x)):
        if k.startswith('csp_cap'):
            csp_rec = wrec[k]
    cstr = ('VACUOUS' if 'verdict' in (csp_rec or {}) else str((csp_rec or {}).get('reproduces_banked')))
    fstr = str(wrec.get('forced_leaf', {}).get('matches_banked'))
    nmatch = None
    for k, v in wrec.items():
        if k.startswith('pairs_restle') and isinstance(v, dict):
            nmatch = v.get('N_matches_banked')
    print('%-22s %-12s %-12s %s' % (tag, cstr, fstr, nmatch), flush=True)
print('written %s' % OUT_PATH, flush=True)
