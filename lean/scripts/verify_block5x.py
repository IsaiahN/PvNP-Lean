"""verify_block5x.py — the Block5x regeneration + cross-check pass (pre-emission).

Regenerates the dag_census_ext bank with the INSTRUMENT'S OWN functions
(build_leaves / census_plain / census_notref / build_T) and cross-checks every
count against record/data/dag_census_ext.json, plus the datum-level checks the
Lean file will kernel-check:
  - the T table (the Lean satOfBits pins: the cert points' on/off statuses),
  - the hard ON point's no-clean-leaf datum at the leaf level (the DEPTH and
    SUPPORT-w2 windows, both n=4/5, and the SUPPORT-w3 s>=2 window at n=4),
  - the full-class (s<=5) no-word-covers check (the leaf-level reduction's
    empirical confirmation over the whole emitted class),
  - the notref word-set identity (both windows, s<=3),
  - the w=3 n=5 collapse exhibit (the li=158 leaf's fired-set == the T table).
NO P vs NP claim anywhere. FILTER pass only.
"""
import importlib.util
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
INST = os.path.join(ROOT, 'PvNP-Lean', 'runs', 'instruments', 'dag_census_ext.py')
JSON_P = os.path.join(ROOT, 'record', 'data', 'dag_census_ext.json')

spec = importlib.util.spec_from_file_location('dce_lib', INST)
dce = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dce)

J = json.load(open(JSON_P, encoding='utf-8'))

fails = []


def ck(name, ok, detail=''):
    tag = 'OK ' if ok else 'FAIL'
    print('%s  %s %s' % (tag, name, detail))
    if not ok:
        fails.append(name)


# --------------------------------------------- the LEAN satOfBits simulation
# Statement.lean's parseLenF, prefix-greedy: the first complete token fires
# (fls/va/vb ignore the remainder); neg/conj/disj recurse on the remainder,
# requiring the inner formulas to parse.  Returns (form, consumed) or None.
def parseL(bits):
    n = len(bits)
    if n == 0:
        return None
    if not bits[0]:
        if n < 2:
            return None
        if not bits[1]:
            return ('fls', 2)
        if n >= 3:
            return ('va' if not bits[2] else 'vb', 3)
        return None
    if n < 2:
        return None
    if not bits[1]:
        if n < 3:
            return None
        sub = parseL(bits[2:])
        return None if sub is None else (('neg', sub[0]), sub[1] + 2)
    if n < 3:
        return None
    op = 'conj' if not bits[2] else 'disj'
    a = parseL(bits[3:])
    if a is None:
        return None
    b = parseL(bits[3 + a[1]:])
    return None if b is None else ((op, a[0], b[0]), 3 + a[1] + b[1])


def ev(f, x, y):
    # evalF (Statement.lean): fls=0, va=x, vb=y, neg, conj, disj
    if f == 'fls':
        return 0
    if f == 'va':
        return x
    if f == 'vb':
        return y
    if f[0] == 'neg':
        return 1 - ev(f[1], x, y)
    if f[0] == 'conj':
        return ev(f[1], x, y) & ev(f[2], x, y)
    return ev(f[1], x, y) | ev(f[2], x, y)


def sat(f):
    # satF: evaluated over ALL FOUR assignments (satF's disjunction)
    return any(ev(f, x, y) for x in (0, 1) for y in (0, 1))


def satOf(s):
    d = parseL([bool(int(c)) for c in s])
    return bool(sat(d[0])) if d is not None else False


# ------------------------------------------------------------ the cert A's
A4 = ['0100', '0000', '1000', '1001', '0101', '1010']
ON4 = ['0100', '1000', '0101']
OFF4 = ['0000', '1001', '1010']
A5 = ['01000', '00000', '10000', '10100', '01100', '11000']
ON5 = ['01000', '10000', '01100']
OFF5 = ['00000', '10100', '11000']
# the SUPPORT-w3 rungs' own certs (the per-rung loop grows A independently)
A4W3_S2 = ['0100', '0000', '1000', '1001', '0101', '1010', '0110', '0001',
           '0010', '1100']
ON4W3_S2 = ['0100', '1000', '0101', '0110']
OFF4W3_S2 = ['0000', '1001', '1010', '0001', '0010', '1100']
A5W3 = A5[:5]
ON5W3 = ['01000', '10000', '01100']
OFF5W3 = ['00000', '10100']

for n, A, ON, OFF in ((4, A4, ON4, OFF4), (5, A5, ON5, OFF5)):
    inputs, T, Tarr, N_IN = dce.build_T(n)
    mism = sum(1 for x in inputs if bool(T[x]) != satOf(x))
    ck('lean-satOfBits == instrument T (n=%d)' % n, mism == 0,
       '%d mismatches; ON %d' % (mism, int(Tarr.sum())))
    ck('A-window on/off split (n=%d)' % n,
       all(bool(T[x]) for x in ON) and all(not T[x] for x in OFF) and
       len(ON) == 3 and len(OFF) == 3,
       'ON %s OFF %s' % (ON, OFF))

    # the DEPTH/SUPPORT-w2 datum: no clean support-<=2 leaf at the 3-off cert
    lv, _ = dce.build_leaves(n, inputs, N_IN, 2)
    lw = [m for _, _, m in lv]
    OFFm = sum(1 << int(x, 2) for x in OFF)
    onb = 1 << int(ON[1], 2)
    clean = [i for i, (_, _, m) in enumerate(lv)
             if (m & OFFm) == 0 and (m >> int(ON[1], 2)) & 1]
    ck('no clean w2 leaf (n=%d, %d leaves)' % (n, len(lw)), not clean,
       'clean leaves: %s' % clean[:5])

    # the full-class check at s<=5: no word silent-at-OFF fires at the hard ON
    cen = dce.census_plain(lw, 5, 'depth', lambda m: None)
    counts = cen['counts']
    jexp = J['meta']['class_builds'][str(n)]['depth']['levels']
    okc = all(counts['levels'][k]['new_distinct_words'] ==
              jexp[k]['new_distinct_words'] for k in jexp)
    ck('census_plain depth counts (n=%d)' % n, okc,
       'levels %s total %d' % ([counts['levels'][k]['new_distinct_words']
                                for k in counts['levels']],
                               counts['total_distinct_words']))
    bad = [m for m in cen['all_masks']
           if (int(m) & OFFm) == 0 and (int(m) & onb)]
    ck('full class s<=5: no word covers the hard ON point (n=%d)' % n,
       not bad, '%d words scanned, offenders %s' % (cen['all_masks'].size,
                                                    bad[:3]))

    # the notref word-set identity at s<=3 (+ the counts vs the JSON)
    sm = cen['all_masks'][np.argsort(cen['all_masks'], kind='stable')]
    ss = cen['all_sizes'][np.argsort(cen['all_masks'], kind='stable')]

    def plain_min_size(m, _sm=sm, _ss=ss):
        pos = int(np.searchsorted(_sm, np.uint32(m & 0xFFFFFFFF)))
        if pos < _sm.size and int(_sm[pos]) == (int(m) & 0xFFFFFFFF):
            return int(_ss[pos])
        return None

    cen3 = dce.census_plain(lw, 3, 'plain3', lambda m: None)
    pos_words = sorted(set(int(m) for m in cen3['all_masks']))
    nr = dce.census_notref(lw, N_IN, 3, plain_min_size)
    nr_words = sorted(int(m) for m in nr['words'])
    ck('notref word-set identity (n=%d, s<=3)' % n, pos_words == nr_words,
       '%d words each' % len(pos_words))
    jc = J['meta']['class_builds'][str(n)]['notref']
    ck('notref counts vs JSON (n=%d)' % n,
       nr['counts']['canonical_forms_enumerated'] ==
       jc['canonical_forms_enumerated'] and
       nr['counts']['distinct_words'] == jc['distinct_words'] and
       nr['counts']['words_with_notref_in_minrep'] ==
       jc['words_with_notref_in_minrep'] and
       nr['counts']['notref_only_words_no_plain_form'] ==
       jc['notref_only_words_no_plain_form'],
       'forms %d words %d' % (nr['counts']['canonical_forms_enumerated'],
                              nr['counts']['distinct_words']))
    jrun = [r for r in J['runs'] if r['n'] == n and r['class'] ==
            'dag5n-notref' and r['s'] == 3][0]
    ck('plain-s3 rung class == the notref word set (n=%d)' % n,
       len(pos_words) == jc['distinct_words'] == jrun['class_census'][
           'masks_in_rung'],
       '%d' % len(pos_words))

    # the atom check: every leaf's complement mask is itself a leaf mask
    lwset = set(lw)
    FULLm = (1 << N_IN) - 1
    missing = [i for i, m in enumerate(lw) if (m ^ FULLm) not in lwset]
    ck('every leaf complement is a leaf (n=%d)' % n, not missing,
       '%d leaves, missing %s' % (len(lw), missing[:5]))

# ------------------------------ the SUPPORT-w3 rungs (the w-dependence data)
# n=4, s>=2: the rung's own cert (6 OFF points) — the uncoverability witness
inputs4, T4, Tarr4, N4 = dce.build_T(4)
lv3n4, _ = dce.build_leaves(4, inputs4, N4, 3)
lw3n4 = [m for _, _, m in lv3n4]
OFFm6 = sum(1 << int(x, 2) for x in OFF4W3_S2)
onb1000 = 1 << 8
clean = [i for i, (_, _, m) in enumerate(lv3n4)
         if (m & OFFm6) == 0 and (m >> 8) & 1]
ck('no clean w3 leaf at the s>=2 rung cert (n=4, %d leaves)' % len(lw3n4),
   not clean, 'clean leaves: %s' % clean[:5])
ck('the w3 s>=2 rung cert matches the JSON (n=4)',
   [r['A'] for r in J['runs'] if r['n'] == 4 and r['class'] == 'dag5h-w3'
    and r['s'] == 2][0] == A4W3_S2)
# ... and the mechanism difference at s=1 (the 3-off cert): clean leaves EXIST
# (the s=1 row's witness is the solver-trusted packing bound, out of kernel
# scope — flagged, never glossed)
OFFm3 = sum(1 << int(x, 2) for x in OFF4)
clean3 = [i for i, (_, _, m) in enumerate(lv3n4)
          if (m & OFFm3) == 0 and (m >> 8) & 1]
ck('clean w3 leaves EXIST at the s=1 cert (n=4) — the packing row', len(clean3) > 0,
   '%d clean leaves' % len(clean3))

# n=5: the collapse exhibit (the rung cert = A5[:5], 2 OFF points)
inputs5, T5, Tarr5, N5 = dce.build_T(5)
lv3n5, _ = dce.build_leaves(5, inputs5, N5, 3)
lw3n5 = [m for _, _, m in lv3n5]
ex = [i for i, (S, tt, m) in enumerate(lv3n5)
      if S == (0, 1, 2) and tt == (0, 0, 1, 1, 1, 0, 0, 0)]
ck('exhibit leaf present in the w3 leaf space (n=5)', len(ex) == 1,
   'index %s' % ex)
if ex:
    m = lv3n5[ex[0]][2]
    onmask = sum(1 << int(x, 2) for x in inputs5 if T5[x] == 1)
    ck('exhibit fired-set == the T ON set (full-correct, size 1)', m == onmask,
       'leaf %s ON-set %s' % (m, onmask))
    ck('exhibit errs: none over the whole window',
       all(((m >> i) & 1) == Tarr5[i] for i in range(N5)))
OFFm2 = sum(1 << int(x, 2) for x in OFF5W3)
clean5 = [i for i, (_, _, mm) in enumerate(lv3n5)
          if (mm & OFFm2) == 0 and (mm >> 16) & 1]
ck('clean w3 leaves exist at the n=5 rung cert (the COLLAPSE mechanism)',
   len(clean5) > 0, '%d clean leaves' % len(clean5))
ck('the n=5 w3 rung cert matches the JSON',
   [r['A'] for r in J['runs'] if r['n'] == 5 and r['class'] == 'dag5h-w3'
    and r['s'] == 1][0] == A5W3)

print()
print('%d FAILURES' % len(fails) if fails else 'ALL CHECKS PASS')
sys.exit(1 if fails else 0)
