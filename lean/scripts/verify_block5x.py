"""verify_block5x.py — the Block5x regeneration + cross-check pass (pre-emission).

Regenerates the dag_census_ext bank with the INSTRUMENT'S OWN functions
(build_leaves / census_plain / census_notref / build_T) and cross-checks every
count against record/data/dag_census_ext.json, plus the datum-level checks the
Lean file will kernel-check:
  - the T table (the sat pins: the cert points' on/off statuses, n=4/5),
  - the hard ON point's no-clean-leaf datum at the leaf level (both windows,
    w=2 and w=3),
  - the full-class (s<=5) no-word-covers check (the leaf-level reduction's
    empirical confirmation over the whole emitted class),
  - the notref word-set identity (both windows, s<=3),
  - the w=3 n=5 collapse exhibit (the leaf-158 fired-set == the T table).
NO P vs NP claim anywhere. FILTER pass only.
"""
import importlib.util
import itertools
import json
import os
import sys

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


# --------------------------------------------------------------- the T table
# the LEAN satOfBits simulation (Statement.lean parseLenF/satF verbatim)
def lean_parse(bits):
    # returns (Form tuple, length) or None
    n = len(bits)
    if n < 2:
        return None
    if not bits[0]:
        if not bits[1]:
            return ('fls', 2)
        if n >= 3:
            if not bits[2]:
                return ('va', 3)
            return ('vb', 3)
        return None
    if not bits[1]:
        if n == 2:
            return None
        sub = lean_parse(bits[2:])
        if sub is None:
            return None
        return (('neg', sub[0]), 2 + sub[1])
    if n < 3:
        return None
    op = 'conj' if not bits[2] else 'disj'
    a = lean_parse(bits[3:])
    if a is None:
        return None
    rest = bits[3 + a[1]:]
    b = lean_parse(rest)
    if b is None:
        return None
    return ((op, a[0], b[0]), 3 + a[1] + b[1])


def lean_sat(f):
    if f == 'fls':
        return False
    if f == 'va':
        return False
    if f == 'vb':
        return False
    if f[0] == 'neg':
        return not lean_sat(f[1])
    if f[0] == 'conj':
        return lean_sat(f[1]) and lean_sat(f[2])
    return lean_sat(f[1]) or lean_sat(f[2])


def lean_satOfBits(s):
    d = lean_parse([bool(int(c)) for c in s])
    return lean_sat(d[0]) if d is not None else False


for n in (4, 5):
    inputs, T, Tarr, N_IN = dce.build_T(n)
    leanT = {x: lean_satOfBits(x) for x in inputs}
    mism = sum(1 for x in inputs if bool(T[x]) != leanT[x])
    ck('lean-satOfBits == instrument T (n=%d)' % n, mism == 0,
       '%d mismatches; ON %d' % (mism, int(Tarr.sum())))

# ------------------------------------------------------- the cert A windows
A4 = ['0100', '0000', '1000', '1001', '0101', '1010']
ON4 = ['0100', '1000', '0101']
OFF4 = ['0000', '1001', '1010']
A5 = ['01000', '00000', '10000', '10100', '01100', '11000']
ON5 = ['01000', '10000', '01100']
OFF5 = ['00000', '10100', '11000']
A5W3 = A5[:5]
for n, A, ON, OFF in ((4, A4, ON4, OFF4), (5, A5, ON5, OFF5)):
    inputs, T, Tarr, N_IN = dce.build_T(n)
    ck('A-window on/off split (n=%d)' % n,
       all(T[x] == 1 for x in ON) and all(T[x] == 0 for x in OFF) and
       len(ON) == 3 and len(OFF) == 3,
       'ON %s OFF %s' % (ON, OFF))
    on_idx = [int(x, 2) for x in ON]
    off_idx = [int(x, 2) for x in OFF]
    OFFm = sum(1 << i for i in off_idx)

    for wcap, tag in ((2, 'w2'), (3, 'w3')):
        lv, _ = dce.build_leaves(n, inputs, N_IN, wcap)
        lw = [m for _, _, m in lv]
        clean = [i for i, (_, _, m) in enumerate(lv)
                 if (m & OFFm) == 0 and (m >> int(ON[1], 2)) & 1]
        ck('no clean leaf, n=%d %s (%d leaves)' % (n, tag, len(lv)),
           not clean, 'clean leaves: %s' % clean[:5])

    # the full-class check at s<=5 (w=2): no word silent-at-OFF fires at the
    # hard ON point (the leaf-level reduction's empirical confirmation)
    cen = dce.census_plain([m for _, _, m in dce.build_leaves(
        n, inputs, N_IN, 2)[0]], 5, 'depth', lambda m: None)
    counts = cen['counts']
    jexp = J['meta']['class_builds'][str(n)]['depth']['levels']
    okc = all(counts['levels'][k]['new_distinct_words'] ==
              jexp[k]['new_distinct_words'] for k in jexp)
    ck('census_plain depth counts (n=%d)' % n, okc,
       'levels %s total %d' % ([counts['levels'][k]['new_distinct_words']
                                for k in counts['levels']],
                               counts['total_distinct_words']))
    onb = 1 << int(ON[1], 2)
    bad = [m for m in cen['all_masks']
           if (int(m) & OFFm) == 0 and (int(m) & onb)]
    ck('full class s<=5: no word covers the hard ON point (n=%d)' % n,
       not bad, '%d words scanned, offenders %s' % (cen['all_masks'].size, bad[:3]))

    # the notref word-set identity at s<=3
    ordm = None
    ordm = __import__('numpy').argsort(cen['all_masks'], kind='stable')

    def plain_min_size_factory(cen):
        import numpy as np
        sm = cen['all_masks'][ordm]
        ss = cen['all_sizes'][ordm]

        def f(m):
            pos = int(np.searchsorted(sm, __import__('numpy').uint32(m & 0xFFFFFFFF)))
            if pos < sm.size and int(sm[pos]) == (int(m) & 0xFFFFFFFF):
                return int(ss[pos])
            return None
        return f

    cen3 = dce.census_plain([m for _, _, m in dce.build_leaves(
        n, inputs, N_IN, 2)[0]], 3, 'plain3', lambda m: None)
    pos_words = sorted(set(int(m) for m in cen3['all_masks']))
    nr = dce.census_notref([m for _, _, m in dce.build_leaves(
        n, inputs, N_IN, 2)[0]], N_IN, 3, plain_min_size_factory(cen))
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
    ck('plain-s3 total == notref distinct (n=%d)' % n,
       len(pos_words) == jc['distinct_words'] == J['runs'][
           2 if n == 4 else 14]['class_census']['masks_in_rung'],
       '%d' % len(pos_words))

    # per-leaf: the flipped leaf's mask is itself a leaf mask (the atom check)
    lw = [m for _, _, m in dce.build_leaves(n, inputs, N_IN, 2)[0]]
    lwset = set(lw)
    FULLm = (1 << N_IN) - 1
    missing = [i for i, m in enumerate(lw) if (m ^ FULLm) not in lwset]
    ck('every leaf complement is a leaf (n=%d)' % n, not missing,
       '%d leaves, missing %s' % (len(lw), missing[:5]))

# ------------------------------------------------- the w=3 n=5 collapse exhibit
inputs5, T5, Tarr5, N5 = dce.build_T(5)
lv3 = dce.build_leaves(5, inputs5, N5, 3)[0]
# the exhibit leaf: wires (0,1,2), tt (0,0,1,1,1,0,0,0) — the banked li=158 rep
ex = [i for i, (S, tt, m) in enumerate(lv3)
      if S == (0, 1, 2) and tt == (0, 0, 1, 1, 1, 0, 0, 0)]
ck('exhibit leaf present in the w3 leaf space', len(ex) == 1,
   'index %s' % ex)
if ex:
    m = lv3[ex[0]][2]
    onmask = sum(1 << int(x, 2) for x in inputs5 if T5[x] == 1)
    ck('exhibit fired-set == the T ON set (full-correct, size 1)', m == onmask,
       'leaf %s ON-set %s' % (m, onmask))
    ck('exhibit errs: none over the whole window',
       all(((m >> i) & 1) == Tarr5[i] for i in range(N5)))

print()
print('%d FAILURES' % len(fails) if fails else 'ALL CHECKS PASS')
sys.exit(1 if fails else 0)
