#!/usr/bin/env python3
"""gen_block5aa.py — THE WALLS' KERNEL FORM's provenance re-derivation.

Re-derives every banked verdict Block5aa.lean cites from the G2 leaf-semantics
pin (record/data/g2_leaf_pin.json), reimplements Statement.lean's toy
semantics (parseLenF / satOfBits) and BridgeAc0R's pinned MidRich leaf
semantics (MSB-first patIdx over the wires' list order, full truth tables,
flat OR), re-runs the two walls' dodger constructions over the FULL fresh-OFF
candidate sets, and EXITS 1 on any mismatch — the same discipline as
gen_block5q.py / gen_block5w.py.

Checks:
 1. The (6,1)/(8,1) wall rows: banked_supplied == [], the pair ledgers
    (48/716 at 101000, err-frac 668/716; 72/1392 at 10100000,
    err-frac 1320/1392), the 110000 ledger (109/716, err-frac 0.847765),
    the base recounts, the class counts.
 2. The bank's ten representative dodger structures at 110000 — simulated
    under the pinned semantics: each cert-correct and dodging.
 3. THE FULL RE-DERIVATION of the walls' not-forms: for EVERY fresh OFF
    candidate of the 6-bit and 8-bit spaces, the dodger construction used in
    Lean (singleton pair / distinguishing pair-leaf families / the {x0,x1}
    pair) is cert-correct and does not err at the candidate.
 4. The w=1 re-opening: the row-check at the A5 window (both cert readings)
    verified over every nodup support |S| <= 1, the emitted 87-point
    supplied block == the set of fresh OFF points with bit 0 set, and the
    Lean literals (cert6s1y / a5Prefix / supplied_a5_w1) matched against
    the JSON.

There is NO P = NP claim and NO P != NP claim of any kind here or
downstream. NO P vs NP claim anywhere. A window that fails is a banked
negative; this generator banks the negatives' provenance.
"""
import json, sys, os, re, itertools

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA = os.path.join(ROOT, os.pardir, 'record', 'data')
LEAN = os.path.join(ROOT, 'LeanReceipts')

# ---------------------------------------------------------------- the toy semantics
def parseLenF(bits):
    if not bits: return None
    b0 = bits[0]
    if b0 == False:
        if len(bits) >= 2 and bits[1] == False: return ('F', 2)
        if len(bits) >= 3 and bits[1] == True and bits[2] == False: return ('V', 3)
        if len(bits) >= 3 and bits[1] == True and bits[2] == True: return ('B', 3)
        return None
    if len(bits) >= 2 and bits[1] == False:
        r = parseLenF(bits[2:])
        if r: return (('N', r[0]), r[1] + 2)
        return None
    if len(bits) >= 3 and bits[1] == True and bits[2] in (False, True):
        op = 'C' if bits[2] == False else 'D'
        r = parseLenF(bits[3:])
        if r:
            f, k = r
            r2 = parseLenF(bits[3 + k:])
            if r2:
                g, m = r2
                return ((op, f, g), k + m + 3)
        return None
    return None

def evalF(f, x, y):
    t = f[0]
    if t == 'F': return False
    if t == 'V': return x
    if t == 'B': return y
    if t == 'N': return not evalF(f[1], x, y)
    if t == 'C': return evalF(f[1], x, y) and evalF(f[2], x, y)
    if t == 'D': return evalF(f[1], x, y) or evalF(f[2], x, y)
    raise AssertionError('bad form')

def satF(f):
    return any(evalF(f, x, y) for x in (False, True) for y in (False, True))

def satOfBits(s):
    r = parseLenF(list(s))
    return satF(r[0]) if r else False

# ------------------------------------------------- the pinned MidRich leaf semantics
def patIdx(wires, x):
    """MSB-first over the wires' list order (BridgeAc0R ~267)."""
    v = 0
    for w in wires:
        b = x[w] if w < len(x) else False
        v = v * 2 + (1 if b else 0)
    return v

def midEval(leaf, x):
    wires, tt = leaf
    i = patIdx(wires, x)
    return tt[i] if i < len(tt) else False

def orEval(leaves, x):
    return any(midEval(l, x) for l in leaves)

def rowLeaf(S, a):
    r0 = patIdx(S, a)
    return (list(S), [True if r == r0 else False for r in range(2 ** len(S))])

def leaf(wires, tt):
    assert len(tt) == 2 ** len(wires), 'tt length'
    assert len(set(wires)) == len(wires), 'nodup'
    return (list(wires), list(tt))

def supports_upto(n, w):
    """All nodup supports of size <= w over wires 0..n-1 (plus [] and >= n handled)."""
    pool = list(range(n))
    out = []
    for k in range(w + 1):
        for c in itertools.combinations(pool, k):
            out.append(list(c))
    return out

FAIL = []
def check(name, cond):
    if not cond:
        FAIL.append(name)
        print('MISMATCH:', name)
    return cond

# ---------------------------------------------------------------- load the bank
with open(os.path.join(DATA, 'g2_leaf_pin.json'), encoding='utf-8') as f:
    pin = json.load(f)

wins = {w['tag']: w for w in pin['windows']}
w61 = wins['census(6,1)-SINGLE']
w81 = wins['census(8,1)-SINGLE']

# ---- 1. the (6,1) wall row
cert61 = [[b == 1 for b in map(int, s)] for s in w61['cert']]
b6 = [False, True, False, False, False, False]
zeros6 = [False] * 6
a6 = [True] + [False] * 5
check('(6,1) cert literals', cert61 == [b6, zeros6, a6])
check('(6,1) cert labels', [satOfBits(b) for b in cert61] == [True, False, True])
check('(6,1) banked_supplied empty', w61['banked_supplied'] == [])
check('(6,1) N pairs 716', w61['banked_N_pairs'] == 716)
check('(6,1) class counts', w61['enum_cap2']['N_cert_correct_functions'] == 218
      and w61['enum_cap2']['supplied'] == [])
plf = pin['pair_ledger_fixed']['checks']['census(6,1)-SINGLE']
check('(6,1) pair ledger N', plf['N_cert_correct_pairs'] == 716)
check('(6,1) 48 dodgers at 101000', plf['dodging_pairs_filtered']['101000'] == [668, 48])
check('(6,1) dodge matches banked', plf['dodge_matches_banked'] == True)
err61 = plf['dodging_pairs_filtered']['101000'][0] / plf['N_cert_correct_pairs']
check('(6,1) err-frac 0.933', abs(err61 - 668 / 716) < 1e-9 and abs(err61 - 0.933) < 5e-4)

# ---- 2. the (8,1) wall row
cert81 = [[b == 1 for b in map(int, s)] for s in w81['cert']]
b8 = [False, True] + [False] * 6
zeros8 = [False] * 8
a8 = [True] + [False] * 7
check('(8,1) cert literals', cert81 == [b8, zeros8, a8])
check('(8,1) cert labels', [satOfBits(b) for b in cert81] == [True, False, True])
check('(8,1) banked_supplied empty', w81['banked_supplied'] == [])
check('(8,1) N pairs 1392', w81['banked_N_pairs'] == 1392)
plf8 = pin['pair_ledger_fixed']['checks']['census(8,1)-SINGLE']
check('(8,1) 72 dodgers at 10100000',
      plf8['dodging_pairs_filtered']['10100000'] == [1320, 72])
check('(8,1) dodge matches banked', plf8['dodge_matches_banked'] == True)
err81 = 1320 / 1392
check('(8,1) err-frac', abs(err81 - 0.948) < 5e-4)

# ---- 3. the 110000 ledger + the bank's ten representative structures
d61 = pin['d61_diagnostics']
check('d61 ledger err-frac', abs(d61['banked_ledger_at_110000']['err_fraction'] - 0.847765) < 1e-6)
check('d61 ledger dodgers 109', d61['banked_ledger_at_110000']['dodging_pairs'] == 109)
check('d61 recomputed 109', d61['recomputed_dodgers_at_110000'] == 109)
check('d61 split 1+108', d61['one_effective_leaf_dodgers_rest_const0'] == 1
      and d61['two_leaf_dodgers'] == 108)
p110 = [True, True] + [False] * 4
check('110000 label', satOfBits(p110) == False)
check('110000 fresh', p110 not in cert61)
reps = d61['representative_dodger_structures']
check('d61 ten representative structures', len(reps) == 10)
for i, r in enumerate(reps):
    L = [leaf(r['head']['wires'], r['head']['tt']),
         leaf(r['rest']['wires'], r['rest']['tt'])]
    cor = all(orEval(L, b) == satOfBits(b) for b in cert61)
    dodge = orEval(L, p110) == satOfBits(p110)
    check('d61 structure %d cert-correct' % (i + 1), cor)
    check('d61 structure %d dodges at 110000' % (i + 1), dodge)

# ---- 4. THE FULL RE-DERIVATION of the walls' not-forms
def wall_dodgers(n, cert, b, z, a):
    """For every fresh OFF candidate: the Lean dodger construction, checked."""
    fresh_off = [list(t) for t in itertools.product([False, True], repeat=n)
                 if list(t) not in cert and satOfBits(list(t)) == False]
    check('fresh-OFF candidate count n=%d' % n, len(fresh_off) > 0)
    for p in fresh_off:
        # the case analysis of wall61_nosupply / wall81_nosupply
        js = [j for j in range(2, n) if p[j]]
        if js:
            j = js[0]
            L = [rowLeaf([1, j], b), rowLeaf([0, j], a)]
        elif not p[0] and not p[1]:
            L = [leaf([1], [False, True]), leaf([0], [False, True])]
        elif p[0] and p[1]:
            L = [rowLeaf([0, 1], b), rowLeaf([0, 1], a)]
        else:
            check('candidate branch consistency n=%d' % n, False)
            continue
        assert len(L) <= 2 and all(len(l[0]) <= 2 for l in L), 'class bounds'
        cor = all(orEval(L, x) == satOfBits(x) for x in cert)
        dodge = orEval(L, p) == satOfBits(p)
        tag = ''.join('1' if q else '0' for q in p)
        check('wall n=%d dodger at %s cert-correct' % (n, tag), cor)
        check('wall n=%d dodger at %s does-not-err' % (n, tag), dodge)
    return fresh_off

fresh6 = wall_dodgers(6, cert61, b6, zeros6, a6)
fresh8 = wall_dodgers(8, cert81, b8, zeros8, a8)

# the named entering points are candidates and are dodged
p61 = [True, False, True] + [False] * 3
check('101000 fresh+OFF', p61 not in cert61 and satOfBits(p61) == False)
check('101000 dodged', any(
    orEval([rowLeaf([1, j], b6), rowLeaf([0, j], a6)], p61) == False for j in (2, 3, 4, 5)))
pA5 = [True, False, True] + [False] * 5
check('10100000 fresh+OFF', pA5 not in cert81 and satOfBits(pA5) == False)
check('10100000 dodged', any(
    orEval([rowLeaf([1, j], b8), rowLeaf([0, j], a8)], pA5) == False for j in range(2, 8)))

# ---- 5. the w=1 re-opening (the A5 window, both cert readings)
a5rows = {t: pin['pair_ledger_fixed']['checks'][t] for t in
          ('a5-A5-CENSUS-PREFIX-s1', 'a5-A5-CENSUS-PREFIX-s2', 'a5-A5-CENSUS-PREFIX-s3',
           'a5-A5-FOUR-EXCL-P-s1', 'a5-A5-FOUR-EXCL-P-s2', 'a5-A5-FOUR-EXCL-P-s3')}
for t, r in a5rows.items():
    s = int(t[-1])
    check('%s N=%d' % (t, r['N_cert_correct_pairs']),
          r['N_cert_correct_pairs'] == (2, 25, 109)[s - 1])
    check('%s dodge 0' % t, r['dodging_pairs_filtered']['10100000'][1] == 0)
    check('%s matches banked' % t, r['N_matches_banked'] == True and r['dodge_matches_banked'] == True)

a5cert = cert81
a5excl = a5cert + [[True, False, True, False, False, True, False, False]]
check('four-excl-p cert labels', [satOfBits(x) for x in a5excl] == [True, False, True, True])
check('four-excl-p OFF set = {zeros8}', [x for x in a5excl if satOfBits(x) == False] == [zeros8])

def rowcheck_w1(cert, p):
    """G2RowCheck cert 1 a8 p, over every nodup support |S| <= 1 (in range)."""
    off = [x for x in cert if satOfBits(x) == False]
    for S in supports_upto(8, 1):
        if any(patIdx(S, o) == patIdx(S, a8) for o in off):
            continue  # collides with an OFF anchor: vacuous
        if patIdx(S, p) != patIdx(S, a8):
            return False
    return True

for cert_r, tag in ((a5cert, 'census-prefix'), (a5excl, 'four-excl-p')):
    for t in itertools.product([False, True], repeat=8):
        p = list(t)
        if p in cert_r or satOfBits(p):
            continue
        want = p[0]  # bit 0 set <=> supplied (the pinned mechanism's reading)
        got = rowcheck_w1(cert_r, p)
        check('rowcheck w=1 %s at %s' % (tag, ''.join('1' if q else '0' for q in p)),
              got == want)

# the supplied block == the fresh-OFF points with bit 0 set, at every rung/reading
sup_true = [list(t) for t in itertools.product([False, True], repeat=8)
            if list(t) not in a5cert and satOfBits(list(t)) == False and t[0]]
for t in ('a5-A5-CENSUS-PREFIX-s1', 'a5-A5-CENSUS-PREFIX-s2', 'a5-A5-CENSUS-PREFIX-s3',
          'a5-A5-FOUR-EXCL-P-s1', 'a5-A5-FOUR-EXCL-P-s2', 'a5-A5-FOUR-EXCL-P-s3'):
    supp = [[b == 1 for b in map(int, s)] for s in wins[t]['banked_supplied']]
    check('%s supplied block == region (87)' % t, supp == sup_true and len(supp) == 87)

# ---- 6. the Lean literals match the bank
def lean_list_bools(path, decl):
    src = open(path, encoding='utf-8').read()
    i = src.index(decl)
    j = src.index(':=', i)
    k = src.index('\n\n', j)
    body = src[j:k]
    pts = re.findall(r'\[((?:true|false)(?:\s*,\s*(?:true|false))*)\]', body)
    return [[c == 'true' for c in re.findall(r'true|false', pt)] for pt in pts]

lit_cert61 = lean_list_bools(os.path.join(LEAN, 'Block5y.lean'), 'def cert6s1y')
check('Lean cert6s1y == bank', lit_cert61 == cert61)
lit_a5p = lean_list_bools(os.path.join(LEAN, 'Block5u.lean'), 'def a5Prefix')
check('Lean a5Prefix == bank', lit_a5p == cert81)
lit_sup = lean_list_bools(os.path.join(LEAN, 'Block5y.lean'), 'def supplied_a5_w1')
check('Lean supplied_a5_w1 == bank (87)', lit_sup == sup_true and len(lit_sup) == 87)

# ---------------------------------------------------------------- verdict
print()
if FAIL:
    print('FAILED: %d check(s):' % len(FAIL))
    for f in FAIL:
        print(' -', f)
    sys.exit(1)
print('gen_block5aa: ALL CHECKS PASS — the walls\' provenance re-derives from the bank.')
print('FILTER instrument; exact only at the emitted windows (n in {6,8}, w in {1,2},')
print('s <= 3, the class enumerated). NO P vs NP claim anywhere.')
sys.exit(0)
