#!/usr/bin/env python3
"""
gen_block5q.py - THE GENERATOR for LeanReceipts/LeanReceipts/Block5q.lean
(the S2 Route B's completion at the sampled windows).

Provenance (the banked sources, mirrored EXACTLY):
  - PvNP-Lean/runs/instruments/s2_sweep.py build_class : the census spec (the
    support-2 rich gate class at n = 6/8, BridgeAc0R's MidRich mirrored: wires
    Nodup (sorted-ascending combos, |wires| <= 2, INCLUDING the empty support)
    + tt of length 2^|wires|, patIdx MSB-first over the list order, the top OR,
    richSize = the gate count), enumerated EXACTLY at the window and deduped by
    OR-function (gates: first/minimal-support rep, k ascending; circuits:
    unordered index combos i<j<(k), deduped keeping the lexicographically first
    combo per mask, level-3 dropping everything already kept at levels 1-2);
  - record/data/s2_sweep_results.json : the runs (the FINAL-STEP covers = each
    run's last cover event) and the banked census counts;
  - record/data/intersection_correct.json : the CERT-CORRECT pair class (the
    corrected intersection's bank: defPairF3 at the ENTERING cert = A[:-1],
    p = A[-1]), the per-rung verdicts (PADDED x SINGLE) and the s=1 dodging
    pairs.

The generator RE-DERIVES every banked count and exits 1 on any mismatch:
  gates_distinct 164/298, circuits_distinct_by_richSize (1/2/3), the (F)-class
  sizes (716/2716/46792 and 1392/0/40), the s=1 dodgers (48/72), the banked
  dodger reps, and the FINAL-STEP covers (correct on cert, first err = p).
It then emits the Lean literals for Block5q.lean.

NO P vs NP claim anywhere. Filter-level receipts only.
"""
import json, sys, os, itertools

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))  # LeanReceipts/
REPO = os.path.dirname(ROOT)
DATA = os.path.join(REPO, 'record', 'data')

# ---------------------------------------------------------------- the toy parser
# Statement.lean's prefix-free encoding, mirrored exactly (satOfBits).
def parse_len(s):
    fuel = len(s)
    def go(f, t):
        if f == 0:
            return None
        if len(t) >= 2 and t[0] == 0 and t[1] == 0:
            return (('fls',), 2)
        if len(t) >= 3 and t[0] == 0 and t[1] == 1 and t[2] == 0:
            return (('va',), 3)
        if len(t) >= 3 and t[0] == 0 and t[1] == 1 and t[2] == 1:
            return (('vb',), 3)
        if len(t) >= 2 and t[0] == 1 and t[1] == 0:
            r = go(f - 1, t[2:])
            if r is None:
                return None
            return (('neg', r[0]), r[1] + 2)
        return None
    return go(fuel, s)

def evalF(f, x, y):
    k = f[0]
    if k == 'fls': return False
    if k == 'va': return x
    if k == 'vb': return y
    if k == 'neg': return not evalF(f[1], x, y)
    if k == 'and': return evalF(f[1], x, y) and evalF(f[2], x, y)
    if k == 'or': return evalF(f[1], x, y) or evalF(f[2], x, y)
    raise AssertionError(k)

def satF(f):
    return (evalF(f, False, False) or evalF(f, False, True) or
            evalF(f, True, False) or evalF(f, True, True))

def sat_bits(s):
    r = parse_len(s)
    if r is None:
        return False
    return satF(r[0])

# ---------------------------------------------------------------- gates / masks
def gate_mask(n, ws, tt, cache={}):
    """the gate's function over all 2^n inputs as an int bitmask (input v -> bit v);
    input v: a = MSB-first bits, a[i] = bit (n-1-i) of v; the tt row = patIdx ws a
    (MSB-first over the wire list order)."""
    ws = tuple(ws); tt = tuple(tt)
    key = (n, ws, tt)
    if key in cache:
        return cache[key]
    m = 0
    for v in range(1 << n):
        row = 0
        for w in ws:
            row = (row << 1) | ((v >> (n - 1 - w)) & 1)
        val = tt[row] if row < len(tt) else 0
        if val:
            m |= 1 << v
    cache[key] = m
    return m

def build_class(n, w=2, s_max=3):
    """build_class EXACTLY as s2_sweep.py: gates = sorted-ascending wire combos
    (k = 0,1,2), tt all 2^k tables, deduped by mask keeping the first (k ascending
    = minimal support); the gate list ordered by ascending mask value.
    circuits: level-2 = unordered pairs i<j over the gate list, deduped by mask
    keeping the lex-first pair; level-3 = unordered triples i<j<k, deduped by
    mask keeping the lex-first triple, dropping every mask already kept at
    levels 1-2."""
    N_IN = 1 << n
    base = {}
    for k in range(w + 1):
        for S in itertools.combinations(range(n), k):
            for tt in itertools.product((0, 1), repeat=1 << k):
                m = gate_mask(n, S, tt)
                if m not in base:
                    base[m] = (S, tt)
    base_items = sorted(base.items())          # ascending mask value
    B = len(base_items)
    base_masks = [m for m, _ in base_items]
    base_reps = [rep for _, rep in base_items]
    base_index = {m: i for i, (m, _) in enumerate(base_items)}

    # level 2: pairs i < j, dedup by mask, keep lex-first
    lvl2 = {}
    for i in range(B):
        mi = base_masks[i]
        for j in range(i + 1, B):
            m = mi | base_masks[j]
            if m not in lvl2:
                lvl2[m] = (i, j)
    lvl2_items = sorted(lvl2.items())          # ascending mask (the instrument's lexsort order)
    lvl2_masks = [m for m, _ in lvl2_items]
    lvl2_reps = [rep for _, rep in lvl2_items]

    # level 3: triples i < j < k, dedup by mask, keep lex-first, drop already-kept
    seen12 = set(base_masks) | set(lvl2_masks)
    lvl3 = {}
    for i in range(B):
        mi = base_masks[i]
        for j in range(i + 1, B):
            mij = mi | base_masks[j]
            for k in range(j + 1, B):
                m = mij | base_masks[k]
                if m not in lvl3 and m not in seen12:
                    lvl3[m] = (i, j, k)
    lvl3_items = sorted(lvl3.items())
    lvl3_masks = [m for m, _ in lvl3_items]
    lvl3_reps = [rep for _, rep in lvl3_items]

    census = {'gates': B,
              'by_richSize': {1: B, 2: len(lvl2_items), 3: len(lvl3_items)},
              'total': B + len(lvl2_items) + len(lvl3_items)}
    return dict(n=n, base_items=base_items, base_masks=base_masks,
                base_reps=base_reps, base_index=base_index,
                lvl2_masks=lvl2_masks, lvl2_reps=lvl2_reps,
                lvl3_masks=lvl3_masks, lvl3_reps=lvl3_reps, census=census)

def build_all():
    checks = []
    def ck(name, got, want):
        ok = got == want
        checks.append((name, ok, got, want))
        if not ok:
            print('MISMATCH %s: got %r want %r' % (name, got, want))
        return ok

    sweep = json.load(open(os.path.join(DATA, 's2_sweep_results.json')))
    inter = json.load(open(os.path.join(DATA, 'intersection_correct.json')))
    iruns = {(r['n'], r['s']): r for r in inter['runs']}
    sruns = {(r['n'], r['s']): r for r in sweep['runs']}

    windows = {}
    for n in (6, 8):
        C = build_class(n)
        cb = sweep['meta']['class_builds'][str(n)]
        ck('census%d gates_distinct' % n, C['census']['gates'], cb['gates_distinct'])
        ck('census%d richSize1' % n, C['census']['by_richSize'][1], cb['circuits_distinct_by_richSize']['1'])
        ck('census%d richSize2' % n, C['census']['by_richSize'][2], cb['circuits_distinct_by_richSize']['2'])
        ck('census%d richSize3' % n, C['census']['by_richSize'][3], cb['circuits_distinct_by_richSize']['3'])
        ck('census%d total' % n, C['census']['total'], cb['circuits_distinct_total'])
        ck('census%d const-false gate present' % n, 0 in C['base_index'], True)
        windows[n] = C
        print('census n=%d: gates %d, lvl2 %d, lvl3 %d' %
              (n, C['census']['gates'], C['census']['by_richSize'][2], C['census']['by_richSize'][3]))

    # ------------------------------------------------------------ the rungs
    def bits_str(s):
        return [1 if ch == '1' else 0 for ch in s]

    for (n, s) in [(6, 1), (6, 2), (6, 3), (8, 1), (8, 2), (8, 3)]:
        C = windows[n]
        run = iruns[(n, s)]
        A = [bits_str(a) for a in run['A']]
        cert = A[:-1]
        p = bits_str(run['entering_point'])
        labels_A = [sat_bits(a) for a in A]
        # cross-check the labels against the run's own ON/OFF bookkeeping
        onpts = set(run.get('weights', {}).keys())
        sep = set(run.get('sep', []))
        if sep:
            ck('n%d s%d sep-ON labels' % (n, s),
               all(labels_A[i] for i, a in enumerate(A) if a and ''.join(str(b) for b in a) in sep), True)
        if onpts:
            ck('n%d s%d weight-ON labels' % (n, s),
               all(labels_A[i] for i, a in enumerate(A) if a and ''.join(str(b) for b in a) in onpts), True)
        labels = [sat_bits(a) for a in cert]
        ck('n%d s%d p_off' % (n, s), int(sat_bits(p)), run['entering_point_sat'])
        p_idx = sum(b << (n - 1 - i) for i, b in enumerate(p))
        ON = 0
        OFF = 0
        for a, lab in zip(cert, labels):
            v = sum(b << (n - 1 - i) for i, b in enumerate(a))
            if lab:
                ON |= 1 << v
            else:
                OFF |= 1 << v

        # the <=s rest class (the PADDED pool's OR-function class), each function
        # with its kept representative, padded to richSize s by the absorbed
        # constant-false gate (index of mask 0)
        c0 = C['base_index'][0]
        if s == 1:
            rest_list = [(C['base_masks'][i], (i,)) for i in range(C['census']['gates'])]
        elif s == 2:
            rest_list = ([(C['base_masks'][i], (i, c0)) for i in range(C['census']['gates'])]
                         + [(m, rep) for m, rep in zip(C['lvl2_masks'], C['lvl2_reps'])])
        else:
            rest_list = ([(C['base_masks'][i], (i, c0, c0)) for i in range(C['census']['gates'])]
                         + [(m, rep + (c0,)) for m, rep in zip(C['lvl2_masks'], C['lvl2_reps'])]
                         + [(m, rep) for m, rep in zip(C['lvl3_masks'], C['lvl3_reps'])])
        # the (F)-class: heads x rests, cert-correct, split by the p-bit;
        # head-major order (the Lean compatList's own scan order)
        heads = list(range(C['census']['gates']))
        F = []
        dodgers = []
        for hi in heads:
            hm = C['base_masks'][hi]
            for j, (rm, rrep) in enumerate(rest_list):
                pm = hm | rm
                if (pm & ON) == ON and (pm & OFF) == 0:
                    if (pm >> p_idx) & 1:
                        F.append((hi, j, rrep))
                    else:
                        dodgers.append((hi, j, rrep))
        pool = run['variants']['ENTERING']['pools']['PADDED_x_SINGLE']
        ck('n%d s%d F-class size' % (n, s), len(F) + len(dodgers),
           pool['N_cert_correct_pairs'])
        if s == 1:
            want_dodge = pool['covers']['RUNG-UNION']['misclassAt_entering_point']['dodging_pairs']
            ck('n%d s%d dodgers' % (n, s), len(dodgers), want_dodge)
        elif s >= 2:
            ck('n%d s%d dodge=0 (supplied)' % (n, s), len(dodgers), 0)

        # the FINAL-STEP cover (the run's last cover event): correct on cert,
        # first err = p
        ev = sruns[(n, s)]['cover_events'][-1]['circuits']
        cmask = 0
        for c in ev:
            for g in c['gates']:
                cmask |= gate_mask(n, g['wires'], g['tt'])
        ck('n%d s%d final cover correct on cert' % (n, s),
           (cmask & ON) == ON and (cmask & OFF) == 0, True)
        first_err = None
        for v in range(1 << n):
            if (cmask >> v) & 1 != int(sat_bits([(v >> (n - 1 - i)) & 1 for i in range(n)])):
                first_err = v
                break
        ck('n%d s%d final cover firstErr = p' % (n, s), first_err, p_idx)

        # resistance per level: over the FULL A (the rung's WITNESS content:
        # expect 0 at r = s) and over the ENTERING cert A[:-1] (the route-B
        # step's input side)
        AON = 0
        AOFF = 0
        for a, lab in zip(A, labels_A):
            v = sum(b << (n - 1 - i) for i, b in enumerate(a))
            if lab: AON |= 1 << v
            else: AOFF |= 1 << v
        cls_masks = {0: [0],
                     1: list(C['base_masks']),
                     2: list(C['base_masks']) + list(C['lvl2_masks']),
                     3: list(C['base_masks']) + list(C['lvl2_masks']) + list(C['lvl3_masks'])}
        fullA = {}
        ent = {}
        for r in range(0, s + 1):
            fullA[r] = sum(1 for m in cls_masks[r] if (m & AON) == AON and (m & AOFF) == 0)
            ent[r] = sum(1 for m in cls_masks[r] if (m & ON) == ON and (m & OFF) == 0)
        ck('n%d s%d full-A resistance at r=%d' % (n, s, s), fullA[s], 0)
        print('n%d s%d resistance counts: full-A %s | entering-cert %s' %
              (n, s, {r: fullA[r] for r in range(0, s + 1)},
               {r: ent[r] for r in range(0, s + 1)}))

        C.setdefault('rungs', {})[s] = dict(cert=cert, p=p, p_idx=p_idx, labels=labels,
                                            labelsA=labels_A, A=A, F=F, dodgers=dodgers,
                                            cover=ev, rest_list=rest_list)

    # ------------------------------------------------------------ the s=1 dodger reps
    for (n, s) in [(6, 1), (8, 1)]:
        run = iruns[(n, s)]
        dp = run['variants']['ENTERING']['pools']['PADDED_x_SINGLE']['covers']['RUNG-UNION']['dodgers_at_entering_point']['rep_dodging_pair']
        hr = dp['head_rep']['member']['gates'][0]
        rr = dp['rest_rep']['member']['gates'][0]
        hm = gate_mask(n, hr['wires'], [int(c) for c in hr['tt']])
        rm = gate_mask(n, rr['wires'], [int(c) for c in rr['tt']])
        pm = hm | rm
        R = windows[n]['rungs'][s]
        ON = 0; OFF = 0
        for a, lab in zip(R['cert'], R['labels']):
            v = sum(b << (n - 1 - i) for i, b in enumerate(a))
            if lab: ON |= 1 << v
            else: OFF |= 1 << v
        cert_ok = (pm & ON) == ON and (pm & OFF) == 0
        silent = ((pm >> R['p_idx']) & 1) == 0
        ck('n%d s%d banked dodger rep is cert-correct+silent' % (n, s), cert_ok and silent, True)
        R['dodger_rep'] = (hr, rr)

    nbad = sum(1 for _, ok, _, _ in checks if not ok)
    print('checks: %d total, %d failed' % (len(checks), nbad))
    if nbad:
        sys.exit(1)
    print('ALL BANKED COUNTS REPRODUCED.')
    return windows, sruns, iruns


def main():
    windows, sruns, iruns = build_all()
    import emit_block5q
    emit_block5q.emit(windows, sruns, iruns,
                      os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                                   'LeanReceipts'))

if __name__ == '__main__':
    main()
