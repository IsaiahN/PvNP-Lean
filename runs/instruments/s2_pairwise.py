"""S2-PAIRWISE - the per-pair (point, head) witness existence check at the S2
falsified rungs: the decisive datum for the SelAC0 discharge's banked open item
(Block5i.lean's S2 batch-escape).

BACKGROUND. Block5i.lean banks the S2 batch-escape: `PairwiseDataS2` is the
per-pair data form - for each (F)-pair (g, rest), some OFF batch point + some
ON tip + some head witness at THAT PAIR'S OWN head h locking that pair's
gates; `batchF3_of_pairwiseData` (proven) shows the batch form structurally
evades the single-head lock. THE NOT-DISCHARGED ITEM: whether per-pair
(point, head) witnesses EXIST at the falsified rungs. S2PLACE's rows read the
single-head question only (NO at all 6 rungs: h_min = P + 1 > 2k_deep).

THE PER-PAIR QUESTION, REFRAMED PER-GATE (this instrument):
  for each gate g of each RECORDED cover event, with head requirement
    h_g = (max wire in g.wires) + 1   (the minimal head locking g - so (i)
  "g is head-locked at h_g" is TRIVIALLY TRUE by construction), does a HEAD
  WITNESS exist at the pair's own head h_g - i.e. is there an ON point a and
  an OFF batch point o such that the pair (o, a) satisfies the pairing
  structure, the BallAdj-analogue: o AGREES WITH a on the FIRST h_g BITS?
  THE CHEAP FORM: does ANY (OFF point, ON point) pair in the A-set agree on
  the first h_g bits?
    - YES for every gate  -> the per-pair data form is SATISFIABLE at this
      rung (the batch escape's premise holds empirically: the S2 selection
      attack's Route B is viable on the sampled rows);
    - NO for some gate    -> the per-pair form FAILS at this rung (the honest
      F-datum: even per-pair, the heads outrun the pair structure - the S2
      rung-limit deepens).

ALSO: the OFF batch points' availability per gate - for each gate g, the OFF
points o whose agreement with SOME ON point reaches h_g, counted (the batch's
candidate pool per pair).

THE INPUT is the banked rows (record/data/s2_sweep_results.json), NOT a
re-run; the point labels are re-derived with s2_placement.py's own
derive_labels (imported VERBATIM) and the tower with d_checker's own
tower_extract (imported VERBATIM). Cross-checked vs the banked
s2_placement.json (per-rung gate totals, P).

THE HONESTY: a FILTER check feeding the SelAC0 discharge's open item - the
loop-generated covers are a SAMPLE of the (F)-pairs, not all of them; the
window is the tiny toy one (n = 6, 8; w = 2; s <= 3); SATISFIABLE /
FAILS are per-rung EMPIRICAL verdicts on that sample, never a proof, and a
FAILS is a banked negative. NO P vs NP claim anywhere here or downstream.

Usage: python s2_pairwise.py   (no arguments; operates on the banked rows)
"""
import os
import sys
import json
import time

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import d_checker as dc                 # reused VERBATIM: RECD, tower_extract
import s2_placement as s2p             # reused VERBATIM: derive_labels, gate_census

RECD = dc.RECD
SRC = os.path.join(RECD, 's2_sweep_results.json')
PLACE = os.path.join(RECD, 's2_placement.json')
OUT = os.path.join(RECD, 's2_pairwise.json')
POOL_CAP = 8                           # pool member examples banked per gate


def agree_prefix_len(x, y):
    """the BallAdj-analogue datum: the length of x and y's common prefix
    (o agrees with a on the first h bits iff agree_prefix_len(o, a) >= h)."""
    m = 0
    for cx, cy in zip(x, y):
        if cx != cy:
            break
        m += 1
    return m


def pair_matrix(off_pts, on_pts):
    """every (OFF, ON) pair's agreement-prefix length; returns (best per OFF
    point, the global best pair, the full matrix rows)."""
    best_per_off = []
    rows = []
    g_best = (None, None, -1)
    for o in off_pts:
        row = []
        b = (None, -1)
        for a in on_pts:
            L = agree_prefix_len(o, a)
            row.append(L)
            if L > b[1]:
                b = (a, L)
            if L > g_best[2]:
                g_best = (o, a, L)
        best_per_off.append({'off': o, 'best_on': b[0], 'best_agreement': b[1]})
        rows.append(row)
    return best_per_off, g_best, rows


def analyze_run(run, place_run):
    n, w, s = run['n'], run['w'], run['s']
    labels, lab_meta = s2p.derive_labels(run)          # VERBATIM reuse
    on_pts = sorted({x for x, l in zip(run['A'], labels) if l == 'ON'})
    off_pts = sorted({x for x, l in zip(run['A'], labels) if l == 'OFF'})

    tow = dc.tower_extract(on_pts, n)                  # VERBATIM reuse
    tip, k_deep = tow['tip'], tow['k_deep']
    two_k_deep = 2 * k_deep if k_deep is not None else None

    # the (OFF, ON) pair-agreement profile
    best_per_off, g_best, rows = pair_matrix(off_pts, on_pts)
    M = g_best[2] if g_best[2] >= 0 else None

    # ---- per cover event, per gate: the per-pair witness question ----
    gates, per_cover = s2p.gate_census(run)            # VERBATIM reuse
    per_gate = []
    per_cover_records = []
    for ev in run.get('cover_events') or []:
        ev_gates = []
        for ci, circ in enumerate(ev.get('circuits') or []):
            for gi, g in enumerate(circ.get('gates') or []):
                wires = list(g['wires'])
                h_g = max(wires) + 1                   # g's own minimal locking head
                # (i) trivially true: max(wires) = h_g - 1 < h_g by construction.
                # (ii) the pairing structure: some (o, a) with agreement >= h_g.
                pool = [b for b in best_per_off if b['best_agreement'] >= h_g]
                witness = bool(pool)
                if witness:
                    bp = max(pool, key=lambda b: b['best_agreement'])
                    best = {'off': bp['off'], 'on': bp['best_on'],
                            'agreement': bp['best_agreement']}
                else:
                    best = None
                rec = {'step': ev['step'], 'circuit_idx': ci, 'gate_idx': gi,
                       'wires': wires, 'tt_str': g['tt_str'], 'max_wire': max(wires),
                       'h_g': h_g,
                       'head_lock_trivial': True,
                       'pair_witness': witness,
                       'best_pair': best,
                       'batch_pool_count': len(pool),
                       'batch_pool_examples': [b['off'] for b in pool[:POOL_CAP]]}
                per_gate.append(rec)
                ev_gates.append(rec)
        per_cover_records.append({'step': ev['step'],
                                  'n_gates': len(ev_gates),
                                  'all_gates_witnessed': all(r['pair_witness'] for r in ev_gates),
                                  'max_h_g': max(r['h_g'] for r in ev_gates),
                                  'gates': ev_gates})

    total = len(per_gate)
    failed = [r for r in per_gate if not r['pair_witness']]
    sat = not failed
    verdict = ('SATISFIABLE - every recorded cover gate has a per-pair (OFF, ON) '
               'witness at its own head h_g' if sat else
               'FAILS - %d/%d gate(s) have h_g beyond every (OFF, ON) pair\'s '
               'agreement length' % (len(failed), total))

    # ---- crosscheck vs the banked s2_placement.json ----
    pl = (place_run or {}).get('placement') or {}
    tow_rec = (place_run or {}).get('tower') or {}
    xchk = {'gate_total_match': total == pl.get('total_gates'),
            'P_match': (max(r['h_g'] for r in per_gate) - 1 if per_gate else None)
                       == pl.get('P_gate_deepest_wire_read'),
            'tip_match': tip == tow_rec.get('tip'),
            'two_k_deep_match': two_k_deep == tow_rec.get('two_k_deep')}
    xchk['ok'] = all(xchk.values())
    if not xchk['ok']:
        raise SystemExit('PLACEMENT-BANK CROSSCHECK MISMATCH at (n=%d, w=%d, s=%d): %r'
                         % (n, w, s, xchk))

    return {'n': n, 'w': w, 's': s,
            'verdict_row': run.get('verdict'),
            'tower': {'tip': tip, 'k_deep': k_deep, 'two_k_deep': two_k_deep,
                      'extraction': "d_checker's own tower_extract, imported verbatim"},
            'label_derivation': {'meta': lab_meta,
                                 'on_points': [x for x, l in zip(run['A'], labels) if l == 'ON'],
                                 'off_points': [x for x, l in zip(run['A'], labels) if l == 'OFF']},
            'A_set': {'on_count': len(on_pts), 'off_count': len(off_pts)},
            'pair_agreement': {'max_agreement_any_pair': M,
                               'best_pair': {'off': g_best[0], 'on': g_best[1],
                                             'agreement': g_best[2]} if g_best[2] >= 0 else None,
                               'per_off_point_best': best_per_off,
                               'matrix_off_x_on': rows},
            'gates_total': total,
            'h_min_over_gates': (max(r['h_g'] for r in per_gate) if per_gate else None),
            'h_max_needed_vs_max_agreement': {
                'max_h_g': max((r['h_g'] for r in per_gate), default=None),
                'max_pair_agreement': M,
                'heads_outrun_pairs': bool(per_gate and M is not None
                                           and max(r['h_g'] for r in per_gate) > M)},
            'per_gate': per_gate,
            'per_cover': per_cover_records,
            'gates_failed': [{'step': r['step'], 'wires': r['wires'],
                              'tt_str': r['tt_str'], 'h_g': r['h_g']} for r in failed],
            'pairwise_verdict': verdict,
            'pairwise_satisfiable': sat,
            'record_crosscheck': xchk}


def print_detail(r):
    pa = r['pair_agreement']
    print('=' * 78)
    print('== (n=%d, w=%d, s=%d)  row verdict: %s' % (r['n'], r['w'], r['s'], r['verdict_row']))
    print('   tower: tip %s, 2k_deep=%s | ON %d, OFF %d (labels re-derived verbatim)'
          % (r['tower']['tip'], r['tower']['two_k_deep'],
             r['A_set']['on_count'], r['A_set']['off_count']))
    print('   PAIR STRUCTURE: max (OFF, ON) agreement-prefix M = %s at pair (%s, %s)'
          % (pa['max_agreement_any_pair'],
             pa['best_pair']['off'] if pa['best_pair'] else '-',
             pa['best_pair']['on'] if pa['best_pair'] else '-'))
    for b in pa['per_off_point_best']:
        print('     OFF %s -> best ON %s, agreement %d'
              % (b['off'], b['best_on'], b['best_agreement']))
    print('   PER-GATE PER-PAIR QUESTION (h_g = max_wire + 1; head-lock trivially true;'
          ' witness = some (OFF, ON) pair agrees on the first h_g bits):')
    for cv in r['per_cover']:
        print('   cover step %2d (%d gates, all witnessed: %s):'
              % (cv['step'], cv['n_gates'], cv['all_gates_witnessed']))
        for g in cv['gates']:
            if g['pair_witness']:
                bp = g['best_pair']
                print('     wires %-9s tt %s  h_g=%d  WITNESS  pool=%d  e.g. (%s, %s) agree %d'
                      % (str(g['wires']), g['tt_str'], g['h_g'], g['batch_pool_count'],
                         bp['off'], bp['on'], bp['agreement']))
            else:
                print('     wires %-9s tt %s  h_g=%d  NO-WITNESS  pool=0  '
                      '(h_g exceeds every pair\'s agreement, max %d)'
                      % (str(g['wires']), g['tt_str'], g['h_g'],
                         pa['max_agreement_any_pair']))
    print('   PAIRWISE VERDICT: %s' % r['pairwise_verdict'])
    print('   record crosscheck vs s2_placement.json: ok=%s' % r['record_crosscheck']['ok'])


def print_table(runs):
    print()
    print('FINAL TABLE (per rung; hmax = max h_g = P + 1; M = max (OFF, ON) agreement;'
          ' fail = gates with h_g > M; PAIRWISE = the per-pair form verdict')
    hdr = (' n w  s  2k_d  hmax   M  gates  fail  POOLWISE  PAIRWISE')
    print(hdr)
    print('-' * len(hdr))
    for r in runs:
        hg = r['h_max_needed_vs_max_agreement']
        print(' %2d %2d %2d %4s %5s %3s %5d %5d %9s  %s' % (
            r['n'], r['w'], r['s'],
            '-' if r['tower']['two_k_deep'] is None else r['tower']['two_k_deep'],
            '-' if hg['max_h_g'] is None else hg['max_h_g'],
            '-' if hg['max_pair_agreement'] is None else hg['max_pair_agreement'],
            r['gates_total'], len(r['gates_failed']),
            'OK' if not hg['heads_outrun_pairs'] else 'OUTRUN',
            'SATISFIABLE' if r['pairwise_satisfiable'] else 'FAILS'))
    print()
    if all(r['pairwise_satisfiable'] for r in runs):
        print('OVERALL S2 BATCH-ESCAPE STATUS: SATISFIABLE at every rung - the per-pair')
        print('(point, head) witnesses EXIST empirically on the sampled rows; the batch')
        print('escape\'s premise (PairwiseDataS2\'s data form) holds at the falsified rungs')
        print('(the S2 selection attack\'s Route B viable ON THIS SAMPLE).')
    elif not any(r['pairwise_satisfiable'] for r in runs):
        print('OVERALL S2 BATCH-ESCAPE STATUS: FAILS at every rung - even per-pair, the')
        print('heads outrun the pair structure on the sampled rows (the honest F-datum:')
        print('the S2 rung-limit deepens; the batch escape\'s premise fails empirically).')
    else:
        sat = [r for r in runs if r['pairwise_satisfiable']]
        fai = [r for r in runs if not r['pairwise_satisfiable']]
        print('OVERALL S2 BATCH-ESCAPE STATUS: MIXED - SATISFIABLE at %d rung(s) %s,'
              % (len(sat), [(r['n'], r['w'], r['s']) for r in sat]))
        print('FAILS at %d rung(s) %s (the honest F-datum: the S2 rung-limit deepens).'
              % (len(fai), [(r['n'], r['w'], r['s']) for r in fai]))


def main():
    t0 = time.perf_counter()
    print('=' * 78)
    print('S2-PAIRWISE - the per-pair (point, head) witness existence check at the')
    print('  S2 falsified rungs (SelAC0 discharge\'s banked open item, Block5i.lean)')
    print('  source: %s' % os.path.relpath(SRC, os.path.dirname(RECD)))
    print('  reuse: s2_placement.derive_labels / gate_census + d_checker.tower_extract,')
    print('         imported VERBATIM; crosschecked vs the banked s2_placement.json')
    print('  per gate: h_g = max(wires) + 1; head-lock trivially true; the pairing')
    print('  structure = the BallAdj-analogue: some (OFF, ON) pair agrees on the')
    print('  first h_g bits; pool = OFF points reaching h_g with SOME ON point')
    print('  HONESTY: FILTER check feeding SelAC0\'s discharge open item; the sampled')
    print('           covers are a SAMPLE of the (F)-pairs. SATISFIABLE/FAILS are')
    print('           empirical verdicts, never a proof. NO P vs NP claim anywhere.')
    print('=' * 78, flush=True)

    with open(SRC, encoding='utf-8') as f:
        rows = json.load(f)
    with open(PLACE, encoding='utf-8') as f:
        place = json.load(f)
    pmap = {(r['n'], r['w'], r['s']): r for r in place['runs']}
    runs = [analyze_run(run, pmap.get((run['n'], run['w'], run['s'])))
            for run in rows['runs']]
    for r in runs:
        print_detail(r)
    print_table(runs)

    all_ok = all(r['record_crosscheck']['ok'] for r in runs)
    print()
    print('RECORD CROSSCHECK (vs the banked s2_placement.json blocks): %s'
          % ('ALL MATCH' if all_ok else 'MISMATCH PRESENT'))

    bank = {'meta': {
        'instrument': ('s2_pairwise.py - the per-pair (point, head) witness existence '
                       'check at the S2 falsified rungs; the decisive datum for the '
                       'SelAC0 discharge\'s banked open item (Block5i.lean\'s S2 '
                       'batch-escape, PairwiseDataS2 / batchF3_of_pairwiseData)'),
        'source_rows': 'record/data/s2_sweep_results.json (the banked rows, re-analyzed - not re-run)',
        'crosscheck_bank': 'record/data/s2_placement.json (per-rung gate totals, P, tip)',
        'rungs': [{'n': r['n'], 'w': r['w'], 's': r['s']} for r in runs],
        'label_derivation': ('re-derived with s2_placement.py\'s own derive_labels, '
                             'imported verbatim (A[0] = the first ON err; the (on, off) '
                             'delta bookkeeping; unattributable suffixes excluded)'),
        'tower_extraction': ("d_checker's own tower_extract, imported verbatim; the tip "
                             "is the deepest ON 1010-anchored point"),
        'per_pair_question': ('per gate g of every recorded cover event: h_g = '
                              '(max wire in g.wires) + 1 (g\'s own minimal locking head, '
                              'so head-lock at h_g is trivially true); the head witness '
                              '= some ON point a and OFF batch point o with o agreeing '
                              'with a on the first h_g bits (the BallAdj-analogue); '
                              'the cheap form: does ANY (OFF, ON) pair in the A-set '
                              'agree on the first h_g bits'),
        'pool': ('per gate, the OFF points whose agreement with SOME ON point reaches '
                 'h_g - the batch\'s candidate pool for that pair'),
        'reading': ('SATISFIABLE at a rung = every sampled gate has a per-pair witness '
                    '(the batch escape\'s premise holds empirically there - the S2 '
                    'selection attack\'s Route B viable on the sample); FAILS = some '
                    'gate\'s h_g exceeds every (OFF, ON) pair\'s agreement length (the '
                    'honest F-datum: even per-pair the heads outrun the pair structure '
                    '- the S2 rung-limit deepens)'),
        'honesty': ('FILTER check feeding the SelAC0 discharge\'s open item, never a '
                    'proof; the loop-generated covers are a SAMPLE of the (F)-pairs, '
                    'not all of them; the window is the tiny toy one (n = 6, 8; w = 2; '
                    's <= 3); a FAILS verdict is a BANKED NEGATIVE. NO P vs NP claim '
                    'and NO P != NP claim anywhere here or downstream.'),
        'record_crosscheck_all_match': all_ok,
        'runtime_total_s': round(time.perf_counter() - t0, 2),
    }, 'runs': runs}
    os.makedirs(RECD, exist_ok=True)
    with open(OUT, 'w', encoding='utf-8') as f:
        json.dump(bank, f, indent=1)
    print()
    print('JSON banked: %s (%d rungs)' % (OUT, len(runs)))
    print()
    print('HONESTY: these per-pair verdicts and pool counts are per-rung EMPIRICAL data')
    print('for the SelAC0 discharge\'s open item - a filter check, never a proof; the')
    print('sampled covers are not all (F)-pairs. NO P vs NP claim anywhere.')
    print('total runtime: %.2fs' % (time.perf_counter() - t0))
    sys.exit(0)


if __name__ == '__main__':
    main()
