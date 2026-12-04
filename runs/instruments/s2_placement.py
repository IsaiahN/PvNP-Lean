"""S2-PLACEMENT - the S2 placement analysis on the BANKED s2_sweep rows
(record/data/s2_sweep_results.json): the empirical check feeding the S2
selection attack (SelAC0's discharge analogue, Block5f.lean).

THE INPUT is the banked rows, NOT a re-run: every cover event's circuits are
already recorded with each gate's (wires, tt) - the Lean MidRich literals - so
this instrument is a pure re-analysis at trivial runtime.

PER RUNG (n, w, s):
  1. THE TOWER, RE-EXTRACTED from the A-set with d_checker's own logic
     (t_of / tower_extract, imported VERBATIM via the dc reuse rail): the
     deepest ON 1010-anchored point -> the tip, 2k_deep. The A-set's point
     labels are RE-DERIVED from the recorded cover-event (on, off) deltas +
     the run-level totals (the loop's structure fixes them: A[0] is the first
     ON err; every later point's label is the (on, off) delta it produced;
     the post-last-event suffix is attributed from the run totals). The
     re-extraction is CROSS-CHECKED against the recorded tower block.
  2. EVERY GATE of every recorded cover circuit: max(wires) = gateMaxWire
     (the deepest wire the gate reads) -> classified against the tower head:
       locked at 2k_deep   (max_wire <  2k_deep: inside HeadLockedAtS2 (2*k_deep)'s scope)
       boundary            (max_wire == 2k_deep: reads a wire AT the tip's depth)
       BEYOND-TIP / escape (max_wire >  2k_deep: reads PAST the tip - the
                            escapeGate form, banked kernel-checked in
                            Block5f.lean as escapeGate / escapeGate_maxWire /
                            escapeGate_reads_past_tip: wires [1, 7], tt 0010,
                            wire 7 > 6 = the n=8/s=2 tip's depth)
     plus the k-sweep: locked at 2k for EVERY candidate k = 1..k_deep.
  3. THE PER-RUNG PLACEMENT PROFILE: the fraction of gates head-locked at each
     candidate k, the deepest wire read per cover, P = the deepest wire read
     over all covers, the wire histogram, the escape-gate count per rung, and
     the covers containing an escape gate.
  4. THE SELAC0-DISCHARGE DATUM: for the S2 selection attack the question is
     whether a certified head h exists at which the (F)-pairs' repairing gates
     are head-locked - the D1'/D2' precondition analogue. Read off the rows:
     does ANY h <= 2k_deep exclude all the falsifying gates?  HeadLockedAtS2 h
     holds for a gate iff max_wire < h, so the minimal sufficient head is
     h_min = P + 1, and an admissible h <= 2k_deep exists iff P < 2k_deep.
     Reported BOTH ways:
       (a) the FULL reading: any h <= 2k_deep locking ALL cover gates;
       (b) the ESCAPE reading: any h <= 2k_deep locking the beyond-tip gates
           alone (needs h >= max_wire + 1 > 2k_deep + 1 - excluded by the
           head's own form whenever an escape gate exists).
     Each h in 0..2k_deep gets its own not-locked count (the per-h sweep).
  5. OUTPUT: the printed per-rung table + the bank record/data/s2_placement.json.

THE HONESTY: a FILTER check feeding SelAC0's discharge analysis - the
loop-generated covers are a SAMPLE of the (F)-pairs, not all of them, the
window is the tiny toy one (n = 6, 8; w = 2; s <= 3), and a falsified
placement datum is a BANKED NEGATIVE for the helpers
(TailHeadLockedS2 / RestHeadLockedS2 / PairHeadLockedS2 are HYPOTHESIS-forms
in Block5f.lean precisely because of rows like these). NO P vs NP claim
anywhere here or downstream.

Usage: python s2_placement.py   (no arguments; operates on the banked rows)
"""
import os
import sys
import json
import time

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import d_checker as dc   # reused VERBATIM: RECD, t_of, tower_extract, off_ball_profile

RECD = dc.RECD
SRC = os.path.join(RECD, 's2_sweep_results.json')
OUT = os.path.join(RECD, 's2_placement.json')
EXAMPLE_CAP = 8          # falsifier examples printed/banked per (rung, k)


def derive_labels(run):
    """the A-set's point labels, re-derived from the loop's own bookkeeping.

    The s2_sweep loop appends exactly one point per step and records the
    (on, off) counts at each cover event's start; A[0] is the first ON err.
    Returns (labels, meta) with labels[i] in {'ON', 'OFF', None}; None marks a
    point whose label the recorded bookkeeping cannot pin (F-relevant, and
    excluded from the tower re-extraction)."""
    A = run.get('A') or []
    evs = run.get('cover_events') or []
    labels = [None] * len(A)
    meta = {'method': ('A[0] = the first ON err; label(A[i]) for i < len(events) = the '
                       '(on, off) delta event i records vs event i-1; the post-last-event '
                       'suffix is attributed from the run-level totals'),
            'consistent': True, 'suffix_ambiguous': False, 'notes': []}
    if not A:
        meta['notes'].append('empty A-set')
        return labels, meta
    if not evs:
        meta['consistent'] = False
        meta['notes'].append('no cover events recorded - labels unpinned')
        return labels, meta
    if evs[0]['on'] == 1 and evs[0]['off'] == 0:
        labels[0] = 'ON'
    else:
        meta['consistent'] = False
        meta['notes'].append('event 0 is (on=%d, off=%d), not (1, 0) - A[0] left unpinned'
                             % (evs[0]['on'], evs[0]['off']))
    for i in range(1, len(evs)):
        if labels[i] is not None:
            continue
        d_on = evs[i]['on'] - evs[i - 1]['on']
        d_off = evs[i]['off'] - evs[i - 1]['off']
        if (d_on, d_off) == (1, 0):
            labels[i] = 'ON'
        elif (d_on, d_off) == (0, 1):
            labels[i] = 'OFF'
        else:
            meta['consistent'] = False
            meta['notes'].append('event %d->%d delta (%d, %d) is not a single append'
                                 % (i - 1, i, d_on, d_off))
    # the post-last-event suffix
    m = len(A) - len(evs)
    if m > 0:
        d_on = run['on'] - evs[-1]['on']
        d_off = run['off'] - evs[-1]['off']
        if m == 1 and (d_on, d_off) == (1, 0):
            labels[len(evs)] = 'ON'
        elif m == 1 and (d_on, d_off) == (0, 1):
            labels[len(evs)] = 'OFF'
        else:
            meta['suffix_ambiguous'] = True
            meta['notes'].append('%d suffix point(s) with net delta (%d, %d) - '
                                 'not individually attributable' % (m, d_on, d_off))
    # the totals crosscheck (labeled vs the run's own counts)
    n_on = sum(1 for l in labels if l == 'ON')
    n_off = sum(1 for l in labels if l == 'OFF')
    if n_on != run['on'] or n_off != run['off']:
        meta['consistent'] = False
        meta['notes'].append('derived labels give (ON %d, OFF %d) vs the run totals '
                             '(ON %d, OFF %d)' % (n_on, n_off, run['on'], run['off']))
    return labels, meta


def gate_census(run):
    """every gate of every recorded cover circuit, with gateMaxWire recomputed
    from the wires (the recorded max_wire is cross-checked, not trusted)."""
    gates = []
    per_cover = []
    for ev in run.get('cover_events') or []:
        mw_max = None
        n_gates = 0
        for ci, circ in enumerate(ev.get('circuits') or []):
            for gi, g in enumerate(circ.get('gates') or []):
                wires = list(g['wires'])
                mx = max(wires) if wires else -1
                n_gates += 1
                mw_max = mx if mw_max is None else max(mw_max, mx)
                if g.get('max_wire') != mx:
                    raise SystemExit('GATE-MAXWIRE MISMATCH at step %d circuit %d gate %d: '
                                     'recorded %r vs recomputed %r'
                                     % (ev['step'], ci, gi, g.get('max_wire'), mx))
                gates.append({'step': ev['step'], 'circuit_idx': ci, 'gate_idx': gi,
                              'wires': wires, 'tt': list(g['tt']), 'tt_str': g['tt_str'],
                              'max_wire': mx})
        rec = ev.get('max_gate_wire')
        per_cover.append({'step': ev['step'],
                          'cover_size': ev.get('cover_size'),
                          'cover_source': ev.get('cover_source'),
                          'n_gates': n_gates,
                          'deepest_wire_read': mw_max,
                          'max_gate_wire_recorded': rec,
                          'match': (rec == mw_max)})
    return gates, per_cover


def analyze_run(run):
    n, w, s = run['n'], run['w'], run['s']
    labels, lab_meta = derive_labels(run)
    on_pts = [x for x, l in zip(run['A'], labels) if l == 'ON']
    off_pts = [x for x, l in zip(run['A'], labels) if l == 'OFF']

    # ---- 1. the tower, re-extracted (d_checker's own, verbatim) ----
    tow = dc.tower_extract(on_pts, n)
    k_deep = tow['k_deep']
    two_k_deep = 2 * k_deep if k_deep is not None else None
    rec_tow = run.get('tower') or {}
    tow_x = {'tip_match': tow['tip'] == rec_tow.get('tip'),
             't_max_match': tow['t_max'] == rec_tow.get('t_max'),
             'k_deep_match': k_deep == rec_tow.get('k_deep'),
             'on_depth_counts_match': tow['on_depth_counts'] == rec_tow.get('on_depth_counts')}
    tow_x['ok'] = all(tow_x.values())

    # ---- 2. the gate census + the placement classification ----
    gates, per_cover = gate_census(run)
    total = len(gates)
    P = max((g['max_wire'] for g in gates), default=None)

    # the per-k sweep: locked at 2k iff max_wire < 2k (HeadLockedAtS2 (2*k)'s form)
    per_k = []
    for k in range(1, (k_deep or 0) + 1):
        twok = 2 * k
        locked = [g for g in gates if g['max_wire'] < twok]
        fals = [g for g in gates if g['max_wire'] >= twok]
        per_k.append({'k': k, 'two_k': twok,
                      'locked_count': len(locked), 'not_locked_count': len(fals),
                      'locked_frac': (round(len(locked) / total, 3) if total else None),
                      'falsifier_examples': [{'step': g['step'], 'wires': g['wires'],
                                              'tt_str': g['tt_str']} for g in fals[:EXAMPLE_CAP]],
                      'falsifier_count_total': len(fals)})
    # crosscheck vs the recorded placement block
    rec_pl = run.get('placement') or {}
    rec_per_k = rec_pl.get('per_k') or {}
    for pk in per_k:
        recp = rec_per_k.get(str(pk['k'])) or {}
        pk['record_crosscheck'] = {
            'D1p_falsifier_count_match': pk['falsifier_count_total'] == recp.get('D1p_falsifier_count'),
            'gates_fully_inside_head_match': pk['locked_count'] == recp.get('gates_fully_inside_head'),
            'verdict_regen': ('FALSIFIED (%d gate-placement(s) read wires >= %d)'
                              % (pk['falsifier_count_total'], pk['two_k'])),
            'verdict_match': (('FALSIFIED (%d gate-placement(s) read wires >= %d)'
                               % (pk['falsifier_count_total'], pk['two_k']))
                              == recp.get('D1p_verdict'))}

    # the tip-depth classification: locked / boundary / BEYOND-TIP (the escape)
    cls = {'locked': [], 'boundary': [], 'escape': []}
    if two_k_deep is not None:
        for g in gates:
            if g['max_wire'] < two_k_deep:
                cls['locked'].append(g)
            elif g['max_wire'] == two_k_deep:
                cls['boundary'].append(g)
            else:
                cls['escape'].append(g)
    escape_gates = [{'step': g['step'], 'circuit_idx': g['circuit_idx'],
                     'gate_idx': g['gate_idx'], 'wires': g['wires'],
                     'tt_str': g['tt_str'], 'max_wire': g['max_wire'],
                     'matches_lean_escapeGate': (n == 8 and g['wires'] == [1, 7]
                                                 and g['tt_str'] == '0010')}
                    for g in cls['escape']]
    covers_with_escape = sorted({g['step'] for g in cls['escape']})
    hist = {}
    for g in gates:
        hist[str(g['max_wire'])] = hist.get(str(g['max_wire']), 0) + 1

    # ---- 4. the SelAC0-discharge datum ----
    h_sweep = []
    if two_k_deep is not None:
        for h in range(0, two_k_deep + 1):
            nl = sum(1 for g in gates if g['max_wire'] >= h)
            h_sweep.append({'h': h, 'not_locked_count': nl,
                            'excludes_all_cover_gates': (nl == 0)})
    h_min_required = (P + 1) if P is not None else None
    full_yes = bool(two_k_deep is not None and h_min_required is not None
                    and h_min_required <= two_k_deep)
    esc_yes = (len(cls['escape']) == 0)  # no beyond-tip gate -> nothing to exclude
    selac0 = {
        'question': ('does ANY certified head h <= 2k_deep leave every recorded cover '
                     'gate head-locked (HeadLockedAtS2 h: max_wire < h) - the D1\'/D2\' '
                     'precondition analogue for the S2 selection attack?'),
        'h_swept_0_to_two_k_deep': h_sweep,
        'h_min_required_to_lock_all': h_min_required,
        'P_gate_deepest_wire_read': P,
        'two_k_deep': two_k_deep,
        'verdict_full_reading': ('YES (h = %d <= %d = 2k_deep locks all %d cover gates)'
                                 % (h_min_required, two_k_deep, total) if full_yes else
                                 'NO - no h <= %d = 2k_deep locks all cover gates '
                                 '(h_min = %s)' % (two_k_deep, h_min_required)),
        'verdict_escape_reading': ('YES (vacuous: no beyond-tip gate exists)' if esc_yes else
                                   'NO - %d beyond-tip gate(s) (max_wire > %d) are excluded '
                                   'by NO h <= %d: HeadLockedAtS2 h needs h >= max_wire + 1 '
                                   '> 2k_deep + 1' % (len(cls['escape']), two_k_deep, two_k_deep)),
        'escape_gate_count': len(cls['escape']),
        'boundary_gate_count': len(cls['boundary']),
        're_derivation_note': ('the recorded rows\' D1\'-at-tip FALSIFIED verdicts re-derive '
                               'exactly when P >= 2k_deep; the recorded n = 8 s = 2, 3 '
                               'escape gate (wires [1, 7], tt 0010, wire 7 > 6) re-derives '
                               'as the beyond-tip classification below'),
    }

    return {'n': n, 'w': w, 's': s,
            'verdict': run.get('verdict'), 'nu': run.get('nu'),
            'A_size': len(run.get('A') or []), 'on': run['on'], 'off': run['off'],
            'labels': {'meta': lab_meta,
                       'on_points': on_pts, 'off_points': off_pts,
                       'on_derived': len(on_pts), 'off_derived': len(off_pts)},
            'tower': {'extraction': "d_checker's own (t_of / tower_extract), imported verbatim; "
                                    "re-run on the re-derived labels",
                      'strict_ambiguous': tow['ambiguous'],
                      'strict_note': tow['ambiguous_reason'],
                      't_max': tow['t_max'], 'tip': tow['tip'],
                      'k_deep': k_deep, 'two_k_deep': two_k_deep,
                      'on_depth_counts': tow['on_depth_counts'],
                      'record_crosscheck': tow_x},
            'placement': {'P_gate_deepest_wire_read': P,
                          'total_gates': total, 'total_cover_events': len(per_cover),
                          'per_cover_deepest_wire': per_cover,
                          'wire_histogram': hist,
                          'classification_at_tip_depth': {
                              'locked_at_2k_deep_count': len(cls['locked']),
                              'locked_frac': (round(len(cls['locked']) / total, 3) if total else None),
                              'boundary_count': len(cls['boundary']),
                              'escape_count': len(cls['escape'])},
                          'per_k': per_k,
                          'escape_gates': escape_gates,
                          'covers_with_escape_steps': covers_with_escape,
                          'record_crosscheck': {
                              'P_match': P == rec_pl.get('P_gate_deepest_wire_read'),
                              'gates_reading_past_tip_match':
                                  len(cls['escape']) == rec_pl.get('gates_reading_past_tip'),
                              'all_per_k_matches': all(pk['record_crosscheck']['D1p_falsifier_count_match']
                                                       and pk['record_crosscheck']['gates_fully_inside_head_match']
                                                       and pk['record_crosscheck']['verdict_match']
                                                       for pk in per_k)}},
            'selac0_discharge': selac0}


def short(v):
    if v.startswith('YES'):
        return 'YES'
    if v.startswith('NO'):
        return 'NO'
    return '????'


def print_detail(r):
    tw = r['tower']
    pl = r['placement']
    sd = r['selac0_discharge']
    cat = pl['classification_at_tip_depth']
    print('=' * 78)
    print('== (n=%d, w=%d, s=%d)  verdict: %s' % (r['n'], r['w'], r['s'], r['verdict']))
    print('   labels: re-derived from the cover-event deltas (%s, suffix ambiguous: %s)'
          ' -> ON %d, OFF %d'
          % ('consistent' if r['labels']['meta']['consistent'] else 'INCONSISTENT',
             r['labels']['meta']['suffix_ambiguous'],
             r['labels']['on_derived'], r['labels']['off_derived']))
    for note in r['labels']['meta']['notes']:
        print('     NOTE: %s' % note)
    print('   tower (re-extracted): tip %s, t_max=%d, 2k_deep=%s | strict rule ambiguous: %s'
          ' | record crosscheck ok: %s'
          % (tw['tip'], tw['t_max'],
             'None' if tw['two_k_deep'] is None else tw['two_k_deep'],
             tw['strict_ambiguous'], tw['record_crosscheck']['ok']))
    print('   covers: %d events, %d gates | P (deepest wire read) = %s | wire histogram %s'
          % (pl['total_cover_events'], pl['total_gates'],
             'None' if pl['P_gate_deepest_wire_read'] is None else pl['P_gate_deepest_wire_read'],
             pl['wire_histogram'] or '{}'))
    if all(pc['match'] for pc in pl['per_cover_deepest_wire']):
        print('     per-cover deepest wire: all %d match the recorded max_gate_wire'
              % len(pl['per_cover_deepest_wire']))
    for pk in pl['per_k']:
        print('   k=%d (2k=%d): locked %d/%d (%.1f%%) | not-locked %d | record match: %s'
              % (pk['k'], pk['two_k'], pk['locked_count'], pl['total_gates'],
                 100.0 * (pk['locked_frac'] or 0.0), pk['not_locked_count'],
                 all(pk['record_crosscheck'][k2] for k2 in
                     ('D1p_falsifier_count_match', 'gates_fully_inside_head_match',
                      'verdict_match'))))
    print('   at the tip depth 2k_deep=%s: locked %d, boundary %d, BEYOND-TIP %d | '
          'covers-with-escape steps %s'
          % (tw['two_k_deep'], cat['locked_at_2k_deep_count'], cat['boundary_count'],
             cat['escape_count'], pl['covers_with_escape_steps'] or 'none'))
    for eg in pl['escape_gates']:
        print('     !! escape gate: step %d, wires %s, tt %s (max_wire %d > %d)%s'
              % (eg['step'], eg['wires'], eg['tt_str'], eg['max_wire'], tw['two_k_deep'],
                 '  [== the Lean escapeGate exhibit]' if eg['matches_lean_escapeGate'] else ''))
    print('   SELAC0-DISCHARGE: %s' % sd['verdict_full_reading'])
    print('     escape reading:   %s' % sd['verdict_escape_reading'])
    hs = [e for e in sd['h_swept_0_to_two_k_deep'] if e['excludes_all_cover_gates']]
    if hs:
        print('     excluding heads found in 0..%d: %s' % (tw['two_k_deep'], hs))
    else:
        print('     no h in 0..%d excludes all cover gates (per-h not-locked counts banked)'
              % (tw['two_k_deep'],))


def print_table(runs):
    print()
    print('FINAL TABLE (per rung of the banked s2_sweep rows; lock@tip = gates head-locked '
          'at 2k_deep / total; bnd = boundary (max_wire == 2k_deep); esc = beyond-tip '
          '(max_wire > 2k_deep); SELAC0 = the full-reading discharge verdict')
    hdr = (' n w  s  verdict                              2k_d  P  gates  lock@tip   '
           'bnd esc  SELAC0')
    print(hdr)
    print('-' * len(hdr))
    for r in runs:
        pl, tw = r['placement'], r['tower']
        cat = pl['classification_at_tip_depth']
        print(' %2d %2d %2d  %-36s %4s %2s %5d   %4s(%3s%%) %4d %3d  %s' % (
            r['n'], r['w'], r['s'], (r['verdict'] or '?')[:36],
            '-' if tw['two_k_deep'] is None else tw['two_k_deep'],
            '-' if pl['P_gate_deepest_wire_read'] is None else pl['P_gate_deepest_wire_read'],
            pl['total_gates'],
            cat['locked_at_2k_deep_count'],
            int(round(100 * (cat['locked_frac'] or 0.0))),
            cat['boundary_count'], cat['escape_count'],
            short(r['selac0_discharge']['verdict_full_reading'])))
    print()
    print('SELAC0-DISCHARGE VERDICT-SO-FAR (escape reading): %s' % (
        'NO at every rung with a beyond-tip gate; vacuous-YES where none exists'
        if any(r['placement']['classification_at_tip_depth']['escape_count'] > 0 for r in runs)
        else 'vacuous-YES at every rung (no beyond-tip gate exists in the banked rows)'))


def main():
    t0 = time.perf_counter()
    print('=' * 78)
    print('S2-PLACEMENT - the S2 placement analysis on the BANKED s2_sweep rows')
    print('  source: %s' % os.path.relpath(SRC, os.path.dirname(RECD)))
    print('  tower extraction: d_checker\'s own (t_of / tower_extract), imported verbatim')
    print('  classification: gateMaxWire vs the tower head - locked < 2k_deep, boundary ==, '
          'BEYOND-TIP >')
    print('  HONESTY: FILTER check feeding SelAC0\'s discharge analysis; the loop-generated')
    print('           covers are a SAMPLE of the (F)-pairs, not all of them. a falsified')
    print('           placement datum is a banked negative. NO P vs NP claim anywhere.')
    print('=' * 78, flush=True)

    with open(SRC, encoding='utf-8') as f:
        rows = json.load(f)
    runs = [analyze_run(run) for run in rows['runs']]
    for r in runs:
        print_detail(r)
    print_table(runs)

    # the record crosscheck headline
    all_ok = all(r['tower']['record_crosscheck']['ok']
                 and r['placement']['record_crosscheck']['P_match']
                 and r['placement']['record_crosscheck']['gates_reading_past_tip_match']
                 and r['placement']['record_crosscheck']['all_per_k_matches']
                 for r in runs)
    print()
    print('RECORD CROSSCHECK (re-derived vs the recorded placement blocks): %s'
          % ('ALL MATCH' if all_ok else 'MISMATCH PRESENT (banked in the JSON)'))

    bank = {'meta': {
        'instrument': ('s2_placement.py - the S2 placement analysis on the banked s2_sweep '
                       'rows; the empirical check feeding the S2 selection attack '
                       '(SelAC0\'s discharge analogue, Block5f.lean)'),
        'source_rows': 'record/data/s2_sweep_results.json (the banked rows, re-analyzed - not re-run)',
        'rungs': [{'n': r['n'], 'w': r['w'], 's': r['s']} for r in runs],
        'label_derivation': ('the A-set\'s point labels re-derived from the recorded cover-event '
                             '(on, off) deltas + the run-level totals (A[0] = the first ON err); '
                             'unattributable suffixes are flagged F-relevant and excluded'),
        'tower_extraction': ("d_checker's own (t_of / tower_extract / off_ball_profile), "
                             "imported verbatim via the dc reuse rail; re-run on the "
                             "re-derived labels and cross-checked vs the recorded tower block"),
        'classification': ('per gate, gateMaxWire = max(wires) recomputed (the recorded '
                           'max_wire cross-checked, mismatch = hard exit): locked at 2k '
                           '(max_wire < 2k, inside HeadLockedAtS2 (2*k)\'s scope), boundary '
                           '(== 2k_deep), BEYOND-TIP / escape (> 2k_deep - the escapeGate '
                           'form, banked kernel-checked in Block5f.lean)'),
        'selac0_discharge_reading': ('the D1\'/D2\' precondition analogue: an admissible head '
                                     'h <= 2k_deep exists iff P < 2k_deep (h_min = P + 1); '
                                     'beyond-tip gates are excluded by NO h <= 2k_deep by '
                                     'the head\'s own form'),
        'honesty': ('FILTER check feeding SelAC0\'s discharge analysis, never a proof; the '
                    'loop-generated covers are a SAMPLE of the (F)-pairs, not all of them; '
                    'the window is the tiny toy one (n = 6, 8; w = 2; s <= 3); a falsified '
                    'placement datum is a BANKED NEGATIVE. NO P vs NP claim and NO '
                    'P != NP claim anywhere here or downstream.'),
        'record_crosscheck_all_match': all_ok,
        'runtime_total_s': round(time.perf_counter() - t0, 2),
    }, 'runs': runs}
    os.makedirs(RECD, exist_ok=True)
    with open(OUT, 'w', encoding='utf-8') as f:
        json.dump(bank, f, indent=1)
    print()
    print('JSON banked: %s (%d rungs)' % (OUT, len(runs)))
    print()
    print('HONESTY: these placement profiles and discharge verdicts are per-rung EMPIRICAL')
    print('data for the S2 selection attack (SelAC0\'s discharge) - a filter check, never')
    print('a proof; the sampled covers are not all (F)-pairs. NO P vs NP claim anywhere.')
    print('total runtime: %.2fs' % (time.perf_counter() - t0))
    sys.exit(0)


if __name__ == '__main__':
    main()
