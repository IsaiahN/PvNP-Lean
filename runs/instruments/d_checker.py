"""D-CHECKER - the Block5e D1/D2/D3 head-lock datum, tested DIRECTLY at the toy windows.

Block5e's three named helpers each consume one empirical datum about the COVER
TERMS the greedy/LP loop produces at each rung:

  D1  tail_headLocked_of_shape   - every term of the (F)-pair's OLD s-term tail is
                                   head-locked: full-width, no fixed literal at a
                                   tail position j >= 2k.
  D2  repair_headLocked_of_shape - the NEW repairing term (the one label-covering
                                   E(rest)) is head-locked the same way.
  D3  ball_radius_covering       - the union datum: EVERY term of every (F)-pair
                                   is Lit.any beyond the tower head.
  Falsifier (each): ONE term pinning a literal at a tail position j >= 2k.

The n=16 sweep prints only nu* + the supports - never the cover terms of the
WITNESS rows - so this instrument re-runs the SAME greedy/LP loop (rung_npar.py's
run_s iteration verbatim: packing_lp -> nu* > s ? WITNESS : integer_cover ->
errs[0] append; the vectorized machinery reused via exec-head) at the toy windows
n in {8, 10, 12} and RECORDS every integer_cover call's terms WITH their literal
placements. Known WITNESS rungs are consulted from record/data's
rung_nX_results.jsonl when they exist (n=12: s=9..27 all WITNESS); the base range
s in {2, 3, 4} is always run, plus the smallest known WITNESS rungs at n=12.

THE TOWER HEAD 2k IS EXTRACTED FROM THE DATA, per rung (B5c.IsTowerPoint: the
first 2k bits are exactly the alternation 1,0,1,0,... - anchored at position 0):
  - the STRICT rule (the task spec): the ON points' longest COMMON alternating
    1010-prefix gives the head length L -> k_common = L/2. At the observed
    certificates this is often 0 (the first ON err is 01000..., which starts
    with 0) - then the strict extraction is reported AMBIGUOUS (F-relevant).
  - the tower PRESENCE datum: the deepest single ON point's 1010-prefix
    (t_max -> 2k_deep) and the per-depth counts of the ON set.
  - the BALL = the OFF points: their own 1010-prefix depth distribution, the
    minimal ball depth k_ball, and how many OFF points agree with the tip at
    each 2k (B5c.BallAdj is per-ENTERING-point, not whole-set - reported as
    data, not assumed).
THE D-CHECK is then a k-SWEEP: for each k = 1..k_deep (every such k is a valid
tower witness: the tip is IsTowerPoint at k), classify every cover term's pinned
literal positions into head (< 2k) vs tail (>= 2k) and emit the D1/D2/D3
verdicts. One number summarizes the sweep: P = the deepest literal position any
cover term pins - D1 holds at tower depth 2k iff 2k > P.

D1's pragmatic scope: ALL terms of every s-cover found before the WITNESS
resolution. D2's pragmatic scope: at each cover event the REPAIRING terms - the
terms covering the fresh ON err (every such term is necessarily new: the
previous cover mispredicted it); when the fresh err is an OFF point the repair
is an avoidance and the new terms (vs the previous cover) are taken. D2 is a
PROXY: at the WITNESS resolution itself the loop breaks before a cover is
computed, so the (F)-pair's actual repairing term is not directly observable
in-loop - banked as data for the helpers' proofs, not as a proof.

HONESTY: this is a FILTER-checker, not a proof. The D-verdicts are per-rung
EMPIRICAL data feeding the helpers' proofs; the instrument samples the
loop-generated covers, not all (F)-pairs. Ambiguous tower extraction is
reported as such (F-relevant). No P vs NP claim anywhere.

Usage: python d_checker.py [n-list csv] [witness-extras csv]   (defaults: 8,10,12 and 9,10)
"""
import os
import sys
import json
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
RECD = os.path.join(ROOT, 'record', 'data')

_src = open(os.path.join(HERE, 'rung_npar.py'), encoding='utf-8').read()
HEAD_SRC = _src.split("if __name__ == '__main__':")[0]
# make the head CWD-independent: run177's open + the head's makedirs get absolute paths
_patched = HEAD_SRC.replace("open('run177_toy_witness.py'",
                            "open(%r" % os.path.join(HERE, 'run177_toy_witness.py'))
assert _patched != HEAD_SRC, 'run177 open-site not found in rung_npar head'
HEAD_SRC = _patched.replace("os.makedirs('record/data'", "os.makedirs(%r" % RECD)


def load_head(n):
    """exec rung_npar's module head at width n -> namespace with the vectorized
    machinery (build_masks, vec_covers_flags, admissible_mask, build_covers_matrix,
    packing_lp, integer_cover, predict_all, the T table) + run177's scalar oracle."""
    ns = {'__name__': 'rung_head_n%d' % n}
    old_argv = sys.argv
    sys.argv = ['d_checker', '1', '2', '1', str(n)]
    t0 = time.perf_counter()
    try:
        exec(compile(HEAD_SRC, 'rung_npar_head_n%d' % n, 'exec'), ns)
    finally:
        sys.argv = old_argv
    print('  [head load n=%d: %.1fs]' % (n, time.perf_counter() - t0), flush=True)
    return ns


def load_record(n):
    """{s: entry} from record/data/rung_n%d_results.jsonl, or {} when absent."""
    p = os.path.join(RECD, 'rung_n%d_results.jsonl' % n)
    if not os.path.exists(p):
        return {}
    out = {}
    for line in open(p, encoding='utf-8'):
        line = line.strip()
        if not line:
            continue
        e = json.loads(line)
        out[e['s']] = e
    return out


def t_of(x, n):
    """x's longest prefix matching the B5c.IsTowerPoint alternation
    (bit i of the head = '1' at even i, '0' at odd i), anchored at position 0."""
    m = 0
    for i in range(n):
        if x[i] == ('1' if i % 2 == 0 else '0'):
            m += 1
        else:
            break
    return m


def lit_positions(term):
    """a cover term's pinned-literal positions (the non-'*' characters)."""
    return [i for i, c in enumerate(term) if c != '*']


def tower_extract(on_pts, n):
    """the rung's tower datum from the ON set: strict common 1010-prefix (the
    task's rule) + the deepest single ON tower point + per-depth ON counts."""
    res = {'L_common': None, 'k_common': None, 't_max': None, 'tip': None,
           'k_deep': None, 'ambiguous': True, 'ambiguous_reason': None,
           'on_depth_counts': {}}
    if not on_pts:
        res['ambiguous_reason'] = 'no ON points in A'
        return res
    ts = [t_of(x, n) for x in on_pts]
    L = min(ts)
    tmax = max(ts)
    res['L_common'] = L
    res['t_max'] = tmax
    res['tip'] = on_pts[ts.index(tmax)]
    res['k_common'] = L // 2 if L >= 2 else None
    res['k_deep'] = tmax // 2 if tmax >= 2 else None
    if tmax >= 2:
        res['on_depth_counts'] = {str(2 * k): sum(1 for t in ts if t >= 2 * k)
                                  for k in range(1, tmax // 2 + 1)}
    if L < 2:
        res['ambiguous_reason'] = (
            'no ON point extends the 1010 alternation past position 0' if L == 0 else
            'strict common 1010-prefix has length 1 - no 2k >= 2 head shared by ALL ON points')
    elif L % 2 == 1:
        res['ambiguous_reason'] = ('strict common 1010-prefix has ODD length %d; '
                                   '2k floored to %d' % (L, 2 * (L // 2)))
    else:
        res['ambiguous'] = False
    return res


def off_ball_profile(off_pts, tip, n):
    """the OFF-ball's own depth structure: the OFF points' 1010-prefix depth
    distribution, the minimal ball depth k_ball, and the OFF points' agreement
    with the tip at each 2k (B5c.BallAdj is per-entering-point - data only)."""
    dist = {}
    for p in off_pts:
        key = str(t_of(p, n))
        dist[key] = dist.get(key, 0) + 1
    k_ball = (min(t_of(p, n) for p in off_pts) // 2) if off_pts else None
    agree = {}
    if tip:
        for k in range(1, t_of(tip, n) // 2 + 1):
            h = tip[:2 * k]
            agree[str(2 * k)] = sum(1 for p in off_pts if p[:2 * k] == h)
    return {'dist': dist, 'k_ball': k_ball, 'agree': agree}


def covers_str(pat, x):
    return all(pat[i] in ('*', x[i]) for i in range(len(pat)))


def rung_check(ns, n, s, record_entry):
    """the run_s loop VERBATIM, instrumented: every integer_cover call's terms +
    their literal placements + the repair context are recorded."""
    np_ = ns['np']
    T = ns['T']
    Tarr = ns['Tarr']
    inputs = ns['inputs']
    N = ns['N']
    packing_lp = ns['packing_lp']
    integer_cover = ns['integer_cover']
    predict_all = ns['predict_all']
    t0 = time.perf_counter()
    A = []
    events = []
    nu_steps = []
    verdict = None
    nu_out = None
    for step in range(1200):
        on_pts = [x for x in A if T[x] == 1]
        off_pts = [x for x in A if T[x] == 0]
        if not on_pts:
            errs = [inputs[i] for i in np_.flatnonzero(Tarr == 1)]
            A.append(errs[0])
            continue
        nu, w = packing_lp(on_pts, off_pts)
        nu_steps.append({'step': step, 'nu': (None if nu is None else round(float(nu), 3)),
                         'on': len(on_pts), 'off': len(off_pts)})
        if nu is not None and nu > s:
            verdict = f'WITNESS (nu* = {round(nu, 3)} > {s})'
            nu_out = nu
            break
        cover = integer_cover(on_pts, off_pts, s)
        if cover is None:
            verdict = 'WITNESS (no integer s-cover)'
            break
        prev_terms = events[-1]['terms'] if events else []
        new_terms = [t for t in cover if t not in prev_terms]
        last = A[-1]
        if T[last] == 1:
            rep_terms = [t for t in cover if covers_str(t, last)]
            rep_type = ('on-err: the fresh ON err entered A; every term covering it is new '
                        '(label-covers E(rest))')
        else:
            rep_terms = list(new_terms)
            rep_type = ('off-err: the fresh OFF err must be avoided; the new terms '
                        '(vs the previous cover) are the repair machinery')
        events.append({'step': step,
                       'on': len(on_pts), 'off': len(off_pts),
                       'nu': (None if nu is None else round(float(nu), 3)),
                       'terms': cover,
                       'pinmap': {t: lit_positions(t) for t in cover},
                       'tower_step': {'L_common': tower_extract(on_pts, N)['L_common'],
                                      't_max': tower_extract(on_pts, N)['t_max'],
                                      'k_deep': tower_extract(on_pts, N)['k_deep']},
                       'repair_target': last,
                       'repair_target_label': 'ON' if T[last] == 1 else 'OFF',
                       'repair_type': rep_type,
                       'repair_terms': rep_terms,
                       'new_terms': new_terms})
        if step % 10 == 0:
            print('   (n=%d, s=%d) step %d: |A|=%d (ON %d, OFF %d), nu=%s' % (
                n, s, step, len(A), len(on_pts), len(off_pts),
                'n/a' if nu is None else round(nu, 3)), flush=True)
        errs = [inputs[i] for i in np_.flatnonzero(predict_all(cover) != (Tarr == 1))]
        if not errs:
            verdict = 'COLLAPSE'
            break
        A.append(errs[0])
    elapsed = time.perf_counter() - t0

    on_final = [x for x in A if T[x] == 1]
    off_final = [x for x in A if T[x] == 0]
    tow = tower_extract(on_final, N)
    ballp = off_ball_profile(off_final, tow['tip'], N)
    k_deep = tow['k_deep']
    fw = all(len(t) == N for ev in events for t in ev['terms'])
    sweep, n_terms, n_rep, max_pin = dcheck(events, k_deep)

    # the per-k verdicts + the head-line verdict at the deepest extracted head
    def dverdict(fals, k):
        if k_deep is None or k_deep < 1:
            return 'NO-TOWER (no ON point carries a 1010-prefix >= 2 bits - F-relevant)'
        if not events:
            return 'NO-DATA (no cover events before resolution)'
        return 'HOLDS' if not fals else 'FALSIFIED (%d placement(s))' % len(fals)

    verdicts_by_k = {}
    for k in sweep:
        sw = sweep[k]
        verdicts_by_k[str(k)] = {'D1': dverdict(sw['D1_falsifiers'], k),
                                 'D2': dverdict(sw['D2_falsifiers'], k),
                                 'D3': dverdict(sw['D3_falsifiers'], k)}
    kd_head = verdicts_by_k.get(str(k_deep), {})

    band = None
    if A:
        offn, An = len(off_final), len(A)
        band = {'off_frac': round(offn / An, 3),
                'in_77_80_band': bool(77 * An <= 100 * offn <= 80 * An)}

    rec_cmp = None
    if record_entry is not None:
        recA = record_entry.get('A') or []
        rec_cmp = {'record_verdict': record_entry.get('verdict'),
                   'verdict_match': record_entry.get('verdict') == verdict,
                   'record_A_size': len(recA),
                   'A_match': (None if not recA else recA == A),
                   'note': ('record stores no A list - verdict compared only' if not recA else
                            'same-loop reproduction check vs the recorded sweep row')}

    return {'n': n, 's': s, 'verdict': verdict,
            'nu_star': (None if nu_out is None else round(float(nu_out), 3)),
            'A_size': len(A), 'on': len(on_final), 'off': len(off_final),
            'elapsed_s': round(elapsed, 1),
            'full_width_ok': fw,
            'tower': {'rule': ('deepest ON 1010-anchored prefix = 2k_deep (a valid tower '
                               'witness for every k <= k_deep); the strict common-prefix '
                               'rule is reported alongside'),
                      'L_common_strict': tow['L_common'],
                      'k_common_strict': tow['k_common'],
                      'strict_ambiguous': tow['ambiguous'],
                      'strict_note': tow['ambiguous_reason'],
                      't_max': tow['t_max'], 'tip': tow['tip'], 'k_deep': k_deep,
                      'two_k_deep': (2 * k_deep if k_deep is not None else None),
                      'on_depth_counts': tow['on_depth_counts'],
                      'off_depth_dist': ballp['dist'], 'k_ball_min': ballp['k_ball'],
                      'off_agree_with_tip': ballp['agree'],
                      'off_ball_band_77_80': band},
            'counts': {'cover_events': len(events), 'terms_checked': n_terms,
                       'repair_terms_checked': n_rep,
                       'max_pinned_position': max_pin},
            'verdicts_by_k': verdicts_by_k,
            'Dsweep': {str(k): sweep[k] for k in sweep},
            'cover_events': events,
            'nu_steps': nu_steps,
            'record_crosscheck': rec_cmp}


def dcheck(events, k_deep):
    """the k-sweep: for k = 1..k_deep, tail = pinned positions >= 2k.
    D1 = all cover terms; D2 = the repairing terms; D3 = the union; plus the
    D2-secondary (new terms not in the repair set) and the deepest pin P."""
    max_pin = None
    n_terms = 0
    n_rep = 0
    for ev in events:
        for pin in ev['pinmap'].values():
            n_terms += 1
            if pin and (max_pin is None or max(pin) > max_pin):
                max_pin = max(pin)
        n_rep += len(ev['repair_terms'])
    sweep = {}
    for k in range(1, (k_deep or 0) + 1):
        twok = 2 * k
        d1, d2, d2s = [], [], []
        for ev in events:
            for t, pin in ev['pinmap'].items():
                tp = [i for i in pin if i >= twok]
                if tp:
                    d1.append({'step': ev['step'], 'term': t, 'positions': tp})
            for t in ev['repair_terms']:
                tp = [i for i in ev['pinmap'][t] if i >= twok]
                if tp:
                    d2.append({'step': ev['step'], 'term': t, 'positions': tp})
            for t in ev['new_terms']:
                if t in ev['repair_terms']:
                    continue
                tp = [i for i in ev['pinmap'][t] if i >= twok]
                if tp:
                    d2s.append({'step': ev['step'], 'term': t, 'positions': tp})
        seen = set()
        d3 = []
        for f in d1 + d2:
            key = (f['step'], f['term'], tuple(f['positions']))
            if key not in seen:
                seen.add(key)
                d3.append(f)
        sweep[k] = {'D1_falsifiers': d1, 'D2_falsifiers': d2,
                    'D2_secondary_new_term_falsifiers': d2s, 'D3_falsifiers': d3}
    return sweep, n_terms, n_rep, max_pin


def short(v):
    if v.startswith('HOLDS'):
        return 'HOLDS'
    if v.startswith('FALS'):
        return 'FALS'
    if v.startswith('NO-TOWER'):
        return 'NO-TWR'
    if v.startswith('NO-DATA'):
        return 'NODATA'
    return '????'


def print_detail(r):
    n, s = r['n'], r['s']
    tw = r['tower']
    c = r['counts']
    print('=' * 78)
    print('== (n=%d, s=%d)' % (n, s))
    print('verdict: %s | |A|=%d (ON %d, OFF %d) | nu*=%s | %d cover events, %d terms, '
          '%d repair terms | %.1fs | full-width: %s' % (
              r['verdict'], r['A_size'], r['on'], r['off'],
              'n/a' if r['nu_star'] is None else r['nu_star'],
              c['cover_events'], c['terms_checked'], c['repair_terms_checked'],
              r['elapsed_s'], 'yes' if r['full_width_ok'] else 'NO (!)'))
    print('tower: strict common 1010-prefix L=%s (k_common=%s) | deepest ON tower point %s '
          '(t=%d, 2k_deep=%s) | ON points at each 2k: %s' % (
              tw['L_common_strict'],
              'None' if tw['k_common_strict'] is None else tw['k_common_strict'],
              tw['tip'], tw['t_max'],
              'None' if tw['two_k_deep'] is None else tw['two_k_deep'],
              tw['on_depth_counts'] or '{}'))
    if tw['strict_ambiguous']:
        print('       NOTE (F-relevant): strict-rule extraction ambiguous -> %s' % tw['strict_note'])
        print('       the usable datum is the k-sweep below vs the extracted tower depths.')
    print('ball:   OFF 1010-prefix depth dist %s | k_ball(min)=%s | OFF agreeing with tip at 2k: %s'
          ' | off-frac %.3f (in 77-80%% band: %s)' % (
              tw['off_depth_dist'] or '{}',
              'None' if tw['k_ball_min'] is None else tw['k_ball_min'],
              tw['off_agree_with_tip'] or '{}',
              (tw['off_ball_band_77_80'] or {}).get('off_frac', float('nan')),
              (tw['off_ball_band_77_80'] or {}).get('in_77_80_band')))
    print('       (B5c.BallAdj is per-ENTERING-point; the whole-OFF single-ball reading is a '
          'reading aid, reported not assumed)')
    if c['max_pinned_position'] is not None:
        print('deepest literal any cover term pins: P=%d -> D1 holds at tower depth 2k iff 2k > %d'
              % (c['max_pinned_position'], c['max_pinned_position']))
    for k in sorted(r['verdicts_by_k'], key=lambda x: int(x)):
        sw = r['Dsweep'][k]
        v = r['verdicts_by_k'][k]
        print('  2k=%2s: D1 %-24s D2 %-24s D3 %-24s [fals D1/D2/D3 = %d/%d/%d]' % (
            2 * int(k), v['D1'], v['D2'], v['D3'],
            len(sw['D1_falsifiers']), len(sw['D2_falsifiers']), len(sw['D3_falsifiers'])))
    rc = r['record_crosscheck']
    if rc:
        print('record crosscheck (rung_n%d_results.jsonl): verdict match=%s, A match=%s (%s)' % (
            n, rc['verdict_match'], rc['A_match'], rc['note']))


def print_table(runs):
    print()
    print('FINAL TABLE (headline D-verdicts at the DEEPEST extracted tower head 2k_deep;'
          ' P = deepest literal any cover term pins; Lc = strict common 1010-prefix)')
    hdr = (' n   s  verdict                          |A|  ON  OFF  2k_d  Lc    P  covs terms '
           '  D1@2k_d  D2@2k_d  D3@2k_d')
    print(hdr)
    print('-' * len(hdr))
    for r in runs:
        tw = r['tower']
        kd = tw['k_deep']
        vk = r['verdicts_by_k'].get(str(kd), {})
        print(' %2d %3d  %-32s %3d %4d %4d  %4s %3s %4s %5d %5d  %8s %8s %8s' % (
            r['n'], r['s'], (r['verdict'] or '?')[:32], r['A_size'], r['on'], r['off'],
            '-' if tw['two_k_deep'] is None else tw['two_k_deep'],
            '-' if tw['L_common_strict'] is None else tw['L_common_strict'],
            '-' if r['counts']['max_pinned_position'] is None else r['counts']['max_pinned_position'],
            r['counts']['cover_events'], r['counts']['terms_checked'],
            short(vk.get('D1', 'NO-DATA')), short(vk.get('D2', 'NO-DATA')),
            short(vk.get('D3', 'NO-DATA'))))


def print_falsifiers(runs, cap=40):
    rows = []
    for r in runs:
        kd = r['tower']['k_deep']
        for kstr, sw in r['Dsweep'].items():
            for D in ('D1', 'D2', 'D3'):
                for f in sw[D + '_falsifiers']:
                    rows.append((r['n'], r['s'], int(kstr), D, f))
    if not rows:
        print()
        print('NO FALSIFIER FIRED at any (n, s, k) in the sweep.')
        return
    print()
    print('FALSIFIERS (%d total; first %d shown - all are banked in the JSON):' % (len(rows), min(cap, len(rows))))
    for n, s, k, D, f in rows[:cap]:
        print('  !! (n=%d, s=%d) %s falsifier vs 2k=%d: step %d, term %r pins positions %s'
              % (n, s, D, 2 * k, f['step'], f['term'], f['positions']))


def main():
    t_all0 = time.perf_counter()
    n_list = [8, 10, 12]
    if len(sys.argv) > 1 and sys.argv[1].strip():
        n_list = [int(v) for v in sys.argv[1].split(',') if v.strip()]
    extras = {12: [9, 10]}
    if len(sys.argv) > 2 and sys.argv[2].strip():
        ex = [int(v) for v in sys.argv[2].split(',') if v.strip()]
        extras = {nn: ex for nn in n_list}

    print('=' * 78)
    print('D-CHECKER - the Block5e D1/D2/D3 head-lock datum, tested DIRECTLY at the toy windows')
    print('  loop: rung_npar.run_s verbatim (packing_lp -> nu*>s ? WITNESS : integer_cover -> errs[0])')
    print('  D1 = ALL terms of every s-cover before resolution | D2 = the repairing terms | D3 = union')
    print('  falsifier: a cover term pinning a literal at a tail position j >= 2k')
    print('  HONESTY: filter-checker - per-rung EMPIRICAL data for the helpers\' proofs, not a proof.')
    print('           no P vs NP claim anywhere.')
    print('=' * 78, flush=True)

    ns_cache = {}
    ns_cache[12] = load_head(12)
    print(' crosscheck of the reused vectorized machinery (rung_npar crosscheck(), n=12):', flush=True)
    ns_cache[12]['crosscheck']()

    runs = []
    for n in n_list:
        ns = ns_cache.get(n) or load_head(n)
        ns_cache[n] = ns
        rec = load_record(n)
        wit = sorted({e['s'] for e in rec.values() if str(e.get('verdict', '')).startswith('WITNESS')})
        ex = extras.get(n, [])
        if rec:
            ex = [sx for sx in ex if sx in wit]
        rungs = sorted(set([2, 3, 4] + ex))
        if rec:
            print('window n=%d: record consulted - known WITNESS rungs %s; running s=%s '
                  '(base {2,3,4} + witness extras %s)' % (n, wit, rungs, ex), flush=True)
        else:
            print('window n=%d: no record JSONL -> running the base range s=%s' % (n, rungs), flush=True)
        for s in rungs:
            r = rung_check(ns, n, s, rec.get(s))
            runs.append(r)
            print_detail(r)

    print_table(runs)
    print_falsifiers(runs)

    bank = {'meta': {
        'instrument': 'd_checker.py - the Block5e D1/D2/D3 placement datum at the toy windows',
        'loop': ('rung_npar.run_s iteration verbatim (packing_lp -> nu*>s ? WITNESS : '
                 'integer_cover -> errs[0] append); vectorized machinery reused via exec-head'),
        'windows': n_list,
        'rungs_run': {str(r['n']): sorted({x['s'] for x in runs if x['n'] == r['n']}) for r in runs},
        'known_record_witness_rungs': {str(n): sorted(
            {e['s'] for e in load_record(n).values()
             if str(e.get('verdict', '')).startswith('WITNESS')}) for n in n_list if load_record(n)},
        'scopes': {
            'D1': 'ALL terms of every s-cover found before the WITNESS resolution',
            'D2': ('the repairing terms per cover event (covering the fresh ON err, else the '
                   'new terms after an OFF err) - a PROXY: the WITNESS resolution itself '
                   'computes no cover, so the (F)-pair\'s actual repairing term is not '
                   'directly observable in-loop'),
            'D3': 'the union of the D1 and D2 term sets'},
        'tower_extraction': ('per rung from the A-set: B5c.IsTowerPoint alternation anchored at '
                            'position 0; strict rule = the ON points\' longest COMMON 1010-prefix '
                            '(often 0 at these certificates -> reported AMBIGUOUS, F-relevant); '
                            'usable datum = the k-sweep vs the deepest ON tower point (tip) at '
                            'every k = 1..k_deep; ball = the OFF points, reported as a per-point '
                            'depth distribution (B5c.BallAdj is per-entering-point)'),
        'honesty': ('FILTER-checker: per-rung EMPIRICAL data feeding the Block5e helpers\' proofs, '
                    'NOT a proof; the instrument samples the loop-generated covers, not all '
                    '(F)-pairs; ambiguous tower extraction is flagged F-relevant. '
                    'No P vs NP claim anywhere.'),
        'runtime_total_s': round(time.perf_counter() - t_all0, 1),
    }, 'runs': runs}
    out_path = os.path.join(RECD, 'd_checker_results.json')
    os.makedirs(RECD, exist_ok=True)
    with open(out_path, 'w', encoding='utf-8') as f:
        json.dump(bank, f, indent=1)
    print()
    print('JSON banked: %s (%d runs)' % (out_path, len(runs)))
    print()
    print('HONESTY: these D-verdicts are per-rung EMPIRICAL data for the Block5e structural')
    print('helpers (tail_headLocked_of_shape / repair_headLocked_of_shape /')
    print('ball_radius_covering) - a filter-checker feeding their proofs, never a proof;')
    print('the loop-generated covers are a SAMPLE of the (F)-pairs, not all of them.')
    print('No P vs NP claim anywhere.')
    print('total runtime: %.1fs' % (time.perf_counter() - t_all0))
    sys.exit(0)


if __name__ == '__main__':
    main()
