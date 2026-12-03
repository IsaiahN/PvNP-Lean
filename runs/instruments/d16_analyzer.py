"""D16 ANALYZER - the tower-depth law + the D1'/D2' preconditions on the n=16
sweep's A-sets, checked the moment the JSONL rows land.

This is the n=16 counterpart of d_checker.py (Subagent P's banked toy-window
instrument, record/data/d_checker_results.json): the tower extraction and the
pin-classification logic are reused VERBATIM via `import d_checker` (t_of /
tower_extract / off_ball_profile / lit_positions), but D16 does NOT re-run the
loop by default - the JSONL rows (rung_npar.py's OUTPATH fix) now carry the
FULL A-set, the weights w and the sep list, so the primary analysis is
JSONL-only and cheap:

  a) THE TOWER-DEPTH EXTRACTION (d_checker's tower_extract verbatim): the
     deepest ON `1010...` alternating point -> 2k_deep; the strict
     common-prefix L is reported alongside (L=0 expected at these
     certificates -> AMBIGUOUS, F-relevant, exactly as at the toy windows).
  b) THE TOWER-DEPTH LAW: 2k_deep(s) vs s - does the deepest ON tower grow
     with the rung?  (D1's one-number form - D1 holds iff 2k > P - needs the
     tower to outgrow the pinning frontier P; the A-sets give 2k_deep(s)
     directly, P needs the covers.)
     THE ON-COUNT LAW: on(s) vs s (the +1-per-rung pattern - the forcing
     corollary's empirical side: resistance needs onCount > s).
     THE D1' PRECONDITION FEASIBILITY: 2k_deep is reported per rung (TailHead-
     LockedH needs a certified head h <= 2k_deep to live on); the actual
     precondition check needs the cover terms - the JSONL carries supports/
     sep only, NOT the covers - so it is FLAGGED PENDING-COVERS.
     THE PER-PAIR BATCH DATA (batchF_of_pairwiseData's input): for every OFF
     point, its agreement-prefix length with EVERY ON tip (the per-entering-
     point BallAdj datum at n=16, replacing the dead whole-ball reading -
     d_checker banked k_ball = 0 for the whole-ball form at the toy windows).
  c) THE FALSIFIER WATCH (F1-F6) run inline on the same rows.

The PIN-FRONTIER itself is NOT computable from the JSONL alone (the rows do
not carry the cover terms).  The optional --rerun mode re-runs d_checker's
rung_check loop (rung_npar.run_s verbatim, vectorized machinery via exec-head)
at n=16 to recover the covers - EXPENSIVE (the head build at 3^16 patterns +
slow LPs) and CONTENDED, so it is flag-gated and sweep-safe: if any sweep
child process is alive, rerun mode is SKIPPED entirely with a note (never
more than one n=16 LP in flight; one rung at a time; gc.collect() per cycle).

Usage:
  python d16_analyzer.py                 # JSONL-only mode (default, cheap)
  python d16_analyzer.py --rerun 14,15   # rerun mode (sweep-safe gated)
  python d16_analyzer.py <jsonl_path>    # explicit JSONL path

Exit 0 always in JSONL-only mode (missing/empty JSONL = "no rows yet", the
empty-run shape is still banked) - this is a prep/analysis beat, not a gate.

HONESTY: a filter-analyzer of per-rung EMPIRICAL structure feeding the
Block5e helpers' proofs (D1' = TailHeadLockedH at the certified head, the
pinFrontier, batchF_of_pairwiseData).  Not a proof; the loop-generated
certificates are a sample of the (F)-pairs.  No P vs NP claim anywhere.
"""
import os
import sys
import json
import time
import gc

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))      # decode/
RECD = os.path.join(ROOT, 'record', 'data')
# the spec'd test-path: the sweep writes relative to ITS cwd -> instruments/record/data
JSONL_PRIMARY = os.path.join(HERE, 'record', 'data', 'rung_n16_results.jsonl')
# fallback: falsifier_watch's default (decode/record/data)
JSONL_FALLBACK = os.path.join(RECD, 'rung_n16_results.jsonl')
OUT_PATH = os.path.join(RECD, 'd16_analyzer_results.json')
N = 16

sys.stdout.reconfigure(encoding='utf-8')

import d_checker  # noqa: E402  (same dir; reuse verbatim - no main() runs on import)

_ORACLE = None


def load_scalar_oracle():
    """run177's scalar parse_prefix/satisfiable, exec'd ONCE (cheap - no
    vectorized machinery): classifies each A point ON/OFF in JSONL-only mode."""
    global _ORACLE
    if _ORACLE is not None:
        return _ORACLE
    src = open(os.path.join(HERE, '..', 'toy', 'run177_toy_witness.py'),
               encoding='utf-8').read()
    head = src.split('say("TOY INSTANTIATION')[0]
    ns = {}
    exec(head, ns)
    _ORACLE = ns
    return _ORACLE


def classify(A):
    """(on_pts, off_pts) in A's order, via the scalar SAT oracle."""
    ns = load_scalar_oracle()
    on, off = [], []
    for x in A:
        t = ns['parse_prefix'](x)
        lab = (1 if ns['satisfiable'](t) else 0) if t is not None else 0
        (on if lab == 1 else off).append(x)
    return on, off


def common_prefix_len(a, b):
    m = min(len(a), len(b))
    i = 0
    while i < m and a[i] == b[i]:
        i += 1
    return i


def per_pair_batch(off_pts, on_pts):
    """THE PER-PAIR BATCH DATA (the batch-escape's per-pair datum): for each
    OFF (entering) point, its agreement-prefix length with EVERY ON tip,
    plus the per-point k_ball = min over the tips of floor(prefix/2) (the
    radius at which the entering point separates from every tip) and the
    prefix vs the deepest tip.  B5c.BallAdj is per-ENTERING-point - reported
    as data, not assumed."""
    tip_ts = [d_checker.t_of(y, N) for y in on_pts]
    deep_i = tip_ts.index(max(tip_ts)) if on_pts else None
    out = {}
    for p in off_pts:
        lens = [common_prefix_len(p, y) for y in on_pts]
        entry = {'pair_prefix_lens': lens}
        if lens:
            entry['k_ball_point'] = min(l // 2 for l in lens)
            entry['prefix_vs_deepest_tip'] = lens[deep_i] if deep_i is not None else None
        out[p] = entry
    kb = [v.get('k_ball_point') for v in out.values() if v.get('k_ball_point') is not None]
    summary = {'n_off': len(off_pts), 'n_on': len(on_pts),
               'k_ball_point_min': min(kb) if kb else None,
               'k_ball_point_max': max(kb) if kb else None}
    return out, summary


# ---------- the falsifier watch (falsifier_watch.py's F1-F6, inline) ----------

def falsifier_check(rows):
    """rows sorted by s; returns (fires, notes).  F6 is the docstring's
    support-count stall check (falsifier_watch.py fires F1-F5 in code)."""
    fires, notes = [], []

    def fire(fid, s, detail):
        fires.append({'id': fid, 's': s, 'detail': detail})
        print('  FALSIFIER %s FIRED at s=%s: %s' % (fid, s, detail))

    prev = None
    for r in rows:
        s, verdict, nu = r['s'], r.get('verdict', ''), r.get('nu')
        on, off = r.get('on', 0), r.get('off', 0)
        a_size = len(r.get('A') or []) or r.get('A_size') or 0
        s_ref = r.get('s_ref', s)
        if 'COLLAPSE' in verdict:
            fire('F1', s, 'verdict=%s - the step dies at this rung' % verdict)
        if 'WITNESS' in verdict and nu is not None and nu <= s:
            fire('F2a', s, 'WITNESS but nu*=%s <= s=%s - check the instrument first' % (nu, s))
        if 'WITNESS' in verdict and nu is not None and nu != s + 1:
            notes.append('s=%s: nu*=%s (not exactly s+1 - the fractional/shifted regime)' % (s, nu))
        if s_ref != s:
            fire('F5', s, 's_ref=%s != s=%s - re-instrument before re-theorizing' % (s_ref, s))
        if a_size:
            band = off / a_size
            if not (0.70 <= band <= 0.85):
                fire('F3a', s, 'off/A_size=%.3f outside the 0.70-0.85 envelope' % band)
            else:
                notes.append('s=%s: off/A_size=%.3f (band ok)' % (s, band))
        if prev is not None:
            ps, pnu, poff, pon = prev['s'], prev.get('nu'), prev.get('off', 0), prev.get('on', 0)
            if pnu is not None and nu is not None and nu <= pnu:
                fire('F2b', s, 'nu(%s)=%s <= nu(%s)=%s - the mass stopped climbing' % (s, nu, ps, pnu))
            if off == poff:
                fire('F3b', s, 'off(%s)=%s == off(%s) - the ball stopped growing' % (s, off, ps, poff))
            if on - pon >= 2:
                fire('F4', s, 'ON jumped %s->%s (+%s) - the tip forced wrong' % (pon, on, on - pon))
            # F6: the non-zero-weight support count stuck/shrinking (WITNESS rows)
            sup = len(r.get('sep') or []) or len([1 for wv in (r.get('w') or {}).values() if wv > 0])
            psup = len(prev.get('sep') or []) or len([1 for wv in (prev.get('w') or {}).values() if wv > 0])
            if 'WITNESS' in verdict and 'WITNESS' in prev.get('verdict', '') \
                    and sup and psup and sup <= psup:
                fire('F6', s, 'support count %s->%s (stuck/shrinking) - the entering point '
                              'carries no weight' % (psup, sup))
        prev = r
    return fires, notes


# ---------- the sweep-safety gate ----------

def sweep_children_alive():
    """True if a sweep child (rung_npar / the n=16 sweep) is running - checked
    via the process command lines.  NEVER contend with the sweep's LPs."""
    try:
        import subprocess
        out = subprocess.run(
            ['powershell', '-NoProfile', '-Command',
             "Get-CimInstance Win32_Process | "
             "Where-Object { $_.Name -match 'python|py\\.exe' } | "
             "Select-Object -ExpandProperty CommandLine"],
            capture_output=True, text=True, timeout=60)
        me = os.getpid()
        for line in (out.stdout or '').splitlines():
            line = line.strip()
            if not line or str(me) in line.split()[0:1]:
                continue
            low = line.lower()
            if ('rung_n16' in low or 'rung_npar' in low or 'n16' in low) \
                    and 'd16_analyzer' not in low:
                return True, line[:160]
    except Exception as e:            # the check itself failing = assume contended
        return True, 'probe failed (%s) - assuming contended' % e
    return False, None


# ---------- the per-row JSONL-only analysis ----------

def analyze_row(r):
    s = r['s']
    A = r.get('A') or []
    row = {'s': s, 'verdict': r.get('verdict'), 'nu': r.get('nu'),
           'A_size': len(A), 'on_recorded': r.get('on'), 'off_recorded': r.get('off'),
           'sep_n': len(r.get('sep') or []),
           'support_n': len([1 for wv in (r.get('w') or {}).values() if wv > 0])}
    if not A:
        row['tower'] = None
        row['note'] = 'row carries no A list - tower analysis skipped'
        row['per_pair'] = None
        return row
    on_pts, off_pts = classify(A)
    row['on'], row['off'] = len(on_pts), len(off_pts)
    if row.get('on_recorded') is not None and row['on'] != row['on_recorded']:
        row['note'] = ('oracle ON count %d != recorded %d - reported as-is'
                       % (row['on'], row['on_recorded']))
    # (a) the tower-depth extraction: d_checker's logic verbatim
    tow = d_checker.tower_extract(on_pts, N)
    k_deep = tow['k_deep']
    row['tower'] = {
        'L_common_strict': tow['L_common'], 'k_common_strict': tow['k_common'],
        'strict_ambiguous': tow['ambiguous'], 'strict_note': tow['ambiguous_reason'],
        't_max': tow['t_max'], 'tip': tow['tip'],
        'k_deep': k_deep,
        'two_k_deep': (2 * k_deep if k_deep is not None else None),
        'on_depth_counts': tow['on_depth_counts'],
        'off_depth_dist': {str(k): sum(1 for p in off_pts if d_checker.t_of(p, N) == k)
                           for k in sorted({d_checker.t_of(p, N) for p in off_pts})},
        'k_ball_min_whole': d_checker.off_ball_profile(off_pts, tow['tip'], N)['k_ball'],
        'on_minus_s': row['on'] - s,
    }
    # (b) the per-pair batch datum (the batch-escape's per-pair input)
    pp, pp_sum = per_pair_batch(off_pts, on_pts)
    row['per_pair_summary'] = pp_sum
    row['per_pair'] = pp
    return row


def laws(rows_analyzed):
    """the tower-depth law + the ON-count law + the D1' precondition status,
    verdict-SO-FAR over the rows present."""
    have = [r for r in rows_analyzed if r.get('tower') and r['tower']['two_k_deep'] is not None]
    tdl = {'per_s': {str(r['s']): r['tower']['two_k_deep'] for r in have}}
    if len(have) >= 2:
        seq = [r['tower']['two_k_deep'] for r in have]
        ss = [r['s'] for r in have]
        mono = all(b >= a for a, b in zip(seq, seq[1:]))
        grows = all(b > a for a, b in zip(seq, seq[1:]))
        tdl['verdict_so_far'] = (
            '2k_deep GROWS with the rung (%s)' % ' -> '.join(str(v) for v in seq)
            if grows else
            ('2k_deep is nondecreasing but not strictly growing (%s)' % ' -> '.join(str(v) for v in seq)
             if mono else
             '2k_deep REGRESSED somewhere (%s) - F-relevant' % ' -> '.join(str(v) for v in seq)))
        tdl['s_span'] = [min(ss), max(ss)]
    else:
        tdl['verdict_so_far'] = ('INSUFFICIENT ROWS (%d with a tower) - no trend yet'
                                 % len(have))
    onrows = [r for r in rows_analyzed if r.get('on') is not None]
    onl = {'per_s': {str(r['s']): {'on': r['on'], 'on_minus_s': r['on'] - r['s']}
                     for r in onrows}}
    if len(onrows) >= 2:
        ds = [onrows[i]['on'] - onrows[i - 1]['on'] for i in range(1, len(onrows))]
        onl['on_growth_per_rung'] = ds
        onl['verdict_so_far'] = (
            'on(s) grows %s per rung; on-s = %s (the forcing corollary wants on > s)'
            % (('+%s' % ds[0]) if len(set(ds)) == 1 else
               '/'.join(('+' if d >= 0 else '') + str(d) for d in ds),
               '/'.join(str(r['on'] - r['s']) for r in onrows))
            if all(d >= 1 for d in ds) else
            'on(s) did NOT grow by >= 1 every rung (%s) - F-relevant' % ds)
    else:
        onl['verdict_so_far'] = 'INSUFFICIENT ROWS - no trend yet'
    d1p = {
        'form': ("D1' = TailHeadLockedH at the certified head h; the toy-window one-number "
                 "form (d_checker): D1 holds at tower depth 2k iff 2k > P (P = the deepest "
                 "literal any cover term pins)"),
        'two_k_deep_per_rung': tdl['per_s'],
        'status': 'PENDING-COVERS',
        'why': ('the JSONL rows carry the supports/sep only, NOT the cover terms - P and the '
                'pinFrontier need the covers; use --rerun (sweep-safe gated) or the sweep\'s '
                'own cover recording when it lands'),
        'note': ('the whole-ball reading is dead (d_checker: k_ball = 0 at the toy windows) - '
                 'the live datum is the per-point k_ball in per_pair below'),
    }
    return tdl, onl, d1p


def main():
    t0 = time.perf_counter()
    args = [a for a in sys.argv[1:] if a.strip()]
    rerun = False
    rerun_rungs = []
    path = None
    for a in args:
        if a == '--rerun':
            rerun = True
        elif a.startswith('--rerun='):
            rerun, rerun_rungs = True, [int(v) for v in a.split('=', 1)[1].split(',') if v.strip()]
        elif a.isdigit():
            rerun_rungs.append(int(a))
        else:
            path = a
    if path is None:
        path = JSONL_PRIMARY if os.path.exists(JSONL_PRIMARY) else JSONL_FALLBACK

    print('=' * 78)
    print('D16 ANALYZER - the tower-depth law + the D1\'/D2\' preconditions at n=16')
    print('  tower extraction: d_checker.tower_extract verbatim (deepest ON 1010 point -> 2k_deep)')
    print('  mode: %s' % ('RERUN (expensive, sweep-safe gated)' if rerun else 'JSONL-ONLY (cheap, default)'))
    print('  honesty: filter-analyzer of empirical structure for the Block5e helpers\' proofs;')
    print('           never a proof.  No P vs NP claim anywhere.')
    print('=' * 78, flush=True)

    rows = []
    status = None
    if os.path.exists(path):
        for line in open(path, encoding='utf-8'):
            line = line.strip()
            if line:
                try:
                    rows.append(json.loads(line))
                except json.JSONDecodeError:
                    pass                # a partially-written trailing row: skip it
    if not rows:
        status = 'no JSONL yet at %s (primary: %s | fallback: %s) - nothing to check; ' \
                 'the beat just re-runs this when the rows land' % (
                     path, JSONL_PRIMARY, JSONL_FALLBACK)
        print(status, flush=True)
    else:
        rows.sort(key=lambda r: r['s'])
        print('JSONL: %s (%d rows, s=%s)' % (path, len(rows),
                                             [r['s'] for r in rows]), flush=True)

    rerun_note = None
    runs = []
    if rerun and rows:
        alive, who = sweep_children_alive()
        if alive:
            rerun_note = ('RERUN SKIPPED - a sweep child is alive (%s); never contend with '
                          'the sweep\'s n=16 LPs' % (who or 'python process'))
            print('  ' + rerun_note, flush=True)
        else:
            print('  sweep-safety: no sweep child detected - rerun mode proceeding '
                  '(ONE rung at a time, gc per cycle)', flush=True)
            targets = rerun_rungs or sorted({r['s'] for r in rows})
            for s in targets:
                print('  [rerun] loading the n=16 head (3^16 masks - slow, one shot)...', flush=True)
                ns = d_checker.load_head(N)
                try:
                    rr = d_checker.rung_check(ns, N, s, None)
                    runs.append({'rerun_s': s, 'verdict': rr['verdict'],
                                 'nu_star': rr['nu_star'], 'A_size': rr['A_size'],
                                 'on': rr['on'], 'off': rr['off'],
                                 'cover_events': rr['cover_events'],
                                 'max_pinned_position': rr['counts']['max_pinned_position'],
                                 'elapsed_s': rr['elapsed_s']})
                    print('  [rerun] s=%d done: %s (P=%s, %.1fs)' % (
                        s, rr['verdict'], rr['counts']['max_pinned_position'],
                        rr['elapsed_s']), flush=True)
                finally:
                    del ns
                    gc.collect()
    elif rerun and not rows:
        rerun_note = 'RERUN skipped - no JSONL rows to seed the rungs'

    analyzed = [analyze_row(r) for r in rows]
    fires, fnote = falsifier_check(rows) if rows else ([], [])
    tdl, onl, d1p = laws(analyzed)

    # the printed per-row table
    if rows:
        print()
        print('PER-ROW TABLE (2k_d = the deepest ON tower point\'s head; Lc = strict common '
              '1010-prefix; kbp = per-point k_ball min; sup = non-zero-weight supports)')
        hdr = ('  s  verdict                    nu     |A|   ON  OFF  2k_d  Lc  amb   kbp   sup  on-s')
        print(hdr)
        print('-' * len(hdr))
        for r in analyzed:
            tw = r.get('tower') or {}
            print(' %3s  %-24s %6s %6d %4s %4s %5s %3s %3s %5s %5s %5s' % (
                r['s'], (r.get('verdict') or '?')[:24],
                'n/a' if r.get('nu') is None else r['nu'],
                r['A_size'],
                '-' if r.get('on') is None else r['on'],
                '-' if r.get('off') is None else r['off'],
                '-' if tw.get('two_k_deep') is None else tw['two_k_deep'],
                '-' if tw.get('L_common_strict') is None else tw['L_common_strict'],
                'Y' if tw.get('strict_ambiguous') else 'n',
                '-' if (r.get('per_pair_summary') or {}).get('k_ball_point_min') is None
                else r['per_pair_summary']['k_ball_point_min'],
                r.get('support_n', '-'),
                '-' if tw.get('on_minus_s') is None else tw['on_minus_s']))
        print()
        print('TOWER-DEPTH LAW: %s' % tdl['verdict_so_far'])
        print('ON-COUNT LAW:    %s' % onl['verdict_so_far'])
        print('D1\' PRECONDITION: %s - %s' % (d1p['status'], d1p['why']))
        print('PIN-FRONTIER:    NOT computable from the JSONL (the rows carry no cover terms); '
              'use --rerun (flag-gated, sweep-safe).')
        print('FALSIFIER WATCH: %d fires%s' % (
            len(fires), (' - ' + '; '.join('%s@s=%s' % (f['id'], f['s']) for f in fires))
            if fires else ' (all clear F1-F6)'))

    bank = {
        'meta': {
            'instrument': 'd16_analyzer.py - the tower-depth law + D1\'/D2\' preconditions at n=16',
            'mode': 'rerun' if rerun else 'jsonl-only',
            'jsonl_path': path,
            'rows_read': len(rows),
            'n': N,
            'reused_from_d_checker': 't_of / tower_extract / off_ball_profile (verbatim import)',
            'pin_frontier': ('NOT computable from the JSONL alone - the rows carry the supports/'
                             'sep but not the cover terms; the --rerun mode recovers them '
                             '(flag-gated, sweep-safe, one rung at a time, gc per cycle)'),
            'rerun_note': rerun_note,
            'rerun_runs': runs,
            'd1p_precondition': d1p,
            'honesty': ('FILTER-analyzer: per-rung EMPIRICAL structure feeding the Block5e '
                        'helpers (D1\' = TailHeadLockedH, the pinFrontier, '
                        'batchF_of_pairwiseData); a sample of the (F)-pairs, not all; '
                        'ambiguous tower extraction is flagged F-relevant. '
                        'No P vs NP claim anywhere.'),
            'runtime_s': round(time.perf_counter() - t0, 1),
        },
        'empty_run': not rows,
        'status': status,
        'tower_depth_law': tdl,
        'on_count_law': onl,
        'falsifier_watch': {'fires': fires, 'notes': fnote,
                            'checked': len(rows)},
        'rows': analyzed,
    }
    os.makedirs(RECD, exist_ok=True)
    with open(OUT_PATH, 'w', encoding='utf-8') as f:
        json.dump(bank, f, indent=1)
    print()
    print('JSON banked: %s (%s)' % (OUT_PATH,
                                    'the empty-run shape' if not rows else '%d rows' % len(rows)))
    sys.exit(0)


if __name__ == '__main__':
    main()
