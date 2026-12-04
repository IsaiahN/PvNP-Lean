"""N16-PAIRWISE - the n=16 analogue of s2_pairwise.py: the batch form's data supply
check for the sweep's rows, armed BEFORE the rows carry the cover terms.

BACKGROUND. s2_pairwise.py (the banked S2 instrument) checks, per gate g of each
recorded cover event, whether a HEAD WITNESS exists at g's own head
h_g = max(wires) + 1: some (OFF, ON) pair of the A-set agreeing on the first h_g
bits (the BallAdj-analogue). THE n=16 DIFFERENCE: at n=16 the loop's cover class
is the s-TERM DNF (rung_npar.py's integer_cover returns '*01' pattern strings) -
there are NO rich circuits and NO (wires, tt) gate structures in the rows, so the
per-gate check becomes the PER-TERM check:

  for each DNF term t of a recorded cover: its head requirement is
    h_t = (the deepest pinned literal position in t) + 1
  (the analogue of h_g = max(wires) + 1: the minimal head at which t's placement
  is fully determined); the witness = some (OFF, ON) pair agreeing on the first
  h_t bits. SATISFIABLE for every term = the pairwise data form is satisfiable at
  this rung ON THE SAMPLE; FAILS for some term = the honest F-datum.

TWO MODES.
  1. JSONL-ONLY MODE (now): the rows record {s, verdict, A, nu, w, on, off, sep}
     and - since the n16-pairwise patch to rung_npar.run_s - 'cover'. The rows
     already landed DO NOT carry 'cover' (the patch arms the NEXT relaunch), so
     this mode banks THE POOL'S SHAPE: the (OFF, ON) agreement-prefix structure
     of the A-set (the precondition datum: the per-term witnesses can only come
     from pairs whose agreement reaches the term's h_t) + THE TOWER
     (d_checker's t_of / tower_extract, imported VERBATIM).
  2. COVER-TERMS MODE (after the patched relaunch): rows carrying 'cover' get the
     per-term head requirements h_t + the per-term witness verdicts + the
     per-rung SATISFIABLE/FAILS analogue.

THE DATA SOURCE. Canonical: record/data/rung_n16_results.jsonl. DISCOVERED
REALITY (banked honestly): rung_npar.run_s wrote its rows to the LITERAL string
'OUTPATH' (decode\\OUTPATH) instead of the OUTPATH variable, so the n=16 rows
(s = 1..19, the run-383 rerun that recovered the full A-sets) live at the bug
path; the write site is now fixed, and the existing bug-path rows are read here
WITH the provenance flagged. Rows are identified as n=16 by their 16-bit points.

THE HONESTY. The pool's shape is the PRECONDITION datum only - it cannot decide
any per-term verdict without the terms. The per-term verdicts need the
cover-terms recording (the patched NEXT relaunch carries it; the current rows
lack it - noted in the bank as PENDING). Everything is a per-rung EMPIRICAL
datum on the loop-sampled covers/A-sets, never a proof. NO P vs NP claim
anywhere here or downstream.

Usage: python n16_pairwise.py   (no arguments; operates on the banked rows)
"""
import os
import sys
import json
import time

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import d_checker as dc                 # reused VERBATIM: t_of, tower_extract, lit_positions

ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
RECD = os.path.join(ROOT, 'record', 'data')
SRC = os.path.join(RECD, 'rung_n16_results.jsonl')       # the canonical row path
BUGPATH = os.path.join(ROOT, 'OUTPATH')                  # the pre-fix literal-path rows
OUT = os.path.join(RECD, 'n16_pairwise.json')
N = 16
POOL_CAP = 8                                             # pool member examples banked per term

# the sweep's own T oracle, reused VERBATIM: run177's head (the same split
# rung_npar.py makes) gives parse_prefix / satisfiable - the ON/OFF labels of the
# rows' A-points are RE-DERIVED with it, never taken on faith (the rows store only
# the counts on/off, which are crosschecked).
_run177 = open(os.path.join(HERE, 'run177_toy_witness.py'), encoding='utf-8').read()
_HEAD = _run177.split('say("TOY INSTANTIATION')[0]
_NS = {}
exec(compile(_HEAD, 'run177_head', 'exec'), _NS)


def tv(x):
    """x's T value under the sweep's own oracle (1 = ON, 0 = OFF; failed decodes = 0)."""
    t = _NS['parse_prefix'](x)
    return (1 if _NS['satisfiable'](t) else 0) if t is not None else 0


def agree_prefix_len(x, y):
    """the BallAdj-analogue datum: the length of x and y's common prefix
    (verbatim from s2_pairwise.py: o agrees with a on the first h bits iff
    agree_prefix_len(o, a) >= h)."""
    m = 0
    for cx, cy in zip(x, y):
        if cx != cy:
            break
        m += 1
    return m


def pair_matrix(off_pts, on_pts):
    """every (OFF, ON) pair's agreement-prefix length (verbatim structure from
    s2_pairwise.py: best per OFF point, the global best pair, the full matrix)."""
    best_per_off = []
    rows = []
    hist = {}
    g_best = (None, None, -1)
    for o in off_pts:
        row = []
        b = (None, -1)
        for a in on_pts:
            L = agree_prefix_len(o, a)
            row.append(L)
            hist[str(L)] = hist.get(str(L), 0) + 1
            if L > b[1]:
                b = (a, L)
            if L > g_best[2]:
                g_best = (o, a, L)
        best_per_off.append({'off': o, 'best_on': b[0], 'best_agreement': b[1]})
        rows.append(row)
    return best_per_off, g_best, rows, hist


def analyze_row(row, source):
    A = row['A']
    on_pts = sorted({x for x in A if tv(x) == 1})
    off_pts = sorted({x for x in A if tv(x) == 0})

    # the label crosscheck: the re-derived counts vs the row's own on/off record
    xchk = {'on_match': len(on_pts) == row.get('on'),
            'off_match': len(off_pts) == row.get('off')}
    sep = row.get('sep') or []
    xchk['sep_subset_of_on'] = set(sep) <= set(on_pts)
    w_out = row.get('w') or {}
    xchk['sep_weights_above_0.4'] = all(w_out.get(x, 0) > 0.4 for x in sep)
    xchk['ok'] = all(xchk.values())
    if not xchk['ok']:
        raise SystemExit('ROW CROSSCHECK MISMATCH at s=%s (%s): %r'
                         % (row.get('s'), source, xchk))

    # the tower: d_checker's own extraction, imported verbatim
    tow = dc.tower_extract(on_pts, N)
    two_k_deep = 2 * tow['k_deep'] if tow['k_deep'] is not None else None

    # THE POOL'S SHAPE: the (OFF, ON) agreement-prefix structure of the A-set
    best_per_off, g_best, rows_m, hist = pair_matrix(off_pts, on_pts)
    M = g_best[2] if g_best[2] >= 0 else None

    # COVER-TERMS MODE: only when the row carries the cover (the patched relaunch)
    cover = row.get('cover')
    per_term = []
    if cover is not None:
        for t in cover:
            pin = dc.lit_positions(t)               # VERBATIM reuse
            h_t = (max(pin) + 1) if pin else 0      # the analogue of h_g = max(wires) + 1
            pool = [b for b in best_per_off if b['best_agreement'] >= h_t] if pin else best_per_off
            witness = bool(pool) if pin else True   # an all-star term pins nothing: trivially witnessed
            if witness and pin:
                bp = max(pool, key=lambda b: b['best_agreement'])
                best = {'off': bp['off'], 'on': bp['best_on'],
                        'agreement': bp['best_agreement']}
            elif witness:
                best = None
            else:
                best = None
            per_term.append({'term': t, 'pinned_positions': pin, 'h_t': h_t,
                             'head_lock_trivial': True,
                             'pair_witness': witness, 'best_pair': best,
                             'batch_pool_count': len(pool),
                             'batch_pool_examples': [b['off'] for b in pool[:POOL_CAP]]})
    failed = [r for r in per_term if not r['pair_witness']]
    sat = bool(per_term) and not failed
    verdict = None
    if cover is None:
        verdict = 'PENDING - the row carries no cover terms (pre-patch rows); ' \
                  'only the pool\'s shape + the tower are banked'
    elif not per_term:
        verdict = 'NO-DATA - the row\'s cover is empty'
    elif sat:
        verdict = ('SATISFIABLE - every recorded cover term has a per-pair (OFF, ON) '
                   'witness at its own head h_t')
    else:
        verdict = ('FAILS - %d/%d term(s) have h_t beyond every (OFF, ON) pair\'s '
                   'agreement length' % (len(failed), len(per_term)))

    return {'s': row.get('s'), 'source': source, 'verdict_row': row.get('verdict'),
            'nu': row.get('nu'), 'A_size': len(A),
            'tower': {'tip': tow['tip'], 'k_deep': tow['k_deep'],
                      'two_k_deep': two_k_deep, 'L_common_strict': tow['L_common'],
                      'strict_ambiguous': tow['ambiguous'],
                      'strict_note': tow['ambiguous_reason'],
                      'on_depth_counts': tow['on_depth_counts'],
                      'extraction': "d_checker's own tower_extract, imported verbatim"},
            'A_set': {'on_count': len(on_pts), 'off_count': len(off_pts)},
            'pair_agreement': {'max_agreement_any_pair': M,
                               'best_pair': {'off': g_best[0], 'on': g_best[1],
                                             'agreement': g_best[2]} if g_best[2] >= 0 else None,
                               'agreement_length_histogram': hist,
                               'per_off_point_best': best_per_off,
                               'matrix_off_x_on': rows_m},
            'cover_terms_mode': cover is not None,
            'cover': cover,
            'terms_total': len(per_term),
            'h_max_needed_vs_max_agreement': {
                'max_h_t': max((r['h_t'] for r in per_term), default=None),
                'max_pair_agreement': M,
                'heads_outrun_pairs': bool(per_term and M is not None
                                           and max(r['h_t'] for r in per_term) > M)},
            'per_term': per_term,
            'terms_failed': [{'term': r['term'], 'h_t': r['h_t']} for r in failed],
            'pairwise_verdict': verdict,
            'pairwise_satisfiable': (sat if cover is not None else None),
            'record_crosscheck': xchk}


def print_detail(r):
    pa = r['pair_agreement']
    print('=' * 78)
    print('== s=%d  [%s]  row verdict: %s' % (r['s'], r['source'], r['verdict_row']))
    print('   tower: tip %s, 2k_deep=%s, strict L=%s (ambiguous: %s) | ON %d, OFF %d'
          ' (labels re-derived with run177\'s own oracle, counts crosschecked)'
          % (r['tower']['tip'], r['tower']['two_k_deep'], r['tower']['L_common_strict'],
             r['tower']['strict_ambiguous'], r['A_set']['on_count'], r['A_set']['off_count']))
    print('   POOL SHAPE: max (OFF, ON) agreement-prefix M = %s at pair (%s, %s);'
          ' histogram %s'
          % (pa['max_agreement_any_pair'],
             pa['best_pair']['off'] if pa['best_pair'] else '-',
             pa['best_pair']['on'] if pa['best_pair'] else '-',
             pa['agreement_length_histogram']))
    for b in pa['per_off_point_best']:
        print('     OFF %s -> best ON %s, agreement %d'
              % (b['off'], b['best_on'], b['best_agreement']))
    if r['cover_terms_mode']:
        print('   PER-TERM PER-PAIR QUESTION (h_t = deepest pinned position + 1;'
              ' head-lock trivially true; witness = some (OFF, ON) pair agrees on'
              ' the first h_t bits):')
        for t in r['per_term']:
            if t['pair_witness']:
                bp = t['best_pair']
                print('     term %s  h_t=%d  WITNESS  pool=%d  e.g. (%s, %s) agree %s'
                      % (t['term'], t['h_t'], t['batch_pool_count'],
                         bp['off'] if bp else '-', bp['on'] if bp else '-',
                         bp['agreement'] if bp else '-'))
            else:
                print('     term %s  h_t=%d  NO-WITNESS  pool=0  (h_t exceeds every'
                      ' pair\'s agreement, max %s)'
                      % (t['term'], t['h_t'], pa['max_agreement_any_pair']))
        print('   PAIRWISE VERDICT: %s' % r['pairwise_verdict'])
    else:
        print('   COVER-TERMS MODE: PENDING - no cover terms in this row (pre-patch);'
              ' the per-term h_t verdicts need the patched relaunch')
    print('   record crosscheck (oracle-derived on/off/sep vs the row): ok=%s'
          % r['record_crosscheck']['ok'])


def print_table(runs):
    print()
    print('FINAL TABLE (M = max (OFF, ON) agreement; P = max h_t over the row\'s cover'
          ' terms; fail = terms with h_t > M; COVER-TERMS = the per-term form verdict')
    print('(PENDING until the patched relaunch\'s rows carry the cover))')
    hdr = ('  s  |A|  ON  OFF 2k_d  M    P  terms fail POOLWISE COVER-TERMS')
    print(hdr)
    print('-' * len(hdr))
    for r in runs:
        hg = r['h_max_needed_vs_max_agreement']
        print(' %3d %4d %4d %4d %4s %3s %4s %5d %4d %8s  %s' % (
            r['s'], r['A_size'], r['A_set']['on_count'], r['A_set']['off_count'],
            '-' if r['tower']['two_k_deep'] is None else r['tower']['two_k_deep'],
            '-' if hg['max_pair_agreement'] is None else hg['max_pair_agreement'],
            '-' if hg['max_h_t'] is None else hg['max_h_t'],
            r['terms_total'], len(r['terms_failed']),
            'OK' if not hg['heads_outrun_pairs'] else 'OUTRUN',
            'SATISFIABLE' if r['pairwise_satisfiable'] else
            ('FAILS' if r['pairwise_satisfiable'] is not None else 'PENDING')))
    print()


def load_rows():
    """(rows, source, note) - the canonical JSONL when present; else the
    bug-path literal-OUTPATH rows (n=16 identified by their 16-bit points),
    with the provenance flagged; else nothing."""
    if os.path.exists(SRC):
        rows = []
        for line in open(SRC, encoding='utf-8'):
            line = line.strip()
            if line:
                rows.append(json.loads(line))
        return rows, 'canonical record/data/rung_n16_results.jsonl', None
    if os.path.exists(BUGPATH):
        rows, skipped = [], 0
        for line in open(BUGPATH, encoding='utf-8'):
            line = line.strip()
            if not line:
                continue
            e = json.loads(line)
            if e.get('A') and len(e['A'][0]) == N:
                rows.append(e)
            else:
                skipped += 1
        if rows:
            note = ('the canonical %s does not exist; rows read from the PRE-FIX'
                    ' literal-path file %s (rung_npar.run_s wrote to the string'
                    ' \'OUTPATH\' before the fix; %d non-n16 row(s) skipped) - the'
                    ' write site is fixed, the NEXT relaunch lands canonically'
                    % (os.path.relpath(SRC, ROOT),
                       os.path.relpath(BUGPATH, ROOT), skipped))
            return rows, 'bug-path decode\\OUTPATH (pre-fix literal write)', note
    return [], None, None


def main():
    t0 = time.perf_counter()
    print('=' * 78)
    print('N16-PAIRWISE - the n=16 pairwise data-supply check for the sweep\'s rows')
    print('  (the s2_pairwise per-gate logic, extended to the n=16 s-term DNF class)')
    print('  per term t of a recorded cover: h_t = deepest pinned position + 1; the')
    print('  witness = some (OFF, ON) pair agreeing on the first h_t bits (the')
    print('  BallAdj-analogue); pool = OFF points reaching h_t with SOME ON point')
    print('  HONESTY: the pool\'s shape is the precondition datum only; the per-term')
    print('           verdicts need the cover-terms recording (the patched NEXT')
    print('           relaunch carries it; the landed rows lack it - PENDING).')
    print('           NO P vs NP claim anywhere.')
    print('=' * 78, flush=True)

    rows, source, note = load_rows()
    if note:
        print('PROVENANCE NOTE: %s' % note)
        print(flush=True)

    if not rows:
        # THE EMPTY-RUN SHAPE: bank it and exit 0 - the instrument is armed for the
        # rows' canonical landing.
        bank = {'meta': {
            'instrument': ('n16_pairwise.py - the n=16 pairwise data-supply check for '
                           'the sweep\'s rows (the s2_pairwise per-gate logic extended '
                           'to the n=16 s-term DNF class)'),
            'rows_found': 0,
            'canonical_source': os.path.relpath(SRC, ROOT),
            'status': 'NO JSONL YET - no canonical rows and no bug-path rows; the '
                      'instrument is armed and re-runnable after the rows land',
            'modes': {'jsonl_only': 'the pool\'s shape + the tower (always available)',
                      'cover_terms': 'per-term h_t + witness verdicts (rows carrying '
                                     '\'cover\', the patched relaunch)'},
            'honesty': ('the pool\'s shape is the precondition datum only - it cannot '
                        'decide any per-term verdict without the recorded terms; all '
                        'verdicts are per-rung EMPIRICAL data on the loop-sampled '
                        'rows, never a proof. NO P vs NP claim anywhere.'),
            'runtime_total_s': round(time.perf_counter() - t0, 2),
        }, 'runs': []}
        os.makedirs(RECD, exist_ok=True)
        with open(OUT, 'w', encoding='utf-8') as f:
            json.dump(bank, f, indent=1)
        print('NO JSONL YET (canonical %s absent, no n=16 rows at the bug path either).'
              % os.path.relpath(SRC, ROOT))
        print('Empty shape banked: %s' % OUT)
        print('total runtime: %.2fs' % (time.perf_counter() - t0))
        sys.exit(0)

    runs = [analyze_row(row, source) for row in rows]
    for r in runs:
        print_detail(r)
    print_table(runs)

    n_cover = sum(1 for r in runs if r['cover_terms_mode'])
    print('COVER-TERMS MODE: %d/%d row(s) carry the cover; %d row(s) PENDING the patched'
          ' relaunch' % (n_cover, len(runs), len(runs) - n_cover))

    bank = {'meta': {
        'instrument': ('n16_pairwise.py - the n=16 pairwise data-supply check for the '
                       'sweep\'s rows (the s2_pairwise per-gate logic extended to the '
                       'n=16 s-term DNF class)'),
        'rows_found': len(runs),
        'source': source,
        'provenance_note': note,
        'canonical_source': os.path.relpath(SRC, ROOT),
        'row_shape': ('{s, verdict, A, nu, w, on, off, sep} + \'cover\' only in the '
                      'patched relaunch\'s rows; NO (wires, tt) gate structures - the '
                      'n=16 cover class is the s-term DNF'),
        'label_derivation': ('re-derived with run177\'s own parse_prefix/satisfiable '
                             '(the sweep\'s T oracle, reused verbatim); the row\'s on/off '
                             'counts and sep set are CROSSCHECKED - any mismatch exits'),
        'tower_extraction': ("d_checker's own t_of/tower_extract, imported verbatim; the "
                             "tip is the deepest ON 1010-anchored point"),
        'per_term_question': ('per DNF term t of a recorded cover: h_t = (deepest pinned '
                              'literal position) + 1 (the analogue of the S2 per-gate '
                              'h_g = max(wires) + 1, so head-lock at h_t is trivially '
                              'true); the head witness = some ON point a and OFF batch '
                              'point o with o agreeing with a on the first h_t bits (the '
                              'BallAdj-analogue)'),
        'pool': ('per term, the OFF points whose agreement with SOME ON point reaches '
                 'h_t - the batch\'s candidate pool for that pair'),
        'modes_available': {'jsonl_only_pool_shape': True,
                            'cover_terms': n_cover > 0},
        'honest_limitation': ('THE LANDED ROWS CARRY NO COVER TERMS (pre-patch): the '
                              'per-term head requirements and witness verdicts are '
                              'PENDING the patched relaunch (rung_npar.run_s now records '
                              'cover_out); the pool\'s shape banked here is the '
                              'PRECONDITION datum - the (OFF, ON) agreement structure '
                              'the per-term witnesses can only come from - not any '
                              'verdict. NO P vs NP claim anywhere here or downstream.'),
        'runtime_total_s': round(time.perf_counter() - t0, 2),
    }, 'runs': runs}
    os.makedirs(RECD, exist_ok=True)
    with open(OUT, 'w', encoding='utf-8') as f:
        json.dump(bank, f, indent=1)
    print()
    print('JSON banked: %s (%d rungs)' % (OUT, len(runs)))
    print()
    print('HONESTY: the pool\'s shape is the precondition datum; the per-term verdicts')
    print('need the cover-terms recording (the patched NEXT relaunch carries it - the')
    print('current rows lack it, banked as PENDING). Per-rung EMPIRICAL data on the')
    print('loop-sampled rows, never a proof. NO P vs NP claim anywhere.')
    print('total runtime: %.2fs' % (time.perf_counter() - t0))
    sys.exit(0)


if __name__ == '__main__':
    main()
