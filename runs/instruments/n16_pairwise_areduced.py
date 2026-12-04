"""N16-PAIRWISE-AREDUCED - the REDUCED n=16 pairwise data-supply check: the
A-SET-LEVEL form that runs WITHOUT the cover terms (the recovered rows lack
them - the run-383 generation; the cover-terms sweep is PERMANENTLY PARKED
under the resource rule, so this reduced form is what the rows' own data can
decide).

THE REDUCTION.  The banked cover-terms check (n16_pairwise.py, the s2_pairwise
per-gate logic at n=16) needs the rows to carry 'cover' - the recorded s-term
DNF covers - and is GATED on the patched relaunch that never ran.  This
instrument runs the check's inputs that DO exist in the rows: s, verdict,
A (the certificate's points), nu (the fractional value), w (the fractional
weights), on/off, sep.  It mirrors the banked pair-class machinery
(dag_supply.py's supply ledger: cert-correct pairs, per-point err/dodge,
err-frac, the MISCLASSAT-LIKE / SUPPLIED vocabulary) at the A-SET LEVEL:

  - cert = A[:-1]  (the ENTERING cert form - the banked convention: the
    certificate the FINAL-STEP cover is certified against; A[-1] is the row's
    own entering point).
  - the entering points = the FRESH points (not in cert) that are Hamming-1
    from an A-point, PLUS the row's own entering point A[-1] (fresh w.r.t.
    cert by the entering-cert form; flagged, never merged silently).
  - the cert-correct PAIR CLASS = the pairs (o, a) constructible from the
    row's A-set structure: o an OFF cert point, a an ON cert point (labels
    RE-DERIVED with run177's own oracle, the counts and sep crosschecked -
    any mismatch exits, the n16_pairwise discipline).  Every pair is
    cert-correct at the A-set level by construction (its members ARE cert
    points carrying their certified labels).  NO 3^16-pattern enumeration,
    NO head build, NO class census: the row's own points and the Hamming-1
    neighborhood only.
  - the w-weights are the certificate's FRACTIONAL witnesses: pair (o, a)
    carries weight w(a) (the ON member's weight; a pair anchored at an
    unweighted ON point is structural only, weight 0).  The weighted ledger
    (err-frac_w) is the fractional-witness reading; the unweighted ledger is
    the structural class reading.  Both banked, labeled.
  - the pair's INDUCED CLASSIFICATION of an entering point e (the defined
    A-set-level semantics, stated because the cover terms are absent): 1-nearest
    in the agreement-PREFIX metric (the track's own metric - the banked
    agree_prefix_len / BallAdj-analogue structure): e is classified by the
    pair member it agrees with deeper; a tie (equal prefix depth to o and a,
    including both 0) leaves e UNDECIDED by that pair.  (A pair whose own
    members disagree at position 0 - split depth h = 0 - shares no common
    prefix with itself but is still a live member of the induced rule: it
    classifies e by the deeper-agreeing member.)  Pair (o, a) ERRS at e
    iff its induced label != sat(e); DODGES iff induced == sat(e); the
    pair's split depth h = prefix(o, a) is banked with it (h = 0 pairs bind
    nothing and decide nothing).
  - the ledger mirrors dag_supply's exactly: per entering point,
    erring_pairs / dodging_pairs / undecided_pairs / err_fraction =
    erring / N over the FULL class; MISCLASSAT-LIKE at e iff every pair errs
    (err-frac 1.000, dodge 0, undecided 0).

THE ROW VERDICTS (stated, never guessed):
  SUPPLIED     - some fresh entering point has err-frac 1.000 (every
                 cert-correct pair errs there: the A-set-level MISCLASSAT).
  DODGED       - no such point, and some fresh entering point is FULLY
                 decided (undecided = 0) with dodging pairs > 0: the class's
                 correct classifications exist and are named (the honest
                 wall, F-A2's analogue).
  OUT-OF-SCOPE - no fresh entering point is fully decided by the row's pair
                 class (undecided > 0 everywhere): the row's own data cannot
                 decide the supply question.
  VACUOUS      - the pair class is empty (N = 0) under the banked vacuity
                 rule (F-A3): the empty quantification, never a supply datum.

THE TWO FAMILIES (processed SEPARATELY, labeled per family): rows 0-9 are
14-bit (s = 1, 16..24); rows 10-28 are 16-bit (s = 1..19).

THE HONEST SCOPE: the A-set-level form is a REDUCTION of the cover-terms
check - it answers what the rows' own data can decide and names what the
cover terms would add (the per-term head requirements h_t = deepest pinned
literal + 1 and the per-term (OFF, ON) witness verdicts at h_t: the ACTUAL
s-term DNF covers, in place of the defined 1-NN-prefix stand-in).  A
SUPPLIED/DODGED verdict here is a (cert, w, A-set)-level FILTER datum on the
loop-sampled rows, never a proof and never a per-term discharge.  The
entering-point Hamming-1 signature (F-A2) is CHECKED per row and banked as a
finding (a deviation is banked, never smoothed).  **There is NO P vs NP claim
of any kind here or downstream.  NO P vs NP claim anywhere.**

Usage: python n16_pairwise_areduced.py   (no arguments; operates on the banked rows)
"""
import os
import sys
import json
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
RECD = os.path.join(ROOT, 'record', 'data')
SRC = os.path.join(RECD, 'rung_n16_results.jsonl')     # the canonical row path
OUT = os.path.join(RECD, 'n16_pairwise_areduced.json')
REPO_RECD = os.path.join(ROOT, 'PvNP-Lean', 'record', 'data')

TOPK = 24          # entering-point ledger entries banked per row (the rest: counts)
DODGER_CAP = 6     # dodging pairs named per row
ERRER_CAP = 6      # erring pairs named at a supplied point

# the sweep's own T oracle, reused VERBATIM (the n16_pairwise discipline: the
# labels are RE-DERIVED, never taken on faith)
_run177 = open(os.path.join(HERE, 'run177_toy_witness.py'), encoding='utf-8').read()
_HEAD = _run177.split('say("TOY INSTANTIATION')[0]
_NS = {}
exec(compile(_HEAD, 'run177_head', 'exec'), _NS)


def tv(x):
    """x's T value under the sweep's own oracle (1 = ON, 0 = OFF)."""
    t = _NS['parse_prefix'](x)
    return (1 if _NS['satisfiable'](t) else 0) if t is not None else 0


def hamming(a, b):
    return sum(c1 != c2 for c1, c2 in zip(a, b))


def flip_neighbors(x):
    """x's Hamming-1 neighbors (the row's own points and the Hamming-1
    neighborhood only - no enumeration beyond it)."""
    return [x[:k] + ('1' if x[k] == '0' else '0') + x[k + 1:]
            for k in range(len(x))]


# the bit-length LUT: prefix agreement = n - bit_length(x ^ y) (MSB-first
# strings as ints; equal points -> prefix n)
BL = np.zeros(1 << 17, dtype=np.int64)
for _i in range(1, 1 << 17):
    BL[_i] = _i.bit_length()


def agree_prefix(xi, yi, n):
    x = xi ^ yi
    return n if x == 0 else n - int(BL[x])


def analyze_row(row, row_idx, family):
    n = len(row['A'][0])
    A = row['A']
    cert = A[:-1]                       # the ENTERING cert form
    p_own = A[-1]                       # the row's own entering point
    labs = {x: tv(x) for x in A}
    on_all = [x for x in A if labs[x] == 1]
    off_all = [x for x in A if labs[x] == 0]

    # the label crosscheck: the re-derived counts vs the row's own record
    xchk = {'on_match': len(on_all) == row.get('on'),
            'off_match': len(off_all) == row.get('off')}
    sep = row.get('sep') or []
    w_out = row.get('w') or {}
    xchk['sep_subset_of_on'] = set(sep) <= set(on_all)
    xchk['sep_weights_above_0.4'] = all(w_out.get(x, 0) > 0.4 for x in sep)
    xchk['ok'] = all(xchk.values())
    if not xchk['ok']:
        raise SystemExit('ROW CROSSCHECK MISMATCH at row %d s=%s: %r'
                         % (row_idx, row.get('s'), xchk))

    # the entering-point Hamming-1 signature (F-A2's analogue), CHECKED and
    # banked as a finding - a deviation is a datum, never smoothed
    hams_cert = [hamming(p_own, c) for c in cert]
    hams_all = [hamming(p_own, x) for x in A]
    sig = {'A_last': p_own,
           'min_hamming_to_cert': min(hams_cert),
           'hamming1_from_cert': min(hams_cert) == 1,
           'hamming1_from_any_A_point': min(hams_all) == 1,
           'note': ('the banked F-A2 signature HOLDS'
                    if min(hams_cert) == 1 else
                    'F-RELEVANT DEVIATION: A[-1] is Hamming-%d from the '
                    'nearest cert point (the signature fails at this row; '
                    'banked as found)' % min(hams_cert))}

    # the cert's own ON/OFF split (the pair class's members)
    on_cert = [x for x in cert if labs[x] == 1]
    off_cert = [x for x in cert if labs[x] == 0]
    on_i = np.array([int(x, 2) for x in on_cert], dtype=np.int64)
    off_i = np.array([int(x, 2) for x in off_cert], dtype=np.int64)
    w_on = np.array([float(w_out.get(x, 0.0)) for x in on_cert], dtype=np.float64)

    # the cert-correct PAIR CLASS (A-set level): OFF x ON, cert points only
    N = int(off_i.size * on_i.size)
    W = np.repeat(w_on[None, :], off_i.size, axis=0)      # pair weights
    weight_total = float(W.sum())
    # the pair split depths h = prefix(o, a); h = 0 = the members disagree at
    # position 0 (still live under the induced rule - only the Lo = La tie
    # leaves e undecided)
    H = (off_i[:, None] ^ on_i[None, :])
    Hm = np.where(H == 0, n, n - BL[H])
    inert = int((Hm == 0).sum())
    # the class's max agreement (the n16_pairwise pool datum, at the cert class)
    M = int(Hm.max()) if Hm.size else None

    # the entering candidates: fresh = not in cert; Hamming-1 from an A-point,
    # PLUS the row's own entering point (flagged)
    nbrs = set()
    for x in A:
        nbrs.update(flip_neighbors(x))
    cand = sorted(nbrs - set(cert))
    cand_set = set(cand)
    if p_own not in cand_set:
        cand.append(p_own)
        cand_set.add(p_own)
    cert_set = set(cert)
    n_own_anchored = 0
    for e in list(cand_set):
        if e != p_own and not any(hamming(e, x) == 1 for x in cert):
            n_own_anchored += 1

    # the ledger: per fresh entering point, err/dodge/undecided over the class.
    # The pair class is 2-D (|OFF| x |ON|); per pair (i, j) the induced rule is
    # 1-nearest in the prefix metric: sign(La_j - Lo_i) (+1 -> a/ON, -1 ->
    # o/OFF, 0 -> tie = undecided).  The counts close in O(n) per point from
    # the two prefix histograms (the full matrix is materialized only at the
    # named-structure points below).
    sat_e = {e: tv(e) for e in cand}

    def pair_counts(ei, satv):
        """the O(n)-per-point count closure over the 2-D pair class.
        hLo/leLo/ltLo over the OFF side, hLa/whLa over the ON side:
          c_gt (nearest = +1, a's side) = #{(i,j): Lo_i < La_j}
          c_lt (nearest = -1, o's side) = #{(i,j): Lo_i > La_j}
          c_eq (undecided)              = Lo_i == La_j
        the weights ride the ON side (W_ij = w_j)."""
        Lo = np.where(off_i ^ ei == 0, n, n - BL[off_i ^ ei])
        La = np.where(on_i ^ ei == 0, n, n - BL[on_i ^ ei])
        leLo = np.cumsum(np.bincount(Lo, minlength=n + 1))   # #{i: Lo <= v}
        ltLo = np.concatenate(([0], leLo[:-1]))              # #{i: Lo < v}
        hLa = np.bincount(La, minlength=n + 1)
        whLa = np.bincount(La, weights=w_on, minlength=n + 1)
        c_gt = int((hLa * ltLo).sum())
        c_lt = int((hLa * (off_i.size - leLo)).sum())
        c_eq = N - c_gt - c_lt
        wgt = float((whLa * ltLo).sum())
        wlt = float((whLa * (off_i.size - leLo)).sum())
        erring = (c_gt if satv == 0 else 0) + (c_lt if satv == 1 else 0)
        dodging = (c_lt if satv == 0 else 0) + (c_gt if satv == 1 else 0)
        err_w = (wgt if satv == 0 else 0.0) + (wlt if satv == 1 else 0.0)
        dodge_w = (wlt if satv == 0 else 0.0) + (wgt if satv == 1 else 0.0)
        return erring, dodging, c_eq, err_w, dodge_w

    ledger = []
    for e in cand:
        ei = int(e, 2)
        erring, dodging, undecided, err_w, dodge_w = pair_counts(
            ei, sat_e[e])
        kind = ('row-own-entering' if e == p_own else
                'cert-anchored' if any(hamming(e, x) == 1 for x in cert)
                else 'entering-anchored')
        ledger.append({'point': e, 'sat': int(sat_e[e]), 'kind': kind,
                       'erring_pairs': erring, 'dodging_pairs': dodging,
                       'undecided_pairs': undecided,
                       'err_fraction': round(erring / N, 6) if N else None,
                       'dodge_fraction': round(dodging / N, 6) if N else None,
                       'err_frac_weighted': round(err_w / weight_total, 6)
                       if weight_total > 0 else None,
                       'dodge_frac_weighted': round(dodge_w / weight_total, 6)
                       if weight_total > 0 else None,
                       'anchors': [x for x in A if hamming(e, x) == 1][:4]})

    fresh_led = [l for l in ledger]
    supplied = [l for l in fresh_led
                if N and l['erring_pairs'] == N]
    decided = [l for l in fresh_led if l['undecided_pairs'] == 0]
    best = None
    if N:
        best = max(fresh_led,
                   key=lambda l: (l['err_fraction'],
                                  -l['dodging_pairs'],
                                  l['err_frac_weighted'] or 0.0))
    if best is not None and best['err_fraction'] == 0.0:
        # nothing errs anywhere: re-rank by dodge to name the wall honestly
        best = max(fresh_led, key=lambda l: (l['dodge_fraction'],
                                             l['err_frac_weighted'] or 0.0))

    # the row verdict (stated, never guessed)
    if N == 0:
        verdict = 'VACUOUS'
        vnote = ('the cert-correct pair class is empty (N = 0) - the banked '
                 'vacuity rule (F-A3): the empty quantification, never a '
                 'supply datum')
    elif supplied:
        verdict = 'SUPPLIED'
        vnote = ('some fresh entering point carries the misclassification: '
                 'err-frac 1.000, dodge 0, undecided 0 - named below')
    elif decided:
        verdict = 'DODGED'
        vnote = ('no fresh point reaches err-frac 1.000; %d fresh point(s) are '
                 'fully decided and their dodging cert-correct pairs exist '
                 '(named at the best point) - the honest wall at the A-set '
                 'level' % len(decided))
    else:
        verdict = 'OUT-OF-SCOPE'
        vnote = ('no fresh entering point is fully decided by the row\'s pair '
                 'class (undecided pairs > 0 everywhere): the row\'s own data '
                 'cannot decide the supply question - the partial decisions '
                 'are still banked (best point %s: err-frac %s, dodge %s, '
                 'undecided %s) and the cover terms would have to decide the '
                 'rest' % (best['point'] if best else '-',
                           best['err_fraction'] if best else '-',
                           best['dodging_pairs'] if best else '-',
                           best['undecided_pairs'] if best else '-'))

    # the named structures at the best point (dodgers / errers): the full
    # 2-D pair matrix materialized HERE only
    named = {'dodgers': [], 'errers': []}
    if best is not None and N:
        ei = int(best['point'], 2)
        Lo = np.where(off_i ^ ei == 0, n, n - BL[off_i ^ ei])
        La = np.where(on_i ^ ei == 0, n, n - BL[on_i ^ ei])
        nearest = np.sign(La[None, :] - Lo[:, None])   # (|OFF| x |ON|)
        satv = best['sat']
        if satv == 0:
            dod_m, err_m = (nearest == -1), (nearest == 1)
        else:
            dod_m, err_m = (nearest == 1), (nearest == -1)
        # THE COUNTING CROSSCHECK: the O(n) closure vs the materialized
        # matrix at this point - any mismatch exits (the banked discipline)
        if (int(dod_m.sum()) != best['dodging_pairs']
                or int(err_m.sum()) != best['erring_pairs']
                or int((nearest == 0).sum()) != best['undecided_pairs']):
            raise SystemExit(
                'PAIR-COUNT CROSSCHECK MISMATCH at row %d s=%s point %s: '
                'closure (%d/%d/%d) vs matrix (%d/%d/%d)'
                % (row_idx, row.get('s'), best['point'],
                   best['erring_pairs'], best['dodging_pairs'],
                   best['undecided_pairs'],
                   int(err_m.sum()), int(dod_m.sum()),
                   int((nearest == 0).sum())))
        if best['err_frac_weighted'] is not None:
            w_err_m = float(W[err_m].sum())
            w_dod_m = float(W[dod_m].sum())
            if (round(w_err_m / weight_total, 6) != best['err_frac_weighted']
                    or round(w_dod_m / weight_total, 6)
                    != best['dodge_frac_weighted']):
                raise SystemExit(
                    'WEIGHTED-COUNT CROSSCHECK MISMATCH at row %d s=%s '
                    'point %s: closure (%s/%s) vs matrix (%s/%s)'
                    % (row_idx, row.get('s'), best['point'],
                       best['err_frac_weighted'], best['dodge_frac_weighted'],
                       round(w_err_m / weight_total, 6),
                       round(w_dod_m / weight_total, 6)))
        for t, (o_i, a_i) in enumerate(np.argwhere(dod_m)):
            if t >= DODGER_CAP:
                break
            named['dodgers'].append(
                {'off': off_cert[int(o_i)], 'on': on_cert[int(a_i)],
                 'L_o': int(Lo[o_i]), 'L_a': int(La[a_i]),
                 'split_h': int(Hm[o_i, a_i]), 'w_on': float(w_on[a_i])})
        for t, (o_i, a_i) in enumerate(np.argwhere(err_m)):
            if t >= ERRER_CAP:
                break
            named['errers'].append(
                {'off': off_cert[int(o_i)], 'on': on_cert[int(a_i)],
                 'L_o': int(Lo[o_i]), 'L_a': int(La[a_i]),
                 'split_h': int(Hm[o_i, a_i]), 'w_on': float(w_on[a_i])})

    # the banked ledger: the top entries + the row's own entering point
    rank = sorted(fresh_led, key=lambda l: (-l['err_fraction'],
                                            l['dodging_pairs'],
                                            -(l['err_frac_weighted'] or 0.0)))
    bank_pts = {l['point'] for l in rank[:TOPK]}
    bank_pts.add(p_own)
    bank_pts.update(l['point'] for l in supplied)
    banked_ledger = [l for l in fresh_led if l['point'] in bank_pts]

    p_own_dat = next(l for l in fresh_led if l['point'] == p_own)

    return {'row_idx': row_idx, 'family': family, 'n': n, 's': row.get('s'),
            'verdict_row': row.get('verdict'), 'nu': row.get('nu'),
            'A_size': len(A), 'cert_size': len(cert),
            'record_crosscheck': xchk,
            'entering_signature': sig,
            'pair_class': {'N_cert_correct_pairs': N,
                           'n_off_cert': len(off_cert),
                           'n_on_cert': len(on_cert),
                           'weighted_pairs': int((W > 0).sum()),
                           'weight_total': round(weight_total, 6),
                           'nu_vs_weight_total_note':
                               ('nu* = %s is summed over ALL of w (including '
                                'the entering point\'s own weight when it '
                                'carries one); weight_total here is summed '
                                'over the cert\'s pair class only'
                                % row.get('nu')),
                           'inert_pairs_h0': inert,
                           'inert_pairs_h0_note':
                               ('h = 0 = the pair\'s own members disagree at '
                                'position 0 (they share no prefix with each '
                                'other); such pairs are still live members of '
                                'the induced rule - they classify e by the '
                                'deeper-agreeing member, and only the TIE '
                                '(Lo = La) leaves e undecided'),
                           'max_agreement_M': M},
            'candidates': {'fresh_total': len(cand),
                           'cert_anchored': sum(1 for l in fresh_led
                                                if l['kind'] == 'cert-anchored'),
                           'entering_anchored':
                               n_own_anchored
                               + sum(1 for l in fresh_led
                                     if l['kind'] == 'entering-anchored'),
                           'row_own_entering':
                               sum(1 for l in fresh_led
                                   if l['kind'] == 'row-own-entering')},
            'best_entering': best,
            'p_own_datum': p_own_dat,
            'supplied_points': [l['point'] for l in supplied],
            'named_structures_at_best': named,
            'ledger_banked': banked_ledger,
            'ledger_counts': {'fresh_total': len(fresh_led),
                              'fully_decided': len(decided),
                              'err_frac_1': len(supplied)},
            'row_verdict': verdict,
            'row_verdict_note': vnote,
            'cover_terms_would_add':
                ('the per-term head requirements h_t = (deepest pinned literal '
                 'position) + 1 and the per-term (OFF, ON) witness verdicts at '
                 'h_t - the ACTUAL s-term DNF covers in place of the defined '
                 '1-NN-prefix stand-in; the reduced verdicts here are '
                 '(cert, w, A-set)-level data only')}


def print_table(fam_name, rows):
    print()
    print('=== FAMILY %s: the per-row A-SET-LEVEL supply table ===' % fam_name)
    hdr = ('  s  |A|  N-pairs  M  #fresh  best-entering         sat  err-frac  '
           'dodge  w-err  VERDICT')
    print(hdr)
    print('-' * len(hdr))
    for r in rows:
        b = r['best_entering']
        print(' %3d %4d %7d %3d %6d  %s  %3d  %8.3f  %5d  %5.2f  %s' % (
            r['s'], r['A_size'], r['pair_class']['N_cert_correct_pairs'],
            r['pair_class']['max_agreement_M'] if
            r['pair_class']['max_agreement_M'] is not None else -1,
            r['candidates']['fresh_total'],
            b['point'] if b else '-',
            b['sat'] if b else -1,
            b['err_fraction'] if b else 0.0,
            b['dodging_pairs'] if b else 0,
            (b['err_frac_weighted'] if b and b['err_frac_weighted'] is not None
             else 0.0),
            r['row_verdict']))
    for r in rows:
        if not r['entering_signature']['hamming1_from_cert']:
            print('  SIGNATURE DEVIATION at s=%d: %s' % (
                r['s'], r['entering_signature']['note']))


def main():
    t0 = time.perf_counter()
    sys.stdout.reconfigure(encoding='utf-8')
    print('=' * 78)
    print('N16-PAIRWISE-AREDUCED - the REDUCED n=16 pairwise data-supply check')
    print('  (the A-set-level form, WITHOUT the cover terms - the rows lack')
    print('   them; the cover-terms sweep is permanently parked under the')
    print('   resource rule, so this reduced form is what the rows can decide)')
    print('  cert = A[:-1]; entering points = fresh Hamming-1 neighbors of the')
    print('  A-points (+ the row\'s own entering point, flagged); the cert-')
    print('  correct pair class = the row\'s own (OFF, ON) cert pairs, the')
    print('  w-weights as the certificate\'s fractional witnesses. NO 3^16')
    print('  enumeration. NO P vs NP claim anywhere.')
    print('=' * 78, flush=True)

    rows = []
    for line in open(SRC, encoding='utf-8'):
        line = line.strip()
        if line:
            rows.append(json.loads(line))

    # THE TWO FAMILIES, processed SEPARATELY and labeled per family
    fam14 = [r for r in rows if len(r['A'][0]) == 14]
    fam16 = [r for r in rows if len(r['A'][0]) == 16]
    idx_of = {id(r): i for i, r in enumerate(rows)}
    runs14 = [analyze_row(r, idx_of[id(r)], '14bit') for r in fam14]
    runs16 = [analyze_row(r, idx_of[id(r)], '16bit') for r in fam16]
    print_table('14bit (rows 0-9, s = 1, 16..24)', runs14)
    print_table('16bit (rows 10-28, s = 1..19)', runs16)

    # the summary
    def summ(rs):
        sup = ['s=%d@%s' % (r['s'], ','.join(r['supplied_points'][:3]))
               for r in rs if r['row_verdict'] == 'SUPPLIED']
        dod = [str(r['s']) for r in rs if r['row_verdict'] == 'DODGED']
        oos = [str(r['s']) for r in rs if r['row_verdict'] == 'OUT-OF-SCOPE']
        vac = [str(r['s']) for r in rs if r['row_verdict'] == 'VACUOUS']
        return sup, dod, oos, vac
    for name, rs in (('14bit', runs14), ('16bit', runs16)):
        sup, dod, oos, vac = summ(rs)
        print()
        print('FAMILY %s VERDICTS: SUPPLIED at %s | DODGED at %s | '
              'OUT-OF-SCOPE at %s | VACUOUS at %s'
              % (name, sup or 'none', dod or 'none', oos or 'none',
                 vac or 'none'))

    print()
    print('HONEST SCOPE: the A-set-level form is a REDUCTION of the cover-terms')
    print('check - it answers what the rows\' own data can decide (the defined')
    print('1-NN-prefix pair rule over the row\'s own points) and names what the')
    print('cover terms would add (the per-term h_t verdicts on the ACTUAL')
    print('covers). Per-row EMPIRICAL FILTER data on the loop-sampled rows,')
    print('never a proof. NO P vs NP claim anywhere.')
    print('total runtime: %.2fs' % (time.perf_counter() - t0))

    bank = {'meta': {
        'instrument': ('n16_pairwise_areduced.py - the REDUCED n=16 pairwise '
                       'data-supply check: the A-set-level form WITHOUT the '
                       'cover terms'),
        'the_reduction': ('the cover-terms sub-question (step 2\'s third check, '
                          'n16_pairwise.py) is GATED: the n=16 rows at '
                          'record/data/rung_n16_results.jsonl lack cover terms '
                          '(the run-383 generation) and the sweep is '
                          'permanently parked under the resource rule. THE '
                          'REDUCED FORM runs the check\'s inputs that exist in '
                          'the rows: s, verdict, A, nu, w, on/off, sep - at '
                          'the A-SET level, mirroring the banked pair-class '
                          'machinery (dag_supply.py\'s supply ledger: '
                          'cert-correct pairs, per-point err/dodge, err-frac, '
                          'MISCLASSAT-LIKE / SUPPLIED).'),
        'rows_found': len(rows),
        'canonical_source': os.path.relpath(SRC, ROOT),
        'families': {'14bit': 'rows 0-9 (s = 1, 16..24), processed separately',
                     '16bit': 'rows 10-28 (s = 1..19), processed separately'},
        'row_shape': '{s, verdict, A, nu, w, on, off, sep}; NO cover terms, NO '
                     '(wires, tt) gate structures',
        'cert_form': 'ENTERING (cert = A[:-1]; A[-1] = the row\'s own entering '
                     'point, flagged, never merged silently)',
        'entering_points': ('the FRESH points (not in cert) that are Hamming-1 '
                            'from an A-point, plus the row\'s own entering '
                            'point; in-cert points never supply data (F-A4\'s '
                            'mechanism); NO 3^16-pattern enumeration - the '
                            'row\'s own points and the Hamming-1 neighborhood '
                            'only'),
        'pair_class': ('the cert-correct pairs constructible from the row\'s '
                       'A-set structure: (OFF cert point, ON cert point); '
                       'every pair is cert-correct at the A-set level by '
                       'construction (its members carry their certified '
                       'labels, re-derived with run177\'s own oracle and '
                       'crosschecked - any mismatch exits)'),
        'w_weights': ('the certificate\'s FRACTIONAL witnesses: pair (o, a) '
                      'carries weight w(a) (the ON member\'s weight; '
                      'unweighted ON anchors give structural-only pairs of '
                      'weight 0); the weighted ledger (err_frac_weighted) is '
                      'the fractional-witness reading, the unweighted ledger '
                      'the structural class reading; both banked'),
        'induced_rule': ('THE DEFINED A-SET-LEVEL SEMANTICS (stated because the '
                         'cover terms are absent): the pair\'s induced '
                         'classification of an entering point e is 1-nearest '
                         'in the agreement-PREFIX metric (the track\'s own '
                         'metric - the banked agree_prefix_len / '
                         'BallAdj-analogue structure): e is classified by the '
                         'member it agrees with deeper; a tie (equal depth, '
                         'including both 0) leaves e UNDECIDED by that pair. '
                         'This is a defined stand-in, NOT the class\'s actual '
                         'behavior - the cover terms would replace it with '
                         'the per-term verdicts'),
        'ledger': ('per entering point: erring_pairs / dodging_pairs / '
                   'undecided_pairs over the FULL class; err_fraction = '
                   'erring / N; MISCLASSAT-LIKE at e iff err-frac 1.000 '
                   '(dodge 0, undecided 0)'),
        'verdict_rules': {'SUPPLIED': 'some fresh entering point has err-frac '
                                      '1.000 (every cert-correct pair errs '
                                      'there)',
                          'DODGED': 'no such point; some fresh point is fully '
                                    'decided (undecided = 0) with dodging '
                                    'pairs > 0, named (the honest wall)',
                          'OUT-OF-SCOPE': 'no fresh point is fully decided by '
                                          'the row\'s pair class - the row\'s '
                                          'data cannot decide (stated, never '
                                          'guessed)',
                          'VACUOUS': 'the pair class is empty (N = 0) under '
                                     'the banked vacuity rule (F-A3) - never '
                                     'a supply datum'},
        'label_derivation': ('re-derived with run177\'s own parse_prefix/'
                             'satisfiable (the sweep\'s T oracle, reused '
                             'verbatim); the row\'s on/off counts and sep set '
                             'are CROSSCHECKED - any mismatch exits'),
        'signature_check': ('the entering-point Hamming-1 signature (F-A2) is '
                            'CHECKED per row and banked as a finding; a '
                            'deviation is banked as found, never smoothed'),
        'honest_scope': ('the A-set-level form is a REDUCTION of the '
                         'cover-terms check - it answers what the rows\' own '
                         'data can decide and names what the cover terms '
                         'would add (the per-term head requirements h_t and '
                         'the per-term (OFF, ON) witness verdicts at h_t, on '
                         'the ACTUAL s-term DNF covers). FILTER language '
                         'throughout: per-row EMPIRICAL data on the '
                         'loop-sampled rows, never a proof, never a per-term '
                         'discharge. There is NO P = NP claim and NO P != NP '
                         'claim of any kind here or downstream. NO P vs NP '
                         'claim anywhere.'),
        'runtime_total_s': round(time.perf_counter() - t0, 2),
    },
        'families': {'14bit': runs14, '16bit': runs16},
        'rows': runs14 + runs16}
    os.makedirs(RECD, exist_ok=True)
    with open(OUT, 'w', encoding='utf-8') as f:
        json.dump(bank, f, indent=1)
    print()
    print('JSON banked: %s (%d rows)' % (OUT, len(rows)))
    # the repo copy (the n16_pairwise.json layout: banked both sides)
    try:
        os.makedirs(REPO_RECD, exist_ok=True)
        import shutil
        shutil.copyfile(OUT, os.path.join(REPO_RECD,
                                          'n16_pairwise_areduced.json'))
        print('repo copy: %s' % os.path.join(REPO_RECD,
                                             'n16_pairwise_areduced.json'))
    except OSError as e:
        print('repo copy SKIPPED (%s)' % e)
    sys.exit(0)


if __name__ == '__main__':
    main()
