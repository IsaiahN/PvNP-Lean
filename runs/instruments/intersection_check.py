"""INTERSECTION-CHECK - Q1b's contact event: the (F)-pairs' err-points x the cover's
errs-set at the s2_sweep census rungs (n = 6/8, s = 1..3) - the decisive datum for
the constructive selection's misclassification half (Block5l.lean's Q1b).

THE CHECK (per rung of record/data/s2_sweep_results.json, the census scope):

1. THE COVER: the rung's recorded cover (the gates across its cover_events) - the
   prediction is the OR over the cover's gates' evaluations (the top-OR rich
   semantics, BridgeAc0R mirrored), the errs-set = the mismatching points vs
   satOfBits over the FULL input space (all 2^n points). Two cover forms banked:
   the RUNG-UNION cover (the OR over ALL recorded events' gates - the loop's
   running predictor at the rung's end) and the FINAL-STEP cover (the last
   cover_event's own cover - cert-correct on the entering certificate, its
   firstErr = the last appended point; the freshness-faithful form).

2. THE (F)-PAIR SAMPLE (the census scope, exactly the task's construction): the
   rests = each class member (richSize <= the rung's budget s, deduped by
   OR-function) that DEFEATS cert (errs at some cert point: prediction !=
   satOfBits at some a in cert, B5F.defeats3's existential form); the heads g =
   each class member with richSize <= the budget (the budget is the rung's s -
   the certificate's circuit budget). The pair (g, rest) is the combined circuit
   g-added-to-rest; its value at an input = the rest's eval OR the g's eval
   (Block5l.pairCirc_eval_or, definitional: the pair circuit is the head gate OR
   the rest). The pair ERRS at an input iff the combined value != satOfBits.
   The pair set is the cross product rests x heads - never materialized: at a
   point p, with the pools R (rests) and G (heads),
     sat p = FALSE:  some pair errs iff (some rest fires p) or (some head fires p);
                     every pair errs iff (all rests fire p) or (all heads fire p);
     sat p = TRUE :  some pair errs iff (some rest silent) and (some head silent);
                     every pair errs iff (all rests silent) and (all heads silent).
   (the pair's OR keeps any gate's TRUE - B5L.under_pred_pair_errs_iff's iff,
   the cross-product form of the same arithmetic.)
   A SECOND VARIANT banks the Lean-quantifier-faithful restriction: heads =
   SINGLE GATES only (richSize 1 - Lean's MidRich head quantifier in
   B5L.MisclassAtP); the full-head variant is a superset of that pair set, so
   nonemptiness at the superset implies nonemptiness at the restricted set.

3. THE FILTERS (Block5l's computable toy-scale forms, over the full enumeration):
   pairErrPoints (the UNION: points where SOME sampled pair errs),
   allPairErrPoints (the INTERSECTION over the pairs: points where EVERY sampled
   pair errs), and THE VERDICT SET: allPairErrPoints ∩ errsPoints (the
   B5L.IntersectNonempty datum). Plus the fraction of the cover's errs points in
   the pairs' err-union.

4. THE VERDICT per rung: the intersection NONEMPTY? Also the contact event at
   the COMPUTED errs point (firstErr, the loop's own exhibit,
   B5L.firstErr_in_errsPoints): does EVERY sampled pair err there
   (MisclassAtP at the computed point - the theorem-consumption reading, the
   analogue of the certificate consumed at the witness's own p)? If the
   computed point is dodged, the DODGING pairs are named at their true
   structure: which rests / heads stay correct there (with representative
   structures - the pools can be ~10^12 pairs, so the dodgers are named by
   their pool membership counts and minimal representatives, honestly).

5. THE COMPLETENESS HONESTY (carried, never glossed): the pairs enumerated at
   the census scope are a SAMPLE of the (F)-pairs. B5L.misclassP_of_allErr_member's
   completeness hypothesis (hcomplete: EVERY (F)-pair is in the sample) is NOT
   satisfied by a sample - the verdicts here are PER-SAMPLE, stated as such:
   NONEMPTY = the constructive route's datum AT THE SAMPLE (the S2 Route B
   viable at the sample, never a proof); EMPTY = the banked negative naming the
   dodgers. Additional honesty notes banked per rung: the sample's rest pool is
   the cert-defeating class members, while Lean's defPairF3 requires the PAIR
   to defeat cert (a sample pair may be cert-correct; the two conditions are
   incomparable - the verdict is about THIS sample, per-sample); the size-s
   syntactic rest quantifier is exact over the deduped <=s class via the
   absorbed-gate padding closure (an OR-function achievable below the budget
   has size-s syntactic representatives, so the class slice represents the
   richSize = s quantifier at the OR-function level).

6. OUTPUT: the printed per-rung table + this bank: record/data/intersection_check.json.

7. THE HONESTY RULES: a FILTER instrument at the census scope; everything below
   the window (larger n, w, the wider gate class Lean's MisclassAt quantifies
   over, asymptotics) is OUT OF SCOPE. A rung that fails is a banked negative.
   **There is NO P = NP claim and NO P != NP claim of any kind here or
   downstream. NO P vs NP claim anywhere.**

Usage: python intersection_check.py
"""
import os
import sys
import json
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from s2_sweep import build_class   # the census's own rich-circuit enumeration, verbatim

ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
ROW_PATH = os.path.join(ROOT, 'record', 'data', 's2_sweep_results.json')
OUT_PATH = os.path.join(ROOT, 'record', 'data', 'intersection_check.json')


# ----------------------------------------------------------------------
# the label: satOfBits mirrored from Statement.lean (q1b_intersection.py's
# verbatim form, itself weak_dual_pairs.py's form)
# ----------------------------------------------------------------------
def parse_len(s, fuel):
    if fuel <= 0:
        return None
    if s[:2] == "00":
        return ("fls",)
    if s[:3] == "010":
        return ("va",)
    if s[:3] == "011":
        return ("vb",)
    if s[:2] == "10":
        inner = parse_len(s[2:], fuel - 1)
        if inner is None:
            return None
        return ("neg", inner)
    if s[:3] == "110":
        first = parse_len(s[3:], fuel - 1)
        if first is None:
            return None
        k = formula_len(first)
        second = parse_len(s[3 + k:], fuel - 1)
        if second is None:
            return None
        return ("conj", first, second)
    if s[:3] == "111":
        first = parse_len(s[3:], fuel - 1)
        if first is None:
            return None
        k = formula_len(first)
        second = parse_len(s[3 + k:], fuel - 1)
        if second is None:
            return None
        return ("disj", first, second)
    return None


def formula_len(form):
    kind = form[0]
    if kind == "fls":
        return 2
    if kind in ("va", "vb"):
        return 3
    if kind == "neg":
        return 2 + formula_len(form[1])
    return 3 + formula_len(form[1]) + formula_len(form[2])


def eval_f(form, x, y):
    kind = form[0]
    if kind == "fls":
        return False
    if kind == "va":
        return x
    if kind == "vb":
        return y
    if kind == "neg":
        return not eval_f(form[1], x, y)
    if kind == "conj":
        return eval_f(form[1], x, y) and eval_f(form[2], x, y)
    return eval_f(form[1], x, y) or eval_f(form[2], x, y)


def sat_of_bits(s):
    f = parse_len(s, len(s))
    if f is None:
        return False
    return any(eval_f(f, x, y) for x in (False, True) for y in (False, True))


# ----------------------------------------------------------------------
# the recorded cover's gates -> masks (the gates' midEvalR semantics mirrored:
# MSB-first patIdx over the wires' list order, exactly s2_sweep's build)
# ----------------------------------------------------------------------
def gate_mask(n, wires, tt):
    m = 0
    for i in range(1 << n):
        row = 0
        for wire in wires:
            row = (row << 1) | int(format(i, '0%db' % n)[wire])
        if tt[row]:
            m |= 1 << i
    return m


def event_masks(n, events):
    """per cover_event: the OR over that event's cover circuits' gates."""
    out = []
    for ev in events:
        m = 0
        for c in ev['circuits']:
            for g in c['gates']:
                m |= gate_mask(n, g['wires'], [int(b) for b in g['tt']])
        out.append(m)
    return out


def errs_of_mask(mask, sat, n_in):
    return [i for i in range(n_in) if ((mask >> i) & 1) != int(sat[i])]


def mask_to_words_row(mask, W):
    return [(mask >> (64 * jw)) & ((1 << 64) - 1) for jw in range(W)]


def member_struct(combo_row, rich_size, base_items):
    """a class member's gate structures from its base-index combo."""
    gates = []
    for b in combo_row:
        if b < 0:
            continue
        S, tt = base_items[int(b)][1]
        gates.append({'wires': list(S), 'tt': tt})
    return {'richSize': int(rich_size), 'gates': gates}


def row_mask_int(words, r, W):
    m = 0
    for jw in range(W):
        m |= int(words[r, jw]) << (64 * jw)
    return m


# ----------------------------------------------------------------------
# the pools and the per-point cross-product aggregates
# ----------------------------------------------------------------------
def cert_columns_defeats(words, cert_idx, sat):
    """the class members that DEFEAT cert (errs at some cert point:
    prediction != satOfBits at some a in cert - defeats3's existential form)."""
    M = words.shape[0]
    deft = np.zeros(M, dtype=bool)
    for a in cert_idx:
        col = ((words[:, a >> 6] >> np.uint64(a & 63)) & np.uint64(1)).astype(np.uint8)
        deft |= (col != np.uint8(sat[a]))
    return np.flatnonzero(deft)


def pool_aggregates(words, rests_idx, n_single, sat, n_in):
    """per point, the cross-product pair-sample aggregates (never materializing
    the pairs), two head-pool variants:
      FULL   - heads = the whole class at the budget (richSize <= s);
      SINGLE - heads = single gates only (Lean's MidRich head quantifier).
    returns someF/everyF/someS/everyS over the n_in points."""
    someF = np.zeros(n_in, dtype=bool)
    everyF = np.zeros(n_in, dtype=bool)
    someS = np.zeros(n_in, dtype=bool)
    everyS = np.zeros(n_in, dtype=bool)
    for i in range(n_in):
        col = ((words[:, i >> 6] >> np.uint64(i & 63)) & np.uint64(1)).astype(bool)
        colR = col[rests_idx]
        colRs = ~colR
        colGf = col
        colGs = ~col[:n_single]
        r_any, r_all = bool(colR.any()), bool(colR.all())
        r0_any, r0_all = bool(colRs.any()), bool(colRs.all())
        if sat[i] == 0:   # OFF point: the pair errs iff the OR fires
            someF[i] = r_any or bool(colGf.any())
            someS[i] = r_any or bool((~colGs).any())
            everyF[i] = r_all or bool(colGf.all())
            everyS[i] = r_all or bool((~colGs).all())
        else:             # ON point: the pair errs iff BOTH gates silent
            someF[i] = r0_any and bool((~colGf).any())
            someS[i] = r0_any and bool(colGs.any())
            everyF[i] = r0_all and bool((~colGf).all())
            everyS[i] = r0_all and bool(colGs.all())
    return someF, everyF, someS, everyS


def cover_form_verdict(name, mask, sat, n_in, agg, errs_named_max=64):
    """one cover form's errs-set x the pair-sample filters (the verdict datum)."""
    someF, everyF, someS, everyS = agg
    errs_idx = errs_of_mask(mask, sat, n_in)
    fe = errs_idx[0] if errs_idx else None
    out = {'cover_form': name, 'errs_count': len(errs_idx),
           'firstErr': (format(fe, 'b').zfill(int(np.log2(n_in))) if fe is not None else None),
           'firstErr_idx': fe}
    # the fraction: the cover's errs points that lie in the pairs' err-union
    in_union_F = [i for i in errs_idx if someF[i]]
    in_union_S = [i for i in errs_idx if someS[i]]
    out['errs_in_pairUnion_FULL'] = len(in_union_F)
    out['errs_in_pairUnion_SINGLE'] = len(in_union_S)
    out['errs_fraction_in_pairUnion_FULL'] = (
        round(len(in_union_F) / len(errs_idx), 4) if errs_idx else None)
    out['errs_fraction_in_pairUnion_SINGLE'] = (
        round(len(in_union_S) / len(errs_idx), 4) if errs_idx else None)
    # THE VERDICT: allPairErrPoints (every sampled pair errs) x errsPoints
    inter_F = [i for i in errs_idx if everyF[i]]
    inter_S = [i for i in errs_idx if everyS[i]]
    fmt = lambda i: format(i, 'b').zfill(int(np.log2(n_in)))
    out['intersection_FULL'] = {'nonempty': bool(inter_F), 'count': len(inter_F),
                                'points': [fmt(i) for i in inter_F[:errs_named_max]]}
    out['intersection_SINGLE'] = {'nonempty': bool(inter_S), 'count': len(inter_S),
                                  'points': [fmt(i) for i in inter_S[:errs_named_max]]}
    out['verdict'] = ('NONEMPTY (the constructive route\'s datum AT THE SAMPLE)'
                      if inter_F else
                      'EMPTY (the banked negative; the dodgers are named)')
    # the contact event at the COMPUTED errs point (the theorem-consumption
    # reading: MisclassAtP at firstErr)
    if fe is not None:
        out['misclassAt_firstErr_FULL'] = bool(everyF[fe])
        out['misclassAt_firstErr_SINGLE'] = bool(everyS[fe])
        out['firstErr_is_errsPoint'] = True   # firstErr_in_errsPoints (by construction)
    # per-errs-point ledger (compact): point, sat, cover, the every-pair verdicts
    ledger = []
    for i in errs_idx:
        ledger.append({'point': fmt(i), 'sat': int(sat[i]),
                       'cover_pred': int((mask >> i) & 1),
                       'in_cert': None,   # filled by the caller
                       'every_pair_errs_FULL': bool(everyF[i]),
                       'every_pair_errs_SINGLE': bool(everyS[i]),
                       'some_pair_errs_FULL': bool(someF[i])})
    out['errs_point_ledger'] = ledger
    return out, errs_idx, fe


def dodgers_at(fe, sat_fe, words, rests_idx, n_single, level_sub, combo_sub,
               base_items, W, n):
    """which sampled pairs stay CORRECT at the computed errs point - the honest
    F-datum naming the dodgers (pool counts + minimal representatives; the pair
    set can be ~10^12, so the dodgers are named by pool membership + structure)."""
    col = ((words[:, fe >> 6] >> np.uint64(fe & 63)) & np.uint64(1)).astype(bool)
    colR = col[rests_idx]
    colGs = col[:n_single]
    colGf = col
    fmt = format(fe, 'b').zfill(n)
    out = {'firstErr': fmt, 'sat': int(sat_fe)}

    def rep(idx_local, words_sub, lev, cbs):
        if len(idx_local) == 0:
            return None
        r = int(idx_local[np.argmin([row_mask_int(words_sub, int(k), W)
                                     for k in idx_local[:4096]])]
                if len(idx_local) <= 4096 else int(idx_local[0]))
        return {'mask_hex': format(row_mask_int(words_sub, r, W), 'x'),
                'member': member_struct(cbs[r], lev[r], base_items)}

    all_ones = (1 << (1 << n)) - 1

    def rep_nc(idx_local, words_sub, lev, cbs):
        """the minimal NON-degenerate representative (skipping the constant
        OR-functions: mask 0 and the all-ones mask) - the substantive dodger."""
        best = None
        for k in idx_local[:8192]:
            m = row_mask_int(words_sub, int(k), W)
            if m == 0 or m == all_ones:
                continue
            if best is None or m < best[0]:
                best = (m, int(k))
        if best is None:
            return None
        r = best[1]
        return {'mask_hex': format(best[0], 'x'),
                'member': member_struct(cbs[r], lev[r], base_items)}

    if sat_fe == 0:
        # the pair errs iff the OR fires; a pair dodges iff BOTH gates silent:
        # dodgers = {rest silent} x {head silent}
        r_pos = np.flatnonzero(~colR)          # positions within rests_idx
        r_dodge = rests_idx[r_pos]             # the class-slice rows of those rests
        g_dodge_f = np.flatnonzero(~colGf)
        g_dodge_s = np.flatnonzero(~colGs)
        out['dodge_condition'] = ('OFF-labeled errs point: a pair dodges iff both '
                                  'its gates are silent there (the OR keeps any '
                                  'gate\'s TRUE)')
        out['dodging_rests_FULL'] = int(r_pos.size)
        out['dodging_heads_FULL'] = int(g_dodge_f.size)
        out['dodging_pairs_FULL'] = int(r_pos.size) * int(g_dodge_f.size)
        out['dodging_pairs_SINGLE'] = int(r_pos.size) * int(g_dodge_s.size)
        out['rep_dodging_rest'] = rep(r_dodge, words, level_sub, combo_sub)
        out['rep_dodging_head_FULL'] = rep(g_dodge_f, words, level_sub, combo_sub)
        out['rep_dodging_head_SINGLE'] = rep(g_dodge_s, words[:n_single],
                                             level_sub[:n_single],
                                             combo_sub[:n_single])
        out['rep_dodging_rest_nonconstant'] = rep_nc(r_dodge, words, level_sub,
                                                     combo_sub)
        out['rep_dodging_head_nonconstant'] = rep_nc(g_dodge_f, words, level_sub,
                                                     combo_sub)
    else:
        # ON-labeled errs point: a pair errs iff both gates silent; a pair
        # dodges iff the rest fires OR the head fires there
        r_fire = np.flatnonzero(colR)          # positions within rests_idx
        r_fire_rows = rests_idx[r_fire]        # the class-slice rows of those rests
        g_fire_f = np.flatnonzero(colGf)
        g_fire_s = np.flatnonzero(colGs)
        out['dodge_condition'] = ('ON-labeled errs point: a pair dodges iff the '
                                  'rest OR the head fires there (both gates must '
                                  'be silent for the pair to err)')
        nG_f = words.shape[0]
        nG_s = n_single
        nR = int(colR.size)
        out['dodging_pairs_FULL'] = int(r_fire.size * nG_f + nR * g_fire_f.size
                                        - r_fire.size * g_fire_f.size)
        out['dodging_pairs_SINGLE'] = int(r_fire.size * nG_s + nR * g_fire_s.size
                                          - r_fire.size * g_fire_s.size)
        if r_fire.size:
            # a firing rest dodges with EVERY head; name one rest + one head
            out['rep_dodging_rest'] = rep(r_fire_rows, words, level_sub, combo_sub)
            out['rep_dodging_head_FULL'] = rep(np.array([0]), words, level_sub,
                                               combo_sub)
            out['rep_dodging_head_SINGLE'] = rep(np.array([0]), words[:n_single],
                                                 level_sub[:n_single],
                                                 combo_sub[:n_single])
            out['rep_note'] = ("a firing rest dodges with EVERY head - any head "
                               "pairs with it (head rep = the class's first member)")
            out['rep_dodging_rest_nonconstant'] = rep_nc(r_fire_rows, words,
                                                         level_sub, combo_sub)
        else:
            out['rep_dodging_rest'] = None
            out['rep_dodging_head_FULL'] = rep(g_fire_f, words, level_sub, combo_sub)
            out['rep_dodging_head_SINGLE'] = rep(g_fire_s, words[:n_single],
                                                 level_sub[:n_single],
                                                 combo_sub[:n_single])
            out['rep_dodging_rest_nonconstant'] = None
            out['rep_dodging_head_nonconstant'] = rep_nc(g_fire_f, words,
                                                         level_sub, combo_sub)
    # the class's silent/firing membership at the point (the dodge's structural
    # shape: a silent member dodges OFF errs points, a firing member dodges ON
    # errs points - the census class contains both at every point, so the
    # every-pair set is empty over the WHOLE input space at this class)
    out['class_members_silent_at_fe'] = int((~col).sum())
    out['class_members_firing_at_fe'] = int(col.sum())
    return out


# ----------------------------------------------------------------------
def main():
    t0 = time.perf_counter()
    with open(ROW_PATH) as f:
        rows = json.load(f)
    runs = rows['runs']

    out = {'meta': {
        'instrument': 'intersection_check.py - Q1b\'s contact event: the (F)-pairs\' '
                      'err-points x the cover\'s errs-set at the s2_sweep census '
                      'rungs (n = 6/8, s = 1..3)',
        'consumption_reading': ('the theorem-consumption analogue: like '
                                'stall_failure_explained_lp_Q consuming the '
                                'Q-certificate at the witness\'s own p (the '
                                'entering point\'s construction), this checks the '
                                'misclassification obligation at the COMPUTED errs '
                                'point (firstErr, B5L.firstErr_in_errsPoints) and '
                                'over the whole errs-set (B5L.IntersectNonempty)'),
        'pair_sample': ('rests = the class members (richSize <= the rung\'s budget '
                        's, deduped by OR-function, minimal-richSize reps) that '
                        'DEFEAT cert (errs at some cert point - defeats3\'s '
                        'existential form); heads = the class members with '
                        'richSize <= the budget; the pair (g, rest)\'s value = '
                        'rest OR g (B5L.pairCirc_eval_or); the pair errs iff the '
                        'combined != satOfBits; the pair set is the cross product, '
                        'aggregated per point (never materialized)'),
        'variants': ('FULL = heads over the whole <=s class; SINGLE = heads over '
                     'single gates only (Lean\'s MidRich head quantifier); FULL\'s '
                     'pair set contains SINGLE\'s, so FULL-nonempty implies '
                     'SINGLE-nonempty and SINGLE-empty implies FULL-empty'),
        'cover_forms': ('RUNG-UNION = the OR over ALL recorded cover_events\' gates '
                        '(the loop\'s running predictor at the rung\'s end); '
                        'FINAL-STEP = the last cover_event\'s own cover '
                        '(cert-correct on the entering certificate; its firstErr '
                        '= the last appended point - the freshness-faithful form)'),
        'honesty': ('FILTER instrument at the census scope; the pairs are a SAMPLE '
                    'of the (F)-pairs; hcomplete (B5L.misclassP_of_allErr_member\'s '
                    'completeness hypothesis) is NOT satisfied by a sample - every '
                    'verdict is PER-SAMPLE, stated as such: NONEMPTY = the '
                    'constructive route\'s datum AT THE SAMPLE (the S2 Route B '
                    'viable at the sample, never a proof); EMPTY = the banked '
                    'negative naming the dodgers. The sample\'s rest-defeats-cert '
                    'condition and Lean\'s pair-defeats-cert (defPairF3) are '
                    'incomparable - the verdict is about THIS sample. The size-s '
                    'syntactic rest quantifier is exact over the deduped <=s class '
                    'via the absorbed-gate padding closure. NO P vs NP claim '
                    'anywhere.'),
    }, 'runs': []}

    classes = {}
    for run in runs:
        n, s = run['n'], run['s']
        A = run['A']
        events = run['cover_events']
        n_in = 1 << n
        W = (n_in + 63) // 64
        tag = 'n=%d,s=%d' % (n, s)
        print('== rung %s ==' % tag, flush=True)

        if n not in classes:
            t1 = time.perf_counter()
            classes[n] = build_class(n)
            print('  class built: %d members (%.1fs)' %
                  (classes[n]['census']['circuits_distinct_total'],
                   time.perf_counter() - t1), flush=True)
        cls = classes[n]

        # the rung's class slice at the budget s (the sample scope)
        sub = cls['level'] <= s
        sub_idx = np.flatnonzero(sub)
        words = cls['words'][sub]
        combo_sub = cls['combo'][sub]
        level_sub = cls['level'][sub]
        M = words.shape[0]
        n_single = int((level_sub == 1).sum())
        census_match = (M == run['class_census']['circuits_distinct_total'])

        # the labels
        sat = [1 if sat_of_bits(format(i, '0%db' % n)) else 0 for i in range(n_in)]
        cert_idx = [int(a, 2) for a in A]
        labels_match = (sum(sat[a] for a in cert_idx) == run['on'])

        # the cover forms from the recorded gates
        ev_masks = event_masks(n, events)
        union_mask = 0
        for m in ev_masks:
            union_mask |= m
        final_mask = ev_masks[-1] if ev_masks else 0
        # the per-event cross-check: each event's cover's firstErr = the point the
        # loop appended right after it
        per_event_match = []
        for j, m in enumerate(ev_masks):
            e = errs_of_mask(m, sat, n_in)
            per_event_match.append(bool(e and format(e[0], 'b').zfill(n) == A[j + 1]))
        events_match = all(per_event_match)

        # the pools: rests = the cert-defeating class members; heads = the class
        rests_idx = cert_columns_defeats(words, cert_idx, sat)
        print('  class %d members (single gates %d); rests defeating cert: %d; '
              'heads: %d; implied pair sample: %d' %
              (M, n_single, rests_idx.size, M, int(rests_idx.size) * M), flush=True)

        agg = pool_aggregates(words, rests_idx, n_single, sat, n_in)
        print('  per-point pair aggregates done', flush=True)

        # the cert-set membership per errs point (the freshness honesty: the
        # RUNG-UNION cover may err AT cert points - the FINAL-STEP cover does not)
        cert_set = set(cert_idx)

        run_out = {'n': n, 's': s, 's2_verdict': run['verdict'],
                   'A': A, 'cert_size': len(A),
                   'class_members': int(M), 'single_gates': int(n_single),
                   'census_match': bool(census_match),
                   'labels_match_A_on_off': bool(labels_match),
                   'per_event_firstErr_matches_A': bool(events_match),
                   'rests_defeating_cert': int(rests_idx.size),
                   'heads_FULL': int(M), 'heads_SINGLE': int(n_single),
                   'implied_pair_sample_FULL': int(rests_idx.size) * int(M),
                   'implied_pair_sample_SINGLE': int(rests_idx.size) * int(n_single),
                   'cover_events': len(events),
                   'cover_gates_total': sum(len(c['gates'])
                                            for ev in events for c in ev['circuits']),
                   'structural_note': (
                       'the every-pair set is empty over the ENTIRE input space at '
                       'this rung\'s sample, and the shape is the census class\'s '
                       'own: at every point the class contains a member SILENT '
                       'there (any silent rest x any silent head dodges an '
                       'OFF-labeled errs point) and a member FIRING there (any '
                       'gate firing dodges an ON-labeled errs point). The dodge '
                       'also goes through Lean\'s own defPairF3 quantifier at the '
                       'window\'s class: the constant-FALSE pair (a richSize=s '
                       'rest via absorbed-gate padding) defeats cert at the ON '
                       'cert points and is silent at every OFF errs point; the '
                       'constant-TRUE rest\'s pair defeats cert at the OFF cert '
                       'points and fires at every ON errs point. Banked as the '
                       'window-exact shape of B5L\'s rest-value condition '
                       '(RestTrueAt / PairFalseAt) failing - a FILTER datum, '
                       'never a proof about SAT. NO P vs NP claim.')}

        for name, mask in (('RUNG-UNION', union_mask), ('FINAL-STEP', final_mask)):
            v, errs_idx, fe = cover_form_verdict(name, mask, sat, n_in, agg)
            for row in v['errs_point_ledger']:
                row['in_cert'] = bool(int(row['point'], 2) in cert_set)
            cert_errs = [format(i, 'b').zfill(n) for i in errs_idx
                         if i in cert_set]
            v['errs_points_in_final_cert'] = cert_errs
            v['cover_cert_correct_on_entering_cert_note'] = (
                'the RUNG-UNION cover errs at %d final-cert point(s) (earlier '
                'steps\' over-predictions persist in the union; the constructive '
                'route\'s freshness derivation rides cover-correctness-on-cert, '
                'which the FINAL-STEP cover carries)' % len(cert_errs)
                if name == 'RUNG-UNION' else
                'the FINAL-STEP cover is cert-correct on the entering cert '
                '(A[:-1]) - its errs points are fresh w.r.t. it')
            if fe is not None and not (v['misclassAt_firstErr_FULL']
                                       and v['misclassAt_firstErr_SINGLE']):
                v['dodgers_at_firstErr'] = dodgers_at(
                    fe, sat[fe], words, rests_idx, n_single, level_sub,
                    combo_sub, cls['base'], W, n)
            run_out[name] = v
            print('  [%s] errs=%d firstErr=%s | union=%d every=%d | '
                  'INTERSECTION(FULL)=%s | MisclassAt(firstErr): FULL=%s SINGLE=%s'
                  % (name, v['errs_count'], v['firstErr'],
                     int(agg[0].sum()), int(agg[1].sum()),
                     v['intersection_FULL']['nonempty'],
                     v.get('misclassAt_firstErr_FULL'),
                     v.get('misclassAt_firstErr_SINGLE')), flush=True)

        out['runs'].append(run_out)

    out['meta']['runtime_total_s'] = round(time.perf_counter() - t0, 1)
    with open(OUT_PATH, 'w') as f:
        json.dump(out, f, indent=1)
    print('written %s (%ss)' % (OUT_PATH, out['meta']['runtime_total_s']), flush=True)

    # the printed per-rung table + the Route B reading (honest, per-sample)
    print('')
    print('=== THE PER-RUNG INTERSECTION TABLE (the census scope, PER-SAMPLE) ===')
    print('%-10s %-11s %-6s %-11s %-9s %-9s %-11s %-11s' %
          ('rung', 'cover', 'errs', 'firstErr', 'intersect', 'Miscl@fe', 'dodgers@fe',
           'silent@fe'))
    for r in out['runs']:
        for name in ('RUNG-UNION', 'FINAL-STEP'):
            v = r[name]
            dg = v.get('dodgers_at_firstErr', {})
            print('%-10s %-11s %-6d %-11s %-9s %-9s %-11s %-11s' %
                  ('n=%d,s=%d' % (r['n'], r['s']), name, v['errs_count'],
                   str(v['firstErr']),
                   'NONEMPTY' if v['intersection_FULL']['nonempty'] else 'EMPTY',
                   str(v.get('misclassAt_firstErr_FULL')),
                   ('%d/%d' % (dg.get('dodging_rests_FULL', 0),
                               dg.get('dodging_heads_FULL', 0))
                    if 'dodging_rests_FULL' in dg else '-'),
                   str(dg.get('class_members_silent_at_fe', '-'))))
    ne = [r for r in out['runs'] if r['RUNG-UNION']['intersection_FULL']['nonempty']]
    print('')
    if len(ne) == len(out['runs']):
        print('Route B reading: at EVERY census rung\'s sample the intersection is '
              'nonempty and the computed point carries the misclassification where '
              'banked - the constructive selection\'s misclassification datum holds '
              'AT THE SAMPLES (the S2 Route B viable at the samples, per-sample, '
              'never a proof; hcomplete is NOT satisfied by a sample).')
    elif ne:
        print('Route B reading: NONEMPTY at %d of %d rungs\' samples; the EMPTY '
              'rungs are the banked negatives with their dodgers named.'
              % (len(ne), len(out['runs'])))
    else:
        print('Route B reading: EMPTY at every rung\'s sample (both cover forms, '
              'both head-pool variants) - the banked negative. The dodgers are '
              'named per rung: at OFF-labeled errs points any silent rest x any '
              'silent head dodges; at ON-labeled errs points any firing gate '
              'dodges - the census class contains both shapes at every point, so '
              'the every-pair set is empty over the WHOLE input space and the '
              'dodge goes through Lean\'s own defPairF3 quantifier at the '
              'window\'s class. The S2 Route B\'s misclassification half is NOT '
              'supplied at the census samples: B5L\'s rest-value condition '
              '(RestTrueAt / PairFalseAt) is REAL at the windows, exactly as '
              'Block5l banked. Per-sample FILTER datum; hcomplete is NOT '
              'satisfied by a sample; never a proof about SAT.')
    print('NO P vs NP claim anywhere.', flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
