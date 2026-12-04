"""INTERSECTION-CORRECT - the premature negative's fix: the intersection check
re-run at the CERT-CORRECT pair class, defeats3's ACTUAL banked form.

THE HICCUP (the tether diagnosis, run 493B): intersection_check.py read
`defeats3` as the EXISTS-form ("errs at some cert point") - but the BANKED
definition (Block5f.lean, verified against the MAIN's read) is:

    def defeats3 (cert : List (List Bool)) (c : Ac0Rich) : Prop :=
      forall a in cert, evalRich c a = satOfBits a                    -- B5F line 195

**defeats3 is the CERT-CORRECT form** (forall-equality: the circuit is correct
on ALL of cert - it "defeats" the resistance CLAIM by being a counterexample to
it).  The errs-form is `errsOn3` (B5F line 201: `exists a in cert, ...`) - a
DIFFERENT definition, banked separately as the pricing text's EXISTS-reading.
The old check enumerated the cert-DEF eating pairs (the EXISTS-misreading) - the
wrong class - and banked its negative PREMATURELY.

THE CORRECT CLASS (mirroring B5F/B5L verbatim):

    def defPairF3 (cert) (s) (g : MidRich) (rest : Ac0Rich) : Prop :=
      richSize rest = s AND defeats3 cert (pairCirc g rest)            -- B5F line 292 (Lean conjunction)
    evalRich (pairCirc g rest) a = (midEvalR g a || evalRich rest a)  -- B5F line 181, rfl
    def MisclassAtP (cert) (s) (p) : Prop :=
      forall g rest, richSize rest = s -> defPairF3 cert s g rest ->
        evalRich (pairCirc g rest) p <> satOfBits p                    -- B5L line 120

i.e. the pairs (g, rest) whose COMBINED circuit (the head gate OR the rest,
B5L.pairCirc_eval_or) is CORRECT ON ALL OF CERT.  THESE are the circuits the
old certificate doesn't resist (they err nowhere on cert - any errs must come
from p).  p is the ENTERING point: p NOT in cert, so the cert-correctness says
nothing about p - the values at p are FREE.

THE EXACT DECOMPOSITION (this instrument's vectorization - no sampling):
combined = rest OR g, so the combined circuit is correct on cert iff
  (a) at every OFF cert point a (sat a = false): rest silent at a AND g silent
      at a (the OR keeps any gate's TRUE - both gates must be silent); this
      DECOUPLES per member: each pool filters to members silent on all OFF cert
      points; and
  (b) at every ON cert point a (sat a = true): rest fires at a OR g fires at a:
      the pair's ON-cert fire-sets COVER the ON cert set (F_rest U F_g = U).
Grouping each filtered pool by its ON-cert fire-set (a subset of U, |U| <= 10 at
these rungs) and summing over compatible group pairs (S U T = U) with EXACT
integer superset-SOS arithmetic gives EVERY aggregate over the full cross
product - the pair set is never materialized but is enumerated EXACTLY at the
OR-function level.  Since every syntactic pair's OR-function is a deduped class
member with identical behavior (and every deduped member lifts to a syntactic
pair by padding), the EXISTS/forall verdicts transfer to the syntactic class
EXACTLY - quantifier-preserving in both directions.

THE CHECK (per rung of record/data/s2_sweep_results.json, the census scope):

1. THE COVER: the rung's recorded cover (the gates across its cover_events) -
   the prediction is the OR over the cover's gates' evaluations (the top-OR
   rich semantics, BridgeAc0R mirrored), the errs-set = the mismatching points
   vs satOfBits over the FULL input space (all 2^n points).  Two cover forms
   banked, exactly as in intersection_check.py: the RUNG-UNION cover (the OR
   over ALL recorded events' gates) and the FINAL-STEP cover (the last
   cover_event's own cover - cert-correct on the entering certificate, its
   firstErr = the last appended point = THE ENTERING POINT p).

2. THE CERT-CORRECT PAIRS (the CORRECT class): rests with richSize = s, heads
   g (MidRich), with the combined circuit correct on ALL of cert (defPairF3's
   second clause, the forall-equality).  TWO cert forms banked:
     ENTERING (primary) - cert = A[:-1] (the certificate the FINAL-STEP cover
       is certified against), p = A[-1] (the entering point; verified p !in
       cert - the values at p are FREE);
     FULL-A (sensitivity) - cert = the rung's full recorded A (there the
       entering point lies IN cert, so every cert-correct pair is correct AT p
       by definition - banked to show the cert choice's effect).
   TWO rest-pool variants (the richSize rest = s quantifier):
     PADDED (primary, EXACT at the OR-function level) - the deduped <=s class:
       every OR-function achievable below the budget has richSize=s syntactic
       representatives via absorbed-gate padding, and every size-s syntactic
       list's OR-function has a minimal rep of size <= s - so the OR-functions
       of {richSize = s syntactic rests} = the deduped <=s class exactly;
     STRICT - the minimal richSize=s representatives only (a fragment; banked
       for the strict no-padding reading).
   TWO head-pool variants:
     SINGLE (primary) - single gates only (richSize 1): Lean's MidRich head
       quantifier in B5L.MisclassAtP (window: support <= w = 2);
     FULL - the whole <=s class (a superset of SINGLE's pair set: FULL-nonempty
       implies SINGLE-nonempty; SINGLE-empty implies FULL-empty).

3. THE CERT-CORRECT PAIRS' ERR-POINTS: for each cert-correct pair, the combined
   circuit's value at each of the cover's errs-set points (the errs points are
   OFF-cert in the ENTERING form - the cert-correctness says nothing there;
   points IN cert are flagged and the pairs are necessarily CORRECT there).
   The pair errs at an errs point iff the combined value <> satOfBits there.
   THE INTERSECTION, both forms banked:
     the EXISTS-form: the errs points where SOME cert-correct pair errs (the
       loop's selection freedom - the constructive selection's datum);
     the forall-form: the errs points where EVERY cert-correct pair errs
       (MisclassAt's strict reading - the B5L.IntersectNonempty analogue at the
       CORRECT class).
   Plus the per-point fraction of cert-correct pairs erring, and THE
   MISCLASSAT@ENTERING-POINT datum: does EVERY cert-correct pair err at
   p = A[-1] (the FINAL-STEP cover's computed firstErr - the
   theorem-consumption reading, B5L.misclassAtP_firstErr_iff, now at the
   CORRECT class)?  Where it fails, the DODGING pairs are named at their true
   structure (group-level counts + representative members' gates).

4. THE VERDICT per rung: the EXISTS-form NONEMPTY? (the S2 Route B viable at
   the corrected class); the forall-form NONEMPTY? (MisclassAt's strict
   supply).  The fractions + the dodging pairs named.

5. RUNTIME: the cert-correctness filter is vectorized via the exact
   decomposition above (numpy column extracts + integer superset-SOS); the
   cross product is never materialized.  A FILTER cross-check per sample:
   per rung, per variant combination, a seeded random subsample of the class
   slices (300 x 300 pairs, from the UNFILTERED slices) is materialized and
   checked brute-force against the machinery (exact equality of the cert-
   correct pair count and of every per-point err count) - zero mismatches or
   exit 1.

6. THE HONESTY: this corrected class check RE-EXAMINES the premature negative:
   record/data/intersection_check.json's verdicts were computed on the errsOn3
   EXISTS-misreading (a DIFFERENT pair class) and are SUPERSEDED by this
   corrected check at the defPairF3 class - the supersession is recorded per
   rung, with the old bank's verdicts carried alongside.  Unlike the old
   per-sample verdicts, the class here is enumerated EXACTLY over the window's
   deduped census class (the completeness hypothesis hcomplete of
   B5L.misclassP_of_allErr_member IS satisfied at the window's class - at the
   OR-function level, at n = 6/8, w = 2, s <= 3 - never beyond the window:
   Lean's MisclassAt quantifies over ALL MidRich and ALL Ac0Rich, out of
   window).  A rung that fails is a banked negative.  **There is NO P = NP
   claim and NO P != NP claim of any kind here or downstream.  NO P vs NP
   claim anywhere.**

Usage: python intersection_correct.py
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
OLD_PATH = os.path.join(ROOT, 'record', 'data', 'intersection_check.json')
OUT_PATH = os.path.join(ROOT, 'record', 'data', 'intersection_correct.json')

SUBSIDE = 300        # the FILTER cross-check's subsample side (300 x 300 pairs)
RNG_SEED = 493       # the run-493B diagnosis seed


# ----------------------------------------------------------------------
# the label: satOfBits mirrored from Statement.lean (intersection_check.py's
# verbatim form)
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
# MSB-first patIdx over the wires' list order, exactly s2_sweep's build) -
# intersection_check.py's verbatim forms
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
# THE EXACT PAIR-CLASS MACHINERY (the decomposition above, integer-exact)
# ----------------------------------------------------------------------
def col_bits(words_sub, point):
    """the members' fired-bit column at a point."""
    return ((words_sub[:, point >> 6] >> np.uint64(point & 63))
            & np.uint64(1)).astype(np.int64)


def pool_pipeline(words, rows, U_idx, O_idx, pts_idx):
    """THE FILTER + GROUPING (exact, no sampling).

    candidates = the slice members SILENT at every OFF cert point (the
    decoupled half (a) of the cert-correctness - exact for BOTH pools, since
    the combined circuit is silent at an OFF point iff BOTH gates are).
    Grouped by the ON-cert fire-set (bitmask over U) - the coupling half (b).

    returns dict(rows=global rows of candidates, sub=their words, gid,
    uniq=group U-masks, gcount (G,) int64, gfire (G, |pts|) int64 firing
    counts at each analysis point), or None if the pool is empty."""
    if rows.size == 0:
        return None
    sub = words[rows]
    keep = np.ones(sub.shape[0], dtype=bool)
    for o in O_idx:
        keep &= col_bits(sub, o) == 0
    loc = np.flatnonzero(keep)
    if loc.size == 0:
        return None
    sub = sub[loc]
    Fm = np.zeros(sub.shape[0], dtype=np.int64)
    for k, u in enumerate(U_idx):
        Fm |= col_bits(sub, u) << k
    uniq, gid = np.unique(Fm, return_inverse=True)
    G = int(uniq.size)
    gcount = np.bincount(gid, minlength=G).astype(np.int64)
    gfire = np.zeros((G, len(pts_idx)), dtype=np.int64)
    for j, q in enumerate(pts_idx):
        cb = col_bits(sub, q)
        if cb.any():
            gfire[:, j] = np.bincount(gid[cb == 1], minlength=G)
    return {'rows': rows[loc], 'sub': sub, 'gid': gid, 'uniq': uniq,
            'gcount': gcount, 'gfire': gfire}


def sos_superset(vals_by_mask, u):
    """S[mask] = sum over T superset of mask (exact integer superset-SOS over
    the 2^u ON-cert-subset lattice)."""
    S = np.asarray(vals_by_mask, dtype=np.int64).copy()
    masks = np.arange(1 << u, dtype=np.int64)
    for k in range(u):
        sel = ((masks >> k) & 1) == 0
        S[sel] += S[masks[sel] | (1 << k)]
    return S


def pair_class_counts(R, H, u, sat_pts):
    """THE EXACT AGGREGATES over the cert-correct cross product (never
    materialized): with R, H the two pools' pipelines,
      N        = #{(r,g) cert-correct} = sum_S nR_S * sum_{T superset compS} nH_T
      dodge(j) = #{cert-correct pairs CORRECT at analysis point j}
    per point label L = sat[j]:
      L=0: errs iff the OR fires; dodge iff BOTH gates silent -> sR*sH
      L=1: errs iff BOTH silent;          dodge iff the OR fires
                                             -> fR*nH + nR*fH - fR*fH
    returns (N, dodge (per analysis point), None) or (None, None, reason)."""
    if R is None or H is None:
        return 0, None, 'empty-pool'
    fullm = (1 << u) - 1
    comp = fullm ^ R['uniq']                       # per rest group, the head
    Hcnt_sos = sos_superset(scatter(H['uniq'], H['gcount'], u), u)[comp]
    Hfire_sos = np.stack([sos_superset(scatter(H['uniq'], H['gfire'][:, j], u), u)[comp]
                          for j in range(H['gfire'].shape[1])], axis=1)
    N = int((R['gcount'] * Hcnt_sos).sum())
    if N == 0:
        return 0, None, 'no-cert-correct-pairs'
    Rf = R['gfire']                                # (G_R, |pts|)
    Rn = R['gcount'][:, None]
    Hn = Hcnt_sos[:, None]
    Rsil = Rn - Rf
    Hsil = Hn - Hfire_sos
    dodge_fire = (Rsil * Hsil).sum(axis=0)         # L=0 dodge (both silent)
    dodge_silent = (Rf * Hn + Rn * Hfire_sos - Rf * Hfire_sos).sum(axis=0)
    dodge = np.where(np.asarray(sat_pts) == 0, dodge_fire, dodge_silent)
    return N, dodge, None


def scatter(uniq, vals, u):
    """place the group values on the 2^u mask lattice."""
    out = np.zeros(1 << u, dtype=np.int64)
    out[uniq] = vals
    return out


# ----------------------------------------------------------------------
# the FILTER cross-check: brute force on a seeded subsample of the UNFILTERED
# slices, exact equality against the machinery
# ----------------------------------------------------------------------
def filter_check(words, rest_rows, head_rows, cert_idx, sat, pts_idx, sat_pts):
    rng = np.random.default_rng(RNG_SEED)
    rsub = np.sort(rng.choice(rest_rows, size=min(SUBSIDE, rest_rows.size),
                              replace=False))
    hsub = np.sort(rng.choice(head_rows, size=min(SUBSIDE, head_rows.size),
                              replace=False))
    # ---- brute force: materialize the 300x300 pairs ----
    rv = np.stack([col_bits(words[rsub], q) for q in cert_idx], axis=1)  # (Nr, C)
    hv = np.stack([col_bits(words[hsub], q) for q in cert_idx], axis=1)  # (Nh, C)
    comb = rv[:, None, :] | hv[None, :, :]                               # (Nr, Nh, C)
    satc = np.asarray([sat[q] for q in cert_idx])
    correct = ((comb == satc[None, None, :]).all(axis=2))
    N_bf = int(correct.sum())
    err_bf = np.zeros(len(pts_idx), dtype=np.int64)
    for j, q in enumerate(pts_idx):
        cj = col_bits(words[rsub], q)[:, None] | col_bits(words[hsub], q)[None, :]
        e = (cj != int(sat[q])) & correct
        err_bf[j] = int(e.sum())
    # ---- machinery on the SAME subsample ----
    O = [q for q in cert_idx if sat[q] == 0]
    U = [q for q in cert_idx if sat[q] == 1]
    R = pool_pipeline(words, rsub, U, O, pts_idx)
    H = pool_pipeline(words, hsub, U, O, pts_idx)
    N_m, dodge, why = pair_class_counts(R, H, len(U), sat_pts)
    if N_bf == 0 and why is not None:
        return {'subsample_side': int(min(SUBSIDE, rest_rows.size)), 'N': 0,
                'mismatch': False, 'note': 'both sides agree: 0 cert-correct pairs'}
    if N_m != N_bf:
        return {'subsample_side': int(min(SUBSIDE, rest_rows.size)), 'N_bf': N_bf,
                'N_machinery': N_m, 'mismatch': True}
    err_m = (N_m - dodge).astype(np.int64)
    mism = int((err_m != err_bf).sum())
    return {'subsample_side': int(min(SUBSIDE, rest_rows.size)), 'N': N_bf,
            'per_point_err_mismatches': mism, 'mismatch': bool(mism)}


# ----------------------------------------------------------------------
# naming the dodgers (the pairs that stay CORRECT at a point)
# ----------------------------------------------------------------------
def fmt_pt(i, n):
    return format(i, '0%db' % n)


def pick_rep(sub, gid, target, sel, rows_global, combo_all, level_all,
             base_items, W, n):
    """a representative member of group `target` satisfying `sel` (a bool mask
    over the candidates): the FIRST nonconstant member in canonical order
    (constant = the all-0 or all-1 OR-function), falling back to the first
    satisfying member."""
    idx = np.flatnonzero((gid == target) & sel)[:8192]
    if idx.size == 0:
        return None
    all_ones = (1 << (1 << n)) - 1
    fallback = None
    for k in idx:
        m = row_mask_int(sub, int(k), W)
        if m != 0 and m != all_ones:
            g = int(rows_global[int(k)])
            return {'mask_hex': format(m, 'x'),
                    'member': member_struct(combo_all[g], level_all[g], base_items)}
        if fallback is None:
            fallback = k
    g = int(rows_global[int(fallback)])
    return {'mask_hex': format(row_mask_int(sub, int(fallback), W), 'x'),
            'member': member_struct(combo_all[g], level_all[g], base_items),
            'note': 'only constant OR-functions in this group slice'}


def name_dodgers(R, H, u, pj, sat_p, pts_idx, cls, n, W):
    """the cert-correct pairs' dodge/err structure at analysis point index pj
    (pts_idx[pj]), named at the group level with representative members."""
    p = int(pts_idx[pj])
    out = {'point': fmt_pt(p, n), 'point_idx': p, 'sat': int(sat_p)}
    if R is None or H is None:
        out['note'] = 'a pool is empty - no cert-correct pairs exist at this class'
        return out
    compat = ((R['uniq'][:, None] | H['uniq'][None, :]) == ((1 << u) - 1))
    Rf = R['gfire'][:, pj].astype(np.int64)
    Hf = H['gfire'][:, pj].astype(np.int64)
    Rn, Hn = R['gcount'].astype(np.int64), H['gcount'].astype(np.int64)
    Rsil, Hsil = Rn - Rf, Hn - Hf
    # the members' own values at p (member-level, for the representatives)
    mv_R = col_bits(R['sub'], p)
    mv_H = col_bits(H['sub'], p)
    fire_union = lambda aR, aH: (aR[:, None] * Hn[None, :]
                                 + Rn[:, None] * aH[None, :]
                                 - aR[:, None] * aH[None, :])
    both_silent = lambda sR, sH: sR[:, None] * sH[None, :]
    if sat_p == 0:
        errmat, dodgemat = fire_union(Rf, Hf), both_silent(Rsil, Hsil)
        out['err_condition'] = ('OFF-labeled point: the pair errs iff its OR '
                                'fires (the rest OR the head); dodges iff BOTH '
                                'gates silent')
        sel_R_err, sel_H_err = (mv_R == 1), (mv_H == 1)   # erring rest/head fire
        sel_R_dod, sel_H_dod = (mv_R == 0), (mv_H == 0)   # dodging gates silent
    else:
        errmat, dodgemat = both_silent(Rsil, Hsil), fire_union(Rf, Hf)
        out['err_condition'] = ('ON-labeled point: the pair errs iff BOTH gates '
                                'silent (the OR keeps any gate\'s TRUE); dodges '
                                'iff the rest OR the head fires')
        sel_R_err, sel_H_err = (mv_R == 0), (mv_H == 0)   # erring gates silent
        sel_R_dod, sel_H_dod = (mv_R == 1), (mv_H == 1)   # dodging gates fire
    errmask = compat & (errmat > 0)
    dodgemask = compat & (dodgemat > 0)
    out['erring_pairs'] = int(errmat[compat].sum())
    out['dodging_pairs'] = int(dodgemat[compat].sum())
    if errmask.any():
        i, j = np.unravel_index(int(np.argmax(np.where(errmask, errmat, -1))),
                                errmat.shape)
        out['rep_erring_pair'] = {
            'group_pair_product': int(errmat[i, j]),
            'rest_rep': pick_rep(R['sub'], R['gid'], i, sel_R_err,
                                 R['rows'], cls['combo'], cls['level'],
                                 cls['base'], W, n),
            'head_rep': pick_rep(H['sub'], H['gid'], j, sel_H_err,
                                 H['rows'], cls['combo'], cls['level'],
                                 cls['base'], W, n),
            'rest_group_fireset_hex': format(int(R['uniq'][i]), 'x'),
            'head_group_fireset_hex': format(int(H['uniq'][j]), 'x'),
            'rest_group_members': int(Rn[i]), 'head_group_members': int(Hn[j])}
    if dodgemask.any():
        i, j = np.unravel_index(int(np.argmax(np.where(dodgemask, dodgemat, -1))),
                                dodgemat.shape)
        out['rep_dodging_pair'] = {
            'group_pair_product': int(dodgemat[i, j]),
            'rest_rep': pick_rep(R['sub'], R['gid'], i, sel_R_dod,
                                 R['rows'], cls['combo'], cls['level'],
                                 cls['base'], W, n),
            'head_rep': pick_rep(H['sub'], H['gid'], j, sel_H_dod,
                                 H['rows'], cls['combo'], cls['level'],
                                 cls['base'], W, n),
            'rest_group_fireset_hex': format(int(R['uniq'][i]), 'x'),
            'head_group_fireset_hex': format(int(H['uniq'][j]), 'x'),
            'rest_group_members': int(Rn[i]), 'head_group_members': int(Hn[j])}
    return out


# ----------------------------------------------------------------------
def main():
    t0 = time.perf_counter()
    with open(ROW_PATH) as f:
        rowsj = json.load(f)
    runs = rowsj['runs']
    old = None
    if os.path.exists(OLD_PATH):
        with open(OLD_PATH) as f:
            old = json.load(f)
    old_by_rung = {}
    if old:
        for r in old.get('runs', []):
            old_by_rung[(r['n'], r['s'])] = {
                cf: {'errs_count': r[cf]['errs_count'],
                     'firstErr': r[cf]['firstErr'],
                     'intersection_FULL_nonempty': r[cf]['intersection_FULL']['nonempty'],
                     'intersection_SINGLE_nonempty': r[cf]['intersection_SINGLE']['nonempty'],
                     'misclassAt_firstErr_FULL': r[cf].get('misclassAt_firstErr_FULL'),
                     'misclassAt_firstErr_SINGLE': r[cf].get('misclassAt_firstErr_SINGLE')}
                for cf in ('RUNG-UNION', 'FINAL-STEP')}

    out = {'meta': {
        'instrument': 'intersection_correct.py - the premature negative\'s fix: the '
                      'intersection check re-run at the CERT-CORRECT pair class '
                      '(defeats3\'s ACTUAL banked form, Block5f) at the s2_sweep '
                      'census rungs (n = 6/8, s = 1..3)',
        'the_hiccup': ('run 493B: intersection_check.py read defeats3 as the '
                       'EXISTS-form ("errs at some cert point"); the BANKED '
                       'definition is the forall-equality (correct on ALL of cert). '
                       'The errs-form is errsOn3 - a DIFFERENT definition. The old '
                       'check enumerated the cert-DEFeating pairs (the wrong class); '
                       'its negative is PREMATURE and is superseded by this check.'),
        'banked_definitions_lean': {
            'defeats3 (B5F.lean line 195)':
                'def defeats3 (cert : List (List Bool)) (c : Ac0Rich) : Prop := '
                '/ forall a in cert, evalRich c a = satOfBits a',
            'errsOn3 (B5F.lean line 201)':
                'def errsOn3 (cert : List (List Bool)) (c : Ac0Rich) : Prop := '
                '/ exists a in cert, evalRich c a <> satOfBits a',
            'defPairF3 (B5F.lean line 292)':
                'def defPairF3 (cert) (s) (g : MidRich) (rest : Ac0Rich) : Prop := '
                '/ richSize rest = s /\\ defeats3 cert (pairCirc g rest)',
            'pairCirc (B5F.lean line 176/181)':
                'pairCirc g rest = Ac0Rich.mk (g :: rest.gates); '
                'evalRich (pairCirc g rest) a = (midEvalR g a || evalRich rest a) (rfl)',
            'MisclassAtP (B5L.lean line 120)':
                'def MisclassAtP (cert) (s) (p) : Prop := forall (g : MidRich) '
                '(rest : Ac0Rich), richSize rest = s -> defPairF3 cert s g rest -> '
                'evalRich (pairCirc g rest) p <> satOfBits p'},
        'corrected_class': ('the pairs (g, rest) with richSize rest = s and the '
                            'COMBINED circuit (the head gate OR the rest, '
                            'B5L.pairCirc_eval_or) CORRECT ON ALL OF CERT - the '
                            'circuits the old certificate doesn\'t resist (they err '
                            'nowhere on cert; the errs must come from p). THE '
                            'CORRECT INTERSECTION QUESTION: the cert-correct pairs\' '
                            'err-points at the entering point p (p NOT in cert - the '
                            'values at p are FREE). Exact decomposition: both gates '
                            'silent at every OFF cert point (decoupled per member) '
                            'AND the pair\'s ON-cert fire-sets cover the ON cert set '
                            '(F_rest U F_g = U) - grouped by fire-set, summed over '
                            'compatible group pairs by EXACT integer superset-SOS.'),
        'cert_forms': ('ENTERING (primary): cert = A[:-1] (the certificate the '
                       'FINAL-STEP cover is certified against), p = A[-1] (the '
                       'entering point; verified p not in cert); FULL-A '
                       '(sensitivity): cert = the full recorded A (there p IN cert, '
                       'so every cert-correct pair is correct AT p by definition - '
                       'banked to show the cert choice\'s effect)'),
        'variants': ('rest pools: PADDED (primary, EXACT at the OR-function level '
                     'via the absorbed-gate padding closure: the OR-functions of '
                     'richSize=s syntactic rests = the deduped <=s class) and '
                     'STRICT (minimal richSize=s reps only, a fragment); head '
                     'pools: SINGLE (primary, Lean\'s MidRich head quantifier, '
                     'support <= w = 2 in-window) and FULL (the whole <=s class, a '
                     'superset: FULL-nonempty implies SINGLE-nonempty, SINGLE-empty '
                     'implies FULL-empty)'),
        'exactness': ('EXACT enumeration over the window\'s deduped census class at '
                      'the OR-function level - NO sampling in the verdicts (the '
                      'sampling the task anticipated is unnecessary: the '
                      'fire-set decomposition collapses the cross product without '
                      'approximation). The EXISTS/forall verdicts transfer to the '
                      'syntactic class exactly (a syntactic pair and its '
                      'OR-function behave identically; every deduped member lifts '
                      'to a syntactic pair by padding). hcomplete '
                      '(B5L.misclassP_of_allErr_member\'s completeness hypothesis) '
                      'IS satisfied at the window\'s class - unlike the old '
                      'per-sample verdicts. Out of window: Lean\'s MisclassAt '
                      'quantifies over ALL MidRich and ALL Ac0Rich (any support, '
                      'any size), larger n, asymptotics.'),
        'filter_check': ('per rung, per variant combination, TWO cross-checks: '
                         '(1) a seeded random subsample (300 x 300 pairs, seed %d) '
                         'of the UNFILTERED class slices, materialized and checked '
                         'brute-force against the machinery; (2) BLOCK checks - '
                         'when the class is nonempty, the top compatible '
                         '(rest-group, head-group) pairs that carry the machinery\'s '
                         'positive counts are materialized (their member rows) and '
                         'checked brute-force against the machinery on the same '
                         'rows (every pair within a compatible block is cert-correct '
                         'by the grouping, so the block count and every per-point '
                         'err count must match exactly) - zero mismatches or exit 1. '
                         'The random subsample alone is WEAK at the sparse rungs '
                         '(a 0 = 0 agreement); the block checks carry the '
                         'validation there' % RNG_SEED),
        'supersession': ('record/data/intersection_check.json\'s negative was '
                         'computed on the errsOn3 EXISTS-misreading - a DIFFERENT '
                         'pair class - and is SUPERSEDED by this corrected check at '
                         'the defPairF3 class; the old verdicts are carried '
                         'per-rung below as the comparison record'),
        'honesty': ('FILTER instrument at the census scope; exact ONLY at this tiny '
                    'window (n = 6/8, w = 2, s <= 3, the class enumerated and '
                    'deduped by OR-function). A rung that fails is a banked '
                    'negative. Vacuity rule: if NO cert-correct pair exists at a '
                    'class (N = 0), the forall-form is vacuously true in Lean\'s '
                    'empty quantification and is banked as VACUOUS, NOT a '
                    'misclassification datum; the EXISTS-form is empty trivially. '
                    'NO P vs NP claim anywhere.'),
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
        lv = cls['level']
        slice_rows = np.flatnonzero(lv <= s)
        rest_pools = {'PADDED': slice_rows, 'STRICT': np.flatnonzero(lv == s)}
        head_pools = {'FULL': slice_rows, 'SINGLE': np.flatnonzero(lv == 1)}

        sat = [1 if sat_of_bits(format(i, '0%db' % n)) else 0 for i in range(n_in)]
        cert_full = [int(a, 2) for a in A]
        labels_match = (sum(sat[a] for a in cert_full) == run['on'])

        ev_masks = event_masks(n, events)
        union_mask = 0
        for m in ev_masks:
            union_mask |= m
        final_mask = ev_masks[-1] if ev_masks else 0
        per_event_match = []
        for j, m in enumerate(ev_masks):
            e = errs_of_mask(m, sat, n_in)
            per_event_match.append(bool(e and fmt_pt(e[0], n) == A[j + 1]))

        fe_union = errs_of_mask(union_mask, sat, n_in)[0]
        fe_final = errs_of_mask(final_mask, sat, n_in)[0]
        p_enter = int(A[-1], 2)
        union_errs = errs_of_mask(union_mask, sat, n_in)
        final_errs = errs_of_mask(final_mask, sat, n_in)

        cert_forms = {
            'ENTERING': {'cert': cert_full[:-1], 'p_enter': p_enter,
                         'p_not_in_cert': p_enter not in cert_full[:-1]},
            'FULL-A': {'cert': cert_full, 'p_enter': p_enter,
                       'p_not_in_cert': p_enter not in cert_full},
        }

        run_out = {'n': n, 's': s, 's2_verdict': run['verdict'], 'A': A,
                   'labels_match_A_on_off': bool(labels_match),
                   'per_event_firstErr_matches_A': bool(all(per_event_match)),
                   'entering_point': fmt_pt(p_enter, n),
                   'entering_point_sat': int(sat[p_enter]),
                   'covers': {
                       'RUNG-UNION': {'errs_count': len(union_errs),
                                      'firstErr': fmt_pt(fe_union, n)},
                       'FINAL-STEP': {'errs_count': len(final_errs),
                                      'firstErr': fmt_pt(fe_final, n),
                                      'firstErr_is_entering_point':
                                      bool(fe_final == p_enter)}},
                   'premature_check_superseded': {
                       'source': 'record/data/intersection_check.json',
                       'verdicts': old_by_rung.get((n, s)),
                       'note': ('computed on the errsOn3 EXISTS-misreading (a '
                                'DIFFERENT pair class: rests ERRING at some cert '
                                'point) - the wrong class; superseded by this '
                                'corrected check at the defPairF3 class')},
                   'variants': {}}

        for cf_name, cf in cert_forms.items():
            cert_idx = cf['cert']
            O = [q for q in cert_idx if sat[q] == 0]
            U = [q for q in cert_idx if sat[q] == 1]
            u = len(U)
            pts = sorted(set(union_errs) | set(final_errs) | {p_enter}
                         | {fe_union, fe_final})
            sat_pts = [sat[q] for q in pts]
            pts_pos = {q: j for j, q in enumerate(pts)}
            cert_set = set(cert_idx)
            out_cf = {'cert_size': len(cert_idx),
                      'on_cert': u, 'off_cert': len(O),
                      'p_enter_in_cert': p_enter in cert_set,
                      'pools': {}}
            fc_all = []
            for rv_name, rrows in rest_pools.items():
                for hv_name, hrows in head_pools.items():
                    key = '%s_x_%s' % (rv_name, hv_name)
                    t_v = time.perf_counter()
                    R = pool_pipeline(cls['words'], rrows, U, O, pts)
                    H = pool_pipeline(cls['words'], hrows, U, O, pts)
                    N, dodge, why = pair_class_counts(R, H, u, sat_pts)
                    fc = filter_check(cls['words'], rrows, hrows, cert_idx, sat,
                                      pts, sat_pts)
                    fc_all.append({key: fc})
                    if fc.get('mismatch'):
                        print('  FILTER CHECK MISMATCH at %s (%s): %s'
                              % (key, cf_name, fc), flush=True)
                        sys.exit(1)
                    v = {'N_cert_correct_pairs': int(N) if N is not None else 0,
                         'class_empty': bool(N == 0),
                         'filter_check': fc,
                         'elapsed_s': round(time.perf_counter() - t_v, 1)}
                    # the BLOCK checks: materialize the top compatible
                    # (rest-group, head-group) pairs and verify brute-force
                    if N and N > 0:
                        bchecks = []
                        prod = (R['gcount'][:, None] * H['gcount'][None, :])
                        cq = np.where(((R['uniq'][:, None] | H['uniq'][None, :])
                                       == ((1 << u) - 1)) & (prod > 0), prod, 0)
                        flat = cq.ravel()
                        GH = int(H['gcount'].size)
                        taken = 0
                        for f in np.argsort(flat)[::-1]:
                            if taken >= 6:
                                break
                            if int(flat[f]) == 0:
                                break
                            i, j = divmod(int(f), GH)
                            ridx = np.flatnonzero(R['gid'] == i)
                            hidx = np.flatnonzero(H['gid'] == j)
                            bc = filter_check(cls['words'], R['rows'][ridx],
                                              H['rows'][hidx], cert_idx, sat,
                                              pts, sat_pts)
                            if bc.get('mismatch'):
                                print('  BLOCK CHECK MISMATCH at %s (%s): %s'
                                      % (key, cf_name, bc), flush=True)
                                sys.exit(1)
                            bc['block'] = {
                                'rest_group': int(i), 'head_group': int(j),
                                'pairs_in_block': int(flat[f]),
                                'rest_group_members': int(R['gcount'][i]),
                                'head_group_members': int(H['gcount'][j])}
                            bchecks.append(bc)
                            taken += 1
                        v['block_checks'] = bchecks
                    if N == 0:
                        v['why'] = why
                        v['verdict'] = ('VACUOUS (no cert-correct pair exists at '
                                        'this class: the forall-form is vacuously '
                                        'true in the empty quantification - NOT a '
                                        'datum; the EXISTS-form is empty trivially)')
                        out_cf['pools'][key] = v
                        continue
                    errc = N - dodge                     # (|pts|,) int64
                    # the consistency datum: at cert points every cert-correct
                    # pair is correct there (dodge = N)
                    cons = [bool(dodge[pts_pos[q]] == N) for q in pts if q in cert_set]
                    v['cert_point_consistency_all_dodge'] = bool(all(cons))
                    covers_out = {}
                    for cover_name, errs_set in (('RUNG-UNION', union_errs),
                                                 ('FINAL-STEP', final_errs)):
                        e_pos = [pts_pos[q] for q in errs_set]
                        some_e = [q for q, jj in zip(errs_set, e_pos) if errc[jj] > 0]
                        every_e = [q for q, jj in zip(errs_set, e_pos)
                                   if dodge[jj] == 0]
                        pj = pts_pos[p_enter]
                        entry = {
                            'exists_form': {
                                'nonempty': bool(some_e),
                                'count': len(some_e),
                                'fraction_of_errs_points':
                                round(len(some_e) / len(errs_set), 4),
                                'points': [fmt_pt(q, n) for q in some_e[:64]]},
                            'forall_form': {
                                'nonempty': bool(every_e),
                                'count': len(every_e),
                                'fraction_of_errs_points':
                                round(len(every_e) / len(errs_set), 4),
                                'points': [fmt_pt(q, n) for q in every_e[:64]]},
                            'misclassAt_entering_point': {
                                'point': fmt_pt(p_enter, n),
                                'p_is_this_covers_firstErr':
                                bool(errs_set and errs_set[0] == p_enter),
                                'every_cert_correct_pair_errs':
                                bool(dodge[pj] == 0),
                                'erring_pairs': int(errc[pj]),
                                'dodging_pairs': int(dodge[pj]),
                                'err_fraction':
                                round(float(errc[pj]) / N, 6),
                                'verdict':
                                ('SUPPLIED (every cert-correct pair errs at the '
                                 'entering point - MisclassAt\'s strict reading '
                                 'holds at the corrected class)' if dodge[pj] == 0
                                 else 'NOT SUPPLIED (dodging cert-correct pairs '
                                      'exist - named below)')},
                            'errs_point_ledger': [
                                {'point': fmt_pt(q, n), 'point_idx': q,
                                 'sat': int(sat[q]),
                                 'in_cert': bool(q in cert_set),
                                 'erring_pairs': int(errc[pts_pos[q]]),
                                 'dodging_pairs': int(dodge[pts_pos[q]]),
                                 'err_fraction':
                                 round(float(errc[pts_pos[q]]) / N, 6),
                                 'some_pair_errs': bool(errc[pts_pos[q]] > 0),
                                 'every_pair_errs': bool(dodge[pts_pos[q]] == 0)}
                                for q in errs_set]}
                        if dodge[pj] != 0:
                            entry['dodgers_at_entering_point'] = name_dodgers(
                                R, H, u, pj, sat[p_enter], pts, cls, n, W)
                        if errc[pj] > 0 and dodge[pj] != 0:
                            entry['erring_pair_example_at_entering_point'] = (
                                name_dodgers(R, H, u, pj, sat[p_enter], pts,
                                             cls, n, W).get('rep_erring_pair'))
                        covers_out[cover_name] = entry
                    v['covers'] = covers_out
                    out_cf['pools'][key] = v
                    print('  [%s | %s] N=%d | exists@FU=%d forall@FU=%d | '
                          'exists@FS=%d forall@FS=%d | MisclAt@enter=%s | '
                          'filter_check ok (%.1fs)'
                          % (cf_name, key, N,
                             covers_out['RUNG-UNION']['exists_form']['count'],
                             covers_out['RUNG-UNION']['forall_form']['count'],
                             covers_out['FINAL-STEP']['exists_form']['count'],
                             covers_out['FINAL-STEP']['forall_form']['count'],
                             covers_out['FINAL-STEP']['misclassAt_entering_point']
                             ['every_cert_correct_pair_errs'],
                             v['elapsed_s']), flush=True)
            out_cf['filter_checks_all_variants'] = fc_all
            run_out['variants'][cf_name] = out_cf

        out['runs'].append(run_out)

    out['meta']['runtime_total_s'] = round(time.perf_counter() - t0, 1)
    with open(OUT_PATH, 'w') as f:
        json.dump(out, f, indent=1)
    print('written %s (%ss)' % (OUT_PATH, out['meta']['runtime_total_s']),
          flush=True)

    # ---- the printed per-rung table + the corrected-class Route B reading ----
    print('')
    print('=== THE PER-RUNG INTERSECTION TABLE AT THE CORRECTED CLASS '
          '(cert-correct pairs; ENTERING cert; exact at the window\'s class) ===')
    print('%-9s %-11s %-10s %-9s %-9s %-9s %-9s %-11s' %
          ('rung', 'cover', 'variant', 'N', 'exists', 'forall', 'MisclAt@p',
           'dodge@p'))
    for r in out['runs']:
        cf = r['variants']['ENTERING']
        for cover in ('RUNG-UNION', 'FINAL-STEP'):
            for key in ('PADDED_x_SINGLE', 'STRICT_x_SINGLE', 'PADDED_x_FULL',
                        'STRICT_x_FULL'):
                v = cf['pools'][key]
                if v['class_empty']:
                    print('%-9s %-11s %-10s %-9s %-9s %-9s %-9s %-11s' %
                          ('n=%d,s=%d' % (r['n'], r['s']), cover, key,
                          'EMPTY', '-', '-', 'VACUOUS', '-'))
                    continue
                e = v['covers'][cover]
                print('%-9s %-11s %-10s %-9d %-9d %-9d %-9s %-11d' %
                      ('n=%d,s=%d' % (r['n'], r['s']), cover, key,
                       v['N_cert_correct_pairs'],
                       e['exists_form']['count'], e['forall_form']['count'],
                       str(e['misclassAt_entering_point']
                           ['every_cert_correct_pair_errs']),
                       e['misclassAt_entering_point']['dodging_pairs']))

    # ---- the comparison with the premature negative + the Route B reading ----
    print('')
    print('=== THE PREMATURE-NEGATIVE COMPARISON ===')
    print('old bank (intersection_check.json): the pair class was the '
          'cert-DEFeating one (the errsOn3 EXISTS-misreading) - the WRONG class;')
    print('its verdict was EMPTY at all 6 rungs x both covers x both head '
          'variants (MisclassAt@firstErr FALSE everywhere) - banked PREMATURELY.')
    ne_exists, ne_forall, empties = [], [], []
    for r in out['runs']:
        cf = r['variants']['ENTERING']
        key = 'PADDED_x_SINGLE'
        if cf['pools'][key]['class_empty']:
            empties.append('n=%d,s=%d' % (r['n'], r['s']))
            continue
        v = cf['pools'][key]['covers']['FINAL-STEP']
        if v['exists_form']['nonempty']:
            ne_exists.append('n=%d,s=%d' % (r['n'], r['s']))
        if v['forall_form']['nonempty']:
            ne_forall.append('n=%d,s=%d' % (r['n'], r['s']))
    print('corrected class (PADDED x SINGLE, FINAL-STEP cover, ENTERING cert):')
    print('  EXISTS-form (the loop\'s selection freedom) NONEMPTY at: %s'
          % (ne_exists or 'NO rung'))
    print('  FORALL-form (MisclassAt\'s strict supply) NONEMPTY at: %s'
          % (ne_forall or 'NO rung'))
    if empties:
        print('  classes with ZERO cert-correct pairs (forall vacuous): %s' % empties)
    held = []
    for r in out['runs']:
        cf = r['variants']['ENTERING']
        ps = cf['pools']['PADDED_x_SINGLE']
        if not ps['class_empty']:
            held.append((r['n'], r['s'],
                         ps['covers']['FINAL-STEP']['misclassAt_entering_point']
                         ['every_cert_correct_pair_errs']))
    print('  MisclassAt@entering-point (FINAL-STEP cover, PADDED x SINGLE): %s'
          % ['n=%d,s=%d:%s' % (a, b, c) for a, b, c in held])
    print('')
    print('Route B reading at the corrected class (per-sample window datum,')
    print('exact over the window\'s deduped class - hcomplete satisfied AT the')
    print('window\'s class, never a proof about SAT): the EXISTS-form is the')
    print('loop\'s selection datum (an errs point where SOME cert-correct pair')
    print('errs - the constructive selection\'s misclassification half viable at')
    print('the rung), the FORALL-form is MisclassAt\'s strict supply (EVERY')
    print('cert-correct pair errs - the one-point obligation). The premature')
    print('negative does NOT carry over as a verdict about the defPairF3 class:')
    print('it was about a different class (the erring-rest sample of the')
    print('errsOn3 misreading) and is superseded by this corrected check.')
    print('NO P vs NP claim anywhere.', flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
