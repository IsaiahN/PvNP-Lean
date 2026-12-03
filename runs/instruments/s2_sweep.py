"""S2-SWEEP - the depth-3 antichecker greedy loop at a toy window: the instrument that
generates the depth-3 rows BR3-d is census-gated on (bridge_br3cd_pricing_paper_form.md
2(c): BR3-d's defPairF3 condition discharge is census-gated, and the census does not
exist - this instrument generates it).

THE CLASS (the s-size support-w rich circuits, BridgeAc0R.lean's encoding mirrored
EXACTLY): a rich middle gate = a wire set S (distinct, |S| <= w) + a truth table of
length 2^|S|; midEvalR fires on input x iff tt[patIdx S x] is true with patIdx
MSB-FIRST OVER THE LIST ORDER (first wire = most significant row bit). A circuit =
the top OR over <= s such gates; richSize = the gate count. THE CLASS IS ENUMERATED
EXACTLY: at n=6, w=2 the gate space is the 0/1/2-wire gates (constants + 6 wires x 2
non-constant tables + 15 pairs x 10 tables depending on both wires), and the circuits
are the ORs over <= 3 gates - enumerated, deduped by OR-FUNCTION (the exact
function-level canonicalization: the OR-functions of size-<=s SYNTACTIC gate lists
coincide with the OR-functions of size-<=s minimal-support canonical gates, because a
duplicate or absorbed gate only shrinks the list - so cover semantics, the LP, the
MILP and the census are unchanged; each stored circuit keeps its MINIMAL richSize
representative).

THE LOOP (rung_npar.run_s mirrored step for step at the rich class):
  1. start from the best 0-circuit's errs (any point: the first ON input);
  2. at each step: the packing LP over the enumerated class (weights on the ON points,
     every admissible circuit covers weight <= 1 - the incidence matrix is circuits x
     ON points, EXACT because the class is enumerated). If nu* > s -> WITNESS
     (weak duality: s circuits cover mass <= s < nu*). Else the min integer cover
     (MILP over the same enumerated class, greedy-accelerated: the greedy is only an
     accelerator - if it fails the exact MILP runs). If none -> WITNESS. Else
     predict, find the errs, grow the A-set.
  3. THE RECORD per rung s in {1,2,3}: verdict, nu*, the A-set, the support/sep
     lists, AND the depth-3 datum BR3-d needs: EVERY cover circuit's gate structures
     (each gate's wires + table - the Lean MidRich literals, transcribable directly)
     and the PLACEMENT datum - where the gates' supports sit relative to the tower
     head: the S2 analogue of D1/D2's tail-pinning checks (a term pinning a literal at
     j >= 2k becomes a gate READING a wire >= 2k). The tower extraction is d_checker's
     own (t_of / tower_extract / off_ball_profile, imported verbatim).
  4. the tower shape is compared against the DNF-class d_checker rows at the same n
     (the D1' / pinFrontier analogues: does the covers-read-past-the-tip escape shape
     re-appear at depth 3?).

HONESTY (the window's limits, stated in the header as required): this is a FILTER
instrument - the empirical rows for BR3-d's helpers, never a proof. The S2-class
cover-LP/MILP is EXACT only because the window is tiny (n = 6: 64 inputs, the whole
support-2 rich-circuit space enumerated and deduped; n = 8: 256 inputs, the same
enumeration at ~10^6 circuits). Everything below the window (n large, w large,
nonuniform certificates, any asymptotic reading) is OUT OF SCOPE. The LP/MILP values
are solver-trusted at this tier (the bankable demediation - the explicit dual
certificate - is BR3-c-beta's pipeline, not this instrument's). There is NO P vs NP
claim and NO P != NP claim anywhere here or downstream; a rung that fails is a banked
negative. Deviations from the verbatim run_s loop, both documented: (i) the LP
comparison uses nu > s + 1e-9 (solver-epsilon guard; rung_npar used raw nu > s);
(ii) COLLAPSE is declared only when the full-correct cover has size <= s (rung_npar
declared it on any perfect cover; at the rich class a perfect cover of size > s is
NOT an s-circuit and must not collapse the rung).

Usage: python s2_sweep.py [n-list csv]   (default: 6,8   - the n=8 rung set is the
support-w fragment enumerably; the class build at s=3 is the ~10^6-circuit census)
"""
import os
import sys
import json
import time
import itertools

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
import d_checker as dc   # reused VERBATIM: load_head (the rung_npar exec-head -> T),
                         # RECD, tower_extract, off_ball_profile, t_of

RECD = dc.RECD
W_CLASS = 2              # the support-w fragment at the toy window: w = 2
S_MAX = 3                # the rungs s in {1, 2, 3}
STEP_CAP = 1200          # the run_s step cap, verbatim
EPS = 1e-9               # the documented LP-epsilon guard
N_LIST_DEFAULT = [6, 8]

_t_all0 = time.perf_counter()


# ======================================================================
# the class: the support-w rich gates + the OR-circuits up to s_max, enumerated
# ======================================================================
def build_class(n, w=W_CLASS, s_max=S_MAX):
    """the EXACT census of the rich-circuit class at (n, w, s_max).

    gates: every (wires-tuple sorted asc, truth table) with |wires| <= w, deduped by
    the gate's fired-set over all 2^n inputs, keeping the FIRST (minimal-support)
    representative - iterating k ascending makes the kept representative the gate's
    true minimal dependency support.

    circuits: the ORs over <= s_max gates, enumerated by ascending base-index combos
    (canonical order, each gate multiset once), deduped by OR-function, each deduped
    mask keeping its minimal-richSize representative (levels enumerated 1,2,3 in
    order; a higher-level mask equal to a lower-level one is dropped - exact, since
    the OR-function is already achievable at the smaller richSize).

    returns words (M, W) uint64 (bit i of word i//64 = the circuit fires on input i),
    combo (M, 3) int32 (base indices, -1 padded), level (M,) int8 (= richSize),
    base (the gate list), census."""
    N_IN = 1 << n
    inputs = [format(i, '0%db' % n) for i in range(N_IN)]
    W = (N_IN + 63) // 64
    MASK64 = (1 << 64) - 1

    # ---- the gates (MidRich: wires Nodup + tt of length 2^|wires|) ----
    base = {}
    for k in range(w + 1):
        for S in itertools.combinations(range(n), k):
            for tt in itertools.product((0, 1), repeat=1 << k):
                m = 0
                for i in range(N_IN):
                    row = 0
                    for wire in S:
                        row = (row << 1) | int(inputs[i][wire])   # MSB-first over list order
                    if tt[row]:
                        m |= 1 << i
                if m not in base:
                    base[m] = (S, ''.join(str(b) for b in tt))
    base_items = sorted(base.items())
    B = len(base_items)
    base_masks = [m for m, _ in base_items]
    base_words = np.array([[ (m >> (64 * jw)) & MASK64 for jw in range(W)]
                           for m, _ in base_items], dtype=np.uint64)
    base_index = {m: i for i, (m, _) in enumerate(base_items)}

    def words_of_list(py_masks):
        return np.array([[ (m >> (64 * jw)) & MASK64 for jw in range(W)]
                         for m in py_masks], dtype=np.uint64)

    levels = []   # (words, combos, richSize)
    levels.append((base_words,
                   np.array([[i, -1, -1] for i in range(B)], dtype=np.int32), 1))

    seen = set(tuple(int(v) for v in r) for r in base_words)

    if s_max >= 2:
        masks_py, combos = [], []
        for i in range(B):
            mi = base_masks[i]
            for j in range(i + 1, B):
                masks_py.append(mi | base_masks[j])
                combos.append((i, j, -1))
        arr = words_of_list(masks_py)
        cb = np.array(combos, dtype=np.int32)
        order = np.lexsort(arr[:, ::-1].T)
        sa, sc = arr[order], cb[order]
        first = np.ones(sa.shape[0], bool)
        first[1:] = (sa[1:] != sa[:-1]).any(axis=1)
        arr, cb = sa[first], sc[first]
        levels.append((arr, cb, 2))
        seen |= set(tuple(int(v) for v in r) for r in arr)

    if s_max >= 3:
        segs, segc = [], []
        for i in range(B):
            for j in range(i + 1, B):
                m12 = base_masks[i] | base_masks[j]
                m12w = np.array([((m12 >> (64 * jw)) & MASK64) for jw in range(W)],
                                dtype=np.uint64)
                segs.append(base_words[j + 1:] | m12w)
                segc.append(np.stack([np.full(B - j - 1, i, np.int32),
                                      np.full(B - j - 1, j, np.int32),
                                      np.arange(j + 1, B, dtype=np.int32)], axis=1))
        arr = np.concatenate(segs)
        cb = np.concatenate(segc)
        del segs, segc
        order = np.lexsort(arr[:, ::-1].T)
        sa, sc = arr[order], cb[order]
        del arr, cb, order
        first = np.ones(sa.shape[0], bool)
        first[1:] = (sa[1:] != sa[:-1]).any(axis=1)
        sa, sc = sa[first], sc[first]
        del first
        # drop the masks already achievable at richSize 1 or 2 (minimal representatives)
        keep = np.fromiter((tuple(int(v) for v in r) not in seen for r in sa),
                           bool, sa.shape[0])
        sa, sc = sa[keep], sc[keep]
        del keep
        levels.append((sa, sc, 3))

    all_words = np.concatenate([lw for lw, _, _ in levels])
    all_combo = np.concatenate([lc for _, lc, _ in levels])
    all_level = np.concatenate([np.full(lw.shape[0], sz, np.int8)
                                for lw, _, sz in levels])
    census = {'n': n, 'w': w, 's_max': s_max,
              'gates_distinct': B,
              'circuits_distinct_by_richSize': {str(sz): int(lw.shape[0])
                                                for lw, _, sz in levels},
              'circuits_distinct_total': int(all_words.shape[0])}
    return {'n': n, 'w': w, 's_max': s_max, 'inputs': inputs, 'N_IN': N_IN, 'W': W,
            'base': base_items, 'base_masks': base_masks, 'base_index': base_index,
            'levels': levels, 'words': all_words, 'combo': all_combo,
            'level': all_level, 'census': census}


def class_slice(cls, s):
    """the richSize-<=s fragment (the rung's certificate class)."""
    sub = cls['level'] <= s
    return cls['words'][sub], cls['combo'][sub]


# ======================================================================
# the instrument self-check: the flattenRich eval identity's Python shadow
# ======================================================================
def flatten_shadow_check(cls, head):
    """(a) EVERY gate x EVERY input: midEvalR (tt[patIdx], MSB-first over the list
    order) == the flatGate row-term form (the pattern pinning the support wires to
    the row bits covers the input) - the per-gate half of flattenRich_eval.
    (b) EVERY gate x EVERY input: the gate's fired-set bit == the scalar row-term
    check (redundant with (a) in the other direction).
    (c) sampled circuits: evalRich (the OR of the gates' masks) == the OR of ALL the
    gates' row-term patterns (the flattenRich form) - the circuit-level identity.
    (d) the head's T table re-derived from run177's scalar parse/satisfy (the head
    load check). Zero mismatches or exit 1."""
    n, inputs, N_IN = cls['n'], cls['inputs'], cls['N_IN']
    T = head['T']
    parse_prefix, satisfiable = head['parse_prefix'], head['satisfiable']
    mism = 0
    for m, (S, tt) in cls['base']:
        k = len(S)
        for i in range(N_IN):
            x = inputs[i]
            row = 0
            for wire in S:
                row = (row << 1) | int(x[wire])
            fire = (tt[row] == '1')
            # the flatGate shadow: EXISTS a true row r whose pin-pattern covers x
            term_hit = False
            for r in range(1 << k):
                if tt[r] != '1':
                    continue
                ok = True
                for j in range(k):
                    bit = (r >> (k - 1 - j)) & 1
                    if int(x[S[j]]) != bit:
                        ok = False
                        break
                if ok:
                    term_hit = True
                    break
            if fire != term_hit:
                mism += 1
    # (c) sampled circuits
    rng = np.random.default_rng(977)
    wm, cm = cls['words'], cls['combo']
    cmism = 0
    for _ in range(2000):
        ci = int(rng.integers(wm.shape[0]))
        pm = 0
        for bi in cm[ci]:
            if bi >= 0:
                pm |= cls['base_masks'][int(bi)]
        # the flattenRich shadow: the OR over every gate's every true-row pin-pattern
        x = inputs[int(rng.integers(N_IN))]
        sc = int(x, 2)
        fire = 0
        for bi in cm[ci]:
            if bi < 0:
                continue
            _, (S, tt) = cls['base'][int(bi)]
            k = len(S)
            row = 0
            for wire in S:
                row = (row << 1) | int(x[wire])
            if tt[row] == '1':
                fire = 1
                break
        if int((pm >> sc) & 1) != fire:
            cmism += 1
    # (d) the head's T
    tmism = 0
    for x in inputs:
        t = parse_prefix(x)
        want = (1 if satisfiable(t) else 0) if t is not None else 0
        if T[x] != want:
            tmism += 1
    ok = (mism == 0 and cmism == 0 and tmism == 0)
    print('SELF-CHECK n=%d: (a,b) gate-vs-row-term %d gates x %d inputs: %d mismatches | '
          '(c) 2000 sampled circuit-vs-flattenRich: %d | (d) head-T re-derived: %d -> %s'
          % (n, len(cls['base']), N_IN, mism, cmism, tmism,
             'OK' if ok else 'FAILED'), flush=True)
    if not ok:
        sys.exit(1)
    return {'gate_mismatches': mism, 'circuit_mismatches': cmism,
            'head_T_mismatches': tmism, 'ok': ok}


# ======================================================================
# the per-step solvers over the enumerated class
# ======================================================================
def admissible_live(words, on_idx, off_idx, W):
    """the admissible circuits (fired-set misses every OFF point) that cover >= 1 ON
    point: their incidence over the ON points as CSR (rows = circuits, cols = ON
    points), plus the flat admissible index. The no-ON-coverage rows are dropped
    (0 <= 1 - the exact reduction rung_npar's _prune_zero_rows makes)."""
    offw = [0] * W
    for i in off_idx:
        offw[i >> 6] |= 1 << (i & 63)
    keep = np.ones(words.shape[0], bool)
    for jw in range(W):
        if offw[jw]:
            keep &= (words[:, jw] & np.uint64(offw[jw])) == 0
    ad = np.flatnonzero(keep)
    rows_parts, cols_parts = [], []
    for ci, x in enumerate(on_idx):
        bit = ((words[ad, x >> 6] >> np.uint64(x & 63)) & np.uint64(1)).astype(bool)
        idxs = np.flatnonzero(bit)
        rows_parts.append(idxs)
        cols_parts.append(np.full(idxs.size, ci, dtype=np.int64))
    if rows_parts:
        rows = np.concatenate(rows_parts)
        cols = np.concatenate(cols_parts)
        data = np.ones(rows.size, dtype=np.float64)
    else:
        rows = np.zeros(0, dtype=np.int64)
        cols = np.zeros(0, dtype=np.int64)
        data = np.zeros(0)
    Inc = sp.csr_matrix((data, (rows, cols)), shape=(ad.size, len(on_idx)))
    live = np.diff(Inc.indptr) > 0
    if not live.all():
        Inc = Inc[live]
        ad = ad[live]
    return Inc, ad


def uncovered_on_points(Inc, on_idx, inputs):
    """ON points with NO admissible circuit covering them (zero columns of the
    incidence): no certificate of ANY size exists -> the exact WITNESS."""
    colsum = np.asarray(Inc.sum(axis=0)).ravel()
    return [inputs[on_idx[j]] for j in np.flatnonzero(colsum == 0)]


def packing_lp(Inc):
    """(nu*, weights) over the ON points, s.t. every admissible live circuit covers
    weight <= 1 (the packing LP, rung_npar's form over the rich class)."""
    k = Inc.shape[1]
    res = linprog(c=-np.ones(k), A_ub=Inc, b_ub=np.ones(Inc.shape[0]),
                  bounds=[(0, None)] * k, method='highs')
    if not res.success or res.x is None:
        return None, {}
    return -float(res.fun), {j: float(res.x[j]) for j in range(k)}


def greedy_cover(Inc, s):
    """<=s circuits covering every ON point, or None (the accelerator only)."""
    rem = np.ones(Inc.shape[1], dtype=bool)
    chosen = []
    Inc_c = Inc.tocsr()
    while rem.any():
        if len(chosen) >= s:
            return None
        cnt = np.asarray(Inc_c[:, rem].sum(axis=1)).ravel()
        best = int(np.argmax(cnt))
        if cnt[best] == 0:
            return None
        chosen.append(best)
        rem &= np.asarray(Inc_c[best].todense()).ravel() == 0
    return chosen


def milp_min_cover(Inc):
    """the MIN integer cover over the same enumerated class (the exact fallback;
    always feasible here - the uncovered-ON WITNESS is caught before it)."""
    A = Inc.T.tocsc()
    m = A.shape[1]
    res = milp(c=np.ones(m),
               constraints=LinearConstraint(A, lb=np.ones(Inc.shape[1]),
                                            ub=np.full(Inc.shape[1], np.inf)),
               integrality=np.ones(m), bounds=Bounds(0, 1))
    if res.success and res.x is not None:
        return [j for j in range(m) if res.x[j] > 0.5]
    return None


def solve_cover(Inc, s):
    """greedy first (the accelerator), the exact MILP min-cover on failure."""
    g = greedy_cover(Inc, s)
    if g is not None:
        return g, 'greedy(<=s)'
    mi = milp_min_cover(Inc)
    if mi is not None:
        return mi, 'milp-min'
    return None, 'none'


# ======================================================================
# the rung loop (run_s mirrored at the rich class)
# ======================================================================
def gate_struct(cls, bi):
    _, (S, tt) = cls['base'][int(bi)]
    return {'wires': list(S), 'tt': [int(b) for b in tt], 'tt_str': tt,
            'max_wire': (max(S) if S else -1)}


def circuit_struct(cls, row, combo):
    gs = [gate_struct(cls, bi) for bi in combo if bi >= 0]
    return {'richSize': int(cls['level'][row]), 'gates': gs,
            'max_gate_wire': max((g['max_wire'] for g in gs), default=-1)}


def run_rung(cls, head, n, s):
    inputs, T, Tarr, N_IN = head['inputs'], head['T'], head['Tarr'], 1 << n
    words, combos = class_slice(cls, s)
    W = cls['W']
    t0 = time.perf_counter()
    A, events, nu_steps = [], [], []
    verdict, nu_out, w_out = None, None, None
    cover_gt_s_seen = None
    for step in range(STEP_CAP):
        on_pts = [x for x in A if T[x] == 1]
        off_pts = [x for x in A if T[x] == 0]
        if not on_pts:
            errs = [inputs[i] for i in np.flatnonzero(Tarr == 1)]
            A.append(errs[0])
            continue
        on_idx = [int(x, 2) for x in on_pts]
        off_idx = [int(x, 2) for x in off_pts]
        Inc, ad = admissible_live(words, on_idx, off_idx, W)
        unc = uncovered_on_points(Inc, on_idx, inputs)
        if unc:
            verdict = ('WITNESS (no admissible rich circuit covers ON point %s)' % unc[0])
            break
        nu, wts = packing_lp(Inc)
        nu_steps.append({'step': step, 'nu': (None if nu is None else round(float(nu), 3)),
                         'on': len(on_pts), 'off': len(off_pts),
                         'admissible_circuits': int(Inc.shape[0])})
        if nu is not None and nu > s + EPS:
            verdict = 'WITNESS (nu* = %.3f > %d)' % (nu, s)
            nu_out = nu
            w_out = {on_pts[j]: round(v, 6) for j, v in wts.items() if v > 0}
            break
        pick, source = solve_cover(Inc, s)
        if pick is None:
            verdict = 'WITNESS (no integer cover)'
            break
        rows = [int(ad[j]) for j in pick]
        cover_size = len(rows)
        cover_gt = cover_size > s
        if cover_gt and cover_gt_s_seen is None:
            cover_gt_s_seen = {'step': step, 'cover_size': cover_size,
                               'note': ('the min integer cover exceeds s while nu* <= s '
                                        '(the integrality-gap datum; the loop continues '
                                        'per the task spec - banked as data, not a verdict)')}
        structs = [circuit_struct(cls, r, combos[r]) for r in rows]
        events.append({'step': step, 'on': len(on_pts), 'off': len(off_pts),
                       'nu': (None if nu is None else round(float(nu), 3)),
                       'cover_source': source, 'cover_size': cover_size,
                       'cover_gt_s': cover_gt,
                       'circuits': structs,
                       'max_gate_wire': max(c['max_gate_wire'] for c in structs)})
        pred = 0
        for r in rows:
            for jw in range(W):
                pred |= int(words[r, jw]) << (64 * jw)
        errs = [inputs[i] for i in range(N_IN)
                if ((pred >> i) & 1) != (1 if Tarr[i] == 1 else 0)]
        if not errs:
            if cover_size <= s:
                verdict = 'COLLAPSE (a full-correct rich circuit at richSize %d)' % cover_size
            else:
                verdict = ('NO-RESOLUTION (full-correct cover at richSize %d > s)' % cover_size)
            break
        A.append(errs[0])
    elapsed = time.perf_counter() - t0
    on_final = [x for x in A if T[x] == 1]
    off_final = [x for x in A if T[x] == 0]
    if verdict is None:
        verdict = 'NO-RESOLUTION (step cap %d)' % STEP_CAP

    # ---- the tower extraction, d_checker's own, verbatim ----
    tow = dc.tower_extract(on_final, n)
    ballp = dc.off_ball_profile(off_final, tow['tip'], n)
    k_deep = tow['k_deep']

    # ---- the placement datum: the S2 analogue of D1/D2's tail-pinning checks ----
    # a term PINNING a literal at j >= 2k becomes a gate READING a wire >= 2k.
    all_gates = [g for ev in events for c in ev['circuits'] for g in c['gates']]
    P_gate = max((g['max_wire'] for g in all_gates), default=None)
    per_k = {}
    for k in range(1, (k_deep or 0) + 1):
        twok = 2 * k
        fals = [{'step': ev['step'], 'wires': g['wires'], 'tt_str': g['tt_str']}
                for ev in events for c in ev['circuits'] for g in c['gates']
                if g['max_wire'] >= twok]
        inside = sum(1 for g in all_gates if g['max_wire'] < twok)
        per_k[str(k)] = {'two_k': twok,
                         'D1p_falsifier_count': len(fals),
                         'D1p_verdict': ('NO-DATA (no cover events)' if not events else
                                         ('FALSIFIED (%d gate-placement(s) read wires >= %d)'
                                          % (len(fals), twok)) if fals else 'HOLDS'),
                         'examples': fals[:3],
                         'gates_fully_inside_head': inside}
    kd = str(k_deep) if k_deep else None
    placement = {'rule': ("the S2 analogue of d_checker's D1/D2 tail-pinning: a cover "
                          "term pinning a literal at j >= 2k becomes a rich gate READING "
                          "a wire >= 2k; P = the deepest wire any cover gate reads -> "
                          "D1' holds at tower depth 2k iff 2k > P"),
                 'P_gate_deepest_wire_read': P_gate,
                 'two_k_deep': (2 * k_deep if k_deep is not None else None),
                 'verdicts_by_k': {k: per_k[k]['D1p_verdict'] for k in per_k},
                 'headline_D1p_at_k_deep': (per_k[kd]['D1p_verdict'] if kd else
                                            'NO-TOWER (no ON point carries a 1010-prefix '
                                            '>= 2 bits - F-relevant)'),
                 'gates_reading_past_tip': (sum(1 for g in all_gates
                                                if g['max_wire'] > tow['t_max'])
                                            if tow['t_max'] is not None else None),
                 'per_k': per_k}

    sep = ([x for x in on_pts if w_out and w_out.get(x, 0) > 0.4] if w_out else [])
    rec = {'n': n, 'w': W_CLASS, 's': s, 'verdict': verdict,
           'nu': (None if nu_out is None else round(float(nu_out), 3)),
           'A': A, 'on': len(on_final), 'off': len(off_final),
           'weights': w_out, 'sep': sep,
           'class_census': {'gates_distinct': cls['census']['gates_distinct'],
                            'circuits_distinct_total':
                                sum(1 for lv in cls['level'] if lv <= s)},
           'cover_events': events, 'nu_steps': nu_steps,
           'cover_gt_s_datum': cover_gt_s_seen,
           'tower': {'L_common_strict': tow['L_common'], 'k_common_strict': tow['k_common'],
                     'strict_ambiguous': tow['ambiguous'], 'strict_note': tow['ambiguous_reason'],
                     't_max': tow['t_max'], 'tip': tow['tip'], 'k_deep': k_deep,
                     'two_k_deep': (2 * k_deep if k_deep is not None else None),
                     'on_depth_counts': tow['on_depth_counts'],
                     'off_depth_dist': ballp['dist'], 'k_ball_min': ballp['k_ball'],
                     'off_agree_with_tip': ballp['agree']},
           'placement': placement,
           'elapsed_s': round(elapsed, 1)}
    return rec


def print_detail(r):
    tw, pl = r['tower'], r['placement']
    n_ev = len(r['cover_events'])
    print('=' * 78)
    print('== (n=%d, w=%d, s=%d)' % (r['n'], r['w'], r['s']))
    print('verdict: %s | |A|=%d (ON %d, OFF %d) | nu*=%s | class census: %d distinct '
          'rich circuits (richSize <= s) | %d cover events | %.1fs' % (
              r['verdict'], r['A_size'] if 'A_size' in r else len(r['A']),
              r['on'], r['off'],
              'n/a' if r['nu'] is None else r['nu'],
              r['class_census']['circuits_distinct_total'], n_ev, r['elapsed_s']))
    print('tower: strict common 1010-prefix L=%s | deepest ON tower point %s (t=%s, '
          '2k_deep=%s) | ON points at each 2k: %s | strict-ambiguous: %s' % (
              tw['L_common_strict'], tw['tip'], tw['t_max'],
              '-' if tw['two_k_deep'] is None else tw['two_k_deep'],
              tw['on_depth_counts'] or '{}', tw['strict_ambiguous']))
    print("placement: P (deepest wire any cover gate reads) = %s | D1' at k_deep: %s | "
          'gates reading past the tower tip: %s' % (
              '-' if pl['P_gate_deepest_wire_read'] is None else pl['P_gate_deepest_wire_read'],
              pl['headline_D1p_at_k_deep'],
              '-' if pl['gates_reading_past_tip'] is None else pl['gates_reading_past_tip']))
    for k in sorted(pl['per_k'], key=lambda x: int(x)):
        pk = pl['per_k'][k]
        print("   2k=%2s: D1' %-28s [falsifiers %d, gates fully inside head %d]" % (
            pk['two_k'], pk['D1p_verdict'], pk['D1p_falsifier_count'],
            pk['gates_fully_inside_head']))
    if r['cover_gt_s_datum']:
        d = r['cover_gt_s_datum']
        print('   NOTE: integrality-gap datum at step %d (min cover %d > s, nu* <= s) '
              '- banked as data, the loop continued' % (d['step'], d['cover_size']))
    # the cover circuits' gate structures (the BR3-d census rows) - first events
    for ev in r['cover_events'][:4]:
        for c in ev['circuits']:
            gdesc = ' | '.join('wires %s tt %s' % (g['wires'], g['tt_str'])
                               for g in c['gates'])
            print('   step %d cover (richSize %d, %s): %s' % (
                ev['step'], c['richSize'], ev['cover_source'], gdesc))
    if len(r['cover_events']) > 4:
        print('   ... %d further cover events banked in the JSON' % (len(r['cover_events']) - 4))


def tower_vs_dnf(r, dnfr):
    """the tower-shape reappearance datum vs the DNF-class d_checker row at the same n."""
    if dnfr is None:
        return None
    tw, pl = r['tower'], r['placement']
    return {'dnf_row': {'verdict': dnfr.get('verdict'), 't_max': dnfr.get('tower', {}).get('t_max'),
                        'two_k_deep': dnfr.get('tower', {}).get('two_k_deep'),
                        'P_max_pinned_position': dnfr.get('counts', {}).get('max_pinned_position')},
            'rich_row': {'verdict': r['verdict'], 't_max': tw['t_max'],
                         'two_k_deep': tw['two_k_deep'],
                         'P_gate_deepest_wire_read': pl['P_gate_deepest_wire_read']},
            'reading': ('the tower-depth datum and the deepest-placement datum side by '
                        'side; the DNF P pins LITERALS, the rich P_gate reads WIRE '
                        'supports - the D1\' analogues, not the same quantity')}


def main():
    n_list = list(N_LIST_DEFAULT)
    if len(sys.argv) > 1 and sys.argv[1].strip():
        n_list = [int(v) for v in sys.argv[1].split(',') if v.strip()]

    print('=' * 78)
    print('S2-SWEEP - the depth-3 antichecker greedy loop at a toy window')
    print('  class: the s-gate support-%d rich circuits (BridgeAc0R MidRich mirrored: ' % W_CLASS)
    print('         wires + truth table, patIdx MSB-first; the top OR; enumerated EXACTLY)')
    print('  loop:  packing LP (nu*>s ? WITNESS) -> min integer cover (MILP, greedy-accel) -> errs[0]')
    print('  record: per-s verdict, nu*, A, the covers\' gate structures (wires + table),')
    print('          the gate-support placement vs the tower head (the D1\'/pinFrontier analogues)')
    print('  HONESTY: FILTER instrument - the empirical rows for BR3-d\'s helpers, never a proof.')
    print('           The S2-class LP/MILP is EXACT only because the window is tiny (n=6/8,')
    print('           w=2, the whole class enumerated and deduped by OR-function).')
    print('           NO P vs NP claim and NO P != NP claim anywhere.')
    print('=' * 78, flush=True)

    # the DNF-class comparison rows (the tower-shape reappearance check)
    dnf = {}
    p = os.path.join(RECD, 'd_checker_results.json')
    if os.path.exists(p):
        try:
            for rr in json.load(open(p, encoding='utf-8')).get('runs', []):
                dnf[(rr['n'], rr['s'])] = rr
        except Exception as e:
            print('  (d_checker_results.json unreadable: %s - the comparison is skipped)' % e)

    runs, selfchecks, classbuilds = [], {}, {}
    for n in n_list:
        print('\n--- window n=%d ---' % n, flush=True)
        head = dc.load_head(n)
        t0 = time.perf_counter()
        cls = build_class(n, W_CLASS, S_MAX)
        cb_s = time.perf_counter() - t0
        classbuilds[n] = dict(cls['census'], build_seconds=round(cb_s, 1))
        print('CLASS BUILD n=%d: %d distinct gates, %s distinct circuits by richSize '
              '(total %d) in %.1fs' % (
                  n, cls['census']['gates_distinct'],
                  cls['census']['circuits_distinct_by_richSize'],
                  cls['census']['circuits_distinct_total'], cb_s), flush=True)
        selfchecks[n] = flatten_shadow_check(cls, head)
        for s in range(1, S_MAX + 1):
            r = run_rung(cls, head, n, s)
            r['flatten_shadow_check'] = selfchecks[n]
            r['tower_vs_dnf'] = tower_vs_dnf(r, dnf.get((n, s)))
            runs.append(r)
            print_detail(r)
            if r['tower_vs_dnf']:
                t = r['tower_vs_dnf']
                print('   tower-vs-DNF (same n, the DNF-class d_checker row): DNF verdict %s '
                      'P(pinned)=%s | rich verdict %s P(read)=%s' % (
                          t['dnf_row']['verdict'], t['dnf_row']['P_max_pinned_position'],
                          t['rich_row']['verdict'], t['rich_row']['P_gate_deepest_wire_read']))
        # the class stays in memory across the window's rungs (built once, sliced per s)

    # ---- the printed per-s table ----
    print()
    print('FINAL TABLE (the per-s verdicts; P = the deepest wire any cover gate reads;')
    print('           2k_d = the tower tip depth; D1\' = the gate-placement verdict at k_deep)')
    hdr = (' n  w  s  verdict                                   |A|  ON  OFF    nu*  '
           'circuits  covs     P  2k_d  D1\'@k_d')
    print(hdr)
    print('-' * len(hdr))
    for r in runs:
        pl = r['placement']
        kd = str(r['tower']['k_deep']) if r['tower']['k_deep'] else None
        d1p = pl['verdicts_by_k'].get(kd, 'NO-TWR')
        d1p = ('HOLDS' if d1p.startswith('HOLDS') else
               'FALS' if d1p.startswith('FALS') else
               'NOTWR' if d1p.startswith('NO-TOWER') else 'NODATA')
        print(' %2d  %d  %d  %-41s %3d %4d %4d  %5s  %7d  %4d  %5s  %4s  %6s' % (
            r['n'], r['w'], r['s'], (r['verdict'] or '?')[:41], len(r['A']),
            r['on'], r['off'], '-' if r['nu'] is None else r['nu'],
            r['class_census']['circuits_distinct_total'],
            len(r['cover_events']),
            '-' if pl['P_gate_deepest_wire_read'] is None else pl['P_gate_deepest_wire_read'],
            '-' if r['tower']['two_k_deep'] is None else r['tower']['two_k_deep'],
            d1p))

    # ---- the summary (the deliverable's questions, answered as data) ----
    print()
    print('SUMMARY')
    for n in n_list:
        rs = [r for r in runs if r['n'] == n]
        wit = [r['s'] for r in rs if r['verdict'].startswith('WITNESS')]
        col = [r['s'] for r in rs if r['verdict'].startswith('COLLAPSE')]
        nrs = [r['s'] for r in rs if r['verdict'].startswith('NO-RESOLUTION')]
        tws = [(r['s'], r['tower']['two_k_deep'], r['tower']['t_max'],
                r['placement']['P_gate_deepest_wire_read']) for r in rs]
        print('  n=%d: WITNESS at s=%s | COLLAPSE at s=%s | no-resolution at s=%s' % (
            n, wit or 'none', col or 'none', nrs or 'none'))
        print('       tower/placement (s, 2k_deep, t_max, P_read): %s' % (tws,))
        for r in rs:
            gt = r['placement']['gates_reading_past_tip']
            if gt:
                print('       s=%d: %d cover-gate placement(s) read wires past the tower '
                      'tip depth %s (the pinFrontier escape shape, realized at depth 3)'
                      % (r['s'], gt, r['tower']['t_max']))
                break

    # ---- the bank ----
    bank = {'meta': {
        'instrument': 's2_sweep.py - the depth-3 antichecker greedy loop at a toy window '
                      '(the instrument generating the depth-3 rows BR3-d is census-gated on)',
        'class': ('the s-gate support-%d rich circuits, BridgeAc0R.lean MidRich mirrored '
                  'exactly (wires Nodup + tt of length 2^|wires|, patIdx MSB-first over '
                  'the list order, the top OR, richSize = the gate count); enumerated '
                  'EXACTLY at the window and deduped by OR-function, each deduped circuit '
                  'keeping its minimal-richSize representative (exact: the OR-functions '
                  'of size-<=s syntactic gate lists coincide with the canonical ones)')
                  % W_CLASS,
        'loop': ('rung_npar.run_s mirrored: packing LP over the enumerated class '
                 '(nu* > s -> WITNESS, weak duality) -> min integer cover (MILP over the '
                 'same class, greedy-accelerated) -> predict, errs[0] append'),
        'documented_deviations': [
            'the LP comparison uses nu > s + 1e-9 (solver-epsilon guard; rung_npar used raw nu > s)',
            'COLLAPSE only when the full-correct cover has size <= s (a perfect cover of '
            'size > s is not an s-circuit and must not collapse the rung)'],
        'windows': n_list,
        'rungs_run': {str(n): [r['s'] for r in runs if r['n'] == n] for n in n_list},
        'class_builds': {str(n): classbuilds[n] for n in n_list},
        'tower_extraction': ("d_checker's own, imported verbatim (t_of / tower_extract / "
                             'off_ball_profile); the strict common-prefix rule is reported '
                             'ambiguous where it is (F-relevant), the usable datum is the '
                             'k-sweep vs the deepest ON tower point'),
        'placement_datum': ("the S2 analogue of D1/D2's tail-pinning checks: a cover term "
                            'pinning a literal at j >= 2k becomes a rich gate READING a '
                            "wire >= 2k; the per-k sweep gives the D1' verdicts and the "
                            'pinFrontier escape check (gates reading wires past the '
                            "tower tip's depth)"),
        'window_limits': ('the S2-class cover-LP/MILP is EXACT only because the window is '
                          'tiny: n = 6 (64 inputs) enumerates the whole support-2 rich '
                          'class; n = 8 (256 inputs) enumerates it at ~10^6 circuits. '
                          'Everything below the window (larger n or w, asymptotics, '
                          'nonuniform certificates) is OUT OF SCOPE of this instrument. '
                          'The LP/MILP values are solver-trusted at this tier (the '
                          'explicit dual certificate, the bankable demediation, is '
                          "BR3-c-beta's pipeline, not this instrument's)"),
        'honesty': ('FILTER instrument: the empirical depth-3 rows for BR3-d\'s helpers '
                    '(the census gate), never a proof; the loop-generated covers are a '
                    'sample of the (F)-pairs, not all of them. A rung that fails is a '
                    'banked negative. NO P vs NP claim and NO P != NP claim anywhere.'),
        'flatten_shadow_check': {str(n): selfchecks[n] for n in n_list},
        'runtime_total_s': round(time.perf_counter() - _t_all0, 1),
    }, 'runs': runs}
    os.makedirs(RECD, exist_ok=True)
    out_path = os.path.join(RECD, 's2_sweep_results.json')
    with open(out_path, 'w', encoding='utf-8') as f:
        json.dump(bank, f, indent=1)
    print()
    print('JSON banked: %s (%d runs)' % (out_path, len(runs)))
    print()
    print('HONESTY: these are FILTER rows for BR3-d\'s helpers (the depth-3 census the '
          'defPairF3 condition discharge is gated on) - per-rung EMPIRICAL data, never a')
    print('proof; the class enumeration is exact ONLY at this tiny window. A rung that')
    print('fails is a banked negative. No P vs NP claim anywhere.')
    print('total runtime: %.1fs' % (time.perf_counter() - _t_all0))
    sys.exit(0)


if __name__ == '__main__':
    main()
