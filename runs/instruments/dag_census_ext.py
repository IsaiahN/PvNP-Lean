"""DAG-CENSUS-EXT - the DAG-class census extension: the receipts' instrument for
the frontier's pieces 2-4 (the DAG legs' resistance receipts per window/budget/
class). MIRROR of dag_sweep.py (the banked DAG census: 6 rungs at n=4/5; the
exact enumeration; the resistance rows clean - WITNESS at every banked rung;
the sharing topological) with THREE extensions:

  (a) THE DEPTH VARIATION (piece 2): the BANKED Block5h DagGate class (the
      leaf | ref form) at the DEEPER gate counts s = 4, 5 - the census's
      enumeration scope extended past the banked <= 3-gate rungs. Under the
      banked encoding a ref is a pure ALIAS (B5H dagGateVal_ref), so the class
      word at gate count <= s is the OR of <= s leaf fired-sets - the closure
      construction below enumerates that SET exactly at every rung (stated
      scope: exact as a SET; the per-stratum canonical TUPLE counts are stated
      as formulas C(L,s) at s >= 4 and verified by a nested-vs-closure
      set-equality check wherever the nested enumeration is affordable).

  (b) THE NOT-EXTENDED CENSUS (piece 3): the Block5o DagGateN class (the
      leaf | ref | NOTREF form, read and reconciled from
      LeanReceipts/LeanReceipts/Block5o.lean before the run: dagGateValN -
      leaf g -> midEvalR g, ref j -> f j, notref j -> !(f j); DagWfN - every
      ref/notref k at gate i has k < i; dagSizeN = the gate count - the
      notref counted ONCE like a ref; evalDagN = the top OR over outs).
      THE HONEST COST MODEL the bank imposes: a notref's target value must be
      an EARLIER GATE's value (DagWfN), so the positive of every complement
      must itself be a gate; outs select ANY subset of the gates. Canonical
      form = (P, C, outs): P = the leaf gates, C = the notref gates (targets
      into P), cost = |P| + |C| <= s, word = OR over outs. The census is
      EXHAUSTIVE over these forms at s <= 3 (small). The notref is the
      polarity discipline's atom (B5O notref_val_flip: its content beyond the
      ref is exactly Bool.not, zero bits); the resistance rows below are its
      first empirical receipts.

  (c) THE SUPPORT VARIATION (piece 4): the support-w FRAGMENTS of the banked
      DagGate class - the leaf support cap w in {1, 2, 3} (w = 2 is the
      banked census's leaf space, re-run here for the in-instrument per-w
      comparison), s = 1..3, per-w resistance rows.

THE WINDOW: n = 4 (16 inputs) and n = 5 (32 inputs), the same toy head
(run177's parse_prefix/satisfiable T table). THE ENUMERATION'S EXACT SCOPE,
stated honestly:
  - every class-word census below is EXACT AS A SET at every recorded rung,
    built level-by-level by the closure construction: the exact-size-k
    stratum = {m | lw[l] : m in the exact-(k-1) stratum, l not in rep(m)}.
    COVERAGE ARGUMENT (why this is the whole stratum): if m has min size k,
    take a k-subset S with OR(S) = m and a (k-1)-subset S' of S; OR(S') has
    min size exactly k-1 (else m would be expressible with < k gates), so
    OR(S') is in the (k-1) stratum with some stored rep R; then m =
    OR(R) | lw[l] with l = S\\S', and l is NOT in R (else lw_l subset OR(R)
    and m would have min size < k). Every stored rep is re-verified
    vector-wise (OR of the rep's leaves == the mask) at build time - zero
    mismatches or exit 1 - and the closure strata are checked for set
    equality against a nested tuple enumeration wherever that is affordable
    (level 2 always; level 3 where C(L,3) <= NEST3_MAX; level 4 where
    C(L,4) <= NEST4_MAX - at n=4 for the base leaves).
  - the per-stratum canonical TUPLE counts at s >= 4 are stated as the
    formulas C(L, s), not enumerated; the stored reps are the FIRST-derived
    canonical tuples, not the lex-minimum over all s-tuples (noted).
  - the honest CAP: if a level's distinct new words would exceed
    CAP_MASKS (the instrument's stated memory cap), that level is enumerated
    by SEEDED SAMPLING at the STATED RATE (the rate printed and banked), and
    any rung standing on a sampled level is flagged: its COLLAPSE verdict
    (if any) remains a valid class-member datum, its WITNESS verdict is
    labeled OVER-SAMPLE (a packing bound over a SUBSET of the class is NOT
    class-valid - stated on the row). No recorded rung is silently exact.
  - the notref census is exhaustive at s <= 3 (the form count is small) at
    both windows - no sampling there.

THE LOOP (dag_sweep.py's run_rung mirrored step for step, over each
enumerated class): start from the first ON err; at each step the packing LP
over the admissible live circuits (fired-set misses every OFF point; the
incidence matrix is EXACT because the class is enumerated); nu* > s ->
WITNESS (weak duality); else the min integer cover (MILP, greedy-
accelerated); none -> WITNESS; else predict, find the errs, grow the A-set.
THE RECORD per (class, rung): the verdict (+ the validity label), nu*, the
A-set, and every cover's DAG structure with the SHARING PATTERN (strict =
a gate referenced by >= 2 later-gate refs - B5H dagSharedWires; graph = refs
+ outs >= 2) and, for the notref class, the NOTREF PATTERN per cover (the
notref gates, their targets) plus the ref-free datum: the word's minimal
size in the positive-only (DagGate) class at the same leaves - None = a
NOTREF-ONLY word (no positive-only form within the plain census's levels).

THE HONESTY: this is a FILTER instrument - the empirical receipts for the
frontier's pieces 2-4, never a proof. Window limits, stated: n = 4 and n = 5;
the base leaf support <= 2 (the support fragments cap at their w); the gate
counts as per rung (depth to 5, notref and support to 3); everything below
the window (larger n, deeper still, larger supports, asymptotics) is OUT OF
SCOPE. The LP/MILP values are solver-trusted at this tier. A rung that fails
is a banked negative. There is NO P vs NP claim and NO P != NP claim anywhere
here or downstream.

Usage: python dag_census_ext.py [n-list csv]   (default: 4,5)
"""
import os
import sys
import json
import math
import time
import itertools

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
RECD = os.path.join(ROOT, 'record', 'data')

W_LEAF_BASE = 2           # the base leaf support cap (the banked census's spec)
S_DEPTH = 5               # the depth extension's gate-count cap (piece 2)
S_NOTREF = 3              # the notref census's cap (piece 3)
S_SUPPORT = 3             # the support fragments' cap (piece 4)
W_LIST = [1, 2, 3]        # the support fragments (piece 4)
EPS = 1e-9                # the documented LP-epsilon guard (s2_sweep's)
STEP_CAP = 1200           # the run_s step cap, verbatim
N_LIST_DEFAULT = [4, 5]
EV_CAP = 200              # the recorded cover-event cap per rung
NUSTEP_CAP = 400          # the recorded nu-step cap per rung
CAP_MASKS = 8_000_000     # the stated cap on a class's distinct census words
SAMPLE_TRIES = 3_000_000  # the sampled level's derivation draws
DERIVE_OPS_MAX = 800_000_000   # the exact-path candidate-op bound per level
NEST3_MAX = 300_000       # the nested-vs-closure check's level-3 afford bound
NEST4_MAX = 1_200_000     # ... and level-4 afford bound

_t_all0 = time.perf_counter()


class BudgetExceeded(Exception):
    pass


# ======================================================================
# the toy head: run177's scalar parse_prefix / satisfiable -> the T table
# (dag_sweep.py verbatim: the same head rung_npar exec's)
# ======================================================================
_src = open(os.path.join(HERE, 'run177_toy_witness.py'), encoding='utf-8').read()
_HEAD = _src.split('say("TOY INSTANTIATION')[0]
_ns = {'__name__': 'dag_census_ext_run177_head'}
exec(compile(_HEAD, 'run177_toy_head', 'exec'), _ns)
parse_prefix, satisfiable = _ns['parse_prefix'], _ns['satisfiable']


def build_T(n):
    """the T table: x in SAT_n iff x's decoded prefix formula is satisfiable
    (failed decodes label 0) - run177's semantics, rung_npar's construction."""
    N_IN = 1 << n
    inputs = [format(i, '0%db' % n) for i in range(N_IN)]
    T = {}
    for i in range(N_IN):
        x = inputs[i]
        t = parse_prefix(x)
        T[x] = (1 if satisfiable(t) else 0) if t is not None else 0
    Tarr = np.array([T[x] for x in inputs], dtype=np.int8)
    return inputs, T, Tarr, N_IN


# ======================================================================
# the leaf space: support <= wcap wires + a truth table, deduped by fired-set
# (dag_sweep.py's build_leaves with the support cap a parameter)
# ======================================================================
def build_leaves(n, inputs, N_IN, wcap):
    """every (wires-tuple sorted asc, tt) with |wires| <= wcap, deduped by the
    leaf's fired-set over all inputs, keeping the FIRST (minimal-support,
    lexicographically smallest) representative - k ascending makes the kept
    representative the leaf's true minimal dependency support. patIdx: MSB-FIRST
    OVER THE LIST ORDER (first wire = the most significant row bit) - the
    banked midEvalR/patIdx convention."""
    leaves = {}
    for k in range(wcap + 1):
        for S in itertools.combinations(range(n), k):
            for tt in itertools.product((0, 1), repeat=1 << k):
                m = 0
                for i in range(N_IN):
                    row = 0
                    for w in S:
                        row = (row << 1) | int(inputs[i][w])
                    if tt[row]:
                        m |= 1 << i
                if m not in leaves:
                    leaves[m] = (S, tt)
    items = sorted(leaves.items(), key=lambda kv: (len(kv[1][0]), kv[1][0], kv[1][1]))
    out = [(S, tuple(tt), m) for m, (S, tt) in items]
    wire_word = []
    for j in range(n):
        cand = [m for S, _, m in out if S == (j,)]
        wire_word.append(cand[0] if cand else None)
    assert all(w is not None for w in wire_word)
    return out, wire_word


# ======================================================================
# the per-step solvers over the enumerated class (dag_sweep.py, verbatim)
# ======================================================================
def admissible_live(words, on_idx, off_idx, W):
    """the admissible circuits (fired-set misses every OFF point) that cover >= 1 ON
    point: their incidence over the ON points as CSR, plus the flat admissible
    index. The no-ON-coverage rows are dropped (the exact reduction s2_sweep's
    _prune makes)."""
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
    """ON points with NO admissible circuit covering them: no certificate of ANY
    size exists in the enumerated class -> the exact WITNESS."""
    colsum = np.asarray(Inc.sum(axis=0)).ravel()
    return [inputs[on_idx[j]] for j in np.flatnonzero(colsum == 0)]


def packing_lp(Inc):
    """(nu*, weights) over the ON points, s.t. every admissible live circuit covers
    weight <= 1 (the packing LP, rung_npar's form)."""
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
    """the MIN integer cover over the same enumerated class (the exact fallback)."""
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
# the structure records: the sharing pattern + the notref pattern
# ======================================================================
def fanout_of(gates, outs):
    """consumers per gate index: later-gate refs + output designations.
    shared_strict: some gate referenced by >= 2 later-gate refs.
    shared_graph:  some gate with (later-gate refs + outs membership) >= 2."""
    refs = {i: 0 for i in range(len(gates))}
    for g in gates:
        for r in g.get('refs', []):
            refs[r] += 1
    fan = dict(refs)
    for o in outs:
        fan[o] = fan.get(o, 0) + 1
    strict = sorted(i for i, c in refs.items() if c >= 2)
    graph = sorted(i for i, c in fan.items() if c >= 2)
    return fan, strict, graph


def struct_record(gates, outs, ref_free_size):
    """the JSON-able DAG structure with the sharing pattern and the ref-free
    datum (for the notref class: the word's minimal size in the positive-only
    DagGate class; None = a notref-only word)."""
    fan, strict, graph = fanout_of(gates, outs)
    size = len(gates)
    saving = (None if ref_free_size is None else ref_free_size - size)
    nref = [g for g in gates if g.get('kind') == 'notref']
    return {'size': size, 'gates': gates, 'outs': list(outs),
            'fanout': {str(i): c for i, c in fan.items()},
            'shared_strict': strict, 'shared_graph': graph,
            'ref_free_size': ref_free_size, 'saving': saving,
            'expressible_only_with_refs': ref_free_size is None,
            'notref_gates': len(nref),
            'notref_targets': [g['target'] for g in nref]}


# ======================================================================
# the PLAIN closure census (the banked DagGate class: leaf | ref-to-earlier;
# a ref is a pure alias, so the class word at <= s gates = the OR of <= s
# leaf fired-sets) - exact as a SET at every level, via the closure
# construction; sampled at the stated rate if the cap bites.
# ======================================================================
def _level_closure(lw_arr, pm, prep, all_sorted, k, budget, rng):
    """one level of the plain census. pm = the exact-(k-1) stratum's masks,
    prep = their reps (shape (M, k-1), int32, ascending). Returns
    (masks, reps, mode, rate, note) for the exact-size-k stratum.
    EXACT mode: candidates = {m | lw[l] : m in pm, l not in rep(m)}, batched
    over l, deduped against the seen set - the derivation-coverage argument
    (module docstring) makes this exactly the min-size-k stratum.
    SAMPLED mode (only when the candidate-op bound or the cap bites): seeded
    draws of (row, l) pairs at the stated rate; the rungs standing on it are
    flagged (their WITNESS verdicts not class-valid)."""
    L = int(lw_arr.size)
    M = int(pm.size)
    est = M * L
    if est > DERIVE_OPS_MAX:
        # ---- the sampled path, decided upfront (the candidate-op bound) ----
        tries = int(min(SAMPLE_TRIES, max(est, 1)))
        rows = rng.integers(0, M, size=tries)
        ls = rng.integers(0, L, size=tries)
        ok = np.all(prep[rows] != ls[:, None], axis=1)
        rows, ls = rows[ok], ls[ok]
        cand = pm[rows] | lw_arr[ls]
        um, first = np.unique(cand, return_index=True)
        pos = np.searchsorted(all_sorted, um)
        posc = np.minimum(pos, all_sorted.size - 1)
        isnew = all_sorted[posc] != um
        um, first = um[isnew], first[isnew]
        rate = (float(rows.size) / tries) if tries else 0.0
        kept = min(int(um.size), max(int(budget), 0))
        um, first = um[:kept], first[:kept]
        rows_k = rows[first]
        ls_k = ls[first]
        reps = np.sort(np.concatenate([prep[rows_k], ls_k[:, None]], axis=1),
                       axis=1).astype(np.int32)
        note = ('SAMPLED: %d valid derivations drawn of %d tries (rate %.4f of '
                'the drawn-pair space, %d candidate derivations total); %d '
                'distinct new words kept under the remaining cap %d'
                % (int(rows.size), tries, rate, est, kept, int(budget)))
        return um.astype(np.uint32), reps, 'sampled', rate, note
    # ---- the exact path, batched over l ----
    new_masks, new_rows, new_ls = [], [], []
    total = 0
    BC = max(1, int(16_000_000 // max(M, 1)))
    for l0 in range(0, L, BC):
        cm, cr, cl = [], [], []
        for l in range(l0, min(l0 + BC, L)):
            sel = np.all(prep != l, axis=1)
            bi = np.flatnonzero(sel)
            if not bi.size:
                continue
            cand = pm[bi] | lw_arr[l]
            um, first = np.unique(cand, return_index=True)
            cm.append(um)
            cr.append(bi[first])
            cl.append(np.full(um.size, l, dtype=np.int32))
        if not cm:
            continue
        cand_all = np.concatenate(cm)
        rows_all = np.concatenate(cr)
        l_all = np.concatenate(cl)
        um, first = np.unique(cand_all, return_index=True)
        rows_all, l_all = rows_all[first], l_all[first]
        pos = np.searchsorted(all_sorted, um)
        posc = np.minimum(pos, all_sorted.size - 1)
        isnew = all_sorted[posc] != um
        um, rows_all, l_all = um[isnew], rows_all[isnew], l_all[isnew]
        if total + int(um.size) > budget:
            raise BudgetExceeded(
                'level %d exact enumeration exceeded the remaining cap %d '
                '(%d new so far)' % (k, int(budget), total))
        if um.size:
            new_masks.append(um)
            new_rows.append(rows_all)
            new_ls.append(l_all)
            all_sorted = np.unique(np.concatenate([all_sorted, um]))
            total += int(um.size)
    if new_masks:
        masks = np.concatenate(new_masks).astype(np.uint32)
        rows = np.concatenate(new_rows)
        ls = np.concatenate(new_ls)
        reps = np.sort(np.concatenate([prep[rows], ls[:, None]], axis=1),
                       axis=1).astype(np.int32)
    else:
        masks = np.zeros(0, dtype=np.uint32)
        reps = np.zeros((0, k), dtype=np.int32)
    return (masks, reps, 'exact', 1.0,
            'EXACT as a set (the closure construction; %d candidate '
            'derivations scanned)' % est)


def census_plain(lw, s_max, tag, log):
    """the banked DagGate class words at gate count <= s_max, per fired-set the
    minimal size + a canonical rep (the ascending tuple of leaf indices; the
    rep circuit carries outs = all its gates, dag_sweep's primary form).
    Returns the per-level strata + the concat arrays + the counts. Levels are
    the EXACT-size strata; a sampled/unavailable level is flagged and DEEPER
    levels are unavailable - stated."""
    L = len(lw)
    lw_arr = np.array(lw, dtype=np.uint32)
    rng = np.random.default_rng(20977)
    levels = [{'k': 1, 'masks': lw_arr.copy(),
               'rep': np.arange(L, dtype=np.int32).reshape(-1, 1),
               'mode': 'exact', 'rate': 1.0, 'formula': L, 'new': L,
               'rep_or_mismatches': 0,
               'note': 'EXACT (the deduped leaves, the support-<=wcap space)'}]
    total = L
    for k in range(2, s_max + 1):
        prev = levels[-1]
        all_sorted = np.unique(np.concatenate([lv['masks'] for lv in levels]))
        budget = CAP_MASKS - total
        if prev['mode'] != 'exact':
            levels.append({'k': k, 'masks': np.zeros(0, dtype=np.uint32),
                           'rep': np.zeros((0, k), dtype=np.int32),
                           'mode': 'unavailable', 'rate': 0.0,
                           'formula': math.comb(L, k), 'new': 0,
                           'rep_or_mismatches': 0,
                           'note': ('UNAVAILABLE: the parent stratum was %s - '
                                    'the closure derivation needs the exact '
                                    'parent' % prev['mode'])})
            continue
        try:
            masks, reps, mode, rate, note = _level_closure(
                lw_arr, prev['masks'], prev['rep'], all_sorted, k, budget, rng)
        except BudgetExceeded as e:
            log('  %s level %d: %s -> the sampled fallback' % (tag, k, e))
            masks, reps, mode, rate, note = _level_closure(
                lw_arr, prev['masks'], prev['rep'], all_sorted, k,
                max(CAP_MASKS - total, 0), rng)
        # the build-time rep verification: OR of every rep's leaves == the mask
        mism = 0
        if masks.size:
            ror = np.zeros(masks.size, dtype=np.uint32)
            for c in range(k):
                ror |= lw_arr[reps[:, c]]
            mism = int(np.count_nonzero(ror != masks))
        levels.append({'k': k, 'masks': masks, 'rep': reps, 'mode': mode,
                       'rate': rate, 'formula': math.comb(L, k),
                       'new': int(masks.size), 'note': note,
                       'rep_or_mismatches': mism})
        total += int(masks.size)
        log('  %s level %d: %d new words (%s), formula C(%d,%d)=%d, rep-OR '
            'mismatches %d' % (tag, k, int(masks.size), mode, L, k,
                               math.comb(L, k), mism))
    all_masks = np.concatenate([lv['masks'] for lv in levels])
    all_sizes = np.concatenate([np.full(lv['masks'].size, lv['k'], dtype=np.int32)
                                for lv in levels])
    smax = max(lv['rep'].shape[1] for lv in levels)
    reps_pad = []
    for lv in levels:
        r = lv['rep']
        if r.shape[1] < smax:
            r = np.concatenate([r, np.full((r.shape[0], smax - r.shape[1]), -1,
                                           dtype=np.int32)], axis=1)
        reps_pad.append(r)
    all_reps = np.concatenate(reps_pad)
    counts = {'leaves_distinct': L,
              'levels': {str(lv['k']): {'mode': lv['mode'], 'rate': lv['rate'],
                                        'new_distinct_words': lv['new'],
                                        'tuple_formula_C': lv['formula'],
                                        'rep_or_mismatches':
                                            lv['rep_or_mismatches'],
                                        'note': lv['note']}
                         for lv in levels},
              'total_distinct_words': int(all_masks.size),
              'exact_as_set': all(lv['mode'] in ('exact', 'unavailable')
                                  for lv in levels)}
    return {'levels': levels, 'all_masks': all_masks, 'all_sizes': all_sizes,
            'all_reps': all_reps, 'lw_arr': lw_arr, 'leaves': None,
            'counts': counts, 'exact': counts['exact_as_set']}


def nested_or_set(lw_arr, k):
    """the set of ORs over EXACTLY-k distinct leaf-index tuples (nested
    enumeration) - for the closure cross-check only."""
    L = int(lw_arr.size)
    out = set()
    lw = [int(v) for v in lw_arr]
    for i in range(L):
        ai = lw[i]
        for j in range(i + 1, L):
            aij = ai | lw[j]
            if k == 2:
                out.add(aij)
                continue
            for k3 in range(j + 1, L):
                aijk = aij | lw[k3]
                if k == 3:
                    out.add(aijk)
                    continue
                for k4 in range(k3 + 1, L):
                    out.add(aijk | lw[k4])
    return out


def closure_crosscheck(cen, lw_arr, log, tag):
    """the nested-vs-closure set-equality check: the closure exact-size-k
    stratum must equal {ORs of exactly-k tuples} minus the smaller strata.
    Level 2 always; level 3 where C(L,3) <= NEST3_MAX; level 4 where
    C(L,4) <= NEST4_MAX. Returns the check record."""
    checks = {}
    L = int(lw_arr.size)
    for k in (2, 3, 4):
        if k - 1 >= len(cen['levels']):
            checks[str(k)] = ('skipped (the census built only %d levels - '
                              'stated)' % len(cen['levels']))
            continue
        if k == 3 and math.comb(L, 3) > NEST3_MAX:
            checks[str(k)] = 'skipped (C(L,3) = %d > %d - stated)' % (
                math.comb(L, 3), NEST3_MAX)
            continue
        if k == 4 and math.comb(L, 4) > NEST4_MAX:
            checks[str(k)] = 'skipped (C(L,4) = %d > %d - stated)' % (
                math.comb(L, 4), NEST4_MAX)
            continue
        if cen['levels'][k - 1]['mode'] != 'exact':
            checks[str(k)] = 'skipped (the closure level is %s)' % (
                cen['levels'][k - 1]['mode'])
            continue
        cl = set(int(m) for m in cen['levels'][k - 1]['masks'])
        lower = set()
        for kk in range(1, k):
            lower |= set(int(m) for m in cen['levels'][kk - 1]['masks'])
        want = nested_or_set(lw_arr, k) - lower
        same = (cl == want)
        checks[str(k)] = {'closure_stratum': len(cl),
                          'nested_minus_lower': len(want), 'equal': bool(same)}
        if not same:
            log('  %s: closure-vs-nested MISMATCH at level %d' % (tag, k))
    return checks


# ======================================================================
# the NOTREF census (the Block5o DagGateN class: leaf | ref | notref; the
# honest cost model: the positive of every complement must be a gate -
# DagWfN's strictly-earlier refs - and outs select ANY subset of the gates).
# Exhaustive at s <= 3 at both windows (the form count is small).
# ======================================================================
def census_notref(lw, N_IN, s_max, plain_lookup):
    """exhaustive over the canonical forms (P, C, outs): P = the leaf gates
    (a subset of the leaves, ascending), C = the notref gates (targets -
    POSITIONS within P), cost |P| + |C| <= s_max, outs any nonempty subset of
    the gates (leaves first, then the notrefs; the notref at gate p+t reads
    gate C[t] - strictly earlier). Per word the minimal size + the first
    canonical min-rep (the enumeration order is size-ascending). Returns the
    words dict + the counts."""
    L = len(lw)
    FULLm = (1 << N_IN) - 1
    lw_l = [int(m) for m in lw]
    words = {}
    n_forms = 0
    for p in range(1, s_max + 1):
        for P in itertools.combinations(range(L), p):
            pw = [lw_l[i] for i in P]
            cmax = min(s_max - p, p)
            for c in range(0, cmax + 1):
                for Ct in itertools.combinations(range(p), c):
                    g = p + c
                    for ob in range(1, 1 << g):
                        n_forms += 1
                        m = 0
                        for j in range(g):
                            if (ob >> j) & 1:
                                if j < p:
                                    m |= pw[j]
                                else:
                                    m |= FULLm ^ pw[Ct[j - p]]
                        e = words.get(m)
                        if e is None or (p + c) < e['size']:
                            words[m] = {'size': p + c, 'rep': (P, Ct, ob)}
    for m, e in words.items():
        P, Ct, ob = e['rep']
        e['notref_in_minrep'] = len(Ct) > 0
        e['plain_min_size'] = plain_lookup(m)
    counts = {'canonical_forms_enumerated': n_forms,
              'distinct_words': len(words),
              'words_by_min_size': {str(d): sum(1 for e in words.values()
                                                if e['size'] == d)
                                    for d in range(1, s_max + 1)},
              'words_with_notref_in_minrep':
                  sum(1 for e in words.values() if e['notref_in_minrep']),
              'notref_only_words_no_plain_form':
                  sum(1 for e in words.values()
                      if e['notref_in_minrep'] and e['plain_min_size'] is None),
              'forms_model': ('(P, C, outs): P = the leaf gates, C = the '
                              'notref targets (positions in P, DagWfN '
                              'strictly-earlier), outs any nonempty subset; '
                              'cost = |P|+|C|; exhaustive at s <= %d' % s_max)}
    return {'words': words, 'counts': counts, 's_max': s_max, 'N_IN': N_IN,
            'leaves': None, 'exact': True}


def build_circuit_plain(rep, leaves):
    """the plain rep (the ascending leaf-index tuple) -> gates + outs
    (outs = all gates, the canonical form)."""
    gates = [{'kind': 'leaf', 'li': int(i), 'wires': list(leaves[i][0]),
              'tt': list(leaves[i][1]), 'refs': []} for i in rep]
    return gates, list(range(len(gates)))


def build_circuit_notref(rep, leaves):
    """the notref rep (P, Ct, outbits) -> gates + outs. The leaves first
    (P ascending), then the notref gates (each reading its target's leaf gate
    index - strictly earlier)."""
    P, Ct, ob = rep
    gates = [{'kind': 'leaf', 'li': int(i), 'wires': list(leaves[i][0]),
              'tt': list(leaves[i][1]), 'refs': []} for i in P]
    for t in Ct:
        gates.append({'kind': 'notref', 'target': int(t), 'leaf': int(P[t]),
                      'refs': [int(t)]})
    outs = [j for j in range(len(gates)) if (ob >> j) & 1]
    return gates, outs


# ======================================================================
# the SAT datums (dag_sweep.py verbatim)
# ======================================================================
def sat_datums(n, inputs, T, Tarr, leaves, N_IN):
    ON = [i for i in range(N_IN) if Tarr[i] == 1]
    OFF = [i for i in range(N_IN) if Tarr[i] == 0]
    OFFm = 0
    for i in OFF:
        OFFm |= 1 << i
    hard = []
    for x in ON:
        if not any(((m >> x) & 1) and (m & OFFm) == 0 for _, _, m in leaves):
            hard.append(inputs[x])
    pats = []
    for p in itertools.product('*01', repeat=n):
        lit = sum(1 for c in p if c != '*')
        if lit == 0:
            continue
        m = 0
        for i in range(N_IN):
            x = inputs[i]
            if all(c in ('*', x[j]) for j, c in enumerate(p)):
                m |= 1 << i
        if m and (m & OFFm) == 0:
            pats.append((m, lit, ''.join(p)))
    min_lit = None
    cover_pats = []
    if ON and pats:
        rows, cols = [], []
        for ci, (m, lit, p) in enumerate(pats):
            for xi, x in enumerate(ON):
                if (m >> x) & 1:
                    rows.append(xi)
                    cols.append(ci)
        Inc = sp.csr_matrix((np.ones(len(rows)), (rows, cols)),
                            shape=(len(ON), len(pats)))
        res = milp(c=np.array([lit for _, lit, _ in pats], dtype=float),
                   constraints=LinearConstraint(Inc, lb=np.ones(len(ON)),
                                                ub=np.full(len(ON), np.inf)),
                   integrality=np.ones(len(pats)), bounds=Bounds(0, 1))
        if res.success and res.x is not None:
            pick = [j for j in range(len(pats)) if res.x[j] > 0.5]
            min_lit = int(sum(pats[j][1] for j in pick))
            cover_pats = [pats[j][2] for j in pick]
    max_term_support = max((len({j for j, c in enumerate(p) if c != '*'})
                            for p in cover_pats), default=None)
    return {'on': len(ON), 'off': len(OFF),
            'hard_on_points_no_clean_leaf': hard,
            'min_literal_dnf': min_lit, 'min_dnf_cover': cover_pats,
            'max_term_support_of_min_dnf': max_term_support}


# ======================================================================
# the rung loop (dag_sweep.py's run_rung mirrored, over each enumerated class)
# ======================================================================
def run_rung(n, cls_tag, s, masks, rep_of, build_circ, refree_of, inputs, T,
             Tarr, N_IN, scope_note, class_census):
    """masks: np.uint32 array of the class words with min size <= s;
    rep_of(idx) -> the class rep; build_circ(rep) -> (gates, outs);
    refree_of(mask, ngates) -> the word's minimal size in the positive-only
    class (None = notref-only / not-in-class) - the saving datum."""
    W = 1
    words = masks.astype(np.uint64).reshape(-1, 1)
    t0 = time.perf_counter()
    A, events, nu_steps = [], [], []
    verdict, nu_out, w_out = None, None, None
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
            verdict = ('WITNESS (no admissible %s circuit covers ON point %s)'
                       % (cls_tag, unc[0]))
            nu_steps.append({'step': step, 'nu': None, 'on': len(on_pts),
                             'off': len(off_pts), 'uncovered': unc,
                             'admissible_circuits': int(Inc.shape[0])})
            break
        nu, wts = packing_lp(Inc)
        nu_steps.append({'step': step,
                         'nu': (None if nu is None else round(float(nu), 3)),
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
        structs = []
        for r in rows:
            m = int(masks[r])
            gates, outs = build_circ(rep_of(r))
            structs.append(struct_record(gates, outs, refree_of(m, len(gates))))
        events.append({'step': step, 'on': len(on_pts), 'off': len(off_pts),
                       'nu': (None if nu is None else round(float(nu), 3)),
                       'cover_source': source, 'cover_size': len(rows),
                       'circuits': structs,
                       'cover_has_strict_sharing':
                           any(st['shared_strict'] for st in structs),
                       'cover_has_graph_sharing':
                           any(st['shared_graph'] for st in structs),
                       'cover_has_notref':
                           any(st['notref_gates'] > 0 for st in structs),
                       'notref_gates_in_cover':
                           sum(st['notref_gates'] for st in structs),
                       'max_fanout_in_cover':
                           max((max((int(k) for k in st['fanout'].values()),
                                    default=0) for st in structs), default=0),
                       'savings_in_cover': [st['saving'] for st in structs],
                       'notref_only_words_in_cover':
                           sum(1 for st in structs
                               if st['ref_free_size'] is None)})
        pred = 0
        for r in rows:
            pred |= int(masks[r])
        errs = [inputs[i] for i in range(N_IN)
                if ((pred >> i) & 1) != (1 if Tarr[i] == 1 else 0)]
        if not errs:
            verdict = ('COLLAPSE (a full-correct %s DAG circuit at size %d)'
                       % (cls_tag, len(rows)))
            break
        A.append(errs[0])
    elapsed = time.perf_counter() - t0
    if verdict is None:
        verdict = 'NO-RESOLUTION (step cap %d)' % STEP_CAP
    on_final = [x for x in A if T[x] == 1]
    off_final = [x for x in A if T[x] == 0]
    shr_s = sum(1 for ev in events if ev['cover_has_strict_sharing'])
    shr_g = sum(1 for ev in events if ev['cover_has_graph_sharing'])
    shr_n = sum(1 for ev in events if ev['cover_has_notref'])
    sampled = 'sampled' in scope_note
    if verdict.startswith('WITNESS') and sampled:
        validity = ('OVER-SAMPLE: the packing bound is over a SUBSET of the '
                    'class (the sampled stratum) - NOT class-valid; the '
                    'stated rate governs')
    elif verdict.startswith('COLLAPSE') and sampled:
        validity = ('sampled scope, but the COLLAPSE is a valid class-member '
                    'datum (the exhibited circuit is in the class)')
    elif sampled:
        validity = 'sampled scope'
    else:
        validity = 'class-exact (the enumerated class IS the class word set)'
    rec = {'n': n, 'class': cls_tag, 'reading': 'banked', 's': s,
           'class_exact': not sampled, 'scope': scope_note,
           'verdict': verdict, 'verdict_validity': validity,
           'nu': (None if nu_out is None else round(float(nu_out), 3)),
           'weights': w_out, 'A': A, 'on': len(on_final), 'off': len(off_final),
           'class_census': class_census,
           'cover_events': events[:EV_CAP],
           'cover_events_total': len(events),
           'sharing_in_covers': {
               'cover_events_with_strict_sharing': shr_s,
               'cover_events_with_graph_sharing': shr_g,
               'cover_events_with_notref': shr_n,
               'note': ('STRICT = a gate referenced by >= 2 later-gate refs '
                        '(B5H dagSharedWires); GRAPH = later-gate refs + '
                        'output designations >= 2; NOTREF = a cover circuit '
                        'using a notref gate (the polarity\'s atom)')},
           'nu_steps': nu_steps[:NUSTEP_CAP], 'elapsed_s': round(elapsed, 1)}
    return rec


def print_detail(r):
    print('=' * 78)
    print('== (n=%d, %s, s=%d, %s)' % (r['n'], r['class'], r['s'], r['scope']))
    print('verdict: %s' % r['verdict'])
    print('validity: %s' % r['verdict_validity'])
    print('|A|=%d (ON %d, OFF %d) | nu*=%s | class masks %d | %d cover events '
          '| %.1fs' % (len(r['A']), r['on'], r['off'],
                       'n/a' if r['nu'] is None else r['nu'],
                       r['class_census']['masks_in_rung'],
                       r['cover_events_total'], r['elapsed_s']))
    for ev in r['cover_events'][:3]:
        for c in ev['circuits']:
            gdesc = ' | '.join(
                ('leaf w%s tt%s' % (g['wires'], g['tt']) if g['kind'] == 'leaf'
                 else 'notref->gate%d(leaf w%s)' % (g['target'], g.get('leaf')))
                for g in c['gates'])
            print('   step %d cover (size %d, outs %s, fanout %s, strict %s, '
                  'graph %s, notref %d->%s, ref-free %s, saving %s): %s' % (
                      ev['step'], c['size'], c['outs'], c['fanout'],
                      c['shared_strict'], c['shared_graph'],
                      c['notref_gates'], c['notref_targets'],
                      c['ref_free_size'], c['saving'], gdesc))
    if len(r['cover_events']) > 3:
        print('   ... %d further cover events banked in the JSON'
              % (r['cover_events_total'] - 3))
    sh = r['sharing_in_covers']
    print('   covers: strict sharing in %d, graph sharing in %d, notref in %d '
          '(of %d)' % (sh['cover_events_with_strict_sharing'],
                       sh['cover_events_with_graph_sharing'],
                       sh['cover_events_with_notref'],
                       r['cover_events_total']))


# ======================================================================
# main
# ======================================================================
def main():
    n_list = list(N_LIST_DEFAULT)
    if len(sys.argv) > 1 and sys.argv[1].strip():
        n_list = [int(v) for v in sys.argv[1].split(',') if v.strip()]

    def log(msg):
        print(msg, flush=True)

    # the banked tau_lit citation (live-read with a fallback)
    tau = {}
    p_tau = os.path.join(RECD, 'tau_lit_census_rerun.json')
    if os.path.exists(p_tau):
        try:
            t = json.load(open(p_tau, encoding='utf-8')).get('tau_lit', {})
            tau = {k: v.get('tau_lit') for k, v in t.items() if isinstance(v, dict)}
        except Exception as e:
            tau = {'read_error': str(e)}

    # the bank status, checked BEFORE the run (the brief's requirement)
    b5h = os.path.join(ROOT, 'LeanReceipts', 'LeanReceipts', 'Block5h.lean')
    b5o = os.path.join(ROOT, 'LeanReceipts', 'LeanReceipts', 'Block5o.lean')
    b5h_landed = os.path.exists(b5h)
    b5o_landed = os.path.exists(b5o)

    print('=' * 78)
    print('DAG-CENSUS-EXT - the DAG-class census extension: the receipts for the '
          'frontier\'s')
    print('  pieces 2-4 (the DAG legs\' resistance rows per window/budget/class)')
    print('  classes:')
    print('    DEPTH   (piece 2) = the BANKED Block5h DagGate (leaf | ref), s=4,5 '
          '- the census')
    print('              scope extended past the banked <=3-gate rungs; exact as '
          'a SET via the')
    print('              closure construction (a ref is a pure alias: the word '
          'at <= s gates =')
    print('              the OR of <= s leaf fired-sets); tuple counts at s>=4 '
          'stated as C(L,s)')
    print('    NOTREF  (piece 3) = the BANKED Block5o DagGateN (leaf | ref | '
          'notref), s=1..3,')
    print('              read and reconciled before the run (dagGateValN '
          'notref j = !(f j);')
    print('              DagWfN strictly-earlier; dagSizeN counts the notref '
          'ONCE; evalDagN =')
    print('              the top OR over outs) - exhaustive over the (P, C, '
          'outs) forms')
    print('    SUPPORT (piece 4) = the support-w fragments (w=1,2,3) of the '
          'banked DagGate')
    print('              class, s=1..3, the per-w resistance rows')
    print('  loop:  packing LP (nu*>s ? WITNESS) -> min integer cover (MILP, '
          'greedy-accel) -> errs[0]')
    print('  record: per-(class, rung) verdict (+ the validity label), nu*, A, '
          'every cover\'s')
    print('          DAG structure + the sharing pattern (strict/graph) + the '
          'notref pattern')
    print('          + the ref-free datum (None = a notref-only word)')
    print('  HONESTY: FILTER instrument - the empirical receipts for pieces '
          '2-4, never a proof.')
    print('           Block5h.lean %s, Block5o.lean %s at instrument time - the '
          'banked defs' % (
              'LANDED' if b5h_landed else 'NOT LANDED',
              'LANDED' if b5o_landed else 'NOT LANDED'))
    print('           were read and reconciled before the run.')
    print('           banked tau_lit: %s (the budget context; the resistance '
          'question here is' % (tau or 'unavailable (the census json was not '
          'found)'))
    print('           about the ERRS, not expressibility).')
    print('           NO P vs NP claim and NO P != NP claim anywhere.')
    print('=' * 78, flush=True)

    runs, checks, builds, datums = [], {}, {}, {}
    cen_depth_builds, notref_builds, support_builds = {}, {}, {}
    for n in n_list:
        print('\n--- window n=%d ---' % n, flush=True)
        inputs, T, Tarr, N_IN = build_T(n)
        print('SAT_%d: ON %d OFF %d' % (n, int(Tarr.sum()), N_IN - int(Tarr.sum())),
              flush=True)

        # the base leaves (w=2, the banked census's leaf space)
        base_leaves, base_wire_word = build_leaves(n, inputs, N_IN, W_LEAF_BASE)
        base_lw = [m for _, _, m in base_leaves]
        L_base = len(base_lw)
        datums[n] = sat_datums(n, inputs, T, Tarr, base_leaves, N_IN)
        print('SAT datum n=%d: min-literal DNF = %s (cover %s, max term support '
              '%s)' % (n, datums[n]['min_literal_dnf'], datums[n]['min_dnf_cover'],
                       datums[n]['max_term_support_of_min_dnf']), flush=True)
        print('              ON points no clean support-<=2 leaf covers: %s'
              % (datums[n]['hard_on_points_no_clean_leaf'] or 'none'), flush=True)

        # ================= the class builds =================
        print('CLASS BUILD n=%d (base leaves L=%d):' % (n, L_base), flush=True)
        cen_depth = census_plain(base_lw, S_DEPTH, 'depth', log)
        cen_depth['leaves'] = base_leaves

        # the plain min-size lookup (mask -> min size in the DagGate class,
        # within the depth census's levels 1..%d) - used for the notref
        # ref-free datum
        ordm = np.argsort(cen_depth['all_masks'], kind='stable')
        _sorted_masks = cen_depth['all_masks'][ordm]
        _sorted_sizes = cen_depth['all_sizes'][ordm]

        def plain_min_size(m):
            pos = int(np.searchsorted(_sorted_masks, np.uint32(m & 0xFFFFFFFF)))
            if pos < _sorted_masks.size and \
                    int(_sorted_masks[pos]) == (int(m) & 0xFFFFFFFF):
                return int(_sorted_sizes[pos])
            return None

        cen_notref = census_notref(base_lw, N_IN, S_NOTREF, plain_min_size)
        print('  notref: %d canonical forms -> %d distinct words, by min size '
              '%s, notref-in-minrep %d, notref-only (no plain form) %d'
              % (cen_notref['counts']['canonical_forms_enumerated'],
                 cen_notref['counts']['distinct_words'],
                 cen_notref['counts']['words_by_min_size'],
                 cen_notref['counts']['words_with_notref_in_minrep'],
                 cen_notref['counts']['notref_only_words_no_plain_form']),
              flush=True)
        support_cens = {}
        for w in W_LIST:
            lv_w, _ww = build_leaves(n, inputs, N_IN, w)
            lw_w = [m for _, _, m in lv_w]
            cen_w = census_plain(lw_w, S_SUPPORT, 'support-w%d' % w, log)
            cen_w['leaves'] = lv_w
            support_cens[w] = cen_w

        cen_depth_builds[n] = cen_depth['counts']
        notref_builds[n] = cen_notref['counts']
        support_builds[n] = {w: support_cens[w]['counts'] for w in W_LIST}

        # ================= the self-checks (zero mismatches or exit 1) ======
        # (a) every leaf x every input: the scalar tt/patIdx eval == the fired bit
        mism = 0
        for S, tt, m in base_leaves:
            for i in range(N_IN):
                row = 0
                for w in S:
                    row = (row << 1) | int(inputs[i][w])
                if bool(tt[row]) != bool((m >> i) & 1):
                    mism += 1
        # (b) the T table re-derived (the head load check)
        tmism = 0
        for x in inputs:
            t = parse_prefix(x)
            want = (1 if satisfiable(t) else 0) if t is not None else 0
            if T[x] != want:
                tmism += 1
        # (c) the closure rep-OR checks are inside census_plain (per level);
        # here: the nested-vs-closure set-equality checks
        xchk = {}
        xchk['depth'] = closure_crosscheck(cen_depth, cen_depth['lw_arr'], log,
                                           'depth')
        for w in W_LIST:
            xchk['support-w%d' % w] = closure_crosscheck(
                support_cens[w], support_cens[w]['lw_arr'], log,
                'support-w%d' % w)
        # (d) the notref scalar cross-check on sampled words
        rng = np.random.default_rng(977)
        nmism = 0
        nsampled = 0
        word_items = list(cen_notref['words'].items())
        for _ in range(2000):
            m, e = word_items[int(rng.integers(len(word_items)))]
            P, Ct, ob = e['rep']
            gates, outs = build_circuit_notref((P, Ct, ob), base_leaves)
            ok = True
            for i in range(N_IN):
                x = inputs[i]
                vv = []
                for g in gates:
                    if g['kind'] == 'leaf':
                        S, tt, _ = base_leaves[g['li']]
                        row = 0
                        for w in S:
                            row = (row << 1) | int(x[w])
                        vv.append(1 if tt[row] else 0)
                    else:
                        vv.append(1 - vv[g['target']])
                want = 1 if any(vv[o] for o in outs) else 0
                if bool((int(m) >> i) & 1) != bool(want):
                    ok = False
                    break
            if not ok:
                nmism += 1
            nsampled += 1
        # (e) the notref closure constraint: every complement's target is a
        # valid gate position in P (DagWfN's strictly-earlier analogue)
        clo_mism = 0
        for m, e in cen_notref['words'].items():
            P, Ct, ob = e['rep']
            if any(t >= len(P) for t in Ct):
                clo_mism += 1
        ok_all = (mism == 0 and tmism == 0 and nmism == 0 and clo_mism == 0 and
                  all(cen_depth['levels'][k]['rep_or_mismatches'] == 0
                      for k in range(len(cen_depth['levels']))) and
                  all(support_cens[w]['levels'][k]['rep_or_mismatches'] == 0
                      for w in W_LIST
                      for k in range(len(support_cens[w]['levels']))))
        checks[n] = {'leaf_eval_mismatches': mism, 'head_T_mismatches': tmism,
                     'closure_crosschecks': xchk,
                     'rep_or_mismatches': {
                         'depth': [cen_depth['levels'][k]['rep_or_mismatches']
                                   for k in range(len(cen_depth['levels']))],
                         **{'support-w%d' % w:
                            [support_cens[w]['levels'][k]['rep_or_mismatches']
                             for k in range(len(support_cens[w]['levels']))]
                            for w in W_LIST}},
                     'notref_sampled_words': nsampled,
                     'notref_scalar_mismatches': nmism,
                     'notref_closure_mismatches': clo_mism,
                     'ok': ok_all}
        print('SELF-CHECK n=%d: leaves %d x %d inputs: %d mismatches | head-T: '
              '%d | closure-vs-nested: %s | notref %d sampled words: %d scalar '
              'mismatches, %d closure mismatches -> %s' % (
                  n, len(base_leaves), N_IN, mism, tmism, xchk,
                  nsampled, nmism, clo_mism, 'OK' if ok_all else 'FAILED'),
              flush=True)
        if not ok_all:
            sys.exit(1)

        # ================= the rungs =================
        def plain_rung_masks(cen, s):
            sel = cen['all_sizes'] <= s
            return cen['all_masks'][sel], cen['all_reps'][sel]

        def notref_rung_masks(cen, s):
            ms, rs, szs = [], [], []
            for m, e in sorted(cen['words'].items()):
                if e['size'] <= s:
                    ms.append(m)
                    rs.append(e['rep'])
                    szs.append(e['size'])
            return (np.array(ms, dtype=np.uint32), rs,
                    np.array(szs, dtype=np.int32))

        rungs = []
        # ---- piece 2: the DEPTH extension (s=4,5 at the banked encoding)
        for s in (4, 5):
            lv = cen_depth['levels'][s - 1]
            scope = ('the banked DagGate class at s=%d; the level-%d stratum '
                     'is %s' % (s, s, lv['mode']))
            rungs.append(('depth', 'dag5h-depth', s, cen_depth, 'plain', scope,
                          'the DEPTH extension (piece 2): the census\'s '
                          'enumeration scope extended past the banked <=3-gate '
                          'rungs'))
        # ---- piece 3: the NOTREF census (s=1..3)
        for s in (1, 2, 3):
            rungs.append(('notref', 'dag5n-notref', s, cen_notref, 'notref',
                          'the Block5o DagGateN class at s=%d (exhaustive over '
                          'the (P, C, outs) forms)' % s,
                          'the NOT-extended census (piece 3): the notref '
                          'gates\' inclusion - the polarity discipline\'s rows'))
        # ---- piece 4: the SUPPORT fragments (w=1,2,3, s=1..3)
        for w in W_LIST:
            for s in (1, 2, 3):
                lv = support_cens[w]['levels'][s - 1]
                scope = ('the support-%d DagGate class at s=%d; the level-%d '
                         'stratum is %s' % (w, s, s, lv['mode']))
                rungs.append(('support-w%d' % w, 'dag5h-w%d' % w, s,
                              support_cens[w], 'plain', scope,
                              'the SUPPORT variation (piece 4): the support-w '
                              'fragment\'s resistance row'))

        for cls_key, cls_tag, s, cen, kind, scope, note in rungs:
            if kind == 'plain':
                if cen['levels'][s - 1]['mode'] == 'unavailable':
                    print('RUNG SKIPPED (n=%d, %s, s=%d): the stratum '
                          'unavailable - %s' % (n, cls_tag, s, scope),
                          flush=True)
                    continue
                masks, reps = plain_rung_masks(cen, s)
                leaves_c = cen['leaves']

                def rep_of(r, _reps=reps):
                    return tuple(int(v) for v in _reps[r] if v >= 0)

                def build_circ(rep, _leaves=leaves_c):
                    return build_circuit_plain(rep, _leaves)

                # the canonical plain reps ARE ref-free: the word's ref-free
                # minimal size = its own min size = the circuit's gate count
                def refree_of(m, ng):
                    return ng
                sizes_note = {str(lv['k']): lv['new']
                              for lv in cen['levels'] if lv['k'] <= s}
            else:
                masks, rep_list, szs = notref_rung_masks(cen, s)
                reps = rep_list

                def rep_of(r, _reps=reps):
                    return _reps[r]

                def build_circ(rep, _leaves=base_leaves):
                    return build_circuit_notref(rep, _leaves)

                def refree_of(m, ng, _f=plain_min_size):
                    return _f(m)
                sizes_note = dict(cen['counts']['words_by_min_size'])
            cc = {'masks_in_rung': int(masks.size),
                  'words_by_min_size': sizes_note,
                  'note': note, 'scope': scope}
            r = run_rung(n, cls_tag, s, masks, rep_of, build_circ, refree_of,
                         inputs, T, Tarr, N_IN, scope, cc)
            r['self_checks'] = checks[n]
            runs.append(r)
            print_detail(r)
            print('   (%s)' % note, flush=True)

    # ---- the printed per-rung table ----
    print()
    print('FINAL TABLE (the per-(class, rung) verdicts; sh-s / sh-g / sh-n = '
          'cover events with')
    print('           strict / graph sharing / a notref gate; sav = the savings '
          'seen in covers')
    print('           (inf = ref-free impossible); EX = the class scope '
          '(E = exact, S = sampled))')
    hdr = (' n  class            s  exact verdict                                    '
           '|A|   nu*   masks  covs sh-s sh-g sh-n  sav  EX')
    print(hdr)
    print('-' * len(hdr))
    for r in runs:
        sav = set()
        for ev in r['cover_events']:
            for v in ev['savings_in_cover']:
                sav.add(v)
        sav_s = ('-' if not sav else
                 ','.join(('inf' if v is None else str(v)) for v in sorted(
                     sav, key=lambda v: (v is not None, v if v is not None else 0))))
        print(' %2d %-16s %2d  %-5s %-44s %3d %5s %6d  %4d %4d %4d %4d  %-5s %s' % (
            r['n'], r['class'], r['s'],
            'yes' if r['class_exact'] else 'NO',
            (r['verdict'] or '?')[:44], len(r['A']),
            '-' if r['nu'] is None else r['nu'],
            r['class_census']['masks_in_rung'], r['cover_events_total'],
            r['sharing_in_covers']['cover_events_with_strict_sharing'],
            r['sharing_in_covers']['cover_events_with_graph_sharing'],
            r['sharing_in_covers']['cover_events_with_notref'],
            sav_s, 'E' if r['class_exact'] else 'S'))

    # ---- the summary (the pieces' receipts, answered as data) ----
    print()
    print('SUMMARY (the per-class rows; the reading is EMPIRICAL - filter rows '
          'for the frontier\'s')
    print('        pieces 2-4, never a proof)')
    for n in n_list:
        rs = [r for r in runs if r['n'] == n]
        for cls in sorted({r['class'] for r in rs}):
            sp = [r for r in rs if r['class'] == cls]
            wit = [(r['s'], r['nu']) for r in sp
                   if r['verdict'].startswith('WITNESS')]
            col = [(r['s'], len(r['A'])) for r in sp
                   if r['verdict'].startswith('COLLAPSE')]
            nrs = [r['s'] for r in sp
                   if r['verdict'].startswith('NO-RESOLUTION')]
            print('  n=%d %-13s: WITNESS at %s | COLLAPSE at %s | '
                  'no-resolution at %s' % (
                      n, cls, wit or 'none', col or 'none', nrs or 'none'))
        nref_rows = [r for r in rs
                     if r['sharing_in_covers']['cover_events_with_notref']]
        if nref_rows:
            tot_nw = sum(ev['notref_gates_in_cover'] for r in nref_rows
                         for ev in r['cover_events'])
            nonly = sum(ev['notref_only_words_in_cover'] for r in nref_rows
                        for ev in r['cover_events'])
            print('  n=%d NOTREF in covers: rows %s | notref gates in covers '
                  '%d | notref-only words in covers %d' % (
                      n, [(r['class'], r['s']) for r in nref_rows], tot_nw,
                      nonly))
        else:
            print('  n=%d NOTREF in covers: never (no cover used a notref '
                  'gate)' % n)
        sh_any = [r for r in rs
                  if r['sharing_in_covers']['cover_events_with_strict_sharing']]
        print('  n=%d STRICT sharing in covers: %s' % (
            n, [(r['class'], r['s']) for r in sh_any] or
            'never (the canonical reps are ref-free; the syntactic ref-sharing '
            'structures are absorbed - the banked dag_sweep receipts)'))
    print()
    print('PIECES\' READING (empirical):')
    for n in n_list:
        rs = [r for r in runs if r['n'] == n]
        d = [r for r in rs if r['class'] == 'dag5h-depth']
        if d:
            if all(r['verdict'].startswith('WITNESS') and r['class_exact']
                   for r in d):
                reading2 = 'HOLD (WITNESS at every depth rung, class-exact)'
            elif any(r['verdict'].startswith('COLLAPSE') for r in d):
                reading2 = 'BREAK (a COLLAPSE row: the deeper budget saves it)'
            elif any(not r['class_exact'] for r in d):
                reading2 = ('extend with a SAMPLED-scope row - the validity '
                            'label governs')
            else:
                reading2 = 'mixed (see the rows)'
            print('  piece 2 (DEPTH, n=%d): %s | %s' % (
                n, reading2, [(r['s'], r['verdict'][:30]) for r in d]))
        nt = [r for r in rs if r['class'] == 'dag5n-notref']
        if nt:
            print('  piece 3 (NOTREF, n=%d): the notref class\'s new words '
                  '(the complements) %s the covers; the rows %s' % (
                      n, ('ENTER' if any(
                          r['sharing_in_covers']['cover_events_with_notref']
                          for r in nt) else 'never enter'),
                      [('s=%d' % r['s'], r['verdict'][:30]) for r in nt]))
        for w in W_LIST:
            sw = [r for r in rs if r['class'] == 'dag5h-w%d' % w]
            if sw:
                print('  piece 4 (SUPPORT w=%d, n=%d): %s' % (
                    w, n, [('s=%d' % r['s'], r['verdict'][:30]) for r in sw]))

    # ---- the bank ----
    bank = {'meta': {
        'instrument': 'dag_census_ext.py - the DAG-class census extension: the '
                      'receipts\' instrument for the frontier\'s pieces 2-4 '
                      '(the DAG legs\' resistance rows per window/budget/class)',
        'bank_status': {
            'block5h': ('LANDED and USED as the banked encoding, mirrored: '
                        'DagGate = leaf(MidRich) | ref(Nat) (the leaf is the '
                        'flat truth-table form, the banked midEvalR/patIdx row '
                        'convention MSB-first over the list order; a ref is a '
                        'pure alias, dagGateVal_ref); Ac0Dag = the gates + the '
                        'outs (an arbitrary in-bounds list), the eval the top '
                        'OR over outs, dagSize = the gate count'
                        if b5h_landed else 'NOT LANDED at instrument time'),
            'block5o': ('LANDED and USED as the NOT-extended encoding, read '
                        'and reconciled before the run: DagGateN = leaf | '
                        'ref j | notref j (dagGateValN: leaf -> midEvalR, ref '
                        '-> f j, notref -> !(f j) - the notref\'s content '
                        'beyond the ref is exactly Bool.not, ZERO bits: B5O '
                        'notref_val_flip, notref_eighth_operator); DagWfN = '
                        'every ref/notref k at gate i has k < i; dagSizeN = '
                        'the gate count (the notref counted ONCE, the CHEAP '
                        'composition); Ac0DagN = the gates + the outs, '
                        'evalDagN = the top OR over outs'
                        if b5o_landed else 'NOT LANDED at instrument time')},
        'extensions': {
            'piece2_depth': ('the banked DagGate class at s=4,5 - the '
                             'census\'s enumeration scope extended; a ref is '
                             'a pure alias, so the class word at <= s gates '
                             '= the OR of <= s leaf fired-sets'),
            'piece3_notref': ('the Block5o DagGateN class at s=1..3 - the '
                              'honest cost model: a notref\'s target value '
                              'must be an EARLIER GATE\'s value (DagWfN), so '
                              'the positive of every complement is itself a '
                              'gate; outs select any subset; the canonical '
                              'form (P, C, outs) with cost |P|+|C|'),
            'piece4_support': ('the support-w fragments (w=1,2,3) of the '
                               'banked DagGate class at s=1..3 - the per-w '
                               'rows (w=2 is the banked leaf space, re-run '
                               'for the in-instrument comparison)')},
        'windows': n_list,
        'enumeration_scope': (
            'every class-word census is EXACT AS A SET at every recorded rung '
            'via the closure construction (the exact-size-k stratum = {m | '
            'lw[l] : m in the exact-(k-1) stratum, l not in rep(m)}; the '
            'coverage argument is in the instrument docstring; every stored '
            'rep is re-verified vector-wise OR-of-rep-leaves == mask at build '
            'time, and the strata are checked for set equality against a '
            'nested tuple enumeration wherever affordable). The per-stratum '
            'canonical TUPLE counts at s >= 4 are stated as the formulas '
            'C(L,s), not enumerated; the stored reps are the first-derived '
            'canonical tuples, not the lex-min over all s-tuples. If a level '
            'hits CAP_MASKS = %d distinct words, that level is SAMPLED at the '
            'stated rate and every rung standing on it is flagged: its '
            'COLLAPSE (if any) stays a valid class-member datum, its WITNESS '
            'is labeled OVER-SAMPLE (a packing bound over a subset of the '
            'class is NOT class-valid). The notref census is EXHAUSTIVE at '
            's <= 3 at both windows' % CAP_MASKS),
        'class_builds': {str(n): {
            'depth': cen_depth_builds[n],
            'notref': notref_builds[n],
            'support': support_builds[n]} for n in n_list},
        'banked_tau_lit': {
            'source': 'record/data/tau_lit_census_rerun.json',
            'values': tau,
            'reading': ('the {AND2, OR2, NOT} literal-leaf basis context; the '
                        'resistance question tested here is about the ERRS '
                        '(does the certificate resist the class), not about '
                        'SAT_n expressibility')},
        'sat_datums': {str(n): datums[n] for n in n_list},
        'window_limits': (
            'n = 4 (16 inputs) and n = 5 (32 inputs); the base leaf support '
            '<= 2 (the support fragments cap at their w); the gate counts as '
            'per rung (depth to %d, notref and support to %d); the classes '
            'enumerated exactly at the stated scope. Everything below the '
            'window (larger n, deeper still, larger supports, nonuniform '
            'certificates, any asymptotic reading) is OUT OF SCOPE. The LP/'
            'MILP values are solver-trusted at this tier'
            % (S_DEPTH, S_NOTREF)),
        'honesty': ('FILTER instrument: the empirical receipts for the '
                    'frontier\'s pieces 2-4, never a proof; the '
                    'loop-generated covers are a sample of the (F)-pairs, '
                    'not all of them. A rung that fails is a banked negative. '
                    'The resistance question tested is about the ERRS. NO P '
                    'vs NP claim and NO P != NP claim anywhere here or '
                    'downstream'),
        'self_checks': {str(n): checks[n] for n in n_list},
        'runtime_total_s': round(time.perf_counter() - _t_all0, 1),
    }, 'runs': runs}
    os.makedirs(RECD, exist_ok=True)
    out_path = os.path.join(RECD, 'dag_census_ext.json')
    with open(out_path, 'w', encoding='utf-8') as f:
        json.dump(bank, f, indent=1, default=str)
    print()
    print('JSON banked: %s (%d runs)' % (out_path, len(runs)))
    print()
    print('HONESTY: these are FILTER rows for the frontier\'s pieces 2-4 - '
          'per-(class, rung) EMPIRICAL')
    print('data, never a proof; the class enumeration is exact ONLY at this '
          'tiny window and the')
    print('stated scope (the sampled strata are flagged, their WITNESS '
          'verdicts over-sample).')
    print('A rung that fails is a banked negative. No P vs NP claim anywhere.')
    print('total runtime: %.1fs' % (time.perf_counter() - _t_all0))
    sys.exit(0)


if __name__ == '__main__':
    main()
