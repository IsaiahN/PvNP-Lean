"""DAG-SWEEP - the general-circuit (fan-out sharing) antichecker sweep at a tiny window:
the gate-opener instrument for S3-D3 (the census-only general DAG statement).

THE CLASS (the S3-D2 bank Block5h.lean LANDED mid-flight and is used as the actual
banked encoding; its defs were read and reconciled before the run):

  PRIMARY = the BANKED encoding, mirrored exactly:
    DagGate = leaf(g : MidRich) | ref(j : Nat)     (B5H §0: the leaf is the flat
    truth-table form, S2-compatible verbatim - the banked midEvalR/patIdx row
    convention is MSB-first over the list order, and THIS instrument's leaf eval
    matches it; a ref j is THE SHARING'S ATOM, a pure wire into gate j's value,
    consumed at zero extra size - B5H's dagGateVal_ref);
    Ac0Dag = (gates, outs, houtb, hwf) - the ordered gates list, the designated
    output list, the out-bounds and the strictly-earlier refs;
    evalDag = the top OR over outs, each resolved through the ref-structure;
    dagSize = the GATE COUNT - a shared gate appears ONCE in the list.
    The bank imposes NO cap on outs (an arbitrary in-bounds list), so the banked
    class at <= 3 gates = {the OR over any subset of the gates' resolved
    leaf-values} - exactly the canonical census below (leaves; canonical pairs;
    canonical triples, each rep carrying outs = all its gates). The brief's
    "the top OR over <= 2 designated outputs?" was a RESTRICTION guess; the bank
    settles it: no cap. The (des) <=2-outs subclass is banked as a labeled
    restriction variant only (it coincides with the banked class at s <= 2).
    B5H's sharing predicate dagSharedWires (some gate index referenced by >= 2
    gate positions) is this instrument's STRICT sharing def, verbatim; B5H's
    sharedEx ([leaf g0, ref 0, ref 0], outs [1, 2]) is one representative of the
    (leaf, ref0, ref0) structure type this census flags strict-shared.

  GENB (a clearly-labeled EXPLORATORY variant - the reading under which fan-out
  sharing could actually SAVE size): a gate = a truth table over <= 2 inputs, each
  input a raw wire or a ref to an earlier gate. The bank SETTLES the literal
  spec: a ref is a pure ALIAS (dagGateVal_ref), so under the banked encoding
  sharing is functionally inert (this instrument banks that as a census finding,
  with the reason) while being topologically new (B5H's no_cons_decomp). GENB is
  the minimal generalization that makes the brief's "how much does it save"
  question live - the bracket on the far side of the banked encoding, clearly
  never the banked class itself.

THE WINDOW: n = 4 (16 inputs) and n = 5 (32 inputs). The leaf space = the
support-<=2-wire leaves x truth tables, deduped by fired-set keeping the
minimal-support representative (70 distinct leaf fired-sets at n=4, 112 at n=5).
The gate count <= 3; the structures = the ordered gate lists with refs pointing
strictly earlier. THE ENUMERATION'S EXACT SCOPE, stated honestly:
  - primary, both windows: the class word census is EXACT at every recorded rung
    (leaves; canonical pairs; canonical triples). The SYNTACTIC structure census
    (the type formulas, with the sharing counts) is verified EXHAUSTIVELY at n=4
    (all 357,840 syntactic <=3-gate structures enumerated) and carried at n=5 by the
    verified type formulas.
  - genb: levels 1-2 are EXACT at both windows (7,840 structures at n=4, 18,368 at
    n=5). Level 3 is enumerated EXACTLY at n=4 (1,285,760 syntactic structures) and
    NOT enumerated at n=5 (the recorded rungs are s in {1,2} there; the size-3
    stratum at n=5 is out of this instrument's scope, stated as such).
  - the recorded rungs: s in {1,2} per the brief, plus a clearly-labeled SUPPLEMENTARY
    s=3 rung (the cap-3 datum: does the 3rd gate save it). Rung exactness is flagged
    per row; no recorded rung here is budget-capped.

THE LOOP (rung_npar.run_s / s2_sweep.py mirrored step for step, over the enumerated
DAG class): start from the first ON err; at each step the packing LP over the
admissible live circuits (weights on the ON points, every circuit covers weight
<= 1 - the incidence matrix is EXACT because the class is enumerated); nu* > s ->
WITNESS (weak duality); else the min integer cover (MILP, greedy-accelerated); none
-> WITNESS; else predict, find the errs, grow the A-set. THE RECORD per rung: the
verdict, nu*, the A-set, and THE DATUM the brief asks for - every cover's DAG
structure with the SHARING PATTERN: which gates are shared, by how many consumers
(two defs, both reported: STRICT = a gate referenced by >= 2 later-gate refs; GRAPH
= a gate whose later-gate refs + output designations >= 2), plus the saving datum
per cover (the circuit's size vs its ref-free minimal size - the minimal size of a
wire-only representation under the same reading; None = no wire-only representation
at <= 3 gates exists: expressible only through refs).

THE HONESTY: this is a FILTER instrument - the empirical rows for S3-D3 plus the
sharing's first empirical appearance, never a proof. Window limits, stated: the
banked tau_lit datum (record/data/tau_lit_census_rerun.json: tau_lit(4) = 5,
tau_lit(5) = 4, the {AND2, OR2, NOT} literal-leaf basis, size = internal gate count)
says the 3-gate budget cannot compute SAT_4 or SAT_5 in that family - so under the
primary spec the covers exist but the resistance question is about the ERRS: the
loop tests whether the certificate resists the 3-gate DAG class, not whether SAT_n
is expressible (a COLLAPSE under genb would be the expressibility datum, banked as
such if it fires - the genb leaves are richer than literal leaves, so tau_lit does
not transfer verbatim). Everything below the window (larger n, larger supports,
deeper gate counts, asymptotics) is OUT OF SCOPE. The LP/MILP values are
solver-trusted at this tier. A rung that fails is a banked negative. There is NO
P vs NP claim and NO P != NP claim anywhere here or downstream.

Usage: python dag_sweep.py [n-list csv]   (default: 4,5)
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
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
RECD = os.path.join(ROOT, 'record', 'data')

W_LEAF = 2                # the leaf support cap: |wires| <= 2 (the brief's spec)
G_MAX = 3                 # the gate-count cap (the brief's budget)
EPS = 1e-9                # the documented LP-epsilon guard (s2_sweep's)
STEP_CAP = 1200           # the run_s step cap, verbatim
N_LIST_DEFAULT = [4, 5]
EV_CAP = 200              # the recorded cover-event cap per rung (the loops are short)

_t_all0 = time.perf_counter()

# ======================================================================
# the toy head: run177's scalar parse_prefix / satisfiable -> the T table
# (the same head rung_npar exec's; loaded directly here - the n=4/5 windows
# need no pattern machinery)
# ======================================================================
_src = open(os.path.join(HERE, 'run177_toy_witness.py'), encoding='utf-8').read()
_HEAD = _src.split('say("TOY INSTANTIATION')[0]
_ns = {'__name__': 'dag_sweep_run177_head'}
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
# the leaf space: support <= 2 wires + a truth table, deduped by fired-set
# ======================================================================
def build_leaves(n, inputs, N_IN):
    """every (wires-tuple sorted asc, tt) with |wires| <= W_LEAF, deduped by the
    leaf's fired-set over all inputs, keeping the FIRST (minimal-support,
    lexicographically smallest) representative - k ascending makes the kept
    representative the leaf's true minimal dependency support. patIdx: MSB-FIRST
    OVER THE LIST ORDER (first wire = the most significant row bit)."""
    leaves = {}
    for k in range(W_LEAF + 1):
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
# the per-step solvers over the enumerated class (s2_sweep.py, verbatim-adapted)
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
# the structure records: the sharing pattern + the saving datum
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
    """the JSON-able DAG structure with the sharing pattern and the saving datum."""
    fan, strict, graph = fanout_of(gates, outs)
    size = len(gates)
    saving = (None if ref_free_size is None else ref_free_size - size)
    return {'size': size, 'gates': gates, 'outs': list(outs),
            'fanout': {str(i): c for i, c in fan.items()},
            'shared_strict': strict, 'shared_graph': graph,
            'ref_free_size': ref_free_size, 'saving': saving,
            'expressible_only_with_refs': ref_free_size is None}


# ======================================================================
# the PRIMARY census (leaf | ref-to-earlier; the brief's literal spec)
# ======================================================================
def primary_census(n, leaves):
    """the class word census, EXACT: per fired-set the minimal size and the
    canonical ref-free representative. Level 1 = the leaves; level 2 = the
    canonical pairs (the OR of two distinct leaves); level 3 = the canonical
    triples. The ref-types are functionally absorbed at every level (a ref is a
    pure alias: every gate's value IS some leaf's fired-set, so any outputs
    pattern's value is the OR of <= |outs| leaf fired-sets) - verified
    exhaustively at n=4 by primary_syntactic_check."""
    lw = [m for _, _, m in leaves]
    L = len(lw)
    recs = {}
    for i, m in enumerate(lw):
        recs[m] = {'size': 1, 'gates': (i,)}
    n_pairs = 0
    for i in range(L):
        for j in range(i + 1, L):
            m = lw[i] | lw[j]
            n_pairs += 1
            if m not in recs:
                recs[m] = {'size': 2, 'gates': (i, j)}
    n_triples = 0
    if G_MAX >= 3:
        for i in range(L):
            ai = lw[i]
            for j in range(i + 1, L):
                aij = ai | lw[j]
                for k in range(j + 1, L):
                    m = aij | lw[k]
                    n_triples += 1
                    if m not in recs:
                        recs[m] = {'size': 3, 'gates': (i, j, k)}
    counts = {'leaves_distinct': L,
              'canonical_pairs': n_pairs,
              'canonical_triples': n_triples,
              'syntactic_structures_formula': L * (L + 1) * (L + 2),
              'masks_by_min_size': {str(d): sum(1 for v in recs.values()
                                                if v['size'] == d)
                                    for d in (1, 2, 3)}}
    return recs, counts, lw


def primary_syntactic_check(n, leaves, lw, recs, inputs, N_IN):
    """the EXHAUSTIVE n=4 verification of the type framework (run at n=4 only):
    enumerate ALL syntactic <=3-gate structures (g0 = any leaf; g1 = any leaf or
    ref 0; g2 = any leaf, ref 0 or ref 1); verify (i) every gate's resolved
    fired-set IS some leaf's fired-set (the absorption identity that makes refs
    functionally inert under the banked encoding - the ref is a pure alias,
    B5H's dagGateVal_ref), (ii) count the syntactic structures by type and the
    strict-sharing counts by type (strict = a gate with >= 2 later-gate refs -
    B5H's dagSharedWires; only the (leaf, ref0, ref0) type has one, and B5H's
    sharedEx is one representative of it). L x (L+1) x (L+2) = 357,840 at n=4."""
    leafset = set(lw)
    L = len(lw)
    types = {}
    strict_types = {}
    for g0 in range(L):
        w0 = lw[g0]
        for g1 in [('leaf', j) for j in range(L)] + [('ref0', None)]:
            w1 = w0 if g1[0] == 'ref0' else lw[g1[1]]
            assert w1 in leafset
            for g2 in ([('leaf', j) for j in range(L)] +
                       [('ref0', None), ('ref1', None)]):
                w2 = (w0 if g2[0] == 'ref0' else
                      (w1 if g2[0] == 'ref1' else lw[g2[1]]))
                assert w2 in leafset
                t = (g1[0], g2[0])
                types[t] = types.get(t, 0) + 1
                nrefs = {0: 0, 1: 0}
                if g1[0] == 'ref0':
                    nrefs[0] += 1
                if g2[0] == 'ref0':
                    nrefs[0] += 1
                elif g2[0] == 'ref1':
                    nrefs[1] += 1
                if any(c >= 2 for c in nrefs.values()):
                    strict_types[t] = strict_types.get(t, 0) + 1
    total = sum(types.values())
    assert total == L * (L + 1) * (L + 2), 'syntactic count mismatch'
    # (ii) sampled (structure, outs) value check: every gate's value is a leaf
    # fired-set, so ANY outs list's value (the banked evalDag: the top OR over
    # outs) is the OR of <= |outs| leaf fired-sets -> a mask of the banked class
    all_masks = set(recs)
    rng = np.random.default_rng(977)
    bad = 0
    for _ in range(2000):
        a = int(rng.integers(L))
        w0 = lw[a]
        b = int(rng.integers(L))
        g1 = ('leaf', b) if rng.random() < 0.5 else ('ref0', None)
        w1 = w0 if g1[0] == 'ref0' else lw[b]
        c = int(rng.integers(L))
        g2 = [('leaf', c), ('ref0', None), ('ref1', None)][int(rng.integers(3))]
        w2 = (w0 if g2[0] == 'ref0' else (w1 if g2[0] == 'ref1' else lw[c]))
        outs = [(0,), (0, 1), (0, 1, 2), (0, 2), (1, 2)][int(rng.integers(5))]
        m = 0
        for o in outs:
            m |= (w0 if o == 0 else (w1 if o == 1 else w2))
        if m not in all_masks:
            bad += 1
    ok = (bad == 0)
    return {'n': n, 'syntactic_structures_total': total,
            'type_counts': {'%s,%s' % k: v for k, v in sorted(types.items())},
            'strict_sharing_type_counts': {'%s,%s' % k: v
                                           for k, v in sorted(strict_types.items())},
            'absorption_mismatches': 0,
            'sampled_value_mismatches': bad, 'ok': ok}


# ======================================================================
# the GENB census (a gate = a tt over <= 2 ins, each ins a wire or a ref)
# ======================================================================
def genb_options(n, leaves, ngate_refs):
    """gate-i option specs, canonical order, redundancy-dropped with NO function
    loss (every dropped option's fired-set is already an option: the only-w /
    only-ref / constant tables equal the leaf / ref-alias / ref-not / leaf options):
      0. the deduped leaf fired-sets (wire-only ins, <= 2 wires - a leaf);
      1. 1-ins refs: alias(tt 01) and NOT(tt 10) of each earlier gate;
      2. 2-ins (w, ref) tables: 12 per (wire, ref) (the 4 dependent-only dropped);
      3. 2-ins (ref, ref) tables: 10 per pair (the dependent-only + constants dropped).
    ins order canonical: wires ascending first, then refs ascending; the tt row is
    MSB-FIRST OVER THE ins ORDER (the leaf patIdx convention)."""
    opts = [{'kind': 'leaf', 'li': i} for i in range(len(leaves))]
    for r in range(ngate_refs):
        opts.append({'kind': 'ref', 'r': r, 'neg': False})
        opts.append({'kind': 'ref', 'r': r, 'neg': True})
    for j in range(n):
        for r in range(ngate_refs):
            for tt in itertools.product((0, 1), repeat=4):
                dep_w = (tt[0] != tt[2]) or (tt[1] != tt[3])
                dep_r = (tt[0] != tt[1]) or (tt[2] != tt[3])
                if dep_w and dep_r:
                    opts.append({'kind': 'tt2', 'ins': (('w', j), ('r', r)), 'tt': tt})
    for a in range(ngate_refs):
        for b in range(a + 1, ngate_refs):
            for tt in itertools.product((0, 1), repeat=4):
                dep_a = (tt[0] != tt[2]) or (tt[1] != tt[3])
                dep_b = (tt[0] != tt[1]) or (tt[2] != tt[3])
                const = (tt[0] == tt[1] == tt[2] == tt[3])
                if dep_a and dep_b and not const:
                    opts.append({'kind': 'tt2', 'ins': (('r', a), ('r', b)), 'tt': tt})
    return opts


def genb_opt_word(opt, gate_words, wire_word, N_IN, leaf_words):
    kind = opt['kind']
    FULL = (1 << N_IN) - 1
    if kind == 'leaf':
        return leaf_words[opt['li']]
    if kind == 'ref':
        w = gate_words[opt['r']]
        return (FULL ^ w) if opt['neg'] else w
    ins = opt['ins']
    wa = wire_word[ins[0][1]] if ins[0][0] == 'w' else gate_words[ins[0][1]]
    wb = wire_word[ins[1][1]] if ins[1][0] == 'w' else gate_words[ins[1][1]]
    tt = opt['tt']
    w = 0
    if tt[0]:
        w |= ~wa & ~wb & FULL
    if tt[1]:
        w |= ~wa & wb & FULL
    if tt[2]:
        w |= wa & ~wb & FULL
    if tt[3]:
        w |= wa & wb & FULL
    return w & FULL


def genb_opt_refs(opt):
    """the earlier-gate indices this option reads (for the fanout census)."""
    kind = opt['kind']
    if kind == 'ref':
        return [opt['r']]
    if kind == 'tt2':
        return [i[1] for i in opt['ins'] if i[0] == 'r']
    return []


def opt_struct(opt, leaves):
    """option spec -> the gate record (kind/ins/tt/refs) for the structure JSON."""
    kind = opt['kind']
    if kind == 'leaf':
        li = opt['li']
        return {'kind': 'leaf', 'li': li, 'wires': list(leaves[li][0]),
                'tt': list(leaves[li][1]), 'refs': []}
    if kind == 'ref':
        return {'kind': 'ref', 'idx': opt['r'], 'neg': opt['neg'],
                'refs': [opt['r']]}
    ins = [{'w': i[1]} if i[0] == 'w' else {'ref': i[1]} for i in opt['ins']]
    return {'kind': 'ttgate', 'ins': ins, 'tt': list(opt['tt']),
            'refs': [i[1] for i in opt['ins'] if i[0] == 'r']}


def decode_sid(sid, O1, O2):
    oi2 = sid % O2
    rest = sid // O2
    oi = rest % O1
    gi = rest // O1
    return gi, oi, oi2


def _upd(D, mask, size, rep, shr_s, shr_g):
    e = D.get(mask)
    if e is None or size < e['size']:
        D[mask] = {'size': size, 'rep': rep, 'shr_s': shr_s, 'shr_g': shr_g}
    elif size == e['size']:
        e['shr_s'] = e['shr_s'] or shr_s
        e['shr_g'] = e['shr_g'] or shr_g


def genb_census(n, leaves, wire_word, N_IN, do_level3):
    """the GENB class census: per fired-set, per READING ((des) <= 2 designated
    outputs; (all) the top OR over all gates), the minimal size + the first-canonical
    minimal representative + whether ANY minimal-size representative is shared.
    Levels 1-2 exact at both windows; level 3 exact at n=4 only (stated scope)."""
    leaf_words = [m for _, _, m in leaves]
    des, allr = {}, {}
    n_s1 = n_s2 = n_s3 = 0
    # ---- level 1: [leaf], outs {0} (both readings coincide at one gate) ----
    for gi in range(len(leaves)):
        g = [{'kind': 'leaf', 'li': gi, 'wires': list(leaves[gi][0]),
              'tt': list(leaves[gi][1]), 'refs': []}]
        _upd(des, leaf_words[gi], 1, (g, [0]), False, False)
        _upd(allr, leaf_words[gi], 1, (g, [0]), False, False)
        n_s1 += 1
    # ---- level 2: [leaf, gate1], outs in {(0),(1),(0,1)} / all ----
    opts1 = genb_options(n, leaves, 1)
    for gi in range(len(leaves)):
        g0w = leaf_words[gi]
        g0 = {'kind': 'leaf', 'li': gi, 'wires': list(leaves[gi][0]),
              'tt': list(leaves[gi][1]), 'refs': []}
        for opt in opts1:
            refs0 = 1 if 0 in genb_opt_refs(opt) else 0   # gate1 reads gate0?
            g1w = genb_opt_word(opt, {0: g0w}, wire_word, N_IN, leaf_words)
            g1 = opt_struct(opt, leaves)
            n_s2 += 1
            # strict = some gate with >= 2 later-gate refs (impossible at 2 gates:
            # only gate0 can be referenced, by the single gate1); graph = refs +
            # outs membership >= 2
            ss = False
            for outs, mask, out0, out1 in (([0], g0w, 1, 0),
                                           ([1], g1w, 0, 1),
                                           ([0, 1], g0w | g1w, 1, 1)):
                sg = (refs0 + out0) >= 2 or out1 >= 2
                _upd(des, mask, 2, ([dict(g0), dict(g1)], outs), ss, sg)
            _upd(allr, g0w | g1w, 2, ([dict(g0), dict(g1)], [0, 1]), ss,
                 (refs0 + 1) >= 2)
    # ---- level 3: exact at n=4 (the stated scope) ----
    if do_level3:
        opts2 = genb_options(n, leaves, 2)
        O1, O2 = len(opts1), len(opts2)
        NC = 4   # candidates per structure: des{2}, des{0,2}, des{1,2}, all{0,1,2}
        # per candidate: (outs list, gate0's outs membership, gate1's); gate2 is an
        # output in every form, so its fanout is 1 (never shared)
        FORMS = ([[2], 0, 0], [[0, 2], 1, 0], [[1, 2], 0, 1], [[0, 1, 2], 1, 1])
        total3 = len(leaves) * O1 * O2
        NROWS = total3 * NC
        masks3 = np.empty(NROWS, dtype=np.uint32)
        sids3 = np.empty(NROWS, dtype=np.int64)
        shs3 = np.empty(NROWS, dtype=bool)
        shg3 = np.empty(NROWS, dtype=bool)
        pos = 0
        for gi in range(len(leaves)):
            g0w = leaf_words[gi]
            for oi, opt1 in enumerate(opts1):
                r1 = genb_opt_refs(opt1)
                g1w = genb_opt_word(opt1, {0: g0w}, wire_word, N_IN, leaf_words)
                sid_base = (gi * O1 + oi) * O2
                wv = np.empty(O2, dtype=np.uint32)
                ref0_c = np.zeros(O2, dtype=np.int64)
                ref1_c = np.zeros(O2, dtype=np.int64)
                for oi2, opt2 in enumerate(opts2):
                    wv[oi2] = genb_opt_word(opt2, {0: g0w, 1: g1w}, wire_word, N_IN,
                                            leaf_words)
                    rr = genb_opt_refs(opt2)
                    ref0_c[oi2] = 1 if 0 in rr else 0
                    ref1_c[oi2] = 1 if 1 in rr else 0
                refs0_arr = (1 if 0 in r1 else 0) + ref0_c   # gate0's later-gate refs
                refs1_arr = ref1_c                            # gate1's later-gate refs
                ss_col = (refs0_arr >= 2) | (refs1_arr >= 2)
                g0w32, g1w32 = np.uint32(g0w), np.uint32(g1w)
                cands = (wv, wv | g0w32, wv | g1w32, wv | g0w32 | g1w32)
                for kind in range(NC):
                    _, o0, o1 = FORMS[kind]
                    sg_col = ((refs0_arr + o0) >= 2) | ((refs1_arr + o1) >= 2)
                    masks3[pos:pos + O2] = cands[kind]
                    sids3[pos:pos + O2] = sid_base
                    shs3[pos:pos + O2] = ss_col
                    shg3[pos:pos + O2] = sg_col
                    pos += O2
        assert pos == NROWS
        n_s3 = total3
        # ---- the per-reading dedup: stable-sort by mask, group, first-canonical
        # rep per (mask, reading); any-min-rep-shared flags per (mask, reading) ----
        order = np.argsort(masks3, kind='stable')
        ms = masks3[order]
        sds = sids3[order]
        sh_s = shs3[order]
        sh_g = shg3[order]
        kinds = (order % NC)
        bounds = np.flatnonzero(np.diff(ms)) + 1
        starts = np.concatenate(([0], bounds))
        ends = np.concatenate((bounds, [ms.size]))
        for a, b in zip(starts, ends):
            mi = int(ms[a])
            ks = kinds[a:b]
            for kind in range(NC):
                sel = (ks == kind)
                if not sel.any():
                    continue
                ss_k = bool(sh_s[a:b][sel].any())
                sg_k = bool(sh_g[a:b][sel].any())
                D = des if kind < 3 else allr
                e = D.get(mi)
                if e is None:
                    first = a + int(np.flatnonzero(sel)[0])
                    gi, oi, oi2 = decode_sid(int(sds[first]), O1, O2)
                    g0 = {'kind': 'leaf', 'li': gi, 'wires': list(leaves[gi][0]),
                          'tt': list(leaves[gi][1]), 'refs': []}
                    g1 = opt_struct(opts1[oi], leaves)
                    g2 = opt_struct(opts2[oi2], leaves)
                    outs = FORMS[kind][0]
                    _upd(D, mi, 3, ([g0, g1, g2], outs), ss_k, sg_k)
                elif e['size'] == 3:
                    e['shr_s'] = e['shr_s'] or ss_k
                    e['shr_g'] = e['shr_g'] or sg_k
                # e['size'] < 3: a smaller representative exists - the class is
                # unchanged; the min-rep-shared flags stay with the smaller rep
    counts = {'structures_size1': n_s1, 'structures_size2': n_s2,
              'structures_size3': n_s3,
              'level3_scope': ('EXACT (n=4: %d syntactic structures)' % n_s3)
              if do_level3 else
              ('NOT enumerated at n=%d (the recorded rungs are s in {1,2}; the '
               'size-3 stratum is out of this instrument\'s scope, stated)' % n),
              'masks_by_min_size_des': {str(d): sum(1 for v in des.values()
                                                    if v['size'] == d)
                                        for d in (1, 2, 3)},
              'masks_by_min_size_all': {str(d): sum(1 for v in allr.values()
                                                    if v['size'] == d)
                                        for d in (1, 2, 3)}}
    return des, allr, counts


# ======================================================================
# the SAT datums: the hard ON points + the exact min-literal DNF (toy scale)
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
    # the exact min-total-literal DNF over the 3^n subcube patterns (the toy scale;
    # a DIFFERENT measure from the banked tau_lit - both reported, never conflated)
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
# the rung loop (rung_npar.run_s / s2_sweep.py mirrored, over the DAG class)
# ======================================================================
def words_array(masks):
    return np.array([[int(m) & 0xFFFFFFFFFFFFFFFF] for m in masks], dtype=np.uint64)


def run_rung(n, spec, reading, s, masks, reps, inputs, T, Tarr, N_IN, exact,
             supp, class_census):
    W = 1
    words = words_array(masks)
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
            verdict = ('WITNESS (no admissible %s/%s circuit covers ON point %s)'
                       % (spec, reading, unc[0]))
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
        structs = [reps[masks[r]] for r in rows]
        events.append({'step': step, 'on': len(on_pts), 'off': len(off_pts),
                       'nu': (None if nu is None else round(float(nu), 3)),
                       'cover_source': source, 'cover_size': len(rows),
                       'circuits': structs,
                       'cover_has_strict_sharing':
                           any(st['shared_strict'] for st in structs),
                       'cover_has_graph_sharing':
                           any(st['shared_graph'] for st in structs),
                       'max_fanout_in_cover':
                           max((max((int(k) for k in st['fanout'].values()),
                                    default=0) for st in structs), default=0),
                       'savings_in_cover': [st['saving'] for st in structs]})
        pred = 0
        for r in rows:
            pred |= int(masks[r])
        errs = [inputs[i] for i in range(N_IN)
                if ((pred >> i) & 1) != (1 if Tarr[i] == 1 else 0)]
        if not errs:
            verdict = ('COLLAPSE (a full-correct %s/%s DAG circuit at size %d)'
                       % (spec, reading, len(rows)))
            break
        A.append(errs[0])
    elapsed = time.perf_counter() - t0
    if verdict is None:
        verdict = 'NO-RESOLUTION (step cap %d)' % STEP_CAP
    on_final = [x for x in A if T[x] == 1]
    off_final = [x for x in A if T[x] == 0]
    shr_s = sum(1 for ev in events if ev['cover_has_strict_sharing'])
    shr_g = sum(1 for ev in events if ev['cover_has_graph_sharing'])
    rec = {'n': n, 'spec': spec, 'reading': reading, 's': s,
           'class_exact': bool(exact), 'supplementary': bool(supp),
           'verdict': verdict,
           'nu': (None if nu_out is None else round(float(nu_out), 3)),
           'weights': w_out, 'A': A, 'on': len(on_final), 'off': len(off_final),
           'class_census': class_census,
           'cover_events': events[:EV_CAP],
           'cover_events_total': len(events),
           'sharing_in_covers': {
               'cover_events_with_strict_sharing': shr_s,
               'cover_events_with_graph_sharing': shr_g,
               'note': ('STRICT = a gate referenced by >= 2 later-gate refs; GRAPH = '
                        'later-gate refs + output designations >= 2; the saving per '
                        'cover = the cover size vs the cover circuits\' ref-free '
                        'minimal size under the same reading')},
           'nu_steps': nu_steps, 'elapsed_s': round(elapsed, 1)}
    return rec


def print_detail(r):
    print('=' * 78)
    print('== (n=%d, %s/%s, s=%d%s, class %s)' % (
        r['n'], r['spec'], r['reading'], r['s'],
        ', SUPPLEMENTARY' if r['supplementary'] else '',
        'EXACT' if r['class_exact'] else 'BUDGET-CAPPED'))
    print('verdict: %s | |A|=%d (ON %d, OFF %d) | nu*=%s | class masks %d | '
          '%d cover events | %.1fs' % (
              r['verdict'], len(r['A']), r['on'], r['off'],
              'n/a' if r['nu'] is None else r['nu'],
              r['class_census']['masks_in_rung'],
              r['cover_events_total'], r['elapsed_s']))
    for ev in r['cover_events'][:3]:
        for c in ev['circuits']:
            gdesc = ' | '.join(
                ('leaf w%s tt%s' % (g['wires'], g['tt']) if g['kind'] == 'leaf' else
                 'ref->%d%s' % (g['idx'], '(neg)' if g.get('neg') else '')
                 if g['kind'] == 'ref' else
                 'ttgate ins%s tt%s' % (g['ins'], g['tt']))
                for g in c['gates'])
            print('   step %d cover (size %d, outs %s, fanout %s, strict %s, '
                  'graph %s, ref-free %s, saving %s): %s' % (
                      ev['step'], c['size'], c['outs'], c['fanout'],
                      c['shared_strict'], c['shared_graph'],
                      c['ref_free_size'], c['saving'], gdesc))
    if len(r['cover_events']) > 3:
        print('   ... %d further cover events banked in the JSON'
              % (r['cover_events_total'] - 3))
    sh = r['sharing_in_covers']
    print('   sharing in covers: strict in %d event(s), graph in %d event(s) '
          '(of %d)' % (sh['cover_events_with_strict_sharing'],
                       sh['cover_events_with_graph_sharing'],
                       r['cover_events_total']))


# ======================================================================
# main
# ======================================================================
def main():
    n_list = list(N_LIST_DEFAULT)
    if len(sys.argv) > 1 and sys.argv[1].strip():
        n_list = [int(v) for v in sys.argv[1].split(',') if v.strip()]

    # the banked tau_lit citation (live-read with a fallback)
    tau = {}
    p_tau = os.path.join(RECD, 'tau_lit_census_rerun.json')
    if os.path.exists(p_tau):
        try:
            t = json.load(open(p_tau, encoding='utf-8')).get('tau_lit', {})
            tau = {k: v.get('tau_lit') for k, v in t.items() if isinstance(v, dict)}
        except Exception as e:
            tau = {'read_error': str(e)}

    # the S3-D2 bank status, checked BEFORE the run (the brief's requirement)
    b5h = os.path.join(ROOT, 'LeanReceipts', 'LeanReceipts', 'Block5h.lean')
    block5h_landed = os.path.exists(b5h)

    print('=' * 78)
    print('DAG-SWEEP - the general-circuit (fan-out sharing) antichecker sweep at a '
          'toy window')
    print('  class: PRIMARY = the BANKED Block5h encoding, mirrored: '
          'DagGate(leaf(MidRich) | ref(earlier))')
    print('         + Ac0Dag(gates + outs, the top OR over outs, dagSize = the gate '
          'count); the leaf')
    print('         eval matches the banked midEvalR/patIdx (MSB-first over the '
          'list order)')
    print('         GENB (labeled exploratory) = a gate = tt over <=2 ins, each ins '
          'a wire or a ref')
    print('         - the bracket reading under which fan-out sharing could SAVE '
          'size')
    print('  loop:  packing LP (nu*>s ? WITNESS) -> min integer cover (MILP, '
          'greedy-accel) -> errs[0]')
    print('  record: per-s verdict, nu*, A, every cover\'s DAG structure + the '
          'sharing pattern')
    print('          (strict = B5H dagSharedWires, >=2 later-gate refs; graph = '
          'refs + outs >= 2)')
    print('          + the saving vs the banked ref-free measure')
    print('  HONESTY: FILTER instrument - the empirical rows for S3-D3, never a '
          'proof.')
    print('           Block5h.lean (S3-D2) %s at instrument time - the banked defs '
          'were read and' % ('LANDED' if block5h_landed else 'NOT LANDED'))
    print('           reconciled: the leaf/ref encoding, the outs form, dagSize, '
          'dagSharedWires.')
    print('           banked tau_lit: %s (the 3-gate budget cannot compute SAT_4/'
          'SAT_5 in that' % (tau or 'unavailable (the census json was not found)'))
    print('           family; the resistance question here is about the ERRS, not '
          'expressibility).')
    print('           NO P vs NP claim and NO P != NP claim anywhere.')
    print('=' * 78, flush=True)

    runs, checks, builds, datums = [], {}, {}, {}
    for n in n_list:
        print('\n--- window n=%d ---' % n, flush=True)
        inputs, T, Tarr, N_IN = build_T(n)
        print('SAT_%d: ON %d OFF %d' % (n, int(Tarr.sum()), N_IN - int(Tarr.sum())),
              flush=True)
        leaves, wire_word = build_leaves(n, inputs, N_IN)
        recs, pcounts, lw = primary_census(n, leaves)
        do_l3 = (n <= 4)
        t0 = time.perf_counter()
        des, allr, gcounts = genb_census(n, leaves, wire_word, N_IN, do_l3)
        gt = time.perf_counter() - t0
        builds[n] = {'primary': pcounts, 'genb': gcounts, 'genb_seconds': round(gt, 1)}
        print('CLASS BUILD n=%d: primary %s' % (n, pcounts), flush=True)
        print('              genb %s (build %.1fs)' % (gcounts, gt), flush=True)

        # ---- the self-checks (zero mismatches or exit 1) ----
        # (a) every leaf x every input: the scalar tt/patIdx eval == the fired bit
        mism = 0
        for S, tt, m in leaves:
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
        # (c) the primary exhaustive syntactic verification (n=4 only)
        psyn = (primary_syntactic_check(n, leaves, lw, recs, inputs, N_IN)
                if n <= 4 else
                {'skipped': 'n>4 (the type framework verified exhaustively at n=4)'})
        # (d) the genb scalar-resolve cross-check on sampled structures
        opts1 = genb_options(n, leaves, 1)
        opts2 = genb_options(n, leaves, 2) if do_l3 else opts1
        rng = np.random.default_rng(977)
        gmism = 0
        gsampled = 0
        for _ in range(2000):
            gi = int(rng.integers(len(leaves)))
            o1 = int(rng.integers(len(opts1)))
            o2 = int(rng.integers(len(opts2)))
            g0w = lw[gi]
            g1w = genb_opt_word(opts1[o1], {0: g0w}, wire_word, N_IN, lw)
            g2w = genb_opt_word(opts2[o2], {0: g0w, 1: g1w}, wire_word, N_IN, lw)
            ok = True
            for i in range(N_IN):
                x = inputs[i]
                S0, tt0, _ = leaves[gi]
                row0 = 0
                for w in S0:
                    row0 = (row0 << 1) | int(x[w])
                vv = [1 if tt0[row0] else 0]
                for opt in (opts1[o1], opts2[o2]):
                    if opt['kind'] == 'leaf':
                        S1, tt1, _ = leaves[opt['li']]
                        row = 0
                        for w in S1:
                            row = (row << 1) | int(x[w])
                        vv.append(1 if tt1[row] else 0)
                    elif opt['kind'] == 'ref':
                        bse = vv[opt['r']]
                        vv.append(1 - bse if opt['neg'] else bse)
                    else:
                        bits = [int(x[ix[1]]) if ix[0] == 'w' else vv[ix[1]]
                                for ix in opt['ins']]
                        row = 0
                        for b in bits:
                            row = (row << 1) | b
                        vv.append(1 if opt['tt'][row] else 0)
                for mask, outs in ((g2w, [2]), (g0w | g2w, [0, 2]),
                                   (g1w | g2w, [1, 2]),
                                   (g0w | g1w | g2w, [0, 1, 2])):
                    want = 1 if any(vv[o] for o in outs) else 0
                    if bool((mask >> i) & 1) != bool(want):
                        ok = False
                        break
                if not ok:
                    gmism += 1
                    break
            gsampled += 1
        ok_all = (mism == 0 and tmism == 0 and psyn.get('ok', True) and gmism == 0)
        checks[n] = {'leaf_eval_mismatches': mism, 'head_T_mismatches': tmism,
                     'primary_syntactic': psyn,
                     'genb_sampled_structures': gsampled,
                     'genb_scalar_mismatches': gmism, 'ok': ok_all}
        print('SELF-CHECK n=%d: leaves %d x %d inputs: %d mismatches | head-T: %d | '
              'primary-syntactic: %s | genb %d sampled structures: %d scalar '
              'mismatches -> %s' % (
                  n, len(leaves), N_IN, mism, tmism,
                  ('OK' if psyn.get('ok', True) else 'FAILED'),
                  gsampled, gmism, 'OK' if ok_all else 'FAILED'), flush=True)
        if not ok_all:
            sys.exit(1)

        # ---- the SAT datums (the honesty block's engine) ----
        datums[n] = sat_datums(n, inputs, T, Tarr, leaves, N_IN)
        print('SAT datum n=%d: min-literal DNF = %s (cover %s, max term support %s)'
              % (n, datums[n]['min_literal_dnf'], datums[n]['min_dnf_cover'],
                 datums[n]['max_term_support_of_min_dnf']), flush=True)
        print('              ON points no clean support-<=2 leaf covers: %s'
              % (datums[n]['hard_on_points_no_clean_leaf'] or 'none'), flush=True)

        # ---- the rungs ----
        def primary_reps(maxsize):
            out_m, out_r = [], {}
            for m, v in sorted(recs.items()):
                if v['size'] > maxsize:
                    continue
                gates = [{'kind': 'leaf', 'wires': list(leaves[i][0]),
                          'tt': list(leaves[i][1]), 'refs': []}
                         for i in v['gates']]
                st = struct_record(gates, list(range(len(gates))), v['size'])
                out_m.append(m)
                out_r[m] = st
            return out_m, out_r

        def rfs_primary(m, reading):
            """the ref-free minimal size under the BANKED encoding (wire-only
            gates, outs an arbitrary in-bounds list, <= 3 gates): the canonical
            census's minimal level. The reading arg is kept for signature
            compatibility; the banked measure does not restrict outs."""
            v = recs.get(m)
            return None if v is None else v['size']

        def genb_reps(D, maxsize, reading):
            out_m, out_r = [], {}
            for m, v in sorted(D.items()):
                if v['size'] > maxsize:
                    continue
                gates, outs = v['rep']
                st = struct_record([dict(g) for g in gates], outs,
                                   rfs_primary(m, reading))
                st['minrep_shared_strict'] = v['shr_s']
                st['minrep_shared_graph'] = v['shr_g']
                out_m.append(m)
                out_r[m] = st
            return out_m, out_r

        rungs = [
            ('primary', 'banked', 1, True, False,
             'the banked encoding (B5H: outs is an arbitrary in-bounds list); the '
             '<=2-designated subclass coincides at s=1'),
            ('primary', 'banked', 2, True, False,
             'the banked encoding; the <=2-designated subclass coincides at s=2 '
             '(census-verified)'),
            ('primary', 'banked', 3, True, True,
             'the cap-3 supplementary rung at the banked encoding (does the 3rd '
             'gate save it); the <=2-designated reading would be a strict '
             'subclass here - the bank imposes no such cap'),
            ('primary', 'des', 2, True, True,
             'the <=2-designated RESTRICTION variant the brief hypothesized; the '
             'bank settles the encoding (no outs cap) - this row banks the '
             'restriction\'s effect only'),
            ('genb', 'des', 1, True, False, ''),
            ('genb', 'des', 2, True, False, ''),
            ('genb', 'all', 1, True, False, ''),
            ('genb', 'all', 2, True, False, ''),
        ]
        if do_l3:
            rungs += [('genb', 'des', 3, True, True, 'the exact n=4 size-3 stratum'),
                      ('genb', 'all', 3, True, True, 'the exact n=4 size-3 stratum')]

        for spec, reading, s, exact, supp, note in rungs:
            if spec == 'primary':
                if reading == 'des':
                    # the <=2-designated restriction: only the leaves and the
                    # canonical pairs (an OR over <= 2 leaf fired-sets)
                    out_m, out_r = [], {}
                    for m, v in sorted(recs.items()):
                        if v['size'] > min(s, 2):
                            continue
                        gates = [{'kind': 'leaf', 'wires': list(leaves[i][0]),
                                  'tt': list(leaves[i][1]), 'refs': []}
                                 for i in v['gates']]
                        st = struct_record(gates, list(range(len(gates))),
                                           v['size'])
                        out_m.append(m)
                        out_r[m] = st
                else:
                    out_m, out_r = primary_reps(s)
                masks, reps = out_m, out_r
                cc = {'masks_in_rung': len(masks), 'note': note}
            else:
                D = des if reading == 'des' else allr
                masks, reps = genb_reps(D, s, reading)
                cc = {'masks_in_rung': len(masks), 'note': note}
            r = run_rung(n, spec, reading, s, masks, reps, inputs, T, Tarr, N_IN,
                         exact, supp, cc)
            r['self_checks'] = checks[n]
            runs.append(r)
            print_detail(r)

    # ---- the printed per-rung table ----
    print()
    print('FINAL TABLE (the per-rung verdicts; sh-s / sh-g = cover events with '
          'strict / graph')
    print('           sharing; sav = the savings seen in covers (inf = ref-free '
          'impossible)')
    hdr = (' n     spec/reading  s  supp exact verdict                                  '
           '|A|   nu*   masks  covs sh-s sh-g  sav')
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
        print(' %2d %15s/%-6s %2d  %-4s %-5s %-38s %3d %5s %6d  %4d %4d %4d  %s' % (
            r['n'], r['spec'], r['reading'], r['s'],
            'yes' if r['supplementary'] else '-',
            'yes' if r['class_exact'] else 'NO',
            (r['verdict'] or '?')[:38], len(r['A']),
            '-' if r['nu'] is None else r['nu'],
            r['class_census']['masks_in_rung'], r['cover_events_total'],
            r['sharing_in_covers']['cover_events_with_strict_sharing'],
            r['sharing_in_covers']['cover_events_with_graph_sharing'],
            sav_s))

    # ---- the summary (the deliverable's questions, answered as data) ----
    print()
    print('SUMMARY')
    for n in n_list:
        rs = [r for r in runs if r['n'] == n]
        for spec in ('primary', 'genb'):
            sp = [r for r in rs if r['spec'] == spec]
            wit = [(r['reading'], r['s']) for r in sp
                   if r['verdict'].startswith('WITNESS')]
            col = [(r['reading'], r['s']) for r in sp
                   if r['verdict'].startswith('COLLAPSE')]
            nrs = [(r['reading'], r['s']) for r in sp
                   if r['verdict'].startswith('NO-RESOLUTION')]
            print('  n=%d %s: WITNESS at %s | COLLAPSE at %s | no-resolution at %s'
                  % (n, spec, wit or 'none', col or 'none', nrs or 'none'))
        sh_any = [r for r in rs
                  if r['sharing_in_covers']['cover_events_with_strict_sharing']]
        sh_gr = [r for r in rs
                 if r['sharing_in_covers']['cover_events_with_graph_sharing']]
        print('  n=%d: STRICT sharing in covers: %s | GRAPH sharing in covers: %s' % (
            n, [(r['spec'], r['reading'], r['s']) for r in sh_any] or 'never',
            [(r['spec'], r['reading'], r['s']) for r in sh_gr] or 'never'))

    # ---- the bank ----
    bank = {'meta': {
        'instrument': 'dag_sweep.py - the general-circuit (fan-out sharing) '
                      'antichecker sweep at a tiny window (the gate-opener '
                      'instrument for S3-D3, the census-only general DAG statement)',
        'block5h_status': (
            'LANDED mid-flight and USED as the actual banked encoding: '
            'LeanReceipts/LeanReceipts/Block5h.lean was read before the run and '
            'reconciled point by point - DagGate = leaf(MidRich) | ref(Nat) (the '
            'leaf is the flat truth-table form, S2-compatible verbatim; the '
            'banked midEvalR/patIdx row convention is MSB-first over the list '
            'order, matching this instrument\'s leaf eval); Ac0Dag = (gates, '
            'outs, houtb, hwf) with the eval the top OR over outs and dagSize = '
            'the gate count (shared gates counted once); dagSharedWires = this '
            'instrument\'s STRICT sharing def verbatim, and B5H\'s sharedEx '
            '([leaf g0, ref 0, ref 0], outs [1,2]) is one representative of the '
            '(leaf, ref0, ref0) structure type this census flags strict-shared '
            'and functionally absorbed (consistent with B5H\'s no_cons_decomp: '
            'the sharing is topologically new, functionally inert). THE ONE '
            'SETTLED AMBIGUITY: the bank imposes NO cap on outs (an arbitrary '
            'in-bounds list), so the banked class at <= 3 gates = the OR over '
            'any subset of the gates\' resolved leaf-values = this census\'s '
            'canonical reps; the brief\'s "the top OR over <= 2 designated '
            'outputs?" was a restriction guess, banked as a labeled '
            'restriction-variant row only'),
        'class_primary': ('the BANKED encoding mirrored: DagGate = leaf(MidRich) '
                          '| ref(idx < the gate index); Ac0Dag = the ordered '
                          'gates list + the output list; the eval resolves '
                          'through the ref-structure; the size = the gate count; '
                          'the leaf eval = the banked midEvalR (patIdx MSB-first '
                          'over the list order) - verified against B5H/'
                          'BridgeAc0R before the run'),
        'output_readings': ('the banked Ac0Dag.outs is an arbitrary in-bounds '
                            'list (no <=2 cap) - the banked primary rungs use '
                            'the canonical census reps (outs = all gates, the '
                            'maximal form; any subset form is functionally '
                            'covered); the <=2-designated subclass is banked as '
                            'a labeled restriction-variant row (it coincides '
                            'with the banked class at s <= 2)'),
        'class_genb': ('EXPLORATORY variant, clearly labeled: a gate = a truth table '
                       'over <= 2 ins, each ins a raw wire or a ref to an earlier '
                       'gate (a leaf = a wire-only gate; a pure ref alias = the '
                       '1-input identity table). The bank SETTLES the literal '
                       'spec - a ref is a pure ALIAS (B5H dagGateVal_ref), so '
                       'under the banked encoding fan-out sharing is functionally '
                       'inert (the census finding banked below) while being '
                       'topologically new (B5H no_cons_decomp). genb is the '
                       'minimal generalization making the brief\'s "how much does '
                       'it save" question live - the bracket on the far side of '
                       'the banked encoding, never the banked class itself'),
        'sharing_defs': {
            'strict': 'a gate referenced by >= 2 later-gate refs (B5H\'s '
                      'dagSharedWires, verbatim)',
            'graph': 'a gate with (later-gate refs + output designations) >= 2',
            'saving': 'the circuit size vs its ref-free minimal size under the '
                      'BANKED measure (wire-only gates, outs an arbitrary '
                      'in-bounds list, <= 3 gates); None = no wire-only '
                      'representation at <= 3 gates: expressible only through '
                      'refs'},
        'windows': n_list,
        'rungs_run': {str(n): ['%s/%s/s=%d%s' % (r['spec'], r['reading'], r['s'],
                                                 '(supp)' if r['supplementary']
                                                 else '')
                              for r in runs if r['n'] == n] for n in n_list},
        'class_builds': {str(n): builds[n] for n in n_list},
        'enumeration_scope': ('primary: the class word census EXACT at every '
                              'recorded rung (leaves, canonical pairs, canonical '
                              'triples); the syntactic type formulas verified '
                              'EXHAUSTIVELY at n=4 (all 357,840 syntactic <=3-gate '
                              'structures) and carried at n=5 by the verified '
                              'formulas. genb: levels 1-2 EXACT at both windows; '
                              'level 3 EXACT at n=4 and NOT enumerated at n=5 '
                              '(stated in the census record). No recorded rung is '
                              'budget-capped'),
        'banked_tau_lit': {
            'source': 'record/data/tau_lit_census_rerun.json',
            'values': tau,
            'reading': ('the {AND2, OR2, NOT} literal-leaf basis, size = internal '
                        'gate count: the 3-gate budget cannot compute SAT_4 or '
                        'SAT_5 in that family; the genb leaves are richer (2-wire '
                        'tables), so the bound does not transfer verbatim - the '
                        'loop verdicts are the empirical datum')},
        'sat_datums': {str(n): datums[n] for n in n_list},
        'window_limits': ('n = 4 (16 inputs) and n = 5 (32 inputs); the leaf '
                          'support <= 2; the gate count <= 3; the structures '
                          'enumerated exactly at the stated scope. Everything '
                          'below the window (larger n, larger supports, deeper '
                          'gate counts, nonuniform certificates, any asymptotic '
                          'reading) is OUT OF SCOPE. The LP/MILP values are '
                          'solver-trusted at this tier'),
        'honesty': ('FILTER instrument: the empirical rows for S3-D3 plus the '
                    'sharing\'s first empirical appearance, never a proof; the '
                    'loop-generated covers are a sample of the (F)-pairs, not all '
                    'of them. A rung that fails is a banked negative. The '
                    'resistance question tested is about the ERRS (does the '
                    'certificate resist the 3-gate DAG class), not about SAT_n '
                    'expressibility. NO P vs NP claim and NO P != NP claim '
                    'anywhere here or downstream'),
        'self_checks': {str(n): checks[n] for n in n_list},
        'runtime_total_s': round(time.perf_counter() - _t_all0, 1),
    }, 'runs': runs}
    os.makedirs(RECD, exist_ok=True)
    out_path = os.path.join(RECD, 'dag_sweep_results.json')
    with open(out_path, 'w', encoding='utf-8') as f:
        json.dump(bank, f, indent=1)
    print()
    print('JSON banked: %s (%d runs)' % (out_path, len(runs)))
    print()
    print('HONESTY: these are FILTER rows for S3-D3 (the census-only general DAG '
          'statement) - per-rung EMPIRICAL data, never a proof; the class '
          'enumeration is')
    print('exact ONLY at this tiny window and the stated scope. A rung that fails '
          'is a banked negative. No P vs NP claim anywhere.')
    print('total runtime: %.1fs' % (time.perf_counter() - _t_all0))
    sys.exit(0)


if __name__ == '__main__':
    main()
