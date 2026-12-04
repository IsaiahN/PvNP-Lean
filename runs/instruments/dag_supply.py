r"""DAG-SUPPLY - Piece A of the SelDag breakdown (seldag_breakdown.json,
piece_A_load_1_supply_datum): the DAG-class supply check.

THE OBLIGATION IT MEASURES (the breakdown's F3 restatement, certified by
certInvDag_extend's own proof term): the one-clause load 1'

    CertInvDag s w n cert -> exists p, p notin cert /\ p.length = n /\
      (forall c, dagSize c = s+1 -> defeatsDag cert c -> evalDag c p <> satOfBits p)

i.e. does SOME fresh entering point p carry the misclassification over EVERY
cert-correct (s+1)-gate DAG circuit.  By the function-identity F1 (a DAG
circuit's function = the flat OR of its reachable MidRich leaves = an OR-
function; sharing and dead gates are representational only) the cert-correct
size-(s+1) DAG functions = the <=(s+1)-leaf OR-functions correct on cert -
EXACTLY the corrected census's class, so the check below runs at the
OR-function level and transfers to the DAG class exactly (the padding
closure: every class member lifts to an exactly-(s+1)-gate DAG by dead
gates; every DAG's function is a class member).

THE THREE CHECKS (the spec's items a/b/c):

(a) THE ARBITRARY-P SWEEP at the census windows (n = 6/8, s = 1..3, the
    ENTERING cert form = A[:-1], the certificate the FINAL-STEP cover is
    certified against): for EVERY candidate point p of the full input space,
    the err-frac of the cert-correct pair class at p.  The class = the
    PADDED x SINGLE pair class (rest = the deduped <=s OR-functions, head =
    the single-gate functions) whose combined functions = the <=(s+1)
    OR-functions EXACTLY (split a minimal rep's leaf list: one leaf is the
    head, the other <= s leaves are the rest).  Verdict per candidate p:
      MISCLASSAT-LIKE  - every cert-correct pair errs at p (dodge = 0);
      ERRSCHOICE-LIKE  - some cert-correct pair errs at p (errs > 0);
      NEITHER          - no cert-correct pair errs at p.
    SUPPLIED at the rung iff SOME FRESH point (p not in cert) is
    MISCLASSAT-LIKE (err-frac 1.000).  Points IN cert are flagged and never
    supply data (F-A4: every cert-correct pair is correct AT p by
    definition).  Computed by the banked exact fire-set/SOS machinery
    (intersection_correct.py, imported verbatim) with the analysis points =
    the WHOLE input space - the cross product is never materialized.

(b) THE TRACK'S OWN w=1 A5-WINDOW RUN: n = 8, the A5 window (A5 =
    01000000/00000000/10000000/10100000/10100100, the n=8 rung set), the
    entering candidate = the loop's errs point 10100000, the leaf class
    restricted to support <= 1 (build_class(8, w=1, s_max=3) - SMALLER than
    the census's w=2 head pool, which is exactly why the rung-1
    NOT-SUPPLIED verdict must be re-checked here before it is banked as the
    wall).  TWO cert readings, both banked and labeled:
      A5-CENSUS-PREFIX (primary) - cert = A5[:3], the banked (8,1) ENTERING
        certificate the FINAL-STEP cover is certified against (p = A5[3]
        fresh; ties to the banked census datum at the same window);
      A5-FOUR-EXCL-P (secondary) - cert = A5's four points excluding the
        entering candidate (the literal 'A5's four points' reading with p
        fresh).
    At w=1 the whole pair class is SMALL, so this run is BRUTE-FORCE
    EXACT: every cert-correct pair materialized, every point's err/dodge
    counted directly, the dodgers at the entering point NAMED at their
    member structures.  Run at s = 1..3 (F-A1 asks for the s >= 2 dodgers).

(c) THE FUNCTION-IDENTITY CROSS-CHECK per window: (i) the class lists'
    function premise - EVERY deduped member's stored word recomputed from
    its representative gates' flat OR (vectorized, exhaustive); (ii) the
    base-convention check - every base gate's mask recomputed from
    (wires, tt) by the banked midEvalR row convention (gate_mask,
    MSB-first over the list order); (iii) SAMPLED syntactic DAG circuits
    WITH refs (sharing) and dead gates (unreferenced leaves): resolved-OR
    over outs == flat OR of the reachable leaves (F1), the semantic
    evalDag (per-point midEvalR resolution) == the function mask bits at
    the cert points and sampled points, and the function's MEMBERSHIP in
    the deduped census class (when the reachable-leaf count is within the
    enumerated s_max scope; else skipped and counted, never a mismatch);
    (iv) the LIFTING direction - sampled deduped members lifted to
    exactly-(s+1)-gate DAGs by dead-leaf padding, function and
    cert-correctness unchanged.  Zero mismatches or exit 1.

THE FILTER (the honesty per sample): per census rung and variant, the
banked seeded subsample (300 x 300 pairs, seed 493) brute-forced against
the machinery at the entering point + a seeded point subset, plus the
BLOCK checks (the top compatible (rest-group, head-group) blocks
materialized) - intersection_correct.py's filter_check imported verbatim.
At the w=1 window the filter is the full materialization itself.

BANKING: record/data/dag_supply.json - per rung the candidate-p sweep's
verdicts (the supplied points NAMED), the A5-window's datum, the
cross-check.  Vacuity rule banked: an empty class (N = 0) is VACUOUS under
Lean's empty quantification, never a supply datum (F-A3).

THE HONESTY: a FILTER instrument at the census scope; exact ONLY at this
tiny window (n = 6/8, w <= 2, s <= 3, the class enumerated and deduped by
OR-function; the (8,2)/(8,3) SINGLE cells' verdicts are exact over the
enumerated class).  Out of window: Lean's MisclassAt/DagRep quantifiers
over ALL MidRich/Ac0Dag (any support, any size), larger n, asymptotics.
A rung that fails is a banked negative (F-A1/F-A2 name the wall; the
dodgers are named).  The verdicts feed Piece C's window-wise discharge;
they are window data, not proofs.  **There is NO P = NP claim and NO
P != NP claim of any kind here or downstream.  NO P vs NP claim
anywhere.**

Usage: python dag_supply.py
"""
import os
import sys
import json
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from s2_sweep import build_class
# the banked pair-class machinery, verbatim (the corrected census's own
# functions - the sweep extends their ANALYSIS-POINT list to the whole
# input space; nothing in them is changed)
from intersection_correct import (sat_of_bits, gate_mask, col_bits,
                                  pool_pipeline, sos_superset, scatter,
                                  pair_class_counts, filter_check,
                                  member_struct, fmt_pt)

ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
ROW_PATH = os.path.join(ROOT, 'record', 'data', 's2_sweep_results.json')
BANK_PATH = os.path.join(ROOT, 'record', 'data', 'intersection_correct.json')
OUT_PATH = os.path.join(ROOT, 'record', 'data', 'dag_supply.json')

SUBSIDE = 300          # the FILTER subsample side (the bank's discipline)
SUBSEED = 493          # the banked seed
DAG_SEED = 512         # the spawn run's seed (the sampled DAG cross-check)
N_DAG_SAMPLES = 1200   # sampled syntactic DAG circuits per (window, s)
N_SEM_POINTS = 48      # sampled semantic-eval points per sampled DAG
N_LIFT_SAMPLES = 300   # sampled lifting checks per (window, s)
N_BLOCK_CHECKS = 6     # materialized compatible blocks per variant (the bank's count)

A5 = ['01000000', '00000000', '10000000', '10100000', '10100100']
A5_P = '10100000'      # the loop's errs point - the entering candidate


def die(msg):
    print('MISMATCH: %s' % msg, flush=True)
    sys.exit(1)


# ----------------------------------------------------------------------
# the sampled DAG circuits (Block5h's encoding mirrored: DagGate =
# leaf(MidRich) | ref(earlier), Ac0Dag = gates + outs, evalDag = the top
# OR over the outs' resolved values)
# ----------------------------------------------------------------------
def sample_dag(rng, size, base_items, n_base):
    gates = []
    for i in range(size):
        if i > 0 and rng.random() < 0.45:
            gates.append(('ref', int(rng.integers(0, i))))
        else:
            gates.append(('leaf', int(rng.integers(0, n_base))))
    kouts = int(rng.integers(1, size + 1))
    outs = sorted(int(v) for v in rng.choice(size, size=kouts, replace=False))
    return gates, outs


def dag_function(gates, outs, base_masks):
    """the resolved-OR over outs AND the flat OR of the reachable leaves;
    both returned (they must agree - F1)."""
    memo = {}

    def res(j):
        if j in memo:
            return memo[j]
        g = gates[j]
        v = base_masks[g[1]] if g[0] == 'leaf' else res(g[1])
        memo[j] = v
        return v

    fm = 0
    for j in outs:
        fm |= res(j)
    reach = set()
    stack = list(outs)
    while stack:
        j = stack.pop()
        if j in reach:
            continue
        reach.add(j)
        g = gates[j]
        if g[0] == 'ref':
            stack.append(g[1])
    leaves = [gates[j][1] for j in sorted(reach) if gates[j][0] == 'leaf']
    flat = 0
    for b in leaves:
        flat |= base_masks[b]
    return fm, flat, len(leaves), reach


def evalDag_pt(gates, outs, base_items, x):
    """the SEMANTIC evalDag at one point: outs.any (dagGateVal resolved),
    each leaf's midEvalR recomputed from (wires, tt) per point - MSB-first
    over the list order (the banked patIdx row convention)."""
    memo = {}

    def res(j):
        if j in memo:
            return memo[j]
        g = gates[j]
        if g[0] == 'leaf':
            S, tt = base_items[g[1]][1]
            row = 0
            for wire in S:
                row = (row << 1) | int(x[wire])
            v = (tt[row] == '1')
        else:
            v = res(g[1])
        memo[j] = v
        return v

    return any(res(j) for j in outs)


def words_row_int(words, r, W):
    m = 0
    for jw in range(W):
        m |= int(words[r, jw]) << (64 * jw)
    return m


def mask_to_row(m, W):
    return [(m >> (64 * jw)) & ((1 << 64) - 1) for jw in range(W)]


def base_word_rows(cls):
    """the base gates' word rows + a zero row appended for the -1 padding."""
    W = cls['W']
    rows = [mask_to_row(m, W) for m in cls['base_masks']]
    rows.append([0] * W)
    return np.array(rows, dtype=np.uint64)


def check_class_function_identity(cls, tag):
    """(i) exhaustive: every member's word == the flat OR of its rep gates'
    masks (vectorized over the whole class); (ii) the base-convention
    check: every base mask recomputed by gate_mask from (wires, tt)."""
    n, W = cls['n'], cls['W']
    # (ii) the base convention (tt as the int list, gate_mask's own form)
    inputs = cls['inputs']
    for k, (m, (S, tt)) in enumerate(cls['base']):
        m2 = 0
        for i in range(cls['N_IN']):
            row = 0
            for wire in S:
                row = (row << 1) | int(inputs[i][wire])
            if tt[row] == '1':
                m2 |= 1 << i
        if m2 != m:
            die('%s: base gate %d mask mismatch (%s vs stored)' % (tag, k, S))
    # (i) the members' flat-OR recomputation, exhaustive + vectorized
    bw = base_word_rows(cls)
    combo = cls['combo'].copy()
    combo[combo < 0] = cls['base_masks'].__len__()
    recon = np.zeros(cls['words'].shape, dtype=np.uint64)
    for c in range(combo.shape[1]):
        recon |= bw[combo[:, c]]
    if not np.array_equal(recon, cls['words']):
        nbad = int((recon != cls['words']).any(axis=1).sum())
        die('%s: %d class members whose stored word != the flat OR of '
            'their representative gates' % (tag, nbad))
    return {'base_gates_checked': len(cls['base']),
            'members_function_checked': int(cls['words'].shape[0]),
            'mismatches': 0}


def dag_crosscheck(cls, s, cert_idx, sat, tag, rng):
    """(iii) sampled DAG circuits with refs + dead gates; (iv) sampled
    lifting checks.  Zero mismatches or exit 1."""
    n, W = cls['n'], cls['W']
    n_in = cls['N_IN']
    inputs = cls['inputs']
    base_items, base_masks = cls['base'], cls['base_masks']
    words, levels = cls['words'], cls['level']
    s_cap = min(s + 1, cls['s_max'])          # the enumerated-scope cap
    sem_pts = sorted(set(cert_idx)
                      | set(int(v) for v in rng.choice(n_in, N_SEM_POINTS,
                                                       replace=False)))
    membership_checked = membership_hits = 0
    skipped_scope = 0
    ident_mism = sem_mism = 0
    for _ in range(N_DAG_SAMPLES):
        size = int(rng.integers(max(1, s), s + 2))   # s or s+1 gates
        gates, outs = sample_dag(rng, size, base_items, len(base_masks))
        fm, flat, n_leaves, _reach = dag_function(gates, outs, base_masks)
        if fm != flat:
            ident_mism += 1
        if ident_mism:
            die('%s: a sampled DAG\'s resolved-OR over outs != the flat OR '
                'of its reachable leaves (F1 violated at the sample)' % tag)
        # the semantic evalDag vs the function mask
        for q in sem_pts:
            ev = evalDag_pt(gates, outs, base_items, inputs[q])
            if ev != bool((fm >> q) & 1):
                sem_mism += 1
        if sem_mism:
            die('%s: the semantic evalDag != the function mask at %d '
                'sample points' % (tag, sem_mism))
        # the identity at the cert points: the semantic evalDag == the
        # function mask's bit (whether the DAG is cert-correct there is a
        # property OF the sample, not of the identity - not asserted)
        for q in cert_idx:
            if evalDag_pt(gates, outs, base_items, inputs[q]) != \
                    bool((fm >> q) & 1):
                die('%s: the semantic evalDag != the function mask at cert '
                    'point %s' % (tag, fmt_pt(q, n)))
        # membership in the deduped census class (within the scope)
        if n_leaves <= s_cap:
            membership_checked += 1
            row = np.array(mask_to_row(fm, W), dtype=np.uint64)
            cand = np.flatnonzero(words[:, 0] == row[0])
            hit = False
            for r in cand:
                if (words[r] == row).all():
                    hit = True
                    break
            if not hit:
                die('%s: a sampled DAG\'s function (flat OR of %d reachable '
                    'leaves, mask_hex %s) is NOT a member of the deduped '
                    '<=%d census class' % (tag, n_leaves, format(fm, 'x'),
                                           s_cap))
            membership_hits += 1
        else:
            skipped_scope += 1
    # (iv) the lifting direction: members -> exactly-(s+1)-gate DAGs
    cap_rows = np.flatnonzero(levels <= s_cap)
    if cap_rows.size:
        lift_rows = np.sort(rng.choice(cap_rows,
                                       size=min(N_LIFT_SAMPLES,
                                                cap_rows.size),
                                       replace=False))
    else:
        lift_rows = np.array([], dtype=np.int64)
    lift_checked = 0
    for r in lift_rows:
        k = int(levels[r])
        combo = cls['combo'][r]
        gates = [('leaf', int(b)) for b in combo if b >= 0]
        if len(gates) != k:
            die('%s: member %d\'s combo row has %d gates, level %d'
                % (tag, int(r), len(gates), k))
        for _ in range(s + 1 - k):               # the dead-leaf padding
            gates.append(('leaf', int(rng.integers(0, len(base_masks)))))
        outs = list(range(k))                    # the pads are unreferenced
        fm, flat, n_leaves, _reach = dag_function(gates, outs, base_masks)
        member_mask = words_row_int(words, int(r), W)
        if not (fm == flat == member_mask and n_leaves == k):
            die('%s: the lifted exactly-%d-gate DAG of member %d has '
                'function mask_hex %s, the member\'s is %s'
                % (tag, s + 1, int(r), format(fm, 'x'),
                   format(member_mask, 'x')))
        # the lifted DAG's semantic eval == the member function's bits at
        # the cert points (the cert-correctness is carried by the function,
        # so the padding cannot change it - the identity check)
        for q in cert_idx:
            if evalDag_pt(gates, outs, base_items, inputs[q]) != \
                    bool((member_mask >> q) & 1):
                die('%s: the lifted DAG\'s semantic eval != the member '
                    'function\'s bit at cert point %s' % (tag, fmt_pt(q, n)))
        lift_checked += 1
    return {'samples': N_DAG_SAMPLES,
            'identity_mismatches': 0,
            'semantic_mismatches': 0,
            'membership_checked': membership_checked,
            'membership_hits': membership_hits,
            'membership_skipped_out_of_enumerated_scope': skipped_scope,
            'lift_checks': lift_checked,
            'lift_mismatches': 0,
            'enumerated_scope_cap': int(s_cap),
            'note': ('membership is checked against the deduped <=%d census '
                     'class (the enumerated scope); a sampled DAG with more '
                     'reachable leaves is SKIPPED and counted, never a '
                     'mismatch' % s_cap)}


# ----------------------------------------------------------------------
# (a) THE ARBITRARY-P SWEEP at a census rung (the SOS machinery, the
# analysis points = the WHOLE input space)
# ----------------------------------------------------------------------
def sweep_rung(cls, s, cert_idx, sat, head_variant, pts_subset, rng):
    """N + the per-point err/dodge over ALL candidate points, the
    cert-correct pair class = PADDED rest (level <= s) x the head variant's
    pool.  Returns the ledger + N + the machinery pipelines (for the
    block checks)."""
    n, W = cls['n'], cls['W']
    n_in = cls['N_IN']
    rest_rows = np.flatnonzero(cls['level'] <= s)
    if head_variant == 'SINGLE':
        head_rows = np.flatnonzero(cls['level'] == 1)
    else:                                    # 'FULL' (the labeled superset)
        head_rows = np.flatnonzero(cls['level'] <= s)
    O = [q for q in cert_idx if sat[q] == 0]
    U = [q for q in cert_idx if sat[q] == 1]
    pts = list(range(n_in))
    sat_pts = [sat[q] for q in pts]
    R = pool_pipeline(cls['words'], rest_rows, U, O, pts)
    H = pool_pipeline(cls['words'], head_rows, U, O, pts)
    N, dodge, why = pair_class_counts(R, H, len(U), sat_pts)
    out = {'N_cert_correct_pairs': int(N) if N is not None else 0,
           'class_empty': bool(N == 0),
           'rest_pool_rows': int(rest_rows.size),
           'head_pool_rows': int(head_rows.size)}
    if N == 0:
        out['why'] = why
        out['verdict'] = ('VACUOUS (no cert-correct pair exists at this '
                          'class: the forall-form is vacuously true in the '
                          'empty quantification - NOT a datum; the '
                          'EXISTS-form is empty trivially)')      # F-A3
        return out, None, None, None
    dodge = np.asarray(dodge, dtype=np.int64)
    errc = N - dodge
    # the consistency datum: at cert points every cert-correct pair is
    # correct there (dodge = N) - F-A4's mechanism
    cert_set = set(cert_idx)
    out['cert_point_consistency_all_dodge'] = bool(
        all(int(dodge[q]) == N for q in cert_idx))
    ledger = []
    for q in pts:
        fresh = q not in cert_set
        d, e = int(dodge[q]), int(errc[q])
        if not fresh:
            verdict = 'IN-CERT (never a supply datum: err-frac 0 by ' \
                      'definition - F-A4)'
        elif d == 0:
            verdict = 'MISCLASSAT-LIKE (every cert-correct pair errs at p)'
        elif e > 0:
            verdict = 'ERRSCHOICE-LIKE (some cert-correct pair errs at p)'
        else:
            verdict = 'NEITHER (no cert-correct pair errs at p)'
        ledger.append({'point': fmt_pt(q, n), 'point_idx': q,
                       'sat': int(sat[q]), 'in_cert': not fresh,
                       'erring_pairs': e, 'dodging_pairs': d,
                       'err_fraction': round(float(e) / N, 6),
                       'verdict': verdict})
    fresh_supplied = [l['point'] for l in ledger
                      if not l['in_cert'] and l['dodging_pairs'] == 0]
    out['supplied_points'] = fresh_supplied
    out['verdict'] = ('SUPPLIED (some fresh point carries the '
                      'misclassification: err-frac 1.000, dodge 0 - named '
                      'above)' if fresh_supplied else
                      'NOT SUPPLIED (no fresh point has err-frac 1.000 - '
                      'the honest wall, F-A2)')
    out['ledger'] = ledger
    # the FILTER: the banked subsample + block checks at the analysis
    # subset (the entering point + a seeded subset)
    if pts_subset is not None and rest_rows.size and head_rows.size:
        fc = filter_check(cls['words'], rest_rows, head_rows, cert_idx,
                          sat, pts_subset, [sat[q] for q in pts_subset])
        if fc.get('mismatch'):
            die('sweep FILTER mismatch at %s: %s' % (head_variant, fc))
        out['filter_check'] = fc
        # the BLOCK checks: the top compatible groups materialized
        bchecks = []
        prod = (R['gcount'][:, None] * H['gcount'][None, :])
        cq = np.where(((R['uniq'][:, None] | H['uniq'][None, :])
                       == ((1 << len(U)) - 1)) & (prod > 0), prod, 0)
        flat_ = cq.ravel()
        GH = int(H['gcount'].size)
        taken = 0
        for f in np.argsort(flat_)[::-1]:
            if taken >= N_BLOCK_CHECKS or int(flat_[f]) == 0:
                break
            i, j = divmod(int(f), GH)
            ridx = np.flatnonzero(R['gid'] == i)
            hidx = np.flatnonzero(H['gid'] == j)
            bc = filter_check(cls['words'], R['rows'][ridx],
                              H['rows'][hidx], cert_idx, sat, pts_subset,
                              [sat[q] for q in pts_subset])
            if bc.get('mismatch'):
                die('sweep BLOCK mismatch at %s: %s' % (head_variant, bc))
            bc['block'] = {'rest_group': int(i), 'head_group': int(j),
                           'pairs_in_block': int(flat_[f])}
            bchecks.append(bc)
            taken += 1
        out['block_checks'] = bchecks
    return out, R, H, (rest_rows, head_rows)


def crosscheck_banked(rung_out, bank_rung, n, s):
    """(c)'s census half: the recomputed PADDED_x_SINGLE datum must equal
    the banked corrected census's (N + the per-point err/dodge at the
    banked errs-point ledgers)."""
    bank_pool = bank_rung['variants']['ENTERING']['pools']['PADDED_x_SINGLE']
    if rung_out['SINGLE']['class_empty'] != bank_pool['class_empty']:
        die('n=%d,s=%d: the class-emptiness disagrees with the banked '
            'census' % (n, s))
    if not bank_pool['class_empty']:
        if rung_out['SINGLE']['N_cert_correct_pairs'] != \
                bank_pool['N_cert_correct_pairs']:
            die('n=%d,s=%d: N=%d disagrees with the banked census N=%d'
                % (n, s, rung_out['SINGLE']['N_cert_correct_pairs'],
                   bank_pool['N_cert_correct_pairs']))
        mine = {l['point_idx']: l for l in rung_out['SINGLE']['ledger']}
        for cover in ('RUNG-UNION', 'FINAL-STEP'):
            for le in bank_pool['covers'][cover]['errs_point_ledger']:
                q = le['point_idx']
                if q not in mine:
                    die('n=%d,s=%d: the banked ledger point %s missing from '
                        'the sweep' % (n, s, le['point']))
                m = mine[q]
                if (m['erring_pairs'] != le['erring_pairs']
                        or m['dodging_pairs'] != le['dodging_pairs']):
                    die('n=%d,s=%d: the per-pair err/dodge at %s disagrees '
                        'with the banked census (%s vs %s)'
                        % (n, s, le['point'],
                           (m['erring_pairs'], m['dodging_pairs']),
                           (le['erring_pairs'], le['dodging_pairs'])))
    return True


# ----------------------------------------------------------------------
# (b) THE TRACK'S OWN w=1 A5-WINDOW RUN (brute-force exact: the whole
# pair class materialized)
# ----------------------------------------------------------------------
def w1_window(cls1, cert_idx, sat, reading, s_list):
    n, W = cls1['n'], cls1['W']
    n_in = cls1['N_IN']
    rest_all = np.flatnonzero(cls1['level'] <= max(s_list))
    head_rows = np.flatnonzero(cls1['level'] == 1)
    rw_all = cls1['words'][rest_all]
    hw = cls1['words'][head_rows]
    comb_all = rw_all[:, None, :] | hw[None, :, :]     # (R_all, H, W)
    out = {'reading': reading,
           'cert': [fmt_pt(q, n) for q in cert_idx],
           'cert_size': len(cert_idx),
           'entering_candidate': A5_P,
           'p_in_cert': False,
           'leaf_class': ('support <= 1 (build_class(8, w=1, s_max=3)): '
                          '%d gates, %d deduped OR-functions'
                          % (cls1['census']['gates_distinct'],
                             cls1['census']['circuits_distinct_total'])),
           'method': 'BRUTE-FORCE EXACT (the whole pair class materialized '
                     '- the filter IS the full materialization)',
           'per_s': {}}
    for s in s_list:
        keep = cls1['level'][rest_all] <= s
        ridx = rest_all[keep]
        comb = comb_all[keep]
        correct = np.ones(comb.shape[:2], dtype=bool)
        for q in cert_idx:
            bit = ((comb[:, :, q >> 6] >> np.uint64(q & 63))
                   & np.uint64(1)).astype(np.int8)
            correct &= (bit == sat[q])
        N = int(correct.sum())
        cell = {'s': s, 'rest_pool_rows': int(ridx.size),
                'head_pool_rows': int(head_rows.size),
                'N_cert_correct_pairs': N, 'class_empty': N == 0}
        if N == 0:
            cell['verdict'] = ('VACUOUS (no cert-correct pair exists at '
                               'this class - F-A3, never a supply datum)')
            out['per_s'][str(s)] = cell
            continue
        p = int(A5_P, 2)
        pbit = ((comb[:, :, p >> 6] >> np.uint64(p & 63))
                & np.uint64(1)).astype(np.int8)
        perr = (pbit != sat[p]) & correct
        pdodge = int((correct & ~perr).sum())
        perrc = N - pdodge
        # the sweep over ALL fresh points
        supplied = []
        ledger = []
        cert_set = set(cert_idx)
        for q in range(n_in):
            bit = ((comb[:, :, q >> 6] >> np.uint64(q & 63))
                   & np.uint64(1)).astype(np.int8)
            e = ((bit != sat[q]) & correct)
            ec = int(e.sum())
            dc = int((correct & ~e).sum())
            fresh = q not in cert_set
            if fresh and dc == 0:
                supplied.append(fmt_pt(q, n))
            ledger.append({'point': fmt_pt(q, n), 'sat': int(sat[q]),
                           'in_cert': not fresh,
                           'erring_pairs': ec, 'dodging_pairs': dc,
                           'err_fraction': round(float(ec) / N, 6)})
        cell['supplied_points'] = supplied
        cell['verdict'] = ('SUPPLIED (some fresh point has err-frac 1.000)'
                           if supplied else
                           'NOT SUPPLIED (no fresh point has err-frac '
                           '1.000 - F-A2)')
        cell['entering_point_datum'] = {
            'point': A5_P, 'sat': int(sat[p]),
            'every_cert_correct_pair_errs': bool(pdodge == 0),
            'erring_pairs': perrc, 'dodging_pairs': pdodge,
            'err_fraction': round(float(perrc) / N, 6),
            'verdict': ('MISCLASSAT-LIKE at the entering point'
                        if pdodge == 0 else
                        'NOT MISCLASSAT-LIKE at the entering point '
                        '(dodging cert-correct pairs exist - named below)')}
        if pdodge != 0:
            dodgers = []
            di, dh = np.where(correct & ~perr)
            for t in range(min(3, di.size)):
                r, h = int(ridx[di[t]]), int(head_rows[dh[t]])
                dodgers.append({
                    'rest_member': member_struct(cls1['combo'][r],
                                                 int(cls1['level'][r]),
                                                 cls1['base']),
                    'head_member': member_struct(cls1['combo'][h],
                                                 int(cls1['level'][h]),
                                                 cls1['base'])})
            cell['entering_point_datum']['dodgers_named'] = dodgers[:3]
            cell['entering_point_datum']['dodging_pairs_named_cap'] = 3
        cell['ledger_note'] = ('the full %d-point ledger is computed; the '
                               'fresh supplied points are named above' % n_in)
        out['per_s'][str(s)] = cell
    return out


# ----------------------------------------------------------------------
def main():
    t0 = time.perf_counter()
    rng = np.random.default_rng(DAG_SEED)
    with open(ROW_PATH) as f:
        rowsj = json.load(f)
    runs = rowsj['runs']
    with open(BANK_PATH) as f:
        bank = json.load(f)
    bank_by_rung = {(r['n'], r['s']): r for r in bank['runs']}

    classes = {}
    classes[('w2', 6)] = build_class(6)
    classes[('w2', 8)] = build_class(8)
    classes[('w1', 8)] = build_class(8, w=1, s_max=3)
    for key, cls in classes.items():
        print('class %s: %d gates, %d members' %
              (key, cls['census']['gates_distinct'],
               cls['census']['circuits_distinct_total']), flush=True)
    # the class-lists' function premise (the identity's base), exhaustive:
    # every member's word == the flat OR of its representative gates'
    # masks; every base gate's mask == the banked midEvalR convention
    fic_checks = {}
    for key, cls in classes.items():
        fic_checks['%s' % (key,)] = check_class_function_identity(
            cls, 'class %s' % (key,))
        print('  class %s function-identity check: %d members, '
              '0 mismatches' % (key, fic_checks['%s' % (key,)]
                                ['members_function_checked']), flush=True)

    out = {'meta': {
        'instrument': 'dag_supply.py - Piece A of the SelDag breakdown '
                      '(seldag_breakdown.json piece_A_load_1_supply_datum): '
                      'the DAG-class supply check',
        'the_restated_obligation': ('load 1\' (the breakdown\'s F3, '
                                    'certified by certInvDag_extend\'s own '
                                    'proof term): every cert-correct '
                                    '(s+1)-gate DAG circuit errs at the '
                                    'entering point p; SelDag asks for SOME '
                                    'fresh p - hence THE ARBITRARY-P SWEEP'),
        'class_identity': ('F1: a DAG circuit\'s function = the flat OR of '
                           'its reachable MidRich leaves = an OR-function; '
                           'sharing (refs) and dead gates are '
                           'representational only; the cert-correct '
                           'size-(s+1) DAG functions = the <=(s+1)-leaf '
                           'OR-functions correct on cert EXACTLY (the '
                           'padding closure) - the pair class '
                           'PADDED(<=s) x SINGLE(1-gate) whose combined '
                           'functions = the <=(s+1) OR-functions exactly'),
        'checks': {
            'a': 'the arbitrary-p sweep at the census rungs (n=6/8, '
                 's=1..3, ENTERING cert = A[:-1]): EVERY candidate point\'s '
                 'err-frac over the cert-correct pair class, computed by '
                 'the banked exact fire-set/SOS machinery with the '
                 'analysis points = the whole input space; verdict per p: '
                 'MISCLASSAT-LIKE (every pair errs) / ERRSCHOICE-LIKE '
                 '(some pair errs) / NEITHER; SUPPLIED iff some FRESH p '
                 'has err-frac 1.000',
            'b': 'the track\'s own w=1 A5-window run (n=8, the A5 window, '
                 'entering candidate = the loop\'s errs point 10100000, '
                 'leaf support <= 1): brute-force exact at both cert '
                 'readings (A5-CENSUS-PREFIX = the banked (8,1) ENTERING '
                 'cert A5[:3]; A5-FOUR-EXCL-P = A5\'s four points '
                 'excluding the entering candidate)',
            'c': 'the function-identity cross-check: the class lists\' '
                 'flat-OR premise (exhaustive, vectorized), the base '
                 'convention (gate_mask recompute), sampled syntactic DAG '
                 'circuits WITH refs and dead gates (resolved-OR == flat '
                 'OR of reachable leaves; semantic evalDag == the function '
                 'mask; membership in the deduped census class), and the '
                 'lifting direction (members -> exactly-(s+1)-gate DAGs '
                 'by dead-leaf padding); plus the recomputed census datum '
                 'vs the BANKED intersection_correct.json (N + the '
                 'per-point err/dodge at the banked ledgers)'},
        'filter_check': ('per rung and variant: the banked seeded '
                         'subsample (300 x 300 pairs, seed %d) brute-forced '
                         'against the machinery + the BLOCK checks (the top '
                         'compatible blocks materialized); at the w=1 '
                         'window the filter IS the full materialization '
                         '(brute-force exact)' % SUBSEED),
        'honesty': ('FILTER instrument at the census scope; exact ONLY at '
                    'this tiny window (n=6/8, w<=2, s<=3, the class '
                    'enumerated and deduped by OR-function). Out of window: '
                    'Lean\'s quantifiers over ALL MidRich/Ac0Dag, larger n, '
                    'asymptotics. A rung that fails is a banked negative. '
                    'Vacuity rule: an empty class (N=0) is VACUOUS, never a '
                    'supply datum (F-A3). Points IN cert never supply data '
                    '(F-A4). The verdicts feed Piece C\'s window-wise '
                    'discharge; they are window data, not proofs. There is '
                    'NO P = NP claim and NO P != NP claim of any kind here '
                    'or downstream. NO P vs NP claim anywhere.'),
        'falsifiers_pre_registered': {
            'F-A1': 'dodgers at the entering point in the track\'s OWN w=1 '
                    'class at s >= 2 (would flip the census transfer to a '
                    'named wall) - checked in a5_window_w1',
            'F-A2': 'the arbitrary-p sweep finds NO fresh p with err-frac '
                    '1.000 at any s >= 2 window (the one-clause '
                    'obligation\'s window-wise discharge FAILS there - '
                    'banked as the honest wall, never glossed as supplied)',
            'F-A3': 'empty-class cells banked VACUOUS under the banked '
                    'vacuity rule, never as data',
            'F-A4': 'the FULL-A reading (p in cert) never counts as a '
                    'supply datum (err-frac 0 by definition) - the sweep '
                    'runs the ENTERING cert form only and flags in-cert '
                    'points'},
    }, 'function_identity_class_checks': fic_checks,
        'census_sweep': [], 'a5_window_w1': {}, 'runtime_total_s': None}

    # ---------------- (a)+(c) the census rungs ----------------
    for run in runs:
        n, s = run['n'], run['s']
        A = run['A']
        tag = 'n=%d,s=%d' % (n, s)
        print('== rung %s ==' % tag, flush=True)
        cls = classes[('w2', n)]
        n_in = cls['N_IN']
        sat = [1 if sat_of_bits(format(i, '0%db' % n)) else 0
               for i in range(n_in)]
        cert_full = [int(a, 2) for a in A]
        cert_idx = cert_full[:-1]              # the ENTERING cert form
        p_enter = cert_full[-1]
        if p_enter in cert_idx:
            die('%s: the entering point is in the cert - the ENTERING form '
                'is violated' % tag)
        # labels check (the filter on the recorded A)
        if sum(sat[q] for q in cert_full) != run['on']:
            die('%s: the recorded ON count disagrees with satOfBits' % tag)
        # the seeded analysis subset for the FILTER (the entering point +
        # a seeded subset; n=6 uses the whole space anyway)
        rs = np.random.default_rng(SUBSEED + 1000 * n + s)
        others = [q for q in range(n_in) if q != p_enter]
        pts_subset = [p_enter] + [int(v) for v in
                                  rs.choice(others,
                                            size=min(31, len(others)),
                                            replace=False)]
        run_out = {'n': n, 's': s, 'A': A,
                   'cert_form': 'ENTERING (cert = A[:-1], the certificate '
                                'the FINAL-STEP cover is certified against)',
                   'cert': [fmt_pt(q, n) for q in cert_idx],
                   'cert_size': len(cert_idx),
                   'entering_point': fmt_pt(p_enter, n),
                   'entering_point_fresh': True,
                   'variants': {}}
        for variant in ('SINGLE', 'FULL'):
            v, R, H, _ = sweep_rung(cls, s, cert_idx, sat, variant,
                                    pts_subset, rng)
            run_out['variants'][variant] = v
            if variant == 'SINGLE' and not v['class_empty']:
                pj = p_enter
                led = {l['point_idx']: l for l in v['ledger']}
                run_out['entering_point_datum'] = {
                    'point': fmt_pt(pj, n), 'sat': int(sat[pj]),
                    'every_cert_correct_pair_errs':
                    bool(led[pj]['dodging_pairs'] == 0),
                    'erring_pairs': led[pj]['erring_pairs'],
                    'dodging_pairs': led[pj]['dodging_pairs'],
                    'err_fraction': led[pj]['err_fraction']}
            print('  [%s] N=%d | %s | fresh supplied pts: %d'
                  % (variant, v['N_cert_correct_pairs'], v['verdict'],
                     len(v.get('supplied_points', []))), flush=True)
        # (c) the banked-census transfer check
        run_out['banked_census_transfer'] = crosscheck_banked(
            run_out['variants'], bank_by_rung[(n, s)], n, s)
        # (c) the function-identity cross-check at this rung
        run_out['dag_crosscheck'] = dag_crosscheck(cls, s, cert_idx, sat,
                                                   tag, rng)
        out['census_sweep'].append(run_out)

    # ---------------- (b) the track's own w=1 A5 window ----------------
    print('== the w=1 A5 window (n=8, entering candidate %s) ==' % A5_P,
          flush=True)
    cls1 = classes[('w1', 8)]
    n1 = 8
    sat8 = [1 if sat_of_bits(format(i, '0%db' % n1)) else 0
            for i in range(cls1['N_IN'])]
    a5_idx = [int(a, 2) for a in A5]
    p_idx = int(A5_P, 2)
    # the primary reading = the banked (8,1) ENTERING cert A5[:3] (the
    # certificate the FINAL-STEP cover is certified against; the entering
    # candidate A5[3] is fresh there and the banked census datum at the
    # same window is directly comparable); the secondary reading = the
    # literal 'A5's four points' with the entering candidate excluded
    readings = {
        'A5-CENSUS-PREFIX': [int(a, 2) for a in A5[:3]],
        'A5-FOUR-EXCL-P': [int(a, 2) for a in A5 if a != A5_P],
    }
    out['a5_window_w1'] = {
        'A5': A5, 'entering_candidate': A5_P,
        'labels_match_satOfBits': [int(sat8[q]) for q in a5_idx],
        'why_w1': ('the support-1 leaf class is SMALLER than the census\'s '
                   'w=2 head pool - the rung-1 NOT-SUPPLIED verdict must be '
                   're-checked at the track\'s own class before it is '
                   'banked as the wall (F-A1\'s window)'),
        'readings': {}}
    for name, cert_idx in readings.items():
        if p_idx in cert_idx:
            die('A5 window %s: the entering candidate is in the cert' % name)
        w1 = w1_window(cls1, cert_idx, sat8, name, [1, 2, 3])
        w1['dag_crosscheck'] = dag_crosscheck(cls1, 1, cert_idx, sat8,
                                              'w1-A5/%s' % name, rng)
        out['a5_window_w1']['readings'][name] = w1
        for s in (1, 2, 3):
            cell = w1['per_s'][str(s)]
            ep = cell.get('entering_point_datum', {})
            print('  [%s s=%d] N=%d | %s | @enter: dodge=%s %s'
                  % (name, s, cell['N_cert_correct_pairs'], cell['verdict'],
                     ep.get('dodging_pairs'), ep.get('verdict', '')),
                  flush=True)

    out['runtime_total_s'] = round(time.perf_counter() - t0, 1)

    # ---------------- the printed per-window tables ----------------
    print('')
    print('=== THE PER-WINDOW SUPPLY TABLE (ENTERING cert; PRIMARY = '
          'PADDED x SINGLE) ===')
    print('%-9s %-9s %-10s %-9s %-11s %-9s %s' %
          ('rung', 'variant', 'N', 'class', 'verdict', '#supplied',
           'entering-pt dodge'))
    for r in out['census_sweep']:
        for variant in ('SINGLE', 'FULL'):
            v = r['variants'][variant]
            ep = r.get('entering_point_datum', {})
            dodge = ep.get('dodging_pairs', '-') if variant == 'SINGLE' else '-'
            print('%-9s %-9s %-10s %-9s %-11s %-9s %s' %
                  ('n=%d,s=%d' % (r['n'], r['s']), variant,
                   v['N_cert_correct_pairs'],
                   'EMPTY' if v['class_empty'] else 'nonempty',
                   'SUPPLIED' if v['verdict'].startswith('SUPPLIED') else
                   ('VACUOUS' if v['class_empty'] else 'NOT SUPPLIED'),
                   len(v.get('supplied_points', [])), dodge))
    print('')
    print('=== THE w=1 A5-WINDOW TABLE (the track\'s own class, brute-force '
          'exact) ===')
    for name, w1 in out['a5_window_w1']['readings'].items():
        for s in (1, 2, 3):
            cell = w1['per_s'][str(s)]
            ep = cell.get('entering_point_datum', {})
            print('%-17s s=%d N=%-8d %-11s supplied=%-2d @%s dodge=%s '
                  'err-frac=%s' %
                  (name, s, cell['N_cert_correct_pairs'],
                   'SUPPLIED' if cell['verdict'].startswith('SUPPLIED') else
                   ('VACUOUS' if cell['class_empty'] else 'NOT SUPPLIED'),
                   len(cell.get('supplied_points', [])), A5_P,
                   ep.get('dodging_pairs'), ep.get('err_fraction')))
    print('')
    # ---------------- the Piece-C reading ----------------
    supp = []
    notsupp = []
    vac = []
    for r in out['census_sweep']:
        v = r['variants']['SINGLE']
        key = 'n=%d,s=%d' % (r['n'], r['s'])
        if v['class_empty']:
            vac.append(key)
        elif v['verdict'].startswith('SUPPLIED'):
            supp.append(key + ' @' + ','.join(v['supplied_points'][:4]))
        else:
            notsupp.append(key)
    print('THE ARBITRARY-P SWEEP VERDICTS (primary variant):')
    print('  SUPPLIED at: %s' % (supp or 'NO census rung'))
    print('  NOT SUPPLIED at: %s' % (notsupp or 'none'))
    print('  VACUOUS (empty class) at: %s' % (vac or 'none'))
    w1s = out['a5_window_w1']['readings']
    for name, w1 in w1s.items():
        ss = {s: w1['per_s'][str(s)]['verdict'].startswith('SUPPLIED')
              for s in (1, 2, 3)}
        print('  w=1 A5 window [%s]: SUPPLIED per s: %s'
              % (name, {k: bool(v) for k, v in ss.items()}))
    print('')
    print('PIECE-C READING: the window-wise discharge\'s data half closes at')
    print('the SUPPLIED rungs (the computed entering p + the SUPPLIED datum')
    print('instantiate trackInvDag_step there); the NOT-SUPPLIED rungs bank')
    print('the wall honestly (the dodgers named in the bank). The w=1 A5')
    print('window decides whether the rung-1 wall survives the track\'s own')
    print('smaller class (F-A1) or re-opens. FILTER data only - window')
    print('verdicts, not proofs. NO P vs NP claim anywhere.', flush=True)

    with open(OUT_PATH, 'w') as f:
        json.dump(out, f, indent=1)
    print('written %s (%ss)' % (OUT_PATH, out['runtime_total_s']), flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
