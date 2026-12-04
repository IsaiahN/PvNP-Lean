"""
g2_leaf_pin_rerun.py - THE G2 LEAF-SEMANTICS PIN: the pin + the miniature
re-run (the breakdown's G2 caveat, resolved at the instrument side).

THE PIN (verified against the banked definitions; nothing new is invented):
  A MidRich leaf (BridgeAc0R.lean ~511) = MidRich.mk wires tt hlen hnodup:
  an ARBITRARY Boolean function on a chosen Nodup wire list, encoded as its
  FULL truth table (2^|wires| free entries); midEvalR g a = tt.getD
  (patIdx g.wires a) false; patIdx = MSB-first over the wires' LIST order
  (BridgeAc0R ~267: wire ws[0] is the most significant bit).  A
  literal-subcube leaf (a conjunction of literals) is the SPECIAL CASE of a
  single true row.  The census class (s2_sweep.build_class, mirrored here
  and recounted against the banked base counts) enumerates every (sorted
  wires-tuple, full tt) with |wires| <= w, deduped by fired-set with the
  minimal-support representative kept.  THE WINDOW'S w = the PER-LEAF
  SUPPORT BOUND (|wires| <= w) - not a pin count and not a leaf count.

THE RE-RUN (the miniature's forced-leaf/cover-intersection derivation under
the PINNED semantics, at every banked window):
  method CSP      - exact existence per fresh point: a cert-correct <=cap-
                    leaf OR-function CORRECT at p exists iff p is dodged
                    (leaf value-vectors on cert+{p}, support <= w, OR-
                    closure to cap leaves).  supplied = no dodger.
  method ENUM     - full function-level enumeration where cheap (+ pair-
                    level counts vs the banked N / dodger counts).
  method FORCED   - the pinned forced-leaf condition (the miniature's
                    mechanism, corrected): p is FORCED by an ON point a iff
                    EVERY <=w-support leaf whose fire-set contains a while
                    staying silent on ALL OFF cert points also fires at p -
                    equivalently there is NO support S, |S| <= w, with
                    a's row-subcube OFF-disjoint and p outside it.
                    forced(p) & sat(p)=0  =>  p supplied (PROVEN shape,
                    single-leaf argument, leaf-count independent).
  SCOPING FINDING - the supply datum is a <=w-SUPPORT-scoped property; the
                    support-FREE clause (which Block5u SelDagOne and B5V
                    OrFnDatum quantify) is FALSE at every window with a
                    cert-correct class - named dodgers verified with the
                    BANKED gate_mask/sat_of_bits code.

Banks record/data/g2_leaf_pin.json.  FILTER instrument; exact ONLY at these
tiny windows.  There is NO P = NP claim and NO P != NP claim of any kind
here or downstream.  NO P vs NP claim anywhere.
"""
import itertools, json, os, sys, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
if HERE not in sys.path:
    sys.path.insert(0, HERE)
from intersection_correct import sat_of_bits, gate_mask  # the BANKED label + leaf semantics, verbatim

ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
SUP_PATH = os.path.join(ROOT, 'record', 'data', 'dag_supply.json')
OUT_PATH = os.path.join(ROOT, 'record', 'data', 'g2_leaf_pin.json')

sup = json.load(open(SUP_PATH))
T0 = time.perf_counter()


# ----------------------------------------------------------------------
# the PINNED leaf semantics (the banked mirror)
# ----------------------------------------------------------------------
def build_base(n, w):
    """the census base pool: every (sorted wires tuple, FULL tt) with
    |wires| <= w, deduped by fired-set, minimal-support representative kept
    (s2_sweep.build_class's enumeration, banked gate_mask)."""
    base = {}
    for k in range(w + 1):
        for S in itertools.combinations(range(n), k):
            for tt in itertools.product((0, 1), repeat=1 << k):
                m = gate_mask(n, list(S), [int(b) for b in tt])
                if m not in base:
                    base[m] = (list(S), [int(b) for b in tt])
    items = sorted(base.items())
    return items, [m for m, _ in items]


def pts(n):
    return [format(i, '0%db' % n) for i in range(1 << n)]


def bidx(pt):
    return int(pt, 2)


def bit(m, i):
    return (m >> i) & 1


# ----------------------------------------------------------------------
# method ENUM: full function-level enumeration (BFS with dedup) + pair counts
# ----------------------------------------------------------------------
def enum_or_functions(n, w, cap, items, base_masks):
    """all OR-functions of <= cap base leaves, deduped, with minimal leaf
    count.  Returns dict mask -> min_leaves."""
    funcs = {}
    for m in base_masks:
        funcs[m] = 1
    frontier = list(base_masks)
    for lvl in range(2, cap + 1):
        new = []
        for m in frontier:
            for b in base_masks:
                nm = m | b
                if nm not in funcs:
                    funcs[nm] = lvl
                    new.append(nm)
        frontier = new
        if not frontier:
            break
    return funcs


def to_words(m, W):
    return [(m >> (64 * jw)) & ((1 << 64) - 1) for jw in range(W)]


def words_arr(masks, W):
    return np.array([to_words(m, W) for m in masks], dtype=np.uint64)


def words_or_scalar(arr, h, W):
    hw = np.array(to_words(h, W), dtype=np.uint64)
    return arr | hw


def pair_level(n, w, cap_rest, cert, satmap, items, base_masks, probe_points):
    """PAIR-level counts (the banked ledger's units): head pool = base
    (SINGLE, support <= w), rest pool = the deduped <=cap_rest class.
    Returns (N_cert_correct_pairs, {point: dodging_pairs})."""
    W = ((1 << n) + 63) // 64
    rest_funcs = sorted(enum_or_functions(n, w, cap_rest, items, base_masks).keys())
    R = words_arr(rest_funcs, W)
    cert_idx = [(bidx(a), 1 if satmap[a] else 0) for a in cert]
    N = 0
    dodge = {p: 0 for p in probe_points}
    for h in base_masks:
        comb = words_or_scalar(R, h, W)
        ok = np.ones(comb.shape[0], dtype=bool)
        for i, want in cert_idx:
            word, off = i >> 6, i & 63
            ok &= ((comb[:, word] >> np.uint64(off)) & np.uint64(1)) == np.uint64(want)
        N += int(ok.sum())
        for p in probe_points:
            i = bidx(p)
            want = 1 if satmap[p] else 0
            word, off = i >> 6, i & 63
            dodge[p] += int((((comb[:, word] >> np.uint64(off)) & np.uint64(1))
                             == np.uint64(want)).sum())
    return N, dodge


# ----------------------------------------------------------------------
# method CSP: exact existence per point (leaf value-vectors on cert+{p})
# ----------------------------------------------------------------------
def csp_supplied(n, w, cap, cert, satmap):
    """supplied = fresh points p such that NO cert-correct <=cap-leaf
    OR-function (leaves support <= w, arbitrary tt) is CORRECT at p."""
    cert_idx = [(bidx(a), 1 if satmap[a] else 0) for a in cert]
    on = [a for a in cert if satmap[a]]
    off = [a for a in cert if not satmap[a]]
    supports = [S for k in range(w + 1)
                for S in itertools.combinations(range(n), k)]

    def leaf_vectors_on(Q):
        """all value-vectors on Q realizable by a single <=w-support leaf."""
        vecs = set()
        for S in supports:
            pats = {}
            for qi, q in enumerate(Q):
                key = tuple(q[i] for i in S)
                pats.setdefault(key, len(pats))
            ncls = len(pats)
            for assign in itertools.product((0, 1), repeat=ncls):
                v = tuple(assign[pats[tuple(q[i] for i in S)]] for q in Q)
                vecs.add(v)
        return vecs

    def supplied_at(p):
        Q = cert + [p]
        want = tuple(1 if satmap[a] else 0 for a in cert) + (1 if satmap[p] else 0,)
        # want = the OR is CERT-CORRECT and CORRECT AT p (the dodge)
        # careful: the OR's value on cert must EQUAL satmap (correct), and at p
        # it must equal satmap[p] (also correct at p -> dodges)
        L1 = leaf_vectors_on(Q)
        reach = set(L1)
        frontier = list(L1)
        for _ in range(2, cap + 1):
            new = []
            for v in frontier:
                for u in L1:
                    wv = tuple(x | y for x, y in zip(v, u))
                    if wv not in reach:
                        reach.add(wv)
                        new.append(wv)
            frontier = new
            if not frontier:
                break
        return want not in reach  # no cert-correct-and-correct-at-p OR exists

    def class_nonempty(Q_target=None):
        """does a cert-correct <=cap OR-function exist at this class?"""
        Q = list(cert)
        want = tuple(1 if satmap[a] else 0 for a in cert)
        L1 = leaf_vectors_on(Q)
        reach = set(L1)
        frontier = list(L1)
        for _ in range(2, cap + 1):
            new = []
            for v in frontier:
                for u in L1:
                    wv = tuple(x | y for x, y in zip(v, u))
                    if wv not in reach:
                        reach.add(wv)
                        new.append(wv)
            frontier = new
            if not frontier:
                break
        return want in reach

    if not class_nonempty():
        return 'VACUOUS'  # the banked vacuity rule F-A3: empty class, never a datum

    fresh = [p for p in pts(n) if p not in cert]
    return [p for p in fresh if supplied_at(p)]


# ----------------------------------------------------------------------
# method FORCED: the pinned forced-leaf condition (the miniature, corrected)
# ----------------------------------------------------------------------
def forced_supplied(n, w, cert, satmap):
    """p is FORCED by ON point a iff there is NO support S (|S| <= w) with
    a's row-subcube pin_S(a) disjoint from ALL OFF cert points and p outside
    pin_S(a).  forced(p) & sat(p)=0 => p supplied (single-leaf argument;
    leaf-count independent).  Returns the predicted supplied set."""
    on = [a for a in cert if satmap[a]]
    off = [a for a in cert if not satmap[a]]
    supports = [S for k in range(w + 1)
                for S in itertools.combinations(range(n), k)]
    pred = []
    for p in pts(n):
        if p in cert or satmap[p]:
            continue
        forced = False
        for a in on:
            dodgeable = False
            for S in supports:
                hit = any(all(o[i] == a[i] for i in S) for o in off)
                if hit:
                    continue  # no S-leaf can cover a at this support
                if any(p[i] != a[i] for i in S):
                    dodgeable = True
                    break
            if not dodgeable:
                forced = True
                break
        if forced:
            pred.append(p)
    return pred


# ----------------------------------------------------------------------
# the banked rows
# ----------------------------------------------------------------------
def census_row(n, s):
    for rung in sup['census_sweep']:
        if rung['n'] == n and rung['s'] == s:
            return rung
    raise KeyError((n, s))


def row_labels(rung):
    for v in rung['variants'].values():
        if 'ledger' in v:
            return {e['point']: bool(e['sat']) for e in v['ledger']}
    raise KeyError('no ledger')


# ----------------------------------------------------------------------
# the support-FREE exhibits (the scoping finding), BANKED code only
# ----------------------------------------------------------------------
def leaf_from_rows(n, S, one_rows):
    tt = [0] * (1 << len(S))
    for r in one_rows:
        tt[r] = 1
    return {'wires': list(S), 'tt': tt}, gate_mask(n, list(S), tt)


def verify_support_free_dodger(n, cert, satmap, p, leaves):
    """cert-correct, correct at p, each leaf a valid MidRich shape."""
    comb = 0
    for S, tt in leaves:
        assert len(tt) == (1 << len(S)), 'tt length'
        assert len(set(S)) == len(S), 'nodup'
        comb |= gate_mask(n, S, tt)
    ok_cert = all(bit(comb, bidx(a)) == (1 if satmap[a] else 0) for a in cert)
    ok_p = bit(comb, bidx(p)) == (1 if satmap[p] else 0)
    return {'cert_correct': ok_cert, 'correct_at_p': ok_p}


# ----------------------------------------------------------------------
# main
# ----------------------------------------------------------------------
def main():
    out = {'meta': {
        'instrument': 'g2_leaf_pin_rerun.py - the G2 leaf-semantics pin: the '
                      'MidRich leaf is the FULL truth table on <= w wires '
                      '(BridgeAc0R MidRich/midEvalR/patIdx verified against '
                      'the banked code); the miniature re-run per window by '
                      'three exact methods (CSP existence, function/pair '
                      'enumeration, the pinned forced-leaf condition), plus '
                      'the support-scope finding.',
        'honesty': 'FILTER instrument; exact ONLY at these tiny windows '
                   '(n in {6,8}, w in {1,2}, s <= 3, the class enumerated); '
                   'out of window: Lean quantifiers, larger n.  A window '
                   'that fails is a banked negative.  There is NO P = NP '
                   'claim and NO P != NP claim of any kind here or '
                   'downstream.  NO P vs NP claim anywhere.',
        'runtime_note': 'all verdicts recomputed from the BANKED '
                        'gate_mask/sat_of_bits code (intersection_correct.py '
                        'verbatim) - the labels and the leaf semantics are '
                        'the bank ones, never re-invented.',
    }}

    # ---------- PIN CHECK: the base recount vs the banked counts ----------
    pin = {}
    for key, banked in sup['function_identity_class_checks'].items():
        tag, n = eval(key)
        w = 2 if tag == 'w2' else 1
        items, masks = build_base(n, w)
        pin['%s_n%d_w%d' % (tag, n, w)] = {
            'recomputed_base_leaves': len(items),
            'banked_base_gates_checked': banked['base_gates_checked'],
            'match': len(items) == banked['base_gates_checked']}
    out['pin_base_recount'] = pin
    print('PIN base recount:', {k: v['match'] for k, v in pin.items()}, flush=True)

    SIDE = os.path.join(ROOT, 'record', 'data', 'g2_leaf_pin_windows.json')
    windows = []
    cache = {}
    if os.path.exists(SIDE):
        try:
            cache = {r['tag']: r for r in json.load(open(SIDE))}
            print('resuming: %d cached window records' % len(cache), flush=True)
        except Exception:
            cache = {}

    def run_window(tag, n, w, caps, cert, satmap, banked_sup, banked_N,
                   entering, banked_enter_dodge, probe, pair_caps=None):
        if tag in cache and all(('csp_cap%d' % c) in cache[tag] for c in caps) \
                and 'forced_leaf' in cache[tag]:
            windows.append(cache[tag])
            print('%-22s (cached)' % tag, flush=True)
            return cache[tag]
        rec = {'tag': tag, 'n': n, 'w': w, 'cert': cert,
               'on_cert': [a for a in cert if satmap[a]],
               'off_cert': [a for a in cert if not satmap[a]],
               'banked_supplied': banked_sup, 'banked_N_pairs': banked_N,
               'entering_point': entering}
        # CSP (exact existence) at each cap
        for cap in caps:
            t = time.perf_counter()
            csp = csp_supplied(n, w, cap, cert, satmap)
            if csp == 'VACUOUS':
                rec['csp_cap%d' % cap] = {
                    'verdict': 'VACUOUS (no cert-correct <=%d-leaf OR-function exists: '
                               'the banked vacuity rule F-A3 - never a datum)' % cap,
                    'reproduces_banked': (not banked_sup),
                    'seconds': round(time.perf_counter() - t, 1)}
            else:
                rec['csp_cap%d' % cap] = {
                    'supplied': sorted(csp),
                    'reproduces_banked': sorted(csp) == sorted(banked_sup),
                    'seconds': round(time.perf_counter() - t, 1)}
        # FORCED-leaf prediction (the pinned miniature)
        t = time.perf_counter()
        fs = forced_supplied(n, w, cert, satmap)
        vac = any(rec.get('csp_cap%d' % c, {}).get('verdict', '').startswith('VACUOUS')
                  for c in caps)
        rec['forced_leaf'] = {
            'predicted_supplied': sorted(fs),
            'matches_banked': ('n/a-vacuous-class' if vac
                               else sorted(fs) == sorted(banked_sup)),
            'seconds': round(time.perf_counter() - t, 1)}
        # ENUM + pair counts where cheap
        items, base_masks = build_base(n, w)
        rec['N_base_leaves'] = len(items)
        if n <= 8 and w <= 2:
            capmax = max(caps)
            t = time.perf_counter()
            try:
                funcs = enum_or_functions(n, w, capmax, items, base_masks)
                fresh = [p for p in pts(n) if p not in cert]
                # function-level supplied set at capmax
                cert_idx = [(bidx(a), 1 if satmap[a] else 0) for a in cert]
                correct_fn = [m for m in funcs
                              if all(bit(m, ai) == wv for ai, wv in cert_idx)]
                if not correct_fn:
                    rec['enum_cap%d' % capmax] = {
                        'N_or_functions': len(funcs),
                        'verdict': 'VACUOUS (no cert-correct function: F-A3)',
                        'reproduces_banked': (not banked_sup),
                        'seconds': round(time.perf_counter() - t, 1)}
                else:
                    sup_fn = []
                    for p in fresh:
                        i, want = bidx(p), (1 if satmap[p] else 0)
                        if not any(bit(m, i) == want for m in correct_fn):
                            sup_fn.append(p)
                    rec['enum_cap%d' % capmax] = {
                        'N_or_functions': len(funcs),
                        'N_cert_correct_functions': len(correct_fn),
                        'supplied': sorted(sup_fn),
                        'reproduces_banked': sorted(sup_fn) == sorted(banked_sup),
                        'seconds': round(time.perf_counter() - t, 1)}
            except MemoryError:
                rec['enum_cap%d' % capmax] = {'skipped': 'memory'}
        # pair-level counts (the ledger's units) where cheap
        if pair_caps:
            for s_cap in pair_caps:
                t = time.perf_counter()
                try:
                    N, dodge = pair_level(n, w, s_cap, cert, satmap, items,
                                          base_masks, probe)
                    rec['pairs_restle%d' % s_cap] = {
                        'N_cert_correct_pairs': N,
                        'N_matches_banked': (N == banked_N) if banked_N is not None else None,
                        'dodging_pairs': dodge,
                        'entering_dodge_matches_banked':
                            (dodge.get(entering) == banked_enter_dodge),
                        'seconds': round(time.perf_counter() - t, 1)}
                except MemoryError:
                    rec['pairs_restle%d' % s_cap] = {'skipped': 'memory'}
        windows.append(rec)
        print('%-14s csp=%s forced=%s' % (
            tag, rec.get('csp_cap%d' % caps[0], {}).get('reproduces_banked'),
            rec['forced_leaf']['matches_banked']), flush=True)
        return rec

    def bank_windows_sidecar():
        json.dump(windows, open(SIDE, 'w'), indent=1)

    # ---------- the census windows ----------
    for (n, s) in [(6, 1), (6, 2), (6, 3), (8, 1), (8, 2), (8, 3)]:
        rung = census_row(n, s)
        cert = rung['cert']
        satmap = row_labels(rung)
        entering = rung['entering_point']
        single = rung['variants']['SINGLE']
        full = rung['variants']['FULL']
        # the census readings: SINGLE = head support<=w, rest <=s (<= s+1
        # leaves); FULL = head from the <=s class, rest <=s (<= 2s leaves)
        bsup_single = single.get('supplied_points', [])
        bsup_full = full.get('supplied_points', [])
        run_window('census(%d,%d)-SINGLE' % (n, s), n, 2, [s + 1], cert, satmap,
                   bsup_single, single.get('N_cert_correct_pairs'),
                   entering,
                   None,
                   probe=[entering],
                   pair_caps=[s] if (n == 6 and s <= 3) or (n == 8 and s <= 1) else None)
        if bsup_single != bsup_full:
            run_window('census(%d,%d)-FULL' % (n, s), n, 2, [2 * s], cert, satmap,
                       bsup_full, full.get('N_cert_correct_pairs'),
                       entering, None, probe=[entering], pair_caps=None)
        else:
            windows[-1]['full_same_as_single'] = True

    # ---------- the A5 w=1 window (two readings, s = 1..3) ----------
    a5 = sup['a5_window_w1']
    for name, rd in a5['readings'].items():
        cert = rd['cert']
        for s_key, ps in rd['per_s'].items():
            s = int(s_key)
            # labels: the tracked language over ALL 256 points, banked
            # sat_of_bits (labels_match_satOfBits = the banked check)
            n = 8
            satmap = {p: sat_of_bits(p) for p in pts(n)}
            # cross-check the five A5 labels against the banked row
            assert [int(satmap[p]) for p in a5['A5']] == a5['labels_match_satOfBits']
            run_window('a5-%s-s%d' % (name, s), n, 1, [s + 1], cert, satmap,
                       ps['supplied_points'], ps['N_cert_correct_pairs'],
                       rd['entering_candidate'],
                       ps['entering_point_datum']['dodging_pairs'],
                       probe=[rd['entering_candidate']],
                       pair_caps=[s])

    bank_windows_sidecar()
    out['windows'] = windows

    # ---------- the (6,1) DODGER DIAGNOSTICS (the mismatch's resolution) ----------
    rung = census_row(6, 1)
    cert = rung['cert']
    satmap = row_labels(rung)
    items, base_masks = build_base(6, 2)
    cert_idx = [(bidx(a), 1 if satmap[a] else 0) for a in cert]
    correct_pairs = []
    for h in base_masks:
        for r in base_masks:
            m = h | r
            if all(bit(m, i) == w2 for i, w2 in cert_idx):
                correct_pairs.append((h, r, m))
    p110 = bidx('110000')
    dodgers = [t for t in correct_pairs if bit(t[2], p110) == (1 if satmap['110000'] else 0)]
    # classify: a dodging pair whose REST is the constant-false leaf is a
    # 1-EFFECTIVE-leaf dodger (the head alone does the cert work)
    const0_mask = 0
    d1 = [t for t in dodgers if t[1] == const0_mask]
    d2 = [t for t in dodgers if t[1] != const0_mask]
    # name representative structures
    def struct(mh):
        for m, (S, tt) in items:
            if m == mh:
                return {'wires': S, 'tt': tt}
        return None
    reps = []
    seen_struct = set()
    for (h, r, m) in dodgers:
        key = (struct(h), struct(r))
        k2 = json.dumps(key)
        if k2 not in seen_struct:
            seen_struct.add(k2)
            reps.append({'head': struct(h), 'rest': struct(r)})
        if len(reps) >= 10:
            break
    out['d61_diagnostics'] = {
        'entering_cert': cert,
        'entering_point_at_s1': '101000',
        'banked_ledger_at_110000': {'err_fraction': 0.847765, 'dodging_pairs': 109},
        'recomputed_cert_correct_pairs': len(correct_pairs),
        'recomputed_dodgers_at_110000': len(dodgers),
        'matches_banked': len(correct_pairs) == 716 and len(dodgers) == 109,
        'one_effective_leaf_dodgers_rest_const0': len(d1),
        'two_leaf_dodgers': len(d2),
        'representative_dodger_structures': reps[:10],
        'resolution_note': 'the (6,1) mismatch dissolves under the pin: '
                           '(i) the miniature\'s (6,1) "prediction" applied '
                           'the s>=2 OFF set {000000,101000} to a cert whose '
                           'OFF set is {000000} ONLY (cert = A[:-1]: the '
                           'entering point 101000 is NOT an OFF constraint '
                           'at s=1 - it ENTERS at s=2), so the forced-leaf '
                           'conclusion "every leaf covering 100000 contains '
                           '110***" is FALSE at (6,1): the 2-wire leaf '
                           '{x0=1,x1=0} covers 100000, is silent on 000000, '
                           'and dodges 110***; the 2-leaf pair {x0^x1}'
                           '{x0=1,x1=0}+{x0=0,x1=1} is cert-correct and '
                           'correct at 110000; (ii) under the PINNED '
                           'truth-table semantics there are ADDITIONALLY '
                           '1-effective-leaf dodgers the subcube miniature '
                           'cannot express (e.g. the XOR on wires [0,1]: it '
                           'fires on BOTH ON points and is silent at 000000 '
                           'and 110000).  Under the CORRECT per-window OFF '
                           'set the pinned forced-leaf condition predicts '
                           'NOT SUPPLIED at (6,1) - matching the ledger.',
    }
    print('d61: pairs=%d dodgers=%d (banked 716/109) match=%s' % (
        len(correct_pairs), len(dodgers),
        out['d61_diagnostics']['matches_banked']), flush=True)

    # ---------- the SUPPORT-SCOPE FINDING ----------
    scope = {
        'finding': 'the supply datum is a <=w-SUPPORT-scoped property.  The '
                   'support-FREE clause (Block5u SelDagOne / B5V OrFnDatum '
                   'quantify over ALL MidRich, any support) is FALSE at '
                   'every window whose cert-correct class is nonempty: a '
                   'single leaf with support = all n wires can realize the '
                   'cert labeling extended by any value at the fresh points, '
                   'so a cert-correct support-free OR-function correct at '
                   'the entering point ALWAYS exists (trivial dodger).  The '
                   'enumerated census class (support <= w) excludes it; the '
                   'empirical 0-mismatch cross-check sampled leaves from the '
                   'census base pool only, so it could not see the gap.',
        'exhibits': [],
    }
    # trivial dodger at (6,2): one leaf = the ON-cert labeling, support all 6
    n, s = 6, 2
    rung = census_row(n, s)
    cert = rung['cert']
    satmap = row_labels(rung)
    p = rung['entering_point']
    on_rows = [bidx(a) for a in cert if satmap[a]]
    lf, m = leaf_from_rows(n, list(range(n)), on_rows)
    ex = verify_support_free_dodger(n, cert, satmap, p, [(lf['wires'], lf['tt'])])
    scope['exhibits'].append({
        'window': 'census(6,2)', 'kind': 'trivial (single leaf, support = all 6)',
        'leaf': lf, 'entering_point': p, **ex})
    # structured dodger at (6,2): {x0=1,x1=0,x2=0} OR {x0=0,x1=1}
    l1, _ = leaf_from_rows(n, [0, 1, 2], [0b100])
    l2, _ = leaf_from_rows(n, [0, 1], [0b01])
    ex2 = verify_support_free_dodger(n, cert, satmap, p, [(l1['wires'], l1['tt']), (l2['wires'], l2['tt'])])
    scope['exhibits'].append({
        'window': 'census(6,2)', 'kind': 'structured 2-leaf (supports [0,1,2] and [0,1])',
        'leaves': [l1, l2], 'entering_point': p, **ex2})
    # the support-free CSP check at (6,2): w = n => every fresh point dodges
    csp_free = csp_supplied(n, 6, 3, cert, satmap)
    scope['csp_support_free_cap3_supplied_at_6_2'] = sorted(csp_free)
    scope['verdict'] = ('the support-free supply is EMPTY at (6,2) (and at '
                        'every window with a cert-correct class): the '
                        'misclassification clause as quantified in '
                        'Block5u/B5V can never be supplied by a census of a '
                        'support-bounded class.  The honest repair (G2\'s '
                        'formal shape): scope the clause by the support '
                        'bound (SelDagOneW), matching ResistsDag\'s existing '
                        'dagSupportW scoping.')
    out['support_scope_finding'] = scope
    print('scope: support-free supplied at (6,2):', sorted(csp_free), flush=True)

    out['runtime_total_s'] = round(time.perf_counter() - T0, 1)
    json.dump(out, open(OUT_PATH, 'w'), indent=1)
    print('written %s (%ss)' % (OUT_PATH, out['runtime_total_s']), flush=True)


if __name__ == '__main__':
    main()
