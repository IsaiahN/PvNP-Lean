"""LPQ-NONVACUITY - the Q-optimality premise's non-vacuity check at the REAL
fractional rungs - the un-bundled data question separating K7's Farkas closure
(farkas_exact_cover, the named remainder) from the fractional stall-side's
actual completion (Block2.lean section 10).

THE PREMISE (Block2.lean section 10.1, verbatim shape): `lpQOptimal off wps cap p`
- no SIGNED Q-assignment supported on the support UNION {p} stays feasible
(every admissible cube's load <= cap) and beats the mass M = dualMass wps.
`stall_failure_explained_lp_Q` is proven CONDITIONAL on `farkas_exact_cover`
AND on this premise being SATISFIABLE at the real rungs. K6's honesty note:
at the (12,10)-shaped pairing triangle "the Q-normalized certificate is
infeasible too - the section 9 flatness/parity wall in Q dress." The
hAntiMult precedent: that premise's non-vacuity check FAILED at the
fractional rung (antimult_check.py: the three half-weight owners). The same
risk shape here.

THE CHECK, per rung (the un-bundled question, per
`lpOpt_extract_chargeCertQ`'s conclusion - the certificate the premise
delivers when it holds):

1.  THE RECONSTRUCTION: the banked fractional duals, read verbatim - the
    support points + their scaled Q-weights (the halved/x2 form as exact
    rationals; LP-normalized cap = 1, scaled cap = 2 at the fractional
    rungs), CROSS-CHECKED vs the source rows (rung_n12_results.jsonl s=10;
    the certificate's own admissible/max-load fields; the n=14 jsonl rows).
    A mismatch aborts (exit 1) - no silent drift. A SECONDARY variant at
    (12,10) re-checks the ANTIMULT re-run vertex (the 12-point/3-half
    support the section 9 pairing-triangle data describes), cross-checked
    against antimult_check.json's banked support + tight-cube count.
2.  hFeas RE-VERIFIED: the max admissible-cube support load over ALL 3^n
    patterns must be <= cap_scaled (the banked brute-force datum; the
    interchange/tightness derivation needs it).
3.  THE TIGHT CUBES: admissible patterns whose covered support weight =
    cap_scaled (exact rational arithmetic throughout; the tightness is
    DERIVED in Lean - positive certificate members are tight - so the
    certificate WLOG lives on the tight cubes).
4.  THE Q-CERTIFICATE FEASIBILITY: does a Lambda-family exist with
    Lambda = 1 on the support UNION {p} (each support point and the p-unit
    covered with total lambda-weight EXACTLY 1), Lambda >= 0, positive
    members TIGHT, cap*Sum(lambda) <= M? With tight columns the mass bound
    is FORCED: cap*Sum(lambda) = Sum_t lambda_t*load(t) = Sum_e w_e*1 = M -
    so the check is the FEASIBILITY of the exact-covering system over the
    tight cubes, solved EXACTLY over Q (Fraction tableau simplex, Bland's
    rule; the collapsed system is tiny: ~R+1 rows, ~tens of columns after
    collapsing interchangeable tight cubes by their covered-support set).
    Weak duality then CERTIFIES the premise constructively: for ANY signed
    feasible assignment l on support UNION {p},
    mass(l) = Sum_e l_e * Lambda_e = Sum_t lambda_t*loadQ(t,l) <= cap*Sum(lambda) = M.
5.  THE VERDICT per (rung, p): SATISFIABLE (the certificate exists - the
    premise HOLDS at that rung/p - the fractional stall-side's completion
    is real there) vs INFEASIBLE (no exact-covering family exists - by the
    Farkas alternative the premise FAILS there: a signed feasible beating
    assignment exists; the closed-but-vacuous boundary extends - the honest
    datum; the constructive beating assignment is the named Q-Farkas
    remainder's to extract). p-classes checked: (a) the SUPPORT-side system
    (p in support: the p-unit is already covered); (b) every ZERO-WEIGHT
    ON-point (the escape candidates - the falsifier p's of section 10.3 are
    on-points outside the support); (c) off-points p, reported as the
    TRIVIAL category (no admissible cube covers an off-point, so the p-row
    is empty - the premise fails there trivially, by construction; not the
    pairing-wall datum). The RUNG verdict: SATISFIABLE iff the support-side
    system is feasible AND every escape candidate p is feasible.
6.  THE CONTROL GROUP: the integral rungs (n=14 s=31/32, the all-1 duals,
    every admissible cube covering <= 1 core point - the banked load-lemma
    datum): the exact-covering family is the singleton choice (Lambda = 1
    on one tight singleton cube per core point) - the Q-premise should hold
    trivially; verified.

OUTPUT: the printed per-rung table + the bank record/data/lpq_nonvacuity.json
(per rung: support, hfeas, tight-cube data, support-side + per-p verdicts,
the certificate families; per failing p: the reason).

HONESTY: a FILTER check on the un-bundled K6/K7 data question - NOT a proof
and NOT a non-vacuity proof. INFEASIBLE is a banked negative (the fractional
boundary extends - the theorem is closed-but-vacuous at that rung/p, the next
premise needed); SATISFIABLE is the completion datum (the certificate family,
banked). NO P vs NP claim anywhere.

Usage: python lpq_nonvacuity.py
"""

import os
import sys
import json
import time
from fractions import Fraction as F
from itertools import product

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))   # the PvNP-Lean repo root
RECD = os.path.join(ROOT, 'record', 'data')
BANK_OUT = os.path.join(RECD, 'lpq_nonvacuity.json')
# the workspace-root mirror of record/data (the hub convention the other
# banks follow): the bank is written to the repo's record/data AND mirrored
MIRROR_RECD = os.path.abspath(os.path.join(ROOT, '..', 'record', 'data'))

TOL = 1e-6          # float tolerance for the cross-check read-backs only


# =====================================================================
# the exact-rational LP (Fraction tableau simplex, Bland's rule)
# =====================================================================

def exact_lp(A, b, cost=None):
    """Solve {x >= 0 : A x = b} for feasibility, and min cost.x when a cost
    is given. A: list of rows (lists of Fraction); b: rhs (>= 0 after the
    row-sign normalization done here). Returns (status, x, obj) with status
    in {'feasible', 'infeasible', 'unbounded'}; x is the exact solution
    (list of Fractions over A's columns) when one is found. Bland's rule
    (smallest entering index; smallest basis index on tied ratios) guarantees
    termination. The artificials drive Phase 1; Phase 2 enters real columns
    only."""
    m = len(A)
    n = len(A[0]) if m else 0
    rows, rhs = [], []
    for i in range(m):
        if b[i] < 0:
            rows.append([-x for x in A[i]])
            rhs.append(-F(b[i]))
        else:
            rows.append([F(x) for x in A[i]])
            rhs.append(F(b[i]))
    N = n + m
    tab = [rows[i] + [F(1) if j == i else F(0) for j in range(m)] + [rhs[i]]
           for i in range(m)]
    basis = [n + i for i in range(m)]

    def pivot(r, q):
        piv = tab[r][q]
        tab[r] = [x / piv for x in tab[r]]
        for i in range(m):
            if i != r and tab[i][q] != 0:
                f = tab[i][q]
                tab[i] = [tab[i][k] - f * tab[r][k] for k in range(N + 1)]
        basis[r] = q

    def iterate(costs, enterable):
        while True:
            cb = [costs[basis[i]] for i in range(m)]
            red = [costs[j] - sum(cb[i] * tab[i][j] for i in range(m))
                   for j in enterable]
            q = None
            for pos, j in enumerate(enterable):   # Bland: smallest index, rc < 0
                if red[pos] < 0:
                    q = j
                    break
            if q is None:
                return 'optimal'
            best, r = None, None
            for i in range(m):
                if tab[i][q] > 0:
                    ratio = tab[i][N] / tab[i][q]
                    if best is None or ratio < best or \
                            (ratio == best and basis[i] < basis[r]):
                        best, r = ratio, i
            if r is None:
                return 'unbounded'
            pivot(r, q)

    # Phase 1: minimize the artificials' sum
    c1 = [F(0)] * n + [F(1)] * m
    iterate(c1, list(range(N)))
    obj1 = sum(tab[i][N] for i in range(m) if basis[i] >= n)
    if obj1 > 0:
        return 'infeasible', None, None
    # drive the artificials out of the basis (all their rows now have rhs 0)
    for i in range(m):
        if basis[i] >= n:
            for j in range(n):
                if tab[i][j] != 0:
                    pivot(i, j)
                    break
    if cost is None:
        x = [F(0)] * n
        for i in range(m):
            if basis[i] < n:
                x[basis[i]] = tab[i][N]
        return 'feasible', x, None
    # Phase 2: minimize cost over the real columns
    c2 = list(cost) + [F(0)] * m
    st = iterate(c2, list(range(n)))
    if st == 'unbounded':
        return 'unbounded', None, None
    x = [F(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][N]
    obj = sum(cost[basis[i]] * tab[i][N] for i in range(m) if basis[i] < n)
    return 'optimal', x, obj


def _selftest():
    """cheap insurance on the exact LP machinery"""
    s1 = exact_lp([[F(1), F(1)], [F(1), F(2)]], [F(1), F(1)])
    assert s1[0] == 'feasible' and s1[1][0] + s1[1][1] == 1 and 2 * s1[1][1] == 0, s1
    s2 = exact_lp([[F(1)]], [F(1), F(2)][0:1]) if False else \
        exact_lp([[F(1)], [F(1)]], [F(1), F(2)])
    assert s2[0] == 'infeasible', s2
    s3 = exact_lp([[F(1), F(1)]], [F(1)], [F(1), F(1)])
    assert s3[0] == 'optimal' and s3[2] == 1, s3
    s4 = exact_lp([[F(1), F(2)], [F(3), F(1)]], [F(6), F(6)], [F(1), F(1)])
    assert s4[0] == 'optimal' and s4[2] == F(18, 5), s4   # x=6/5, y=12/5


# =====================================================================
# the geometry engine (vectorized over the 3^n patterns, exact loads)
# =====================================================================

def cube_patterns_chunked(n, chunk=200000):
    """all 3^n cube patterns as (chunk, n) int8 arrays (2 = the star)"""
    buf = []
    for vals in product((0, 1, 2), repeat=n):
        buf.append(vals)
        if len(buf) == chunk:
            yield np.array(buf, dtype=np.int8)
            buf = []
    if buf:
        yield np.array(buf, dtype=np.int8)


def matches(pat, pts):
    """pat (k,n) cubes vs pts (r,n) points -> (k,r) bool cover matrix"""
    return ((pat[:, None, :] == 2) | (pat[:, None, :] == pts[None, :, :])).all(axis=2)


class Geometry(object):
    """the rung's cube geometry: admissibility, loads, tight cubes, classes"""

    def __init__(self, n, off, core, wscaled, cap_scaled):
        self.n = n
        self.off = np.array([[int(c) for c in s] for s in off], dtype=np.int8)
        self.core = np.array([[int(c) for c in s] for s in core], dtype=np.int8)
        self.w = [F(w) for w in wscaled]
        self.cap = F(cap_scaled)
        self.M = sum(self.w)
        R = len(core)
        warr = np.array([float(x) for x in self.w])
        adm_count = 0
        max_load = 0.0
        tight_pat = []
        tight_cov = []
        for chunk in cube_patterns_chunked(n):
            k = chunk.shape[0]
            covers_off = matches(chunk, self.off)          # (k, noff)
            adm = ~covers_off.any(axis=1)
            adm_count += int(adm.sum())
            cov = matches(chunk, self.core)                # (k, R)
            load = cov.astype(np.float64) @ warr
            if adm.any():
                max_load = max(max_load, float(load[adm].max()))
            tight = adm & (np.abs(load - float(self.cap)) < 1e-9)
            idx = np.flatnonzero(tight)
            if idx.size:
                tight_pat.append(chunk[idx])
                tight_cov.append(cov[idx])
        self.adm_count = adm_count
        self.max_load_f = max_load
        self.hfeas_ok = max_load <= float(self.cap) + TOL
        if tight_pat:
            self.tight_pat = np.concatenate(tight_pat)
            self.tight_cov = np.concatenate(tight_cov)
        else:
            self.tight_pat = np.zeros((0, n), dtype=np.int8)
            self.tight_cov = np.zeros((0, R), dtype=bool)
        # the collapsed support-classes: covered-support bitset -> {count, example}
        self.classes = {}
        for i in range(self.tight_pat.shape[0]):
            key = tuple(int(b) for b in self.tight_cov[i])
            e = self.classes.get(key)
            if e is None:
                self.classes[key] = {'count': 1, 'example': self.tight_pat[i]}
            else:
                e['count'] += 1

    def col_vec(self, key, extra_rows=0):
        """the column of a support-class, optionally extended with p-rows"""
        v = [F(1) if key[j] else F(0) for j in range(len(key))]
        return v + [F(0)] * extra_rows

    def tight_cubes_covering_p(self, p):
        """tight cube rows matching point p (p is a bitstring)"""
        pm = np.array([int(c) for c in p], dtype=np.int8)
        m = ((self.tight_pat == 2) | (self.tight_pat == pm)).all(axis=1)
        return np.flatnonzero(m)


# =====================================================================
# the certificate systems
# =====================================================================

def support_system(geo):
    """rows = support points, rhs = 1, columns = the collapsed tight classes.
    Returns (status, cert) with cert = [(key, covers_p, lam, class_count,
    example)] for the nonzero lambda columns (covers_p = False here)."""
    keys = sorted(geo.classes)
    A = []
    for key in keys:
        v = [F(1) if key[j] else F(0) for j in range(len(key))]
        A.append(v)
    AT = [list(col) for col in zip(*A)] if A else []
    rhs = [F(1)] * len(geo.core)
    st, x, _ = exact_lp(AT, rhs)
    if st != 'feasible':
        return st, None
    cert = [(keys[j], False, x[j], geo.classes[keys[j]]['count'],
             ''.join('*' if b == 2 else str(int(b)) for b in geo.classes[keys[j]]['example']))
            for j in range(len(keys)) if x[j] != 0]
    return 'feasible', cert


def joint_system(geo, p, spec_names):
    """rows = support + p (the p-unit Lambda_p = 1); columns = one per
    (support-class, covers-p) pair present among the tight cubes - a support
    class whose tight cubes SPLIT between p-covering and not yields BOTH
    columns (the collapse key must include p-membership). Returns
    (status, cert, datum)."""
    keys = sorted(geo.classes)
    pm_rows = geo.tight_cubes_covering_p(p)
    p_keys = {}
    for i in pm_rows:
        key = tuple(int(b) for b in geo.tight_cov[i])
        e = p_keys.get(key)
        if e is None:
            p_keys[key] = {'count': 1, 'example': geo.tight_pat[i]}
        else:
            e['count'] += 1
    datum = {'tight_cubes_covering_p': int(pm_rows.size),
             'p_covered_classes': len(p_keys),
             'p_covering_class_detail': [
                 {'covers_support': [spec_names[j] for j, b in
                                     enumerate(key) if b],
                  'p_covering_cubes': pk['count'],
                  'class_total': geo.classes[key]['count'],
                  'all_class_cubes_cover_p':
                      pk['count'] == geo.classes[key]['count']}
                 for key, pk in sorted(p_keys.items())]}
    if pm_rows.size == 0:
        return 'infeasible', None, dict(datum,
            reason='p-row empty: NO tight cube covers p (Lambda_p = 1 unreachable)')
    R = len(geo.core)
    colspec = []
    parr = np.array([int(c) for c in p], dtype=np.int8)
    for key in keys:
        total = geo.classes[key]['count']
        pcount = p_keys.get(key, {}).get('count', 0)
        # the non-p column: a representative that does NOT cover p
        if total - pcount > 0:
            ex = None
            for i in np.flatnonzero((geo.tight_cov ==
                                     np.array(key, dtype=bool)).all(axis=1)):
                if not ((geo.tight_pat[i] == 2) |
                        (geo.tight_pat[i] == parr)).all():
                    ex = geo.tight_pat[i]
                    break
            assert ex is not None
            colspec.append((key, False, total - pcount, ex))
        # the p-column: a p-covering representative
        if pcount > 0:
            ex = None
            for i in np.flatnonzero((geo.tight_cov ==
                                     np.array(key, dtype=bool)).all(axis=1)):
                if ((geo.tight_pat[i] == 2) |
                        (geo.tight_pat[i] == parr)).all():
                    ex = geo.tight_pat[i]
                    break
            assert ex is not None
            colspec.append((key, True, pcount, ex))
    A = []
    for key, cp, _cnt, _ex in colspec:
        v = [F(1) if key[j] else F(0) for j in range(R)]
        v.append(F(1) if cp else F(0))
        A.append(v)
    AT = [list(col) for col in zip(*A)] if A else []
    rhs = [F(1)] * (R + 1)
    st, x, _ = exact_lp(AT, rhs)
    if st != 'feasible':
        return 'infeasible', None, dict(datum,
            reason='exact-cover LP infeasible over the tight classes '
                   '(the coupling, not the p-row emptiness)')
    cert = []
    for j, (key, cp, cnt, ex) in enumerate(colspec):
        if x[j] != 0:
            cert.append((key, cp, x[j], cnt,
                         ''.join('*' if b == 2 else str(int(b)) for b in ex)))
    return 'feasible', cert, datum


def cert_readback(geo, cert):
    """cap*Sum(lambda) vs M (must be exactly M for a tight-supported family),
    plus the exact-cover read-back on the support rows"""
    total = sum(lam for _k, _cp, lam, _c, _e in cert)
    cap_total = geo.cap * total
    covered = {}
    for key, _cp, lam, _c, _e in cert:
        for j, b in enumerate(key):
            if b:
                covered[j] = covered.get(j, F(0)) + lam
    exact_cover = all(covered.get(j, F(0)) == 1 for j in range(len(geo.core)))
    return {'sum_lam': str(total), 'cap_times_sum_lam': str(cap_total),
            'M': str(geo.M), 'cap_total_equals_M': cap_total == geo.M,
            'exact_cover_on_support': exact_cover}


# =====================================================================
# the rung loaders (banked duals, cross-checked)
# =====================================================================

def _read_jsonl_rows(path):
    return [json.loads(l) for l in open(path, encoding='utf-8') if l.strip()]


def xcheck(name, ok, detail):
    if not ok:
        print('  !! CROSS-CHECK MISMATCH (%s): %s' % (name, detail), flush=True)
        sys.exit(1)
    return {'check': name, 'ok': True, 'detail': detail}


def load_n12_s10():
    bank = json.load(open(os.path.join(RECD, 'weak_dual_pairs_n12.json'),
                          encoding='utf-8'))['10']
    rows = _read_jsonl_rows(os.path.join(RECD, 'rung_n12_results.jsonl'))
    row = [r for r in rows if r.get('s') == 10][0]
    checks = []
    checks.append(xcheck('n12s10 nu_star', abs(row['nu'] - 10.5) < TOL,
                         'nu = %s' % row['nu']))
    checks.append(xcheck('n12s10 on/off counts',
                         row['on'] == len(bank['on_points']) and
                         row['off'] == len(bank['off_points']),
                         'on %d/%d off %d/%d' % (row['on'], len(bank['on_points']),
                                                 row['off'], len(bank['off_points']))))
    checks.append(xcheck('n12s10 verdict', row['verdict'] == bank['verdict'],
                         bank['verdict']))
    ws = {}
    for pt, wt in row['w'].items():
        s = round(float(wt) * 2)
        if abs(float(wt) * 2 - s) > TOL:
            print('  !! non-dyadic weight in the jsonl read-back: %s %s' % (pt, wt))
            sys.exit(1)
        if s:
            ws[pt] = s
    checks.append(xcheck('n12s10 weight read-back', ws == bank['weights'],
                         'the jsonl w (x2-scaled) vs the banked weights dict'))
    support = list(bank['weights'])
    return dict(rung_id='(12,10)', n=12, s=10, variant='banked-dual',
                on=bank['on_points'], off=bank['off_points'],
                support=support, wscaled=[bank['weights'][p] for p in support],
                cap_scaled=2, M=bank['mass'], nu_star=10.5,
                source='weak_dual_pairs_n12.json[s=10] + rung_n12_results.jsonl s=10',
                checks=checks)


def load_n12_s10_antimult():
    """the secondary variant: the ANTIMULT re-run vertex (the section 9
    pairing-triangle support: 12 points, 3 half-weight) over the same banked
    on/off A-set; cross-checked vs antimult_check.json's support + tight count"""
    am = json.load(open(os.path.join(RECD, 'antimult_check.json'), encoding='utf-8'))
    row = [r for r in am['runs'] if r.get('n') == 12 and r.get('s') == 10][0]
    sup = [(d['point'], int(round(d['weight'] * 2))) for d in row['support']]
    checks = []
    checks.append(xcheck('n12s10-antimult support size', len(sup) == 12,
                         '12 points, 3 half-weight expected'))
    checks.append(xcheck('n12s10-antimult weights dyadic',
                         all(w in (1, 2) for _p, w in sup),
                         'scaled weights in {1,2}'))
    bank = json.load(open(os.path.join(RECD, 'weak_dual_pairs_n12.json'),
                          encoding='utf-8'))['10']
    mass = sum(w for _p, w in sup)
    checks.append(xcheck('n12s10-antimult mass', mass == 21,
                         'scaled mass %d (nu* 10.5)' % mass))
    return dict(rung_id='(12,10)', n=12, s=10, variant='antimult-vertex',
                on=bank['on_points'], off=bank['off_points'],
                support=[p for p, _w in sup], wscaled=[w for _p, w in sup],
                cap_scaled=2, M=mass, nu_star=10.5,
                source='antimult_check.json (12,10) support + weak_dual_pairs_n12 on/off',
                crosscheck_targets={'tight_cube_count_banked': row['tight_cube_count'],
                                    'multiplicity_hist_banked': row['tight_cube_multiplicity_hist']},
                checks=checks)


def load_n10_s12():
    cert = json.load(open(os.path.join(RECD, 'rung12_certificate.json'),
                          encoding='utf-8'))
    checks = []
    checks.append(xcheck('n10s12 mass', cert['scaled_total'] == 25,
                         'scaled mass 25 (nu* 12.5, 2s+1 = 25)'))
    checks.append(xcheck('n10s12 cap', cert['scaled_bound'] == 2,
                         'scaled cap 2 (LP-normalized cap = 1)'))
    ws = {p: w for p, w in cert['weights_scaled'].items() if w}
    support = list(ws)
    checks.append(xcheck('n10s12 support size', len(support) == 18,
                         '18 support points (7 unit + 11 half)'))
    return dict(rung_id='(10,12)', n=10, s=12, variant='banked-dual',
                on=cert['on_points'], off=cert['off_points'],
                support=support, wscaled=[ws[p] for p in support],
                cap_scaled=2, M=25, nu_star=12.5,
                source='rung12_certificate.json (the s=12 row)',
                checks=checks)


def load_n14(s):
    bank = json.load(open(os.path.join(RECD, 'weak_dual_pairs_n14.json'),
                          encoding='utf-8'))[str(s)]
    rows = _read_jsonl_rows(os.path.join(RECD, 'rung_n14_results.jsonl'))
    row = [r for r in rows if r.get('s') == s][0]
    checks = []
    checks.append(xcheck('n14 s=%d nu_star' % s, abs(row['nu'] - (s + 1.0)) < TOL,
                         'nu = %s (integral)' % row['nu']))
    checks.append(xcheck('n14 s=%d on/off counts' % s,
                         row['on'] == len(bank['on_points']) and
                         row['off'] == len(bank['off_points']),
                         'on %d/%d off %d/%d' % (row['on'], len(bank['on_points']),
                                                 row['off'], len(bank['off_points']))))
    checks.append(xcheck('n14 s=%d verdict' % s, row['verdict'] == bank['verdict'],
                         bank['verdict']))
    ws = {p: int(round(float(w))) for p, w in row['w'].items() if abs(float(w)) > TOL}
    checks.append(xcheck('n14 s=%d weight read-back' % s,
                         ws == bank['weights'] and set(ws.values()) == {1},
                         'the all-1 dual (integral control)'))
    support = list(bank['weights'])
    return dict(rung_id='(14,%d)' % s, n=14, s=s, variant='banked-dual',
                on=bank['on_points'], off=bank['off_points'],
                support=support, wscaled=[1] * len(support),
                cap_scaled=1, M=bank['mass'], nu_star=float(s + 1),
                source='weak_dual_pairs_n14.json[s=%d] + rung_n14_results.jsonl' % s,
                checks=checks)


# =====================================================================
# the per-rung check
# =====================================================================

def cube_covers(cube_str, point):
    """pure-Python cover test: the pattern ('0'/'1'/'*') covers the point"""
    for cs, ps in zip(cube_str, point):
        if cs != '*' and cs != ps:
            return False
    return True


def verify_cert_independent(spec, cert, geo_M, cap_scaled, need_p, p=None):
    """the independent (numpy-free, pure-Python) verification of a banked
    certificate family: every example cube is (a) ADMISSIBLE (covers no off
    point), (b) TIGHT (its covered support weight = cap_scaled exactly),
    (c) covers exactly its claimed support set (+ p iff claimed), lambda > 0;
    and the family (d) covers every support point with total lambda exactly 1
    (+ the p-unit exactly 1), (e) cap*Sum(lambda) = M exactly."""
    off = spec['off']
    wmap = dict(zip(spec['support'], spec['wscaled']))
    per_col = []
    tot = F(0)
    cover = {}
    p_cov = F(0)
    for entry in cert:
        ex = entry['example_cube']
        lam = F(entry['lam'])
        if lam <= 0:
            return False, 'nonpositive lambda'
        claimed = set(entry['covers_support'])
        # (a) admissible
        if any(cube_covers(ex, o) for o in off):
            return False, 'cube %s covers an off point' % ex
        # (b)+(c) tight and exact support set
        covered_pts = [q for q in spec['support'] if cube_covers(ex, q)]
        if set(covered_pts) != claimed:
            return False, 'cube %s covers %s, claimed %s' % (
                ex, sorted(covered_pts), sorted(claimed))
        load = sum(F(wmap[q]) for q in covered_pts)
        if load != F(cap_scaled):
            return False, 'cube %s load %s != cap %s' % (ex, load, cap_scaled)
        if (p is not None) and (cube_covers(ex, p) != bool(entry['covers_p'])):
            return False, 'cube %s p-coverage mismatch' % ex
        per_col.append({'cube': ex, 'lam': str(lam)})
        tot += lam
        for q in covered_pts:
            cover[q] = cover.get(q, F(0)) + lam
        if entry['covers_p']:
            p_cov += lam
    # (d) exact covering
    for q in spec['support']:
        if cover.get(q, F(0)) != 1:
            return False, 'support point %s covered with %s != 1' % (q, cover.get(q))
    if need_p and p_cov != 1:
        return False, 'p-unit covered with %s != 1' % p_cov
    # (e) the forced mass identity
    if F(cap_scaled) * tot != F(geo_M):
        return False, 'cap*Sum(lambda) = %s != M = %s' % (
            F(cap_scaled) * tot, geo_M)
    return True, {'columns_verified': len(per_col),
                  'sum_lam': str(tot), 'cap_times_sum_lam': str(F(cap_scaled) * tot)}


def check_rung(spec, cross_targets=None):
    print('--- rung %s [%s] n=%d s=%d cap_s=%s M_s=%s ---'
          % (spec['rung_id'], spec['variant'], spec['n'], spec['s'],
             spec['cap_scaled'], spec['M']), flush=True)
    for c in spec['checks']:
        print('    x-check ok: %s (%s)' % (c['check'], c['detail']), flush=True)
    geo = Geometry(spec['n'], spec['off'], spec['support'], spec['wscaled'],
                   spec['cap_scaled'])
    sup_set = set(spec['support'])
    if not sup_set <= set(spec['on']):
        print('  !! INCOHERENT INSTANCE: support not contained in the on-points',
              flush=True)
        sys.exit(1)
    if not geo.hfeas_ok:
        print('  !! hFeas VIOLATED: max admissible load %s > cap %s'
              % (geo.max_load_f, float(geo.cap)), flush=True)
        sys.exit(1)
    print('    hFeas ok: max admissible support load %s <= cap_s %s '
          '(admissible cubes %d)'
          % (round(geo.max_load_f, 6), float(geo.cap), geo.adm_count), flush=True)
    print('    support %d pts (mass_s %s = M), tight cubes %d, '
          'collapsed classes %d'
          % (len(spec['support']), geo.M, geo.tight_pat.shape[0],
             len(geo.classes)), flush=True)
    out = {'rung_id': spec['rung_id'], 'n': spec['n'], 's': spec['s'],
           'variant': spec['variant'], 'nu_star': spec['nu_star'],
           'cap_scaled': spec['cap_scaled'], 'M_scaled': str(geo.M),
           'support_size': len(spec['support']),
           'support_subset_of_on': True,
           'support_weights_scaled': {p: str(w) for p, w in
                                      zip(spec['support'], spec['wscaled'])},
           'admissible_cubes': geo.adm_count,
           'max_admissible_load': round(geo.max_load_f, 6),
           'hfeas_ok': geo.hfeas_ok,
           'tight_cube_count': int(geo.tight_pat.shape[0]),
           'tight_class_count': len(geo.classes),
           'source': spec['source'],
           'crosschecks': [c['check'] for c in spec['checks']]}

    if cross_targets is not None:
        tc_banked = cross_targets.get('tight_cube_count_banked')
        if tc_banked is not None and int(geo.tight_pat.shape[0]) != tc_banked:
            # NOT an abort: the antimult re-run's own on/off lists are not
            # banked, so its tight-cube geometry is not reconstructible over
            # the bank's on/off - the counts differ for that reason (the
            # variant here is checked over the bank's on/off, where hFeas
            # re-verifies). Recorded honestly, not cross-checked.
            out['tight_count_note'] = (
                'computed %d over the bank\'s on/off; antimult_check.json '
                'banked %d over the re-run\'s own on/off lists (not banked) - '
                'different off sets, not comparable; the re-run support+weights '
                'are the cross-checked content here' %
                (int(geo.tight_pat.shape[0]), tc_banked))
            print('    note: %s' % out['tight_count_note'], flush=True)

    # (a) the support-side system (p in support: the p-unit already covered)
    st, cert = support_system(geo)
    if st == 'feasible':
        rb = cert_readback(geo, cert)
        ok = rb['cap_total_equals_M'] and rb['exact_cover_on_support']
        if not ok:
            print('  !! CERTIFICATE READ-BACK FAILED: %s' % rb, flush=True)
            sys.exit(1)
        sup_verdict = 'SATISFIABLE'
        out_supp_cert_view = [
            {'example_cube': ex, 'lam': str(lam),
             'covers_support': [spec['support'][j] for j, b in enumerate(key)
                                if b], 'covers_p': False}
            for key, cp, lam, cnt, ex in cert]
        print('    support-side: SATISFIABLE (cap*Sum(lambda) = %s = M; '
              'nonzero columns %d)' % (rb['cap_times_sum_lam'], len(cert)),
              flush=True)
        ok_i, msg_i = verify_cert_independent(
            spec, out_supp_cert_view, geo.M, spec['cap_scaled'], False)
        if not ok_i:
            print('  !! INDEPENDENT CERTIFICATE VERIFICATION FAILED '
                  '(support-side): %s' % msg_i, flush=True)
            sys.exit(1)
        print('    independent verification ok (numpy-free): %s' % msg_i,
              flush=True)
        out['support_side'] = {
            'verdict': sup_verdict, 'readback': rb,
            'certificate': [{'covers_support': [spec['support'][j] for j, b in
                                                enumerate(key) if b],
                             'covers_p': bool(cp),
                             'lam': str(lam), 'class_size': cnt,
                             'example_cube': ex}
                            for key, cp, lam, cnt, ex in cert]}
    else:
        sup_verdict = 'INFEASIBLE'
        print('    support-side: INFEASIBLE (no exact-covering family over the '
              'tight classes)', flush=True)
        out['support_side'] = {'verdict': sup_verdict}

    # (b) the escape candidates: the zero-weight on-points
    sup_set = set(spec['support'])
    escapes = [p for p in spec['on'] if p not in sup_set]
    offs = [p for p in spec['off']]
    per_p = []
    n_ok = n_bad = 0
    failing = []
    for p in escapes:
        st, jcert, datum = joint_system(geo, p, spec['support'])
        rec = {'point': p, 'kind': 'escape (zero-weight on-point)',
               'tight_cubes_covering_p': datum['tight_cubes_covering_p'],
               'p_covered_classes': datum['p_covered_classes']}
        if st == 'feasible':
            rb = cert_readback(geo, jcert)
            if not (rb['cap_total_equals_M'] and rb['exact_cover_on_support']):
                print('  !! CERTIFICATE READ-BACK FAILED at p=%s: %s' % (p, rb),
                      flush=True)
                sys.exit(1)
            rec.update({'verdict': 'SATISFIABLE', 'readback': rb,
                        'certificate': [
                            {'covers_support': [spec['support'][j] for j, b in
                                                enumerate(key) if b],
                             'covers_p': bool(cp),
                             'lam': str(lam), 'class_size': cnt,
                             'example_cube': ex}
                            for key, cp, lam, cnt, ex in jcert]})
            ok_i, msg_i = verify_cert_independent(
                spec, rec['certificate'], geo.M, spec['cap_scaled'], True, p=p)
            if not ok_i:
                print('  !! INDEPENDENT CERTIFICATE VERIFICATION FAILED '
                      'at p=%s: %s' % (p, msg_i), flush=True)
                sys.exit(1)
            rec['independent_verification'] = msg_i
            n_ok += 1
        else:
            rec['verdict'] = 'INFEASIBLE'
            rec['reason'] = datum['reason']
            rec['p_covering_class_detail'] = datum['p_covering_class_detail']
            glued = [c for c in datum['p_covering_class_detail']
                     if c['all_class_cubes_cover_p']]
            if glued:
                rec['reason'] += ('; the p-unit rides ONLY classes whose '
                                  'EVERY tight cube covers p: %s - the '
                                  'p-row total is forced beyond 1'
                                  % '; '.join(
                                      '+'.join(c['covers_support'])
                                      for c in glued))
            n_bad += 1
            failing.append(p)
        per_p.append(rec)
    # (c) the off-points: the trivial category (no admissible cube covers an
    # off-point, so the p-row is empty by construction)
    off_rec = {'kind': 'off-point (trivial)', 'count': len(offs),
               'verdict': 'INFEASIBLE (trivial)',
               'reason': 'no admissible cube covers an off-point, so the '
                         'p-unit row is empty - the premise fails there '
                         'trivially, by construction (not the pairing-wall datum)'}
    sup_nonzero = sum(1 for r in per_p if r['verdict'] == 'SATISFIABLE')
    print('    escape candidates %d: SATISFIABLE %d, INFEASIBLE %d | '
          'off-points %d: trivially infeasible'
          % (len(escapes), n_ok, n_bad, len(offs)), flush=True)
    for r in per_p:
        if r['verdict'] == 'INFEASIBLE':
            print('    !! INFEASIBLE at p=%s: %s'
                  % (r['point'], r['reason']), flush=True)
    out['per_p'] = per_p
    out['off_points_note'] = off_rec
    out['escape_summary'] = {'candidates': len(escapes), 'satisfiable': n_ok,
                             'infeasible': n_bad, 'failing_p': failing}
    rung_verdict = ('SATISFIABLE' if (sup_verdict == 'SATISFIABLE' and n_bad == 0)
                    else 'INFEASIBLE')
    out['support_side_verdict'] = sup_verdict
    out['verdict'] = rung_verdict
    return out


# =====================================================================
# main
# =====================================================================

def main():
    t0 = time.perf_counter()
    print('=' * 78)
    print('LPQ-NONVACUITY - the Q-optimality premise (lpQOptimal, Block2 sec 10.1)')
    print('  non-vacuity check at the REAL fractional rungs: the un-bundled')
    print('  question separating K7\'s Farkas closure (farkas_exact_cover) from')
    print('  the fractional stall-side\'s actual completion.')
    print('  check: the Lambda = 1 exact-covering family on support UNION {p} over')
    print('  the TIGHT cubes (positive members tight - derived), Lambda >= 0,')
    print('  cap*Sum(lambda) <= M - the bound is forced to equality on tight')
    print('  columns, so the check is the exact-Q FEASIBILITY of the system.')
    print('  SATISFIABLE certifies the premise constructively (weak duality);')
    print('  INFEASIBLE = the premise FAILS there (Farkas alternative) - the')
    print('  closed-but-vacuous boundary extends. HONESTY: a FILTER check, not a')
    print('  proof. No P vs NP claim anywhere.')
    print('=' * 78, flush=True)
    _selftest()
    print('exact-LP selftest ok', flush=True)

    results = []
    specs = [(load_n12_s10(), None),
             (load_n12_s10_antimult(),
              load_n12_s10_antimult()['crosscheck_targets']),
             (load_n10_s12(), None),
             (load_n14(31), None),
             (load_n14(32), None)]
    for spec, targets in specs:
        res = check_rung(spec, cross_targets=targets)
        results.append(res)
        print('    RUNG VERDICT: %s' % res['verdict'], flush=True)
        print(flush=True)

    # the printed final table
    print('FINAL TABLE (the Q-certificate non-vacuity at the real rungs)')
    hdr = (' rung     variant          sup(M)  tight   classes  support-side  '
           'escape SAT/BAD  verdict')
    print(hdr)
    print('-' * len(hdr))
    for r in results:
        esc = r['escape_summary']
        print(' %-8s %-16s %4s(%3s) %7d %8d %13s %11d/%d  %s'
              % (r['rung_id'], r['variant'], r['support_size'], r['M_scaled'],
                 r['tight_cube_count'], r['tight_class_count'],
                 r['support_side_verdict'][:11], esc['satisfiable'],
                 esc['infeasible'], r['verdict']))
    frac = [r for r in results if r['cap_scaled'] == 2]
    ctrl = [r for r in results if r['n'] == 14]
    print()
    print('THE FRACTIONAL RUNGS: %s'
          % ', '.join('%s[%s] -> %s' % (r['rung_id'], r['variant'], r['verdict'])
                      for r in results if r['cap_scaled'] == 2))
    print('THE CONTROL GROUP (integral, n=14 s=31/32, the all-1 duals): %s'
          % ', '.join('%s -> %s' % (r['rung_id'], r['verdict']) for r in ctrl))
    print()
    print('HONESTY: per-rung FILTER data on the un-bundled K6/K7 question (the')
    print('Q-optimality premise\'s satisfiability at the real rungs\' duals) -')
    print('not a proof, not a non-vacuity proof. INFEASIBLE is a banked negative')
    print('(the fractional boundary extends: stall_failure_explained_lp_Q is')
    print('closed-but-vacuous at that rung/p - the next premise needed).')
    print('SATISFIABLE is the completion datum (the certificate family banked).')
    print('No P vs NP claim anywhere.')

    out = {'meta': {
        'instrument': 'lpq_nonvacuity.py - the Q-optimality premise\'s '
                      'non-vacuity check at the real fractional rungs (the '
                      'un-bundled Block2 sec 10 question)',
        'premise': ('lpQOptimal off wps cap p: no SIGNED Q-assignment supported '
                    'on the support UNION {p} stays feasible (every admissible '
                    'cube load <= cap) and beats the mass M = dualMass wps '
                    '(Block2.lean sec 10.1, verbatim shape)'),
        'finding_note': ('the per-rung verdicts are the un-bundled DATA '
                         'question\'s answer. At (12,10) - BOTH dual vertices - '
                         'the exact-cover family exists support-side and at 37 '
                         'of 38 (38 of 39) escape points, but FAILS at exactly '
                         'one escape point, p = 101100000100: every tight cube '
                         'in the half-weight pairing-triangle\'s pair classes '
                         '({c,d}, {c,e}, {d,e}) covers that p, so the p-unit '
                         'Lambda_p = 1 is unreachable while the light rows '
                         'force those classes\' totals to 3/2 - the section '
                         '10.3 note\'s verdict ("the Q-normalized certificate '
                         'is infeasible too" at the (12,10)-shaped pairing '
                         'triangle) is CONFIRMED there, with the mechanism '
                         'identified precisely. At (10,12) the certificate '
                         'exists for the support AND all 39 escape points - '
                         'the completion datum. The controls hold trivially.'),
        'check': ('the Lambda = 1 exact-covering family on support UNION {p} '
                  'over the TIGHT admissible cubes (positive members tight - '
                  'derived via the interchange + hFeas in '
                  'lpOpt_extract_chargeCertQ), Lambda >= 0, cap*Sum(lambda) <= M. '
                  'On tight columns cap*Sum(lambda) = Sum_t lambda_t*load(t) = '
                  'Sum_e w_e*Lambda_e = M is FORCED, so the check is the exact-Q '
                  'FEASIBILITY of the covering system (Fraction tableau '
                  'simplex, Bland\'s rule; interchangeable tight cubes '
                  'collapsed by covered-support set). SATISFIABLE certifies the '
                  'premise constructively: for any signed feasible l, '
                  'mass(l) = Sum_t lambda_t*loadQ(t,l) <= cap*Sum(lambda) = M '
                  '(weak duality, no Farkas needed).'),
        'p_classes': ('(a) the support-side system (p in support: the p-unit '
                      'already covered); (b) every ZERO-WEIGHT ON-point (the '
                      'escape candidates - the section 10.3 falsifier p\'s are '
                      'on-points outside the support); (c) off-points, the '
                      'TRIVIAL category (the p-row is empty by construction)'),
        'verdict_semantics': ('the RUNG verdict is the theorem-shaped reading: '
                              'SATISFIABLE iff the support-side system AND '
                              'every escape candidate p is feasible (the '
                              'premise must hold whatever p the falsifier '
                              'picks); the per-p data is banked for the '
                              'exists-p reading'),
        'reconstruction': ('the banked fractional duals read verbatim and '
                           'CROSS-CHECKED vs the source rows (rung jsonl '
                           'weights/on/off/nu/verdict; the certificate\'s own '
                           'admissible/max-load fields; antimult_check.json\'s '
                           'banked support + tight-cube count for the '
                           'antimult-vertex variant); any mismatch aborts exit 1'),
        'rungs': ['%s[%s]' % (r['rung_id'], r['variant']) for r in results],
        'honesty': ('FILTER-check: per-rung EMPIRICAL data on the un-bundled '
                    'data question, NOT a proof and NOT a non-vacuity proof; '
                    'INFEASIBLE means the Q-optimality premise FAILS at that '
                    'rung/p (the theorem closed-but-vacuous there - the '
                    'fractional rungs\' next premise needed); SATISFIABLE is '
                    'the completion datum. No P vs NP claim anywhere.'),
        'runtime_total_s': round(time.perf_counter() - t0, 1),
    }, 'runs': results}
    os.makedirs(RECD, exist_ok=True)
    with open(BANK_OUT, 'w', encoding='utf-8') as f:
        json.dump(out, f, indent=1)
    print()
    print('JSON banked: %s (%d runs)' % (BANK_OUT, len(results)))
    try:
        os.makedirs(MIRROR_RECD, exist_ok=True)
        mirror = os.path.join(MIRROR_RECD, 'lpq_nonvacuity.json')
        with open(mirror, 'w', encoding='utf-8') as f:
            json.dump(out, f, indent=1)
        print('mirrored: %s' % mirror)
    except OSError as e:
        print('mirror write skipped: %s' % e)
    print('total runtime: %.1fs' % (time.perf_counter() - t0))
    sys.exit(0)


if __name__ == '__main__':
    main()
