"""ANTIMULT-CHECK - the non-vacuity check for the anti-multiplicity premise
(stallAntiMultHyp) at the toy windows - the data question K4's closure leaves
open (Block2.lean §8).

THE PREMISE (Block2.lean §8): `stall_failure_explained_antiMult` is PROVEN
under hfullCS + stallAntiMultHyp - the anti-multiplicity premise: each support
point lies in <= 1 CHOSEN tight cube. Via `antiMult_lone` this collapses to a
PARTITION: every chosen tight cube contains exactly its owner (and no other
support point). The premise's non-vacuity on the REAL certificate families is
the open question: at fractional rungs the pairing-cube geometry is 2-3-pointed
- do the actual A-sets + weights admit a tight choice with singleton
support-multiplicity?

THE CHECK, per rung (the toy windows' 11 banked WITNESS rows in
record/data/d_checker_results.json):

1.  THE RECONSTRUCTION: the bank stores per-rung sizes + cover events but NOT
    the A-sets or the LP weights w - so the verbatim loop (rung_npar.run_s /
    d_checker.rung_check's iteration: packing_lp -> nu*>s ? WITNESS :
    integer_cover -> errs[0] append) is re-run per rung via d_checker's
    exec-head (build_masks / vec_covers_flags / admissible_mask reused), and
    the reconstruction is CROSS-CHECKED against the banked row (A_size, on,
    off, nu*, verdict). A mismatch aborts (exit 1) - no silent drift.
2.  THE CAP, derived honestly: packing_lp's constraint is b_ub = ones - every
    admissible pattern's covered support weight <= 1 - so cap = 1.0 in the
    LP's normalization (nu* is the mass at that scale; the Lean scaled-integer
    cap is its lift, the receipt form 2*M = cap*(2s+1) with cap = 1 at the
    fractional rung). Sanity datum: the max admissible-cube support load at
    the LP optimum must read back ~ cap (banked as cap_max_load_sanity).
3.  THE SUPPORT: the non-zero-weight ON points (w > 1e-9) with their weights,
    at the resolution LP (the packing_lp call whose nu* triggered the WITNESS).
4.  THE TIGHT CUBES: admissible patterns whose covered SUPPORT weight = cap
    (float tol 1e-6). The tight cubes' support-multiplicity histogram (1-/2-/3-
    pointed ...) is the pairing-cube-geometry datum.
5.  THE ANTI-MULT TEST: a valid tight choice covering ALL support points with
    no support point in two chosen cubes exists IFF every support point q has
    a PRIVATE TIGHT cube - a tight cube containing q and NO other support
    point (necessity: q's chosen cube's other support member would sit in two
    chosen cubes; sufficiency: the private cubes are distinct - owners differ,
    and each contains only its owner - and cover everything). Note the
    structural corollary (derivable, reported when it bites): a private tight
    cube's load is exactly w(q), so it exists only if w(q) = cap.

OUTPUT: the printed per-rung table + the bank record/data/antimult_check.json
(per rung: cap-method, support size, private-tight-cube fraction, verdict).

HONESTY: this is a FILTER check feeding the §8 header's open data question -
NOT a proof, and NOT a non-vacuity proof. A FAILS verdict at the real rungs
would mean the anti-mult theorem is closed-but-vacuous there (the honest
finding: the fractional rungs' next premise needed); a SATISFIABLE verdict is
the non-vacuity datum. NO P vs NP claim anywhere.

Usage: python antimult_check.py
"""

import os
import sys
import json
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
RECD = os.path.join(ROOT, 'record', 'data')
BANK_IN = os.path.join(RECD, 'd_checker_results.json')
BANK_OUT = os.path.join(RECD, 'antimult_check.json')

sys.path.insert(0, HERE)
import d_checker            # noqa: E402  (its load_head execs rung_npar's head)

TOL = 1e-6                  # the float tolerance on the weights/tightness
WT_TOL = 1e-9               # the support-membership tolerance


def re_run_rung(ns, s):
    """THE VERBATIM LOOP (rung_npar.run_s / d_checker.rung_check's iteration),
    instrumented only to capture the resolution LP's (nu*, w) and the A-set."""
    np_ = ns['np']
    T = ns['T']
    Tarr = ns['Tarr']
    inputs = ns['inputs']
    packing_lp = ns['packing_lp']
    integer_cover = ns['integer_cover']
    predict_all = ns['predict_all']
    A = []
    nu_out, w_out, verdict = None, None, None
    for step in range(1200):
        on_pts = [x for x in A if T[x] == 1]
        off_pts = [x for x in A if T[x] == 0]
        if not on_pts:
            errs = [inputs[i] for i in np_.flatnonzero(Tarr == 1)]
            A.append(errs[0])
            continue
        nu, w = packing_lp(on_pts, off_pts)
        if nu is not None and nu > s:
            verdict = f'WITNESS (nu* = {round(nu, 3)} > {s})'
            nu_out, w_out = nu, w
            break
        cover = integer_cover(on_pts, off_pts, s)
        if cover is None:
            verdict = 'WITNESS (no integer s-cover)'
            break
        errs = [inputs[i] for i in np_.flatnonzero(predict_all(cover) != (Tarr == 1))]
        if not errs:
            verdict = 'COLLAPSE'
            break
        A.append(errs[0])
    on_final = [x for x in A if T[x] == 1]
    off_final = [x for x in A if T[x] == 0]
    return {'A': A, 'on_pts': on_final, 'off_pts': off_final,
            'nu': nu_out, 'w': w_out, 'verdict': verdict}


def check_rung(ns, n, s, bank_row):
    """the anti-multiplicity check at one rung's resolution certificate."""
    N = ns['N']
    N_PAT = ns['N_PAT']
    Z, O = ns['Z'], ns['O']
    T = ns['T']
    admissible_mask = ns['admissible_mask']
    covers_flags = ns['covers_flags']

    rec = re_run_rung(ns, s)

    # ---- the reconstruction cross-check vs the banked row (no silent drift) ----
    xcheck = {
        'A_size': (rec['A'] and len(rec['A'])) == bank_row.get('A_size'),
        'on': len(rec['on_pts']) == bank_row.get('on'),
        'off': len(rec['off_pts']) == bank_row.get('off'),
        'verdict': rec['verdict'] == bank_row.get('verdict'),
        'nu_star': (rec['nu'] is not None and bank_row.get('nu_star') is not None
                    and abs(float(rec['nu']) - float(bank_row['nu_star'])) < TOL),
    }
    if not all(xcheck.values()):
        print('  !! RECONSTRUCTION MISMATCH vs the banked row at (n=%d, s=%d): %s'
              % (n, s, xcheck), flush=True)
        sys.exit(1)

    on_pts, off_pts, w = rec['on_pts'], rec['off_pts'], rec['w'] or {}
    nu = rec['nu']

    # ---- the cap (honestly derived) + its sanity read-back ----
    cap = 1.0     # packing_lp's b_ub = ones: every admissible cube's load <= 1

    # ---- the support: the non-zero-weight ON points ----
    sup = [(x, round(float(w.get(x, 0.0)), 9)) for x in on_pts if w.get(x, 0.0) > WT_TOL]
    zero_w = len(on_pts) - len(sup)
    if not sup:
        return {'n': n, 's': s, 'verdict': 'NO-SUPPORT (empty support at the resolution LP)',
                'cap': cap, 'cap_method': CAP_METHOD, 'support': [],
                'zero_weight_on_points': zero_w, 'nu_star': round(float(nu), 6),
                'reconstruction_crosscheck': xcheck}

    # ---- the load structure over ALL 3^n patterns (vectorized, the reused masks) ----
    adm = admissible_mask(off_pts)
    load = np.zeros(N_PAT, dtype=np.float64)
    flags_of_sup = {}
    for x, wt in sup:
        f = covers_flags(x)
        flags_of_sup[x] = f
        load += wt * f.astype(np.float64)
    del flags_of_sup

    is_tight = adm & (np.abs(load - cap) < TOL)
    tight_idx = np.flatnonzero(is_tight)
    # the tight cubes' support-multiplicity histogram (the pairing-cube geometry)
    mult = np.zeros(tight_idx.size, dtype=np.int64)
    for x, _wt in sup:
        mult += covers_flags(x)[tight_idx].astype(np.int64)
    hist = {str(k): int(v) for k, v in zip(*np.unique(mult, return_counts=True))} \
        if tight_idx.size else {}

    cap_max = float(load[adm].max()) if (adm & (load > 0)).any() else 0.0

    # ---- the per-support-point anti-mult test ----
    details = []
    n_private = 0
    n_tight_any = 0
    blocked = []
    for x, wt in sup:
        fq = covers_flags(x)
        other = load - wt * fq.astype(np.float64)     # the load minus q's own weight
        private = adm & fq & (np.abs(other) < TOL)    # covers no OTHER support point
        has_private_tight = bool((private & is_tight).any())
        has_tight = bool((fq & is_tight).any())
        has_private_cube = bool(private.any())
        n_private += 1 if has_private_tight else 0
        n_tight_any += 1 if has_tight else 0
        n_tight_cov = int((fq & is_tight).sum())
        if not has_private_tight:
            blocked.append({'point': x, 'weight': wt,
                            'tight_cubes_covering_it': n_tight_cov,
                            'has_private_cube_non_tight': has_private_cube})
        details.append({'point': x, 'weight': wt, 'tight_cubes_covering_it': n_tight_cov,
                        'has_tight_cube': has_tight,
                        'has_private_tight_cube': has_private_tight})

    frac = n_private / len(sup)
    full_cs_frac = n_tight_any / len(sup)
    verdict = ('SATISFIABLE (hAntiMult HOLDS: every support point owns a private '
               'tight cube - the choice = one per owner, a partition)'
               if n_private == len(sup) else
               'FAILS (hAntiMult FAILS at this rung: %d/%d support points lack a '
               'private tight cube)' % (len(blocked), len(sup)))

    return {'n': n, 's': s, 'verdict': verdict,
            'cap': cap, 'cap_method': CAP_METHOD,
            'cap_max_load_sanity': round(cap_max, 6),
            'nu_star': round(float(nu), 6),
            'mass_ratio_check': (2 * float(nu), 'vs cap*(2s+1) =', cap * (2 * s + 1)),
            'support_size': len(sup),
            'zero_weight_on_points': zero_w,
            'support': [{'point': x, 'weight': wt} for x, wt in sup],
            'tight_cube_count': int(tight_idx.size),
            'tight_cube_multiplicity_hist': hist,
            'full_cs_fraction': round(full_cs_frac, 4),
            'private_tight_cube_fraction': round(frac, 4),
            'support_points_with_private_tight_cube': n_private,
            'blocked_owners': blocked,
            'per_point': details,
            'reconstruction_crosscheck': xcheck}


CAP_METHOD = ('cap = 1.0 in packing_lp\'s normalization (its constraint is '
              'b_ub = ones: every admissible pattern\'s covered support weight <= 1; '
              'nu* is the mass at that scale; the Lean scaled-integer cap is its lift, '
              'the receipt form 2*M = cap*(2s+1) with cap = 1 at the fractional rung). '
              'Sanity: cap_max_load_sanity = the max admissible-cube support load at '
              'the LP optimum, read back ~ cap.')


def short(v):
    if v.startswith('SATISF'):
        return 'SATISF'
    if v.startswith('FAILS'):
        return 'FAILS'
    if v.startswith('NO-SUP'):
        return 'NOSUP'
    return '????'


def main():
    t_all0 = time.perf_counter()
    print('=' * 78)
    print('ANTIMULT-CHECK - the anti-multiplicity premise\'s non-vacuity at the toy windows')
    print('  premise: each support point lies in <= 1 CHOSEN tight cube (antiMult_lone:')
    print('  the partition form - every chosen tight cube contains exactly its owner)')
    print('  test: every support point owns a PRIVATE TIGHT cube (tight, and no other')
    print('  support member) <=> a valid tight choice exists (see the docstring\'s proof)')
    print('  HONESTY: a FILTER check feeding the Block2 §8 open data question, not a proof.')
    print('           No P vs NP claim anywhere.')
    print('=' * 78, flush=True)

    bank = json.load(open(BANK_IN, encoding='utf-8'))
    rows = {(r['n'], r['s']): r for r in bank['runs']}
    print('bank consulted: %s (%d runs)' % (BANK_IN, len(rows)), flush=True)

    results = []
    ns_cache = {}
    for (n, s), row in sorted(rows.items()):
        ns = ns_cache.get(n)
        if ns is None:
            print('loading the n=%d exec-head (rung_npar\'s vectorized machinery)...' % n,
                  flush=True)
            ns = ns_cache[n] = d_checker.load_head(n)
        t0 = time.perf_counter()
        res = check_rung(ns, n, s, row)
        res['elapsed_s'] = round(time.perf_counter() - t0, 1)
        results.append(res)
        sup = res.get('support', [])
        wts = ', '.join('%s:%g' % (d['point'], d['weight']) for d in
                        (res.get('per_point') or []))
        hist = res.get('tight_cube_multiplicity_hist', {})
        print('(n=%2d, s=%2d) nu*=%-6s |A|=%d (ON %d, OFF %d) | support %d (zero-w %d) | %s'
              % (n, s, res['nu_star'], row['A_size'], row['on'], row['off'],
                 res.get('support_size', 0), res.get('zero_weight_on_points', 0),
                 res['verdict'][:72]), flush=True)
        print('    weights: %s' % (wts or '-'))
        print('    tight cubes: %s | multiplicity hist (support members per tight cube): %s'
              % (res.get('tight_cube_count', 0), hist or '-'))
        print('    full-CS fraction %.3f | private-tight-cube fraction %.3f | %.1fs'
              % (res.get('full_cs_fraction', float('nan')),
                 res.get('private_tight_cube_fraction', float('nan')),
                 res['elapsed_s']), flush=True)
        for b in res.get('blocked_owners', [])[:12]:
            print('    !! blocked owner %s (w=%g): %d tight cube(s) cover it, none private'
                  % (b['point'], b['weight'], b['tight_cubes_covering_it']), flush=True)
        if len(res.get('blocked_owners', [])) > 12:
            print('    ... (%d blocked owners total, all banked)'
                  % len(res['blocked_owners']), flush=True)

    print()
    print('FINAL TABLE (the anti-multiplicity premise\'s non-vacuity at the toy windows)')
    hdr = (' n   s   nu*    support  tight_cubes  mult(1/2/3+pt)  fullCS  private  verdict')
    print(hdr)
    print('-' * len(hdr))
    for r in results:
        h = r.get('tight_cube_multiplicity_hist', {})
        hsum = '/'.join(str(h.get(str(k), 0)) for k in (1, 2, 3)) + \
               ('/%d' % sum(v for k, v in h.items() if int(k) > 3)
                if any(int(k) > 3 for k in h) else '')
        print(' %2d %3d  %-6s %5d %12d %14s %7s %8s  %s'
              % (r['n'], r['s'], r['nu_star'], r.get('support_size', 0),
                 r.get('tight_cube_count', 0), hsum,
                 '-' if 'full_cs_fraction' not in r else '%.2f' % r['full_cs_fraction'],
                 '-' if 'private_tight_cube_fraction' not in r
                 else '%.2f' % r['private_tight_cube_fraction'],
                 short(r['verdict'])))

    n_ok = sum(1 for r in results if r['verdict'].startswith('SATISF'))
    n_fail = sum(1 for r in results if r['verdict'].startswith('FAILS'))
    fr = [r for r in results if abs(r['nu_star'] * 2 - round(r['nu_star'] * 2)) < TOL
          and r['nu_star'] != round(r['nu_star'])]
    print()
    print('OVERALL at the toy windows: %d rungs SATISFIABLE, %d FAILS'
          % (n_ok, n_fail))
    if fr:
        for r in fr:
            print('  the FRACTIONAL rung(s) (nu* = s + 1/2, the receipt form '
                  '2M = cap(2s+1), cap = 1): %s'
                  % ', '.join('(n=%d, s=%d, nu*=%s)' % (r['n'], r['s'], r['nu_star'])
                              for r in fr))
            print('  -> the fractional rungs\' verdict: %s' % r['verdict'])
    print()
    print('HONESTY: per-rung FILTER data feeding the Block2 §8 header\'s open data')
    print('question (the anti-mult premise\'s non-vacuity on the REAL certificate')
    print('families) - not a proof, not a non-vacuity proof. A FAILS verdict at the')
    print('real rungs would mean the anti-mult theorem is closed-but-vacuous there')
    print('(the fractional rungs\' next premise needed); SATISFIABLE is the datum.')
    print('No P vs NP claim anywhere.')

    out = {'meta': {
        'instrument': 'antimult_check.py - the anti-multiplicity premise\'s non-vacuity '
                      'check at the toy windows (the Block2 §8 open data question)',
        'premise': ('stallAntiMultHyp: each support point lies in <= 1 CHOSEN tight cube; '
                    'via antiMult_lone the partition form - every chosen tight cube '
                    'contains exactly its owner'),
        'test': ('a valid tight choice covering ALL support points with no support point '
                 'in two chosen cubes exists IFF every support point q has a PRIVATE '
                 'TIGHT cube (tight = its covered support weight = cap; private = it '
                 'contains no other support point). Necessity: q\'s chosen cube\'s other '
                 'support member would sit in two chosen cubes. Sufficiency: the private '
                 'cubes are distinct (owners differ, each contains only its owner) and '
                 'cover everything. Structural corollary (derivable): a private tight '
                 'cube\'s load is exactly w(q), so it exists only if w(q) = cap.'),
        'cap_method': CAP_METHOD,
        'reconstruction': ('the bank d_checker_results.json stores sizes + cover events '
                           'but NOT the A-sets or the weights w - the verbatim loop '
                           '(packing_lp -> nu*>s ? WITNESS : integer_cover -> errs[0] '
                           'append) is re-run per rung via d_checker\'s exec-head '
                           '(build_masks / vec_covers_flags / admissible_mask reused) '
                           'and CROSS-CHECKED vs the banked row (A_size, on, off, nu*, '
                           'verdict); any mismatch aborts exit 1'),
        'rungs': ['%d,%d' % (r['n'], r['s']) for r in results],
        'fractional_rungs': ['%d,%d' % (r['n'], r['s']) for r in fr],
        'honesty': ('FILTER-check: per-rung EMPIRICAL data feeding the Block2 §8 open '
                    'data question, NOT a proof and NOT a non-vacuity proof; a FAILS '
                    'verdict means the anti-mult theorem is closed-but-vacuous at that '
                    'rung (the fractional rungs\' next premise needed). '
                    'No P vs NP claim anywhere.'),
        'runtime_total_s': round(time.perf_counter() - t_all0, 1),
    }, 'runs': results}
    os.makedirs(RECD, exist_ok=True)
    with open(BANK_OUT, 'w', encoding='utf-8') as f:
        json.dump(out, f, indent=1)
    print()
    print('JSON banked: %s (%d runs)' % (BANK_OUT, len(results)))
    print('total runtime: %.1fs' % (time.perf_counter() - t_all0))
    sys.exit(0)


if __name__ == '__main__':
    main()
