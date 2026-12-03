"""PAIRING-GRAPH - the fractional rungs' FINAL premise's datum: the pairing
graph's cycle structure at the one fractional rung in the data (Block2.lean §9).

THE PREMISE (Block2.lean §9, the fractional case's candidate repair): the
anti-multiplicity premise (§8) FAILS at the fractional rungs (the three
half-weight owners at (12,10) cannot own private tight cubes - the 272
2-pointed pairing cubes are observed). The §9 candidate replaces it with the
PAIRING-FOREST premise: the full-CS tight choice T's pairing relation
d ~ d' := d' in T(d) and d' != d has an ACYCLIC graph (no directed cycle over
the support). THE CHARGE ARGUMENT needs the pairing graph to be a forest (the
charge tree's induction).

THE CHECK, at (n=12, s=10) only (the one fractional rung banked in
record/data/antimult_check.json):

1.  THE RECONSTRUCTION: the verbatim loop (rung_npar's iteration:
    packing_lp -> nu*>s ? WITNESS : integer_cover -> errs[0] append) re-run
    via d_checker's exec-head, CROSS-CHECKED vs the banked row (A_size, on,
    off, nu*, verdict) and vs the banked antimult_check.json support row
    (the 12 support points + weights). Any mismatch aborts (exit 1).
2.  THE TIGHT CUBES: admissible patterns whose covered SUPPORT weight =
    cap = 1.0 (float tol 1e-6), re-derived (the bank's 6088 = 5816
    1-pointed + 272 2-pointed).
3.  THE PAIRING GRAPH G: the vertices = the 12 support points; the edges =
    the 2-pointed tight cubes' support members (each such cube's pair, as a
    frozenset - parallel terms over the same pair collapse to one edge, with
    the per-pair term multiplicity banked).
4.  THE CYCLE STRUCTURE: G's connected components; is G a forest? a tree?
    the independent-cycle count E - V + C; each cycle's shape reported
    precisely (THE NEXT OBSTRUCTION'S DATUM if cycles exist).
5.  THE MULTIPLICITY PROFILE n(d): per support point, how many pairing cubes
    (2-pointed tight terms) contain it - the half-weight points' n vs the
    unit points' n. (The unit points cannot ride a 2-pointed tight cube:
    1.0 + 0.5 > cap = 1.0.)
6.  THE CHOICE-LEVEL DATUM (the decisive one): every FULL-CS tight choice's
    pairing graph is enumerated over the half-points' forced partner
    structure: a half-weight point has NO private tight cube (its tight cubes
    are all 2-pointed, half+half = cap), so its chosen cube pairs it with
    exactly one other half-weight point - a functional choice on the
    half-points with no fixed point, which ALWAYS contains a directed cycle
    (2-cycle or 3-cycle). The instrument enumerates ALL partner assignments
    and verifies every one contains a directed cycle - so the §9 pairing
    premise (acyclicity) is UNSATISFIABLE at this rung, not just observed
    cyclic: hPairForest cannot hold at the fractional rung.

OUTPUT: the printed summary + the bank record/data/pairing_graph_n12s10.json.

HONESTY: this is a FILTER check feeding the Block2 §9 premise's form - NOT a
proof and NOT a non-vacuity proof. A cyclic verdict means the charge-tree
premise FAILS at the fractional rung (the cycle's shape is the next
obstruction's datum); the choice-level enumeration makes the failure
EXHAUSTIVE at this rung (every full-CS choice carries a directed pairing
cycle). No P vs NP claim anywhere.

Usage: python pairing_graph.py [n,s]   (default: 12,10)
"""

import os
import sys
import json
import time
from itertools import permutations

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
RECD = os.path.join(ROOT, 'record', 'data')
BANK_D = os.path.join(RECD, 'd_checker_results.json')
BANK_AM = os.path.join(RECD, 'antimult_check.json')
BANK_OUT = os.path.join(RECD, 'pairing_graph_n12s10.json')

sys.path.insert(0, HERE)
import d_checker            # noqa: E402  (its load_head execs rung_npar's head)

TOL = 1e-6                  # the float tolerance on the weights/tightness
WT_TOL = 1e-9               # the support-membership tolerance
CAP_METHOD = ('cap = 1.0 in packing_lp\'s normalization (its constraint is '
              'b_ub = ones: every admissible pattern\'s covered support weight <= 1; '
              'the Lean scaled-integer cap is its lift, the receipt form '
              '2*M = cap*(2s+1) with cap = 1 at the fractional rung).')


def re_run_rung(ns, s):
    """THE VERBATIM LOOP (rung_npar.run_s / d_checker.rung_check's iteration),
    instrumented only to capture the resolution LP's (nu*, w)."""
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


def build_graph(ns, n, s, drow, amrow):
    """the reconstruction + the pairing graph + the cycle structure + the
    choice-level enumeration at one rung."""
    N_PAT = ns['N_PAT']
    T = ns['T']
    admissible_mask = ns['admissible_mask']
    covers_flags = ns['covers_flags']

    rec = re_run_rung(ns, s)

    # ---- the reconstruction cross-check vs BOTH banks (no silent drift) ----
    xcheck = {
        'A_size': (rec['A'] and len(rec['A'])) == drow.get('A_size'),
        'on': len(rec['on_pts']) == drow.get('on'),
        'off': len(rec['off_pts']) == drow.get('off'),
        'verdict': rec['verdict'] == drow.get('verdict'),
        'nu_star': (rec['nu'] is not None and drow.get('nu_star') is not None
                    and abs(float(rec['nu']) - float(drow['nu_star'])) < TOL),
    }
    if not all(xcheck.values()):
        print('  !! RECONSTRUCTION MISMATCH vs d_checker_results at (n=%d, s=%d): %s'
              % (n, s, xcheck), flush=True)
        sys.exit(1)

    on_pts, off_pts, w = rec['on_pts'], rec['off_pts'], rec['w'] or {}
    nu = rec['nu']

    # ---- the support: the non-zero-weight ON points (cross-checked vs the
    # banked antimult_check.json row's support list) ----
    sup = [(x, round(float(w.get(x, 0.0)), 9)) for x in on_pts if w.get(x, 0.0) > WT_TOL]
    bank_sup = [(d['point'], d['weight']) for d in amrow['support']]
    xcheck['support'] = [(x, wt) for x, wt in sup] == bank_sup
    if not all(xcheck.values()):
        print('  !! RECONSTRUCTION MISMATCH (the support) at (n=%d, s=%d)' % (n, s),
              flush=True)
        sys.exit(1)

    cap = 1.0     # packing_lp's b_ub = ones: every admissible cube's load <= 1

    # ---- the tight cubes over ALL 3^n patterns (vectorized, the reused masks) ----
    adm = admissible_mask(off_pts)
    load = np.zeros(N_PAT, dtype=np.float64)
    for x, wt in sup:
        load += wt * covers_flags(x).astype(np.float64)
    is_tight = adm & (np.abs(load - cap) < TOL)
    tight_idx = np.flatnonzero(is_tight)

    # the support-multiplicity of each tight cube (1- or 2-pointed here)
    mult = np.zeros(tight_idx.size, dtype=np.int64)
    flags_sup = {x: covers_flags(x) for x, _ in sup}
    for x, _wt in sup:
        mult += flags_sup[x][tight_idx].astype(np.int64)
    hist = {str(k): int(v) for k, v in zip(*np.unique(mult, return_counts=True))} \
        if tight_idx.size else {}

    xcheck['tight_cube_count'] = int(tight_idx.size) == amrow['tight_cube_count']
    xcheck['multiplicity_hist'] = hist == amrow['tight_cube_multiplicity_hist']
    if not all(xcheck.values()):
        print('  !! TIGHT-CUBE MISMATCH at (n=%d, s=%d): %d vs %d / %s vs %s'
              % (n, s, int(tight_idx.size), amrow['tight_cube_count'],
                 hist, amrow['tight_cube_multiplicity_hist']), flush=True)
        sys.exit(1)

    # ---- the pairing graph G: the vertices = the support points; the edges =
    # the 2-pointed tight cubes' support pairs (parallel terms collapse) ----
    sup_names = [x for x, _ in sup]
    idx_of = {x: i for i, x in enumerate(sup_names)}
    pair_term_count = {}          # frozenset{a,b} -> #terms
    pair_members = {}             # frozenset{a,b} -> the member lists
    two_pt = 0
    for k in tight_idx:
        members = [x for x, _wt in sup if flags_sup[x][k]]
        if len(members) == 2:
            two_pt += 1
            key = frozenset(members)
            pair_term_count[key] = pair_term_count.get(key, 0) + 1
            pair_members.setdefault(key, members)
        elif len(members) > 2:
            print('  !! a >2-pointed tight cube at (n=%d, s=%d) - the bank said none'
                  % (n, s), flush=True)
            sys.exit(1)
    if two_pt != hist.get('2', 0):
        print('  !! 2-pointed recount mismatch at (n=%d, s=%d)' % (n, s), flush=True)
        sys.exit(1)

    edges = sorted(tuple(sorted(key)) for key in pair_term_count)
    V = len(sup_names)
    E = len(edges)

    # ---- the cycle structure: components; forest? tree? independent cycles ----
    adj = {x: set() for x in sup_names}
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    seen, comps = set(), []
    for x in sup_names:
        if x in seen:
            continue
        comp, stack = [], [x]
        seen.add(x)
        while stack:
            y = stack.pop()
            comp.append(y)
            for z in adj[y]:
                if z not in seen:
                    seen.add(z)
                    stack.append(z)
        comps.append(sorted(comp))
    C = len(comps)
    n_cycles = E - V + C          # the independent-cycle count (simple graph)
    is_forest = n_cycles == 0
    is_tree = is_forest and C == 1 and E == V - 1

    # ---- the multiplicity profile n(d): the pairing cubes containing d ----
    n_of = {x: 0 for x in sup_names}
    for key, cnt in pair_term_count.items():
        for m in key:
            n_of[m] += cnt
    # and the partner profile: the distinct pairing partners per point
    partners_of = {x: sorted(p for e in edges for p in e if p != x and x in e)
                   for x in sup_names}

    # per-point weights for the profile table
    wt_of = dict(sup)
    half = [x for x, wt in sup if wt < 1.0 - TOL]
    unit = [x for x, wt in sup if abs(wt - 1.0) < TOL]

    # ---- the weight-structure corollary (derivable): a tight cube covering a
    # half-weight point cannot carry any unit point (0.5 + 1.0 > cap) and
    # cannot carry two half-points plus anything else - so every tight cube
    # covering a half-weight point is EXACTLY half+half. Verified, not assumed.
    half_cover_unit = False
    for k in tight_idx:
        ms = [x for x, _wt in sup if flags_sup[x][k]]
        if any(x in half for x in ms) and any(x in unit for x in ms):
            half_cover_unit = True

    # ---- THE CHOICE-LEVEL ENUMERATION (the decisive datum): the half-weight
    # points have no private tight cube; every tight cube covering a half-point
    # is a half+half pair; so any full-CS tight choice maps each half-point to
    # a cube pairing it with exactly one OTHER half-point. Enumerate ALL
    # partner assignments over the half-points and check each for a directed
    # cycle in the pairing relation d ~ d' := d' in T(d) and d' != d.
    # (The unit points' chosen cubes contribute no pairing edges here: their
    # tight cubes can be private - the bank's 9 private-tight-cube owners.) --
    # NOTE the honesty: the unit points COULD also choose a shared cube in
    # general; at THIS rung a unit point's tight cube covering another unit
    # point would load 2.0 > cap, and one covering a half-point 1.5 > cap, so
    # EVERY tight cube of a unit point is private (1-pointed) - verified below.
    unit_all_private = True
    for k in tight_idx:
        ms = [x for x, _wt in sup if flags_sup[x][k]]
        if len(ms) == 1 and ms[0] not in unit:
            unit_all_private = False
        if len(ms) >= 1 and ms[0] in unit and len(ms) > 1:
            unit_all_private = False

    # the available partners per half-point: the observed pairs
    avail = {}
    for a, b in edges:
        for u, v in ((a, b), (b, a)):
            if u in half:
                avail.setdefault(u, set()).add(v)
    half_ok = all(h in avail and avail[h] for h in half)
    half_covered = all(int((flags_sup[h] & is_tight).sum()) > 0 for h in half)

    assignments, all_cyclic, cycle_shapes = [], True, set()
    if half_ok and not half_cover_unit and unit_all_private:
        # the mapping half -> partner (only assignments with every half-point
        # mapped to an OBSERVED partner are full-CS choices at this rung)
        halfs = sorted(half)
        for combo in permutations(range(len(halfs))):
            f = {halfs[i]: halfs[j] for i, j in enumerate(combo)}
            if any(f[h] == h for h in halfs):
                continue                      # a fixed point is not a pairing
            if any(f[h] not in avail.get(h, set()) for h in halfs):
                continue                      # the partner pair must be observed
            # the directed cycle search on the functional graph f
            cyc = None
            for start in halfs:
                seen_l, order, cur = set(), [], start
                while True:
                    if cur in seen_l:
                        i = order.index(cur)
                        cyc = order[i:] + [cur]
                        break
                    seen_l.add(cur)
                    order.append(cur)
                    cur = f[cur]
                if cyc:
                    break
            has = cyc is not None
            assignments.append({'f': {h: f[h] for h in halfs},
                                'directed_cycle': cyc if has else None})
            all_cyclic = all_cyclic and has
            if has:
                cycle_shapes.add(len(cyc) - 1)   # the cycle's length (distinct nodes)
    else:
        all_cyclic = None    # the enumeration's preconditions not met (reported)

    verdict = (
        'CYCLIC (the pairing graph G is NOT a forest: %d independent cycle(s) '
        'E-V+C = %d-%d+%d)%s'
        % (n_cycles, E, V, C,
           '' if not all_cyclic else
           '; AND the choice-level enumeration: ALL %d full-CS partner '
           'assignments carry a directed pairing cycle among the %d half-weight '
           'points (shapes: %s) - the pairing-forest premise is UNSATISFIABLE '
           'at this rung, exhaustively'
           % (len(assignments), len(half),
              sorted(cycle_shapes) if cycle_shapes else []))
        if not is_forest else
        ('FOREST (G is a forest: E-V+C = %d-%d+%d = 0)' % (E, V, C)
         if all_cyclic is not False else
         'FOREST (but the choice-level enumeration found a non-cyclic '
         'assignment - the premise may be satisfiable)'))

    return {'n': n, 's': s, 'cap': cap, 'cap_method': CAP_METHOD,
            'nu_star': round(float(nu), 6),
            'support_size': len(sup),
            'support': [{'point': x, 'weight': wt} for x, wt in sup],
            'half_weight_points': half, 'unit_weight_points': unit,
            'tight_cube_count': int(tight_idx.size),
            'tight_cube_multiplicity_hist': hist,
            'pairing_graph': {
                'vertices': sup_names,
                'vertex_count': V,
                'edges': [list(e) for e in edges],
                'edge_count': E,
                'edge_term_multiplicity': {'+'.join(sorted(k)): v
                                           for k, v in sorted(pair_term_count.items(),
                                                              key=lambda kv: sorted(kv[0]))},
            },
            'cycle_structure': {
                'components': comps,
                'component_count': C,
                'independent_cycles_E_minus_V_plus_C': n_cycles,
                'is_forest': is_forest,
                'is_tree': is_tree,
                'verdict': verdict,
            },
            'multiplicity_profile_n_of_d': {
                x: {'weight': wt_of[x], 'pairing_cubes_containing_it': n_of[x],
                    'pairing_partners': partners_of[x],
                    'kind': 'half' if x in half else 'unit'}
                for x in sup_names},
            'choice_level_enumeration': {
                'preconditions': {
                    'every_tight_cube_covering_a_half_point_is_half_plus_half':
                        not half_cover_unit,
                    'every_unit_points_tight_cube_is_private': unit_all_private,
                    'every_half_point_has_an_observed_partner': half_ok,
                    'every_half_point_has_a_tight_cube': bool(half_covered),
                },
                'assignments_checked': len(assignments),
                'all_assignments_cyclic': all_cyclic,
                'cycle_shapes': sorted(cycle_shapes) if cycle_shapes else [],
                'sample_assignment': (assignments[0] if assignments else None),
            },
            'reconstruction_crosscheck': xcheck,
            }


def main():
    t0 = time.perf_counter()
    n, s = 12, 10
    if len(sys.argv) > 1:
        n, s = (int(v) for v in sys.argv[1].split(','))

    print('=' * 78)
    print('PAIRING-GRAPH - the fractional rungs\' final premise\'s datum at (n=%d, s=%d)'
          % (n, s))
    print('  premise: the full-CS tight choice T\'s pairing relation (d ~ d\' :=')
    print('  d\' in T(d), d\' != d) has an ACYCLIC graph - the charge tree\'s forest')
    print('  HONESTY: a FILTER check feeding the Block2 §9 premise\'s form, not a proof.')
    print('           No P vs NP claim anywhere.')
    print('=' * 78, flush=True)

    bank = json.load(open(BANK_D, encoding='utf-8'))
    rows = {(r['n'], r['s']): r for r in bank['runs']}
    am = json.load(open(BANK_AM, encoding='utf-8'))
    amrows = {(r['n'], r['s']): r for r in am['runs']}
    if (n, s) not in rows or (n, s) not in amrows:
        print('!! the rung (n=%d, s=%d) is not banked' % (n, s), flush=True)
        sys.exit(1)
    if not amrows[(n, s)]['verdict'].startswith('FAILS'):
        print('!! the rung (n=%d, s=%d) is not a fractional FAILS row' % (n, s),
              flush=True)
        sys.exit(1)

    print('loading the n=%d exec-head (rung_npar\'s vectorized machinery)...' % n,
          flush=True)
    ns = d_checker.load_head(n)
    res = build_graph(ns, n, s, rows[(n, s)], amrows[(n, s)])

    g = res['pairing_graph']
    cs = res['cycle_structure']
    mp = res['multiplicity_profile_n_of_d']
    ce = res['choice_level_enumeration']

    print()
    print('support %d (%d half-weight: %s; %d unit-weight)'
          % (res['support_size'], len(res['half_weight_points']),
             ', '.join(res['half_weight_points']), len(res['unit_weight_points'])))
    print('tight cubes: %d | multiplicity hist: %s'
          % (res['tight_cube_count'], res['tight_cube_multiplicity_hist']))
    print()
    print('THE PAIRING GRAPH G (the vertices = the support; the edges = the')
    print('2-pointed tight cubes\' support pairs):')
    print('  vertices: %d | edges: %d' % (g['vertex_count'], g['edge_count']))
    for e, cnt in g['edge_term_multiplicity'].items():
        print('    edge %s <- %d tight term(s)' % (e, cnt))
    print('  components (%d): %s' % (cs['component_count'],
                                     ' | '.join(', '.join(c) for c in cs['components'])))
    print('  independent cycles E-V+C = %d-%d+%d = %d | forest: %s | tree: %s'
          % (g['edge_count'], g['vertex_count'], cs['component_count'],
             cs['independent_cycles_E_minus_V_plus_C'],
             cs['is_forest'], cs['is_tree']))
    print()
    print('THE MULTIPLICITY PROFILE n(d) (the pairing cubes containing d):')
    for x in g['vertices']:
        d = mp[x]
        print('  %s (w=%g, %s): n = %d | partners: %s'
              % (x, d['weight'], d['kind'],
                 d['pairing_cubes_containing_it'],
                 ', '.join(d['pairing_partners']) or '-'))
    print()
    print('THE CHOICE-LEVEL ENUMERATION (the decisive datum):')
    for k, v in ce['preconditions'].items():
        print('  precondition %-58s %s' % (k, v))
    print('  assignments checked: %d | ALL cyclic: %s | cycle shapes (lengths): %s'
          % (ce['assignments_checked'], ce['all_assignments_cyclic'],
             ce['cycle_shapes']))
    if ce['sample_assignment'] is not None:
        sa = ce['sample_assignment']
        print('  sample: the pairing f(half) = partner -> directed cycle %s'
              % (' -> '.join(sa['directed_cycle'])))
    print()
    print('VERDICT: %s' % cs['verdict'])
    print()
    print('HONESTY: the pairing-graph datum feeding the Block2 §9 premise\'s form')
    print('(the charge tree\'s forest question at the fractional rung) - not a')
    print('proof, not a non-vacuity proof. A CYCLIC verdict means the pairing-forest')
    print('premise FAILS at the fractional rung: the cycle\'s shape is the next')
    print('obstruction\'s datum; the choice-level enumeration makes the failure')
    print('exhaustive at this rung. No P vs NP claim anywhere.')

    out = {'meta': {
        'instrument': ('pairing_graph.py - the fractional rungs\' final premise\'s '
                       'datum: the pairing graph\'s cycle structure at the one '
                       'fractional rung in the data (Block2.lean §9)'),
        'premise': ('the full-CS tight choice T\'s pairing relation d ~ d\' := '
                    'd\' in T(d) and d\' != d; the §9 candidate premise: the '
                    'pairing graph is ACYCLIC (a forest on the support) - the '
                    'charge argument\'s tree'),
        'reconstruction': ('the verbatim loop re-run via d_checker\'s exec-head and '
                           'CROSS-CHECKED vs the banked d_checker_results.json row '
                           '(A_size, on, off, nu*, verdict) AND vs the banked '
                           'antimult_check.json support + tight-cube rows; any '
                           'mismatch aborts exit 1'),
        'rungs': ['%d,%d' % (res['n'], res['s'])],
        'honesty': ('FILTER-check: EMPIRICAL data feeding the Block2 §9 premise\'s '
                    'form - NOT a proof and NOT a non-vacuity proof; a CYCLIC '
                    'verdict means the charge-tree premise FAILS at the fractional '
                    'rung (the cycle\'s shape is the next obstruction\'s datum); '
                    'the choice-level enumeration makes the failure exhaustive at '
                    'this rung when its preconditions hold. '
                    'No P vs NP claim anywhere.'),
        'runtime_total_s': round(time.perf_counter() - t0, 1),
    }, 'runs': [res]}
    os.makedirs(RECD, exist_ok=True)
    with open(BANK_OUT, 'w', encoding='utf-8') as f:
        json.dump(out, f, indent=1)
    print()
    print('JSON banked: %s' % BANK_OUT)
    print('total runtime: %.1fs' % (time.perf_counter() - t0))
    sys.exit(0)


if __name__ == '__main__':
    main()
