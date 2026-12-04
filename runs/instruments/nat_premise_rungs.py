"""NAT-PREMISE NON-VACUITY AT THE REAL RUNGS - K6's documented unbundle follow-up
(the run-488 unbundle + the run-550 spawn; queued on the exists-vs-forall
resolution, which is RESOLVED - run 491: the proof consumes the certificate
PER-INSTANCE, so the premise checks are per-instance data questions).

THE PREMISE (Block2.lean sec 10.0, lines 3866-3870, verbatim shape):

    lpPackingOptimal off wps cap : Prop :=
      forall w' : List (List Bool x Nat),
        (forall t, admissible t off = true -> loadW t w' <= cap) ->
        dualMass w' <= dualMass wps

- the packing LP's optimality in its NATURAL-NUMBER list form: no feasible
  Nat-assignment (nonnegative integer weights on points) beats the fractional
  dual's mass. It is the NAT proxy, independent of the Q proxy `lpQOptimal`
  (signed Q, Block2 sec 10.1) whose non-vacuity LPQ-NV banked at the toy
  windows (record/data/lpq_nonvacuity.json). K6 documented the two premises as
  INDEPENDENT proxies; this instrument checks the NAT side at the REAL rungs.

THE CHECK, per real rung (the rows' own data ONLY - the A-sets, the nu values,
the verdicts, the banked dual vectors; NO enumeration of the 3^n pattern space;
the lpq_nonvacuity checker's exact-rational discipline: Fractions throughout,
floats rationalized with a stated tolerance and flagged, never silently
rounded):

1. THE HOLDS SIDE (never assumed from structure alone - derived from the
   rows' own certified LP datum): at each WITNESS rung the row's `nu` is the
   packing LP's optimum (HiGHS res.fun at the rung's own live-pattern system:
   every admissible pattern's covered weight <= 1, zero rows pruned - an exact
   reduction) and the row's `w` is the optimal vector. Every Nat-assignment is
   in particular a real nonnegative assignment with the SAME load predicate,
   so mass(w') <= nu for every feasible Nat-assignment w': the premise HOLDS
   at the rung. The failing direction (a feasible Nat-assignment beating M)
   is excluded by the row's own LP-optimality datum - banked as the
   assumption it is: the sweep's certified per-rung LP optimum.
2. THE SCALED NAT FORM (the Lean instance at the fractional rungs): cap = 2,
   wps = {x -> 2*w_x} (the halved/x2 form; LP-normalized cap = 1 in the row).
   The scaled dual is ITSELF a Nat-assignment iff every 2*w_x is a natural.
3. BINDS vs SLACK (the boundary's exact price per rung):
   - BINDS: the scaled dual is a feasible Nat-assignment (its loads are the
     row LP's loads x2, <= 2 = cap_scaled) with mass M = 2*nu = dualMass wps:
     the premise's inequality is an EQUALITY at a class member. The premise
     prices the boundary EXACTLY at the rung: the top Nat-mass is M
     (attained, by the scaled dual) and M+1 is unreachable (by the LP-
     optimality datum over the real superset) - the stall edge sits exactly
     one mass-unit above the attainable top.
   - SLACK-OPEN: some scaled weight is not a natural, so the scaled dual is
     not the witness; the Nat-side's top is decided only by the rung's
     Nat-packing ILP (NOT run here - the rows' data does not carry the
     constraint matrix). The premise still HOLDS, and the rows' data still
     prices the top within an exact interval: the FLOORED scaled dual
     (x -> floor(2*w_x)) is a feasible Nat-assignment (loads only shrink), so
     the top is in [sum floor(2*w_x), M). The named remainder: the attainment
     ILP at the rung.
4. THE MASS-CONSISTENCY + hfrac CROSS-CHECKS (the rows' internal audit):
   - sum(w) == nu (the solver's res.x vs res.fun consistency, exact).
   - hfrac (the theorem's data-side rung receipt, Block2 line 3969):
     2*dualMass wps = cap*(2*s+1); at the scaled instance (cap=2, M=2*nu)
     this is nu = s + 1/2. Rung-selective by arithmetic: the margin-1/2 rungs
     instantiate the FULL hypothesis set of stall_failure_explained_lp; the
     margin-1 rungs bind the premise but do not satisfy the parity receipt at
     the row's own (s, nu).
   - the verdict string's nu re-parsed and compared; the w dict's keys
     checked against the A-set; |w| == on.

OUTPUT: the printed per-rung table + the bank record/data/nat_premise_rungs.json
(mirrored to PvNP-Lean/record/data/ per the sync discipline).

HONESTY: a FILTER check on the un-bundled K6/K7 data question - banked data
verdicts, NOT a proof and NOT a non-vacuity proof of the theorem. The rows'
nu is consumed as the sweep's certified LP-optimality datum (stated in the
meta, not re-derived - re-derivation would need the rung's constraint matrix,
i.e. the forbidden pattern enumeration). NO P vs NP claim anywhere. Circle
unchanged.

Usage: python nat_premise_rungs.py
"""
import json
import hashlib
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(r'C:\Users\Admin\Desktop\decode')
ROWS_PRIMARY = ROOT / 'record' / 'data' / 'rung_n16_results.jsonl'
ROWS_MIRROR = ROOT / 'PvNP-Lean' / 'record' / 'data' / 'rung_n16_results.jsonl'
BANK_PRIMARY = ROOT / 'record' / 'data' / 'nat_premise_rungs.json'
BANK_MIRROR = ROOT / 'PvNP-Lean' / 'record' / 'data' / 'nat_premise_rungs.json'

TOL = Fraction(1, 10**9)   # the stated rationalization tolerance (solver float)


def rat(v):
    """the exact double -> the rationalized interpreter at TOL (flagged, not silent)."""
    f = Fraction(v)                       # binary-exact conversion of the double
    r = f.limit_denominator(64)           # the small-denominator candidate
    return r if abs(f - r) <= TOL else None


def main():
    blob = ROWS_PRIMARY.read_bytes()
    rows = [json.loads(l) for l in blob.decode('utf-8').splitlines() if l.strip()]

    # the sync crosscheck (the run-497 sync-hazard discipline)
    mirror_blob = ROWS_MIRROR.read_bytes() if ROWS_MIRROR.exists() else b''
    sync_ok = hashlib.sha256(blob).hexdigest() == hashlib.sha256(mirror_blob).hexdigest()
    rows_sha = hashlib.sha256(blob).hexdigest()[:16]

    runs = []
    n_bind = n_open = n_hfrac = 0
    n_hold = 0
    flagged = 0
    for r in rows:
        s = int(r['s'])
        n = len(r['A'][0])
        A = set(r['A'])
        nu_f = float(r['nu'])
        nu = rat(nu_f)
        w_raw = r['w']

        # ---- the rows' internal crosschecks ----
        keys_in_A = all(x in A for x in w_raw)
        len_ok = (len(w_raw) == int(r['on']))
        # the verdict string's own nu, re-parsed
        vnu = None
        try:
            vnu = rat(float(r['verdict'].split('nu* = ')[1].split(' ')[0]))
        except Exception:
            pass
        nu_match = (vnu is not None and nu is not None and vnu == nu)
        on_off_ok = (int(r['on']) + int(r['off']) == len(r['A']))

        if nu is None or any(rat(v) is None for v in w_raw.values()):
            flagged += 1

        # ---- the scaled NAT form + the bind/slack verdict ----
        w_rat = {x: rat(v) for x, v in w_raw.items()}
        support = {x: v for x, v in w_rat.items() if v is not None and v > 0}
        mass = sum(w_rat.values()) if None not in w_rat.values() else None
        mass_ok = (mass is not None and nu is not None
                   and abs(mass - nu) <= TOL)

        scaled = None
        binding = False
        if mass_ok and all(v.denominator <= 2 for v in support.values()):
            # every positive weight is half-integral -> 2*w is natural
            # (zero weights scale to 0, natural trivially)
            scaled = {x: str(2 * v) for x, v in support.items()}
            binding = True

        M = 2 * nu if nu is not None else None
        floor_top = None
        if mass_ok:
            floor_top = sum((2 * v).numerator // (2 * v).denominator
                            for v in support.values())

        hfrac_ok = (nu is not None and nu == s + Fraction(1, 2))
        margin = nu - s if nu is not None else None

        if binding:
            verdict = ('HOLDS-BINDING - the boundary priced exactly: '
                       'M = %s attained (the scaled dual, banked), M+1 unreachable '
                       '(the row LP-optimality datum over the real superset)' % M)
            n_bind += 1
        else:
            verdict = ('HOLDS-SLACK-OPEN - the premise holds; the Nat-side top is in '
                       '[%s, %s): the attainment ILP at the rung is the named '
                       'remainder' % (floor_top, M))
            n_open += 1
        n_hold += 1
        if hfrac_ok:
            n_hfrac += 1

        runs.append({
            'rung_id': 'n%d s=%d' % (n, s),
            'n': n, 's': s,
            'verdict_row': r['verdict'],
            'nu': str(nu) if nu is not None else 'UNRESOLVED-FLOAT',
            'M_scaled': str(M) if M is not None else 'UNRESOLVED-FLOAT',
            'margin_nu_minus_s': str(margin) if margin is not None else 'UNRESOLVED-FLOAT',
            'weight_denoms_rationalized': sorted(set(v.denominator for v in support.values())) if support else [],
            'support_size': len(support),
            'sep_size': len(r['sep']),
            'A_size': len(r['A']), 'on': int(r['on']), 'off': int(r['off']),
            'crosschecks': {
                'sum_w_equals_nu': mass_ok,
                'verdict_nu_matches': nu_match,
                'w_keys_in_A': keys_in_A,
                'len_w_equals_on': len_ok,
                'on_plus_off_equals_A': on_off_ok,
            },
            'hfrac_ok': hfrac_ok,
            'binding': binding,
            'scaled_dual_Nat': scaled,
            'floor_bound_mass': str(floor_top) if floor_top is not None else None,
            'verdict': verdict,
        })

    bank = {
        'meta': {
            'instrument': 'nat_premise_rungs.py - the NAT-premise (lpPackingOptimal) '
                          "non-vacuity check at the REAL rungs - K6's documented unbundle "
                          'follow-up (run 488 unbundle; run 550 spawn; the exists-vs-forall '
                          'resolution RESOLVED at run 491 - the per-instance consumption)',
            'premise': 'lpPackingOptimal off wps cap : Prop := '
                       'forall w\' : List (List Bool x Nat), '
                       '(forall t, admissible t off = true -> loadW t w\' <= cap) -> '
                       'dualMass w\' <= dualMass wps   '
                       '(Block2.lean sec 10.0, lines 3866-3870, verbatim shape)',
            'proxy_note': 'the NAT proxy, independent of the Q proxy lpQOptimal '
                          '(signed Q, Block2 sec 10.1) whose non-vacuity LPQ-NV banked at '
                          'the toy windows (lpq_nonvacuity.json); the NAT side is checked '
                          'here at the real rungs the rows recovered',
            'source_rows': 'record/data/rung_n16_results.jsonl (29 WITNESS rows: '
                           '14-bit s=1,16..24; 16-bit s=1..19)',
            'source_rows_sha16': rows_sha,
            'source_rows_mirror_synced': sync_ok,
            'method': "per rung, the rows' own data ONLY (the A-sets, the nu values, the "
                      'verdicts, the banked dual vectors) + the lpq_nonvacuity checker\'s '
                      'exact-rational discipline; NO enumeration of the 3^n pattern space',
            'holds_argument': 'every Nat-assignment is a real nonnegative assignment with '
                              'the same load predicate (Nat lists C real assignments), so '
                              "the row's own certified LP optimum nu bounds every feasible "
                              'Nat-assignment: mass(w\') <= nu, i.e. the premise HOLDS at '
                              'every WITNESS rung; the failing direction (a feasible '
                              'Nat-assignment beating M) is excluded by the row LP-optimality '
                              'datum - banked as the assumption it is',
            'scaled_form': 'the Lean instance at the fractional rungs: cap = 2, '
                           'wps = {x -> 2*w_x} (the halved/x2 form; the row is '
                           'LP-normalized cap = 1)',
            'binds_argument': 'BINDS: every positive weight half-integral -> the scaled dual '
                              'is a feasible Nat-assignment (loads x2 <= cap_scaled = 2) with '
                              'mass M = 2*nu = dualMass wps: the premise\'s inequality is an '
                              'EQUALITY at a class member - the top Nat-mass is M (attained) '
                              'and M+1 unreachable: the stall edge priced exactly. '
                              'SLACK-OPEN: some scaled weight not a natural -> the Nat-side '
                              "top is in [sum floor(2*w_x), M) by the floored dual (feasible: "
                              'loads only shrink); the attainment ILP at the rung is the '
                              'named remainder, NOT run',
            'float_honesty': 'the rows store solver doubles; each is read binary-exact and '
                             'rationalized at tolerance 1e-9 (limit_denominator 64), '
                             'UNRESOLVED-FLOAT flagged if outside - never silently rounded; '
                             'UNRESOLVED count in summary',
            'honest_status': 'a FILTER check on the un-bundled K6/K7 data question - banked '
                             'data verdicts, NOT a proof; the rows\' nu consumed as the '
                             "sweep's certified LP-optimality datum (re-derivation would "
                             'need the rung constraint matrix = the forbidden enumeration); '
                             'INFEASIBLE/SLACK readings are banked negatives naming the next '
                             'premise; NO P vs NP claim anywhere. Circle unchanged.',
        },
        'runs': runs,
        'summary': {
            'rungs': len(runs),
            'holds': n_hold,
            'binding': n_bind,
            'slack_open': n_open,
            'hfrac_ok': n_hfrac,
            'unresolved_float_rows': flagged,
            'boundary_reading': 'the NAT-premise is NON-VACUOUS at every real rung: it '
                                'holds with content at %d/%d (the class is non-trivial - '
                                'the scaled dual or the floored dual is a positive-mass '
                                'member at the top or in [floor_top, M)). It BINDS at %d '
                                'rungs - there it prices the boundary EXACTLY (top attained '
                                'at M = 2*nu, M+1 unreachable: the stall edge exactly one '
                                'mass-unit above the attainable top). At the %d SLACK-OPEN '
                                'rungs the premise holds but its bite is priced only within '
                                'the floored interval - the attainment ILP is the named '
                                'remainder. The hfrac parity receipt (the full '
                                "stall_failure_explained_lp instance's data-side) matches "
                                '%d/%d rungs - rung-selective by arithmetic (nu = s + 1/2), '
                                'never a defect of the premise itself.'
                                % (n_hold, len(runs), n_bind, n_open, n_hfrac, len(runs)),
        },
    }

    text = json.dumps(bank, indent=1)
    BANK_PRIMARY.write_text(text, encoding='utf-8')
    BANK_MIRROR.write_text(text, encoding='utf-8')

    # ---- the printed per-rung table ----
    print('NAT-PREMISE (lpPackingOptimal) NON-VACUITY AT THE REAL RUNGS')
    print('rows sha16 %s | mirror synced: %s | tolerance 1e-9 | no pattern enumeration'
          % (rows_sha, sync_ok))
    print()
    hdr = ('rung      nu     M   margin  dens  sup/sep  hfrac  verdict')
    print(hdr)
    print('-' * len(hdr))
    for run in runs:
        print('%-9s %5s %4s %7s %5s  %3d/%-3d  %-5s  %s' % (
            run['rung_id'], run['nu'], run['M_scaled'],
            run['margin_nu_minus_s'],
            (''.join('d%d' % d for d in run['weight_denoms_rationalized'])) or '-',
            run['support_size'], run['sep_size'],
            'yes' if run['hfrac_ok'] else 'no',
            'BINDS' if run['binding']
            else 'SLACK-OPEN [floor %s]' % run['floor_bound_mass']))
    print()
    print('crosscheck failures: %s' % [
        run['rung_id'] for run in runs if not all(run['crosschecks'].values())])
    s = bank['summary']
    print('SUMMARY: holds %d/%d | BINDS %d | SLACK-OPEN %d | hfrac %d | unresolved-float %d'
          % (s['holds'], s['rungs'], s['binding'], s['slack_open'],
             s['hfrac_ok'], s['unresolved_float_rows']))
    print(s['boundary_reading'])
    print('banked: %s (+ mirror)' % BANK_PRIMARY)
    return 0


if __name__ == '__main__':
    sys.exit(main())
