# Q3–Q4 (TASK C, CATEGORY 2) — THE LP-DUALITY THREAD VERDICTS: the covering LP's formalization, the dual at the measured strata, the support checks, and the phase-transition's location

Working dir `C:\Users\Admin\Desktop\decode`. Python ground truth FIRST:
`scripts\q34_lp_probe.py` → `q34_lp_out.json` (logs `q34_lp_py*.log`) and
`scripts\q34_strongpack.py` → `q34_strongpack_out.json` (log `q34_strongpack_py.log`). Banked
basis: the corrected grid (`q2_grid_out.json`), the Q2 report's discriminator
(`q2_discriminator_out.json`), Q7's exact covers (`q7_cover_out.json`). **A bug chain is recorded
honestly:** the first alpha computation used a WRONG co-coverability definition (two distinct
binary strings always differ somewhere — differing coordinates get '*', not a conflict; the buggy
values are in `q34_lp_py2.log`, superseded); the first strong-packing check was INVERTED (a merge
covering an OFF point means the pair is NOT co-coverable); both were fixed before banking — the
arbiters are `q34_lp_py3.log` and `q34_strongpack_py.log`. No Lean builds. **NO P VS NP CLAIM.**

---

## 0. THE FIVE-LINE HEADER

- **DECIDES**: three things. (1) **Q3 — YES, KIND 1: the general-s antichecker IS a weighted
  (LP-dual) certificate for ALL s.** The formalization stated (§1); the banked mass arguments ARE
  feasible dual solutions of the covering LP over the (ON, OFF) incidence structure — re-verified
  dual-FEASIBLE at every banked rung of n=12 (all 19 rungs) and n=14 (all 32 rungs) and n=16
  (s=1..8; the rest covered by the banked pipeline and the Q2 discriminator's cells), load_max
  = 1.000 everywhere, and the strict mass ν* > s at every banked rung; the exact LP re-solves
  (HiGHS, complete pattern space) CONFIRM the banked nu* at every solved cell — n=8 s=1..5:
  2,3,4,5,6; n=10 canonical: 2; A12w: 12.5; n12 s=9: 10.0; n12 s=10: 10.5. (2) **The support
  checks per stratum**: the dual's positive-weight ON points (the banked `sep` lists) are
  themselves antichecker cores — cover(support) ≥ ⌈nu*⌉ > s by weak duality, EXACTLY s+1 at every
  computable cell (Q7), and **strongly packed (pairwise non-co-coverable) at EVERY integral rung
  corpus-wide** — the run-191 invariant, now verified across n=12/14/16 (73 banked rungs with
  recorded w-maps, on the banked last-row-per-s arbiter: strongly packed ⟺ integral, no
  exception); at the fractional rungs the support is NOT strongly packed (forced by LP optimality — the 0.5-weights co-cover in pairs) and the
  dual-support-reduced certificates are strictly SMALLER than the landed extractions (the
  reduction table, §3). (3) **Q4 — the phase-transition's location: cellwise, with the local
  signature measured; no closed form in (n, s) — KIND 2 on the closed form.** The complete
  per-window census: fractional episodes at n=12: s={10,12,24}, n=14: s={14,16,18,19,24,28,30},
  n=16: s={12,14,24}, n=10: s={12} (single transition), n=8: NONE (collapses at s=6 first) — the
  flicker (Q2's report); the LOCAL characterization CONFIRMED at every flicker cell measured:
  **alpha = nu* (= s+1) at the integral rungs; alpha = s < nu* = s+0.5 at the fractional rungs**
  (alpha = the integral packing number, MILP over the co-coverability graph) — the packing stalls
  exactly AT the budget while the LP buys the +0.5: run 194's residual (iii), quantified.
- **HOURS**: ~2.5h across three runs (the first two caught the two bugs named above; the complete
  support-feasibility scans at n=14 — 32 complete 3^14 scans — dominate the runtime).
- **PRIOR CASE**: runs 190–191 (the LP/MILP pipeline; the packing-number invariant at n=8);
  run 194 (the n=10 ladder, the fractional transition, residual (iii)); runs 195–196 (the scaled
  s=12 certificate, the kernel-certified weighted scan); Q2's report (the flicker census, the
  discriminator, the same-OFF-set cell); Q7 (the exact covers = the integral side's ground truth);
  Q10's sweep pass 8 (the covering-LP technique's literature home: Chistikov–Iván–Lubiw–
  Papatheodorou STACS 2017; the dual-fitting tradition).
- **ANALOGUE**: LP duality and total unimodularity (the integrality of the covering LP's optimum
  is the classical question; the toy's incidence structure is TU at the integral rungs in the
  measured sense — the LP optimum is attained at a 0/1 point exactly there); the set-cover
  integrality-gap tradition.
- **LIMIT**: the exact LP re-solves are bounded to the computable cells (3^8, 3^10, 3^12 — the
  491k-row instances); at n=14/16 the re-solve is not run (the banked nu* is trusted per the
  pipeline's own LP, and the support-feasibility re-verification is the independent check). The
  alpha computations cover the flicker windows of the three ladders (n=12 s=9..12, n=14 s=13..15,
  n=16 s=11..13). The n=12 s=26/27 rungs have no banked w-maps (their regime is unrecorded; nu*
  and the slack are banked — witnesses regardless). The n=16 feasibility re-verification covers
  s=1..8 plus the discriminator-covered cells; the remaining n=16 rungs rest on the banked
  pipeline's own verification. No P=NP or P≠NP content anywhere — the LP is a certificate
  machine, not a verdict.

## 1. THE FORMALIZATION (stated before the solves)

The (ON, OFF) incidence structure at a window: universe = the ON points; sets = the ADMISSIBLE
subcubes (the 3^n patterns avoiding every OFF point — a term of a correct DNF must avoid OFF,
so the DNF-consistency question IS a covering question).

- **PRIMAL (the fractional covering LP)**: min Σ_P λ_P s.t. Σ_{P ∋ i} λ_P ≥ 1 for every i ∈ ON,
  λ ≥ 0. Its optimum = the fractional cover number.
- **DUAL (the fractional packing LP)**: max Σ_i w_i s.t. Σ_{i ∈ P} w_i ≤ 1 for every admissible
  P, w ≥ 0 — weights on the ON points only. Its optimum = nu*.
- **The antichecker certificate** = a dual-feasible w with Σ w_i = W > s·b (the banked form with
  the load bound b; b = 1 raw at every banked rung, b = 2 at the scaled fractional forms): weak
  duality kills every s-term DNF consistent with the sample.
- **The integral side** = the same structure with λ ∈ {0,1}: the cover number (Q7's exact
  values), whose packing dual is alpha = the max pairwise-non-co-coverable ON subset. Always
  alpha ≤ nu* ≤ integral-cover.

## 2. THE DUAL AT THE MEASURED STRATA (the re-solves and the feasibility)

**The exact re-solves (HiGHS over the complete admissible-pattern space) match the banked nu* at
every solved cell**: n=8: 2/3/4/5/6 (banked 2/3/4/5/6); n=10 canonical: 2 (banked 2); A12w: 12.5
(banked 12.5); n12 s=9: 10.0 (banked 10.0); n12 s=10: 10.5 (banked 10.5). **The banked W values
ARE the covering LP's dual optima** — the "weighted dual-certificate form" Q1 named is the LP's
dual, exactly.

**The support-feasibility re-verification (independent of the pipeline)**: every banked w-map
re-scanned over the complete pattern space — load_max = 1.000 at all 19 n=12 rungs, all 32 n=14
rungs (including the finer episodes s=24/28/30), and n=16 s=1..8; the strict mass ν* > s at every
banked rung of all three ladders (the unrecorded-w rungs n12 s=26/27 carry banked ν* = 27/28 =
s+1, slack 1.0 — witnesses regardless). NO violation anywhere.

## 3. THE SUPPORT CHECKS PER STRATUM

1. **The supports are antichecker cores**: cover(support) ≥ ⌈nu*⌉ > s by weak duality (the
   fractional cover number of the support = nu*, attained by the banked w restricted to it) —
   exact at the computable cells: cover = s+1 (Q7's exact covers; the supports at the integral
   rungs are singletons-coverable, so the bound is met). The dual's positive support alone,
   taken UNWEIGHTED with the same OFF set, kills the budget s at every rung — the weights are
   never needed for the EXISTENCE of a small antichecker, only for the certificate's FORM and
   the pipeline's efficiency.
2. **The strong packing invariant, corpus-wide**: sep (the dual support) is pairwise
   non-co-coverable ⟺ the dual is integral — verified at every banked rung with a recorded
   w-map across n=12/14/16 (`q34_strongpack_out.json`; the run-191 invariant, kernel-verified at
   n=8, now measured across the corpus; the n12 s=26/27 rows are vacuous — empty sep, no w-map).
   At the fractional rungs the support is NOT strongly packed — forced by LP optimality (all-1
   weights on it would exceed nu*).
3. **The support-reduction table** (the new structural datum): the dual-support ∪ OFF
   certificates are strictly smaller than the landed extractions at every high rung — n12-s9:
   29 vs 67; n12-s10: 35 vs 73; n12-s12: 45 vs 86; n14-s14: 106 vs 112; n16-s12: 89 vs 92;
   n16-s24: 189 vs 225; n14-s32: 281 vs 339 — while the low-s rungs and the two landed forms
   (Cert5w, A12w) are ALREADY support-form (reduction 0). The pipeline's ON-side redundancy is
   measurable and large; the 2(s+1) size story (Q2) is about the extraction, not about the
   support-form certificates.

## 4. Q4 — THE PHASE-TRANSITION'S LOCATION

**The complete census (every banked rung, from the w-maps)**: fractional episodes at n=12:
s = 10, 12 (dyadic), 24 (finer, nu* = 25.0); n=14: s = 14, 16, 18, 19, 24 (dyadic), 28 (the
1/3-denominator dual, nu* = 28.333), 30 (finer); n=16: s = 12, 14, 24 (dyadic); n=10: s = 12
(the single transition); n=8: none — the ladder collapses at s = 6 = minDNF−1 while still
integral. **There is no single phase boundary on the s-axis** (the flicker, Q2's report; the
density-threshold account refuted there — the same-OFF-set cell n16 s=12→13 with literally
equal OFF sets and identical admissible counts but different regimes).

**The local characterization, CONFIRMED at every measured flicker cell** (alpha = the integral
packing number, MILP; nu* = the LP optimum, re-solved):

| cell | alpha | nu* | regime | the signature |
|---|---|---|---|---|
| n12 s=9 | 10 | 10.0 | integral | alpha = nu* = s+1 |
| n12 s=10 | 10 | 10.5 | fractional | alpha = s < nu* |
| n12 s=11 | 12 | 12.0 | integral | alpha = nu* = s+1 |
| n12 s=12 | 12 | 12.5 | fractional | alpha = s < nu* |
| n14 s=13 | 14 | 14.0 | integral | alpha = nu* = s+1 |
| n14 s=14 | 14 | 14.5 | fractional | alpha = s < nu* |
| n14 s=15 | 16 | 16.0 | integral | alpha = nu* = s+1 |
| n16 s=11 | 12 | 12.0 | integral | alpha = nu* = s+1 |
| n16 s=12 | 12 | 12.5 | fractional | alpha = s < nu* |
| n16 s=13 | 14 | 14.0 | integral | alpha = nu* = s+1 |

**The mechanism, quantified: the fractional episodes are exactly the cells where the integral
packing stalls AT the budget (alpha = s, one short of the needed s+1) while the LP's fractional
optimum edges past it (nu* = s+0.5) — the +1/2 is precisely what the certificate needs.** This is
run 194's residual (iii) — "why the integral pattern broke at s=12 — the packing number vs the
fractional packing number diverging" — now measured at every flicker cell of the three ladders.
**The onset locations**: n=10: s=12; n=12: s ≤ 10 (the banked window starts at s=9); n=14: s=14;
n=16: s=12; n=8: never (collapse first).

**The verdict on the closed form (Q4's second half): KIND 2 — named.** The location has a LOCAL
characterization (the alpha/nu* divergence, computable per cell) but NO closed form in (n, s) is
derivable from the banked data: the flicker kills any single-threshold account (Q2's refuters),
and the onset values (12, ≤10, 14, 12 across windows) fit no budget- or size-only formula in the
banked range. The named open object: a closed form for alpha(n, s) — the packing number of the
co-coverability hypergraph under the greedy's OFF-growth — which is the corpus's own structural
question (the run-191 induction candidate's quantified form), priced as the next analysis pass.

## 5. WHAT THE LP THREAD HANDS TO THE CORPUS

1. **The vocabulary is settled**: the antichecker IS the dual-feasible weighted certificate of
   the covering LP; "the fractional regime" was the theory seeing LP structure before the
   vocabulary arrived (the instruction set's own hypothesis — confirmed, Kind 1).
2. **The certificate-form question dissolves into the LP's integrality**: the general-s
   certificate's shape per cell is (dual-feasible w, mass > s), integral exactly where
   alpha = nu* — the closed form must predict alpha and nu* cellwise, and the LP's constraint
   matrix (the co-coverability hypergraph's incidence structure) is the object to model.
3. **The size question re-lands on the support form**: the dual-support-reduced certificates are
   the smaller objects the closed form should target (§3's table) — the 2(s+1) story of Q2 is an
   extraction-side story.
4. **To the falsifier map (Q12's standing first-test)**: any proposed closed form must reproduce
   the per-cell (nu*, alpha, strong-packing, M_supp) quadruple — four banked columns now exist as
   the test's data.

**THE Q3–Q4 VERDICTS: Q3 KIND 1 (YES — the antichecker is a weighted LP-dual certificate for all
s; the banked data re-verified feasible everywhere, optimal at every solved cell; the supports
are antichecker cores, strongly packed exactly at the integral rungs corpus-wide). Q4: the
location is CELLWISE with the measured local signature (alpha stalls at s while nu* = s+0.5 —
run 194's residual (iii) quantified); the closed form in (n, s) is KIND 2 (named: alpha(n, s) is
the missing object).**

NO P VS NP CLAIM. Circle.
