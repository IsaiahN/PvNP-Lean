# WATSON loop collapse_30 - stopIdx telescope PROVED kernel (successful rfind search outputting y from snd m: stopIdx cf (pair a (m+k)) F <= y-(m+k) forall k<=y-m, and cf succeeds output 0 at (a,y) at remaining fuel F-(y-m); fuel descent + persistence, cf-step lemma stopIdx(F+1) <= stopIdx(F, next)+1); nested-rfind joint visited bound PROVED kernel (Env5sharpaux (nestedRfind delta cf) x <= (stopIdx cf x F + 1)*Bsup(x) for ALL delta, Bsup = banked Env5aux cf value at visited bound: nesting beyond level 1 is FREE via stopIdx(nestedRfind delta cf)=0 for delta>=1, vs Env5 (sqrt F + 1)^delta compounding); general forall-codes Psi-v5 < altQ at K=3d+4 NOT proved (Bsup still Env5-tower in visited bound; prec uniformity via EnvPrec2 composition blocked by Env5sharp fuel-nonmonotonicity); verdict UNKNOWN, minimum stays 7

ZOOM DECISION: visited-trajectory stratum
(structural), not exponent dial. The joint visited
accounting is formalized at the stopIdx level
(telescope), then collapsed at nested rfind chains
(stopIdx of nestedRfind delta cf is 0 for delta>=1 —
a nested search either succeeds at its first try or
fails outright, so visited counts do not compound).

DOMAIN CENSUS (per object, never averaged):
- D1 telescope (kernel): `rfind_out_ge_snd` (rfind'
  output >= input snd, fuel induction mirroring
  rfind_eval_cf_levels); `stopIdx_le_of_eval`:
  OEvalnQ F (rfind' cf) (pair a m) = some (y,q) =>
  (forall k <= y-m, stopIdx cf (pair a (m+k)) F
  <= y-(m+k)) AND exists q', OEvalnQ (F-(y-m)) cf
  (pair a y) = some (0,q'). Fuel induction:
  cf-step lemma stopIdx(F+1, pair a m')
  <= stopIdx(F, pair a (m'+1)) + 1 (cf try output 0
  => stopIdx 0; cf fail/none => eval recurses at
  fuel F, outputs compared via stopIdx_of_eval +
  rfind_out_ge_snd; guard fail => stopIdx 0);
  boundary m'=y via cf-success persistence
  (OEvalnQ_persist_le) at fuel G+1 directly.
  Each search step consumes >=1 fuel from the F
  budget in the OEvalnQ recursion (recurse at F-1).
- D2 nested collapse (kernel):
  `stopIdx_nestedRfind_eq_zero`: stopIdx
  (nestedRfind delta cf) x F = 0 for delta>=1
  (eval of rfind' (nestedRfind delta cf): none =>
  stopIdx 0 by def; some(y,q) => cf-success conjunct
  of D1 gives nestedRfind delta cf output 0 at
  (a,y) at remaining fuel, rfind_out_ge_snd (its
  rfind' head) forces y=0, stopIdx = 0-m = 0).
- D3 nested bound (kernel):
  `Env5sharpaux_nestedRfind_le` (+hp prev envelope):
  Env5sharpaux prevE F D (nestedRfind delta cf) x
  <= (stopIdx cf x F + 1) * Bsup(x) for ALL delta,
  Bsup(x) = Env5aux (fun c B m => Env5 (F-1) c B m)
  F (codeSize cf) cf ((sqrt x + snd x + sqrt F + 1)^2)
  (snd x + stopIdx cf x F). Level 0: sharp<=Env5aux
  + irrel + mono to Bsup (factor >=1). Level 1:
  exact stopIdx sum, terms bounded by Bsup(x) via
  sharp<=Env5 + irrel + mono (visited pair
  <= B0 by pair_le_sq_add, visited snd <=
  snd + stopIdx). Levels >=2: sum bound
  stopIdx(nestedRfind (delta-1) cf) x F = 0 by D2,
  one term, IH at delta-1. `Env5sharp_nestedRfind_le_gen`:
  Env5sharp (F+1) (nestedRfind delta cf) x
  <= (stopIdx cf x (F+1) + 1) * Bsup_{F+1}(x)
  (fuel form, hp = Env5sharp_le_Env5). Contrast
  Env5: >= (sqrt F + 1)^delta on precChain1 base
  (loop_28 Env5aux_nestedRfind_ge); for precChain1
  Bsup at x=0 collapses to loop_29's <= 2F form.
- D4 prec uniformity attempt (NOT closed): EnvPrec2
  composition (loop_28a (m+1)2^m form) for Env5sharp
  prec clause is blocked: the sharp prec prevsum
  needs prev terms bounded by EnvPrec at fuel F-1
  with the SAME budgets, but Env5sharp is not
  fuel-monotone (comp clamp min(out0Val, F-1),
  D2 of loop_27) so fuel-uniform Bf/Bg budgets do
  not exist for the sharp majorant; Bg via banked
  Env5 value (loop_29) remains the prec budget.
  No prec closed-form improvement claimed.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in loop_collapse_05-29. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Own file: rfind_eval_cf_levels proof patterns
  (loop_27), stopIdx_of_eval/stopIdx_mono_le/
  stopIdx_le_sqrt_rfind, OEvalnQ_persist_le,
  Env5sharpaux_le_Env5aux + Env5aux_irrel/mono
  (loop_29), EBSumOfC_le, pair bound package
  (pair_le_sq_add, fst_le_sqrt_of_pair_le).
- papers/loop_collapse_23.md.._29.md; REMAINING_TASKS A2.
- SquaredBoundShadow/ClockFreePhiShadow read-only scope
  (untouched; sibling scratch not added).
- Sources not opened: NOT FOUND here, never ABSENT.

VERDICT (per item):
- Telescope stopIdx_le_of_eval + rfind_out_ge_snd:
  PROVED kernel (D1). Nested collapse
  stopIdx_nestedRfind_eq_zero: PROVED kernel (D2).
  Env5sharp nested-rfind joint visited bound
  (delta-free (stopIdx+1)*Bsup): PROVED kernel (D3).
- Comparison: no saturation family: actuals GAP-side
  on all tested families (banked kernel actuals
  loops_15-29; nestedRfind actual (K,3); loop_29
  Env5sharp <= 2(3d+4) < altQ on precChain1 family).
  Env5 bound-form crossing (loop_28) remains
  non-saturation: decided GAP-side under Env5sharp
  (loop_29) and now telescope-collapsed (D3).
- General GAP-PERSISTS (Env5sharp (3d+4) c x < altQ d
  forall c x d>=d0, hence minimum 6): NOT proved.
  Exact remaining terms: (i) general-cf joint visited
  telescope in Env5sharp closed form — D1 telescopes
  stopIdx along snd at one rfind node; lifting to a
  budget-parameter Env5sharp2 sound for arbitrary cf
  nesting (pair/comp/prec contexts, BudOk-style
  trajectory predicate) is not formalized; the
  nestedRfind chain case D3 uses the stronger D2
  collapse available only on rfind chains;
  (ii) Bsup still Env5-tower in visited bound
  (EnvY base, loop_28) — telescope removes the
  (sqrt F + 1)^delta nesting factor but not the
  cf-base Env5 value; (iii) prec uniformity D4
  (EnvPrec2 composition needs fuel-uniform budgets;
  Env5sharp fuel-nonmonotone). Minimum stays 7.
  No filler claim, no P=NP/P!=NP claim.
- Build: serialized `lake env lean BothCollapseShadow.lean`
  EXIT=0, 0 sorryAx; axioms standard trio printed for
  new theorems (rfind_out_ge_snd, stopIdx_le_of_eval,
  stopIdx_nestedRfind_eq_zero,
  Env5sharpaux_nestedRfind_le,
  Env5sharp_nestedRfind_le_gen); no native_decide.
  Sister files untouched.

REMAINING: budget-parameter Env5sharp2 with BudOk
trajectory predicate (general cf nesting telescope)
+ Env5sharp-base closed form replacing Env5-tower
Bsup (subcode-size budgets through prec nesting
despite fuel-nonmonotonicity, e.g. EnvPrec2 with
fuel-indexed budgets), closing Env5sharp2(K) < altQ
forall codes at K=3d+4 (minimum 6) or a saturation
family with kernel attainments; altCode empty exact
actuals; small-T depth-3 actuals; linear-clock
persistence; general gated family kernel theorem.

Closures searched: stopIdx telescope along snd
(kernel D1); nestedRfind stopIdx collapse
(kernel D2); delta-free nested Env5sharp bound
(kernel D3). Not searched: BudOk budget formalization
for general cf (named term i); EnvPrec2 prec
composition for Env5sharp (blocked D4, named term
iii); Env5sharp2 bound-form crossing families
beyond nestedRfind (none found).
