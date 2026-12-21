# WATSON loop minfuel_01 - minimal-fuel clocks: placement excluded,
# attainability derived

QUESTION: For the minimal-fuel clock kappa_min(p) = least fuel k
such that OEvalnQ at the empty oracle terminates on p (convention
0 when no such k; cap-by-search variants kappa_min^B = least
halting fuel at most B, else B), where does it sit in the
dependence partition relative to the class-4 consumed clock, and
does attainability hold at kappa_min?
Effect terms: least fuel is the clock a budget-optimal evaluator
would pay. If it were checker-admissible and attainability held,
the pump would lift to budget-optimal accounting. If the clock is
not checker-computable, the pump lifting is moot for slot
admissibility however true the spectrum theorem is.

DOMAIN CENSUS (per object, never averaged):
- D1 least fuel: actors `HaltsAt`, `HaltsEmpty`, `kminNat`
  (Nat.find form, 0 = never-halting convention; fuel 0 never
  terminates, so the convention is unambiguous); currency least
  fuel against queries; anchors `kminNat_spec`,
  `haltsEmpty_iff_kminNat_ne_zero`, `kminNat_eq_of` in
  `lean/MinFuelShadow.lean`.
- D2 capped search: actor `kminCap B` (bounded search over the
  total evaluator, tested variant); currency cap B against least
  fuel; anchors `kminCap_eq_kminNat` (agrees inside the bound),
  `kminCap_eq_of_not_halts` (sentinel B outside), `kminCap_never`
  on the concrete never-halting code `neverCode` (every fuel
  none, kernel `neverCode_none`).
- D3 consumed clock: actor class-4 `clockFun` (replayed from
  CandidateAttainShadow item1_11; consumed steps of evalB2 at
  allotment fuelOf); currency consumed steps against least fuel;
  anchors `loopClock` (=4), `clockFun_pairqq` (=3),
  `clockFun_succ5` (=1) against `kminNat_loopPair` (=1),
  `kminNat_pairqq` (=1), `kminNat_succ5` (=6), all kernel.
- D4 checker: actors `KminChecker` (OCode checker computing
  kminNat on decoded inputs at an arbitrary bound function) and
  its polynomial form; currency checker output against halting;
  anchors `no_kminChecker`, `no_kminChecker_poly`,
  `haltsEmpty_embed_iff`.
- D5 spectra: actors `costMin` (kminNat, queries at that fuel) and
  `pumpCode`; currency fuel against queries; anchors
  `attainableMin_derived`, `pump_costMin`,
  `queries_gt_kminNat_witness`, `loop_costMin_oracle15` (= (1,0))
  against the replayed class-4 `loop_oracle_cost_class4` (= (4,16)).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-17. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/TM2SlotShadow.lean` Task A (read, landed): prediction -
  evalB2 projects exactly onto OEvalnQ on (value, queries), bits =
  consumed vs allotted, so class-4 consumed and allotted-fuel
  spectra differ only in the bits coordinate. Corroborated and
  relied on: the replayed `evalB_eq_OEvalnQ` plus concrete
  `evalB` decides give the loop fuel-1 values directly.
- `lean/CandidateAttainShadow.lean` class 4 (read): prediction -
  empty-consumed 4 vs oracle queries 16 at allotment 256 for the
  loop code. Corroborated by replayed `loopClock` and
  `loop_oracle_cost_class4` (kernel). The minimal-fuel loop value
  is 1, not 4: least fuel and consumed steps are different
  currencies, which is the correction this loop banks.
- `lean/TM2ToOCodeShadow.lean` Steps A-C pattern (read):
  prediction - an OCode checker deciding a halting-shaped
  predicate at any bound contradicts Mathlib
  `ComputablePred.halting_problem`. Corroborated by
  `no_kminChecker` (kernel, standard trio; the Mathlib theorem
  is cited, not claimed).
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (minimal-fuel clock only, scoped):
- PLACEMENT: ILL-FORMED as a checker-admissible slot clock.
  `kminNat` typechecks classically as a Nat-valued clock field
  (`kminClock`, noncomputable def), but no OCode checker computes
  it at any bound function, hence none at a polynomial bound
  (`no_kminChecker`, `no_kminChecker_poly`, kernel): such a
  checker would decide empty-oracle halting on embedded Mathlib
  codes (`haltsEmpty_embed_iff`), contradicting
  `ComputablePred.halting_problem` at input 0. The class is
  therefore excluded from checker-admissible clocks. The capped
  variant `kminCap B` IS a total computable bounded search
  (agreement inside the bound, sentinel B outside; finite table
  `finite_kminCap_table` kernel); whether an OCode checker at
  polynomial bound computes the capped clock is NOT proved here.
- RELATION TO CLASS 4 (correction, kernel): the equality
  kappa_min = consumed-empty at halting pairs is FALSE and the
  two clocks are incomparable: loop pair 1 vs 4
  (`kminNat_ne_clockFun_loop`), pair-of-queries 1 vs 3
  (`kminNat_lt_clockFun_pairqq`), succ at input 5 gives 6 vs 1
  (`clockFun_lt_kminNat_succ5`). Least fuel charges the top guard
  bound plus prec/rfind depth; consumed charges executed nodes.
  Neither bounds the other.
- SPECTRA: attainability DERIVED at kappa_min
  (`attainableMin_derived`, kernel): pump codes at input
  kappa_min(p) - 1 realise (kappa_min(p), q) at the empty oracle
  for every q, since pair/comp nodes spend no fuel in OEvalnQ.
  The class-4 bound queries_empty at most consumed does NOT
  transfer: queries at least fuel can exceed it (pair-of-queries
  cost (1,2), `queries_gt_kminNat_witness`). The item1_11 loop
  gap (4,16) does NOT persist at this clock: kappa_min(loop) = 1
  and the oracle-below-15 evaluation at fuel 1 does not terminate
  (charges queries 0), so `costMin` oracle = (1,0) against
  class-4 (4,16) at allotment 256 (`loop_gap_not_at_kmin`).
- Combined verdict, named exactly: spectrum attainability holds
  at kappa_min, but the clock is checker-inadmissible, so the
  pump lifting at this clock does not yield a slot-admissible
  clock. Placement result, not a filler result.
- Scope limits, named: the checker refutation is for checkers
  computing the clock itself on decoded inputs (encoding via
  Mathlib encode/ofNatCode); a Qb-on-costs checker under
  TMConstructivePoly takes a cost, not a code, and is not refuted
  by this theorem. The 0-convention for non-halting codes and
  the B-sentinel for capped search collide with genuine values
  (cap 0 at the loop pair is the sentinel 0, see
  `finite_kminCap_table`).
Shadow: `lake env lean MinFuelShadow.lean` EXIT=0, 0 sorryAx,
no native_decide used in the file; all printed axioms are the
standard trio [propext, Classical.choice, Quot.sound].
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound.

Closures searched: least-fuel vs consumed relation (both
directions refuted with kernel witnesses), capped-search
agreement and sentinel behaviour, pump attainability at
kappa_min, loop-code oracle collapse at fuel 1, checker
noncomputability via Mathlib halting_problem. Not searched this
loop: OCode checker for the capped clock, Qb-on-costs checkers
over kappa_min spectra, TM2-grade minimal-fuel clocks.
