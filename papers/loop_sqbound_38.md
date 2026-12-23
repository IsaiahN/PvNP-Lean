# WATSON loop sqbound_38 - squared clocks (PHASE 2 fill-in, ZOOM regime-wise zeroPoint stratum): control at constructed points REFUTED (kernel counterexample) + weakened queried-prefix conditional bound + prec seed transfer; two-sided prescription OPEN (exact term)

PHASE 2 FORTIFY fill-in (post-verdict; NO verdict claim).
DIAL-OR-ZOOM DECISION: ZOOM regime-wise zeroPoint stratum
(continued sq34-37). Base HEAD e7ca101e (sq37 pushed);
sqbound_38 lean: S1 landed inside sister commit 58cdf5a5
(loop_collapse_37 add swept the working tree — disclosed),
S2 00a89178, S3 4468976b.

QUESTION: (1) All-true-prefix regime control at
constructed zeroPoint points for outer depth o>=1, or
counterexample + queried-prefix weakening. (2)
Unconditional comp-outer Phi for o>=1. (3) Prec pair
bound per-round analog.

DOMAIN CENSUS (per object, never averaged):
- D1 control counterexample (kernel, by decide):
  `compOuter_control_counterexample`: outer
  comp (comp right right) succ (SuccLayerK 1, core
  comp right right), inner right (plain), a=0, m=2.
  Hit at t0=4 in regime A (0+0<4) with intermediate
  w0=eVal right (pair 0 4)=4 satisfying u=[] interior
  fst w0+1<snd w0 (0+1<2); composed false-projections
  F={[false,false]}, D=3, lower bound max m (a+I+1)=2;
  constructed t'=zeroPoint 3 [[false,false]] 2 has
  intermediate w'=t' with fst w'+1<snd w' FALSE and
  eVal at t' nonzero. Hence NO proof of regime
  preservation from vanishing prescriptions alone
  exists; queried-prefix control as an unconditional
  construction theorem is refuted. (Mechanism:
  zeroPoint growth on unconstrained branches makes
  fst of intermediate values large; vanishing
  prescriptions bound only prescribed coordinates.)
- D2 weakened conditional bound (kernel):
  `pair_hit_bound_compOuter_A'`: sq36 bound with hreg'
  weakened to all-true-prefix interior inequalities
  (the weakest form eVal_comp_outer_A' reads), same
  tower (max m (a+I+1)+2)^(2^D). Hypotheses at hit t0
  and at constructed t' both supplied by hreg'.
- D3 prec seed transfer (kernel):
  `precRoundVal_layerK_seed_agree`: equal cf seeds +
  true-side agreement at a+k + per-round interiors =>
  round values equal at both seeds (corollary of sq36
  precRoundVal_layerK_eq). With sq18
  prec_rounds_eval_straight, prec values transfer
  across agreeing seeds. Uniform prec pair bound:
  needs per-round all-true-prefix control at round
  inputs pair s (rv s) — rv regimes depend on rv values
  themselves, same obstruction as D1 (named D4).
- D4 open term (exact): two-sided prescription for
  o>=1 — prescribe queried-prefix inequalities (not
  only vanishing) at constructed points: e.g. zeroPoint
  variant with upper bounds on fst-coordinates of
  intermediate values, or regime-aware constructions
  per queried prefix of outer zeroCoords; prec analog
  per round. Phi uniform stands for: plain (sq33),
  layer (sq34), SuccLayerK pairs (sq35), comp-outer
  o=0 (sq37), comp-outer o>=1 conditional hreg' (D2).
- D5 verdict path (CLASSIFICATION scope; no verdict
  claim): clock units fuel k^2 both sq clocks; GAP
  actuals banked straight/depth1/cf4/L<=3; D2/D3 are
  bound-forms/transfer, no attainments >= gadget, no
  D0. General UNKNOWN both clocks at D4 term.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-37. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` Phase 2 item 2 (assigned).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  shiftCoords/compOuterCoords (sqbound_36/37),
  SuccLayerK (sqbound_35), zeroPoint (sqbound_33),
  prec rounds (sqbound_18/36).
- `papers/loop_sqbound_37.md` (banked prior record, via
  sq37 header/inventory and D4 o>=1 term).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5,
no P=NP verdict claim):
- `H(pair)`: comp-outer o=0 unconditional (sq37);
  o>=1 conditional on hreg' (D2). General straight
  unconditional: OPEN (D4 two-sided prescription).
- `H(comp)`: outer succ depth>=1 OPEN at D4 term.
- `H(prec)`: seed transfer (D3); uniform prec pair
  bound OPEN (per-round control, D4).
- `H(rfind')`: banked assembly (sq18) + succ first-hit
  (sq37).
- Phi vs gadget: GAP actuals banked; bound-forms only
  new; general UNKNOWN both clocks. No D0 claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(all builds via global build-slot wrapper, owner
sqbound-shadow, serialized). #Axiom audit: standard trio
for all sqbound_38 additions
(compOuter_control_counterexample by decide,
pair_hit_bound_compOuter_A', precRoundVal_layerK_seed_agree);
Lean.ofReduceBool only via sq1K64_table. Design/shadow
only: no filler existence claimed, no P=NP or P!=NP claim,
no circuit lower bound. Docs and ledger not updated;
sister files untouched (one transient index.lock from a
sister git cleared without intervention; S1 landed inside
sister commit 58cdf5a5, disclosed above).

Closures searched: control-at-constructed-points
(refuted by kernel counterexample D1 — Python simulation
first, then decide); weakened-hint conditional bound
(kernel D2); prec seed transfer (kernel D3);
two-sided prescription (analysis D4: named term).
Not searched: two-sided zeroPoint constructions (D4
term), prec uniform pair bound (per-round control),
native K=64 routes.
