# WATSON loop sqbound_37 - squared clocks (PHASE 2 fill-in, ZOOM regime-wise zeroPoint stratum): hreg REFUTED as stated (swap counterexample) + all-true-prefix weakened iff + unconditional o=0 comp-outer Phi + succ first-hit bound; outer depth>=1 regime control OPEN (exact term)

PHASE 2 FORTIFY fill-in (post-verdict; NO verdict claim).
DIAL-OR-ZOOM DECISION: ZOOM regime-wise zeroPoint stratum
(continued sq34-36). Base HEAD 207205c5 (sq36 pushed);
sqbound_37 lean commits 0ad733ce (S1), 3e385e44 (S2),
de8fd9f3 (S3).

QUESTION: (1) Discharge hreg or refute + weaken.
(2) Unconditional comp-outer Phi. (3) Prec pair bound.
(4) rfind'-headed succ status.

DOMAIN CENSUS (per object, never averaged):
- D1 hreg disposition (kernel): strong hreg (interior
  inequalities at intermediate values for ALL large t)
  is FALSE: `hreg_counterexample_swap` — inner swap code
  pair right left at pair 0 1 gives fst+1<snd false by
  computation (1+1<0). Weakened sufficient forms proved:
  (a) `pathVal_add_iff_shiftCoords'`: interior needed
  only at all-true prefixes replicate j true (the
  prefixes shiftCoords visits); (b) outer depth o=0
  needs NO interior hypothesis: `shiftCoords_zero`
  (shiftCoords 0 pref p = some [pref++p]) +
  `eVal_comp_outer_zero_A` (o=0 composed iff,
  unconditional on regimes; only inner regime a+k<t).
- D2 weakened composed iff (kernel): `eVal_comp_outer_A'`
  — sq36 composed iff with hint restricted to
  all-true prefixes. This is the weakest form the
  shiftCoords recursion reads.
- D3 unconditional o=0 comp-outer bound (kernel):
  `pair_hit_bound_compOuter_zero`: plain outer cg_i,
  SuccLayerK inners f_i (any succ depths i_i), given hit
  -> simultaneous hit t' <= (max m (a+I+1)+2)^(2^D),
  I=max i1 i2, D=max coordDepth of comp codes — explicit
  in (a,m,codeDepth,succDepth), no t0, NO hreg.
  Construction: regime split a+I<t0 (zeroPoint on
  composed false-projections; [] composed coords
  impossible by not_mem_pullZ_nil + shiftCoords_zero)
  else given hit within a+I. Corollary
  `hitBound2_pair_compOuter_zero`.
- D4 rfind'-succ + prec status (kernel/record):
  `hitBound1_comp_succ_plain`: first-hit bound for
  search predicate eVal (comp f succ) (plain f),
  Phi=(max m (a+2)+2)^(2^cd(comp f succ)) from sq35 at
  k=1 — the input sq18 rfind'_abstract_eval consumes
  for rfind'(comp f succ) searches (triangular form
  banked; no new search-semantics claim). Prec:
  prec_rounds_eval_straight (sq18, all straight cg)
  + precRoundVal_layerK_eq (sq36) stand; uniform prec
  pair bound needs per-round all-true-prefix regime
  control (D2 weakened form is the exact per-round
  hypothesis). Remaining exact term: all-true-prefix
  regime control for OUTER depth o>=1 at constructed
  points (intermediate values eVal f_i(...) regimes are
  pullback expressions not controlled by vanishing
  prescriptions alone); prec per-round analog.
- D5 verdict path (CLASSIFICATION scope; no verdict
  claim): clock units fuel k^2 both sq clocks; GAP
  actuals banked straight/depth1/cf4/L<=3; D3 Phi
  hit-index bound-form (tmCost via sq21 guards), no
  attainments >= gadget, no D0. General UNKNOWN both
  clocks at D4 term.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-36. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` Phase 2 item 2 (assigned).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  shiftCoords/compOuterCoords (sqbound_36), SuccLayerK
  (sqbound_35), four-regime succ (sqbound_34),
  zeroCoords/zeroPoint (sqbound_33), prec rounds
  (sqbound_18/36), rfind' abstract assembly (sqbound_18).
- `papers/loop_sqbound_36.md` (banked prior record, via
  sq36 header/inventory and D3/D4 hreg term).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D5,
no P=NP verdict claim):
- `H(pair)`: comp-outer o=0 unconditional (D3, new);
  o>=1 conditional on all-true-prefix regime control
  (D2 form). General straight: OPEN (D4).
- `H(comp)`: outer plain + SuccLayerK inner closed
  (D3); outer succ depth>=1 OPEN (D4).
- `H(prec)`: rounds agreement (sq36) + straight evals
  (sq18); uniform prec pair bound OPEN (per-round
  regime control, D4).
- `H(rfind')`: succ first-hit bound (D4 kernel cor.);
  triangular assembly banked (sq18).
- Phi vs gadget: GAP actuals banked; bound-forms only
  new; general UNKNOWN both clocks. No D0 claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(all builds via global build-slot wrapper, owner
sqbound-shadow, serialized). #Axiom audit: standard trio
for all sqbound_37 additions (shiftCoords_zero,
pathVal_add_iff_shiftCoords', hreg_counterexample_swap,
eVal_comp_outer_zero_A, eVal_comp_outer_A',
pair_hit_bound_compOuter_zero, hitBound2_pair_compOuter_zero,
hitBound1_comp_succ_plain); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated; sister files untouched.

Closures searched: strong-hreg refutation by computed
swap intermediate values (kernel D1); weakened iff by
induction with replicate-prefix hints (kernel D1/D2);
o=0 unconditional composed form via shiftCoords_zero
(kernel D1); o=0 comp-outer uniform bound by maximal-
shift case split (kernel D3); succ first-hit from sq35
pair bound (kernel D4).
Not searched: all-true-prefix regime discharge for
o>=1 (D4 term), prec uniform pair bound (per-round
control), succ under rfind' search semantics beyond
first-hit bound input, native K=64 routes.
