# WATSON loop richness_01 - candidate conditions R1/R2/R3 tested, padded-pump richness theorem

QUESTION: What is the weakest clean richness condition R on a
clock kappa : OCode x Nat -> Nat such that attainability is
DERIVABLE for all kappa satisfying R, with the pump-closure
hypotheses of `attainable_of_input_clock` and
`attainable_of_const_clock` (CandidateCoverageShadow) eliminated
or reduced to proved code-padding lemmas?
Effect terms: a working R closes clock classes wholesale (one
theorem, every kappa satisfying R, instead of per-class
derivations). A failed R forces per-class work forever.

DOMAIN CENSUS (per object, never averaged):
- D1 candidate R1 (unpadded pump, SaturationShadow form):
  actors pump codes at sub-clock inputs; currency clock-value
  coverage; anchor `RichPump`, `richPump_implies_richPad`.
- D2 candidate R2 (padded pump, this room): actors the
  padPair/pumpCode family; currency clock-value coverage with
  size padding free; anchor `RichPad`, `padPump_tmCost`.
- D3 candidate R3 (dependence form / monotonicity): actors
  size-only, input-only and monotone combined clocks; currency
  whether form alone implies coverage; anchor
  `not_richPad_clockSizeId`, `clockNat_input_mono`,
  `not_richPad_clockNat`.
- D4 schema-grade R and endpoint: actors RichSchema, spec
  axioms A1/A2/A3/A5; currency barrier emptiness; anchor
  `RichSchema`, `attainable_of_richSchema`,
  `schema_barrier_empty_of_rich`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_06. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/CandidateCoverageShadow.lean` (read in full): regimes
  `attainable_of_input_clock`, `attainable_of_const_clock`,
  each carrying an explicit pump-closure hypothesis on predU;
  evasion instance `clockSing`/`evasionBarrier`. Prediction:
  the closure hypotheses, not the clocks, are what a generic
  condition must absorb. Corroborated: RichSchema states the
  closure once, as part of R.
- `lean/CandidateAttainShadow.lean` (read in full):
  `attainable_of_input_clock_witness` (class 2, witness-input
  form), `padPair`/`padPair_tmCost`/`attainable_sizeClock_small`
  (item1_13). Prediction: pair-with-zero padding is
  cost-preserving at every fuel (proved there, replayed here
  as `padPair_tmCost`), so the pump family can be enlarged by
  size padding for free. Corroborated by `padPump_tmCost`:
  padded pumps attain (K, q') at every input below the guard.
- `lean/SaturationShadow.lean` (read in full; sister room,
  uncommitted at read time, edited by nobody here): already
  landed the k = 0 form `attainableBreaking_of_pump_rich` and
  the combined-clock gaps. Prediction: R1 suffices but is
  stronger than needed; padding weakens it strictly (more
  codes at each clock value). Corroborated:
  `richPump_implies_richPad` and the strictness examples in
  D3 below (clocks failing R1 for size reasons that padding
  still cannot save are refuted for R2 on the same values).
- `papers/loop_slotii_subgaps_watson_item1_06.md` and `_07.md`
  (read in full): axiom ledger A1-A5, evasion verdict.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- R DEFINED AND PROVED SUFFICIENT (kernel):
  `RichPad kappa := forall p q', 1 <= kappa p -> exists k x,
  x < kappa p /\ kappa (padPair (pumpCode q') k, x) = kappa p`.
  Theorem `attainableBreakingClock_of_richPad`: forall kappa,
  RichPad kappa -> AttainableBreakingClock kappa. Full form
  `fullAttains_of_richPad`. Schema form
  `attainable_of_richSchema`: RichSchema S -> Attainable S,
  and endpoint `schema_barrier_empty_of_rich`: no SchemaBarrier
  satisfies RichSchema.
- R1 (unpadded) is sufficient (SaturationShadow, reproved here
  as the k = 0 implication) but strictly stronger: R2 admits
  one extra free parameter k over the proved padding family.
- R3 REFUTED as sufficient (kernel): the size clock
  `clockSizeId` (size-only dependence) fails RichPad at clock
  value 1 (`not_richPad_clockSizeId`); the natural clock
  `clockNat` (input-monotone, proved
  `clockNat_input_mono`; size-monotone by the same formula)
  fails RichPad at clock value 2 (`not_richPad_clockNat`);
  `clockPow` fails RichPad at clock value 2
  (`not_richPad_clockPow`). Dependence form and monotonicity
  alone imply nothing about coverage. Input-only dependence
  works ONLY with the witness-input clause
  (`richPad_of_input_witness`), which is R restricted to
  input clocks.
- Weakest-clean status, stated precisely: the absolute weakest
  sufficient condition is attainability itself, so R is claimed
  weakest only WITHIN PUMP FORM (conditions using only the
  proved padPair/pumpCode family). No stronger claim.
- Per-class R-satisfaction (kernel here unless cited):
  constant clock >= 1: R holds (`richPad_const`), unpadded
  witness x = 0. Input clock x+2: R holds
  (`richPad_inputPlus2`), witness x = p.2. General input clock
  B: R holds iff-style under the witness condition
  (`richPad_of_input_witness`; the iff at schema grade for
  predU/predB = True classes is `richSchema_iff_richPad`,
  with the positivity side condition 1 <= kappa p made
  explicit after a first-build failure showed it necessary).
  Schema corollaries `richSchema_of_const`,
  `richSchema_of_input_witness` restate the old per-regime
  closure hypotheses as the single R clause.
  Combined clocks (natural, square-natural, square-sum,
  product, 2^size, size^2): R FAILS (this file for natural
  and 2^size; see loop_richness_02 for the singling clock);
  attainability itself fails for them by SaturationShadow
  (`clockNat_not_attainable`, `clockSqNat_not_attainable`,
  `clockSqSum_not_attainable`, `clockProd_not_attainable`,
  `clockPow_not_attainable`, `clockSqSize_not_attainable`),
  cited not reproved. Saturation pump-range partial results
  (`nat_pump_range` etc.) say attainability holds only in the
  small-q' range there, which is exactly where R's witnesses
  exist class-by-class; R as a global condition fails.
- Build: `lake env lean RichnessShadow.lean` EXIT=0, 0 sorryAx,
  standard trio on every printed axiom, no native_decide.
  Design/shadow only: no filler existence claimed, no P=NP or
  P!=NP claim, no circuit lower bound.

REMAINING: sharpness (does A1+A2+A3+A5 imply R? deciding
experiment in loop_richness_02); whether TM2-grade clocks have
a padded-pump analogue (popChainTM padding is the TM2 twin,
CandidateAttainShadow class 3, not integrated here); consumed
clock (evalB2) analogue of R (sister ConsumedCandidateShadow
territory, not touched).

Closures searched: R1/R2/R3 candidate conditions, padding
lemma, per-class verdicts for const/input/size/natural/exp.
Not searched: TM2-grade and consumed-clock richness forms.
