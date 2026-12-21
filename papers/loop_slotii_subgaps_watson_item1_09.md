# WATSON loop item1_09 - class 2 input clocks: attainability derived

QUESTION: For clocks depending only on input x (polynomial,
TMConstructivePoly-style), does attainability follow from
machine-grounding plus pump richness, with pumpCode at a padded
input attaining the needed (clock, q) pair?
Effect terms: input clocks are the natural PPT-shaped budgets
(time bounded in input size). If attainability derives there,
the pump lifts to that grade and the scoped slot is empty under
input clocks over the full code class. Remaining hypotheses
then isolate exactly what a counter-model must violate.

DOMAIN CENSUS (per object, never averaged):
- D1 witness-input derivation: actors pumpCode at witness input
  x'; currency B(x')=B(x) with x'<B(x'); anchor
  `attainable_of_input_clock_witness`.
- D2 weakened attainability: actors breaking-attained query
  counts only; currency hypothesis strength; anchor
  `AttainableBreaking`, `schema_pump_imp'`.
- D3 degenerate boundary B(x)=x: actors top-level fuel guard;
  currency vacuity; anchor `tmCost_guard` (item1_08).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-08. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/CandidateAttainShadow.lean` pump lemmas (kernel, this
  loop): `pump_tmCost_any` at arbitrary input x<=k. Prediction:
  for input clock B with a witness x'<B(x) at B(x')=B(x), the
  pump at x' attains (B(x), q') empty for every q'. Corroborated
  by `attainable_of_input_clock_witness`.
- Item1_06 derivable regimes (kernel, relied on): same-input
  pump closure was the hypothesis there; the witness-input form
  strictly weakens it (x' may differ from x, e.g. x'=0 for
  constant clocks). Corroborated by the const corollary
  recovering the single-fuel regime.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (class 2 only, scoped):
- A4 DERIVABLE for input clocks with sub-clock witnesses over a
  pump-admissible U class (endpoint i for this class): kernel
  `attainable_of_input_clock_witness` (standard trio), with
  corollaries for B(x)=x+2 same-input witness
  (`attainable_input_clock_poly2`, hypothesis
  predU(pumpCode q,x) for all q,x - discharged by predU=True,
  the full code class) and constant clocks
  (`attainable_input_clock_const`, witness input 0).
  Combined with kernel `schema_pump_imp'`, the scoped slot is
  empty at this grade: no SchemaBarrier with input clock,
  pump-admissible predU, and witness inputs exists. A4 demoted
  from extra to derived-in-class, modulo the two named
  hypotheses (witness existence is a property of B, checkable
  per B; pump admissibility is predU closure, trivial for the
  full class, real for subclasses - V3 territory, item1_05).
- Weakening recorded: item1_06 A4 quantifies over all q';
  `schema_pump_imp'` shows AttainableBreaking (only attained
  q') suffices for the contradiction. Degenerate B(x)=x: every
  cost guard-exhausts to (x,0) (kernel guard lemma), so no
  breakRel with q'>0 exists and A4' holds vacuously; full A4
  fails there but is moot. On paper, no kernel theorem claimed
  for the degenerate boundary beyond the guard lemma.
- Docs updated this loop (class 1/2 verdicts appended to
  GAP_REAL_PPT scoping paragraph).
Shadow: `lake env lean CandidateAttainShadow.lean` EXIT=0,
0 sorryAx; class-2 theorems standard trio (size-clock chain
carries its disclosed native_decide axiom from item1_08).
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound.

Closures searched: input-clock witness derivations. Not searched
this loop: TM2 costs (next loop), evaluator clocks.
