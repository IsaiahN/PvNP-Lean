# WATSON loop item1_16 - invent N1 (attainability-Qb, natural clock): killed by boundedViolators

QUESTION: Candidate N1 in the natural-clock class with
rule-based Qb (empty-oracle attainability at the cost's clock):
which fields pass kernel validation, and which single field
kills the shape?
Effect terms: attainability-Qb is the canonical rule-based
candidate (no point overrides). If it died only on
boundedViolators, the fix is a finite-false-set restriction
(N2, next loop) with the same universal/breakRel machinery. If
it died on universal, the shape itself was wrong.

DOMAIN CENSUS (per field, never averaged):
- D1 universal: actors emptySpectrumAt tables, completeness
  monotonicity; currency table membership; anchor
  `empty_mem_spectrum`, `qBAtt_universal`.
- D2 breakRel/hf: actors clock-3 witness and cheap point (1,0);
  currency (3,2) and (1,0) attainability; anchor
  `qBAtt_clock3_notQ`, `qBAtt_one_zero`.
- D3 boundedViolators: actors clock-2 table (leaf codes only);
  currency vertical ray (2,N); anchor `qBAtt_not_bounded`.
- D4 AEvalnQ infrastructure: actors Int-oracle evaluator,
  bool embedding; currency costA_bool readiness; anchor
  `AEvalnQ_bool_embed`, `algCostNat_bool`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-15. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SlotIIAtom.lean` section 11 OEvalnQ clauses (read in
  item1_03-10, copied this loop): AEvalnQ mirrors them with
  Int answers clamped to {0,1,2}. Prediction: bool-embedded
  AEvalnQ equals OEvalnQ by fuel/code induction (the embed
  proof shape of section 11/15). Corroborated kernel:
  `AEvalnQ_bool_embed` standard trio.
- Item1_12/13 saturation question (relied on): pure
  attainability-Qb needs spectra to saturate at large costs.
  Prediction: false at clock 2 (only leaf codes, q<=1) for
  arbitrarily large q. Corroborated kernel:
  `qBAtt_not_bounded`.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (per field, natural clock, ONE Qb, SPEC-CHANGE label
where the clock form differs from SIM single-fuel):
- universalProof PASS (kernel `qBAtt_universal`, via general
  clock completeness `empty_mem_spectrum` +
  `mem_codesUpTo_mono` from item1_08 completeness).
- hf_notQ/hf_cheap/hf_nonzero at f=(1,0): PASS (kernel
  `qBAtt_one_zero`: clock-1 table is empty since size>=1;
  bits/actions (1,0) satisfy <=1 bounds, nonzero). Note (3,2)
  does NOT satisfy TM-style hf_cheap - recorded honestly; the
  cheap violator is (1,0), the breakRel point is (3,2).
- breakRel PASS (kernel `qBAtt_clock3_notQ` + clock-3 witness
  oracle cost from item1_14).
- boundedViolators FAIL (kernel `qBAtt_not_bounded`): for every
  N, cost (2,N) is unattainable at clock 2 (leaf codes only,
  q<=1) with sum >= N. Saturation is false; pure
  attainability-Qb and any spectrum-bound rule q<=f(b) with
  f(2) finite share this death (false rays at fixed small
  clocks), proved for attainability-Qb here.
- costA_bool PASS-form (kernel `algCostNat_bool`: AEvalnQ-based
  algCost, evaluator-defined not stipulated).
- N1 label: PARTIAL-KILL, exact failing field =
  boundedViolators. Tinker direction for item1_17: restrict
  false set to a proved-finite set {(1,0),(3,2)} (rule: finite
  table), retaining universal/breakRel/AEvalnQ machinery.
Shadow: `lake env lean CandidateAttainShadow.lean` EXIT=0,
0 sorryAx, all new theorems standard trio. Design/shadow only:
no filler existence claimed, no P=NP or P!=NP claim, no circuit
lower bound. Natural clock is a variant form (SPEC-CHANGE vs
SIM single-fuel); simultaneity/one-Qb hold in N1/N2 design.

Closures searched: attainability-Qb fields, AEvalnQ embedding.
Not searched this loop: breakAlg witness (moot for N1, next
loop), TM2-full slot (sister room, PENDING in matrix).
