# WATSON loop item1_01 - coin five candidates, test, kill at TM grade (after v17, 97a9d5c7)

QUESTION: Can a candidate filler for the TM-grade slot be invented
from the fixed form: every field of `TMBarrierSlot` named with
candidate content, then tested against `slotII_all`, the three
`BarrierFree` breaks, all necessity bounds, and the poly checker
obligation?
Effect terms: if invention is possible at this grade, effort goes to
building the named checker and algebraic evaluator. If the form
itself blocks every invention, effort goes to form repair at the
clock, not to more Q invention.

DOMAIN CENSUS: one loop per candidate family, verdicts per family,
never averaged.
- D1 counting/compression (C1): actors pump codes, query counts;
  currency queries against a fixed clock; anchor `tmCost` spectrum.
- D2 algorithmic-method shape (C2): actors cost pairs only, the
  method itself is not visible to `Qb`; currency queries; anchor
  `Qb : Cost -> Bool` type signature.
- D3 self-reference (C3): actors a diagonal code and its trace
  oracle; currency a single query count numeral; anchor statability
  of `Qb` without slot (i).
- D4 algebraic-geometry flavour (C4): actors an `Int` oracle value 2
  branch; currency queries after the branch; anchor `AlgAgreement`.
- D5 oracle-separation transplant (C5): actors a diagonal Boolean
  oracle; currency queries; anchor `tmCost` counts queries only.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline, loop 7 record
via `papers/watson_shape_exhibit_nature.md` lines 33-35) with Fig 6
:32 and Fig 8 :40-42: low overlap (bind the term, improve the working
instrument, classify the failure). TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SlotIIAtom.lean` (read this loop, sections 0-25): `tmCost`
  returns `(fuel, q)` in all cases; `TMCodeSlot` has one `fuel` field
  for all codes. Prediction from the text alone: the empty-oracle
  spectrum at fixed fuel is the whole vertical line, because
  unconditional query trees attain every count. Corroborates the
  pump-lemma kill below; the lemma is kernel-checked, so this is
  corroboration, not the evidence itself.
- `papers/watson_shape_exhibit_nature.md` (read this loop): Chaitin,
  Bell/CHSH, no-cloning and Arrow instantiate the grammar but none
  carries the barrier clauses at the PPT class. Prediction: counting
  and diagonal shapes will fail at exactly the barrier/clock joints.
  Corroborates C1, C3, C5 kills. Per-domain verdicts kept separate.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (from the figures), per candidate:
- C1 KILL. Bounded violators, cheap f, breakAlg-on-paper and
  nonconstant cost pass; universal fails at `(3,2)` by pump.
- C2 KILL. Unbounded version fails bounded violators (tinkered to a
  bounded band), then pump kills the band. Method content invisible
  to `Qb` recorded as a separate structural failure.
- C3 KILL. Self-reference collapses to a numeral under `Qb`
  statability; pump kills the numeral. OCode recursion theorem for
  traces stays UNKNOWN with its deciding experiment named in
  `papers/candidates_item1/candidates.md`.
- C4 KILL. breakAlg passes on paper given the `AEvalnQ` design
  (itself UNKNOWN, not in tree); universal fails at `(6,7)` by pump.
- C5 KILL. Universal fails at `(2,9)` by pump; oracle identity is
  invisible to `tmCost`.
Classification under Fig 8 :40-42: underivable-in-principle at the
current form (single global fuel), not merely unreachable-at-budget.
Instruction: go outside the current clock design (form repair),
do not search more Q choices inside it.
Shadow: `lean/CandidateShadow.lean` pump lemma and
`no_tmBarrierSlot`, EXIT=0, 0 sorryAx, standard trio only.
Design/shadow only: no existence claimed, no P=NP or P!=NP claim,
no circuit lower bound.

Closures searched: SlotIIAtom form and necessity bounds; RUN 1551
analogue record; loop 13 checker tightening. Outside closures named
from the record, not re-searched this loop.
