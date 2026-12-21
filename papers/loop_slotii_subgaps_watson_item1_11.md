# WATSON loop item1_11 - class 4 evaluator-consumed clocks: attainability independent

QUESTION: For clocks defined as runtime actually consumed by a
stated evaluator (empty-oracle consumed steps, allotment
separate), does attainability follow, or does the
allotted-versus-consumed distinction separate spectra?
Effect terms: consumed-time is the most physical clock (real
machines pay for steps taken, not budget allotted). If
attainability held there, the pump would lift to the most
realistic cost model. If it fails (empty-consumed small,
oracle queries large), the pump's attainability is tied to
allotted-fuel accounting specifically.

DOMAIN CENSUS (per object, never averaged):
- D1 evaluator: actors `evalB2` (budget/fuel structural replica
  of the SlotIIAtom evaluator, counting consumed steps per
  executed node); currency consumed against queries; anchor
  `evalB2` definition in `lean/CandidateAttainShadow.lean`.
- D2 bound: actors empty evaluations; currency queries <=
  consumed (same oracle both sides); anchor
  `evalB2_queries_le_consumed`, `evalB2_consumed_pos`,
  `costFun_empty_queries_le_clock`.
- D3 loop separation: actors rfind loop code (comp query right),
  allotment fuel 2^(size+x+4); currency empty-consumed 4 versus
  oracle queries 16; anchor `loopClock`, `loop_oracle_cost`
  (kernel simp+decide at raised maxRecDepth),
  `consumed_not_attainable`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-10. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/CandidateAttainShadow.lean` evalB2 construction (this
  loop, kernel): prediction - at the empty oracle the rfind
  loop stops after one iteration (consumed 4) while an oracle
  true below 15 iterates 16 times within the same allotment.
  Corroborated by `loopClock` (=4) and `loop_oracle_cost`
  (=(4,16)), both kernel standard trio via simp-unfold plus
  decide on the closed term at maxRecDepth 100000.
- Item1_06 schema (relied on): its tmU/tmB fields identify
  evaluator fuel with the bits clock. Prediction: consumed
  clocks fall outside the schema coverage (allotment != clock),
  so schema pump does not apply here. Corroborated by the
  field definitions; the class-4 verdict is therefore stated
  directly for costFun, and the coverage hole is named.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (class 4 only, scoped):
- A4 INDEPENDENT for evaluator-consumed clocks (endpoint ii):
  kernel `consumed_not_attainable` (standard trio, EXIT=0 exact
  command). Mechanism, stated precisely: empty-oracle queries
  are bounded by empty consumed steps for every code
  (`evalB2_queries_le_consumed`), so at consumed clock C the
  empty spectrum has queries <= C; the rfind loop code has
  empty consumed 4 but oracle queries 16 within allotment
  fuel 256 (guard pair(0,m)=m^2 fits for m<=15), giving the
  oracle-only pair (4,16). Gap named exactly: (4,16) for
  loopPair under allotment 2^(size+x+4).
- Barrier fields on paper over costFun: Qb false at (0,1) and
  (4,16) (kernel `costFun_empty_ne`: (0,1) by clock positivity
  `clockFun_pos` from `evalB2_consumed_pos`; (4,16) by the
  bound), cheap f=(0,1), breakRel by loop_oracle_cost,
  breakAlg by value-2 override pattern as in item1_07,
  bounded violators N=21. No full barrier instance formalized
  in this loop; the kernel core is non-attainability plus the
  two cost computations, which is what class 4 asked.
- Scope limits, named: evaluator is the stated evalB2 (its
  queries projection equals evalB/OEvalnQ queries by clause
  mirroring; that projection lemma is NOT proved here -
  deciding proof is the budget-induction sketched in D1).
  Allotment function 2^(size+x+4) is a stated choice; smaller
  allotments shrink the attainable oracle query count (guard
  caps), larger ones widen the gap. The bound
  queries_empty <= consumed_empty is allotment-independent.
- Docs updated this loop (class 4 verdict appended).
Shadow: `lake env lean CandidateAttainShadow.lean` EXIT=0,
0 sorryAx; class-4 theorems standard trio (item1_08 size chain
elsewhere in file carries its disclosed native_decide axiom).
Design/shadow only: toy allotment/clock labels in file; no
filler existence claimed, no P=NP or P!=NP claim, no circuit
lower bound.

Closures searched: consumed-clock spectra via evalB2 bound and
loop computations. Not searched this loop: evalB2-to-tmCost
projection lemma (named above), TM2 consumed-step clocks.
