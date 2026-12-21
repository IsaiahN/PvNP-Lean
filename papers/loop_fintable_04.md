# WATSON loop fintable_04 - concrete checker instantiation at QbBridge (TASK 3 landing)

QUESTION: With `lean/BridgeInstShadow.lean` landed in the sister
commits 4e7aef7b/4e79603a, does its concrete `QbBridge` admit
the OCode-grade checker instantiation queued in loop
fintable_03 (78747a13), via the generic corollary
`tmConstructivePoly_of_falseSet`?
Effect terms: if the false set is the finite explicit list
`{(0, 1), (3, 6)}`, the concrete Qb becomes a
`TMConstructivePoly` carrier slot at the explicit `tablePoly`
bound with no new construction and no import of the sister
file. If the Qb form differed, the agreement lemma would have
to match that form exactly; the exact def is read first below.

DOMAIN CENSUS (per object, never averaged):
- D1 concrete Qb: actor `QbBridge` in `BridgeInstShadow.lean`
  section 4, read this loop verbatim (sister-live landed file,
  read-only, not imported, not edited):
  `fun c => !(c = (0, 1) || c = (3, 6))`, false exactly at
  `(0, 1)` (cheap violator, the candidate's `f`) and `(3, 6)`
  (consumed-beta gap point). False set finite and syntactic, in
  boolean-negation form (not ite form). Currency agreement at
  EVERY cost; anchor `qBBridgeReplay_agree` (kernel simp case
  split on the two points, replayed verbatim as
  `qBBridgeReplay` with attribution in the Lean section).
- D2 carrier slot: actor `slotBridgeQb` here via `falsePairSlot`
  (fintable_02 pattern): Alg Bool, toy costs `(0, 0)` and
  `(2, 0)` (both true points outside the false set), Qb the
  replay verbatim, `f = (0, 1)`, all SlotData fields kernel
  checked. Explicitly NOT the sister `bridgeOracleSlot` object
  (Alg `Circ × Nat`, cost `costEmpty` from frozen-empty
  `bridgeBeta`): circuit cost machinery, `universalBridge`,
  `boundedViolatorsBridge`, break fields, and
  `algCostBridge_bool` are the sister rooms'
  (bridgecandidate_01, bridgeinst_01/02), not imported or
  reproved here. Checker for a concrete Qb is not candidate
  completeness (the fintable_02 N3 boundary).
- D3 instantiation theorem: actors `tmConstructivePoly_
  slotBridgeQb` and general form `tmConstructivePoly_of_
  qBBridge`; currency the fintable_03 corollary
  `tmConstructivePoly_of_falseSet` at
  `F = bridgeFalseTable = [(0, 1), (3, 6)]`, checker
  `rejTableCode F`; anchor agreement D1. Grade: OCode
  (`TMConstructivePoly`, SlotIIAtom S25), which is this file's
  grade; the sister room's named TM-grounding gap
  (`GAP_CIRCUIT_TM_GROUNDING` there) is that room's and is not
  claimed or closed here.
- D4 bound: actor `tablePoly bridgeFalseTable`; currency
  `C = tableMeasure F` by kernel `decide` (no axioms):
  `Nat.pair 0 1 = 1`, `Nat.pair 3 6 = 39`, length 2, so
  `C = 41`. With `s = a + b`: `U = 2 * (s + 43)^2 + s + 51`,
  `M = 4 * U + 4 = 8 * (s + 43)^2 + 4s + 208`, fuel eval
  `= (4 * (M + 2)^2 + 3)^2 + M + 3`, degree 8 in `s` for the
  fixed table; anchor `tablePoly_bridge_eval`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 (the false set bound as the ordinary
term `[(0, 1), (3, 6)]` and the Qb replayed as a bindable term,
accruing its `tablePoly` residual from `C = 41`) with Fig 6 :32
(the fintable_03 generic corollary, itself an improvement of
the fintable_01 reject instrument, applied with no new
instrument at landing time, exactly as queued) and Fig 8 :40-42
(the fintable_03 block was unreachable-at-budget for the named
reason that the prerequisite file was absent; now landed, the
term was already in the closure and is found, so the remedy was
more search over the landed file, not another atom).
TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/BridgeInstShadow.lean` sections 4 and 6 (read this
  loop; landed 4e7aef7b/4e79603a; not edited, not imported):
  exact `QbBridge` def in D1, `bridgeOracleSlot` fields in D2,
  `algCostBridge_bool` and break witnesses credited there.
  Prediction: finite syntactic false set `{(0, 1), (3, 6)}`.
  Corroborated verbatim.
- `lean/FiniteTableCheckerShadow.lean` (read tail this loop;
  appended section only): fintable_03 corollary
  `tmConstructivePoly_of_falseSet` and its named landing form.
  Prediction: one-lemma application after agreement. Corroborated
  kernel below.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- D1/D3 PASS kernel: `tmConstructivePoly_slotBridgeQb :
  TMConstructivePoly slotBridgeQb`, via
  `tmConstructivePoly_of_falseSet` at `F = [(0, 1), (3, 6)]`
  with agreement `qBBridgeReplay_agree` (kernel simp, matching
  the corollary's `∀ c` hypothesis exactly, boolean-negation
  Qb form handled). General form `tmConstructivePoly_of_
  qBBridge` landed alongside.
- D2 PASS with boundary stated: carrier mirrors `QbBridge`
  and `f` only; bridge candidate completeness (universal,
  bounded, breakRel/breakAlg, `algCostBridge_bool`, circuit
  costs) is bridgecandidate_01/bridgeinst_01/02's, not this
  file's; TM grounding gap remains the sister room's named
  gap, not claimed here.
- D4 PASS kernel: `C = 41` by axiom-free `decide`, explicit
  polynomial in D4 (`tablePoly_bridge_eval`).
- No filler claim beyond the checker for this concrete Qb, no
  P=NP or P≠NP claim, no circuit lower bound. Shadow
  verification: standalone
  `lake env lean FiniteTableCheckerShadow.lean` EXIT=0, 0
  sorryAx, no `native_decide` added, no `Lean.ofReduceBool`;
  `tableMeasure_bridge` axiom-free, agreement and carrier on
  `[propext]`, instantiation theorems on the standard trio.
  Design/shadow only.

Closures searched: exact QbBridge def and bridgeOracleSlot
fields (BridgeInstShadow sections 4, 6); fintable_03 corollary
and its named landing form. Not searched this loop: bridge
candidate completeness reproof (sister rooms'), TM grounding
(sister named gap), any filler existence.
