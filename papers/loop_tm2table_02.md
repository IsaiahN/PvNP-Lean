# WATSON loop tm2table_02 - TM2 instantiations for candidates N2 and N4 (N3 syntactic only)

QUESTION: Can the TM2 table bridge of loop_tm2table_01
(022e22a3) be instantiated PATH B style for the invention
candidates N2 (natural clock, false set {(1,0),(3,2)}) and N4
(consumed clock, false set {(0,1),(4,16)}), and what is the
honest status for N3 (size clock, false set {(0,1),(4,4)})?
Effect terms: if the instantiations land, the candidate Qb
functions are TM2ConstructivePoly at the same explicit bound
`p = X + 1` as the general table bridge, with no per-candidate
machine proofs. If a bridge hypothesis mismatch blocks (the
loop_tm2table_01 bridge is accept-form, `Qb = true iff c in T`,
while candidate true sets are cofinite), the reject form must
be derived kernel-side and the derivation stated, not assumed.

DOMAIN CENSUS (per object, never averaged):
- D1 reject bridge: actors `tm2ConstructivePoly_of_rejectTable`
  (this loop), `tmTable_run` (loop_tm2table_01); currency
  flipped verdict symbols `z = 1`, `o = 0` on the SAME machine
  `tmTable F`; anchor steps `a + b + 2` on unary length
  `a + b + 1`, polynomial `X + 1`.
- D2 N2: actors replayed `qBFinReplay` (verbatim `qBFin` in
  CandidateAttainShadow, item1_17 there; candidateN2.Qb),
  `slotN2Qb` (SlotData carrier via `falsePairSlot`, f = (1,0)),
  false set `[(1,0),(3,2)]`; currency agreement
  `qBFinReplay_agree`; anchor
  `tm2ConstructivePoly_slotN2Qb` and general form
  `tm2ConstructivePoly_of_qBFin`.
- D3 N4: actors replayed `qBConsReplay` (verbatim `qBCons`,
  item1_18 there; candidateN4.Qb), `slotN4Qb` (f = (0,1)),
  false set `[(0,1),(4,16)]`; currency agreement
  `qBConsReplay_agree`; anchor
  `tm2ConstructivePoly_slotN4Qb` and general form
  `tm2ConstructivePoly_of_qBCons`.
- D4 N3: actors replayed `sizeQbReplay` (verbatim `sizeQb`,
  item1_08 there; candidateN3.Qb), `slotN3Qb` (f = (0,1)),
  false set `[(0,1),(4,4)]`; currency syntactic agreement
  `sizeQbReplay_agree` (finite case split, kernel simp only);
  anchor `tm2ConstructivePoly_slotN3Qb` as a Qb-function
  checker ONLY, explicitly not a candidateN3 instantiation.
- D5 carrier slots: actor `falsePairSlot` (Alg Bool, costs
  (0,0) and (2,0), both outside all three false sets); the
  carrier is a SlotData mirroring the candidate Qb function,
  NOT the candidate object (`NatClockBarrier17` /
  `ConsumedBarrier18` / `SchemaBarrier` in the sister file,
  not imported).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 6 :32 (the accept table instrument improved
by a verdict-symbol flip into the reject instrument, no new
machine built) with Fig 5 :65-66 (each candidate Qb function
bound as an ordinary replayed term with its carrier slot
accruing the SlotData fields) and Fig 8 :40-42 (N3 candidate
instantiation is not underivable and not merely
unreachable-at-budget: it is blocked here by an axiom-hygiene
choice, named in D4, while the Qb-function checker term was
already in the closure and is proved).
TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/CandidateAttainShadow.lean` (read-only, sections read
  this loop): `qBFin`/`candidateN2` (item1_17), `sizeQb` and
  `size4_all_ok` proof note (item1_08), native spectrum checks
  (item1_13), `candidateN3` (item1_18, fields reusing
  `sizeEvasionBase`/`sizeEvasionBarrier`), `qBCons`/
  `candidateN4` (item1_18). Prediction: all three Qbs are
  syntactic finite-false-set functions, so one reject-form
  bridge instantiates all three at function level, while
  candidateN3 the object carries a native axiom through its
  reused completeness fields. Corroborated: replays agree by
  finite case split, and `#print axioms` for the N3 checker
  below is the standard trio with no `Lean.ofReduceBool`.
- `lean/TM2TableShadow.lean` (own file, loop_tm2table_01):
  accept bridge hypothesis is exactly
  `forall c, S.Qb c = true iff c in T`; `tmTable_run` verdict
  is `0` iff membership. Prediction: flipping S31 verdict
  symbols to `z = 1`, `o = 0` converts the accept machine into
  the reject checker with no new run proof. Corroborated by
  `tm2ConstructivePoly_of_rejectTable`.
- `papers/loop_fintable_02.md` and the sister additions to
  `lean/FiniteTableCheckerShadow.lean`: checked twice this
  loop; absent at first read, landed (sister-staged) during
  this loop's verification, then read in full. Coordination
  confirmed after the fact: same `falsePairSlot` carrier
  discipline (Alg Bool, toy costs (0,0) and (2,0), candidate
  `f` values), same replayed Qb functions and false sets,
  same N3 dependency boundary, OCode grade there and TM2
  grade here; that record credits this file's TM2 candidate
  section as its replay-carrier precedent. Neither sister
  file was edited by this loop.
- `lean/SlotIIAtom.lean` S31 predicate shape (read via own
  file exhibits): verdict symbols `z != o` are existential,
  so the flip is inside the predicate, not a new predicate.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped, per domain):
- D1 PASS kernel: reject bridge proved from `tmTable_run` by
  flipped verdict convention only (`z = 1`, `o = 0`), same
  machine `tmTable F`, same bound `p = X + 1`, steps
  `a + b + 2` on unary input length `a + b + 1`.
- D2 PASS kernel at Qb-function grade: `slotN2Qb` is
  `TM2ConstructivePoly` (false set {(1,0),(3,2)}, natural
  clock candidate's Qb), and generally any slot agreeing
  with nonmembership in `[(1,0),(3,2)]` is. This checks
  candidateN2's Qb function; it does not reprove or import
  candidateN2's barrier fields.
- D3 PASS kernel at Qb-function grade: `slotN4Qb` is
  `TM2ConstructivePoly` (false set {(0,1),(4,16)}, consumed
  clock candidate's Qb), and generally any slot agreeing
  with nonmembership in `[(0,1),(4,16)]` is. Same scope note
  as D2 for candidateN4's own fields.
- D4 PASS as syntactic checker, FAIL-as-candidate-instantiation
  by stated choice: `slotN3Qb` (replayed `sizeQb`) is
  `TM2ConstructivePoly` axiom-clean (agreement lemmas print
  `[propext]` only; checker prints the standard trio, no
  `sorryAx`, no `Lean.ofReduceBool`). Instantiation of the
  candidateN3 OBJECT is nevertheless conditional and was NOT
  done: candidateN3 is a SchemaBarrier in the sister file
  whose universal/boundedViolators fields reuse
  sizeEvasionBase/sizeEvasionBarrier, resting on
  `size4_all_ok` proved by `native_decide` there (its own
  proof note discloses the `Lean.ofReduceBool` axiom);
  importing it would contaminate this file. Checker for a
  Qb function is not candidate completeness.
- No filler claim (candidate Qb checkers are concrete-property
  checkers; carrier slots are not claimed to be the candidate
  objects), no P=NP or P!=NP claim, no circuit lower bound.
  Shadow: `lake build SlotIIAtom` then
  `lake env lean TM2TableShadow.lean` EXIT=0, 0 sorryAx, no
  native_decide in this file; `falsePairSlot` prints no axioms
  at all. Design/shadow only.

Closures searched: S31 verdict-symbol freedom (flip), SlotData
carrier construction with Bool Alg (two true costs), finite
case-split agreement for each replayed false set.
Not searched this loop: sister OCode instantiations beyond
coordination read of loop_fintable_02 (landed during this
loop, shapes matched), candidate-object
imports (deliberately avoided, native hygiene for N3 and
sister-live file for all), TM2SimByOCode instances for
candidates.
Remaining: none for PATH B at Qb-function grade. Open
follow-ups, named not claimed: coordination with the sister
OCode instantiation shapes when loop_fintable_02 lands, and
any candidate-object-level TM2 statement for N3 would need a
kernel reproof of the size-4 completeness field in a file
that may import it.
