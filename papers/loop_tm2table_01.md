# WATSON loop tm2table_01 - TM2-grade finite table checker (M1/M2 closed)

QUESTION: Can the missing lemmas M1 (uniform TM2 machine `tm_T`
with run characterization) and M2 (halt uniqueness) named in
`papers/loop_fintable_01.md` D6 be proved, so that a slot whose
`Qb` agrees everywhere with a finite table is
`TM2ConstructivePoly` (SlotIIAtom S31 shape)?
Effect terms: if M1 lands, every finite-table property becomes a
TM2-grade concrete-property checker by one bridge theorem, with
no per-table hand proof, matching the OCode grade already landed
by `FiniteTableCheckerShadow`. If a uniform machine blocks on
finite labels (the table must live somewhere), the honest
fallback is a machine finite per fixed table with the table paid
in the state type, and the generality gap named.

DOMAIN CENSUS (per object, never averaged):
- D1 machine: actors `tmTable T` (this loop), `tabBound T`,
  `TabState T = Fin (B+2) x Fin (B+2) x Fin 2 x Fin 2` with
  `B = tabBound T`; currency one TM2 step per input symbol plus
  the final peek/push/halt step; anchor `tmTable_run`
  (exactly `a + b + 2` steps, verdict `0` iff `(a,b) in T`).
- D2 phases: actors `tmTable_phase_a` (count `a` ones capped,
  consume separator, `a + 1` steps), `tmTable_phase_b` (count
  `b` ones capped, final empty peek pushes verdict and halts,
  `b + 1` steps); currency capped counts `tabCap`, saturated
  sentinel `B + 1`; anchor the two phase theorems, induction
  on the unary count in the S20/S23/S24 pattern.
- D3 halt uniqueness: actors generic `tm2Run_halt_unique`
  (SlotIIAtom S32, checked this loop: already generic over any
  machine with step-irreducible halted configurations, so no
  new generic lemma was needed), `tmTable_step_none_of_halted`
  (per-table irreducibility, same proof shape as
  `eqChkTM2_step_none_of_halted`); currency determinism plus
  irreducibility; anchor `tmTable_halt_unique`.
- D4 bridge: actors `tm2ConstructivePoly_of_table`, polynomial
  `p = X + 1` in unary length `a + b + 1`; currency run time
  `a + b + 2` independent of the table, state cardinality
  `(B+2)^2 * 4` growing with the table bound `B`; anchor the
  bridge theorem plus the clock-3 exhibit
  `tm2ConstructivePoly_clock3Table`.
- D5 OCode half (not reproved): actors `tableCode`,
  `evaln_tableCode_poly` in `FiniteTableCheckerShadow`;
  currency polynomial fuel; anchor credited in
  `loop_fintable_01.md`. That file is not a lake library, so
  this loop replays only the representation (`List Cost`) and
  does not import it; the TM2 bridge below needs no OCode.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 (the table as a bindable ordinary
term, a `List Cost`, with the machine bound to it by a finite
state type) with Fig 6 :32 (the S23/S24 eq/le counter instruments
improved into one capped-count table machine) and Fig 8 :40-42
(M1/M2 were unreachable-at-this-budget named gaps, not
underivable; the remedy was more search inside the existing
phase-induction closure, plus checking that S32 halt uniqueness
was already generic in D3).
TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SlotIIAtom.lean` S20 (checkerTM2 phases), S23
  (eqChkTM2), S24 (leChkTM2), S31 (TM2ConstructivePoly shape
  and exhibits), S32 (TM2SimByOCode, tm2Run_halt_unique scope),
  S34 (step_none lemmas, of_tm2_of_sim' shape), all read this
  loop at HEAD 763451ee. Prediction: the S32 halt-uniqueness
  lemma is already generic and applies to any new machine once
  halted configurations are shown step-irreducible.
  Corroborated: `tmTable_halt_unique` is a direct application,
  no new generic proof needed.
- `lean/FiniteTableCheckerShadow.lean` (full read this loop):
  table representation `List Cost`, `tableCode` fold, and the
  header statement of M1/M2. Prediction: the representation
  replays verbatim at TM2 grade with input the S31 unary
  encoding. Corroborated by `tmTable_run` and the bridge.
  The OCode codes themselves are not copied; they are not
  needed for the S31 predicate.
- `papers/loop_fintable_01.md` (full read this loop): D6 names
  M1/M2 exactly and records `evaln_tableCode_poly` as the
  OCode half. Prediction: closing M1/M2 at the stated shape
  is sufficient for the TM2ConstructivePoly bridge.
  Corroborated.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped, per domain):
- D1/D2 PASS kernel (M1): `tmTable T` defined for every
  `List Cost` table `T`; `tmTable_run` proves the machine
  reaches `haltList [0]` iff `(a,b) in T` (else `[1]`) from
  `initList (1^a 0 1^b)` in exactly `a + b + 2` steps.
  Uniformity, stated exactly: one construction uniform in `T`
  by the table bound; the machine is finite PER FIXED TABLE,
  with the table stored in the finite state type
  (`TabState T`, cardinality `(B+2)^2 * 4` for
  `B = tabBound T`). No single finite-label machine for all
  tables at once is claimed, and none is needed by the S31
  predicate, whose machine exists per slot property.
- D3 PASS kernel (M2): `tmTable_halt_unique` via the generic
  S32 `tm2Run_halt_unique`: any halted configuration reachable
  from the initial configuration is reached in exactly
  `a + b + 2` steps and equals the M1 halt configuration.
- D4 PASS kernel (bridge): `tm2ConstructivePoly_of_table`:
  agreement at EVERY cost (`forall c, S.Qb c = true iff
  c in T`) implies `TM2ConstructivePoly S` at `p = X + 1`.
  Bound achieved: steps `a + b + 2` in input size `a + b + 1`,
  independent of table size; the table is paid in state
  cardinality, not in time. Clock-3 exhibit landed as data
  reuse only (completeness credited to sister a39eea76 in
  loop_fintable_01, not reproved here).
- Fallback not triggered: encoding table entries did not block
  (no bits/actions bound `B` restriction was needed; counts
  are capped Naturals in `Fin (B+2)`, general for all tables).
  Reject-table TM2 variant not constructed (accept form only,
  as tasked).
- No filler claim (table exhibits are concrete-property
  checkers like zeroPair), no P=NP or P!=NP claim, no circuit
  lower bound. Shadow: `lake build SlotIIAtom` then
  `lake env lean TM2TableShadow.lean` EXIT=0, 0 sorryAx, no
  native_decide; every theorem prints the standard trio
  `[propext, Classical.choice, Quot.sound]` or a subtrio.
  Design/shadow only.

Closures searched: SlotIIAtom S20/S23/S24 phase patterns
(reused), S31 predicate shape (matched exactly), S32 generic
halt uniqueness (applied, not reproved).
Not searched this loop: TM2SimByOCode instance for `tmTable`
(not needed for the S31 bridge; the OCode half remains the
credited `evaln_tableCode_poly`), reject-table TM2 machine,
behaviour on malformed unary inputs, any filler existence.
Remaining: none of M1/M2; open follow-ups are the reject form
and a `TM2SimByOCode tmTable` instance if a future room wants
the TM2-to-OCode translation for tables.
