# WATSON loop tm2table_04 - TASK 3 preparatory: queued interface, bridge file absent

QUESTION: Has `lean/BridgeInstShadow.lean` landed with a
concrete Qb for TM2-grade instantiation (TASK 3, TM2 half),
and if so does that Qb have a finite false set so
`tm2ConstructivePoly_of_rejectTable` instantiates it?
Effect terms: if the file is present with a finite-false-set
Qb, this loop instantiates its carrier slot at `p = X + 1`.
If absent, this loop is preparatory only: it lands the
generic finite-false-set corollary in the exact hypothesis
shape the future instantiation will consume, and reports
queued-blocked with no concrete claim.

DOMAIN CENSUS (per object, never averaged):
- D1 presence check: actor `lean/BridgeInstShadow.lean`;
  currency existence at HEAD read this loop (path test plus
  glob over the repo); anchor: absent. Sister untracked
  files `BridgeSpectraShadow.lean` and
  `BridgeTransferShadow.lean` exist in the working tree but
  are not the named instantiation file (the latter is
  conditional transfer machinery on a checker field, read
  by header grep only, no Qb instantiated from it here).
- D2 queued interface: actor
  `tm2ConstructivePoly_of_finiteFalseSet` (this loop),
  a restatement of `tm2ConstructivePoly_of_rejectTable`
  (loop_tm2table_02) in finite-false-set hypothesis form
  `forall c, S.Qb c = true iff c not in F`; currency bound
  inherited unchanged: `p = X + 1`, steps `a + b + 2` on
  unary length `a + b + 1` from `tmTable_run`.
- D3 future instantiation shape (not landed): actor a
  concrete SlotData carrier mirroring the bridge Qb
  (falsePairSlot style as in loop_tm2table_02/03 and
  fintable_01/02); currency its agreement proof; anchor:
  none yet, QUEUED-BLOCKED on D1.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 (the sought instantiation shape
bound now as an ordinary named corollary term, ready to
accrue the concrete agreement residual when the bridge file
lands) with Fig 8 :40-42 (absence of the named file is a
budget/scheduling fact, not underivability: the closure
already contains every ingredient except the concrete Qb)
and Fig 6 :32 (no new instrument built; the reject
instrument of loop_tm2table_02 is improved only in its
hypothesis packaging). TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Working tree at current HEAD (path test, glob, git status
  this loop): `lean/BridgeInstShadow.lean` absent; sister
  untracked `BridgeSpectraShadow.lean`,
  `BridgeTransferShadow.lean` present. Prediction from the
  queued task statement: instantiation may be blocked on
  landing order. Corroborated for the named file; the two
  untracked sister files were not treated as substitutes.
- `lean/TM2TableShadow.lean` reject bridge and run theorem
  (own file, loop_tm2table_01/02): hypothesis shape and
  bound `X + 1` / `a + b + 2` steps verified by reading the
  landed theorems. Prediction: a one-line corollary in
  finite-false-set form compiles with no new proof burden.
  Corroborated (EXIT=0 below).
- `lean/BridgeTransferShadow.lean` header grep only (sister
  untracked): conditional TM2-to-OCode transfer on a checker
  field, no concrete bridge Qb read. Not opened further;
  nothing imported or edited there.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- D1 FAIL-TO-FIND (queued-blocked): `BridgeInstShadow.lean`
  absent at read time. No concrete Qb was read, so no
  concrete instantiation is claimed and no agreement gap
  can yet be named (finite vs rule-based is undecided until
  the file lands).
- D2 PASS kernel, preparatory only:
  `tm2ConstructivePoly_of_finiteFalseSet` proved from
  `tm2ConstructivePoly_of_rejectTable`, standard trio
  axioms, at inherited bound `p = X + 1`, steps `a + b + 2`.
  It instantiates no concrete Qb by itself.
- D3 QUEUED: on landing of BridgeInstShadow, read its Qb;
  if finite false set, instantiate carrier + agreement via
  D2 (checker for the Qb function, completeness boundary as
  in loop_tm2table_02/03); if rule-based or infinite false
  set, name the exact agreement gap instead.
- No filler claim, no P=NP or P!=NP claim, no circuit lower
  bound. Shadow: `lake build SlotIIAtom` EXIT=0, then
  `lake env lean TM2TableShadow.lean` EXIT=0, 0 sorryAx, no
  native_decide, no `Lean.ofReduceBool`. Design/shadow only.

Remaining: TASK 3 concrete instantiation, blocked solely on
`lean/BridgeInstShadow.lean` landing in-tree.
