# WATSON loop tm2table_03 - N3 upgraded to object-level TM2 instantiation (PATH B 4a)

QUESTION: With the item1 room's removal of candidateN3's
native dependency (commit 8e973983: `size4_all_ok` now kernel
`decide +kernel`, `candidateN3` standard trio), can the N3
status in loop_tm2table_02 be upgraded from CONDITIONAL
(syntactic-Qb checker only) to an object-level TM2
instantiation, and what exactly does object-level mean here
given this file imports `SlotIIAtom` only?
Effect terms: if the upgrade lands, all three candidates
N2/N3/N4 have TM2-grade checkers at the same bound with no
remaining conditional candidate. The upgrade must not smuggle
in the sister candidate structure: the statement is at the
SlotData mirroring candidateN3's Qb and f, with candidate
completeness cited by theorem name and commit.

SUPERSESSION: this record supersedes the N3 CONDITIONAL note
in `papers/loop_tm2table_02.md` (8d4cedec). That record is
immutable history and is not edited; its D4 verdict was
correct at its HEAD (candidateN3 then rested on a
`native_decide` fact). The stale conditional comments in
`lean/TM2TableShadow.lean` are removed/upgraded in this loop.

DOMAIN CENSUS (per object, never averaged):
- D1 in-tree verification: actors `sizeQb` and `candidateN3`
  in CandidateAttainShadow (read-only, this loop):
  `sizeQb = fun c => if c = (0,1) or c = (4,4) then false
  else true`; `candidateN3.Qb := sizeQb`, `candidateN3.f :=
  (0,1)`, fields `universal := sizeEvasionBase.universal`,
  `boundedViolators := sizeEvasionBarrier.boundedViolators`;
  currency verbatim match against `sizeQbReplay` and
  `slotN3Qb` in TM2TableShadow.
- D2 dependency upgrade: actors `size4_all_ok` (now
  `decide +kernel` at maxRecDepth 100000, prints `[propext]`
  only), `size4_empty_ne` (standard trio), `candidateN3`
  (standard trio `[propext, Classical.choice, Quot.sound]`);
  currency axiom surface before/after; anchor item1_20
  record (`loop_slotii_subgaps_watson_item1_20.md`) and
  commit 8e973983 diff read this loop.
- D3 remaining sister native: actors `size3_F8_oracle_all`,
  `size3_F9_oracle_all` (native_decide retained there);
  currency off-chain check: they feed no candidate instance
  (item1_20 D4), hence not in the N3 checker chain.
- D4 object-level statement: actors
  `tm2ConstructivePoly_candidateN3` (this loop),
  `tm2ConstructivePoly_slotN3Qb`, `slotN3Qb` (carrier
  mirroring Qb and f = (0,1)), false set `[(0,1),(4,4)]`;
  currency steps `a + b + 2`, polynomial `X + 1` in unary
  length `a + b + 1` (from `tmTable_run` via the reject
  bridge, loop_tm2table_02 D1).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 8 :40-42 (the N3 blocker was
unreachable-at-axiom-budget, a named native dependency in
the closure, and the item1 room's kernel search removed it;
the TM2 checker term itself was already in the closure)
with Fig 6 :32 (the sister size4 instrument improved from
compiled evaluation to kernel evaluation, then reused here
by citation) and Fig 5 :65-66 (the upgrade recorded as an
ordinary named theorem `tm2ConstructivePoly_candidateN3`
bound to the replayed Qb term, refusable by the axiom audit
below). TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/CandidateAttainShadow.lean` at current in-tree HEAD
  (read-only): `sizeQb` definition, `candidateN3` fields
  listed in D1, `#print axioms candidateN3` line present.
  Prediction: Qb, false set, and f match this file's replay
  and carrier exactly. Corroborated verbatim (D1).
- `papers/loop_slotii_subgaps_watson_item1_20.md` (full read
  this loop) and commit 8e973983 diff on
  CandidateAttainShadow (read this loop): `size4_all_ok` by
  `decide +kernel`; before candidateN3 carried
  `size4_all_ok._native.native_decide.ax_1_1`, after it
  prints the standard trio; remaining native theorems are
  the two size3 oracle-mask tables, feeding no candidate.
  Prediction: the conditional blocker of loop_tm2table_02
  D4 is gone. Corroborated.
- `lean/TM2TableShadow.lean` N3 section (own file): stale
  conditional comments at `slotN3Qb` and
  `tm2ConstructivePoly_slotN3Qb` docblocks. Prediction:
  comment-only upgrade plus one alias theorem, no proof
  change needed, since the checker never depended on the
  native fact. Corroborated: EXIT=0 below with only
  docblock edits and the alias.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- D1 PASS: in-tree `candidateN3` Qb/false-set/f match
  `sizeQbReplay`/`slotN3Qb` verbatim (`Qb := sizeQb`,
  `f := (0,1)`, false set {(0,1),(4,4)}).
- D2 PASS: candidateN3 completeness chain is native-free at
  current HEAD: `size4_all_ok` kernel `[propext]`,
  `candidateN3` standard trio (item1_20, 8e973983, cited by
  name; the two remaining sister native oracle-mask theorems
  are off-chain and feed no candidate).
- D4 PASS, upgraded: `tm2ConstructivePoly_candidateN3 :
  TM2ConstructivePoly slotN3Qb` at `p = X + 1`, steps
  `a + b + 2` on unary length `a + b + 1`. Scope stated
  exactly: object-level means instantiated at the SlotData
  mirroring candidateN3's Qb and f; the SchemaBarrier object
  itself is not imported (standalone file imports SlotIIAtom
  only) and its clock/cost/barrier fields are cited, not
  reproved. No conditionality remains at this stated level.
  This supersedes loop_tm2table_02 D4 (immutable history).
- Axiom audit this loop: `lake build SlotIIAtom` EXIT=0,
  then `lake env lean TM2TableShadow.lean` EXIT=0, 0
  sorryAx, no `Lean.ofReduceBool` in file or chain;
  `sizeQbReplay_agree` and `slotN3Qb` print `[propext]`,
  `tm2ConstructivePoly_slotN3Qb` and
  `tm2ConstructivePoly_candidateN3` print the standard trio
  `[propext, Classical.choice, Quot.sound]`.
- No filler claim beyond candidateN3's own variant status
  (carrier checkers are concrete-Qb checkers; candidate
  completeness is the sister item1 room's result, cited),
  no P=NP or P!=NP claim, no circuit lower bound.
  Design/shadow only.

Closures searched: candidateN3/sizeQb field match (verbatim),
item1_20 axiom delta (before/after prints), off-chain status
of the two remaining sister native theorems.
Not searched this loop: importing candidateN3 (deliberately
not done; standalone discipline), kernel reproof of size4
completeness (sister item1_20 result, cited), any filler
existence.
Remaining: none for PATH B 4a. All three candidates N2/N3/N4
now have TM2-grade Qb checkers at `p = X + 1` with native-free
chains at the stated carrier level.
