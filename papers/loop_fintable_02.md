# WATSON loop fintable_02 - OCode-grade checker instantiation for the invention candidates N2/N3/N4

QUESTION: Do the complete invention candidates N2 (natural
clock), N3 (size clock) and N4 (consumed clock) in the sister
file `lean/CandidateAttainShadow.lean` admit OCode-grade finite
table checkers at `TMConstructivePoly` (SlotIIAtom S25, via S29),
by replaying each candidate's exact `Qb` and applying the uniform
reject-table bridge `tmConstructivePoly_of_rejectTable` from
loop fintable_01?
Effect terms: if a candidate Qb is syntactic with a finite false
set, its checker instantiates with no per-candidate hand proof,
at the explicit degree-8 `tablePoly` bound with `C` computed from
the false-set table. If a false set were not finite or not
syntactic, the instantiation would stop at that candidate and
report the exact Qb form plus the agreement lemma needed. A
candidate whose completeness chain carries a native axiom must
still yield a native-free checker theorem here, because the
checker depends only on the Qb function, never on candidate
completeness: that dependency boundary is stated per candidate.

DOMAIN CENSUS (per object, never averaged):
- D1 candidate N2 (natural clock): actor `qBFin` there, read this
  loop verbatim: `fun c => if c = (1, 0) ∨ c = (3, 2) then false
  else true`, used as `Qb` in `candidateN2 : NatClockBarrier17`
  with `f = (1, 0)`. False set `{(1, 0), (3, 2)}`, finite and
  syntactic. Currency agreement at EVERY cost; anchor
  `qBFinReplay_agree` (kernel simp case split), table
  `n2FalseTable = [(1, 0), (3, 2)]`.
- D2 candidate N4 (consumed clock): actor `qBCons` there, read
  this loop verbatim: `fun c => if c = (0, 1) ∨ c = (4, 16) then
  false else true`, used as `Qb` in `candidateN4 :
  ConsumedBarrier18` with `f = (0, 1)`. False set
  `{(0, 1), (4, 16)}`, finite and syntactic. Currency agreement
  at EVERY cost; anchor `qBConsReplay_agree` (kernel simp case
  split), table `n4FalseTable = [(0, 1), (4, 16)]`.
- D3 candidate N3 (size clock): actor `sizeQb` there, read this
  loop verbatim: `fun c => if c = (0, 1) ∨ c = (4, 4) then false
  else true`, used as `Qb` in `candidateN3 : SchemaBarrier` with
  `f = (0, 1)`. False set `{(0, 1), (4, 4)}`, finite and
  syntactic. Currency agreement at EVERY cost; anchor
  `sizeQbReplay_agree` (kernel simp case split), table
  `n3FalseTable = [(0, 1), (4, 4)]`. Dependency boundary: the
  `candidateN3` object as a barrier in the sister file rests on
  `size4_all_ok` there, proved by `native_decide`
  (`Lean.ofReduceBool`). That chain is not imported, not
  reproved, and not needed: the checker theorem below depends
  only on the replayed syntactic Qb function.
- D4 carrier slots: actor `falsePairSlot` here, a minimal honest
  `SlotData` wrapping a replayed Qb. `TMConstructivePoly` (S25)
  quantifies over `Qb` only, but a `SlotData` requires all fields,
  so they are filled at the minimum and stated exactly: `Alg`
  Bool, toy two-point `cost` (`(0, 0)` and `(2, 0)`, both true
  points outside every false set above), `Qb` the replay verbatim,
  `f` each candidate's own `f`, `universalProof` over the toy
  cost only, plus `hf_notQ`, `hf_cheap`, `hf_nonzero`,
  `two_algs`, `cost_nonconstant` kernel checked. NOT carried over
  from the candidates: clock functions, oracle and algebraic cost
  machinery, breakRel/breakAlg, boundedViolators, and every
  completeness fact. The replay precedent is the sister TM2 room
  (`TM2TableShadow.lean`, read this loop, not edited, not
  imported): same `falsePairSlot` pattern, TM2 grade there,
  OCode grade here.
- D5 instantiated bounds: actor `tablePoly T` (loop fintable_01),
  currency `C = tableMeasure T = tableMaxEnc T + T.length`,
  `s = a + b`, `U = 2 * (s + C + 2)^2 + s + C + 10`,
  `M = 4 * U + 4`, fuel eval `= (4 * (M + 2)^2 + 3)^2 + M + 3`,
  degree 8 in `s` for the fixed table. Anchors `tableMeasure_n2`,
  `tableMeasure_n3`, `tableMeasure_n4` (kernel `decide`, no
  axioms) and `tablePoly_n2_eval`, `tablePoly_n3_eval`,
  `tablePoly_n4_eval`:
  - N2: `C = 16` (`Nat.pair 1 0 = 2`, `Nat.pair 3 2 = 14`, length
    2); `U = 2 * (s + 18)^2 + s + 26`, `M = 8 * (s + 18)^2 + 4s +
    108`.
  - N3: `C = 26` (`Nat.pair 0 1 = 1`, `Nat.pair 4 4 = 24`, length
    2); `U = 2 * (s + 28)^2 + s + 36`, `M = 8 * (s + 28)^2 + 4s +
    148`.
  - N4: `C = 262` (`Nat.pair 0 1 = 1`, `Nat.pair 4 16 = 260`,
    length 2); `U = 2 * (s + 264)^2 + s + 272`,
    `M = 8 * (s + 264)^2 + 4s + 1092`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 (each false set written down as an
ordinary term, a List, and bound as a table) with Fig 6 :32 (the
zeroPair/eq/le checker instruments of loop fintable_01 improved
into the uniform reject fold, now applied to three more Qb
functions with no new instrument) and Fig 8 :40-42 (the TM2-grade
instantiation of the same candidates is unreachable-at-this-
budget here by design, a named grade boundary already closed by
the sister TM2 room, not underivable-in-principle; candidate
completeness is likewise a separate named chain, the sister
item1 room's, not this checker's). TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/FiniteTableCheckerShadow.lean` (read in full this loop;
  appended section only): `tableCode`/`rejTableCode`,
  `tmConstructivePoly_of_acceptTable`/`of_rejectTable` under
  everywhere agreement, `fuelBoundNat`/`tableU`/`tablePoly`
  degree-8 bound. Prediction: any Qb with a finite syntactic
  false set instantiates by the reject bridge with kernel
  agreement. Corroborated below.
- `lean/SlotIIAtom.lean` S25 and S29 (read this loop): the
  `TMConstructivePoly` definition (quantifies over `Qb`, `chk`,
  and the polynomial, at every cost) and
  `TMConstructivePoly.of_code_poly`. Prediction: only the Qb
  agreement hypothesis is owed by an instantiation. Corroborated.
- `lean/CandidateAttainShadow.lean` item1_17/item1_18 sections
  (read this loop at the N2/N3/N4 definitions; sister-live, not
  edited, not imported): the three exact Qb definitions and
  false sets in D1 to D3 above, and `candidateN3`'s reliance on
  the sister `native_decide` fact. Prediction: all three Qb are
  finite false-set syntactic. Corroborated verbatim.
- `lean/TM2TableShadow.lean` candidate section (read this loop;
  sister-live, not edited, not imported): the `falsePairSlot`
  replay-carrier precedent and its N3 dependency-boundary note
  at TM2 grade. Prediction: the same carrier discipline works at
  OCode grade with native-free agreement. Corroborated below.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped, per candidate):
- N2 PASS kernel: `tmConstructivePoly_slotN2Qb :
  TMConstructivePoly slotN2Qb` via `rejTableCode n2FalseTable`
  at fuel `tablePoly n2FalseTable`, `C = 16`, explicit bound in
  D5; general form `tmConstructivePoly_of_qBFin`. SlotData note:
  carrier mirrors `candidateN2`'s Qb and `f = (1, 0)` only; the
  candidate's natural-clock oracle/algebraic machinery and its
  completeness fields are the sister item1 room's, not imported
  or reproved here.
- N4 PASS kernel: `tmConstructivePoly_slotN4Qb :
  TMConstructivePoly slotN4Qb` via `rejTableCode n4FalseTable`
  at fuel `tablePoly n4FalseTable`, `C = 262`, explicit bound in
  D5; general form `tmConstructivePoly_of_qBCons`. SlotData note:
  carrier mirrors `candidateN4`'s Qb and `f = (0, 1)` only; the
  consumed-clock evaluator machinery and completeness are the
  sister room's, not imported or reproved here.
- N3 PASS kernel as syntactic-Qb checker ONLY:
  `tmConstructivePoly_slotN3Qb : TMConstructivePoly slotN3Qb`
  via `rejTableCode n3FalseTable` at fuel `tablePoly
  n3FalseTable`, `C = 26`, explicit bound in D5; general form
  `tmConstructivePoly_of_sizeQb`. Axiom status: `#print axioms
  tmConstructivePoly_slotN3Qb` shows `[propext,
  Classical.choice, Quot.sound]`, NO `Lean.ofReduceBool`, even
  though `candidateN3`'s completeness chain in the sister file
  carries that axiom. Dependency boundary, explicit: checker for
  a concrete Qb is not candidate completeness; nothing here
  asserts candidateN3's clock, cost, or barrier fields, and the
  sister native fact is neither imported nor reproved.
- No filler claim (checkers for concrete Qb functions only;
  candidate completeness is the sister item1 room's, not this
  file's), no P=NP or P≠NP claim, no circuit lower bound.
  Shadow verification: `lake build SlotIIAtom` EXIT=0 (olean
  currency; SlotIIAtom clean at HEAD), then standalone
  `lake env lean FiniteTableCheckerShadow.lean` EXIT=0, 0
  sorryAx, no `Lean.ofReduceBool` and no `native_decide` in the
  file; measure theorems depend on no axioms, agreement and
  carrier theorems on `[propext]` or a subtrio, instantiation
  theorems on the standard trio. Sister files live mid-edit in
  the tree during this loop were neither edited nor imported.
  Design/shadow only.

Closures searched: the three exact Qb definitions in
CandidateAttainShadow (item1_17, item1_18); the S25/S29 checker
interface in SlotIIAtom; loop fintable_01 uniform bridges; the
sister TM2 replay precedent. Not searched this loop: candidate
completeness reproofs (sister item1 room's, native chain for N3
included), TM2-grade instantiation (sister TM2 room's, landed
there), any filler existence.
