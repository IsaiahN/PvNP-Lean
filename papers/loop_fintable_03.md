# WATSON loop fintable_03 - queued TASK 3 prep: generic finite false-set corollary (BridgeInstShadow absent)

QUESTION: TASK 3 from the post-bridge list asks for a concrete
checker instantiation once a sister bridge instantiation lands.
At this loop's start, is `lean/BridgeInstShadow.lean` present
in-tree? If present, instantiate its concrete Qb. If absent,
do preparatory work only and stop queued-blocked.
Effect terms: the preparatory generic corollary makes the queued
concrete step a one-lemma application (read Qb, list its false
set, kernel agreement, compute C) with no new construction owed
at landing time. If the corollary were missing, landing time
would reopen the bridge proof shape instead of only reading the
concrete definitions.

DOMAIN CENSUS (per object, never averaged):
- D1 prerequisite check: actor `lean/BridgeInstShadow.lean`,
  tested this loop at start: ABSENT (file test false; not in
  `git ls-files`). Untracked sister files under other names
  exist in the tree mid-edit; they are not the named TASK 3
  prerequisite and were not read or used this loop. Currency:
  presence at HEAD; anchor the named blocker below.
- D2 generic corollary: actors `falseSetQb F` (`fun c => !(c ∈
  F)`), `falseSetQb_agree`, `tmConstructivePoly_of_falseSet`;
  currency agreement `∀ c : Cost, S.Qb c = true ↔ c ∉ F` at
  EVERY cost (kernel form); anchor `tmConstructivePoly_of_
  rejectTable` (loop fintable_01) at fuel `tablePoly F`,
  `C = tableMeasure F`, degree 8 in `s = a + b` for fixed `F`.
- D3 bool spellings: actors `tmConstructivePoly_of_falseSet_
  bool` (agreement as `∀ c, S.Qb c = false ↔ c ∈ F`) and
  `tmConstructivePoly_of_falseSet_neg` (agreement as `∀ c, S.Qb
  c = !(c ∈ F)`); currency kernel conversion between spellings
  only (case split on the Bool value, `simp`); anchor both
  theorems plus `tmConstructivePoly_falseSetQb` for slots whose
  Qb is definitionally `falseSetQb F`.
- D4 queued concrete step (blocked): actors the future
  `BridgeInstShadow` concrete Qb and cost definitions; currency
  false-set finiteness of that Qb, unknown until it lands;
  anchor named remaining work in the Lean section comment:
  read Qb, list finite false set `F` if it has one, carrier via
  `falsePairSlot` (fintable_02 pattern), kernel agreement,
  `C = tableMeasure F` by `decide`, conclude; if rule-based or
  infinite, finite-part instantiation plus exact complement
  hypothesis, else named blocker.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 (the false-set list F and its
canonical Qb bound now as ordinary terms, ready for the concrete
Qb to accrue against) with Fig 6 :32 (the fintable_01 reject
instrument improved into the named generic corollary, no new
construction at landing time) and Fig 8 :40-42 (the concrete
instantiation is unreachable-at-this-budget for the precise
reason that its prerequisite file is absent, a named missing
term, not underivable-in-principle: the exact landing work is
written down in D4). TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/FiniteTableCheckerShadow.lean` (read tail this loop;
  appended section only): fintable_02 instantiations and the
  `tmConstructivePoly_of_rejectTable` bridge. Prediction: a
  generic corollary is a one-line application of that bridge.
  Corroborated kernel below.
- Tree presence test this loop: `BridgeInstShadow.lean` absent;
  `git status` shows untracked sister bridge files under other
  names, mid-edit, not read. Prediction: TASK 3 concrete step
  cannot start. Corroborated by the file test.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- D1 BLOCKER NAMED: `lean/BridgeInstShadow.lean` absent at this
  loop's start. Concrete instantiation QUEUED-BLOCKED on that
  file landing. No concrete Qb was read, invented, or guessed.
- D2/D3 PASS kernel (preparatory): `tmConstructivePoly_of_
  falseSet`, `tmConstructivePoly_of_falseSet_bool`,
  `tmConstructivePoly_of_falseSet_neg`, and
  `tmConstructivePoly_falseSetQb` in
  `lean/FiniteTableCheckerShadow.lean`, proving
  `TMConstructivePoly` for any `SlotData` whose Qb has explicit
  finite false-set list `F` under everywhere agreement, at fuel
  `tablePoly F` with `C = tableMeasure F`.
- No filler claim (generic corollary only; concrete checker
  instantiation still owed), no P=NP or P≠NP claim, no circuit
  lower bound. Shadow verification: standalone
  `lake env lean FiniteTableCheckerShadow.lean` EXIT=0, 0
  sorryAx, no `native_decide` added, no `Lean.ofReduceBool`;
  new theorems print the standard trio `[propext,
  Classical.choice, Quot.sound]`. Design/shadow only.

Closures searched: named prerequisite presence (absent);
fintable_01 bridge shape (one-line corollary). Not searched
this loop: the future concrete Qb form (unknown until
BridgeInstShadow lands), any candidate completeness, any filler
existence.
