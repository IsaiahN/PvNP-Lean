# WATSON loop inputclock_01 - degenerate input-only clocks classified, slot 2 closed

QUESTION: For arbitrary input-only clocks `kappa(p,x) = f(x)`,
`f : Nat -> Nat`, what is the exact attainability criterion, which
`f` satisfy RichPad, and can a fiber separation inside input-only
clocks yield evasion the way code-only separation does?
Effect terms: slot 2 of the minimum covering set
(Clock grouping coverage synthesis: input-generic) was conditional
on this classification. A kernel criterion here closes the slot for
every `f` at once; an evasion here would reopen it with a new
mechanism. The task brief also conjectured a query bound
`queries <= fuel` for `OEvalnQ`; that conjecture is tested first,
since the pump side condition would depend on it.

DOMAIN CENSUS (per object, never averaged):
- D1 pump and guard actors: `pumpCode q'` at a fiber input, the
  top-level fuel guard of `OEvalnQ`, padded pumps
  `padPair (pumpCode q') k`; currency queries attained at empty
  oracle versus fuel; anchors `pump_tmCost_at`,
  `tmCost_guard_ge`, `padPump_tmCost`, `queries_exceed_fuel_example`.
- D2 criterion actors: the fiber `f^{-1}(c)` per clock value `c`,
  sub-clock witnesses `x < c` with `f x = c`; currency whether the
  pump guard `x < fuel` can be met inside the fiber; anchors
  `SubClockWitness`, `fullAttainsIn_iff_subClockWitness`,
  `richPad_clockIn_iff_subClockWitness`.
- D3 grade actors: breaking attainability (only oracle-attained
  counts) versus full attainability (every count) versus RichPad;
  currency hypothesis strength; anchors `AttainableBreakingIn`,
  `FullAttainsIn`, `RichPad`.
- D4 evasion actors: a clock value whose fiber inputs are all
  `>= c` (the input-only analogue of code-clock separation), and
  oracle gadgets at those inputs; currency whether the oracle can
  attain a positive query count the empty oracle cannot; anchors
  `oracle_dead_of_fiber_ge`, `SeparatedIn`, `not_separatedIn_all`,
  `degenerate_id_cost`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_09 and richness_01.
TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/clock_grouping_coverage.md` slot 2 and G4 (read in
  full): input-only decided for witness clocks, degenerate cases
  (e.g. `B(x)=x` guard vacuity) not all classified. Prediction:
  the missing piece is a per-`f` criterion, not a new mechanism.
  Corroborated below.
- `papers/loop_slotii_subgaps_watson_item1_09.md` (read in full):
  witness-input derivation `attainable_of_input_clock_witness`,
  same-input corollary for `x+2`, constant corollary, and the
  paper-only note that `B(x)=x` holds vacuously at breaking grade
  via the guard lemma. Prediction: the degenerate case upgrades
  to kernel at breaking grade, and only there. Corroborated.
- `papers/loop_richness_01.md` (read in full) and
  `lean/RichnessShadow.lean` clock-grade sections (read):
  `RichPad` definition, `attainableBreakingClock_of_richPad`,
  `richPad_of_input_witness`, `richPad_inputPlus2`,
  `richPad_const`. Prediction: for input-only clocks RichPad
  reduces to the witness condition on `f` alone. Corroborated by
  `richPad_clockIn_iff_subClockWitness` here.
- `lean/CandidateAttainShadow.lean` pump, guard, witness and
  padding sections (read): `pump_tmCost_any` at arbitrary input
  `x <= k` with no condition on the query count, `tmCost_guard`,
  `padPair_tmCost`. Prediction: the pump attains every `q'` at
  every sub-guard input, so no `q' <= fuel` side condition exists
  to propagate into the criterion. Corroborated, and the query
  bound the brief conjectured is refuted in kernel below.
- `lean/CodeClockShadow.lean` separation sections (read):
  `Separatedκ`, `attainableBreaking_iff_not_separated`,
  `sizeEvasionBarrier` pattern. Prediction: the input-only
  analogue of separation must be checked against the oracle side,
  not only the empty side, because the guard binds both. The
  checked result is the opposite of the code-only case (see
  verdict).
- `lean/SlotIIAtom.lean` evaluator sections (read): `OEvalnQ`
  clause for `pair` reuses the same fuel for both subcodes, which
  is the mechanical reason no `queries <= fuel` bound can hold.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (input-only clocks, all `f : Nat -> Nat`, kernel):
- Query bound REFUTED (kernel): `queries_exceed_fuel_example`
  (`pumpCode 5` at fuel 2, input 0 costs `(2,5)`) and
  `no_queries_le_fuel`. The brief's pump side condition
  `q' <= fuel f(x)` is not needed and not true in general; the
  pump side condition is only `x < f(x)`, i.e. the input sits
  below the guard. Any criterion stated with a query bound would
  have been wrong; the corrected bound in the literature at this
  grade is by code size and rank (SquaredBoundShadow, cited not
  reproved here), which the pump saturates through its own size.
- Breaking attainability DERIVED for every input-only `f`
  (kernel, unconditional): `attainableBreakingIn_all`. Proof by
  cases at clock value `K`: `K = 0` forces `(0,0)` on both sides;
  a fiber input `x < K` lets the pump attain every `q'` empty;
  otherwise the oracle witness pair is guard-dead (`K <= x`), so
  the oracle attains only `q' = 0`, which the same pair attains
  empty by the same guard. Corollary `not_separatedIn_all`:
  `SeparatedIn f` is empty for all `f`. Endpoint is derivation,
  not evasion.
- Evasion attempt inside input-only FAILS for a structural
  reason (kernel): a fiber with all inputs `>= K` is guard-dead
  for the oracle as well as for the empty oracle
  (`oracle_dead_of_fiber_ge`). Unlike code-only separation,
  where the singled-out code is live under an oracle and dead
  empty, an input-only fiber cannot separate the two oracles,
  because the guard reads only `(fuel, input)`, never the oracle.
  No toy barrier at such a clock exists at breaking grade; the
  `sizeEvasionBarrier` pattern does not transplant.
- Full attainability IFF criterion (kernel):
  `fullAttainsIn_iff_subClockWitness`:
  `FullAttainsIn f` iff for every `c` in the range of `f` with
  `1 <= c` there is `x < c` with `f x = c`. Forward: without such
  a witness every fiber cost is `(c,0)` empty, so `q' = 1` is
  unattained. Backward: the pump at the witness attains every
  `q'`. Gaps in the range are irrelevant; only values in the
  range are quantified over.
- RichPad IFF same criterion (kernel):
  `richPad_clockIn_iff_subClockWitness`, hence
  `richPad_clockIn_iff_fullAttainsIn`. Padding plays no role for
  input-only clocks (`k = 0` always suffices), so the
  sub-clock witness condition `x < c`, which looked like a
  padPair-form artifact in richness_01, is exactly the full
  criterion here, and strictly stronger than breaking
  attainability, which needs no witness at all.
- Per-family verdicts (kernel, `SubClockWitness` / RichPad /
  full; breaking holds in every row by the unconditional
  theorem):
  * `f(x) = x+2`: holds (witness `x` itself), proved previously
    in richness_01, reproved here as `subClock_plus2`.
  * `f(x) = 2x`: holds (witness `x` for `c = 2x >= 2`), despite
    the gap `1` not in range (`double_gap_one`).
  * `f(x) = x % 3 + 2` (pure periodic, hence eventually
    periodic): holds; range `{2,3,4}`, witnesses `0,1,2`.
  * constant `c >= 1`: holds (witness `0`); constant `0` holds
    vacuously (no clock value `>= 1` in range;
    `subClock_const_zero`).
  * `f(x) = x` (degenerate): FAILS at `c = 1` (fiber `{1}`,
    `1 < 1` false). Explicit verdict `breaking_id_degenerate`:
    breaking holds, RichPad fails, full fails. Other pumps
    cannot rescue full: at clock `1` the only fiber input is
    guard-dead, so every code costs `(1,0)` empty.
  * `f(x) = x^2`: FAILS at `c = 1` (fiber `{1}`), independent of
    its range gaps.
  * spike clock (`1` at `x = 1`, `0` elsewhere): FAILS at
    `c = 1` (only fiber input is `1`). Zero-heavy clocks are
    decided by their nonzero fibers alone.
- Slot status: minimum covering set slot 2 (input-generic) is
  now a generic theorem with degenerate cases enumerated, on
  the same footing as slot 3 (code-separation iff). The
  remaining open slots are both-dependence (linear/product)
  and consumed scale, untouched here.
- Build: `lake env lean InputClockShadow.lean` EXIT=0,
  0 `sorryAx` on every printed axiom (standard trio where the
  `OEvalnQ` equation lemmas intrude; `richPad_clockIn_iff`
  axiom-free), no `native_decide` anywhere in the file.
  Sister files read only; no edits to SlotIIAtom, docs, or any
  sister shadow. Design/shadow only: no filler existence
  claimed, no P=NP or P!=NP claim, no circuit lower bound.

Closures searched: query bound, pump attainability at fiber
inputs, breaking derivation, fiber-separation evasion, full and
RichPad criteria, seven named families. Not searched this loop:
both-dependence clocks, consumed clocks, TM2-grade clocks.
