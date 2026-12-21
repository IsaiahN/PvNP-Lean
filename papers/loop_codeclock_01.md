# WATSON loop codeclock_01 - code-only clocks in general: boundary theorem

QUESTION: For general code-only clocks `κ : OCode → Nat`
(input-independent, beyond syntactic-size functions), what exactly
decides attainability A4? Effect terms: if every code-only clock
either pumps or separates cleanly, the line between the item1_07/08
evasions and the derivable regimes is a theorem about κ alone, and
future clock proposals are priced by the fiber spectrum of κ. If a
middle zone survives, it is named and tested here at finite size.

DOMAIN CENSUS (per object, never averaged):
- D1 generic boundary: actors arbitrary `κ` and its fibers;
  currency separation versus breaking attainability and
  spectrum-richness versus full attainability; anchors
  `attainableBreaking_iff_not_separated`,
  `spectrumRich_iff_attainable`, `separated_of_injective`.
- D2 Gödel evasion clock: actors `codeNum` (Nat.pair encoding),
  `godelClock p = codeNum p + 7`, witness `branchCode`; currency
  empty queries at most 1 at every input versus oracle queries 3
  at every fuel at least 7; anchors `codeNum_injective`,
  `branch_empty_queries_le`, `branch_oracle_cost_ge`,
  `godel_separated`, `godelBarrier`.
- D3 generic pump: actors `PumpRichκ` and constant clocks;
  currency empty witnesses for all query counts in positive
  fibers; anchors `pumpRich_imp_attainableBreaking`,
  `pumpRich_imp_attainable_of_pos`, `pumpRich_const`.
- D4 middle clock: actors `midClock` (injective values offset 8
  on size-1 codes, constant 7 elsewhere); currency pump-rich
  fiber at clock 7 versus singleton fiber at clock 8; anchors
  `mid_seven_attains`, `mid_attainableBreaking`,
  `mid_not_attainable`, `mid_not_pumpRich`, finite
  `mid_finite_spectra` by kernel decide over small codes.
- D5 clock computability: actors `succChain 6`; currency output
  `n + 7` at fuel bound `n + 7`; anchors `succChain_eval`,
  `addSeven_OCode`, `godelClock_OCode`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_07/08. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/loop_slotii_subgaps_watson_item1_08.md` and
  `item1_07.md` (read in full): size clock independent at the
  (4,4) gap via `sizeEvasionBarrier`; singling-clock evasion
  separating A4. Prediction for this loop: the same fiber
  separation, stated for arbitrary κ, is the whole evasion
  mechanism. Corroborated by `godel_separated` below with no
  size dependence (the witnessing clock value is a Gödel
  number, not a size).
- `lean/CandidateCoverageShadow.lean` (read in full): schema,
  `Attainable` A4, `evasionBarrier` pattern, `evalB` replica.
  Prediction: the barrier construction transports to any
  separating κ with the Qb false at the oracle-attained pair.
  Corroborated by `godelBarrier` plus the bridge
  `attainableκ_of_godelSchema`.
- `lean/CandidateAttainShadow.lean` (size-clock sections and
  schema copy read; read-only here): `sizeEvasionBarrier`,
  gap (4,4), `native_decide` disclosure on `size4_all_ok`.
  This loop uses kernel `decide` only, over the `evalB`
  replica; no `native_decide` appears in
  `CodeClockShadow.lean`.
- `lean/SlotIIAtom.lean` (attainability-relevant sections and
  targeted searches read): `tmCost`, `OEvalnQ`, `TMConstructive`
  checker form (input is a cost pair). Prediction: on code
  numbers the Gödel clock needs no decoder, because
  `godelClock` restricted to numbers is `n ↦ n + 7`.
  Corroborated by `addSeven_OCode`.
- Saturation room size-power work: NOT opened and NOT
  duplicated in this loop (existence only seen in git status).
  Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (code-only clocks, scoped):
- BOUNDARY THEOREM, kernel-checked (`lake env lean
  CodeClockShadow.lean` from `lean/`, EXIT=0, 0 sorryAx, all 23
  `#print axioms` lines the standard trio, no `native_decide`):
  breaking attainability holds iff no fiber separation exists
  (`attainableBreaking_iff_not_separated`), and full
  attainability holds iff the clock is spectrum-rich
  (`spectrumRich_iff_attainable`). The (1)/(2) hypotheses
  partition the breaking question exactly; fiber separation is
  the weakest evasion hypothesis because it is the exact
  negation. Global injectivity of κ is a sufficient route to
  separation (`separated_of_injective`); injectivity on the
  `pumpCode` family alone is pinpointed insufficient, because
  it controls only pump codes inside a fiber while non-pump
  fiber codes may still attain the query count at the empty
  oracle. The hypothesis must quantify over the whole fiber,
  or injectivity must hold on the whole fiber.
- EVASION κ, kernel-checked: `godelClock p = codeNum p + 7`
  with `codeNum` injective (`codeNum_injective`). At
  `branchCode` the empty-oracle query count is at most 1 at
  every input and every fuel of the form F+1
  (`branch_empty_queries_le`), while the oracle true at 0,1
  attains 3 at every fuel at least 7
  (`branch_oracle_cost_ge`, proved by symbolic simp, not by
  evaluating the huge Gödel fuel). Hence `godel_separated`,
  `godel_not_attainable`, `godel_not_attainableBreaking`,
  `godel_not_pumpRich`, and the toy simultaneous barrier
  `godelBarrier` with `godelBase_not_attainable`, mirroring
  `sizeEvasionBarrier`. Code-only clocks are evadable in
  general, not just size clocks.
- GENERIC PUMP, kernel-checked: `PumpRichκ` implies breaking
  attainability, and full attainability when all clock values
  are at least 1; constant clocks at least 1 are pump-rich via
  `pumpCode q` at input 0.
- MIDDLE CLOCKS, kernel-checked: the (1)/(2) conditions do not
  partition the FULL question. `midClock` is
  breaking-attainable and not separated, and pump-rich at
  clock 7 for every query count, yet not full-attainable and
  not pump-rich overall: at the singleton `.zero` clock 8 the
  empty spectrum is only query count 0 (`mid_not_attainable`
  at q=5; finite spectra over six small codes by kernel
  decide, `mid_finite_spectra`). So pump-richness is
  sufficient not necessary for breaking attainability, and
  partial separation (injective on size-1 fibers, constant
  and pump-rich on the large fiber) sits strictly between
  spectrum-richness and separation. The line is exact once
  the two attainability notions are kept apart.
- CHECKER CONSEQUENCE, kernel-checked: `succChain 6` computes
  `n ↦ n + 7` at fuel bound `n + 7` for every `n`
  (`addSeven_OCode`), hence `godelClock` is computed by an
  `OCode` on input `codeNum p` (`godelClock_OCode`).
  Noncomputability is therefore not available as the evasion
  excuse for this separating clock. Scope note: this is
  clock computability on code numbers (a checker/filler clock
  field), not a `TMConstructive` filler checker claim; no such
  claim is made.
Shadow: `lean/CodeClockShadow.lean` EXIT=0 as above.
Design/shadow only: toy clock/Qb labelled, no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.

Closures searched: fiber-separation boundary for arbitrary κ,
Gödel clock separation at branchCode, pump-richness and
constant-clock pump, middle clock breaking versus full
attainability with finite spectra, OCode computability of the
Gödel clock on code numbers. Not searched this loop:
size-power clocks (saturation room, not opened), input-dependent
clocks (out of scope by the κ code-only restriction), TM2-grade
clocks, evaluator-consumed clocks.
