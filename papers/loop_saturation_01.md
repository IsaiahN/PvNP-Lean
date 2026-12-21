# Saturation loop 01 - class 1b general attainability (2^size and size^2 clocks)

QUESTION: For the syntactic size clocks `kappa = 2^size` and
`kappa = size^2`, does general attainability hold: at every clock
value `K`, is every oracle-attained query count `q'` also
empty-attained at exact size and clock `K` (prec saturation,
route (a)), or does a separating witness exist (route (b))?
Effect terms: saturation would demote A4 for both exponential and
quadratic size clocks, leaving clock=size (item1_08) as the only
size-clock independence. A kernel-verified separating witness
makes 1b independent for both clocks, like clock=size.

DOMAIN CENSUS (per object, never averaged):
- D1 s=3 spectra (cited, not reproved): actors exactList 3 (80
  codes), fuels 8 (=2^3) and 9 (=3^2), exhaustive masks over live
  query values; empty and oracle spectra both exactly
  `{0,1,2,3,5}` (item1_13 native_decide anchors). No gap at s=3.
- D2 s=4 empty spectrum, fuel 16 (=2^4=4^2): actors exactList 4
  (230 codes), inputs `< 16`. Empty spectrum is exactly
  `{0,1,2,3,5}`: subset direction by native chunk
  `size4F16_table`, attainment of 0,1,2 by kernel decide
  (`size4_empty_attains`), attainment of 3,5 by native chunk
  `size4F16_attains35` (compiled evaluation; kernel decide over
  the prec evaluator stuck to reduce).
- D3 s=4 oracle spectrum, fuel 16: exact consistent-assignment
  enumeration per code/input (compiled probe this loop, evidence
  grade): oracle spectrum `{0,1,2,3,4,5,6,8,9}`. Extras over
  empty: 4,6,8,9. Correction to item1_13: its phrase "empty
  exactly `{0,1,2,3,4,5,6,8,9}`" misstates attainment; that set
  is the oracle spectrum. The item1_13 native theorem proved
  only the subset direction (empty costs lie in the larger set),
  and compiled Lean and Python probes this loop agree the empty
  spectrum at s=4 is `{0,1,2,3,5}`.
- D4 separating witness (route (b)): code
  `pair zero (rfind' query)`, exact size 4, input 0, oracle mask
  `Nat.testBit 19` (bits 0,1,4 true, bit 9 false). The rfind loop
  queries 0,1,4 (true, continue), then 9 (false, stop): 4
  queries at fuel 16. Kernel receipt `witness4_oracle` by
  `decide +kernel` through `costB_eq_tmCost`.
- D5 pump-range derivation (route (a) attempt): replayed
  `attainable_sizeClock_small` plus clock instantiations
  `pow_pump_range`, `sqsize_pump_range` (kernel standard trio):
  for either clock, every `q'` with `2q'+1 <= s` and matching
  parity is empty-attained at exact size `s`. Outside this range
  pump size exceeds `s`; for injective clock functions code size
  must equal `s` exactly, pair padding preserves query count but
  grows size by 2 per pad, and prec gadgets at s=4 attain the
  sparse set of D2 (missing 4 below the maximum 5). No general
  prec saturation construction exists at s=4, by D2/D4.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-13. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- Compiled probes this loop (removed; values cited): Python
  reimplementation of OEvalnQ with (i) deterministic empty
  evaluation and (ii) exact oracle enumeration by
  consistent-assignment DFS (branching only at encountered query
  arguments, all `< 16` at fuel 16, so the enumeration is over
  all oracle functions, not a mask sample): s=3 empty=oracle
  `{0,1,2,3,5}`; s=4 empty `{0,1,2,3,5}`, oracle
  `{0,1,2,3,4,5,6,8,9}`. Lean `#eval` probe (removed, replayed
  evalB plus generation) agrees on both empty spectra.
- Sister files read (read-only): papers
  loop_slotii_subgaps_watson_item1_13.md and
  lean/CandidateAttainShadow.lean; machinery replayed into
  SaturationShadow.lean with attribution, sister file untouched.
- Sources not opened this loop: NOT FOUND here, never ABSENT.
- Scope note: combined clocks and generic richness conditions
  were removed from this room by the narrowing directive (they
  belong to separate rooms) and are not treated here.

VERDICT (1b only, per clock function):
- `kappa = 2^size`: NOT attainable in general. INDEPENDENT.
  Theorem `clockPow_not_attainable`: the D4 witness is
  oracle-attained at `(16,4)`, and no size-4 code at any input
  attains `(16,4)` at the empty oracle (inputs `< 16` by
  `size4F16_table` plus replayed completeness `mem_exactList`;
  inputs `>= 16` by the fuel guard). At s=3 the spectra coincide
  (D1, cited). Pump-range attainability is derived (D5).
- `kappa = size^2`: NOT attainable in general. INDEPENDENT.
  Theorem `clockSqSize_not_attainable`: identical witness and
  empty side, since `4^2 = 16 = 2^4` at s=4. At s=3 the spectra
  coincide (D1, cited, fuel 9).
- Route (a) prec saturation is therefore false in general for
  both clocks (refuted at s=4, q'=4); route (b) closes the
  general question. Per-size spectra at s>=5 remain individual
  experiments and are not needed for the general verdict.
- Kernel status: `lake env lean SaturationShadow.lean` EXIT=0,
  0 sorryAx. Disclosed native_decide chunks, exact names:
  `size4F16_table` and `size4F16_attains35`, each carrying the
  `Lean.ofReduceBool` axiom (printed by `#print axioms`); the
  empty-exclusion theorems and both not-attainable theorems
  depend on `size4F16_table` and inherit that axiom, disclosed
  here. The separating witness `witness4_oracle` is kernel
  `decide +kernel` with standard trio only. All pump-range
  theorems are kernel standard trio.
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound.

Closures searched: s=3 exhaustive spectra (cited item1_13), s=4
exact empty spectrum (native subset plus kernel/native
attainment), s=4 exact oracle spectrum (consistent-assignment
compiled enumeration), s=4 separating witness (kernel), pump
range derivation for both clocks (kernel).
Not searched: s>=5 spectra, kernel decide over the s=4 generated
table (would upgrade the native empty chunk; named remaining
experiment, not needed for the verdict above).
