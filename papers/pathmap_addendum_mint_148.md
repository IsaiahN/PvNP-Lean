# Pathmap addendum — Tier B mint_148 (`FrontierB3bMint148`)

Room: `frontierb3b_mint_148` (SETTLEMENT / GENERATIVE, grounded).
Landing: `lean/FrontierB3bMint148.lean`, namespace
`FrontierB3bMint.Mint148`; serialized build slot `owner=mint-148`,
`BUILD-END owner=mint-148 EXIT=0`, 0 errors, 0 warnings, 0 `sorryAx`,
trio axioms `[propext, choice, Quot.sound]` on all 19 `#print axioms`
items. Full record: `papers/loop_frontierb3b_mint_148.md`.

Change to the Tier B map (no route re-opened, no sliderule widened):

- Generalized Mint147's parity-exact pullback gate and Mint146's
  diagonal-band interpolation from `(600, 1/8)` to symbolic `(n, ε)`:
  `sampleWeightSelector148` (degree `≤ ceilDiv10 n`, multiplicity-aware,
  via `Mint147.pullback147`), `windowGood_band148` (integer band
  `⌈n·sw/ceilDiv10 n⌉ − ⌈n·windowDev(n, ε/2)⌉ ≤ weight x <
  … + (2⌈n·windowDev(n, ε/2)⌉ + 1)`), and `ParametricWindowGate148`
  (degree `≤ ceilDiv10 n + 2⌈n·windowDev(n, ε/2)⌉ ≤ Dfun89 n ε`).
- Canonical-coin specialization `canonicalWindowGate148` and
  `not_epsilonWindowDegreeObstruction_instance148` hold wherever the
  explicit cost condition holds. Prior instance `(600, 1/8)` satisfies it
  (`instance_cost_600_148`), consistent with Mint147's sharper degree
  `≤ 322` gate.
- `ExactHalfGateAbsence144` (≡ `CanonicalPanel143` ≡ `Pointwise143` ≡
  `RestrictedGate141`) remains the single global named absence in
  `closure(Γ)`, now narrowed to `(n, ε)` outside the explicit cost
  condition. `ParametricCostAbsence148` is booked for the cost condition
  itself; the `n ≥ 14,151` frontier at `ε = 1/8` and the `65 ≤ n ≤ 99`
  small window are search-only (`refusal_frontier_threshold_148`), NOT
  kernel receipts about `Dfun89`.
- Mint140 AW15 import remains REFUTED (`importedPrefix148`,
  `familiesClause148_of_absence`); Mint139 numeric, Mint144 monotone
  transfer, Mint116 selector, Mint123 full-range refutations carried.

Verdict: CLOSED for the conditional parametric gate; PARTIAL overall with
named absence bookings. No P=NP/P!=NP claim.
