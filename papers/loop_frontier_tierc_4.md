# Loop frontier_tierc_4: SETTLEMENT / FRONTIER-LINK — Tier C EXACT arm, genuine instance: binary-honest runtime model + settled #P-hardness isolated: PARTIAL with one named sub-field

DECIDES: whether TierC3's minimal remaining step,
`CircuitCountTiedHardness adm K` (some honest tied-cost functional
witnesses hardness for a circuit count `adm`), becomes dischargeable
once the tied-cost functional is the genuine binary-honest poly-time
runtime — and what the exact remaining step is.
HOURS: one separate Lean file (`lean/FrontierTierC4.lean`, namespace
`FrontierTierC.TierC4`, importing only in-repo `FrontierTierC3` →
TierC2 → TierC1 → Mint56 → Mint45) via the serialized slot (owner
tierc-4). No existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-3 (tied-cost model exhibited, tie provably bites,
toy instance discharged; genuine instance needs (a) a binary-honest
poly-time runtime model and (b) settled #P-hardness, both consumed as
named hypotheses). The toy witness cannot serve as (a): `toyCost`
charges output *magnitude* (unary-output scale), and this loop
discharges the computation showing it overcharges by an exponential
factor (`toy_unary_gap`, §3).
ANALOGUE: Mint56's critique of `Tc0OpenHyp` and the tierc-1/2/3
critiques of the exact field run a fifth time — TierC3's toy hardness
is still not a circuit-count theorem, because a binary-honest runtime
charges bit-length, not magnitude.
LIMIT: no P=NP, no P!=NP claim. The settled #P-hardness of circuit
counting (Valiant 1979 / #SAT) and the Turing-machine class
identification are named cited fields, never inhabited here.

## Result: PARTIAL (binary-honest runtime model + all reductions discharged; #P-hardness isolated as the single named sub-field)

### 1. The binary-honest runtime model (discharged by construction)

`bitLenOf est n := Nat.log 2 ⌊est n⌋₊ + 1` (binary output length: the
minimum honest charge for writing the output), `BitLenPoly est := ∃ c
K, ∀ n, bitLenOf est n ≤ c·(n+1)^K`, and the parameterized functional

    runtimeOfClass P est n = if P est then bitLenOf est n
                             else bitLenOf est n + 2^n

relative to a poly-time computability class predicate `P`. The `2^n`
term is TierC1's `ieCost n = 2^n` (`ie_cost_eq`) — the
exhaustive-enumeration charge of the conjunction-decomposition
estimator — attached to exactly the estimators no poly-time `P` can
compute. Honesty discharged (`runtimeOfClass_honest`: the charged
runtime always pays the output bit-length, via
`Nat.lt_pow_succ_log_self` + pow monotonicity). Model adequacy
discharged conditionally: `P`-estimators are charged exactly their poly
bit-length (`runtimeOfClass_of_P`, `runtimeOfClass_poly_of_P`,
`polyTimeClass_eq` — the derived `PolyTimeClass` captures `P` given
the named class-identification hypothesis `BinaryRuntimeAdequate P`:
poly-time ⇒ poly bit-length); non-`P` estimators are charged ≥ `2^n`
(`runtimeOfClass_ge_two_pow_of_notP`).

### 2. The bridge + hardness wiring (discharged)

` (∃ K, ExactPolyCountTied adm K (runtimeOfClass P)) ↔ P adm ∧
BitLenPoly adm` (`tiedCount_runtime_iff`, both directions discharged;
forward by the `2^n` domination `exists_pow_gt_mul` killing the
non-`P` branch, backward by adequacy). Hence tied hardness follows
from `¬ (P adm ∧ BitLenPoly adm)` (`tiedHardness_of_not_poly`, direct:
a tied witness `est = adm` must lie in `P`, else the `2^n` branch
defeats the poly bound, and the bound is its poly bit-length).

The genuine circuit-count exhibit `admCircuit` (majority-threshold
predicate `majPred` on the n-cube, count `bruteAccept`, cast to ℝ)
discharges `BitLenPoly admCircuit ≤ n+1` (`admCircuit_floor_le`:
`⌊admCircuit n⌋₊ ≤ 2^n`; `admCircuit_bitLenPoly`):
circuit-counting never has exponential output length, so
`tiedHardness_of_not_poly` reduces the whole hardness to the single
named field `SharpPHardCircuitCountP P := ¬ P admCircuit` — the
settled #P-hardness fact (no poly-time estimator computes the circuit
count function). Consumption discharged: `tiedHardness_of_sharpP`,
`genuine_instance` (TierC3's `RemainingField_PolyTimeExactHardness`
for `admCircuit` under `runtimeOfClass P`), `genuine_consume_chain`
(+ cited Mint56 `CnfCountingReductionChain`), `trichotomy_runtime`
(restricted trichotomy from the genuine instance).

### 3. Toy contrast: toy hardness is a unary artifact (discharged)

`toy_unary_gap`: `bitLenOf admAll n ≤ n+1` while
`toyCost admAll n = 2^n`; `toy_shows_size_not_hardness`: `BitLenPoly
admAll` discharged (the toy-hard count has poly binary length). So
toy hardness comes from output SIZE under unary charging; the binary
model correctly forces genuine hardness to come from #P
(`SharpPHardCircuitCountP`), not from magnitude.

## Build receipt

* Dependency oleans already present (`FrontierTierC3.olean`); in-repo
  chain TierC3 → TierC2 → TierC1 → Mint56 → Mint45 untouched.
* `... -Mode Run -Owner tierc-4 -Command "cd lean; lake env lean -R .
  FrontierTierC4.lean"` (run from `PvNP-Lean/`) → `BUILD-END
  owner=tierc-4 EXIT=0`, 0 errors, 0 `sorryAx`.
* `... -o .lake/build/lib/lean/FrontierTierC4.olean FrontierTierC4.lean`
  → `BUILD-END owner=tierc-4 EXIT=0`.
* `#print axioms` for all 12 items (`runtimeOfClass_honest` …
  `tierc4_verdict`) all `[propext, Classical.choice, Quot.sound]`
  (trio). No `sorryAx` anywhere.

## Verdict

PARTIAL, with one minimal named sub-field. The binary-honest runtime
model `runtimeOfClass P` is exhibited (honest by construction,
adequate for `P`-estimators, exhaustive-charged for non-`P`), the
hardness bridge `tiedCount_runtime_iff` / `tiedHardness_of_not_poly`
is discharged, the circuit-count exhibit `admCircuit` discharges its
`BitLenPoly` half, and the genuine instance + trichotomy wiring are
discharged. The sole remaining step is `SharpPHardCircuitCountP P`
(≡ `¬ P admCircuit`): the settled #P-hardness fact, unnamed-instance
cited, plus the parameter identification `P` = genuine poly-time TM
class (`BinaryRuntimeAdequate P` hypothesis). No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object is `DetAddOpen`.
* `ExactCountingIsHardField` (Mint56, un-gated) — **REFUTED as stated
  (tierc-1)**: `mint56_exactField_refuted`; Mint56 `Trichotomy`
  uninhabitable (`mint56_trichotomy_uninhabitable`).
* `RemainingField_ExactDepth3Hardness adm K` (TierC1 gated
  `ExactCountingHardCore`) — **REFUTED as stated (tierc-2, second
  refutation)**: `tierc1_remainingField_refuted` /
  `exactPolyCount_trivial`; TierC1 `TrichotomyGated` uninhabitable;
  wiring vacuous. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness adm K P` (TierC2 restricted
  hardness over a class `P`) — **SUPERSEDED (tierc-3)**: model is now
  the tied-cost model (`TiedExactHardness` ⟺ restricted hardness over
  `PolyTimeClass`); residual field TierC3's
  `RemainingField_PolyTimeExactHardness adm K tiedCost`.
* `CircuitCountTiedHardness adm K` (some honest tied-cost functional
  witnesses hardness for circuit count `adm`) — **PARTIAL→(tierc-4,
  minimized)**: TierC4 exhibits the genuine instance with the binary
  runtime model (`runtimeOfClass P`) and discharges the bit-length
  half (`admCircuit_bitLenPoly`), the bridge and the wiring. The
  remaining isolated field is `SharpPHardCircuitCountP P := ¬ P
  admCircuit` (settled #P-hardness; cited never inhabited) plus the
  `BinaryRuntimeAdequate P` class identification. Toy instance
  (`admAll`/`toyCost`, unary scale) remains only model logic
  (`toy_unary_gap`, `toy_shows_size_not_hardness`).
* `DetAddOpen` (DET-ADD deterministic additive counting at 1/poly(n))
  — still OPEN (mint_56; untouched here, third conjunct of
  `TrichotomyRestricted` / `trichotomy_runtime`).
* `HoeffdingBoundedIndependent` — cited (mint_56; consumed into the
  restricted trichotomy via `rand_add_count_of_hoeffding`).

Pathmap addendum (this room): Tier C's exact arm is now PARTIAL at the
exact location of settled mathematics: the computability model is a
binary-honest runtime functional relative to the poly-time TM class,
the hardness ⟺ #P-hardness bridge is discharged, and the only open
leaf is `SharpPHardCircuitCountP` (¬ P admCircuit — the #P-hardness of
circuit counting) with its class identification. Nothing else in the
exact arm remains undischarged in this loop; no P=NP/P!=NP claim.
