# Loop frontierb3b_mint_64: SETTLEMENT / FRONTIER-LINK — `UnspendableTollOverflow`: the general traceless toll-overflow claim

DECIDES: whether the general traceless toll-overflow claim — for traceless
(flat-gradient) bottom wirings, the minimal bond size exceeds poly(n) at
every nontrivial order — can be discharged in Lean, or whether the
polynomial-vs-exponential gap proof exceeds a capped reduce-loop and must be
isolated as a named field with the certificate-side admissibility proved.
HOURS: one separate Lean file (`lean/FrontierB3bMint64.lean`, namespace
`FrontierB3bMint.Mint64`, importing only in-repo `FrontierB3bMint61` +
`FrontierB3bMint62`) via the serialized slot (owner mint-64).
PRIOR CASE: Fig 13 (energy conserved/finite/directionless; gradient spendable;
toll per step); mint_45 (`BondCert`/`PolyBond`/`CertSound`, `CountVecs`,
`layerCost`, `state_poly_size`, `cube_lt_two_pow`); mint_61 (tier operators,
exchange rule, `FlatSpectrum`, `gradSignal_eq_zero_iff`,
`gradSignal_pos_of_exists`, `RemainingField_FlatSpectrumNoPolyBond`); mint_62
(S8 spendable/unspendable, `toll_overflow_singleton`,
`toll_overflow_of_injective`, `unspendableTollOverflow_id`, named field
`UnspendableTollOverflow` left NOT discharged for lack of the banked rank
data).
ANALOGUE: tracelessness is "no additive summary survives the bottom wiring" —
on the model side this is the conjunction of Mint61's flat spectrum (every
sound bond is gradient-flat) and Mint62's separatedness (every sound
certificate is injective). The certificate is the conserved count; the toll is
what the count union costs; once the union is the whole cube, no polynomial
budget covers it.
LIMIT: no P=NP claim, no P!=NP claim. No cslib-frontier import (oleans take
hours); `MeasureIcon` and dial_68's rank data remain Python-side and are
carried in the record, not imported.

## Result: the named field is discharged; the banked-rank core is discharged as a reduction; the banked identification is the open Tier-B field

### 1. The model-side closure (the step mint_62 left open)

* `TracelessSeparated n f` — the separated hypothesis, Mint62's inline
  `UnspendableTollOverflow` hypothesis as a named predicate: every sound
  certificate's blockCounts is injective on the cube.
* `fiberCard_eq_one_of_injective` — an injective bond-count map has every
  fiber of size exactly 1 (Mint61's `fiberCard_singleton` argument
  generalized).
* `fiberCard_zero` — the all-zero fiber has size exactly 1 (blockCounts all
  zero ⟹ every wire false).
* `gradSignal_eq_zero_injective` — **the key fiber-counting step**: flat
  bond ⟹ injective counts. Contrapositive: a collapsed count vector
  (`x ≠ y`, equal counts) forces a fiber of size ≥ 2, but the all-zero
  fiber has size 1, so Mint61's `gradSignal_pos_of_exists` fires
  (`0 < gradSignal`). Mint62's "needs the banked rank data" can be replaced
  by this counting: the flat hypothesis on the certificate side ALREADY
  forces separation.
* `tracelessSeparated_of_flatSpectrum` / `flatSpectrum_of_tracelessSeparated`
  and `tracelessSeparated_iff_flatSpectrum` — **flat-spectrum = traceless-
  separated, in-model, unconditionally**. The two model-side notions of
  traceless coincide.
* `tracelessSeparated_of_injective` / `tracelessSeparated_id` — admissibility
  of the hypothesis (the identity is separated): the implication is not
  vacuous.
* `unspendableTollOverflow_discharged : Mint62.UnspendableTollOverflow` —
  **Mint62's named field, discharged verbatim** (K = 3, n ≥ 16, via
  `Mint45.cube_lt_two_pow`).

### 2. (a) Certificate-for-effect (the 2^{n/2}-style atoms theorem)

* `countVecs_card_eq_two_pow` — an injective bond-count map realizes the
  whole cube: `#CountVecs = 2^n` (the union of count cells is everything).
* `atoms_ge_of_traceless` — a traceless read map's every sound certificate
  carries ≥ 2^{n/2} atoms (indeed exactly 2^n). The theorem quantifies over
  the traceless hypothesis; **dial_68's rank measurement (ORTH layer-1 rank
  2^{n/2}, min bond 2^{Θ(n)}, Python exact computation, `banked_orth_
  traceless.md`) is the Python-side evidence that traceless/orthogonal
  bottom wirings satisfy the hypothesis**. Remark recorded in the file: the
  banked 2^{n/2} is strictly weaker than the 2^n the model forces — the
  identity is the witness family; the model does not reach the rank question
  and does not need it.
* `certSize_ge_two_pow_of_traceless` — priced form: `2^n ≤ certSize`.

### 3. (b) Toll overflow from it, at every K

* `exists_pow_lt_two_pow` — exponential dominates polynomial, for every
  fixed K: `∃ N, ∀ n ≥ N, (n+1)^K < 2^n` (binomial doubling bound
  `succ_pow_le_two_mul_pow` + explicit base at `4^{e+1}·(e+1)²`, with
  `choose_le_two_pow`, `sq_add_lt_four_pow`, `four_mul_lt_four_pow_succ`,
  `two_mul_add_two_le`).
* `exists_pow_lt_two_pow_half` — the half-exponent (dial_68 rank scale)
  form: `∃ N, ∀ n ≥ N, (n+1)^K < 2^{n/2}`.
* `traceless_toll_overflow_all_K` / `traceless_not_poly_all_K` — past
  `N_K`, the toll exceeds `(n+1)^K` for every sound certificate of a
  traceless read map, and no poly bond exists at exponent K.

### 4. The named core: `UnspendableTollOverflow_core`

* `BankedMinBond n f` — dial_68's banked measurement in model terms:
  every sound certificate has ≥ 2^{n/2} atoms (the checkable form of "min
  bond 2^{Θ(n)}" the certificate counting sees).
* `bankedMinBond_of_tracelessSeparated` — admissibility: separated maps
  carry the full 2^n atoms, hence the banked 2^{n/2}.
* **`UnspendableTollOverflow_core : Prop` (the named core) — the quantitative
  kernel: banked min-bond ⟹ no poly bond at any K (eventually) — and the
  theorem `unspendableTollOverflow_core` DISCHARGES it** (via
  `exists_pow_lt_two_pow_half` + `state_poly_size`). The banked rank scale
  genuinely beats every polynomial budget: 2^{n/2} > (n+1)^K eventually.
* **Open Tier-B field (residual, not named as a Lean field)**: the
  banked→model identification — the dial_68 ORTH/Hadamard read maps
  (banked_orth_traceless.md, W1W1ᵀ = nI) instantiate `BankedMinBond` — needs
  the Python rank computation + read-map construction translated into the
  certificate counting (i.e., `MeasureIcon`-level data), not available as
  Lean oleans in this loop. The model side of the claim is closed; the
  remaining step is external datum import, exactly Mint61/Mint62's standing
  record.

### 5. Refutation appendix (counterexample branch — checked, and it bites)

* `flatSpectrum_id`, `singletonCert_two_poly`, `singletonCert_sound_id` —
  the identity on 2 wires is `FlatSpectrum`, and the singleton certificate
  is sound for it with certSize 12 ≤ 3³.
* **`mint61_remaining_field_refuted : ¬ Mint61.RemainingField_FlatSpectrumNoPolyBond 3`**
  — as stated, for ALL `a` with no nontriviality floor, the flat-spectrum
  field is FALSE. Witness: `a = 2`, `f = id`, `c = singletonCert 2`.
  Corrected hypothesis: the bound holds with floor n ≥ 16 (or under the
  separated hypothesis) — which is what `unspendableTollOverflow_discharged`
  and the ∀K theorems above deliver. The floor is load-bearing, not
  decorative: small instances are trivially poly at K = 3.

## Build receipt

* Dependency oleans built first via wrapper (only in-repo Mint files;
  Mint45 olean already present):
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-64 -Command "cd lean; lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint61.olean FrontierB3bMint61.lean"` (owner mint-64) → `BUILD-END owner=mint-64 EXIT=0`, trio axioms; and the same for `FrontierB3bMint62` → `BUILD-END owner=mint-64 EXIT=0`, trio axioms.
* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-64 -Command "cd lean; lake env lean -R . FrontierB3bMint64.lean"` (run from `PvNP-Lean/`) → `BUILD-END owner=mint-64 EXIT=0`, 0 errors, 0 warnings, 0 `sorryAx`.
* `#print axioms` for all 28 items (`choose_le_two_pow` … `mint64_verdict`)
  all `[propext, Classical.choice, Quot.sound]` (trio). No `sorryAx` anywhere.

## Verdict

PARTIAL with core named. The named field `UnspendableTollOverflow` (Mint62)
is **discharged verbatim** (`unspendableTollOverflow_discharged`), and more:
the general traceless claim is closed on the model side — flat-spectrum,
traceless-separated, and injective all force exactly `2^n` atoms per sound
certificate, so the toll exceeds `(n+1)^K` for every K eventually
(`traceless_toll_overflow_all_K`, `exists_pow_lt_two_pow(_half)`). The
quantitative banked kernel `UnspendableTollOverflow_core` (dial_68's
2^{n/2} rank as `BankedMinBond` ⟹ no poly bond at any K) is DISCHARGED as a
reduction, with admissibility proved (`bankedMinBond_of_tracelessSeparated`). The residual
open Tier-B field is the banked→model identification (the dial_68 Python
rank computation instantiated for the ORTH/Hadamard read maps), which needs
`MeasureIcon`-level data outside this loop. The counterexample branch was
checked and bites off the unfloored form: Mint61's
`RemainingField_FlatSpectrumNoPolyBond` as stated for all `a` is REFUTED
(`mint61_remaining_field_refuted`, witness `a = 2`, `id`, `singletonCert 2`);
the corrected floored hypothesis is what this file proves. No P=NP/P!=NP
claim.

Updated Tier B open-field list:

- ~~`MissingLemma_LTFWeightIndepRestriction`~~ — **CLOSED (mint_40)**
- `MissingLemma_Thm45AvgCoverage ε` / `MissingLemma_Thm45PartitionSelection ε` — **CLOSED unconditionally (mint_40)**
- `MissingLemma_SpectralLO_restriction` / `MissingLemma_SpectralLO` — cited, capped (mint_38/mint_35; scale-invariance discharged mint_50)
- `MissingLemma_LocalLimitLO_restriction` / `MissingLemma_LocalLimitLO` — REDUCED: discharged modulo `MissingLemma_SpectralLO_restriction` (mint_50); full `C2 > 0` form modulo the Stein average, now modulo the cap-cores below (mint_50/mint_53/mint_58/mint_60)
- ~~`AvgConversionStep C1`~~ — **DISCHARGED modulo the spectral field (mint_50)**
- `RhoAverageField_ineq` — **REFUTED as stated (mint_55, re-refuted by direct L3 sum mint_58)**: uncapped Stein average is false (1-hot maximizing family, direct sum `∑_{k=1} ρ = ∑ L3-form ≥ n - 1` vs `Cρ√n`; ratio `(n-1)/√n → ∞`); sharp unconditional bound `∑ ρ ≤ choose(n,k)` (mint_58 `sum_rho_le_choose`); discharged as named cap-cores (mint_60): `LargeColumnCapCore` (all gates, `√n ≤ |I|`, `M = 1`, from `ρ ≤ 1`) and `CapCoreSignFlat` (flat ±1 gates, `M = 2`, `1 ≤ |I| < n`, from exact `ρ = 1/√(n-|I|)`), each with a direct-sum average (`rhoAverage_of_largeColumnCapCore`, `rhoAverage_of_signGate`); `PerColumnMomentRatioCapL3 M` itself **REFUTED on the unrestricted, bounded-weight/operator-norm, Mint31 corrected-pointwise and Mint56 DET-ADD families (mint_60)**: the 1-hot gate (`‖w‖∞ = ‖w‖₂ = 1`, `BoundedWeight 1`) attains `ρ = 1`, exact maximal normalized ratio `√n`, unbounded; no uniform `M`; support-size cap alone insufficient (1-hot outside support 1, `ρ = 1`)
- Per-column scale-invariance — **DISCHARGED (mint_50)**
- `BerryEsseenSmallBallHypothesis` — cited, capped (mint_38); still the record-cited Rademacher nonexistence witness (mint_62; unchanged)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33)
- `RemainingField_WholeCubeAssembly` — cited, capped (mint_42)
- `PerLayerRestrictionCount` — gatewise discharged from Kane–Williams (mint_44); Håstad per-layer import pending
- `RemainingField_BondPreservation` (Mint45) — cited; the named transfer field for S8 conditional construction (mint_62, unchanged)
- `RemainingField_FlatSpectrumNoPolyBond K` (Mint61) — **REFUTED as stated for all `a` (mint_64)**: `a = 2`, `f = id`, `c = singletonCert 2` (flat-spectrum + poly sound certificate at K = 3); corrected floored/conditional form discharged (mint_64, this file)
- `RemainingField_GradientPersistence` (Mint61) — cited, unchanged
- `UnspendableTollOverflow` (Mint62) — **DISCHARGED (mint_64)**: `Mint64.unspendableTollOverflow_discharged`; moreover flat-spectrum = traceless-separated in-model (`tracelessSeparated_iff_flatSpectrum`), and the all-K toll overflow `traceless_toll_overflow_all_K` holds
- `UnspendableTollOverflow_core` (Mint64) — **core reduction DISCHARGED (mint_64)**: dial_68's banked min-bond `BankedMinBond` (≥ 2^{n/2} atoms per sound certificate) ⟹ no poly bond at any K eventually (`unspendableTollOverflow_core`, via `exists_pow_lt_two_pow_half`); admissibility proved (`bankedMinBond_of_tracelessSeparated`)
- **New open Tier-B field (mint_64)**: banked→model identification — the dial_68 ORTH/Hadamard read maps (banked_orth_traceless.md, W1W1ᵀ = nI) instantiate `BankedMinBond`; Python-side rank data (dial_68) not yet translated into the certificate counting (needs `MeasureIcon`-level data)
- Tier C `Tc0OpenHyp` — **REPLACED as the open object (mint_56)**: `tc0OpenHyp_trivial` shows it is inhabited (zero estimator); the open object is `DetAddOpen` (DET-ADD with ε(n) = 1/poly(n)); its S8 local-clock form discharged for the exact traced run (mint_62 `LocalClockField`)

Pathmap addendum (this room): Tier C's local-clock slot (S3-3 of
`watson_new_math_T.md`) types as **CONDITIONAL CONSTRUCTION
DISCHARGED, with spendable/unspendable rigorized and the unspendable side
closed on the model**: the clock ticks exactly on `SpendableLevel` (Mint62)
and the traceless complement overflows the toll **at every K** —
certificate-for-effect `atoms_ge_of_traceless` (a traceless bottom wiring
needs the full `2^n` atoms, hence ≥ 2^{n/2}) and toll overflow
`traceless_toll_overflow_all_K` (Mint64); Mint62's field
`UnspendableTollOverflow` is discharged verbatim, flat-spectrum =
traceless-separated in-model, and the banked quantitative kernel
`UnspendableTollOverflow_core` (dial_68's ≥ 2^{n/2} rank as `BankedMinBond`)
is discharged as a reduction. The banked→model identification remains the
named open field. No P=NP/P!=NP claim.
