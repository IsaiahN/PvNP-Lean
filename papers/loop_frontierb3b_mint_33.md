# Loop frontierb3b_mint_33: Alman–Williams Ã√m construction, one-loop capped attempt — PARTIAL (discharged blocks + one exact named remaining sub-field)

## Verdict: PARTIAL

`lean/FrontierB3bMint33.lean` (namespace `FrontierB3bMint.Mint33`, imports
`FrontierB3bMint32` only; no existing `FrontierB3bMint*.lean` file edited).

Attempt (A) per the 2026-12-23 decision: genuine Alman–Williams 2015
`O(√(m log(1/δ)))` construction for `1hotSUM` over `ZMod 2`, banked against
Mint27's discharged pieces (Razborov–Smolensky `OR`, `PolyF2Gate` ring
algebra, bounded-output-weight `1hotSUM → Pointwise` reduction) and Mint32's
corrected-hypothesis wiring. Time-boxed to one loop with capped reduce-loop:
the full construction exceeds the box at exactly one point, isolated below as
`RemainingField_SymmThresholdBits γ` — **not** papered over, no `True`-trivial.

### Discharged building blocks (kernel-checked)

- **B1 degree arithmetic**: `rpow_mono_half` (the `Ã√m` exponent dominates the
  literal `1/2` exponent — the corrected bound is Smolensky-consistent, not
  the refuted mint_25 bound); `hash_exponent_lt` (hash gain:
  `(2−ε/2)·(1/2+γ) < 1−ε/6` for `0<γ<ε/24`); `two_mul_clog_degree_bound`
  (Mint27's `eventually_two_clog_mul_rpow_le`, the `2·L·D₀ ≤ n^{1−ε/6}`
  composition bound).
- **B2 composition**: `compose_degree_le` (Boolean-function composition costs
  a factor `L`: `L·D`, Mint27 `deg_gateComposeBoolFn`);
  `subst_degree_le` (literal substitution is degree-nonincreasing);
  `two_side_error` (left/right union-bound arithmetic: `2·err → 0`).
- **B3 error amplification**: `rs_error_tends_zero` (`(1/2)^k → 0`);
  `rs_or_error` (Mint27 `razborovSmolensky_OR` restated);
  `union_bound_bits` — proved inside `tilde_of_remainingField`: per-bit error
  `err m` with `(m+1)·err m → 0` yields the vector `1hotSUM` engine with error
  `err' m = (m+1)·err m` (bad-vector ⊆ ⋃ over `m+1` bits of bad-bit,
  cardinalities carried through `Finset.card_biUnion_le` and real division).
- **B4 wiring**: `tilde_of_remainingField` (`RemainingField_SymmThresholdBits γ`
  ⇒ Mint27 `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`);
  `synthesis_from_remainingField` (through Mint32's corrected CAPP,
  `capp_corrected_of_1hot` — the corrected Tier B chain closes from the one
  remaining filed sub-lemma); `transfer_from_remainingField` (corrected
  frontier transfer directly).

### The minimal remaining cited sub-lemma (NAMED, uninhabited, CAPPED)

`RemainingField_SymmThresholdBits γ`: per-sum-bit pointwise approximation —
for each bit index `k : Fin (m+1)` separately, `≥ 1 − err m` of the `Rr`
random choices compute bit `k` of `oneHotSumBits m x`, with
`(m+1)·err m → 0` and degree `D ≤ m^{1/2+γ}`. This is the Alman–Williams
symmetric-threshold polynomial existence (AW 2015 §3: the threshold predicates
on the hashed scale); AW 2015 obtains `err = 2^{−Ω(√m)}`, far inside the named
`(m+1)·err m → 0` budget. It is strictly weaker than the full `Ã√m` vector
engine and strictly the single external input: every reduction around it
(union bound, composition, synthesis) is discharged.

### What is NOT claimed

- No instance of `RemainingField_SymmThresholdBits γ` (cited external theorem
  Alman–Williams 2015; uninhabited here).
- `Mint25.MissingLemma_AlmanWilliamsPointwise ε` (unbounded output weights)
  remains named/superseded as in mint_32; the LTF engine remains separately
  capped.
- No P=NP/P!=NP claim.

## Build receipt

- Wrapper (owner `mint-33`):
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-33 -Command "cd PvNP-Lean/lean; lake env lean -R . FrontierB3bMint33.lean"`
  → BUILD-END EXIT=0, 0 warnings, 0 errors (dependency oleans Mint25–Mint32
  prebuilt; file imports `FrontierB3bMint32` only).
- 0 `sorryAx`; trio axioms `[propext, Classical.choice, Quot.sound]` for all
  eleven `#print axioms` entries (`rpow_mono_half`, `hash_exponent_lt`,
  `two_mul_clog_degree_bound`, `compose_degree_le`, `subst_degree_le`,
  `two_side_error`, `rs_error_tends_zero`, `rs_or_error`,
  `tilde_of_remainingField`, `synthesis_from_remainingField`,
  `transfer_from_remainingField`).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` (Mint33) — named, CAPPED; sole
   remaining external input of the Ã√m engine (imine: AW 2015 symmetric
   thresholds). Prises: `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`
   (vector); closes the corrected CAPP by `synthesis_from_remainingField`.
2. `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited capped engine;
   now *derived* from field (1) (`tilde_of_remainingField`), so the capped
   assumption narrows to field (1) alone.
3. `MissingLemma_LTFWeightIndepRestriction` — cited, capped (unchanged).
4. `Mint25.MissingLemma_AlmanWilliamsPointwise ε` (`RemainingField_unboundedOut`) — named,
   superseded for any 1hotSUM discharge (unchanged).
5. `Tc0OpenHyp` — Tier C blocker, named NOT inhabited (carried from mint_29/32).
6. `dial_46` pipeline — DONE `6cdc6b92` (unchanged).

Net: the Ã√m engine's capped surface shrinks from the whole
`MissingLemma…Tilde γ` construction to its symmetric-threshold core
(`RemainingField_SymmThresholdBits γ`); all composition/error-amplification
wiring around it is discharged. No P=NP/P!=NP claim.
