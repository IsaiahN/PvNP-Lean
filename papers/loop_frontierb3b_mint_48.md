# Loop frontierb3b_mint_48: AW15 Lemma 3.2 det-1 unimodularity discharged (`AW15_BinomDetOne`)

Scope: Tier B frontier link, the named sub-field isolated by mint_47.
No P=NP/P!=NP claim.

## Verdict: CLOSED

`lean/FrontierB3bMint48.lean` (`FrontierB3bMint.Mint48`, imports only
`FrontierB3bMint47` + `Mathlib.Data.Nat.Choose.Sum` (Mathlib, not
cslib-frontier); kernel `EXIT=0`, 0 `sorryAx`, trio axioms only):

**Discharged (every reduction, no named field remaining).**
- `AW15_BinomDetOne_proved` — Mint47's `AW15_BinomDetOne`: for every
  window size `r` and shift `k`, the binomial matrix
  `binomMat r k i t = C(k+i, t)` over `ZMod 2` has an explicit right
  inverse (over `F₂`, invertible ⟺ `det = 1`). Proof by induction on
  the shift `k` through the Pascal step `M(k+1) = M(k) · U`
  (`binomMat_succ`, Pascal's rule `C(k+1+i,t) = C(k+i,t) + C(k+i,t-1)`):
  - base `M(0) = B`, `B i t = C(i,t)`, is its own inverse over `ZMod 2`
    (`hasRightInv_binomBase`): the `ℕ` identity
    `∑_{t<r} C(i,t)·C(t,j) = C(i,j)·2^(i-j)` for `j ≤ i`, else `0`
    (`choose_mul_sum_nat`, via `Nat.choose_mul` and
    `Nat.sum_range_choose`), which is `1` iff `i = j` mod 2 (the
    factor `2^(i-j)` vanishes mod 2 for `i > j`);
  - `U` (unit upper-bidiagonal Pascal matrix, 1s on diagonal and
    superdiagonal) has the all-ones upper triangular matrix as inverse
    (`hasRightInv_pascalU`): the `(i,j)` entry of the product is
    `[i ≤ j] + [i+1 ≤ j]` in `ZMod 2`, i.e. `1` iff `i = j`;
  - right inverses compose (`hasRightInv_mul`, via `matMul_assoc`),
    so every `M(k)` is right-invertible; the inverse is never needed
    in closed form.
- `interpEngine` — Mint46's `AW15_InterpEngine` (AW15 Lemma 3.1),
  discharged unconditionally by applying Mint47's
  `mint46_interpEngine_of_detOne` to the proved field.
- `windowPoly` — the `E_{L,c,s}` window indicator (degree `≤ 2w`),
  discharged unconditionally by applying Mint47's
  `exists_window_poly`.

Over `ℤ` the same factorization gives `det M(k) = ±1` (signed binomial
inverse of `B`, alternating inverse of `U`); that integer statement is
not separately formalized — the `F₂` inverse above is exactly the field
Mint47 named, and it is what the AW15 interpolation engine consumes.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-48 -Command "cd lean; lake env lean -R .
  FrontierB3bMint48.lean"` → `BUILD-END owner=mint-48 EXIT=0`,
  0 errors, 0 `sorryAx` (only deprecated-name linter warnings,
  harmless). Dependency olean built first the same way
  (`FrontierB3bMint47.lean`, EXIT=0).
- `#print axioms AW15_BinomDetOne_proved / interpEngine / windowPoly /
  hasRightInv_binomBase / hasRightInv_pascalU`: trio (`propext`,
  `Classical.choice`, `Quot.sound`); `mint48_verdict` axiom-free.
- No cslib-frontier import — cslib results restored as named
  hypotheses only (none needed; Mathlib choose lemmas only).

## Pathmap addendum

- Tier B open-field list (updated): Mint47's `AW15_BinomDetOne` is now
  **discharged** (Lemma 3.2 det-1 unimodularity of `C(k+i, t)`), and
  Mint46's `AW15_InterpEngine` is discharged unconditionally. The
  chain is `AW15_RecursiveConstruction → AW15_InterpEngine (discharged
  by Mint48) + AW15_SamplingConcentration`. Covering route remains
  refuted (Mint42).
- Next minimal step: the remaining named sub-fields of the AW15
  Thm 1.1 construction are Mint49's MGF machinery
  (`AW15_MGFBound` / `AW15_HoeffdingBound` / `AW15_ChernoffForm33`,
  which `AW15_SamplingConcentration` was reduced to by Mint49
  (PARTIAL); its calibration + per-bit plug are discharged).
- Sister files untouched (explicit-file commits only).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint46.AW15_RecursiveConstruction`
   (+ Mint49's MGF fields `AW15_MGFBound` / `AW15_HoeffdingBound` /
   `AW15_ChernoffForm33` in place of `AW15_SamplingConcentration`;
   `AW15_InterpEngine` and `AW15_BinomDetOne` discharged by Mint48).
   Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
