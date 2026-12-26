# Loop frontierb3b_mint_47: AW15 Lemma 3.1 window interpolation engine (`AW15_InterpEngine`)

Scope: Tier B frontier link, first named sub-field of the AW15 Thm 1.1
construction. No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `AW15_BinomDetOne`

`lean/FrontierB3bMint47.lean` (`FrontierB3bMint.Mint47`, imports only
`FrontierB3bMint46`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms only):

**Discharged (every reduction).**
- `elemSymmGate L t` — the elementary symmetric gate `e_t` in the one-hot
  variables over `L`, with exact degree (`degreeBound_elemSymmGate`:
  every monomial has card `t`) and the evaluation identity
  `e_t(x) = C(weightOn L x, t)` in `ZMod 2` (`eval_elemSymmGate`, via the
  count of `t`-subsets of the support of `x` in `L`).
- `windowGate L a = ∑_t a_t · e_t` — exact degree accounting
  (`degreeBound_windowGate`: `DegreeBound (r−1)`, i.e. every monomial
  card `< r`) and the evaluation identity
  `E_a(x) = ∑_t a_t · C(weightOn L x, t)` (`eval_windowGate`).
- `exists_interpCoeffs` — finite matrix algebra over `ZMod 2`: an inverse
  of the binomial matrix `binomMat r k i t = C(k+i, t)` applied to `c`
  gives coefficients with `∑_t C(k+i, t) · a_t = c i`. This is the
  discharged use of det-1 unimodularity; no determinant machinery is
  re-derived.
- `windowGate_interp` / `mint46_interpEngine_of_detOne` — the window
  evaluation identity on `[k, k+r)`, hence `AW15_BinomDetOne ⇒`
  Mint46's `AW15_InterpEngine` (Lemma 3.1 in gate form).
- `exists_window_poly` (`E_{L,c,s}`) — for a window of radius `w` around
  `c0` and target `s`, a gate of degree `≤ 2w` (`DegreeBound (2*w)`)
  computing the indicator of `weightOn L x = s` on the window
  `c0−w ≤ weightOn L x ≤ c0+w`. The degree bound is proved, not refuted.

**Named sub-field (not discharged).** `AW15_BinomDetOne` — AW15 Lemma 3.2
det-1 unimodularity of the binomial matrix (explicit inverse over
`ZMod 2`; over `F₂`, invertible ⟺ `det = 1`). AW15's integer
Vandermonde proof (`det = ±1` over `ℤ`) exceeds this loop's budget;
the field is uninhabited, no instance claimed. The degree bound `≤ 2w`
is therefore conditional on this field, not claimed unconditionally.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-47 -Command "cd lean; lake env lean -R .
  FrontierB3bMint47.lean"` → `BUILD-END owner=mint-47 EXIT=0`,
  0 errors, 0 `sorryAx` (2 deprecated-name linter warnings, harmless).
- `#print axioms mint46_interpEngine_of_detOne / exists_window_poly /
  eval_elemSymmGate / eval_windowGate / degreeBound_windowGate /
  exists_interpCoeffs`: trio (`propext`, `Classical.choice`,
  `Quot.sound`); `mint47_verdict` axiom-free.
- No cslib import — cslib results restored as named hypotheses only.

## Pathmap addendum

- Tier B open-field list (updated): Mint46's `AW15_InterpEngine` is now
  discharged *modulo* `Mint47.AW15_BinomDetOne` (Lemma 3.2 det-1
  unimodularity of `C(k+i, t)`); the chain is
  `AW15_RecursiveConstruction → (AW15_InterpEngine := AW15_BinomDetOne)
  + AW15_SamplingConcentration`. Covering route remains refuted (Mint42).
- Next minimal step: discharge `AW15_BinomDetOne` (integer binomial
  unimodularity, Lemma 3.2) or `AW15_SamplingConcentration` (Hoeffding,
  Lemmas 3.3–3.4).
- Sister files untouched (explicit-file commits only).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint46.AW15_RecursiveConstruction`
   (+ `Mint47.AW15_BinomDetOne` in place of `AW15_InterpEngine`, and
   `AW15_SamplingConcentration`). Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
