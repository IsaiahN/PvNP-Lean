# Loop frontierb3b_mint_30: conditional CAPP witness attempt (Tier B)

## Verdict: PARTIAL — exact named remaining field

`lean/FrontierB3bMint30.lean` (namespace `FrontierB3bMint.Mint30`, imports
`FrontierB3bMint28` and `FrontierB3bMint29`, existing files untouched) attempts
the witness for `Mint28.CAPP_ThrThr_depth2_conditional γ ε h1hot hltf`.

### What is discharged (D)

- **Bounded-output-weight CAPP, unconditionally from `h1hot`.**
  `capp_boundedOutWeight_of_1hot`: for `0<ε<1`, `0<γ<ε/24`, universal `W0`,
  `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` gives the CAPP body for
  circuits with `BoundedOutWeightCircuit C W0`, via Mint27's
  `almanWilliamsPointwiseOutBounded_of_1hotSUMTilde` (slot reduction
  `m = B·W0`, literal substitution, `L = clog 2 (m+1)` composition at degree
  `2·L·D0 ≤ n^{1-ε/6}`; error sequence `2·errProb (B·W0)`).
- **Unbounded → CAPP reduction.**
  `capp_of_remainingField` / `capp_of_pointwise`: Mint25's paper-faithful
  pointwise engine `MissingLemma_AlmanWilliamsPointwise ε` implies mint-28's
  conditional CAPP (bodies identical; the two engines are dummy parameters).
- **Thm 4.5 side.**
  `thm45PartitionSelection_of_hltf` (Mint26 reduction) and
  `thm45PartitionSelection_bounded_unconditional` (Mint26 universal-`W0`
  discharged unconditionally).
- **Synthesis wiring.**
  `synthesis_of_remainingField`: the named field closes mint-29's
  `synthesis_conditional_depth2_frontier`.

### Remaining gap (O, CAPPED)

`RemainingField_AlmanWilliamsPointwise_unboundedOut ε :=
Mint25.MissingLemma_AlmanWilliamsPointwise ε` (ε-generic;
mint-28's `MissingLemma_AlmanWilliamsPointwise_unbounded` is its `ε=0.5`
instance, `remainingField_05_eq_mint28_unbounded`). CAPP for circuits with
arbitrary `Int` output weights is NOT inhabited from `h1hot` alone: with
`W0(C)` depending on `C`, the slot count `m = B·W0(C)` is unbounded in `n`,
so Mint27's degree arithmetic `2·L·m^{1/2+γ} ≤ n^{1-ε/6}` breaks. No
paper-over, no `True`-trivial.

## Build receipt

- Wrapper owner `mint-30`:
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-30 -Command "cd PvNP-Lean/lean; lake env lean -R . FrontierB3bMint30.lean"`
  after building `FrontierB3bMint29.olean` (missing) via
  `lake env lean -R . -o ./.lake/build/lib/lean/FrontierB3bMint29.olean FrontierB3bMint29.lean`.
- `BUILD-END owner=mint-30 EXIT=0`, 0 `sorryAx`, trio axioms
  `[propext, Classical.choice, Quot.sound]` for all six `#print axioms`
  entries (`capp_boundedOutWeight_of_1hot`, `capp_of_remainingField`,
  `capp_of_pointwise`, `thm45PartitionSelection_of_hltf`,
  `synthesis_of_remainingField`, `thm45PartitionSelection_bounded_unconditional`).

## Tier B open-field list (updated)

1. `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped Õ(√m)
2. `MissingLemma_AlmanWilliamsPointwise ε` — unbounded output weights, named (this mint)
3. `MissingLemma_LTFWeightIndepRestriction` — cited, capped
4. `dial_46` pipeline — DONE `6cdc6b92` (restriction fails at depth≥3; depth-2 live via CTW/Nag)

No P=NP/P!=NP claim.
