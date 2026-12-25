# Loop frontierb3b_mint_43: whole-cube assembly via AW15 direct construction (threshold decomposition)

Scope: Tier B frontier link, final assembly step — **direct AW15
formalization**, not the covering route refuted in Mint42. No
P=NP/P!=NP claim.

## Verdict: PARTIAL (direct AW15 route discharged to one named AW15 Thm 1.1 field)

`lean/FrontierB3bMint43.lean` (`FrontierB3bMint.Mint43`, imports
`FrontierB3bMint42`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms only):

- **AW15's actual construction (Alman–Williams 2015, Thm 1.2 §3.1).**
  Every symmetric Boolean function is an integer combination of
  threshold functions `TH_{i/n}(x) = [|x| ≥ i]` with signs `±1` at its
  transitions along the Hamming-weight axis. Over `F₂`, `-1 ≡ 1`, so a
  symmetric bit is the **XOR of the thresholds at its transition
  weights** — formalized and discharged as `seq_eq_transSum` (any
  `0/1` sequence with `b 0 = 0` is the `F₂`-sum of its transition
  indicators, induction on the weight; step `bit_step`) and
  `bitZ_eq_sum_thr` (the `k`-th bit of `oneHotSumBits` is this XOR of
  thresholds `thrBit (j+1) x = [|x| ≥ j+1]` over its `≤ m` transition
  weights).
- **Discharged composition.** `bitGate` (the `F₂`-sum, via
  `gateFinSum`, of the shared-randomness threshold approximators at
  the transition weights) has eval `eval_bitGate` and degree
  `deg_bitGate` (unchanged `D` — XOR of monomial lists takes `max`
  degree). The AW15 `NEAR_{θ,δ}` product composition is discharged as
  `deg_nearGate` (degree `≤ 2D` over `F₂`, where `(1-A)·B = (1+A)·B`
  on `0/1` values).
- **Main reduction (discharged).** `symmThresholdBits_of_AW15`: given
  AW15 Thm 1.1 threshold approximators with a **shared** seed index
  `r` across all thresholds (the coupling AW15 §3.1 needs — same
  sampled subvectors at every recursion layer), the bad-seed set for
  sum bit `k` is covered by the union of the bad-seed sets of its
  `≤ m` transition thresholds; hence per-bit error `≤ m · err m`
  pointwise on the **whole cube**, and `(m+1)·(m·err m) → 0` by squeeze
  against the assumed `(m+1)²·err m → 0`. No subcube covering is used.
- **NAMED FIELD (not discharged, uninhabited, no instance claimed):**
  `AW15_ThresholdProbPoly γ` — AW15 Thm 1.1 exactly: shared-randomness
  probabilistic polynomials for every threshold `TH_{j+1}` on `m`
  bits, pointwise on the whole cube, degree `≤ m^{1/2+γ}`, error
  budget `(m+1)²·err m → 0`. AW15's proof of this engine
  (recursive sampling of a `1/10` subvector, exact interpolation
  `A_{n,θ,g}` of degree `O(√(n log 1/ε))` on the near-threshold
  window, `NEAR` as a product of two threshold draws, Chernoff
  concentration of the sampled weight) is the one remaining cited
  step; it exceeds this loop's one-loop budget (recursive
  construction + interpolation existence + concentration).
- **Wiring (discharged).** `wholeCubeAssembly_of_AW15`
  (`Mint42.RemainingField_WholeCubeAssembly`), `tilde_of_AW15`
  (Mint27 Tilde engine via `Mint33.tilde_of_remainingField`),
  `synthesis_of_AW15` (Mint32's corrected CAPP via
  `Mint33.synthesis_from_remainingField`).

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-43 -Command "cd lean; lake env lean -R .
  FrontierB3bMint43.lean"`
- Dependency olean built first (was missing): `FrontierB3bMint42.olean`
  via `lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint42.olean
  FrontierB3bMint42.lean` (`EXIT=0`).
- `BUILD-END owner=mint-43 EXIT=0`, 0 `sorryAx`; `#print axioms
  symmThresholdBits_of_AW15` / `mint43_verdict`: trio
  (`propext`, `Classical.choice`, `Quot.sound`) / axiom-free.
- No cslib import (oleans take hours to build here) — cslib results
  restored as named hypotheses only.

## Pathmap addendum

- Tier B open-field list (updated): item 1 (`RemainingField_SymmThresholdBits γ`
  / `RemainingField_WholeCubeAssembly`) is now **PARTIAL via the direct
  AW15 route** — reduced to the single named field
  `Mint43.AW15_ThresholdProbPoly γ` (AW15 Thm 1.1, shared-randomness
  thresholds, whole cube). The covering route remains refuted (Mint42).
- Next minimal step: discharge `AW15_ThresholdProbPoly` — i.e.
  formalize AW15 Thm 1.1's recursive threshold construction
  (interpolation `A_{n,θ,g}` existence + sampled-weight concentration
  + degree/error recursion), or import a cslib AW15 formalization if
  one lands.
- Sister files untouched (explicit-file commits only).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint43.AW15_ThresholdProbPoly γ`
   (AW15 Thm 1.1). Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
