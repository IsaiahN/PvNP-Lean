# Loop frontierb3b_mint_57: `AW15_AssemblyThreading` formalization (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — formalize the threading step
`AW15_AssemblyThreading` (AW15 §3 inductive gate-family construction:
sample + NEAR + interpolator composed, induction on `n`, including
`10 ∣ n` removal), Mint54's single remaining named field. No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `AW15_AssemblyThreading_core`

`lean/FrontierB3bMint57.lean` (`FrontierB3bMint.Mint57`; imports
`FrontierB3bMint54`, `FrontierB3bMint52`, `FrontierB3bMint51`,
`FrontierB3bMint49`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms only:
`propext`, `Classical.choice`, `Quot.sound`).

**The named core.** `AW15_AssemblyThreading_core`: existence of the degree
sequence `Dfun` satisfying the AW15 recurrence
`Dfun n ε ≤ 3·Dfun (n/10) (ε/4) + C·√(n·(ln(1/ε)+30))` and base bounds,
exact base families for `n < 10`, and the one-step composed family: from a
correct family at `n/10` (error `ε/4`, degree `≤ Dfun (n/10) (ε/4)`) a
correct shared-randomness family at `n` (error `ε`, degree `≤ Dfun n ε`).
The step's correctness calculation (sampling tail + NEAR window + exact
interpolation + error series `δ+δ/4+⋯ ≤ (4/3)δ < ε`, threaded pointwise) is
the genuine sub-step exceeding this loop; its ingredients are discharged.
The core is stated for all `n ≥ 10`, strictly stronger than the `∀ᶠ n`
clause of `Mint46.AW15_RecursiveConstruction` — no converse is claimed.

**Discharged in this mint (citable by name, `FrontierB3bMint.Mint57.*`).**

- `sampling57_all_n` — **the `10 ∣ n` removal**: with `s = ⌈n/10⌉ = (n+9)/10`
  (`ceilDiv10`, `ceilDiv10_ge`, `ceilDiv10_pos`), the AW15 sampling
  concentration holds for *every* `n ≥ 10`:
  `2·s·d² = 20·s·ln(1/ε)/n ≥ 2·ln(1/ε)` since `s ≥ n/10`, so the Hoeffding
  tail is `≤ exp(-2 ln(1/ε)) = ε² ≤ ε/4`. Via `hoeffding57`
  (unconditional `Mint49.AW15_HoeffdingBound` from Mint52's Bernoulli MGF
  through Mint51's `markov_chernoff`). Mint49–52 needed `10 ∣ n` only
  because they used `s = n/10`; rounding the sample size *up* removes it.
- `sampling57_recovers_dvd` — for `10 ∣ n`, `⌈n/10⌉ = n/10`
  (`ceilDiv10_eq_of_dvd`), so `sampling57_all_n` is exactly Mint52's
  statement there.
- `degree_closed_form57` — degree-recursion closed form with the closing
  inequality *discharged* by `Mint46.closing_ineq` (`K = 200·C`); Mint54's
  version assumed `hClose` as a hypothesis.
- `interpDegree57`, `nearCompDegree57`, `nearEval57` — one-step
  composition arithmetic: interpolator degree `< r` (Mint48, unconditional),
  NEAR selector degree `≤ 2D` (Mint46), composed `gateMul` degree
  `≤ 2D + r` (Mint27), NEAR eval `(1+A)·B`.
- `families_of_core57`, `recursive_of_core57` — **the threading induction**:
  strong induction on `n` (base `n < 10`, step at `n/10 < n`, error `ε/4`)
  threading the one-step core into `∀ n` gate families, hence
  `Mint46.AW15_RecursiveConstruction`. Needs no divisibility.
- `sharp_of_core57`, `gamma_of_core57`, `assembly_of_core57`,
  `tilde_of_core57`, `synthesis_of_core57` — the Mint54 chain
  (sharp → gamma → whole-cube → Tilde → Mint32 corrected CAPP
  `CAPP_ThrThr_depth2_corrected`) conditional on the core.
- `mint57_verdict` — content-carrying record: `10 ∣ n` removal and the
  threading induction are both discharged independently of the core's
  one-step correctness clause.

**Definitional mismatches recorded, not hidden.**
(i) Mint54's `AW15_AssemblyThreading` lumped the `10 ∣ n` removal into the
assembly step; it is now separated and discharged — the core no longer
needs it. (ii) The core (all `n ≥ 10`) is stronger than
`AW15_RecursiveConstruction`'s `∀ᶠ n` families clause; the induction
recovers the `∀ᶠ` form. (iii) Sharp vs gamma shape unchanged (Mint46).

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-57 -Command "cd lean; lake env lean -R .
  FrontierB3bMint57.lean"` → `BUILD-END owner=mint-57 EXIT=0`,
  0 errors, 0 `sorryAx`, no warnings.
- Dependency oleans: all present under `lean/.lake/build/lib/lean/` except
  `FrontierB3bMint54.olean`; built via wrapper with `-o
  .lake/build/lib/lean/FrontierB3bMint54.olean`
  (`BUILD-END owner=mint-57 EXIT=0`, all trio axioms). No
  cslib-frontier import; only in-repo Mint oleans + Mathlib.
- `#print axioms` (9): trio (`propext`, `Classical.choice`, `Quot.sound`);
  no `sorryAx`.
- Sister files untouched (explicit-file commits only; pre-existing
  modified/untracked sister files left alone). No `.olean` committed
  (build artifacts under `.lake/`).

## Pathmap addendum

- Tier B open-field list (updated): mint_57 splits Mint54's single field
  `AW15_AssemblyThreading` into a discharged `10 ∣ n` removal
  (`sampling57_all_n`, all `n ≥ 10` via `s = ⌈n/10⌉`) plus a discharged
  threading induction (`recursive_of_core57`), leaving exactly one named
  field, `Mint57.AW15_AssemblyThreading_core` — the one-step composed-family
  correctness. `AW15_InterpEngine` **closed** (mint_48),
  `AW15_SamplingConcentration` now **closed for all `n`** (was `10 ∣ n`
  only, mint_52/57).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint57.AW15_AssemblyThreading_core`
   (one-step composed family; `AW15_InterpEngine` closed in mint_48,
   `AW15_SamplingConcentration` closed for all `n` in mint_57, threading
   induction discharged in mint_57). Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
