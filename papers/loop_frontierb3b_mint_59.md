# Loop frontierb3b_mint_59: `AW15_AssemblyThreading_core` one-step (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — the one-step composed-family
correctness (`AW15_AssemblyThreading_core`, AW15 §3: sampling + NEAR selector +
interpolator threaded pointwise for the induction step), Mint57's single remaining
named field. No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `OneStepPointwiseLink59`

`lean/FrontierB3bMint59.lean` (`FrontierB3bMint.Mint59`; imports
`FrontierB3bMint57`, `FrontierB3bMint54`, `FrontierB3bMint48`; kernel `EXIT=0`,
0 `sorryAx`, trio axioms only: `propext`, `Classical.choice`, `Quot.sound`).

**The named sub-field.** `OneStepPointwiseLink59`: for every `n ≥ 10`, `j ≤ n`,
input `x`, there is a shared-randomness family `P` of bounded degree whose coins
split into a sampling-good set and a subfamily-good set — each bad on at most an
`ε/4` fraction — outside which the composed gate computes `thrBit j x` pointwise.
The AW15 §3 content (the sampled weight lands in the NEAR window, so selector +
interpolator recover the threshold bit, on the product coin space) is exactly
this link; the degree-sequence existence (`Dfun` of Mint57's core) is folded
into the `∃ D` degree bound. The full Mint57 core is *not* closed by this mint:
the pointwise link is its remaining genuine sub-step, and the `Dfun` recurrence
existence is only weakened to a bounded-degree existential here.

**Discharged in this mint (citable by name, `FrontierB3bMint.Mint59.*`).**

- (a) NEAR selector pointwise correctness on the window: `near_one59`
  (`A = 0, B = 1` ⇒ NEAR `= 1`), `near_zero_of_A59` (`A = 1` ⇒ `0`,
  `(1+1)·B = 0` over `ZMod 2`), `near_zero_of_B59` (`B = 0` ⇒ `0`),
  `near_selects_B59` (`A = 0` ⇒ NEAR `= B`) — all via Mint57's `nearEval57`
  (`(1+A)·B`), re-used by application.
- (b) Interpolation coefficient application per layer: `interp_apply59`
  (Mint48's unconditional `AW15_InterpEngine` — Mint47's `exists_window_poly`
  reduction applied to Mint48's proved `AW15_BinomDetOne`, i.e. the det-1
  invertibility input), `window_apply59` / `window_eval59` (the `E_{L,c,s}`
  window indicator, degree `≤ 2w`, unconditional via Mint48), `compDegree59`
  (Mint57's `nearCompDegree57` wiring: composed NEAR + interpolator degree
  `≤ 2D + r`) and `compDegreeWindow59` (`≤ 2D + 2w`).
- (c) Error additivity across the step (union bound): `union_bound59`
  (bad-coin fractions add), `good_fraction59` (good fraction `≥ 1 − (a+b)`),
  `oneStep_error59` (`ε/4 + ε/4 ≤ ε/2 < ε` — sampling tail plus recursive-call
  error, interpolation exact), `geom_tail59` / `tail_absorb59` (Mint46's
  `δ+δ/4+⋯ ≤ (4/3)δ < ε` tail), and the combined reduction
  `oneStep_of_link59`: pointwise link + additivity gives the `≥ 1 − ε`
  good fraction. Every reduction step is discharged; only the link is assumed.
- The Mint54 chain consumed by application (via Mint57's `recursive_of_core57`,
  not re-derived): `sharp59` (`sharpOfRecursive54`), `gamma59`
  (`sharpToGamma54`), `assembly59` (`assemblyOfRecursive54`), `tilde59`
  (`tildeOfRecursive54`), `synthesis59` (`synthesisOfRecursive54`).
- `mint59_verdict` — content-carrying record: selector, interpolation
  application, composed degree, and union-bound additivity are all discharged
  independently of the pointwise link.

**Definitional mismatches recorded, not hidden.**
(i) `OneStepPointwiseLink59` is stated per-`(j, x)` with an `∃ D` degree bound,
weaker than Mint57's core (which packages the `Dfun` recurrence + base families);
closing the link alone does not prove Mint57's core as stated. (ii) The link's
sampling-good / subfamily-good predicates are existential over the coins of `P`;
the product-coin encoding (`σ`-coins × subfamily coins) that produces them is
inside the link, not discharged. (iii) Sharp vs gamma shape unchanged (Mint46).

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-59 -Command "cd lean; lake env lean -R .
  FrontierB3bMint59.lean"` → `BUILD-END owner=mint-59 EXIT=0`,
  0 errors, 0 `sorryAx`, no warnings.
- Dependency oleans: `FrontierB3bMint57.olean` was missing; built via wrapper
  with `-o .lake/build/lib/lean/FrontierB3bMint57.olean`
  (`BUILD-END owner=mint-59 EXIT=0`, all trio axioms). All other deps
  (Mint54/52/51/49/48/46/…) present. No cslib-frontier import; only in-repo
  Mint oleans + Mathlib.
- `#print axioms` (14): trio (`propext`, `Classical.choice`, `Quot.sound`);
  no `sorryAx`.
- Sister files untouched (explicit-file commits only; pre-existing modified /
  untracked sister files left alone, incl. Mint58 and mint_58 paper). No
  `.olean` committed (build artifacts under `.lake/`).

## Pathmap addendum

- Tier B open-field list (updated): mint_59 discharges all three reduction
  groups around the AW15 one-step (NEAR selector, interpolation application,
  union-bound additivity) and isolates the remaining genuine sub-step as
  `Mint59.OneStepPointwiseLink59` — the pointwise link that the composed gate
  computes `thrBit` outside the sampling-bad and subfamily-bad coin sets.
  Mint57's `AW15_AssemblyThreading_core` remains open in its full form
  (`Dfun` recurrence + base families + link); this mint is strictly a
  reduction-discharge, not a closure. `AW15_InterpEngine` **closed** (mint_48),
  `AW15_SamplingConcentration` **closed for all `n`** (mint_57), threading
  induction **discharged** (mint_57), one-step reductions **discharged** (mint_59).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to `Mint59.OneStepPointwiseLink59` (pointwise
   link) plus Mint57's `AW15_AssemblyThreading_core` full form (`Dfun`
   recurrence + base families; `AW15_InterpEngine` closed in mint_48,
   `AW15_SamplingConcentration` closed for all `n` in mint_57, threading
   induction discharged in mint_57, one-step reductions discharged in mint_59).
   Covering route refuted (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
