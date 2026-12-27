# Loop frontierb3b_mint_69: `UniformGluing68` attempt (Tier B)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint68's remaining named
step: the pointwise-to-uniform family-choice swap (`UniformGluing68`),
the last AW-side named step. No P=NP/P!=NP claim.

## Verdict: CLOSED (option (a) — construction, no named field remaining)

`lean/FrontierB3bMint69.lean` (`FrontierB3bMint.Mint69`; imports
`FrontierB3bMint68`, `FrontierB3bMint48`, `FrontierB3bMint47`,
`FrontierB3bMint51`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms only:
`propext`, `Classical.choice`, `Quot.sound`).

**What was discharged.**

- (gluing construction): `uniform_gluing69` : Mint68's
  `UniformGluing68` holds unconditionally — and its pointwise
  antecedent is never used. The uniform family is built directly by
  exact interpolation of `thrBit` on the *full* weight range:
  `thr_gate69` gives, for every `n, j`, a single `x`-independent gate
  `G : PolyF2Gate (Fin n × Fin 2)` with `G.DegreeBound n` and
  `G.eval (oneHotVec x) = Mint43.thrBit j x` for *every* `x` (not
  only on window-good coins). The uniform family is `P σ j := G_j`,
  `D := n` (`uniform_exact69`); on window-good coins its error is
  `0 ≤ ε`, so window-good error is preserved.
- **Why the full range `[0, n]` works:** Mint46's
  `AW15_InterpEngine` is stated only for windows `[k, k+r)` with
  `k + r ≤ n`, which cannot cover the top weight `n` from `k = 0`.
  But Mint47's discharged proof of that engine never uses the
  `k + r ≤ n` hypothesis (`intro n r k hr _hk c`): the
  binomial-system reduction (`Mint47.exists_interpCoeffs`, via
  Mint48's proved `AW15_BinomDetOne`) and the Window evaluation
  identity (`Mint47.windowGate_interp`) are valid for any window.
  Taking `r = n + 1`, `k = 0`, `c i = [j ≤ i]` covers every
  attainable weight `0 ≤ weight x ≤ n` (`Mint51.weight_le_n`), with
  degree `r − 1 = n` (`Mint47.degreeBound_windowGate`). No
  weight-`n` indicator correction is needed.
- (diagnostic — the antecedent is vacuous): `pointwise_antecedent_trivial69`
  proves the per-`(j,x)` antecedent of `UniformGluing68` for *any*
  target, by the `x`-dependent constant gate (`gateZero`/`gateOne`,
  degree `0`). Hence the "swap" is not an implication in which
  Mint67's field does the work: `UniformGluing68` is equivalent to
  the uniform statement itself, and that statement is what is
  discharged here by exact interpolation. The corrected quantifier
  is `uniform_exact69`'s `∃ P D, ∀ j x σ, …`, built explicitly
  rather than swapped into existence. This also records why Mint68's
  note (the weakened form is trivially satisfiable per `(j,x)`)
  transfers no strength to the uniform form.
- (unconditional upgrade): `uniform_window_filter69` —
  `Mint68.UniformWindowFilter68` with no hypothesis.
- (downstream re-exports, discharged by application to Mint68):
  `sampled_weight_stability69`, `composed_degree69` (explicit
  `2*(2n) + 2n`), `product_degree69` (same `D` on
  `Fin Rs × Fin Rt` coins), `product_preserved69` (product-space
  error additivity), `uniform_to_good_allx69` (uniform `∀ x` good
  fraction `≥ 1 − ε`), `synthesis_threading69` (Mint32 corrected
  CAPP from Mint54 `AW15_AssemblyThreading`). `mint69_verdict` is
  content-carrying (exact uniform gate + gluing + unconditional
  uniform window filter), not `True`.

**Scope note.** `UniformWindowFilter68` as formalized asks for a
degree bound `D` in an existential (here `D = n`) and correctness
only on window-good coins; the exact all-`x` computation proved
here is stronger than that statement, and makes no claim about the
AW15 degree budget `O(√(n log 1/ε))`. No `UniformGluingSwap69`
field is introduced, because the swap is discharged by an explicit
construction rather than assumed.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-69 -Command "cd lean; lake env lean -R .
  FrontierB3bMint69.lean"` (workdir `PvNP-Lean/lean`) →
  `BUILD-END owner=mint-69 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: the import chain oleans for Mint54–Mint67 were
  mostly already in `.lake/build/lib/lean/`; `FrontierB3bMint68.olean`
  was missing and was built first with the same wrapper command plus
  `-o .lake/build/lib/lean/FrontierB3bMint68.olean` (`EXIT=0`).
  Sister files (incl. the sister-modified `FrontierB3bMint41.lean`)
  were not built or edited, and no `.olean` is committed.
- `#print axioms` (12 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_69 discharges
  `Mint68.UniformGluing68` by an explicit exact-interpolation
  construction (`thr_gate69`: degree-`≤ n` gate computing `thrBit`
  on every `x`), hence `Mint68.UniformWindowFilter68`
  unconditionally; the pointwise antecedent is separately proved
  vacuous (`pointwise_antecedent_trivial69`). `AW15_InterpEngine`
  **closed** (mint_48), `AW15_SamplingConcentration` **closed for
  all `n`** (mint_57), threading induction **discharged** (mint_57),
  one-step reductions **discharged** (mint_59), product encoding +
  selector panel + link reduction **discharged** (mint_63),
  sampled-window analytic tail **discharged** (mint_65), every
  reduction around the pointwise window link **discharged** (mint_66),
  window-filter restriction reductions + degree accounting
  **discharged** (mint_67), sampled-weight stability + conditional
  uniform upgrade **discharged** (mint_68), uniform gluing
  **discharged** (mint_69).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   direct AW15 route: reduced to Mint57's
   `AW15_AssemblyThreading_core` full form (`Dfun` recurrence + base
   families). The AW-side named step `Mint68.UniformGluing68` is
   **closed** (mint_69, by exact interpolation at degree `n` — see
   the scope note above); the remaining strength in the assembly
   core is therefore the `Dfun`/base-family recurrence at the AW15
   degree budget, which as formalized is no longer carried by any
   single named field in Mint63–Mint69. Covering route refuted
   (Mint42).
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
