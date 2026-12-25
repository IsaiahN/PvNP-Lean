# Loop frontierb3b_mint_41: SETTLEMENT / FRONTIER-LINK — attempt cslib CTW composition for `RemainingField_SymmThresholdBits γ` — PARTIAL (subcube correction closed, whole cube blocked)

DECIDES: whether cslib-frontier's CTW chain (window polynomials →
`LayerRecursion` → `ListApproximation.eventually_exists_oneHotSum_listApprox`,
i.e. AW Lemma 5.1's construction developed) composes with Mint33's
discharged B1–B4 to inhabit Mint33's whole-cube per-bit field
`RemainingField_SymmThresholdBits γ` (and hence Mint27's
`MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` / mint_30's
bounded-output-weight CAPP).
HOURS: one separate Lean file (`lean/FrontierB3bMint41.lean`, namespace
`FrontierB3bMint.Mint41`, importing `FrontierB3bMint33` + cslib
`LayerRecursion`, `ListApproximation`, `SubcubeAdvice`) built via the
serialized slot (owner mint-41).
PRIOR CASE: mint_33 (Stage 73) discharged B1–B4 and capped the Alman–Williams
construction at exactly `RemainingField_SymmThresholdBits γ` (whole-cube
per-bit pointwise approximation, degree ≤ m^{1/2+γ}, (m+1)·err → 0).
`papers/cslib_scan_integrated.md` (MATH-LEVEL MATCHES) records the CTW chain
as the right theorem in weaker quantifiers (subcubes with free ≤
n^{2-δ/2}, m tied to n) and the final assembly absent.
ANALOGUE: cslib `eval_layerPoly_subcubeAdvice` is the `a(X,r)` advice
reduction to free coordinates — the same step AW 2015 does per subcube;
the window-polynomial degree step `totalDegree_layerPoly_le` matches
Mint33 B1 degree growth (K+1)·2w.
LIMIT: no P=NP claim, no P!=NP claim. Nothing is renamed as closed: the
whole-cube field remains open; the subcube-corrected field is named.

## Import

`CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang`:
- `LayerRecursion.layerPoly`, `totalDegree_layerPoly_le` (`(K+1)·2w`),
  `eval_layerPoly` (Layer Condition (4) ⇒ weight indicator);
- `WindowPolynomial.exists_window_poly`, `weightOn` (window width
  `D` ⇒ F₂-degree ≤ D);
- `ListApproximation.eventually_exists_oneHotSum_listApprox` (CTW Lemma
  5.1 existential core: 0<δ<4, m ≤ C·n^{5/2-δ}, degree ≤ n^{1-δ/6},
  error ≤ 2^{-n^{δ/500}} on subcubes with free ≤ n^{2-δ/2});
- `SubcubeAdvice.eval_layerPoly_subcubeAdvice` (advice reduction).
Module path resolved via the `cslib-frontier` Lake dependency in
`PvNP-Lean/lean/lakefile.toml`.

## Composition result

Mint33 B1–B4 are REUSED by quotation (`b1_rpow_mono`, `b1_hash`,
`b2_compose`, `b2_subst`, `b3_rs_tends`, `b4_tilde`, `b4_synthesis`)
— degree arithmetic, composition cost L·D, RS error (1/2)^k → 0,
union over m+1 bits, and wiring Mint33 ⇒ Mint27 Tilde ⇒ Mint32
corrected CAPP. The cslib degree/eval wrappers (`cslib_degree`,
`cslib_eval`) confirm the layer-recursion steps type-match.

The subcube-corrected field `RemainingField_SymmThresholdBits_subcube δ`
(restating the cslib conclusion with `MvPolynomial (Fin m) (ZMod 2)`
objects) is DISCHARGED by `subcube_of_cslib` (direct cslib import,
0<δ<4).

## Obstruction (precisely located)

Quantifier mismatch — whole cube vs subcube with m tied to n:
- Mint33 needs ∀ x on the WHOLE cube (ρ = empty) for unbounded m
  (∀ᶠ m in atTop, degree ≤ m^{1/2+γ}).
- cslib gives ∀ ρ with #ρ.free ≤ n^{2-δ/2} → ∀ x agreeing with ρ,
  for m ≤ C·n^{5/2-δ}.
- For ρ = empty, `free = univ` so #free = m
  (`free_empty_card`), and the cslib hypothesis is `m ≤ n^{2-δ/2}`
  (`empty_subcube_requires_bound`).
- For δ < 1 (so 5/2−δ > 2−δ/2), admissible m exceeding the free bound
  exist for all large n (`admissible_m_exceeds_free`, via
  `Real.eventually_rpow_add_const_le_rpow` + floor witness), so the
  empty subcube NEVER satisfies the hypothesis at those m
  (`wholeCube_obstruction`).
Hence no specialization of the cslib theorem yields the whole-cube
field. The summary `verdict_partial` records: subcube field closed,
whole-cube implication fails exactly at the empty-subcube free-bound
check. A second bridge (`MvPolynomial → PolyF2Gate (Fin m × Fin 2)` on
`oneHotVec`, `MvPolyToPolyF2GateBridge`) is NAMED, not discharged — but
the quantifier gap alone already blocks composition.

## Build receipt

- Dependency oleans: cslib `LayerRecursion` olean was missing; built
  via serialized slot (owner mint-41) before the file check.
- `lake env lean -R . FrontierB3bMint41.lean` (from `lean`) →
  `BUILD-END EXIT=0`, 0 errors, 0 sorryAx; `#print axioms` for
  `cslib_degree`, `cslib_eval`, `b1_rpow_mono`, `b1_hash`,
  `b2_compose`, `b2_subst`, `b3_rs_tends`, `b4_tilde`, `b4_synthesis`,
  `subcube_of_cslib`, `free_empty_card`,
  `empty_subcube_requires_bound`, `admissible_m_exceeds_free`,
  `wholeCube_obstruction`, `verdict_partial` all
  `[propext, Classical.choice, Quot.sound]`.

## Verdict

PARTIAL: subcube-corrected field closed by cslib composition
(`subcube_of_cslib`); reductions B1–B4 discharged by Mint33 quotation;
obstruction precisely located at the empty-subcube free-coordinate
quantifier (`m ≤ n^{2-δ/2}` vs `m ≤ C·n^{5/2-δ}` and vs unbounded m in
Mint33). Whole-cube `RemainingField_SymmThresholdBits γ` remains open;
no field is renamed as closed.

Updated Tier B open-field list:

- ~~`RemainingField_SymmThresholdBits_subcube δ`~~ — **CLOSED (mint_41)**:
  inhabited via cslib CTW import (`subcube_of_cslib`, 0<δ<4)
- `RemainingField_SymmThresholdBits γ` (whole cube) — still open (mint_33
  capped; mint_41 obstruction: empty-subcube free bound m ≤ n^{2-δ/2})
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — still open (mint_27;
  blocked by the same whole-cube quantifier via `b4_tilde` converse absent)
- `MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0` (mint_27/mint_30
  bounded-output-weight CAPP) — still open (same blocker)
- `MissingLemma_Thm45AvgCoverage ε` / `MissingLemma_Thm45PartitionSelection ε`
  — CLOSED unconditionally (mint_40, unchanged)
- `MissingLemma_SpectralLO` / `MissingLemma_LocalLimitLO` (+ `_restriction`) —
  still open (mint_35/37/38; NO-MATCH majorant form)
- `RemainingField_DNFThresholdWidth γ` — still open (mint_34)
- `RemainingField_FourierThresholdSpectrum γ` — still open (mint_36)
- Tier C `Tc0OpenHyp` — blocker, not inhabited (unchanged)

Pathmap addendum (this room): Tier B's Alman–Williams per-bit leaf splits —
subcube-corrected leaf closes DISCHARGED (CTW import); whole-cube leaf
remains BLOCKED at the empty-subcube free-bound quantifier, with B1–B4
wiring and MvPolynomial→PolyF2Gate bridge as the named residual steps.
No P=NP/P!=NP claim.
