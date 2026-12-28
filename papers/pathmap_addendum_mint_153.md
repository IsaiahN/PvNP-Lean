# Pathmap addendum — Tier B mint_153 (`FrontierB3bMint153`)

Room: `frontierb3b_mint_153` (SETTLEMENT / GENERATIVE, Tier B, grounded). Landing: `lean/FrontierB3bMint153.lean` (20,721 bytes, namespace `FrontierB3bMint.Mint153`, importing only `FrontierB3bMint152`). Full record: `papers/loop_frontierb3b_mint_153.md`; build receipt: `papers/build_receipt_mint_153.md`.

Change to the Tier B map (no route re-opened, no sliderule widened):

- **Move 1 (UNBUNDLE / NEW-BOND, DISCHARGED EXIT=0):** `instDelta153 γ = min(γ/4, 1/2)`, `instExp153 γ = 1/2 + δ/4`, `instN153 γ m = ⌈(m:ℝ)^(instExp153 γ)⌉₊`. Four independent receipts: `G1WholeCube153` (`#(PartialAssignment.empty).free = m`), `G2Parameter153` (`instN153_tendsto` + `m ≤ 1·n^(5/2−δ)` + `m ≤ n^(2−δ/2)` eventually), `G3Degree153` (`n^(1−δ/6) ≤ m^(1/2+γ)` eventually, via `instN153_upper` and `2 ≤ m^(γ/2)`), `G4Error153` (`2^(−n^(δ/500)) → 0`). Packaged as `frontierShapeInstantiation153 : ∀ γ > 0, FrontierShapeInstantiation152 γ`.
- **Move 2 (IMPORT-OR-ABSENCE, DISCHARGED EXIT=0):** `not_frontierShapeAbsence153 : ¬ FrontierShapeAbsence153` REFUTES the absence-on-this-frame hypothesis. `oneHotSUMPointwiseTilde153 : ∀ γ > 0, Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` and `ctwUnconditionalFrontierTransfer153 : ∀ {ε γ} (W0), 0<ε → ε<1 → 0<γ → γ<ε/24 → Mint152.FrontierLinkRequirement152 ε W0` deliver the frontier-link THR→THR engine unconditionally within `closure(Γ)`. Description price (`D ≤ m^(1/2+γ)`) and action/list price (`Rr`, `Aa`, `card/Rr`) stay separated; Mint150/Mint151/Mint152 booked disagreements remain reported unchanged, never averaged.
- **Refusal BOOKED:** `refusal_runtime_budget_153` (3/3 room compile attempts used under the fixed 180 s cap with verified `lean`-PID kills; final repairs applied with NO fourth room compile; main-session verification outside the room sliderule returned `EXIT=0`, 0 `sorryAx`, trio axioms only).

## Updated Tier B open-field list

1. `ExactHalfGateAbsence144` (= `CanonicalPanel143` ≡ `Pointwise143` ≡ `RestrictedGate141` = `Mint150.TargetThrThrField150`) — **REFUTED** at the fixed sliderule by Mint149's kernel NO at `(68, 1/8, r68, 2)`, `Dfun89 68 (1/8) = 65`. Neither CTW import frame delivers it; NOT re-litigated.
2. `ImportedFrontierAbsence150`, `BondExhaustion150` — carried, BOOKED in `closure(Γ)`.
3. `CTWFrontierLinkImportAbsence151` — carried, BOOKED for Mint151's unary import frame (target-object sub-field removed by Mint152).
4. `CTWBinaryFrontierLinkAbsence152` — **RESOLVED for its stated conditional-absence content**: the four conditions of `FrontierShapeInstantiation152 γ` that cslib did not supply are now discharged unconditionally by `frontierShapeInstantiation153`, and `FrontierShapeAbsence153` is REFUTED. The booking is retained in the historical closure ledger as superseded for the instantiation sub-field; `ctwBinaryLift_cannotDeliverRefutedField152` still stands.
5. `FrontierLinkRequirement151` (= `Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0`), `Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — **DISCHARGED UNCONDITIONALLY** by `ctwUnconditionalFrontierTransfer153` and `oneHotSUMPointwiseTilde153` (kernel EXIT=0, trio axioms only), within `closure(Γ)`.
6. `Mint28.CAPP_ThrThr_depth2_conditional`, `Mint28.Transfer_ThrThr_to_frontier` — carried, **OPEN**: their `h1hot` hypothesis is now unconditionally inhabited, but their conditional assembly/transfer is not promoted to an unconditional theorem here.
7. `Mint25.MissingLemma_AlmanWilliamsPointwise ε` (unbounded output weights), `Mint33.RemainingField_SymmThresholdBits γ`, `Mint34.RemainingField_DNFThresholdWidth γ`, `Mint36.RemainingField_FourierThresholdSpectrum γ`, `Mint31.CorrectedPointwise`/`ChargedPointwise`, `Mint29.Tc0OpenHyp`, `Mint35/37/38` spectral/local-limit restriction fields — carried, NO-MATCH in `papers/cslib_scan_integrated.md` (except Mint26 MATCH discharged by Mint40), unchanged.
8. `ParametricCostAbsence148`, `SmallWindowDualRefutation149`, `WindowWidth125` numeric REFUTED, `ProductCoin143` — carried.
9. `refusal_runtime_budget_153` (NEW, BOOKED) — 3/3 room compile attempts under the fixed 180 s cap; final repairs applied with NO fourth room compile; main-session verification `EXIT=0` outside the room sliderule.

Verdict: **CLOSED** (G1–G4 discharged unconditionally; `FrontierShapeAbsence153` REFUTED; frontier-link THR→THR requirement delivered) + `refusal_runtime_budget_153`; no P=NP/P!=NP claim.
