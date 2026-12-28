# Pathmap addendum — Tier B mint_151 (`FrontierB3bMint151`)

Room: `frontierb3b_mint_151` (SETTLEMENT / FRONTIER-LINK, grounded, Step 7
OUTWARD/import). Landing: `lean/FrontierB3bMint151.lean` (28,601 bytes,
namespace `FrontierB3bMint.Mint151`, importing `FrontierB3bMint150` and the
five cslib-frontier CTW modules under
`CslibFrontier/Computability/Circuit/Boolean/Threshold/ChenTalWang/`).
Full record: `papers/loop_frontierb3b_mint_151.md`; build receipt:
`papers/build_receipt_mint_151.md`.

Change to the Tier B map (no route re-opened, no sliderule widened):

- Move 1 (OUTWARD / IMPORT): cslib's CTW Lemma 5.1
  (`eventually_exists_oneHotSum_listApprox`) and Thm 4.5 / layer / window
  machinery (`sum_nonForcedCount_sublistsOfLen_le`,
  `exists_good_kSubset_totalNonForced_le`,
  `totalNonForcedCount_findGoodPartition_le`, `totalDegree_layerPoly_le`,
  `exists_window_poly`) are imported verbatim in cslib's own subcube/advice
  shape (`CTWSourceTheorem151`, `ctwSourceTheorem151`,
  `CTWPartitionMachinery151`, `ctwPartitionMachinery151`), with trio axioms
  only on all attempt-3 checked declarations.
- Explicit bridges: B1 `mvPolyToGate` + `mvPolyToGate_eval` (final repair
  uncompiled) + `mvPolyToGate_degreeBound` (kernel trio), B2
  `dens_filter_eq_card_div_card_real` (`Finset.nnratCast_dens`, kernel trio),
  B3 `adviceToAchoice` + `card_filter_comp_equiv` (kernel trio). Resulting
  imported statement `CTWImportedGateShape151` preserves every cslib
  quantifier (`m ≤ C·n^(5/2−δ)`, `∀ρ` free ≤ n^(2−δ/2), `∃adv`,
  `dens ≤ 2^(−n^(δ/500))`); it does NOT close `RestrictedGate141`.
- Move 2 (SHAPE CHECK): `CTWShapeMatches151` (gate algebra, seed/advice
  indexing, filter/card-`Rr`, currency separation) vs `CTWShapeDisagrees151`
  (target-object non-identity `ctwTarget_ne_oneHotSumBits151` at `m=1`,
  `ctwNoDirectOneHotSumBitsIdentification151`,
  `ctwCannotDeliverRefutedField151`). Frontier-link requirement named as
  `FrontierLinkRequirement151 ε W0 :=
  Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0`. Named absence
  `CTWFrontierLinkImportAbsence151` BOOKED for this import frame; the
  frontier-link field itself stays OPEN (not refuted).
- Refusal BOOKED: `refusal_runtime_budget_151` (3/3 compile attempts used,
  final three repairs applied with NO fourth compile; no `EXIT=0` kernel
  receipt for the repaired file).

## Updated Tier B open-field list

1. `ExactHalfGateAbsence144` (= `CanonicalPanel143` ≡ `Pointwise143` ≡
   `RestrictedGate141` = `Mint150.TargetThrThrField150`) — **REFUTED** at the
   fixed sliderule by Mint149's kernel NO at `(68, 1/8, r68, 2)`,
   `Dfun89 68 (1/8) = 65`. `ctwCannotDeliverRefutedField151` confirms the
   imported CTW shape cannot deliver it; NOT re-litigated.
2. `ImportedFrontierAbsence150`, `BondExhaustion150` — carried, BOOKED in
   `closure(Γ)`.
3. `CTWFrontierLinkImportAbsence151` (NEW, BOOKED for this import frame) —
   CTW Lemma 5.1 imports cleanly in its own shape but cannot feed the
   frontier link's THR→THR requirement by direct specialization: unary
   one-hot weight indicator vs binary `oneHotSumBits` / transform poly gates,
   subcube `ρ` vs `GoodColumn`, `m ≤ C·n^(5/2−δ)` vs circuit-determined `m`,
   real per-poly degree bound vs uniform Nat `D`, `n`- vs `m`-indexed error.
   Reported, never averaged.
4. `refusal_runtime_budget_151` (NEW, BOOKED) — 3/3 compile attempts under
   the fixed 180 s cap; final three repairs uncompiled.
5. `FrontierLinkRequirement151` (= `Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded
   ε W0`), `Mint28.CAPP_ThrThr_depth2_conditional`,
   `Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`,
   `Mint28.Transfer_ThrThr_to_frontier` — carried, **OPEN**, not refuted.
6. `Mint25.MissingLemma_AlmanWilliamsPointwise ε`,
   `Mint33.RemainingField_SymmThresholdBits γ`,
   `Mint34.RemainingField_DNFThresholdWidth γ`,
   `Mint36.RemainingField_FourierThresholdSpectrum γ`,
   `Mint31.CorrectedPointwise`/`ChargedPointwise`, `Mint29.Tc0OpenHyp`,
   `Mint35/37/38` spectral/local-limit restriction fields — carried,
   NO-MATCH in `papers/cslib_scan_integrated.md` (except Mint26 MATCH discharged
   by Mint40), unchanged.
7. `ParametricCostAbsence148`, `SmallWindowDualRefutation149`, `WindowWidth125`
   numeric REFUTED, `ProductCoin143`, `Tc0OpenHyp` — carried.

Verdict: PARTIAL with named sub-field + `CTWFrontierLinkImportAbsence151` +
`refusal_runtime_budget_151`; kernel grade EXIT=0 NOT yet obtained for the
repaired file (partial trio-axiom receipts on attempt 3); no P=NP/P!=NP claim.
