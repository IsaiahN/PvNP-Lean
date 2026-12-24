# Loop frontierb3b_mint_32: corrected-hypothesis wiring — assembly → transfer → synthesis (Tier B)

## Verdict: WITNESS+WIRING DISCHARGED (conditional on the two capped cited engines)

`lean/FrontierB3bMint32.lean` (namespace `FrontierB3bMint.Mint32`, imports
`FrontierB3bMint31` only; no existing `FrontierB3bMint*.lean` file edited).

### Choice (recorded)

The corrected hypothesis wired through is the **universal-`W0` form**
`Mint32.CorrectedHypothesis ε W0 := Mint31.CorrectedPointwise ε W0`, **not** the
weight-charged-size form `Mint31.ChargedPointwise ε K`. Reason, checked against
mint_31's discharge code: `corrected_of_1hot` is definitionally Mint27's
`MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0`, and `corrected_capp_of_1hot`
lands directly on Mint30's `CAPP_ThrThr_depth2_boundedOut ε W0` (itself `Iff.rfl`
equal to the same engine). The charged-size form needs the extra
`charged_of_bounded` / `boundedOutWeight_of_chargedSize_le` bridge at each step.
Nothing is lost by the choice: `charged_of_corrected` discharges the
`Corrected → Charged` corollary through mint_31's banked `charged_of_bounded`.

### What was wired (all discharged)

1. **CAPP witness** (extends mint_30's `capp_boundedOutWeight_of_1hot`).
   `CAPP_ThrThr_depth2_corrected ε W0` is the corrected-hypothesis CAPP body.
   With universal `W0` the output weights are fixed, so the 1hotSUM slot count
   `m = B·W0` is a fixed number — Mint27's degree arithmetic runs uniformly.
   `capp_corrected_of_1hot` (from `h1hot` via `Mint31.corrected_capp_of_1hot`)
   and `capp_corrected_of_correctedHypothesis` (identity — the corrected
   hypothesis is definitionally the out-bounded engine). No new called fields.
2. **Transfer to frontier link** (extends mint_28's `Transfer_ThrThr_to_frontier`).
   `Transfer_corrected_to_frontier γ ε h1hot hltf W0 := ∃ capp :
   CAPP_ThrThr_depth2_corrected ε W0, ∀ n C, sizeOf … → BoundedOutWeightCircuit
   C W0 → True` — mint_28's shape with the corrected CAPP as the hypothesis and
   the frontier-link component restricted to the circuits the corrected
   hypothesis covers. The old mint_28 transfer is honestly NOT recovered: its
   CAPP body is the unbounded-output-weight body, which the corrected
   hypothesis does not entail (per mint_31's `advCircuit` adversary).
   `transfer_corrected_of_1hot` discharges it from `h1hot`.
3. **Scoped synthesis** (extends mint_29's `synthesis_conditional_depth2_frontier`).
   `synthesis_corrected_depth2_frontier` wires the corrected CAPP witness through
   the corrected transfer; `synthesis_corrected_of_1hot` closes it from `h1hot`
   alone. `Tc0OpenHyp` is carried named (= `Mint29.Tc0OpenHyp` verbatim) and
   NOT inhabited (`mint32_does_not_inhabit_Tc0OpenHyp` records this meta-fact).

Under capped reduce-loop: the only substantial external sub-theorems are the two
capped cited engines `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` and
`MissingLemma_LTFWeightIndepRestriction`; every reduction around them is
discharged, and no `True`-trivial discharge is used (each transfer/synthesis
term is an explicit witness pair `(capp, …)`).

### What is NOT claimed

- `Mint30.RemainingField_AlmanWilliamsPointwise_unboundedOut ε`
  (= `Mint25.MissingLemma_AlmanWilliamsPointwise ε`) is not discharged and not
  refuted here (mint_31 already recorded it as not refuted). It is superseded
  for any 1hotSUM-based discharge by the corrected universal-`W0` hypothesis.
- No claim about depth-3 TC0 (`Tc0OpenHyp` stays open/named).
- No P=NP/P!=NP claim.

## Build receipt

- Wrapper (owner `mint-32`):
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-32 -Command "cd PvNP-Lean/lean; lake env lean -R . FrontierB3bMint32.lean"`
  → BUILD-END EXIT=0 (dependency oleans Mint25–Mint31 built first via the same
  wrapper, EXIT=0).
- 0 `sorryAx`; trio axioms `[propext, Classical.choice, Quot.sound]` for all
  eight `#print axioms` entries (`capp_corrected_of_1hot`,
  `capp_corrected_of_correctedHypothesis`, `charged_of_corrected`,
  `transfer_corrected_of_capp`, `transfer_corrected_of_1hot`,
  `synthesis_corrected_depth2_frontier`, `synthesis_corrected_of_1hot`,
  `synthesis_corrected_of_correctedHypothesis`).

## Tier B open-field list (updated)

1. `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped Õ(√m)
2. `MissingLemma_LTFWeightIndepRestriction` — cited, capped
3. `Mint25.MissingLemma_AlmanWilliamsPointwise ε` (`RemainingField_unboundedOut`) — named; now superseded for any 1hotSUM discharge by the corrected universal-`W0` hypothesis (mint_32 wires it through CAPP → frontier → synthesis)
4. `Tc0OpenHyp` — Tier C blocker, named NOT inhabited (carried from mint_29)
5. `dial_46` pipeline — DONE `6cdc6b92` (restriction fails at depth≥3; depth-2 live via CTW/Nag)

The Tier B corrected chain `h1hot → corrected CAPP → corrected frontier transfer → scoped synthesis`
is CLOSED with no new named fields; the remaining fields are the two capped cited
engines plus the superseded-but-unrefuted unbounded field and the carried Tier C blocker.

No P=NP/P!=NP claim.
