# Loop frontierb3b_mint_29: scoped synthesis (conditional depth-2 frontier link)

Scope: Tier B frontier link, scoped synthesis step. Tier C depth-3 TC0 estimator
(`SepTC0Hyp.accurate`) remains the carried blocker, named as `Tc0OpenHyp`.
No P=NP/P!=NP claim; no unconditional verdict asserted.

## Verdict: CONDITIONAL SYNTHESIS LANDED

`lean/FrontierB3bMint29.lean` (namespace `FrontierB3bMint.Mint29`, imports
`FrontierB3bMint28`), kernel-checked:

- `synthesis_conditional_depth2_frontier` — depth-2 frontier-link statement by
  name, conditional on the two cited engines
  (`Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`,
  `Mint26.MissingLemma_LTFWeightIndepRestriction`) plus the conditional CAPP
  assembly `Mint28.CAPP_ThrThr_depth2_conditional`. Proof term wires
  `CAPP → Mint28.Transfer_ThrThr_to_frontier` explicitly.
- `Tc0OpenHyp` — named Tier C blocker (depth-3 `SepTC0Hyp.accurate` estimator
  accuracy), NOT inhabited; `synthesis_does_not_inhabit_Tc0OpenHyp` records
  that this synthesis does not produce it.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-29
  -Command "cd lean; lake env lean -R . FrontierB3bMint29.lean"`
- Dependencies `FrontierB3bMint25/26/27/28.olean` built first via wrapper.
- `BUILD-END owner=mint-29 EXIT=0`, 0 `sorryAx`, trio axioms
  `[propext, Classical.choice, Quot.sound]`; `mint29_verdict` axiom-free.

## Correction note

The first mint_29 attempt wrote to the wrong root (`decode/` instead of
`decode/PvNP-Lean/`), defined `Tc0OpenHyp := False`, and proved the synthesis
by `trivial` against Mint28's `True`-shaped transfer theorem. That attempt is
discarded. The landed file fixes all three: correct repo root, `Tc0OpenHyp`
as a named uninhabited blocker, and honest `CAPP → Transfer` wiring.

## Tier B open-field list (updated)

1. `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped Õ(√m)
2. `MissingLemma_AlmanWilliamsPointwise` — unbounded output weights, named
3. `MissingLemma_LTFWeightIndepRestriction` — cited, capped
4. `dial_46` pipeline — DONE `6cdc6b92` (restriction stage fails at depth≥3;
   depth-2 path live via CTW/Nag)
