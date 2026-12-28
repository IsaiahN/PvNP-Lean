# Pathmap addendum — Tier B mint_150 (`FrontierB3bMint150`)

Room: `frontierb3b_mint_150` (SETTLEMENT / GENERATIVE, grounded, Step 7
OUTWARD/import + new-bond generative room). Landing:
`lean/FrontierB3bMint150.lean` (22,051 bytes), namespace
`FrontierB3bMint.Mint150`, importing only `FrontierB3bMint149`. Full record:
`papers/loop_frontierb3b_mint_150.md`; build receipt:
`papers/build_receipt_mint_150.md`.

Change to the Tier B map (no route re-opened, no sliderule widened):

- `TargetThrThrField150 := Mint141.RestrictedGate141` (≡
  `ExactHalfGateAbsence144` ≡ `CanonicalPanel143`) is **REFUTED** at the
  fixed sliderule (`not_targetThrThrField150`,
  `not_exactHalfGateAbsence150`) by Mint149's kernel-verified NO at
  `(68, 1/8, r68, 2)`, `Dfun89 68 (1/8) = 65`. Hence no external frame or
  new bond can deliver the global THR→THR construction there.
- Move 1 (OUTWARD/import): ONE external frame named, PAC / VC uniform
  convergence (`PACUniformConvergenceFrame150`), discharged in filter form
  (`pacFrameFilter150`) with description bits and actions kept separate
  (`descPrice150`, `actionPrice150`, `currencySeparation150`). Shadow test
  FAILS on anchor and verdict mode (`pacShadowTest150`,
  `pacFrameCannotDeliver150`, `pacAnchorDisagreement150`): filter majority
  `≥ 31/32` coexists with the single-coin degree-65 NO. No import admitted;
  `ImportedFrontierAbsence150` BOOKED.
- Move 2 (INWARD/new-bond): genuinely new bond object
  `SubcubeGluingBond150` over in-repo atoms (subcube-family-to-glued-gate
  relation, no sampled-mean positioning) with explicit falsifier
  `SubcubeGluingFalsifier150` = Mint145's finite dual annihilator.
  `subcubeFalsifier68_150` discharges the falsifier at `(68, 65, 2, 1/16,
  r68)` by lifting Mint149's compact certificate to the flat cube
  (`W68_150`); `bondExhaustion68_150 : ¬ SubcubeGluingBond150 68 65 2 ... r68`.
  `BondExhaustion150` BOOKED.
- Mint140 AW15 import remains REFUTED (`carriedClosure150`); Mint139 numeric,
  Mint144 monotone transfer, Mint116 selector, Mint123 full-range refutations
  carried; `ParametricCostAbsence148` and `SmallWindowDualRefutation149`
  carried; `panelFractionSum150` is a Monty-Hall search note only.

Verdict: GENUINE-ABSENCE BOOKING (`ImportedFrontierAbsence150`,
`BondExhaustion150`) relative to `closure(Γ)`; kernel-verified `EXIT=0`, 0
`sorryAx`, trio axioms only. No P=NP/P!=NP claim.
