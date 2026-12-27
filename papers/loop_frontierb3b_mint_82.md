# Loop frontierb3b_mint_82: top-pair residual (Tier B closeout)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint81's top-pair
residual (`InterpTop80`/`TopSelector80`: the top-pair step after
Mint81's per-pair positioning application, with `HiCap81` refuted).
No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `OffTopCap82`

`lean/FrontierB3bMint82.lean` (`FrontierB3bMint.Mint82`; imports
`FrontierB3bMint81`; kernel `EXIT=0`, 0 `sorryAx`, trio axioms only:
`propext`, `Classical.choice`, `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE TOP SELECTOR (`topSelector82`): at weight `n` with `j ≤ n`,
  `thrBit j x = 1` identically, so the constant-`1` gate `⟨{∅}⟩`
  (degree `0 ≤ Dfun n ε`) reads it on every good coin — this
  discharges Mint80's named `TopSelector80`. The dual `w = 0`
  selector (`bottomSelector82`): at weight `0`, `thrBit j x = 1`
  iff `j = 0`, read by the `j`-dependent constant gate
  (`j = 0 ↦ ⟨{∅}⟩`, else `⟨∅⟩`), again degree `0`. Their
  conjunction `TopPairSelector82` is therefore discharged.
- THE DUAL WINDOW SPLIT (`topWindow82`, `topOutside82`,
  `bottomWindow82`): the bottom window `(0, 1)` contains weight
  `0` and satisfies `0 + 1 ≤ n` (on-interface), while the top
  window `(n, 1)` contains weight `n` with `k + r = n + 1` but
  lies off-interface (`n + 1 ≰ n`) — the two sides genuinely
  differ, and the top side is exactly the `+1` Mint80 named.
- DEGREE THREADING THROUGH MINT48 + MINT57: the top/bottom gates
  (`degree 0`) compose through the Mint74 selector band at degree
  `≤ 2D` (`composedTopDegree82`, Mint78 `composed_degree78`);
  the NEAR composition is `2D` (`nearCompTopDegree82`, Mint57
  `nearCompDegree57`); Mint48's interpolator is unconditional
  (`interpEngine82`); Mint57's closed form (`degreeClosed82`) and
  threading induction (`recursiveOfCore82`) carry the budget.
  Error accounting is unchanged (`error82`, Mint78).
- THE REDUCTIONS: `PairTopCoin82 Dfun` (`ProductCoin77` +
  `OffTopCap82`) implies `ProductCoin77 → ProductCoin76 →
  OneStep72`, and the sharp form threading, by application
  (`productCoin77_of_pairTopCoin82`,
  `productCoin76_of_pairTopCoin82`,
  `onestep72_of_pairTopCoin82`, `sharp82_of_pairTopCoin82`,
  `offTop_of_productCoin77`). With `OffTopCap82` in hand the
  x-split reads every pair: top by the constant gate, off-top
  by Mint81's `perPair_canonical81`
  (`splitFull82`, `splitFullDegree82`).

**The named sub-field.** `OffTopCap82` — the sampled-window top
satisfies `Hi ≤ n` on every good canonical pair with
`weight x < n` — is NOT discharged. With the top selector in
hand, it is exactly the remaining step for the x-split
closeout. The uniform all-weights cap is refuted (`HiCap81`,
Mint81, by application); the same-coin uniform window remains
blocked by Mint80's couple bound (weights `0` and `n`/`n−1`
simultaneously force `rOf ≥ n+1`/`n`, against the sharp budget;
`coupleTop82`, `productCoin80Refuted82`,
`excludingTopRefuted82`).

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-82 -Command "cd lean; lake env lean -R .
  FrontierB3bMint82.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-82 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint81.olean` was missing and
  was built first (in-repo Mint file only, same wrapper with
  `-o FrontierB3bMint81.olean`, output moved to
  `lean/.lake/build/lib/lean`); the rest of the chain was
  already present in `lean/.lake/build/lib/lean`. Sister files
  were not built or edited, and no `.olean` is committed.
- `#print axioms` (20 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_82 discharges the
  top-pair selector handling — the top gate (`w = n`:
  constant-`1`, degree `0`) and the dual bottom gate (`w = 0`:
  `j`-dependent constant, degree `0`), hence
  `TopPairSelector82` — with the dual window split (bottom
  `(0,1)` on-interface, top `(n,1)` off-interface), degree
  threading through Mint48/Mint57, error accounting, the
  couple-bound refutations of the uniform replacements, and
  the chain `PairTopCoin82 → ProductCoin77 → ProductCoin76 →
  OneStep72` plus the sharp threading. The closeout is
  **conditional** on the new named sub-field `OffTopCap82`
  (`Hi ≤ n` on good canonical pairs with `weight < n`); the
  uniform all-weights cap `HiCap81` is refuted (mint_81).
  `AW15_InterpEngine` **closed** (mint_48),
  `AW15_SamplingConcentration` **closed for all `n`**
  (mint_57), threading induction **discharged** (mint_57),
  one-step reductions **discharged** (mint_59), product
  encoding + selector panel + link reduction **discharged**
  (mint_63), sampled-window analytic tail **discharged**
  (mint_65), every reduction around the pointwise window
  link **discharged** (mint_66), window-filter restriction
  reductions + degree accounting **discharged** (mint_67),
  sampled-weight stability + conditional uniform upgrade
  **discharged** (mint_68), uniform gluing (degree `n`)
  **discharged** (mint_69), exact-route `√`-budget **refuted**
  (mint_70), probabilistic sharp form **reduced to one named
  field** (mint_71), one-step clause **isolated with
  application + two-step threading discharged** (mint_72),
  composed pointwise link **isolated with sampling window
  discharged and union-bound reduction discharged** (mint_73),
  composed gate **exhibited with evaluation / degree /
  conditional correctness discharged** (mint_74), both
  analytic tails **discharged** + interpolator reading
  **discharged** (mint_75), two-sided tails **transferred**
  (mint_76), exact-cover coin map **discharged canonically**
  (mint_77), composed-gate panel + sampled-weight window
  transport **discharged** (mint_78), sharp width budget +
  conditional per-pair sizing **discharged**, uniform
  per-coin sizing **refuted** (mint_79), both Mint79-named
  boundary repairs **refuted as uniform sharp statements**,
  per-pair positioning **discharged as the corrected
  statement** (mint_80), per-pair composed application +
  budget threading + `10 ∣ n` removal **discharged**, top-pair
  cap `HiCap81` **refuted** (mint_81), top/bottom selector
  handling **discharged**, off-top cap `OffTopCap82`
  **isolated as the named residual** (mint_82). Covering route
  refuted (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route:
   reduced to the off-top window cap of the product coin. The
   top pairs are now handled by the discharged top selector
   (mint_82: constant-`1` gate, degree `0`) and the bottom
   pairs by the discharged dual selector, with the x-split
   reading every pair conditionally on the cap; the uniform
   same-coin window is refuted under both Mint79 repairs
   (mint_80), and the uniform all-weights cap `HiCap81` is
   refuted at `w = n` (mint_81). Named residual:
   `OffTopCap82` (`Hi ≤ n` on good canonical pairs with
   `weight < n`). The exact-cover coin map, both sampling
   tails, the fraction preservation, the composed gate in
   both panel orientations, the sampled-weight window
   transport, the interpolator reading on a positioned
   window, the union-bound reduction, degree/error budget
   threading, and the `10 ∣ n` removal are discharged around
   the remaining step. Covering route refuted (Mint42);
   exact `√`-budget refuted (mint_70).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed
   under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
