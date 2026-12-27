# Loop frontierb3b_mint_81: per-pair positioning theorem (Tier B closeout)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint80's corrected
per-pair statement (`corrected_window80`) threaded through
Mint78's selector/interpolator pair to close
ProductCoin77 → ProductCoin76 → OneStep72 → Mint54
(assembly/Tilde/CAPP). No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `HiCap81` (refuted — see below)

`lean/FrontierB3bMint81.lean` (`FrontierB3bMint.Mint81`; imports
`FrontierB3bMint80`, `FrontierB3bMint78`, `FrontierB3bMint57`;
kernel `EXIT=0`, 0 `sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE PER-PAIR APPLICATION LEMMA (`perPair_positioned81`):
  on a two-sided-good pair `(x, σ)` with the sampled-window top
  `Hi ≤ n` positioned by Mint80's corrected window, and with the
  selector-band inputs `A = 0, B = 1`, an interpolator of degree
  `< r` exists and the composed gate `ComposedGate74` reads
  `thrBit` — Mint80 `corrected_window80` +
  Mint78 `positioned_correct78` (Mint48 interpolator, Mint74
  composed gate) by application, with
  `(r:ℝ) < 2δn + 2`. `perPair_canonical81` is the same at the
  canonical coin `canonicalOf77`.
- DEGREE/ERROR BUDGET THREADING: under `2δn + 2 ≤ D`
  (`perPair_positioned_degree81`), `r ≤ D`, the interpolator has
  `DegreeBound D`, and the composed gate has
  `DegreeBound (2D + r)` (Mint78 `composed_degree78`). Errors
  are unchanged: band `ε/2` + subfamily `ε/8 ≤ ε`
  (`error_accounting81`, Mint78 by application).
- THE `10 ∣ n` REMOVAL (integrated): `ceilDiv10_all_n81` — for
  every `n ≥ 10` (no divisibility hypothesis) the canonical
  sample size `s = ⌈n/10⌉` is positive, `n ≤ 10s`, and
  `s = n / 10` exactly when `10 ∣ n`; every theorem in the file
  runs at `s = ceilDiv10 n`, so `10 ∣ n` is never assumed
  (Mint57 by application).
- THE REDUCTIONS: `PairCoin81 Dfun` (the `ProductCoin77` coin
  plus the per-pair premise `HiCap81`) implies `ProductCoin77 →
  ProductCoin76 → OneStep72`, the sharp form, and the Mint54
  chain (construction / recursive / assembly / Tilde / CAPP) by
  application (`productCoin77_of_pairCoin81`,
  `productCoin76_of_pairCoin81`, `onestep72_of_pairCoin81`,
  `sharp81_of_pairCoin81`, `mint54_chain81`). With
  `ProductCoin77` in hand, the per-pair window stands alongside
  the uniform `G` family and the composed reading holds on
  `Bset` coins (`perPair_of_productCoin77`).

**The named sub-field.** `HiCap81` — the sampled-window top
satisfies `Hi ≤ n` on every good canonical pair — is **refuted**
(`hiCap_refuted81`): at the all-true input (`weight = n`) some
canonical coin is good (Mint79) and on every good pair the true
weight lies below `Hi` (Mint78 `weight_in_window78`), so
`n = weight < Hi ≤ n`, a contradiction. This is Mint79's
`w = n` obstruction (no window with `k + r ≤ n` contains weight
`n`) in per-pair form: the per-pair `k + r ≤ n` closeout cannot
cover the top pairs. The implication chain therefore does not
close unconditionally through per-pair positioning; the residual
for the top pairs is unchanged from mint_80 (`InterpTop80` /
`TopSelector80` — the `k + r ≤ n + 1` interpolator extension or
the degree-budgeted top selector), not discharged here.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-81 -Command "cd lean; lake env lean -R .
  FrontierB3bMint81.lean"` (workdir `PvNP-Lean`) →
  `BUILD-END owner=mint-81 EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint80.olean` was missing and
  was built first (in-repo Mint file only, same wrapper with
  `-o .lake/build/lib/lean/FrontierB3bMint80.olean`); the rest
  of the chain was already present in
  `.lake/build/lib/lean`. Sister files were not built or
  edited, and no `.olean` is committed.
- `#print axioms` (13 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_81 formalizes the
  per-pair positioning theorem — Mint80's corrected window
  threaded through Mint78's interpolator/selector pair to the
  composed pointwise reading (`perPair_positioned81`,
  `perPair_positioned_degree81`, `perPair_canonical81`), with
  degree/error threading and the `10 ∣ n` removal integrated
  (`ceilDiv10_all_n81`, Mint57 by application) — and closes
  `PairCoin81 → ProductCoin77 → ProductCoin76 → OneStep72` plus
  the Mint54 chain (sharp/construction/assembly/Tilde/CAPP) by
  application. The closeout is **conditional**: the per-pair
  premise `HiCap81` (`Hi ≤ n` on every good canonical pair) is
  **refuted** at the `w = n` pairs (`hiCap_refuted81`), which is
  Mint79's obstruction in per-pair form. The top-pair residual
  remains Mint80's `InterpTop80` / `TopSelector80`.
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
  cap `HiCap81` **refuted** (mint_81). Covering route refuted
  (Mint42).

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` /
   `RemainingField_WholeCubeAssembly` — direct AW15 route:
   reduced to the top-pair step of the product coin. The
   per-pair composed application is discharged conditionally
   (mint_81: on good pairs with `Hi ≤ n` + selector band, the
   composed gate reads `thrBit` at degree `< r`,
   `(r:ℝ) < 2δn + 2`); but the unconditional cap `HiCap81` is
   refuted at `w = n` (mint_81), and uniform per-coin windows
   are refuted under both Mint79 repairs (mint_80). Named
   residuals: `InterpTop80` (interpolator at `k + r ≤ n + 1`)
   and `TopSelector80` (degree-budgeted selector for `w = n`).
   The exact-cover coin map, both sampling tails, the
   fraction preservation, the composed gate in both panel
   orientations, the sampled-weight window transport, the
   interpolator reading on a positioned window, the
   union-bound reduction, degree/error budget threading,
   and the `10 ∣ n` removal are discharged around the
   remaining step. Covering route refuted (Mint42);
   exact `√`-budget refuted (mint_70).
2. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed
   under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
