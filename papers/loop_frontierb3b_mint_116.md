# Loop frontierb3b_mint_116: `PerCoinSelector115` attack (catalog-route selector REFUTED; minimal remainder unchanged) — REFUTED (selector), PARTIAL overall

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 A3 recursive/sharp
construction), the last direct-AW15 named field per mint_115
(`UniformPointwise115` = `Mint114.UniformPointwise114` =
`Mint112.PointwiseOnWindow112`: the degree-bounded `P`, fixed
BEFORE `x`, reading `thrBit` pointwise on every window-good
canonical coin, window at `eps/2`).  Mint115 formalized the
catalog-route selection as `PerCoinSelector115` (one
`Dfun89`-bounded window per coin covering all its window-good
weights, positioned without knowing `x`) and left it named.
No P=NP/P!=NP claim.

## Verdict: REFUTED for `PerCoinSelector115`; PARTIAL overall with named sub-field `UniformPointwise116` (plus numeric `WindowWidth116`)

`lean/FrontierB3bMint116.lean` (`FrontierB3bMint.Mint116`;
imports `FrontierB3bMint115`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`,
`Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- BOTH EXTREMES ARE WINDOW-GOOD (`weight_false116`,
  `weight_true116`, `sampleWeight_false116`,
  `sampleWeight_true116`, `dev_pos116`,
  `windowGood_false116`, `windowGood_true116`) — NEW in this
  mint, generic in `n ≥ 10`, `0 < eps < 1/4`: the all-false
  input (weight `0`, sample weight `0`) and the all-true
  input (weight `n`, sample weight `s = ceilDiv10 n`) are
  both `WindowGood112` at `eps/2` on every canonical coin.
  Their sampled means equal their true means, while the Mint65
  deviation `sqrt(10) * sqrt(log(1/(eps/2))) / sqrt(n)` is
  strictly positive.  Hence every fixed coin's window-good
  weight set contains BOTH `0` and `n` — proving Mint115's
  recorded (unproved) observation.
- THE SELECTOR FORCES WIDTH `≥ n+1` (`selector_implies_large116`)
  — NEW: covering weight `0` forces the window's `k = 0`;
  covering weight `n` with `k = 0` forces `width > n`.  So
  `PerCoinSelector115` would imply `n + 1 ≤ Dfun89 n eps`
  for all `n ≥ 10`, `0 < eps < 1/4`.
- THE NUMERIC CONTRADICTION (`dfun_lt_succ116`) — NEW: at
  `n = 10^7`, `eps = 1/5`, Mint89's closed form
  `Dfun89 ≤ 400 * sqrt(n * (log(1/eps) + 30))` gives
  `≤ 400 * 18500 < 10^7 + 1` (crude `log 5 ≤ 4` suffices:
  radicand `≤ 34 * 10^7 < 18500^2`).
- THE REFUTATION (`not_perCoinSelector116`) — NEW:
  `¬ PerCoinSelector115` (`PerCoinSelector116` is the alias).
  The catalog-route selector genuinely exceeds the loop —
  and is false, not merely hard.  This does NOT touch
  `UniformPointwise115`: Mint115 explicitly does not assert
  the converse (uniform ⇒ selector), and a uniform family
  need not consist of single-window catalog gates.
- THE SURVIVING CONSTRUCTION (DISCHARGED): the full-range
  selector `fun _ => (0, n+1)` (`fullRangeSelector116`,
  `fullRangeSelector_covers116`) remains the unconditional
  per-coin window at degree `n`; selector sufficiency
  (`uniform116_of_selector116`), the selected gate
  (`selectedGate116`, `selectedGate_reads116`), conditional
  degree absorption (`perPairAbsorbed116`), and the full
  Mint54-chain composition (canonical → recursive + sharp +
  whole-cube assembly, `canonical116_of_uniform116`,
  `recursive116_of_uniform116`, `assembly116_of_uniform116`,
  degree-`n` uniform family `uniformFamilyDegreeN116`) are
  discharged by application to Mint115.

**Named sub-fields (not discharged).** Minimal remainder:
`UniformPointwise116` (definitionally
`Mint115.UniformPointwise115` = `Mint114.UniformPointwise114`
= `Mint112.PointwiseOnWindow112`; `PerCoinSelector115 →`
it is discharged, converse not asserted and — by the
refutation — impossible in the catalog-route form).  Numeric:
`WindowWidth116` (`2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps`).
Original alias: `ComposedPointwise116` =
`Mint73.ComposedPointwise73 Dfun89`.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-116 -Command "cd lean; lake env lean -R .
  FrontierB3bMint116.lean"` (workdir `PvNP-Lean`) —
  `BUILD-END owner=mint-116 EXIT=0`, 0 errors, 0 warnings
  (iterates: final numeric step `Dfun89 < n+1` from the
  closed form + sqrt bound added; deprecated `push_neg`
  removed).
- Dependency oleans: `FrontierB3bMint115.olean` was missing
  from `.lake/build/lib/lean` and was built first via the
  wrapper (`lake env lean -o .../FrontierB3bMint115.olean -R .
  FrontierB3bMint115.lean`, `EXIT=0`); `FrontierB3bMint116.olean`
  likewise produced.  No `.olean` committed; sister files not
  edited; only `lean/FrontierB3bMint116.lean` created.
- `#print axioms` (28 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_116 attacks
  `PerCoinSelector115` and REFUTES it: both cube extremes are
  window-good at `eps/2` on every canonical coin (generic,
  discharged), so any per-coin window covering all
  window-good weights has width `≥ n+1`; Mint89's closed form
  gives `Dfun89 10^7 (1/5) < 10^7 + 1`, contradiction.  The
  catalog-route selection (one `Dfun89`-bounded window per
  coin) is therefore dead.  The full-range selector at
  degree `n`, selector sufficiency, conditional `Dfun89`
  absorption, and the Mint54 chain are discharged; the
  remaining named fields are `UniformPointwise116` (the
  minimal remainder, alias `Mint112.PointwiseOnWindow112`;
  the refutation does not touch it, since a uniform family
  need not be a single-window catalog selection) and the
  numeric `WindowWidth116`.  The original
  `ComposedPointwise116` (= `Mint73.ComposedPointwise73
  Dfun89`) is retained as an alias with
  `ComposedPointwise116 → OneStep116`.  The whole chain
  (recursive → sharp → whole-cube assembly) follows from
  `UniformPointwise116`.

## Tier B open-field list (updated)

1. `UniformPointwise116` (alias `Mint115.UniformPointwise115` =
   `Mint114.UniformPointwise114` =
   `Mint113.UniformPointwise113` =
   `Mint112.PointwiseOnWindow112`) — the sole remaining
   minimal uniformity field on the direct AW15 route:
   existence of the degree-bounded family `P` reading
   `thrBit j x` pointwise on every window-good canonical
   coin (AW15 A3 one-step composed-family pointwise
   correctness at `Dfun89`, with the balanced sample map
   discharged unconditionally in canonical form
   (`canonicalBalanced111`, mint_111) and the subfamily-good
   set exhibited explicitly as `WindowGood112 n x (eps/2)`
   with bad fraction `≤ eps/4` (mint_112); per-pair window
   and reading at `eps/2` discharged via Mint88's
   unrestricted engine (mint_113); the uniform per-window
   catalog, per-pair catalog wiring, and degree-`n` uniform
   family discharged (mint_114); the catalog as a function
   and the selector sufficiency with `Dfun89` absorption
   discharged (mint_115); the catalog-route per-coin
   selector REFUTED (mint_116: both extremes window-good ⇒
   width `≥ n+1` vs `Dfun89` closed form) — so any future
   attack must not go through a single window per coin;
   alias `ComposedPointwise116` = `Mint73.ComposedPointwise73
   Dfun89`).  The uniformity itself — `P` fixed before `x`,
   not a single-window catalog selection — is the locus of
   the remaining work.
2. `WindowWidth116` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
3. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
4. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
5. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
