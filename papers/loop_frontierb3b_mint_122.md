# Loop frontierb3b_mint_122: `LowDegreeSelector121` attack (the budget inequality — the last direct-AW15 analytic residue) — REFUTED

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction`, the last direct-AW15 named
field per mint_121.  Mint121 refuted the literal `Dsel = s`
discharge (`BudgetDischarged121`) at `n = 10^9`, `eps = 1/5`
(`Dfun89 ≤ 7.4·10^7 < 10^8 = s` via the Mint89 closed form)
and isolated the strictly-lower-degree form
(`lt_s_of_lowDegree121`): any witness at that point must
have `Dsel < s`.  Mint120's deterministic uniform gate
(`uniformGate120`) teams a selector of degree `Dsel` with
slices of degree `≤ swinSup120`
(`uniformPointwise120_of_selector120`): a low-degree
selector would close the budget.  This mint discharges the
question completely — a strictly-lower-degree exact selector
does not exist, and `LowDegreeSelector121` itself is FALSE.
No P=NP/P!=NP claim.

## Verdict: REFUTED (the selector-form residue `LowDegreeSelector121` is false)

`lean/FrontierB3bMint122.lean` (`FrontierB3bMint.Mint122`;
imports `FrontierB3bMint121`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`,
`Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE `t = 0` DEGREE LOWER BOUND (`selector_degree_ge122`,
  with `ext122`, `ext122_castLE`, `ext122_update_ne`,
  `mono_sum_zero_sub122`, `poly_sum_zero_sub122`,
  `indicator_sum122`) — NEW: any gate computing the sampled-weight
  indicator at `t = 0` (`1` iff `sampleWeight x σ = 0`) on every
  `x`, with `σ : Fin s → Fin n` injective, has degree `≥ s`.
  Proof is the Mint25/Mint70 full-cube top-coefficient argument
  restricted to the sampled subcube: sum over `b : Fin s → Bool`
  of the gate evaluated at `oneHotVec (ext122 b)` (the extension
  of `b` onto the sampled positions, `false` elsewhere; with the
  injective `σ = Fin.castLE hsle`, `ext122 b (σ i) = b i`).
  Each monomial of size `< s` misses some sampled index (its
  projection has card `≤ |M| < s`, and a `Fin s`-index outside it
  is supplied via `Finset.exists_of_ssubset` on the sample-map
  preimage), so its product pairs up under the flip involution
  at that index and sums to `0` (`mono_sum_zero_sub122`, via
  `Finset.sum_ninvolution` exactly as in
  `Mint25.mono_sum_zero_plain`, with `flip_ne`/`flip_involutive`).
  Hence a gate of degree `< s` sums to `0` over the subcube
  (`poly_sum_zero_sub122`), while the indicator sums to `1`
  (single all-false point; `Mint46.sampleWeight (ext122 b) σ =
  Mint43.weight b`, `indicator_sum122`).
- THE BUDGET IS IMPOSSIBLE (`not_lowDegree122`) — NEW:
  `LowDegreeSelector121` at `(10^9, 1/5)` supplies
  `Dsel + swinSup120 ≤ Dfun89` with the exact selector spec;
  its `t = 0` slice must have `Dsel ≥ s = 10^8` by the lower
  bound (at the canonical coin with injective sample map
  `Fin.castLE`, supplied abstractly by `exists_castLE_coin122`
  so the kernel never evaluates the numeral `10^9 ^ 10^8`),
  while the budget forces `Dsel ≤ Dfun89 < 10^8` by
  `Mint121.dfun_lt_s121`.  Contradiction: `LowDegreeSelector121`
  is FALSE.  In particular the deterministic x-dependent
  selector route over the `t`-quotient cannot reach `Dfun89`
  at large `n` — the `s`-degree cost of x-dependent selection
  is not an artifact; it is the exact `F₂` degree of the `t = 0`
  indicator.
- CARRIED (by application to Mint121/Mint120):
  `not_budget_discharged122` (the `Dsel = s` budget stays
  refuted), `not_perCoinSelector122` (catalog route),
  the degree accounting (`dischargedSelector_degree122`,
  `uniformGate_degree122`, `uniformGate_reads122`), the
  numeric pair (`dfun_lt_s122`, `s_eq_122`), and the
  Mint54-chain implications from the (refuted) selector field
  (`uniformPointwise122_of_selector122`,
  `onestep122_of_selector122`, `recursive122_of_selector122`,
  `assembly122_of_selector122`, `construction122`,
  `assemblyVia54_122`, `uniformFamilyDegreeN122`,
  `onestep122_of_composed122`, `composed122_of_uniform122`,
  `onestep122_of_uniform122`, `mint122_verdict`).

**Named sub-fields (not discharged).** `UniformPointwise122`
(definitionally `Mint120.UniformPointwise120`) remains the
minimal uniformity residue, but no longer via any selector:
the selector route is refuted, so it stays open only on its
other (selector-free) tracks (e.g. the `ProductCoin122`
panel, or a pointwise family not factoring through a
sampled-weight selector).  Numeric: `WindowWidth122`.
Panel alias: `ProductCoin122 = Mint75.ProductCoin75 Dfun89`
via Mint121.  `LowDegreeSelector122` is NOT open — it is
refuted (`not_lowDegree122`).

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-122 -Command "cd PvNP-Lean\lean; lake env lean
  -R . FrontierB3bMint122.lean"` — `BUILD-END owner=mint-122
  EXIT=0`, 0 errors, 0 warnings.
- Dependency oleans: `FrontierB3bMint121.olean` was missing
  (Mint121 was type-checked without producing an olean), so
  it was built first via the same wrapper with
  `lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint121.olean
  FrontierB3bMint121.lean` (`EXIT=0`).  No `.olean` committed;
  no sister files edited; only `lean/FrontierB3bMint122.lean`
  and this paper created (other untracked sister files left
  alone).  Implementation note: the canonical-coin existence
  (`exists_castLE_coin122`) is stated for abstract `n` so the
  kernel never evaluates the numeral `10^9 ^ 10^8` (exceeds
  `LEAN_NAT_MAX_SIZE`); `not_lowDegree122` instantiates it.
- `#print axioms` (27 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`
  (`ext122_castLE` is axiom-free).

## Pathmap addendum

- Tier B open-field list (updated): mint_122 closes the
  budget inequality `Dsel + swinSup120 ≤ Dfun89` of mint_120
  completely — not only the `Dsel = s` discharge (mint_121,
  `not_budget_s121`) but every selector: the exact
  sampled-weight indicator at `t = 0` has `F₂` degree `s`
  (`selector_degree_ge122`), so `Dsel ≥ s = 10^8 >
  7.4·10^7 ≥ Dfun89` at `(10^9, 1/5)` and the budget fails
  for any `Dsel` (`not_lowDegree122`).  The selector route
  over the `t`-quotient is therefore dead at large `n` in
  every form; the uniformity residue `UniformPointwise122`
  survives only off-selector.  Chain note: the Mint54 chain
  implications from `LowDegreeSelector122` are carried but
  vacuous (refuted hypothesis); no chain step was discharged
  by this mint.

## Tier B open-field list (updated)

1. `UniformPointwise122` (alias `Mint120.UniformPointwise120`
   = `Mint119.UniformPointwise119` = … =
   `Mint112.PointwiseOnWindow112`) — the original minimal
   uniformity field: one `Dfun89`-bounded gate per `(r, j)`
   reading pointwise on window-good coins.  Its selector
   sufficient route is now REFUTED: `LowDegreeSelector122`
   is false (mint_122, `not_lowDegree122`).  The field stays
   open only via selector-free tracks (e.g. `ProductCoin122`).
   Alias `ComposedPointwise122` =
   `Mint73.ComposedPointwise73 Dfun89`.
2. `WindowWidth122` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
3. `ProductCoin122` (= `Mint75.ProductCoin75 Dfun89`) — the
   selector-free panel sufficient condition (chain-connected
   in mint_117–121, carried in mint_122).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
