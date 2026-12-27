# Loop frontierb3b_mint_115: `UniformPointwise114` attack (per-coin catalog selection formalized; selection isolated) — PARTIAL, three named sub-fields

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 A3 recursive/sharp
construction), the last direct-AW15 named field per mint_114
(`UniformPointwise114` = `Mint113.UniformPointwise113` =
`Mint112.PointwiseOnWindow112`: the degree-bounded `P`, fixed
BEFORE `x`, reading `thrBit` pointwise on every window-good
canonical coin, window at `eps/2`).  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-fields `PerCoinSelector115`, `UniformPointwise115`, `WindowWidth115`

`lean/FrontierB3bMint115.lean` (`FrontierB3bMint.Mint115`;
imports `FrontierB3bMint114`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`,
`Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE UNIFORM CATALOG AS A FUNCTION (`catalogGate115`,
  `catalogGate_degreeBound115`, `catalogGate_reads115`,
  `catalogGate_windowReads115`) — NEW in this mint: the
  Mint114 existential catalog packaged via `Classical.choose`
  (at padded width `width+1`, avoiding a case split) into a
  single function `catalogGate115 n k width j` depending only
  on `(n, k, width, j)` — never on `x` — with
  `DegreeBound width` and reading `thrBit j x` on every `x`
  whose weight lies in `[k, k+width)` (restriction of the
  padded window gate, whose threshold profile agrees on the
  first `width` positions).
- THE PER-COIN SELECTOR SUFFICIENCY
  (`uniform115_of_selector115`, `selectedGate115`,
  `selectedGate_reads115`) — NEW in this mint: given a
  selector `sel` mapping each canonical coin `r` alone to a
  window `(k, width)` with `0 < width`, `k ≤ n`,
  `width ≤ Dfun89 n eps` containing the weight of every
  window-good `x` for that coin, the selected family
  `P r j = catalogGate115 n (sel r).1 (sel r).2 j` is
  `Dfun89`-bounded (degree absorption:
  `DegreeBound width` with `width ≤ Dfun89`) and reads
  `thrBit j x` on every window-good pair — i.e.
  `UniformPointwise115`.  The converse (uniform ⇒
  selector) is NOT asserted: a uniform family need not
  consist of single-window catalog gates.
- THE FULL-RANGE SELECTOR AT DEGREE `n`
  (`fullRangeSelector_covers115`, `uniformFamilyDegreeN115`,
  `uniform_of_large_Dfun115`) — NEW in this mint: the
  constant selector `fun _ => (0, n+1)` covers every `x`,
  giving a uniform family at degree bound `n`, and
  `UniformPointwise115` whenever `n+1 ≤ Dfun89 n eps`.
  The selector therefore exists unconditionally at degree
  `n`; what resists is exactly the `Dfun89` bound (a
  single sub-`n` window per coin covering all window-good
  weights of that coin — for a fixed coin, window-good `x`
  include both extremes, recorded as a named field, not
  proved).
- DEGREE ABSORPTION, CONDITIONAL (`perPairAbsorbed115`):
  under `WindowWidth115` every window-good pair admits a
  `Dfun89`-bounded catalog gate (Mint114 by application).
- THE COMPOSITION (DISCHARGED): `UniformPointwise115`
  implies `ComposedPointwise115`, `OneStep115`, and via
  Mint114 the Mint111 canonical form and the Mint54 chain
  (recursive, sharp, whole-cube assembly); the selector
  implies the same chain via the discharged sufficiency.

**Named sub-fields (not discharged).** Minimal catalog-route
field: `PerCoinSelector115` (for every `n, eps` in range, a
selector `sel` mapping each canonical coin `r` alone to a
`Dfun89`-bounded window `(k, width)` containing the weight
of every window-good `x` for that coin; the Mint113/114
per-pair window is positioned from the sampled mean of the
unknown `x` itself, so no library lemma selects it from
`r` alone) and the still-minimal `UniformPointwise115`
(definitionally `Mint114.UniformPointwise114` =
`Mint112.PointwiseOnWindow112`; implied by the selector,
converse not asserted).  Numeric: `WindowWidth115`
(`2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps`).
Original alias: `ComposedPointwise115` =
`Mint73.ComposedPointwise73 Dfun89`.  Catalog-as-function +
selector sufficiency + full-range selector at degree `n` +
conditional absorption are discharged; the
`Dfun89`-bounded per-coin selection is the irreducible core.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-115 -Command "cd lean; lake env lean -R .
  FrontierB3bMint115.lean"` (workdir `PvNP-Lean`) —
  `BUILD-END owner=mint-115 EXIT=0`, 0 errors, 0 warnings
  (iterates: degree-lemma rewrite target repaired by
  repackaging the catalog gate at padded width `width+1`,
  removing the deprecated `dif_pos` split; unused-variable
  lints renamed; final build clean).
- Dependency oleans: all in-repo Mint deps were already
  present (no `.olean` committed; sister files not edited;
  only `lean/FrontierB3bMint115.lean` created).
- `#print axioms` (25 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_115 attacks
  `UniformPointwise114` by formalizing the per-coin catalog
  selection: the uniform per-window catalog is now a
  function `catalogGate115 n k width j` (`x`-independent,
  `DegreeBound width`, reading on the window); a named
  per-coin selector `PerCoinSelector115` — one
  `Dfun89`-bounded window per coin covering every
  window-good weight of that coin — provably suffices for
  `UniformPointwise115` (`uniform115_of_selector115`,
  degree absorption into `Dfun89` discharged); the
  constant full-range selector witnesses the selection
  unconditionally at degree `n`, with
  `UniformPointwise115` following if `n+1 ≤ Dfun89`
  (`uniform_of_large_Dfun115`).  The remaining named fields
  are `PerCoinSelector115` (the catalog-route selection,
  discharging-sufficient for `CanonicalComposed111` →
  `ComposedPointwise115` → `OneStep115` and the full
  Mint54 chain; converse not asserted),
  `UniformPointwise115` (the minimal remainder, alias
  `Mint114.UniformPointwise114` =
  `Mint112.PointwiseOnWindow112`), and the numeric
  `WindowWidth115`.  The original
  `ComposedPointwise115` (= `Mint73.ComposedPointwise73
  Dfun89`) is retained as an alias with
  `ComposedPointwise115 → OneStep115`.  The whole chain
  (recursive → sharp → whole-cube assembly) follows from
  `PerCoinSelector115` and from `UniformPointwise115`.

## Tier B open-field list (updated)

1. `PerCoinSelector115` / `UniformPointwise115` (aliases
   `Mint114.UniformPointwise114` =
   `Mint113.UniformPointwise113` =
   `Mint112.PointwiseOnWindow112`) — the sole remaining
   minimal uniformity fields on the direct AW15 route:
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
   discharged (mint_115)); alias `ComposedPointwise115` =
   `Mint73.ComposedPointwise73 Dfun89`).  The selection of
   one `Dfun89`-bounded catalog entry per coin — the window
   depends on `x` through the sampled mean — is the locus
   of the remaining work.
2. `WindowWidth115` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
3. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
4. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
5. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
