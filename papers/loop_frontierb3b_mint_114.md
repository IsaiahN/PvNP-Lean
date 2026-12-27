# Loop frontierb3b_mint_114: `UniformPointwise113` attack (uniform per-window catalog discharged; selection isolated) — PARTIAL, two named sub-fields

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — Mint46's
`AW15_RecursiveConstruction` (the AW15 A3 recursive/sharp
construction), the last direct-AW15 named field per mint_113
(`UniformPointwise113` = `Mint112.PointwiseOnWindow112`: the
degree-bounded `P`, fixed BEFORE `x`, reading `thrBit`
pointwise on every window-good canonical coin, window at
`eps/2`).  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-fields `UniformPointwise114`, `WindowWidth114`

`lean/FrontierB3bMint114.lean` (`FrontierB3bMint.Mint114`;
imports `FrontierB3bMint113`; kernel `EXIT=0`, 0 `sorryAx`,
trio axioms only: `propext`, `Classical.choice`,
`Quot.sound`; 0 errors, 0 warnings).

**What was discharged.**

- THE UNIFORM PER-WINDOW CATALOG (`windowGateExists114`,
  `windowGateDegreeBound114`, `windowGateReads114`) — NEW in
  this mint: for every window `(k, width)` with `0 < width`
  and every `j`, Mint88's unrestricted engine
  (`interpUnrestricted88`) with the genuine threshold profile
  `i ↦ [j ≤ k+i]` (Mint75's `interp_read75` mechanism) gives
  a gate of monomial degree `< width` reading `thrBit j x`
  on EVERY `x` whose weight lies in the window
  (`G.eval (oneHotVec x) = thrBit j x` via
  `weight x = k+i`).  The gate depends only on
  `(n, k, width, j)` — never on `x`.  Mint113's per-pair
  gate used the constant profile `fun _ => thrBit j x`,
  which baked `x` in; the catalog gate removes that.
- THE CATALOG BOUNDS (`windowPos_le_n114`,
  `perPairCatalogBounds114`) — NEW in this mint: every
  window position containing `x` satisfies `k ≤ n`
  (`weight x = k+i ≤ n` via `weight_le78`), so the catalog
  of window positions is finite (`≤ n+1` positions); the
  per-pair window at `eps/2` exists with `k ≤ n` and the
  raw width bound (Mint113 `perPairWindowHalf113`).
- THE PER-PAIR WIRING VIA THE CATALOG
  (`perPairCatalogGate114`) — NEW in this mint: on every
  window-good pair, the per-pair window at `eps/2` plugged
  into the catalog gate reads `thrBit j x`
  (`G.DegreeBound width`).  The only remaining
  `x`-dependence is the choice of catalog entry
  `(k, width)` selected by the per-pair window — the gate
  itself is now `x`-independent given the entry.
- DEGREE ABSORPTION, CONDITIONAL (`perPairAbsorbed114`):
  under `WindowWidth114` every window-good pair admits a
  `Dfun89`-bounded catalog gate (per pair, not yet uniform).
- THE FULL-RANGE UNIFORM FAMILY (`fullRangeGate114`,
  `uniformFamilyDegreeN114`) — NEW in this mint: the
  catalog entry `(0, n+1)` is a single gate per `j`,
  reading `thrBit j x` on every `x`, of degree `≤ n`; hence
  a family `P` fixed before `x` (independent of the coin
  `r` and of the sampled mean) exists at degree bound `n`
  (`uniformFamilyDegreeN114`).  This isolates the residue
  exactly: uniformity is free, the `Dfun89` degree bound is
  not.  In particular uniformity follows unconditionally
  if `n+1 ≤ Dfun89 n eps` (`uniform_of_large_Dfun114`).
- THE COMPOSITION (DISCHARGED): `UniformPointwise114`
  implies `ComposedPointwise114`, `OneStep114`, and via
  Mint113 the Mint111 canonical form and the Mint54 chain
  (recursive, sharp, whole-cube assembly).

**Named sub-fields (not discharged).** Minimal:
`UniformPointwise114` (definitionally
`Mint113.UniformPointwise113` =
`Mint112.PointwiseOnWindow112`: a single catalog entry per
`(r, j)` — a selector that picks, from the coin `r` alone,
the window the sampled mean of the unknown `x` will land
in; the catalog has `n+1` positions and the window-good
event only pins the true weight to a window positioned by
the sampled mean of `x` itself, which no library lemma
selects) and the numeric `WindowWidth114` (`2 *
delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps`).  Original alias:
`ComposedPointwise114` (= `ComposedPointwise113` =
`Mint73.ComposedPointwise73 Dfun89`).  Per-window catalog +
per-pair wiring + conditional absorption + degree-`n`
uniformity are discharged; the `Dfun89`-bounded selection
of one catalog entry per coin is the irreducible core.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
  -Owner mint-114 -Command "cd PvNP-Lean/lean; lake env lean -R .
  FrontierB3bMint114.lean"` (workdir repo root) —
  `BUILD-END owner=mint-114 EXIT=0`, 0 errors, 0 warnings
  (iterates: `onestep113_of_uniform114` name repair,
  `obtain` consuming `hcont` repaired, `DegreeBound`
  `le_trans` application repaired, window hypothesis on the
  degree-`n` family removed; final build clean).
- Dependency olean: `lean/.lake/build/lib/lean/`
  `FrontierB3bMint113.olean` was missing and was built in-repo
  via the wrapper `cd PvNP-Lean/lean; lake env lean -R . -o
  .lake/build/lib/lean/FrontierB3bMint113.olean
  FrontierB3bMint113.lean` (`EXIT=0`, trio axioms; deps
  already present; no `.olean` committed; sister files not
  edited).
- `#print axioms` (24 theorems, incl. the 8 new ones): trio
  (`propext`, `Classical.choice`, `Quot.sound`); no `sorryAx`.

## Pathmap addendum

- Tier B open-field list (updated): mint_114 attacks
  `UniformPointwise113` and discharges the uniform per-window
  catalog around the irreducible selection: for every window
  `(k, width)` and threshold `j` there is an `x`-independent
  gate of degree `< width` reading `thrBit` on the whole
  window (`windowGateExists114`, the Mint75 threshold profile
  in Mint88's unrestricted form); window positions are
  finitely catalogued by `k ≤ n` (`windowPos_le_n114`); the
  per-pair window at `eps/2` wires into the catalog
  (`perPairCatalogGate114`); under `WindowWidth114` this is
  `Dfun89`-bounded per pair (`perPairAbsorbed114`); and a
  fully uniform family exists at degree `n` via the
  full-range entry (`uniformFamilyDegreeN114`,
  `uniform_of_large_Dfun114`).  The sole remaining named
  fields are `UniformPointwise114` (definitionally
  `Mint113.UniformPointwise113` =
  `Mint112.PointwiseOnWindow112`: one catalog entry per
  `(r, j)`, i.e. selecting the `x`-positioned subwindow from
  the coin alone — discharging-sufficient for
  `CanonicalComposed111` → `ComposedPointwise114` →
  `OneStep114` and the full Mint54 chain; converse not
  asserted) and the numeric `WindowWidth114`.  The original
  `ComposedPointwise114` (= `Mint113.ComposedPointwise113` =
  `Mint73.ComposedPointwise73 Dfun89`) is retained as an
  alias with `ComposedPointwise114 → OneStep114`.  The
  whole chain (recursive → sharp → whole-cube assembly)
  follows from `UniformPointwise114`.

## Tier B open-field list (updated)

1. `UniformPointwise114` (alias `Mint113.UniformPointwise113` =
   `Mint112.PointwiseOnWindow112`) — the sole remaining
   minimal uniformity field on the direct AW15 route:
   existence of the degree-bounded family `P` reading
   `thrBit j x` pointwise on every window-good canonical
   coin (AW15 A3 one-step composed-family pointwise
   correctness at `Dfun89`, with the balanced sample map
   discharged unconditionally in canonical form
   (`canonicalBalanced111`, mint_111) and the subfamily-good
   set exhibited explicitly as
   `WindowGood112 n x (eps/2)` with bad fraction `≤ eps/4`
   (mint_112); per-pair window and reading at `eps/2`
   discharged via Mint88's unrestricted engine (mint_113);
   the uniform per-window catalog, per-pair catalog wiring,
   and degree-`n` uniform family discharged (mint_114));
   alias `ComposedPointwise114` =
   `Mint113.ComposedPointwise113` =
   `Mint73.ComposedPointwise73 Dfun89`).  The selection of
   one `Dfun89`-bounded catalog entry per coin — the
   window depends on `x` through the sampled mean — is the
   locus of the remaining work.
2. `WindowWidth114` — numeric degree budget:
   `2 * delta79(n, eps/2) * n + 2 ≤ Dfun89 n eps` (needs a
   lower bound on `Dfun89` at the `≈ 6.3 * sqrt(n log(1/eps))`
   scale; library has only the upper closed form).
3. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side
   closed under mint_40 for `LTFWeightIndepRestriction` itself.
4. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
5. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
