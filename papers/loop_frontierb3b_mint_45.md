# Loop frontierb3b_mint_45: the general recursive depth-3 counting algorithm on the traced side (Tier B→C milestone, room `mint_45`)

HEAD at start: `e168657b`. Build: `lean-build-slot` wrapper, owner `mint-45`,
command `cd lean; lake env lean -R . FrontierB3bMint45.lean` → **EXIT=0**, no
`error` lines; all 14 `#print axioms` show **trio axioms only**
(`propext`, `Classical.choice`, `Quot.sound`), **0 `sorryAx`**.
Deliverables: `lean/FrontierB3bMint45.lean` (namespace
`FrontierB3bMint.Mint45`, new file, no existing Mint file edited, no
cslib-frontier imports — only in-repo `FrontierB3bShadow`, whose olean is
present), this record. No P=NP / P!=NP claim.

## Verdict: DISCHARGED on the traced side; traceless side unchanged (banked wall, not this scope)

The general recursive depth-d counting algorithm now exists in Lean for
**poly-bond (traced) circuits**: the count distribution is pushed through
each layer **exactly** (grouping by block-count fibers), by induction
over depth, with cost `≤ depth × (n+1)^K` — all kernel-proved. For
depth-3 specifically, `capp_approx_depth3_of_polyBond` computes
`P[C(x)=1]` (as the rational `count / 2^n`) **exactly** (error 0 — the
recursion loses nothing, so the o(1) target of the CAPP program is met
at 0) at cost `≤ 3·(n+1)^K`. The one induction step that exceeds this
loop — bond preservation through composition — is isolated as the named,
uninhabited field `RemainingField_BondPreservation`; the depth-3 theorem
does **not** need it (certificates are given per layer), it is needed
only when certificates must be *derived* for composites.

## The traced/poly-bond class (checkable predicate, not a comment)

- `BondCert a`: block partition `assign : Fin a -> Fin numBlocks`, block
  size bound `blockBound` (with the block-size proof field), common-cause
  `rank`. `certSize = (blockBound+1)^numBlocks × (rank+1) × (a+1)`.
- `PolyBond c K`: `certSize ≤ (a+1)^K`.
- `CertSound c f`: the read map factors through the block-count vector
  (`f = F ∘ blockCounts c`). This single clause covers the banked traced
  families: block-local (F reads per-block counts), nested (count vector
  refines), IRM-like / low-rank common-cause (`numBlocks` = rank of
  latent counts), count-measurable top (`numBlocks = 1`, F reads total
  weight). `CountMeasurable` names the n+1-class top read.
- `TracedLayer n`: uniform-width layer with its certificate; circuits are
  layer lists; scope gate is `PolyBond` per layer. A circuit without a
  per-layer poly certificate is outside every theorem in the file.

## Depth-2 provenance chain → depth-3 transform constraints (steering addendum)

Derived from the mint_28/30/32/40 depth-2 chain (CAPP witness
bounded-out-weight + corrected universal-`W0` → transfer → scoped
synthesis; unconditional Thm 4.5 at mint_40; AW15 Thm 1.1 the one named
external step). That chain passes upward a **poly-size state** — a
finite witness each phase reads, error o(1) across phases, certificate
transferred round-by-round. The depth-3 transform must preserve exactly
these three things; each is now a Lean side-condition:

1. **Finite representation** — the state a phase hands up is the
   block-count state `countState c d` (fiber sums over block-count
   vectors). Its support is the realized count-vector set, card
   `≤ certSize` (`state_poly_size`), and the next phase's pushforward
   depends **only** on it (`pushViaCounts_of_countState`). This is the
   poly-size sufficient statistic the depth-2 chain passes upward, made
   finite by the bond.
2. **Error propagation** — per-phase exactness (`push_comp`,
   `pushBool_comp`) gives total error exactly 0, hence o(1) across
   phases for every tolerance (`error_propagation_bound`).
3. **Transferable certificate (lockstep)** — `RemainingField_BondPreservation`:
   the bond must survive composition round-by-round. Isolated, not
   discharged; `capp_of_bondPreservation` wires it through when present.

The χ-conditions (exchangeability/order-statistic properties the top
phase consumes) are `FiberUniform` (constant on bond fibers).
Discharged in this file: uniform input (`fiberUniform_uniform`) and
count-measurable distributions on a one-block bond
(`fiberUniform_of_weightDist` — the n+1 count classes); block, nested
and low-rank are discharged uniformly by `CertSound` + `PolyBond`
(the factorization **is** their order-statistic property).
Fiber-uniform distributions are reconstructible from the count state up
to fiber cardinality (`fiberUniform_state_eq`).

`depth3_step_requires_polyBond` encodes the requirement as a theorem:
poly-size bond certificates on all three layers **then** the depth-3
phase is exact. Contrapositive as documentation: a traceless
flat-spectrum middle layer has no poly-size bond — banked evidence is
dial_68's exact rank measurement (ORTH layer-1 tensor rank
`5 → 26 → 64 → 128 = 2^{n/2}`, min bond `2^{Θ(n)}`, Python exact;
`papers/banked_orth_traceless.md`), and in Lean the trivial
singleton-block escape — the only certificate a structure-free map
admits — is proved non-poly for `n ≥ 16` (`singletonCert_not_polyBond`:
`(n+1)^3 < 2^n`, `cube_lt_two_pow`). So the traced algorithm cannot
cheat its way onto traceless wirings.

## Theorems in `FrontierB3bMint45.lean` (all trio axioms)

`push_eq_pushViaCounts` (bond-grouped algorithm = exact pushforward, one
phase) · `push_comp` / `pushBool_comp` (per-phase exactness) ·
`runLayers_eq` (induction over depth) · `acceptCount_exact` (full run =
brute force) · `error_propagation_bound` (error 0, o(1)) ·
`CountVecs_card_le`, `pow_le_certSize`, `layerCost_le_certSize`,
`runCost_le` (cost as theorem) · `capp_approx_depth3_of_polyBond`
(main theorem: exact count, cost `≤ 3·(n+1)^K`, exact probability) ·
`depth3_step_requires_polyBond` · `capp_of_bondPreservation` (conditional
on the named field) · `singletonCert_not_polyBond` (scope gate) ·
`fiberUniform_uniform`, `fiberUniform_of_weightDist`,
`fiberUniform_state_eq`, `pushViaCounts_of_countState`,
`state_poly_size` (transform side-conditions).

## Pathmap addendum (to `papers/loop_pathmap_01.md`, Tree P / B3b branch)

New node **B3b-mint45 (traced depth-3 algorithm)**: children = per-layer
`BondCert` + `CertSound` (given, checkable) → exact recursion
(discharged) → `capp_approx_depth3_of_polyBond` (discharged). Remaining
leaves on this branch: `RemainingField_BondPreservation` (FORMALIZATION:
one loop — composite certificates for block/nested/low-rank; the field
is stated over `g ∘ f` for arbitrary widths) and the traceless arm
(EXTERNAL-BLOCKED: banked walls dial_67/68/69, no Lean loop can close
it; see `papers/banked_orth_traceless.md`). Depth-2 chain nodes
(mint_28/30/32/40) are unchanged and remain the provenance for the
transform constraints above.

## Tier B open-field list (updated)

Named, uninhabited fields carried by the B3b Mint chain (a field is
discharged exactly when a theorem in some Mint file inhabits it — none
below is claimed inhabited by this room):

| Field | Room | Status |
|---|---|---|
| `Mint33.RemainingField_SymmThresholdBits` (= `Mint42.RemainingField_WholeCubeAssembly`) | mint_33/42 | OPEN (AW15 Thm 1.1 engine) |
| `Mint35.MissingLemma_SpectralLO` / `MissingLemma_SpectralLO_restriction` | mint_35/38/44 | OPEN (per-column majorant) |
| `Mint37.MissingLemma_LocalLimitLO` / `MissingLemma_LocalLimitLO_restriction` | mint_37/38/44 | OPEN |
| `Mint31/32` corrected/charged hypotheses (`h1hot`) | mint_31/32/44 | OPEN (AW15 pointwise engine) |
| **`Mint45.RemainingField_BondPreservation`** | **mint_45 (new)** | **OPEN (this room's named field)** |

New in this room only: `RemainingField_BondPreservation`. Everything
else in the file is discharged; the depth-3 traced result is
unconditional given per-layer certificates.

## What remains open (honest list)

1. `RemainingField_BondPreservation` — derived certificates for
   composites (one loop; would extend the algorithm from given
   certificates to certificate synthesis).
2. The traceless arm — banked wall, explicitly not this scope.
3. Certificate *synthesis* from raw weights (finding the block
   partition / rank from the circuit description) — not formalized;
   certificates are inputs, which is exactly the depth-2 chain's
   witness-discipline (pass the state up, don't rediscover it).

## Receipts

- Build: wrapper `lean-build-slot.ps1 -Mode Run -Owner mint-45`,
  `cd lean; lake env lean -R . FrontierB3bMint45.lean` → EXIT=0, 0 errors.
  Axioms: all 14 `#print axioms` = `[propext, Classical.choice,
  Quot.sound]` (trio); no `sorryAx`; no `True`-trivial verdict
  (verdict is carried by `capp_approx_depth3_of_polyBond` /
  `depth3_step_requires_polyBond`).
- Committed (explicit files only): `lean/FrontierB3bMint45.lean`,
  `papers/loop_frontierb3b_mint_45.md`. Sister untracked/modified files
  in the tree (`lean/FrontierB3bMint41.lean` modified, test files, etc.)
  left untouched.
- No P=NP / P!=NP claim.
