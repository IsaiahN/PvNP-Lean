# Loop frontierb3b_mint_42: whole-cube assembly — covering route REFUTED by counting

Scope: Tier B frontier link, final assembly step. Direct (no subagent build —
imports only in-repo oleans present; cslib restored as named hypotheses).
No P=NP/P!=NP claim.

## Verdict: PARTIAL (refuted covering route + named assembly field)

`lean/FrontierB3bMint42.lean` (`FrontierB3bMint.Mint42`, imports `FrontierB3bMint33`
only; kernel `EXIT=0`, 0 `sorryAx`, `mint42_verdict` axiom-free):

- **REFUTED (covering route):** `cover_card_ge` — any cover of the `2^m`-point cube
  by subcubes each with at most `B` free coordinates has at least `2^(m-B)`
  members (for `B ≤ m`). Consequences: Hamming-shell covers, geometric shrinking
  to `≤ m/2` free coordinates, and restriction-averaging covers all fail — any
  deterministic cover needs exponentially many subcubes in the gap `m-B`.
  Proved from `subcubePts_card_le` (`#subcube ≤ 2^{#free}`, injection into free
  assignments) + union bound.
- **NAMED FIELD (not discharged):** `RemainingField_WholeCubeAssembly γ` :=
  `Mint33.RemainingField_SymmThresholdBits γ` — the abstract whole-cube pointwise
  `1hotSUM` list approximation (cslib #16252-absent). Wiring discharged:
  `symmThresholdBits_of_assembly`, `tilde_of_assembly`
  (via `Mint33.tilde_of_remainingField`, assembly → Mint27 Tilde engine).
- The shell-partition idea (m+1 Hamming shells) fails exactly at the counting
  bound: shells are not subcubes and subcubes meeting a shell retain the same
  size bound.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-42
  -Command "cd lean; lake env lean -R . FrontierB3bMint42.lean"`
- `BUILD-END owner=mint-42 EXIT=0`, 0 `sorryAx`, `mint42_verdict` axiom-free.
- No cslib import (oleans take hours to build here) — cslib results restored
  as named hypotheses only.

## Tier B open-field list (updated)

1. `RemainingField_SymmThresholdBits γ` / `RemainingField_WholeCubeAssembly` —
   the whole-cube assembly; covering route now **refuted** (exponential lower
   bound), the abstract statement open.
2. `MissingLemma_SpectralLO_restriction` / `LocalLimitLO_restriction` — named;
   restriction side closed under mint_40 for `LTFWeightIndepRestriction` itself.
3. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 / charged size) — mint_31.
4. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
