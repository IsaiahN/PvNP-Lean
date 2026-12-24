# Loop frontierb3b_mint_31: settlement of the unbounded-weight modelling gap (Tier B)

## Verdict: REFUTED + CORRECTED (root cause verified in the kernel)

`lean/FrontierB3bMint31.lean` (namespace `FrontierB3bMint.Mint31`, imports
`FrontierB3bMint30` only; no existing `FrontierB3bMint*.lean` file edited).

### Root cause — VERIFIED, not assumed

`sizeOf C := 2*h+2` (`FrontierB3bMintA.lean:1236`) reads only the hidden-gate
count `h`. `ThrThr2.outW : Fin h → Int`, `ThrThr2.outT : Int` and
`ThrGate.w : Fin n → Int` are never inspected. The adversary family
`advCircuit n k : XorThrThr2 n 1` (both sides: one hidden gate, output weight
`2^k`) has, kernel-checked:

- `sizeOf_advCircuit : sizeOf (advCircuit n k) = 4` for all `k`;
- `W0of_advCircuit : W0of (advCircuit n k) = 2^k`, where
  `W0of C = max |outW|` over both sides;
- `sizeBoundSeq_16_ge_4 : 4 ≤ sizeBoundSeq ε 16` for `0<ε<1`, so the paper
  size gate is satisfied at fixed `n = 16`;
- `advSuper n` has `W0of = 2^{2^n}` at `sizeOf = 4` (output-weight bit-length
  `2^n`, super-polynomial).

Hence the claim `W0(C) ≤ sizeOf C` is **FALSE**, and no `n^{O(1)}` function of
`n` bounds `W0(C)` over size-gated circuits: `slotOf_unbounded_at_fixed_n`
shows `m = B·W0(C)` is unbounded at fixed `n = 16` among circuits with
`sizeOf C ≤ sizeBoundSeq ε 16` (for any `B ≥ 1`). Mint27's degree arithmetic
(`2·L·D0 ≤ n^{1-ε/6}` with `m = B·W0`, `W0` universal) therefore cannot run
uniformly under the current size definition. This is stronger than
"super-polynomial in n": at fixed `n`, `m` is already unbounded.

### Precise false instances (DISCHARGED)

- `not_exists_universal_W0_size4`:
  `¬ ∃ W0, ∀ C, sizeOf C ≤ 4 → BoundedOutWeightCircuit C W0`.
- `not_exists_universal_W0_paperGate16`:
  `¬ ∃ W0, ∀ C : XorThrThr2 16 h, sizeOf C ≤ sizeBoundSeq ε 16 → BoundedOutWeightCircuit C W0`
  (for `0<ε<1`).
- `not_bounded_advCircuit : ¬ BoundedOutWeightCircuit (advCircuit n k) (2^k - 1)`.

**Not claimed:** `¬ Mint25.MissingLemma_AlmanWilliamsPointwise ε`. That
statement lets `P` depend on `C`, and is not refuted by the weight adversary;
it remains the named remaining field (`RemainingField_unboundedOut ε ↔
Mint30.RemainingField_AlmanWilliamsPointwise_unboundedOut ε`). What is refuted
is the uniform-`W0` / bounded-slot reading of the unbounded engine under the
current `sizeOf`.

### Minimal corrected hypothesis + discharged reduction

Mint26 pattern (universal `W0` as an input parameter), plus the
weight-charged-size formulation (`chargedSize C = sizeOf C + W0of C`):

- `CorrectedPointwise ε W0 := Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0`
  with `corrected_of_1hot` / `corrected_capp_of_1hot` discharged from
  `h1hot` via Mint27/Mint30.
- `ChargedPointwise ε K`: the pointwise engine under `chargedSize C ≤ K`
  for a **universal** cap `K` (a cap of `sizeBoundSeq ε n` alone would be
  `n`-dependent and unusable by Mint27). `charged_of_bounded` and
  `charged_of_1hot` discharged; `boundedOutWeight_of_chargedSize_le` and
  `chargedSize_le_of_boundedOutWeight` discharged as the two-way
  charged-size ↔ `BoundedOutWeightCircuit` bridge.

Under capped reduce-loop: the only substantial external sub-theorem remains
`MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` (cited); every reduction
around the corrected hypothesis is discharged.

## Build receipt

- Dependency olean built first via wrapper (owner `mint-31`):
  `lake env lean -R . -o ./.lake/build/lib/lean/FrontierB3bMint30.olean FrontierB3bMint30.lean`
  (`BUILD-END EXIT=0`).
- Main build:
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-31 -Command "cd PvNP-Lean/lean; lake env lean -R . FrontierB3bMint31.lean"`
  → `BUILD-END owner=mint-31 EXIT=0`, plus olean build
  `-o ./.lake/build/lib/lean/FrontierB3bMint31.olean`, `EXIT=0`.
- 0 `sorryAx`; trio axioms `[propext, Classical.choice, Quot.sound]` for all
  twelve `#print axioms` entries (`W0of_advCircuit`, `sizeOf_advCircuit`,
  `not_exists_universal_W0_size4`, `not_exists_universal_W0_paperGate16`,
  `slotOf_unbounded_at_fixed_n`, `W0of_advSuper`, `corrected_of_1hot`,
  `corrected_capp_of_1hot`, `charged_of_bounded`, `charged_of_1hot`,
  `boundedOutWeight_of_chargedSize_le`, `chargedSize_le_of_boundedOutWeight`).

## Tier B open-field list (updated)

1. `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped Õ(√m)
2. `Mint25.MissingLemma_AlmanWilliamsPointwise ε` (`RemainingField_unboundedOut`) — named; now requires corrected (universal-`W0` / charged-size) hypothesis for any 1hotSUM discharge
3. `MissingLemma_LTFWeightIndepRestriction` — cited, capped
4. `dial_46` pipeline — DONE `6cdc6b92` (restriction fails at depth≥3; depth-2 live via CTW/Nag)

No P=NP/P!=NP claim.
