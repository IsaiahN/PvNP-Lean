# Loop frontierb3b_mint_26: the SECOND engine `MissingLemma_Thm45AvgCoverageBounded` — existential-`W` artifact diagnosed; universal-`W0` bounded-weight engine DISCHARGED unconditionally; unbounded-weight gap reduced to LTF weight-independent restriction

DECIDES: `MissingLemma_Thm45AvgCoverageBounded (ε)` — the SECOND engine (CTW
STOC2026 Thm 4.5 random-restriction average-coverage bound under
`BoundedWeightCircuit`), fixed by mint_24 (643ad8e9 / 659648b1). Branch N2.B of
`papers/pathmap_verdict_strict.md` (the CTW STOC2026 depth-2 THR∘THR CAPP shape;
Chen-Tal-Wang, "Super-quadratic Lower Bounds for Depth-2 Linear Threshold
Circuits", STOC 2026, doi 10.1145/3798129.3800802, ECCC TR26-039).
HOURS: one Python numeric & edge-case check (all `ε ∈ {0.1, 0.25, 0.5, 0.75,
0.9}` + Monte Carlo LTF non-constancy across Majority / geometric / heavy-light
weights); one separate Lean file (`lean/FrontierB3bMint26.lean`, namespace
`FrontierB3bMint.Mint26`, importing `FrontierB3bMint`, no main-file edit) built
via the serialized slot (wrapper, owner mint-26): EXIT=0, 0 warnings, 0 errors,
0 sorryAx, trio axioms `[propext, Classical.choice, Quot.sound]`.
PRIOR CASE: mint_24 (643ad8e9 Lean / 659648b1 record): named `BoundedWeightCircuit`
and `MissingLemma_Thm45AvgCoverageBounded (ε)` /
`MissingLemma_Thm45PartitionSelectionBounded (ε)` with Markov reduction
`thm45_of_avgCoverageBounded`. mint_25 (01d8e5b7 Lean / e023902c record):
refuted mint_23's whole-subcube `MissingLemma_AlmanWilliams1hotSUM`, named the
true pointwise engine (`MissingLemma_AlmanWilliamsPointwise` /
`…1hotSUMPointwise`), and re-established the N2.B.4 reduction.
ANALOGUE: the repo's own EO/Sperner + √-averaging machinery already banked in
`FrontierB3bMintA` / `FrontierB3bMintB` / `FrontierB3bMint`
(`gateBadSpecs_le`, `absWeightIn_mul_FmaxSpec_le_sqrt`,
`sum_card_inter_powersetCard`, `supp_div_sqrt_le`, `tendsto_majorant_paper2`)
proves the bounded-weight random-restriction average-coverage bound
unconditionally for every constant weight bound `W0 : Nat`; for arbitrary
unbounded `Int` weights, the external analogue is Peres (2004) / Kane (2014) /
CTW STOC2026's weight-independent LTF random-restriction bound (`≤ C0 · k / √n`).
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower bound, no
unconditional fast-CAPP claim. The bounded-weight Thm 4.5 engine (universal
`W0 : Nat`) is GENUINELY DISCHARGED unconditionally in Lean; the remaining
unbounded-weight gap (`MissingLemma_Thm45AvgCoverage ε`) is honestly named and
reduced to the cited external theorem `MissingLemma_LTFWeightIndepRestriction`
(uninhabited, no instance claimed).

HEAD at room start: `e023902c` (mint_25 record). Working tree carried only
sister untracked `lean/FrontierB3bShadow.olean`, `lean/buildlog.txt`,
`mint25_anf_check.py`, `mint25_numeric_check.py` (all left untouched). Per the
concurrency-safe pattern of mint_25, all Stage 66 Lean work lives in its own
file `lean/FrontierB3bMint26.lean` (`FrontierB3bMint.Mint26`, importing
`FrontierB3bMint`); `lean/FrontierB3bMint.lean` was NOT edited.

## STAGE 66: THREE-PART DISPOSITION OF THE SECOND ENGINE (N2.B.5)

### 66a. Quantifier-bug diagnosis + artifact discharge of Stage 62's `MissingLemma_Thm45AvgCoverageBounded (ε)`

In Stage 62 (`lean/FrontierB3bMint.lean:5567`), mint_24 stated:

```lean
def MissingLemma_Thm45AvgCoverageBounded (ε : ℝ) : Prop :=
  ∃ (part : ∀ {n h : Nat}, XorThrThr2 n h → Finset (Fin n))
    (errAvg : Nat → ℝ) (W : Nat → Nat),
    ...
    ∀ {n h : Nat} (C : XorThrThr2 n h), sizeOf C ≤ sizeBoundSeq ε n →
      BoundedWeightCircuit C (W n) →
      (∑ w : Spec (part C), (nonConstCount C (part C) (extendSpec w) : ℝ)) /
          (2 : ℝ) ^ (n - (part C).card) ≤ (boundBSeq ε n : ℝ) * errAvg n
```

Because `W : Nat → Nat` is **existentially** quantified, setting `W := fun _ => 0`
and `errAvg := fun _ => 0` forces every hidden gate of `C` to have all-zero
weights (`BoundedWeight 0 g → ∀ j, g.w j = 0`), making every hidden gate
constant on every column (`nonConstCount = 0`). Thus:

- `thm45AvgCoverageBounded_artifact : 0 < ε → ε < 1 → MissingLemma_Thm45AvgCoverageBounded ε`
  — **DISCHARGED (ARTIFACT)**.
- `thm45PartitionSelectionBounded_artifact : 0 < ε → ε < 1 → MissingLemma_Thm45PartitionSelectionBounded ε`
  — **DISCHARGED (ARTIFACT)** via `thm45_of_avgCoverageBounded`.

**Honest statement:** like mint_22's `MissingLemma_Thm52LowDegreeFamilySpec`,
Stage 62's existential-`W` statement is a vacuous modelling artifact — NOT a real
proof of Thm 4.5.

### 66b. NON-VACUOUS universal-`W0` bounded-weight engine — **UNCONDITIONALLY DISCHARGED**

Fixing the quantifier so the weight bound `W0 : Nat` is **universal** (an input
parameter, not existential) yields the paper-faithful bounded-weight statements:

- `MissingLemma_Thm45AvgCoverageUniform (ε : ℝ) (W0 : Nat) : Prop`
- `MissingLemma_Thm45PartitionSelectionUniform (ε : ℝ) (W0 : Nat) : Prop`

**UNCONDITIONAL DISCHARGE (kernel-checked, 0 external hypotheses):**

- `thm45AvgCoverageUniform_discharged {ε} (hε0 : 0 < ε) (hε1 : ε < 1) (W0 : Nat) : MissingLemma_Thm45AvgCoverageUniform ε W0`
- `thm45PartitionSelectionUniform_discharged {ε} (hε0 : 0 < ε) (hε1 : ε < 1) (W0 : Nat) : MissingLemma_Thm45PartitionSelectionUniform ε W0`
- `thm45AvgCoverageBounded_of_uniform : MissingLemma_Thm45AvgCoverageUniform ε W0 → MissingLemma_Thm45AvgCoverageBounded ε`
  (showing Stage 62's statement is also inhabited with ANY constant `W := fun _ => W0`, not merely `W = 0`).

**Proof architecture (reusing banked EO/Sperner + √-averaging):**
1. Per-column fiber bound (`sum_nonConstCount_le_fiber`, using `gateBadSpecs_le`):
   `∑ w : Spec I, nonConstCount C I (extendSpec w) ≤ ∑_g absWeightIn g I * FmaxSpec g I`.
2. Per-gate √-averaging over all `k`-partitions (`sum_absWeightIn_mul_FmaxSpec_le_sqrt_majorant`,
   using `absWeightIn_mul_FmaxSpec_le_sqrt`, `suppOutsideCount_eq`,
   `sum_card_inter_powersetCard`, and `supp_div_sqrt_le` (`s / √(s - k + 1) ≤ 2k + √(2n)`)):
   `∑_{|I'|=k} absWeightIn g I' * FmaxSpec g I' ≤ (2k + √(2n)) · W0 · 2^{n-k} · C(n-1, k-1)`.
3. Pigeonhole over `I ∈ powersetCard k univ` (`exists_avg_partition_nonConstCount_le_sum`
   + `exists_partition_avg_nonConstCount_le`): some `k`-partition `I` achieves
   average `nonConstCount ≤ (2h · k · W0) · (2k + √(2n)) / n`.
4. Edge cases & convergence (`errAvgUniform`, `tendsto_errAvgUniform`):
   - At `n = 0`: `Fin 0 → Bool` is a subsingleton, so `nonConstCount = 0` (`nonConstCount_eq_zero_of_n_zero`).
   - At `n ≥ 1`: `0 < partKSeq ε n ≤ n` (`partKSeq_pos_of_pos`, `partKSeq_le_self`),
     `0 < boundBSeq ε n` (`boundBSeq_pos_of_pos`), `2h ≤ sizeBoundSeq ε n`, and
     `(B + 1) ≤ 2B` so `errAvgUniform ε W0 n ≤ 2 * majorant(n) → 0` by
     `tendsto_majorant_paper2 hε0 hε1 W0`.
5. Markov reduction (`thm45PartitionSelectionUniform_of_avgCoverageUniform`):
   gives `MissingLemma_Thm45PartitionSelectionUniform ε W0` unconditionally.

### 66c. Honest remaining gap for UNBOUNDED `Int` weights — **REDUCED (CAPPED)**

The EO/Sperner bound scales linearly with `W0` (so it handles any constant `W0`
or `W n = o(n^{ε/5})`, but NOT arbitrary unbounded `Int` weights up to Muroga's
`2^{O(n log n)}`). To discharge mint_22's unbounded-weight
`MissingLemma_Thm45AvgCoverage ε`, one needs a weight-independent LTF
random-restriction bound:

- `MissingLemma_LTFWeightIndepRestriction : Prop` — **NAMED CITED EXTERNAL THEOREM**
  (Peres 2004 / Kane 2014 / CTW STOC2026: for every `g : ThrGate n` with
  arbitrary `Int` weights and `0 < k ≤ n`,
  `∑_{|I|=k} gateBadSpecs g I ≤ C0 · (k / √n) · 2^{n-k} · C(n, k)`).
  Uninhabited; no instance claimed; reduce-loop CAPPED here.
- `thm45AvgCoverage_of_ltfWeightIndepRestriction : 0 < ε → ε < 1 → MissingLemma_LTFWeightIndepRestriction → MissingLemma_Thm45AvgCoverage ε` — **DISCHARGED (REDUCTION)**.
- `thm45PartitionSelection_of_ltfWeightIndepRestriction : 0 < ε → ε < 1 → MissingLemma_LTFWeightIndepRestriction → MissingLemma_Thm45PartitionSelection ε` — **DISCHARGED (REDUCTION)** via `thm45_of_avgCoverage`.

## PER-LEMMA VERDICT

| Lemma (Tier B N2.B) | Verdict | Receipt |
|---|---|---|
| N2.B.5 `MissingLemma_Thm45AvgCoverageBounded (ε)` (mint_24) | **DISCHARGED (ARTIFACT)** via existential `W := 0`; also inhabited for any constant `W0` via `thm45AvgCoverageBounded_of_uniform` | `67c45668` + EXIT=0 + trio |
| N2.B.5 `MissingLemma_Thm45AvgCoverageUniform (ε) (W0)` (corrected, universal `W0`) | **DISCHARGED UNCONDITIONALLY** for all `0 < ε < 1`, `∀ W0 : Nat` (`thm45AvgCoverageUniform_discharged`) | `67c45668` + EXIT=0 + trio |
| N2.B.5 `MissingLemma_Thm45PartitionSelectionUniform (ε) (W0)` (universal `W0`) | **DISCHARGED UNCONDITIONALLY** for all `0 < ε < 1`, `∀ W0 : Nat` (`thm45PartitionSelectionUniform_discharged`) | `67c45668` + EXIT=0 + trio |
| N2.B.5 `MissingLemma_Thm45AvgCoverage (ε)` (mint_22, UNBOUNDED `Int` weights) | **REDUCED** to cited external theorem `MissingLemma_LTFWeightIndepRestriction` (`thm45AvgCoverage_of_ltfWeightIndepRestriction`, DISCHARGED); external theorem uninhabited (CAPPED) | `67c45668` + EXIT=0 + trio |
| N2.B.4 `MissingLemma_AlmanWilliamsPointwise` / `…1hotSUMPointwise` | OPEN (mint_25, unchanged) | mint_25 `01d8e5b7` |
| N2.B.6 `dial_46` pipeline | OPEN (unchanged, NOT landed) | — |

## UPDATED TIER B OPEN-FIELD LIST (N2.B)

Previous (mint_25): 5 named (`MissingLemma_AlmanWilliamsPointwise`,
`MissingLemma_AlmanWilliams1hotSUMPointwise`,
`MissingLemma_Thm45AvgCoverageBounded`,
`MissingLemma_Thm45PartitionSelectionBounded`, `dial_46`).

- N2.B.1 Mint stages: D (unchanged).
- N2.B.2 `runtime_rel_scaled`: D (unchanged).
- N2.B.3 `hL`: CLOSED (unchanged).
- N2.B.4 Thm 5.2: OPEN on `MissingLemma_AlmanWilliamsPointwise` /
  `MissingLemma_AlmanWilliams1hotSUMPointwise` (mint_25, unchanged).
- N2.B.5 `sens_bound` / Thm 4.5:
  - **BOUNDED-WEIGHT SUBCLASS (`∀ W0 : Nat`)**: **CLOSED (DISCHARGED UNCONDITIONALLY)** —
    both `MissingLemma_Thm45AvgCoverageUniform ε W0` and
    `MissingLemma_Thm45PartitionSelectionUniform ε W0` are proved in Lean
    (`67c45668`) with 0 external hypotheses; Stage 62's existential-`W`
    `MissingLemma_Thm45AvgCoverageBounded` / `…PartitionSelectionBounded` are
    also closed (and their existential-`W` quantifier bug is documented).
  - **UNBOUNDED-WEIGHT FULL CLASS (`Int` weights)**: OPEN on a single cited
    external theorem `MissingLemma_LTFWeightIndepRestriction` (Peres 2004 /
    Kane 2014 / CTW STOC2026), with reduction to `MissingLemma_Thm45AvgCoverage`
    and `MissingLemma_Thm45PartitionSelection` DISCHARGED.
- N2.B.6 `dial_46` pipeline: O (unchanged, NOT landed).
- (N3.4 `haccUngated`, N4.2 unconditional synthesis: O, unchanged.)

N_before = 5 named (mint_25). N_after = 4 named:
`MissingLemma_AlmanWilliamsPointwise`, `MissingLemma_AlmanWilliams1hotSUMPointwise`,
`MissingLemma_LTFWeightIndepRestriction` (unbounded-weight Thm 4.5 residue; the
bounded-weight `Thm45AvgCoverageUniform` and `Thm45PartitionSelectionUniform`
fields are CLOSED/DISCHARGED), and `dial_46`. Net shift: 5 → 4 (+1 closed,
bounded-weight Thm 4.5 engine discharged unconditionally).

## DOPPLER FIELDS

- N_before (mint_25 after): 5 named.
- N_after: 4 named (`AlmanWilliamsPointwise`, `AlmanWilliams1hotSUMPointwise`,
  `LTFWeightIndepRestriction`, `dial_46`).
- net shift: 5 to 4 (+1); the entire bounded-weight Thm 4.5 engine
  (`MissingLemma_Thm45AvgCoverageUniform` + `MissingLemma_Thm45PartitionSelectionUniform`)
  is DISCHARGED unconditionally in Lean, and the unbounded-weight Thm 4.5
  statement is cleanly reduced to one cited external theorem
  (`MissingLemma_LTFWeightIndepRestriction`).
- depth: text depth 2 (in-repo EO/Sperner + √-averaging vs Peres/Kane/CTW
  weight-independent LTF restriction).
- error_named: Stage 62's `MissingLemma_Thm45AvgCoverageBounded` quantified `W`
  existentially (`∃ W`), permitting the vacuous witness `W := fun _ => 0`.
  Fixing `W0` to universal reveals that the bounded-weight engine is actually
  unconditionally provable from the repo's already-banked EO/Sperner +
  √-averaging lemmas, while the genuine external theorem is weight-independent
  LTF restriction for arbitrary `Int` weights.

## COMMITS

- Lean commit: `67c45668` (`lean/FrontierB3bMint26.lean`, namespace
  `FrontierB3bMint.Mint26`, Stage 66a/66b/66c + `#print axioms` lines).
  Explicit pathspec only; no root oleans created; sister untracked files
  untouched; main file `lean/FrontierB3bMint.lean` NOT edited.
- Record + addendum commit: `papers/loop_frontierb3b_mint_26.md` +
  `papers/pathmap_verdict_strict.md`.

## BUILD RECEIPT

- Command (via serialized slot wrapper, owner `mint-26`):
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-26 -Command "cd lean; lake env lean -R . FrontierB3bMint26.lean"`
- Result: `BUILD-END owner=mint-26 EXIT=0`, 0 warnings, 0 errors, 0 `sorryAx`.
- Axioms (`#print axioms` on all 7 theorems):
  - `FrontierB3bMint.Mint26.thm45AvgCoverageBounded_artifact`: `[propext, Classical.choice, Quot.sound]`
  - `FrontierB3bMint.Mint26.thm45PartitionSelectionBounded_artifact`: `[propext, Classical.choice, Quot.sound]`
  - `FrontierB3bMint.Mint26.thm45AvgCoverageUniform_discharged`: `[propext, Classical.choice, Quot.sound]`
  - `FrontierB3bMint.Mint26.thm45PartitionSelectionUniform_discharged`: `[propext, Classical.choice, Quot.sound]`
  - `FrontierB3bMint.Mint26.thm45AvgCoverageBounded_of_uniform`: `[propext, Classical.choice, Quot.sound]`
  - `FrontierB3bMint.Mint26.thm45AvgCoverage_of_ltfWeightIndepRestriction`: `[propext, Classical.choice, Quot.sound]`
  - `FrontierB3bMint.Mint26.thm45PartitionSelection_of_ltfWeightIndepRestriction`: `[propext, Classical.choice, Quot.sound]`
- No P=NP / P!=NP claim.
