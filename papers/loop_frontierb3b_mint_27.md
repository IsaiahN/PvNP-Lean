# Loop frontierb3b_mint_27: `MissingLemma_AlmanWilliams1hotSUMPointwise` REFUTED (Smolensky 1993 `MAJ` lower bound); Razborov–Smolensky `OR` DISCHARGED; corrected `Õ(√m)` engine NAMED and reduced to bounded-output-weight `AlmanWilliamsPointwise`

DECIDES: `MissingLemma_AlmanWilliams1hotSUMPointwise` — the pointwise `1hotSUM`
engine mint_25 landed (`01d8e5b7`) after refuting mint_23's whole-subcube
`MissingLemma_AlmanWilliams1hotSUM`, and its link to
`MissingLemma_AlmanWilliamsPointwise` (N2.B.4 of `papers/pathmap_verdict_strict.md`,
CTW STOC 2026 depth-2 `THR ∘ THR` CAPP shape; Chen–Tal–Wang, "Super-quadratic
Lower Bounds for Depth-2 Linear Threshold Circuits", STOC 2026, doi
10.1145/3798129.3800802, ECCC TR26-039).
HOURS: one Python binomial-tail numeric check (`t = 2..15`, confirming
`(∑_{i > m/2 + ⌊√m⌋} C(m, i)) / 2^m ≥ 0.01` for `m = 2^t`, `t ≥ 3`, converging
to `1 - Φ(2) ≈ 0.02275`); one separate Lean file (`lean/FrontierB3bMint27.lean`,
namespace `FrontierB3bMint.Mint27`, importing `FrontierB3bMint25`, no main-file
or `FrontierB3bMint25.lean` edit) built via the serialized slot (wrapper, owner
`mint-27`): `EXIT=0`, 0 warnings, 0 errors, 0 `sorryAx`, trio axioms
`[propext, Classical.choice, Quot.sound]`.
PRIOR CASE: mint_25 (`01d8e5b7` Lean / `e023902c` record): refuted mint_23's
whole-subcube `MissingLemma_AlmanWilliams1hotSUM`, named the pointwise fields
`MissingLemma_AlmanWilliams1hotSUMPointwise` and
`MissingLemma_AlmanWilliamsPointwise`, and re-established
`thm52SpecOnly_of_pointwise`. mint_26 (`67c45668` Lean / `f07c3244` record):
discharged bounded-weight Thm 4.5 (`MissingLemma_Thm45AvgCoverageUniform` /
`…PartitionSelectionUniform`) unconditionally and reduced unbounded-weight Thm
4.5 to `MissingLemma_LTFWeightIndepRestriction`.
ANALOGUE:
- **Refutation:** Smolensky (1993) / Razborov (1987) linear-algebraic degree
  lower bound for `MAJ_m` over `F₂`: any degree-`D` polynomial over `ZMod 2`
  agrees with `MAJ_{2k+1}` on at most `∑_{i=0}^{k+D} C(2k+1, i)` inputs; for
  `D ≤ √m`, the complementary tail `(∑_{i=k+D+1}^{2k+1} C(2k+1, i)) / 2^{2k+1}`
  is bounded below by a positive constant (`→ 1 - Φ(2) ≈ 0.02275`), contradicting
  `errProb m → 0`. Alman–Williams (2015) achieves degree `O(√(m log(1/δ)))`
  (slides: `Õ(√m)`), NOT literal `D ≤ √m`.
- **Building block:** Razborov–Smolensky (1987) probabilistic polynomial for
  `OR_m` over `F₂` of degree `k` with exact pointwise error `≤ (1/2)^k`.
- **Reduction:** CTW Lemma 5.1 → Thm 5.2 composition: on a `GoodColumn` with
  `≤ B = boundBSeq ε n` non-constant hidden gates and output-gate weight bound
  `W0`, each output threshold reduces to an unweighted sum of `m = B · W0`
  literals, whose `L = ⌈log₂(m+1)⌉` sum bits compose with the threshold predicate
  to degree `2 · L · m^{1/2 + γ} ≤ n^{1 - ε/6}` for `0 < γ < ε / 24`.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower bound, no
unconditional fast-CAPP claim. The refutation (`not_missingLemma_AlmanWilliams1hotSUMPointwise`),
the Razborov–Smolensky `OR` building block (`razborovSmolensky_OR`), and the
bounded-output-weight `1hotSUM → Pointwise` reduction
(`almanWilliamsPointwiseOutBounded_of_1hotSUMTilde`) are kernel-checked; the
corrected `Õ(√m)` engine `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde (γ)` is
NAMED (uninhabited, CAPPED at the cited external theorem Alman–Williams 2015 /
CTW Lemma 5.1); unbounded output weights (`MissingLemma_AlmanWilliamsPointwise`)
remain separately open.

HEAD at room start: `c98c5f8d`. Working tree carried sister untracked files
`lean/FrontierB3bShadow.olean`, `lean/buildlog.txt`, `mint25_anf_check.py`,
`mint25_numeric_check.py` (all left untouched). All Stage 67 Lean work lives in
its own file `lean/FrontierB3bMint27.lean` (`FrontierB3bMint.Mint27`, importing
`FrontierB3bMint25`); neither `lean/FrontierB3bMint.lean` nor
`lean/FrontierB3bMint25.lean` was edited.

## STAGE 67: THREE-PART DISPOSITION OF THE FIRST ENGINE (N2.B.4)

### 67a. `MissingLemma_AlmanWilliams1hotSUMPointwise` REFUTED (DISCHARGED)

`not_missingLemma_AlmanWilliams1hotSUMPointwise : ¬ Mint25.MissingLemma_AlmanWilliams1hotSUMPointwise`.

Mint_25 fixed mint_23's whole-subcube bug to **pointwise**, but inherited the
literal degree bound `(D : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2)` — dropping the `Õ`
factor (`O(√(log(1/δ)))`) from Alman–Williams 2015's `O(√(m log(1/δ)))` / slides'
`Õ(√m)`. With `errProb m → 0` and literal `D ≤ √m`, the statement is FALSE:

1. **Bit `t - 1` of `1hotSUM` at `m = 2^t - 1 = 2k + 1` is `MAJ_m`**
   (`oneHotSumBits_maj`): since `N = ∑ x_i ∈ [0, 2^t - 1]`,
   `(N / 2^{t-1}) % 2 = 1 ↔ N ≥ 2^{t-1} = k + 1 ↔ majBit k x = 1`.
2. **Smolensky's (1993) linear-algebraic lower bound** (`smolensky_maj_card_le`):
   - Every function on `{x : |supp(x)| ≤ k}` agrees with a multilinear `ZMod 2`
     polynomial of degree `≤ k` (`exists_lowDeg_eq_on_lowWeight`, triangular
     basis induction).
   - By coordinate flip `flipVec`, every function on `{x : |supp(x)| ≥ k + 1}`
     agrees with a degree-`≤ k` polynomial (`exists_lowDeg_eq_on_highWeight`).
   - If a degree-`D` polynomial `p` agrees with `majBit k` on `S ⊆ {0,1}^{2k+1}`,
     then every `f : S → ZMod 2` equals `q₀ · (1 + p) + q₁ · p` on `S`, which
     lies in `lowDegSubmodule (2k + 1) (k + D)`. Hence the restriction map from
     `lowDegBasis (2k + 1) (k + D) → ZMod 2` to `S → ZMod 2` is surjective, so
     `|S| ≤ ∑_{i=0}^{k+D} C(2k+1, i)` (`card_lowDegBasis`).
3. **Elementary binomial-tail lower bound** (`binom_tail_ge_const`):
   for `k ≥ 127` (`m = 2k + 1 ≥ 255`) and `D ≤ √(2k + 1)`, comparing the upper
   tail `∑_{i=k+D+1}^{2k+1} C(2k+1, i)` against the middle strip via the
   elementary ratio bound `choose_ratio_ge_exp_neg32` (`exp(-2x) ≤ 1 - x`) yields
   `(∑_{i=k+D+1}^{2k+1} C(2k+1, i)) / 2^{2k+1} ≥ smolenskyTailConst := 1 / (2 * (Real.exp 32 + 1)) > 0`
   (numerically `→ 1 - Φ(2) ≈ 0.02275`, confirmed for `t = 2..15` in Python).
4. **Averaging over `x` and `r`:** pointwise error `≤ errProb (2^t - 1)` forces
   `errProb (2^t - 1) ≥ smolenskyTailConst > 0` for all sufficiently large `t`,
   contradicting `Tendsto errProb atTop (nhds 0)`.

**Honest statement:** `MissingLemma_AlmanWilliams1hotSUMPointwise` is
**uninhabited, not merely open** — the literal `D ≤ m^{1/2}` bound drops the
necessary `Õ` (`√(log(1/δ))`) factor required by Smolensky's lower bound.

### 67b. Genuine building block: `PolyF2Gate` ring algebra + Razborov–Smolensky `OR` (DISCHARGED)

- Full `PolyF2Gate` ring algebra over `ZMod 2`: `gateZero`, `gateOne`, `gateVar`,
  `gateAdd`, `gateMul`, `gateFinSum`, `gateFinProd`, with exact evaluation
  (`eval_gateAdd`, `eval_gateMul`, `eval_gateFinSum`, `eval_gateFinProd`) and
  degree-bound preservation (`deg_gateAdd`, `deg_gateMul`, `deg_gateFinSum`,
  `deg_gateFinProd`).
- `razborovSmolensky_OR (m k : Nat) (x : Fin m → Bool)`: genuine
  Razborov–Smolensky (1987) probabilistic polynomial `rsORGate r` of degree `≤ k`
  (`deg_rsORGate`, built as `1 + ∏_{s : Fin k} (1 + ⟨r_s, x⟩)` over `ZMod 2`)
  satisfying for EVERY `x : Fin m → Bool`:
  `1 - (1/2)^k ≤ #{r : (rsORGate r).eval (oneHotVec x) = orBit x} / (2^m)^k`.
  (Zero error on `x = 0`; exact `1/2` per linear trial on `x ≠ 0` via the
  coordinate-flip bijection `card_rsLinGate_eq_zero`.)

### 67c. Corrected `Õ(√m)` engine NAMED (CAPPED) + genuine `1hotSUM → Pointwise` reduction (DISCHARGED)

- **Corrected cited external engine (NAMED, uninhabited, CAPPED):**
  `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde (γ : ℝ) : Prop` — same
  pointwise `1hotSUM` approximation, with degree bound `(D : ℝ) ≤ (m : ℝ) ^ (1/2 + γ)`
  (`γ > 0`), matching the slides' `Õ(√m)` and Alman–Williams 2015's
  `O(√(m log(1/δ)))` and consistent with Smolensky's lower bound. (No instance
  claimed; full Alman–Williams 2015 `SYM_m` construction is CAPPED here.)
- **Output-weight-bounded transform-target engine:**
  `BoundedOutWeightCircuit C W0` (`∀ j, |C.left.outW j| ≤ W0 ∧ |C.right.outW j| ≤ W0`,
  universal `W0 : Nat`) and
  `MissingLemma_AlmanWilliamsPointwiseOutBounded (ε : ℝ) (W0 : Nat) : Prop`.
- **Genuine reduction (DISCHARGED):**
  `almanWilliamsPointwiseOutBounded_of_1hotSUMTilde {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24) (W0 : Nat) : MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ → MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0`.
  Proof architecture:
  1. On a `GoodColumn C I (extendSpec w) (boundBSeq ε n)`, at most
     `B = boundBSeq ε n` hidden gates are non-constant. Under `BoundedOutWeight W0`,
     each output threshold sum reduces (`exists_column_slot_reduction`) to an
     unweighted sum of `m = B · W0` literals (repeating each non-constant gate
     `|outW j|` times, using negative literals `(j, 0)` for negative weights)
     plus a column-constant integer offset `constL` / `constR`.
  2. Literal substitution (`gateSubstLit`, `eval_gateSubstLit`, `deg_gateSubstLit`)
     maps the `m`-bit `1hotSUM` polynomials onto `(Fin h ⊕ Fin h) × Fin 2`
     without increasing degree.
  3. Boolean-function composition (`gateComposeBoolFn`, `eval_gateComposeBoolFn`,
     `deg_gateComposeBoolFn`) composes the `L = Nat.clog 2 (m + 1)` binary sum
     bits (`bitsToNat_oneHotSumBits`) with `decide (outT ≤ const + bitsToNat bits)`
     at degree `≤ L · D0` for `i = 0, 1`, and their product (`gateMul`) gives
     degree `≤ 2 · L · D0` for `i = 2`.
  4. Asymptotic degree bound (`eventually_two_clog_mul_rpow_le`): for
     `0 < γ < ε / 24`, `B = ⌊n^{2 - ε/2}⌋`, `m = B · W0`, and `L = O(log n)`,
     `2 · L · m^{1/2 + γ} ≤ n^{1 - ε/6}` eventually.
  5. Union bound over left and right sides gives pointwise error
     `≤ 2 · errProb (B · W0) → 0`.

## PER-LEMMA VERDICT

| Lemma (Tier B N2.B) | Verdict | Receipt |
|---|---|---|
| N2.B.4 `MissingLemma_AlmanWilliams1hotSUMPointwise` (mint_25) | **REFUTED** (`not_missingLemma_AlmanWilliams1hotSUMPointwise`): literal `D ≤ m^{1/2}` violates Smolensky (1993) `MAJ_m` degree lower bound at `m = 2^t - 1` | `7267d670` + EXIT=0 + trio |
| N2.B.4 building block `razborovSmolensky_OR` + `PolyF2Gate` ring algebra | **DISCHARGED** unconditionally (degree-`k` probabilistic `F₂`-poly for `OR_m`, pointwise error `≤ (1/2)^k`) | `7267d670` + EXIT=0 + trio |
| N2.B.4 corrected engine `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde (γ)` (`D ≤ m^{1/2 + γ}`) | **NAMED (CAPPED)** — Smolensky-consistent, paper-faithful `Õ(√m)` external engine (Alman–Williams 2015 / CTW Lemma 5.1); uninhabited, no instance claimed | statement-only (`7267d670`) |
| N2.B.4 bounded-output-weight reduction `almanWilliamsPointwiseOutBounded_of_1hotSUMTilde` | **DISCHARGED** unconditionally for all `0 < ε < 1`, `∀ W0 : Nat`, `0 < γ < ε / 24` | `7267d670` + EXIT=0 + trio |
| N2.B.4 unbounded-output-weight `MissingLemma_AlmanWilliamsPointwise (ε)` (mint_25) | **OPEN** (arbitrary `Int` output weights not covered by literal-repetition slot reduction) | mint_25 `01d8e5b7` |
| N2.B.5 `MissingLemma_LTFWeightIndepRestriction` (unbounded-weight Thm 4.5; bounded-weight CLOSED) | OPEN (mint_26, unchanged) | mint_26 `67c45668` |
| N2.B.6 `dial_46` pipeline | OPEN (unchanged, NOT landed) | — |

## UPDATED TIER B OPEN-FIELD LIST (N2.B)

Previous (mint_26): 4 named (`MissingLemma_AlmanWilliamsPointwise`,
`MissingLemma_AlmanWilliams1hotSUMPointwise`,
`MissingLemma_LTFWeightIndepRestriction`, `dial_46`).

- N2.B.1 Mint stages: D (unchanged).
- N2.B.2 `runtime_rel_scaled`: D (unchanged).
- N2.B.3 `hL`: CLOSED (unchanged).
- N2.B.4 Thm 5.2:
  - Mint_25's `MissingLemma_AlmanWilliams1hotSUMPointwise` (`D ≤ m^{1/2}`) is
    **CLOSED (REFUTED)** via Smolensky's (1993) `MAJ` lower bound.
  - Razborov–Smolensky `OR` (`razborovSmolensky_OR`) and the bounded-output-weight
    `1hotSUM → Pointwise` reduction (`almanWilliamsPointwiseOutBounded_of_1hotSUMTilde`)
    are **DISCHARGED**.
  - **OPEN:** `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde (γ)` (corrected
    `Õ(√m)` Alman–Williams 2015 / CTW Lemma 5.1 engine, CAPPED) and
    `MissingLemma_AlmanWilliamsPointwise (ε)` (unbounded `Int` output weights).
- N2.B.5 `sens_bound` / Thm 4.5: bounded-weight (`∀ W0`) CLOSED (mint_26);
  unbounded-weight OPEN on `MissingLemma_LTFWeightIndepRestriction` (unchanged).
- N2.B.6 `dial_46` pipeline: O (unchanged, NOT landed).
- (N3.4 `haccUngated`, N4.2 unconditional synthesis: O, unchanged.)

N_before = 4 named (mint_26). N_after = 4 named, sharpened:
`MissingLemma_AlmanWilliams1hotSUMPointwiseTilde` (replacing the refuted
`…1hotSUMPointwise`), `MissingLemma_AlmanWilliamsPointwise` (unbounded output
weights; bounded-output-weight case now reduced to `…1hotSUMPointwiseTilde`),
`MissingLemma_LTFWeightIndepRestriction`, `dial_46`. Net shift: 4 → 4
(model-corrected: one false field refuted + replaced by the Smolensky-consistent
`Õ(√m)` statement; Razborov–Smolensky `OR` and the bounded-output-weight
`1hotSUM → Pointwise` link discharged).

## DOPPLER FIELDS

- N_before (mint_26 after): 4 named (`AlmanWilliamsPointwise`,
  `AlmanWilliams1hotSUMPointwise`, `LTFWeightIndepRestriction`, `dial_46`).
- N_after: 4 named (`AlmanWilliams1hotSUMPointwiseTilde`,
  `AlmanWilliamsPointwise`, `LTFWeightIndepRestriction`, `dial_46`).
- net shift: 4 to 4, model-corrected + link discharged: mint_25's literal
  `D ≤ m^{1/2}` `1hotSUM` engine is **REFUTED**, replaced by the `D ≤ m^{1/2+γ}`
  (`Õ(√m)`) engine `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde`;
  `razborovSmolensky_OR` and the genuine reduction
  `almanWilliamsPointwiseOutBounded_of_1hotSUMTilde` are DISCHARGED.
- depth: text depth 2 (Smolensky 1993 `MAJ` lower bound vs Alman–Williams 2015
  `O(√(m log(1/δ)))` upper bound; CTW Lemma 5.1 → Thm 5.2 composition).
- error_named: mint_25's `MissingLemma_AlmanWilliams1hotSUMPointwise` dropped the
  `Õ` (`√(log(1/δ))`) factor from Alman–Williams 2015's degree bound, demanding
  literal `D ≤ m^{1/2}` simultaneously with `errProb m → 0` — impossible by
  Smolensky (1993) since bit `t - 1` of `oneHotSumBits (2^t - 1)` is `MAJ`.

## COMMITS

- Lean commit: `7267d670` (`lean/FrontierB3bMint27.lean`, namespace
  `FrontierB3bMint.Mint27`, Stage 67a/67b/67c + `#print axioms` lines).
  Explicit pathspec only; no root oleans created; sister untracked files
  untouched; `lean/FrontierB3bMint.lean` and `lean/FrontierB3bMint25.lean` NOT
  edited.
- Record + addendum commit: `papers/loop_frontierb3b_mint_27.md` +
  `papers/pathmap_verdict_strict.md`.

## BUILD RECEIPT

- Command (via serialized slot wrapper, owner `mint-27`):
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-27 -Command "cd lean; lake env lean -R . FrontierB3bMint27.lean"`
- Result: `BUILD-END owner=mint-27 EXIT=0`, 0 warnings, 0 errors, 0 `sorryAx`.
- Axioms (`#print axioms` on all 5 main theorems):
  - `FrontierB3bMint.Mint27.smolensky_maj_card_le`: `[propext, Classical.choice, Quot.sound]`
  - `FrontierB3bMint.Mint27.binom_tail_ge_const`: `[propext, Classical.choice, Quot.sound]`
  - `FrontierB3bMint.Mint27.not_missingLemma_AlmanWilliams1hotSUMPointwise`: `[propext, Classical.choice, Quot.sound]`
  - `FrontierB3bMint.Mint27.razborovSmolensky_OR`: `[propext, Classical.choice, Quot.sound]`
  - `FrontierB3bMint.Mint27.almanWilliamsPointwiseOutBounded_of_1hotSUMTilde`: `[propext, Classical.choice, Quot.sound]`
- No P=NP / P!=NP claim.
