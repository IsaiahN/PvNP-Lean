# Loop frontierb3b_mint_25: the corrected engine `MissingLemma_AlmanWilliams1hotSUM` — ALSO refuted; the true pointwise engine named

DECIDES: `MissingLemma_AlmanWilliams1hotSUM` — the corrected engine mint_23
landed (495293e5 / 502e6f24) as the paper's actual Alman-Williams 2015 `1hotSUM`
low-degree list approximation, after mint_22's engine
(`MissingLemma_AlmanWilliamsLowDegList`) was refuted. Branch N2.B of
`papers/pathmap_verdict_strict.md` (the CTW STOC2026 depth-2 THR∘THR CAPP shape;
Chen-Tal-Wang, "Super-quadratic Lower Bounds for Depth-2 Linear Threshold
Circuits", STOC 2026, doi 10.1145/3798129.3800802, ECCC TR26-039).
HOURS: one python numeric check (`mint25_anf_check.py`, ANF degree of the sum
bits); one python numeric check (`mint25_numeric_check.py`, degree feasibility);
one separate Lean file (`lean/FrontierB3bMint25.lean`, own namespace, no main-file
edit) built via the serialized slot (wrapper, owner mint-25): EXIT=0, trio
axioms, 0 sorryAx.
PRIOR CASE: mint_23 (502e6f24 record / 495293e5 Lean): `not_missingLemma_
AlmanWilliamsLowDegList` + `not_missingLemma_AlmanWilliamsLowDegListSpecOnly`
(mint_22's engine, and mint_24's definitionally-equal SpecOnly restatement, both
REFUTED); the corrected engine NAMED `MissingLemma_AlmanWilliams1hotSUM`. mint_24
(659648b1 record / 643ad8e9 Lean): the two modelling gaps (bounded weights;
spec-only `achoice`) named.
ANALOGUE: the paper text (author slides, quoted in mint_23 :36-41) fixes the
target: "**Theorem**: 1hotSUM of *m* bits can be approximated by degree-Õ(√*m*)
polynomials over F₂. **Pointwise-Approximation**: there is a distribution D over
(*m*+1)-tuple of degree-Õ(√*m*) polynomials such that ∀x ∈ {0,1}^m,
Pr[(P₀(x),…,P_m(x)) = 1hotSUM(x)] ≥ 1 − 1/m^{ω(1)}." The word is **pointwise**
(`∀x`, probability over the randomness) — the paper does NOT claim a single
polynomial matches on the whole subcube simultaneously.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower bound, no
unconditional fast-CAPP claim. The refutation is kernel-checked; the corrected
POINTWISE fields are NAMED (`def … : Prop`, uninhabited), no instance claimed.
No paper-strength residue is claimed discharged.

HEAD at room start: aa7afcbe (mint_22 record). Between room start and this
record, mint_24 (643ad8e9/659648b1) and mint_23 (495293e5/502e6f24) landed
concurrently; HEAD at this record's Lean commit: 502e6f24. The working tree at
commit carried the sister untracked `lean/FrontierB3bShadow.olean` +
`lean/buildlog.txt` (left alone) and the two numeric-check scripts (temp, not
committed). Because the concurrent rooms were editing the main file
`lean/FrontierB3bMint.lean`, mint_25 keeps its Stage 65 in its OWN file
`lean/FrontierB3bMint25.lean` (namespace `FrontierB3bMint.Mint25`, importing
`FrontierB3bMint`), per the 2026-12-23 update ("keep your work in your own file
or cleanly merged on top of HEAD"). No main-file edit, so no race.

## STAGE 65: `MissingLemma_AlmanWilliams1hotSUM` REFUTED — the gap is whole-subcube vs pointwise

### 65a. The exact Lean statement (mint_23 S64)

`MissingLemma_AlmanWilliams1hotSUM : Prop` (main file, mint_23 S64): there is
`errProb → 0` with, eventually in `m`, a degree-`D` list `P : Fin Rr → Fin (m+1)
→ PolyF2Gate (Fin m × Fin 2)` with `D ≤ m^{1/2}` such that, for EVERY subcube
(`∀ I w`), `≥ 1-errProb` of the list indices `r` satisfy
`(fun k => (P r k).eval (oneHotVec x)) = oneHotSumBits m x` for ALL `x ∈
Column m I (extendSpec w)` — i.e. matching the sum-bits on the WHOLE subcube.
`oneHotSumBits m x : Fin (m+1) → ZMod 2` is the `m+1` bits of the integer sum
`∑ x_i` (`oneHotSumBits m x k = ((∑ x_i)/2^k) mod 2`).

**The def contradicts its own docstring** (which says "pointwise"): the Lean
binder is `∀ x ∈ Column …, =`, i.e. whole-subcube simultaneous.

### 65b. REFUTED (DISCHARGED)

`not_missingLemma_AlmanWilliams1hotSUM : ¬ MissingLemma_AlmanWilliams1hotSUM`.

Take `m = 2^t`. The top bit of the sum is the AND of all `m` bits:
`oneHotSumBits (2^t) x ⟨t,_⟩ = [∀ j, x j = true]` (`oneHotSumBits_top`: `N = ∑
x_i ≤ 2^t`, so `N/2^t ∈ {0,1}` and `= 1` iff `N = 2^t` iff all `x_i` true;
`sum_eq_card_iff_all`). The full cube (`I = univ`, a subcube) is in scope. The
engine forces `(P r ⟨t,_⟩)` to match the AND on the WHOLE cube, but:
- `poly_sum_zero_plain`: any monomial-list gate `G` over `Fin m × Fin 2` with
  `G.DegreeBound D`, `D < m`, has `∑_x G.eval (oneHotVec x) = 0` (the core
  `mono_sum_zero_plain`: a monomial of `< m` one-hot variables misses some
  coordinate `j0`, and the involution `x ↦ Function.update x j0 (!x j0)` fixes
  the summand while moving every point, `Finset.sum_ninvolution`);
- `andTarget_sum` (banked): the AND indicator sums to `1`.
Since `D ≤ m^{1/2} < m` (`Real.rpow_lt_rpow_of_exponent_lt`), `D < m`, so the
sum of `P r ⟨t,_⟩` is `0` while the target sums to `1` — no `r` matches, the
r-filter is empty (`Finset.filter_false_of_mem`), the fraction is `0`, and
`1 - errProb m ≤ 0` forces `errProb m ≥ 1` eventually — contradicting
`errProb → 0` (`eventually_atTop` + `tendsto_pow_atTop_atTop_of_one_lt`).

Numeric check (`mint25_anf_check.py`): the exact ANF degree of the sum's `k`-th
bit is `2^k` (`m = 16`: bits `0..4` have degrees `1,2,4,8,16`; the one-hot
coordinate `[N=j]` has degree up to `m`). Since the engine allows only `m^{1/2}`,
the whole-subcube match fails for every `m > 1`.

**Honest statement of the finding (NOT papered over):** mint_23's correction
fixed the TARGET (`1hotSUM`, not the transform's threshold output) but kept
mint_22's WHOLE-SUBCUBE matching requirement. The paper's theorem is POINTWISE
(`∀x, Pr_r[match at x] ≥ 1-1/m^{ω(1)}`), NOT simultaneous over the subcube. The
whole-subcube reading is refutable for the sum-bits exactly as it was for the
threshold output. So `MissingLemma_AlmanWilliams1hotSUM` is **uninhabited, not
merely open** — the reduce-loop cap mint_23 recorded rests on a FALSE field.

### 65c. The corrected POINTWISE fields (NAMED, NOT proved)

- `MissingLemma_AlmanWilliams1hotSUMPointwise : Prop` — the pointwise form of
  mint_23's `1hotSUM` engine: same list/degree, but the match is required
  **for each `x` separately** (`∀ x ∈ Column …, (1-errProb m) ≤ #{r : match at
  x}/Rr`). This is the paper's Pointwise-Approximation theorem (slides, above).
- `MissingLemma_AlmanWilliamsPointwise (ε) : Prop` — the pointwise form of the
  engine for the transform's targets (`(transform C).poly i` on C-good columns):
  same as mint_22's refuted `MissingLemma_AlmanWilliamsLowDegList`, but the match
  is per-`x`, not whole-column. This is the form that connects to the repo's
  paper statement.

Both are `def … : Prop` (uninhabited); no instance claimed. They are the cited
external theorem (Alman-Williams 2015 / CTW Lemma 5.1, pointwise); the
reduce-loop is CAPPED here.

### 65d. The corrected reduction (DISCHARGED)

`thm52SpecOnly_of_pointwise {ε} : MissingLemma_AlmanWilliamsPointwise ε →
MissingLemma_Thm52LowDegreeFamilySpecOnly ε`.

Summing the per-`x` good-`r` counts over the column gives the joint `(r,x)`
fraction: `#{r : ∀x∈col, match} × col` is not needed — the paper-strength def's
filter is over pairs `(r,x)` with `match at x`, so
`card J = ∑_{x∈col} card {r : match at x} ≥ col.card · (1-errProb) · Rr`
(`Finset.card_filter` + `Finset.sum_product` + `Finset.sum_comm`, per-`x`
`le_div_iff₀`). This is the CORRECT reduction (pointwise ⇒ average), replacing
mint_22's `thm52SpecOnly_of_almanWilliams` (whole-column ⇒ average), whose
premise is refuted. It re-caps the loop at the correct field: `N2.B.4` is again
reduced to a named engine, but the RIGHT one.

## PER-LEMMA VERDICT

| Lemma (Tier B N2.B) | Verdict | Receipt |
|---|---|---|
| N2.B.4 `MissingLemma_AlmanWilliamsLowDegList (ε)` (mint_22) | **REFUTED** (mint_23) | 495293e5 + EXIT=0 + trio |
| N2.B.4 `MissingLemma_AlmanWilliamsLowDegListSpecOnly (ε)` (mint_24) | **REFUTED** (mint_23, definitional) | 495293e5 + EXIT=0 + trio |
| N2.B.4 `MissingLemma_AlmanWilliams1hotSUM` (mint_23, corrected) | **REFUTED** for the whole-subcube reading (`not_missingLemma_AlmanWilliams1hotSUM`); the def is whole-subcube (not pointwise) and the top sum-bit is the AND (degree `m`) | 01d8e5b7 + EXIT=0 + trio |
| N2.B.4 corrected POINTWISE engine | **NAMED** `MissingLemma_AlmanWilliams1hotSUMPointwise` and `MissingLemma_AlmanWilliamsPointwise`; uninhabited, no instance claimed | statement-only (01d8e5b7) |
| N2.B.4 reduction to `Thm52LowDegreeFamilySpecOnly` | **REDUCED** via `thm52SpecOnly_of_pointwise` (pointwise ⇒ average, Fubini); DISCHARGED | 01d8e5b7 + EXIT=0 + trio |
| N2.B.5 `MissingLemma_Thm45AvgCoverageBounded (ε)` (mint_24) | NAMED (bounded weights); unchanged by mint_25 | mint_24 643ad8e9 |

No paper-strength residue is claimed discharged: the whole-subcube engines
(mint_22's and mint_23's corrected one) are FALSE; the paper's POINTWISE engine
is NAMED (uninhabited) and the pointwise⇒average reduction is DISCHARGED. The
exact gap (whole-subcube vs pointwise) is named, not papered over.

## UPDATED TIER B OPEN-FIELD LIST (N2.B)

Previous (mint_23): `MissingLemma_AlmanWilliams1hotSUM` /
`MissingLemma_Thm45AvgCoverageBounded` / `MissingLemma_Thm45PartitionSelectionBounded`
/ `dial_46`.

- N2.B.1 Mint stages: D (unchanged).
- N2.B.2 `runtime_rel_scaled`: D (unchanged).
- N2.B.3 `hL`: CLOSED (unchanged).
- N2.B.4 Thm 5.2: mint_22's engine and mint_23's corrected `1hotSUM` engine are
  BOTH **REFUTED** (both demand a WHOLE-subcube match; the paper is POINTWISE).
  The true residue is the **pointwise** engine
  `MissingLemma_AlmanWilliamsPointwise` (transform targets) /
  `MissingLemma_AlmanWilliams1hotSUMPointwise` (`1hotSUM`), and the paper-strength
  `Thm52LowDegreeFamilySpecOnly` is again REDUCED to it (`thm52SpecOnly_of_pointwise`,
  DISCHARGED). **The reduction is live again (on the correct, pointwise field).**
- N2.B.5 `sens_bound` / Thm 4.5: `MissingLemma_Thm45AvgCoverageBounded`
  (bounded weights; mint_24 643ad8e9) → `MissingLemma_Thm45PartitionSelectionBounded`;
  unchanged.
- N2.B.6 `dial_46` pipeline: O (unchanged, NOT landed).
- (N3.4 `haccUngated`, N4.2 unconditional synthesis: O, unchanged.)

N_before = 4 named (mint_23: `AlmanWilliams1hotSUM` + `Thm45AvgCoverageBounded` +
`Thm45PartitionSelectionBounded` + `dial_46`). N_after = 5 named, sharpened:
`MissingLemma_AlmanWilliamsPointwise` (corrected pointwise engine),
`MissingLemma_AlmanWilliams1hotSUMPointwise` (its `1hotSUM` form),
`Thm45AvgCoverageBounded`, `Thm45PartitionSelectionBounded`, `dial_46`. The two
whole-subcube engines are CLOSED (refuted); the paper-strength Thm 5.2 reduction
is LIVE again via the pointwise field. **No paper-strength residue is claimed
discharged.**

## DOPPLER FIELDS

- N_before (mint_23 after): 4 named (`AlmanWilliams1hotSUM` +
  `Thm45AvgCoverageBounded` + `Thm45PartitionSelectionBounded` + `dial_46`).
- N_after: 5 named, sharpened: (a) mint_23's corrected `MissingLemma_AlmanWilliams1hotSUM`
  is **REFUTED** (whole-subcube); the paper's POINTWISE engine re-named
  (`MissingLemma_AlmanWilliamsPointwise` / `…1hotSUMPointwise`) and the
  paper-strength `Thm52LowDegreeFamilySpecOnly` re-REDUCED to it
  (`thm52SpecOnly_of_pointwise`, DISCHARGED); (b) Thm 4.5 bounded-weight fields
  unchanged; (c) `dial_46` unchanged.
- net shift: 4 to 5 named fields; the Alman-Williams reduction is RE-ESTABLISHED
  (on the correct pointwise field) after being dead, and the whole-subcube
  mis-modelling (present in BOTH mint_22's and mint_23's engines) is pinned.
- depth: text depth 2 (the paper's Pointwise-Approximation theorem quoted from
  the author slides in mint_23 :36-41; the word "pointwise" is the deciding
  detail).
- error_named: the modelling error is the WHOLE-SUBCUBE matching requirement
  (mint_22's `∀ x ∈ Column` inside the r-filter, inherited by mint_23's
  `1hotSUM` engine); the paper requires only POINTWISE per-`x` agreement. The
  top sum-bit `b_t` of `m = 2^t` bits is the AND (exact ANF degree `m`), so the
  whole-subcube match is impossible at degree `m^{1/2}`.

## COMMITS

- This record's Lean commit: `01d8e5b7` (`lean/FrontierB3bMint25.lean`, own
  namespace `FrontierB3bMint.Mint25`; Stage 65 + the two named pointwise fields +
  `#print axioms` lines). Explicit pathspec only; no root oleans created; sister
  untracked `lean/FrontierB3bShadow.olean` / `lean/buildlog.txt` and the numeric
  scripts untouched and uncommitted; main file `lean/FrontierB3bMint.lean` NOT
  edited (concurrency-safe).
- This record commit: `papers/loop_frontierb3b_mint_25.md`.
- Addendum commit / same record commit: `papers/pathmap_verdict_strict.md`
  (N2.B.4 re-dispositioned; the reduction re-established on the pointwise field).

## BUILD RECEIPT

- Chain: separate file `lean/FrontierB3bMint25.lean` (imports `FrontierB3bMint`,
  whose olean is present in `.lake/build/lib/lean`), built via the serialized
  slot (wrapper, owner mint-25): `lake env lean -R . FrontierB3bMint25.lean` →
  `BUILD-END … EXIT=0`.
- Axioms: `#print axioms` for `not_missingLemma_AlmanWilliams1hotSUM`,
  `poly_sum_zero_plain`, `oneHotSumBits_top`, `thm52SpecOnly_of_pointwise` all
  print `[propext, Classical.choice, Quot.sound]`; grep for `sorryAx` / `error`
  over the full build log is empty (0 matches).
- Numeric: `mint25_anf_check.py` (ANF degree of the sum bits; temp, not
  committed); `mint25_numeric_check.py` (degree feasibility; temp, not
  committed).
- No P=NP / P!=NP claim.
