# Loop frontierb3b_mint_23: the two engine sub-lemmas — one REFUTED, one fixed concurrently

DECIDES: (1) `MissingLemma_AlmanWilliamsLowDegList (ε)` — the engine mint_22
REDUCED the paper-strength Thm 5.2 to (N2.B.4); (2)
`MissingLemma_Thm45AvgCoverage (ε)` — the average-coverage core mint_22 REDUCED
the paper-strength Thm 4.5 to (N2.B.5). Both are the residues of the CTW
STOC2026 depth-2 THR∘THR CAPP shape (Chen-Tal-Wang, "Super-quadratic Lower
Bounds for Depth-2 Linear Threshold Circuits", STOC 2026, doi
10.1145/3798129.3800802, ECCC TR26-039), branch N2.B of
`papers/pathmap_verdict_strict.md`.
HOURS: one paper-slide fetch (author slides, via search; ECCC still 503);
one python numeric check (`mint23_numeric_check.py`); one scratch Lean
development (`lean/Mint23Scratch.lean`, built EXIT=0, then deleted); one main
rebuild via the serialized slot (wrapper, owner mint-23): A/B oleans unchanged
and reused, main rebuilt with `-o .lake/build/lib/lean/...`, EXIT=0, trio
axioms, 0 sorryAx.
PRIOR CASE: mint_22 (aa7afcbe record / 8fed361b Lean):
`thm52_lowDegreeFamilySpec_discharged` (mint_21's `Thm52LowDegreeFamilySpec`
is an artifact); `thm52SpecOnly_of_almanWilliams` (reduces the paper-strength
`Thm52LowDegreeFamilySpecOnly` to `MissingLemma_AlmanWilliamsLowDegList`);
`thm45_smallGate` + `thm45_of_avgCoverage` (reduces `Thm45PartitionSelection`
to `MissingLemma_Thm45AvgCoverage`).
CONCURRENT (discovered this loop, must be recorded): the room was NOT alone.
Between room start and this record's Lean commit, TWO parallel mints landed on
the same frontier: **mint_24** (643ad8e9 Lean / 659648b1 record) fixed the TWO
MODELLING GAPS — GAP 1 (unbounded `Int` weights): named field
`BoundedWeightCircuit`, `MissingLemma_Thm45AvgCoverageBounded`,
`MissingLemma_Thm45PartitionSelectionBounded`, reductions
`thm45_of_avgCoverageBounded` / `thm45AvgCoverageBounded_of_unbounded`; GAP 2
(spec-only `achoice` typing): named type `SpecOnlyChoice`,
`specOnlyChoice_val_lt`, `MissingLemma_AlmanWilliamsLowDegListSpecOnly`,
`almanWilliamsSpecOnly_iff` (definitional equality). A **mint_25** work file
(`lean/FrontierB3bMint25.lean`, `mint25_numeric_check.py`) is untracked in the
tree. mint_23 therefore does NOT duplicate mint_24's bounded-weight restatement;
its unique contribution is the REFUTATION below.
ANALOGUE: the paper text (author slides, fetched this loop) fixes the target
shape and confirms the engine: "**Theorem**: 1hotSUM of *m* bits can be
approximated by degree-Õ(√*m*) polynomials over F₂. Pointwise-Approximation:
there is a distribution D over (*m*+1)-tuple of degree-Õ(√*m*) polynomials such
that ∀x ∈ {0,1}^m, Pr[(P₀(x),…,P_m(x)) = 1hotSUM(x)] ≥ 1 − 1/m^{ω(1)}." The
engine is about **1hotSUM**, NOT about the transform's threshold output.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower bound, no
unconditional fast-CAPP claim. The refutation is kernel-checked; the
bounded-weight residues are NAMED (`def … : Prop`, uninhabited), no instance
claimed.

HEAD at room start (mint_23 view): 340a9f6a (mint_21 record) — the working tree
then carried the mint_22 record + Lean (aa7afcbe/8fed361b) and the sister
untracked `lean/FrontierB3bShadow.olean` + `lean/buildlog.txt`. HEAD at this
record's Lean commit: 86b78bde (mint_24 + docs, landed concurrently); mint_23's
commit is on top of it. Working tree at commit carried the untracked
mint_24/mint_25 scratch files (left alone) and the sister olean/buildlog (left
alone).

## STAGE 64: `MissingLemma_AlmanWilliamsLowDegList (ε)` REFUTED

### 64a. The exact Lean statement (mint_22 S60)

`MissingLemma_AlmanWilliamsLowDegList ε` (main file, mint_22 S60): there is
`errProb → 0` with, eventually in `n`, for every circuit `C` of size
`≤ sizeBoundSeq ε n`, a degree-`D` family `P` and a spec-only
`achoice : (I) → Spec I → Fin Rr → Fin Aa` with `D ≤ n^{1-ε/6}` and, on every
C-good column (`GoodColumn C I (extendSpec w) (boundBSeq ε n)`), for
`≥ 1-errProb` of the list indices `r`, the listed polynomial `P r (achoice I w r)`
matches the target `(transform C).poly i` on the WHOLE column.

### 64b. REFUTED for `0 < ε < 1` (DISCHARGED)

`not_missingLemma_AlmanWilliamsLowDegList {ε} (0 < ε) (ε < 1) :
¬ MissingLemma_AlmanWilliamsLowDegList ε`.

The refuter circuit is the AND circuit `andCircuit n` (`n` coordinate gates
`andCoordGate j = [x_j]` per side, `outW = 1`, `outT = n`): `C.left.eval x =`
AND of all `n` inputs. The column is `I = Finset.univ` (all `n` coordinates
free), spec `w0 = (fun _ => false)`. Then:
- **size gate**: `sizeOf (andCircuit n) = 2n+2 ≤ sizeBoundSeq ε n` eventually
  (`eventually_two_mul_add_two_le_sizeBoundSeq`, exponent `3/2-ε > 0`).
- **good column**: `nonConstCount = 2n ≤ boundBSeq ε n` eventually
  (`eventually_two_mul_self_le_boundBSeq`, exponent `1-ε/2 > 0`), so
  `goodColumn_of_two_h_le` applies.
- **target degree**: on this column, `((transform (andCircuit n)).poly 0)`
  evaluates to the AND of the `n` one-hot variables
  (`outPredL_andCircuit`: `outPredL ↔ ∀j, x j = true`; `andTarget_eval` via
  `eval_indicatorPoly_oneHot`), an exact-degree-`n` function
  (`hiddenBits_andCircuit`: the hidden bits are `dup x = Sum.elim x x`).
- **no low-degree match**: `hDmax : (D:ℝ) ≤ n^{1-ε/6}` and
  `eventually_rpow_lt_self : n^{1-ε/6} < n` give `D < n`. Then
  `poly_sum_zero` shows `∑_x G.eval (oneHotVec (dup x)) = 0` for ANY monomial-list
  gate `G` with `G.DegreeBound D`, `D < n`, while `andTarget_sum` shows the AND
  target sums to `1`. So no `(r,a)` can match on the whole column, the r-filter
  is empty (`Finset.filter_false_of_mem`), the fraction is `0`, and
  `1 - errProb n ≤ 0` forces `errProb n ≥ 1` eventually — contradicting
  `errProb → 0`.

Core lemma `mono_sum_zero`: for a monomial `s` with `s.card < n`, the full-cube
sum `∑_x ∏_{p∈s} oneHotVec (dup x) p` vanishes: some coordinate `j0` is absent
from `s` (`Finset.card_image_le` + `Finset.exists_of_ssubset`), and the
involution `x ↦ Function.update x j0 (!x j0)` fixes the summand while moving
every point (`Finset.sum_ninvolution`, `CharTwo.add_self_eq_zero`).
`poly_sum_zero` lifts it to any degree-`<n` gate via `Finset.sum_comm`.

**Honest statement of the finding (NOT papered over):** mint_22's engine targets
`(transform C).poly i = indicatorPoly (outPredL C)` — the circuit's THRESHOLD
OUTPUT — whose value on a good column is an arbitrary function of the `≤ B`
non-constant gates. The paper's engine (slides, above) is about **1hotSUM** of
the hidden bits, which is a symmetric (sum) function and IS low-degree
approximable. mint_22 mis-stated the engine; the reduction
`thm52SpecOnly_of_almanWilliams` is therefore VACUOUS (its hypothesis is false).

### 64c. mint_24's SpecOnly restatement is also FALSE (DISCHARGED)

mint_24 (643ad8e9) re-typed the engine as
`MissingLemma_AlmanWilliamsLowDegListSpecOnly` (via the named abbrev
`SpecOnlyChoice`) and PROVED `almanWilliamsSpecOnly_iff : MissingLemma_… ↔
MissingLemma_…SpecOnly` by `Iff.rfl` (definitional equality). Hence
`not_missingLemma_AlmanWilliamsLowDegListSpecOnly {ε} (0 < ε) (ε < 1) :
¬ MissingLemma_AlmanWilliamsLowDegListSpecOnly ε` (via
`almanWilliamsSpecOnly_iff.mpr`). So mint_24's "well-formed named field" is
**uninhabited**, not merely open: its reduce-loop-cap ("stated as well-formed
named fields, not reduced further") rests on a FALSE field.

### 64d. The corrected engine (NAMED, NOT proved)

`MissingLemma_AlmanWilliams1hotSUM : Prop` — the paper's ACTUAL engine: the
Alman-Williams 2015 pointwise LIST approximation of `1hotSUM` of `m` bits by
degree-`≤ ⌈m^{1/2}⌉` `F₂` polynomials on every subcube, matching on the WHOLE
subcube for `≥ 1-errProb` of the list indices. `oneHotSumBits m x : Fin (m+1) →
ZMod 2` is the `m+1` bits of the integer sum `∑ x_i`. NAMED (uninhabited); no
instance claimed. This is the minimal, correctly-typed residue; mint_22's
`MissingLemma_AlmanWilliamsLowDegList` is NOT it.

## STAGE 65: `MissingLemma_Thm45AvgCoverage (ε)` — FIXED CONCURRENTLY by mint_24

### 65a. The modelling gap (mint_22's own note), now named in-repo

mint_22 recorded that its `MissingLemma_Thm45AvgCoverage` quantifies over the
repo model's UNBOUNDED `Int` weights (`ThrGate.w : Fin n → Int`), while the
paper's random-restriction average-coverage core needs a BOUNDED-WEIGHT
hypothesis. This is a real gap, and mint_24 (643ad8e9) named it in-repo:
`BoundedWeightCircuit C W` (both XOR sides' hidden gates satisfy the mint_07
`BoundedWeight W`), `MissingLemma_Thm45AvgCoverageBounded ε` (the coverage bound
carried UNDER the bounded-weight hypothesis — the paper's statement), and
`MissingLemma_Thm45PartitionSelectionBounded ε`; with the Markov reduction
`thm45_of_avgCoverageBounded` (the bounded analogue of mint_22's
`thm45_of_avgCoverage`) and the gap-documentation
`thm45AvgCoverageBounded_of_unbounded` (mint_22's unbounded def implies the
bounded one — i.e. the unbounded def is the OVER-STRENGTHENING). All
kernel-checked (mint_24's receipt).

### 65b. mint_23's verdict on N2.B.5

**REDUCED / re-stated (by mint_24, 643ad8e9) to the bounded-weight sub-lemma
`MissingLemma_Thm45AvgCoverageBounded`**; the exact gap is the unbounded `Int`
weights. mint_23 independently reproduced the same reduction
(`thm45_of_avgCoverageBounded` shape) in its scratch (EXIT=0, not committed) and
CONFIRMS it; to avoid duplicating mint_24's named fields, mint_23 adds NO new
Lean for N2.B.5. The sensitivity-averaging route stays divergent
(`k·2^{2k}·S/(B+1)`, numeric check `mint23_numeric_check.py`: `log₂ ≈ +7` at
`n=10⁶`, ε=0.5) and the EO/random-restriction route vanishes at exponent
`-2ε/5 < 0` — both consistent with mint_22/mint_24.

## PER-LEMMA VERDICT

| Lemma (Tier B N2.B) | Verdict | Receipt |
|---|---|---|
| N2.B.4 `MissingLemma_AlmanWilliamsLowDegList (ε)` | **REFUTED** for `0<ε<1` (`not_missingLemma_AlmanWilliamsLowDegList`): the engine targets the circuit's threshold output, not 1hotSUM; no degree-`<n` gate matches the AND circuit on the full column | commit 495293e5 + EXIT=0 + trio |
| N2.B.4 mint_24 `MissingLemma_AlmanWilliamsLowDegListSpecOnly (ε)` | **REFUTED** (`not_missingLemma_AlmanWilliamsLowDegListSpecOnly`, via `almanWilliamsSpecOnly_iff`): definitionally equal to the above, so mint_24's named field is uninhabited | commit 495293e5 + EXIT=0 + trio |
| N2.B.4 corrected engine | **NAMED** `MissingLemma_AlmanWilliams1hotSUM` (Alman-Williams 2015 `1hotSUM` list approximation); uninhabited, no instance claimed | statement-only (495293e5) |
| N2.B.5 `MissingLemma_Thm45AvgCoverage (ε)` | **REDUCED/re-stated** (by mint_24, 643ad8e9) to `MissingLemma_Thm45AvgCoverageBounded ε` (bounded weights); exact gap = unbounded `Int` weights | mint_24 643ad8e9 + mint_23 confirmation |

Neither paper-strength residue is claimed discharged: the Alman-Williams engine
is FALSE as mint_22/24 typed it (corrected residue NAMED); the Thm 4.5 coverage
core is NAMED under the bounded-weight hypothesis. The exact gap in each case is
named, not papered over.

## UPDATED TIER B OPEN-FIELD LIST (N2.B)

Previous (mint_22): `MissingLemma_AlmanWilliamsLowDegList` /
`MissingLemma_Thm45AvgCoverage` / `dial_46`.

- N2.B.1 Mint stages: D (unchanged).
- N2.B.2 `runtime_rel_scaled`: D (unchanged).
- N2.B.3 `hL`: CLOSED (unchanged).
- N2.B.4 Thm 5.2: mint_22's `MissingLemma_AlmanWilliamsLowDegList` now
  **REFUTED** (it targets the transform's threshold output, not `1hotSUM`);
  mint_24's `MissingLemma_AlmanWilliamsLowDegListSpecOnly` also REFUTED
  (definitionally equal). The true residue is re-named
  `MissingLemma_AlmanWilliams1hotSUM` (the paper's `1hotSUM` list
  approximation). **The reduction `thm52SpecOnly_of_almanWilliams` is vacuous;
  N2.B.4 is NOT reduced by it.**
- N2.B.5 `sens_bound` / Thm 4.5: `MissingLemma_Thm45AvgCoverage` (unbounded) is
  the OVER-STRENGTHENING; the paper-strength residue is
  `MissingLemma_Thm45AvgCoverageBounded` (bounded weights; mint_24 643ad8e9),
  which `thm45_of_avgCoverageBounded` reduces to
  `MissingLemma_Thm45PartitionSelectionBounded`.
- N2.B.6 `dial_46` pipeline: O (unchanged, NOT landed).
- (N3.4 `haccUngated`, N4.2 unconditional synthesis: O, unchanged.)

N_before = 4 named (mint_22: AlmanWilliamsLowDegList, Thm45AvgCoverage,
dial_46, + the closed Thm52LowDegreeFamilySpec). N_after = 4 named, sharpened:
`MissingLemma_AlmanWilliams1hotSUM` (corrected engine), `MissingLemma_Thm45AvgCoverageBounded`
(paper-strength coverage), `MissingLemma_Thm45PartitionSelectionBounded`
(paper-strength partition selection), `dial_46`. The two engine lemmas mint_22
left are now: one REFUTED (with the correct engine named), one re-stated under
the bounded-weight hypothesis (mint_24). **No paper-strength residue is claimed
discharged; the Alman-Williams reduction is dead.**

## DOPPLER FIELDS

- N_before (mint_22 after): 4 named (AlmanWilliamsLowDegList + Thm45AvgCoverage
  + dial_46, plus the closed Thm52LowDegreeFamilySpec).
- N_after: 4 named, sharpened: (a) mint_22's `MissingLemma_AlmanWilliamsLowDegList`
  **REFUTED**, residual re-named `MissingLemma_AlmanWilliams1hotSUM` (1hotSUM, not
  the threshold output); (b) `MissingLemma_Thm45AvgCoverage` re-stated as
  `MissingLemma_Thm45AvgCoverageBounded` (mint_24); (c) `dial_46` unchanged.
- net shift: 4 to 4 named fields, but the Alman-Williams reduction is DISPROVED
  (the engine is false), and the Thm 4.5 coverage is now carried under the
  bounded-weight hypothesis. Verified against the fetched author slides.
- depth: text depth 2 (the paper's engine re-read from the author slides fetched
  this loop; the slides state the `1hotSUM` theorem verbatim).
- error_named: mint_22's `MissingLemma_AlmanWilliamsLowDegList` targets the
  transform's THRESHOLD OUTPUT (`indicatorPoly (outPredL C)`), not `1hotSUM`; the
  AND circuit refutes it for `0<ε<1`; mint_24's SpecOnly restatement inherits
  the falsity (definitional equality); the Thm 4.5 coverage core needs the
  bounded-weight hypothesis (repo model has unbounded `Int` weights).

## COMMITS

- This record's Lean commit: `495293e5` (`lean/FrontierB3bMint.lean`, Stage 64 +
  the named `MissingLemma_AlmanWilliams1hotSUM` + `#print axioms` lines).
  Explicit pathspec only; scratch + its olean deleted before commit; no root
  oleans created (main olean written direct to `.lake/build/lib/lean`); sister
  untracked `lean/FrontierB3bShadow.olean` / `lean/buildlog.txt` and the
  concurrent `lean/FrontierB3bMint25.lean` / `mint25_numeric_check.py` untouched
  and uncommitted.
- This record commit: `papers/loop_frontierb3b_mint_23.md`.
- Addendum commit / same record commit: `papers/pathmap_verdict_strict.md`
  (N2.B.4-B.5 re-dispositioned; the Alman-Williams reduction marked dead).

## BUILD RECEIPT

- Chain: A/B oleans unchanged (A/B sources untouched since mint_19; their
  `.lake/build/lib/lean` oleans reused); main rebuilt via the serialized slot
  (wrapper, owner mint-23): `lake env lean -o
  .lake/build/lib/lean/FrontierB3bMint.olean -R . FrontierB3bMint.lean` →
  `MAIN_EXIT=0` (wrapper `BUILD-END … EXIT=0`).
- Axioms: `#print axioms` for `not_missingLemma_AlmanWilliamsLowDegList`,
  `not_missingLemma_AlmanWilliamsLowDegListSpecOnly`, `mono_sum_zero`,
  `poly_sum_zero` all print `[propext, Classical.choice, Quot.sound]`; grep for
  `sorryAx` over the full main build log is empty (0 matches).
- Scratch: `lean/Mint23Scratch.lean` (temp, EXIT=0, deleted before commit).
- Numeric: `mint23_numeric_check.py` (temp, not committed).
- No P=NP / P!=NP claim.
