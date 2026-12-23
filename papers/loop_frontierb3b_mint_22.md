# Loop frontierb3b_mint_22: the two paper-strength residues (mint_21) attempted

DECIDES: (1) `MissingLemma_Thm52LowDegreeFamilySpec (ε)` — the paper-strength
CTW Lemma 5.1 / Thm 5.2 (good-column statement, spec-only `achoice`); (2)
`MissingLemma_Thm45PartitionSelection (ε)` — the paper-strength CTW Thm 4.5
partition selection. Both were left named-open by mint_21
(`papers/loop_frontierb3b_mint_21.md`, commits 8325c3f8/340a9f6a), branch N2.B
of `papers/pathmap_verdict_strict.md` (the CTW STOC2026 depth-2 THR-THR CAPP
shape; Chen-Tal-Wang, "Super-quadratic Lower Bounds for Depth-2 Linear Threshold
Circuits", STOC 2026, doi 10.1145/3798129.3800802, ECCC TR26-039).
HOURS: one paper fetch (author slides `wyc908.github.io/CTW26-slides.pdf`; ECCC
report page DOWN this loop, ACM PDF fetch-failed — same channels as mint_01/21);
one python numeric check; one main-file rebuild via the serialized slot (wrapper,
owner mint-22): A/B oleans unchanged and reused, main rebuilt with `-o
.lake/build/lib/lean/...`, EXIT=0, trio axioms, 0 sorryAx.
PRIOR CASE: mint_21 (340a9f6a record / 8325c3f8 Lean): `thm52_lowDegreeFamily_discharged`
(N2.B.4 discharged via the `achoice`-reads-`x` artifact; paper-strength re-named
`MissingLemma_Thm52LowDegreeFamilySpec`); `not_missingLemma_SensitivityPaper`
(N2.B.5 refuted; true residue re-named `MissingLemma_Thm45PartitionSelection`).
ANALOGUE: the paper text (Lemma 5.1 / Thm 5.2 / Thm 4.5) fixes the target shape;
the author slides (fetched this loop) confirm the engine (Alman-Williams'15
low-degree `1hotSUM` list approximation, degree `Õ(√m)`, list size `n^{10 log n}`).
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower bound, no
unconditional fast-CAPP claim. Every closure below is kernel-checked; both
paper-strength residues are REDUCED to named sub-lemmas, and one of them
(`MissingLemma_Thm52LowDegreeFamilySpec`) is additionally DISCHARGED — showing
mint_21's def is itself an artifact, one level shallower than the paper.

HEAD at room start: 340a9f6a (mint_21 record). Working tree at room start carried
only the sister untracked `lean/FrontierB3bShadow.olean`, `lean/buildlog.txt`
(untouched, uncommitted).

## THE PAPER TEXT (re-confirmed this loop)

- **Lemma 5.1** (List-Approximating SUM with Low-Degree Polynomials over All
  Subcubes of Dimension `n^{2-ε/2}`): a collection `{P_{r,a}}`,
  `r ∈ [2^{n^{ε/100}}]`, `a ∈ [n^{10 log n}]`, `deg P_{r,a} ≤ n^{1-ε/6}`; for any
  subcube `X` of dimension `≤ n^{2-ε/2}` and each `r` there is `a(X,r)` with
  `Pr_r[1hotSUM(x) = P_{r,a(X,r)}(x)] ≥ 1 - 1/2^{n^{ε/500}}` for each `x ∈ X`;
  `a(X,r)` poly-time from `X,r`.
- **Theorem 5.2**: on `C`-good columns, `Pr_{r, x∼Column}[1hotSUM(C(x)) =
  P_{r,a(z,r)}(C(x))] ≥ 1 - 1/2^{n^{ε/500}}`.
- **Theorem 4.5** (partition selection): in `2^{n/2+o(n)}` time, find a partition
  `I ∈ ([n] choose n^{ε/10})` such that most columns are good (bad-spec fraction
  `≤ 1/n^{ε/3}`, the additive error the algorithm absorbs; mint_01 :141-142).
- **Good column** (mint_01 :141): `Column(I) z` is `C`-good if at most
  `n^{2-ε/2}` gates in `C` are non-constant on it. The paper's engine (slides
  p35-47, fetched this loop): `1hotSUM` of `m` bits is pointwise-approximable by
  degree-`Õ(√m)` `F₂` polynomials (Alman-Williams 2015 key lemma; induction on a
  random `(m/2)`-subset, `log m` rounds), and the list size is `n^{10 log n}`.

## STAGE 60: `MissingLemma_Thm52LowDegreeFamilySpec (ε)` — mint_21's def DISCHARGED; paper-strength re-named and REDUCED

### 60a. mint_21's def is an artifact (DISCHARGED)

`thm52_lowDegreeFamilySpec_discharged (ε) : MissingLemma_Thm52LowDegreeFamilySpec ε`.

The SAME constant-polynomial witness that discharges
`MissingLemma_Thm52LowDegreeFamily` (mint_21 S58: `D = 0`, `Rr = 1`, `Aa = 8`,
`lowDegWitnessFamily`/`lowDegWitnessChoice`, `achoice x r =` the 3-bit target
pattern at `x`) discharges mint_21's def too. mint_21's two extra clauses
(`nonConstCount C I z ≤ B` and `∀ x ∈ Column n I z, achoice x = achoice z`) are
IMPLICATION premises, not constraints on the witness, and the witness makes the
joint `(r,x)` filter TRUE on the whole column (`(lowDegWitnessPoly_eval,
lowDegWitnessChoice_bit, targetBitVal_spec)`), so the fraction is `1` and the
implication holds unconditionally.

**Honest gap (NOT papered over):** mint_21's `MissingLemma_Thm52LowDegreeFamilySpec`
is therefore NOT the paper-strength statement. Its `achoice` is typed
`(Fin n → Bool) → Fin Rr → Fin Aa` and READS `x`; the "constant on the column"
premise is vacuous on hard columns (the artifact is non-constant exactly where the
target is non-constant, where the premise fails and the bound is vacuous). The
paper's `a(z,r)` reads only the column spec. So the residue is one level deeper
than mint_21 recorded.

### 60b. The paper-strength def (NAMED, NOT proved)

`MissingLemma_Thm52LowDegreeFamilySpecOnly (ε) : Prop` — same shape but the
`achoice` is typed `(I : Finset (Fin n)) → Spec I → Fin Rr → Fin Aa`, so it
cannot read the free coordinates inside `Column(I) z`; the bound is required on
every C-good column (`GoodColumn C I (extendSpec w) (boundBSeq ε n)`). This is
CTW Lemma 5.1 / Thm 5.2. No instance claimed.

### 60c. The engine (NAMED, NOT proved) + the reduction (DISCHARGED)

`MissingLemma_AlmanWilliamsLowDegList (ε) : Prop` — the pointwise form CTW
Lemma 5.1 uses: for every C-good column there is a spec-only `achoice` such that
for `≥ 1-errProb` of the list indices `r`, the listed polynomial `P r (achoice r)`
matches the target on the WHOLE column (degree `≤ n^{1-ε/6}`). This is the
Alman-Williams 2015 low-degree list approximation of `1hotSUM` over `F₂`, which
CTW iterates.

`thm52SpecOnly_of_almanWilliams : MissingLemma_AlmanWilliamsLowDegList ε →
MissingLemma_Thm52LowDegreeFamilySpecOnly ε` — **DISCHARGED (REDUCTION)**: a
whole-column match for a `1-errProb` fraction of `r` forces the joint `(r,x)`
fraction `≥ 1-errProb` (`{r : ∀x∈Column, match} × Column ⊆ {(r,x) : match}`,
`Finset.card_le_card`; the `Classical.choose`-free reuse of the engine's
`achoice`).

**Honest gap:** the reduction is exact; the OPEN content is
`MissingLemma_AlmanWilliamsLowDegList` (the engine), i.e. the low-degree
approximation of a threshold/`1hotSUM` function on a subcube, which needs the
Alman-Williams induction (not in-repo). Numeric check
(`mint22_numeric_check.py`, this loop): `√B = n^{1-ε/4} ≤ n^{1-ε/6}` (good-column
degree-feasible; ε=0.5, n=1000: 422 ≤ 562); the exact-transform family degree
`2h ≈ n^{5/2-ε} ≫ n^{1-ε/6}` (ε=0.5, n=1000: 10⁶ vs 562) so the mint_20 route
cannot satisfy the degree clause; the as-stated (no good-column) statement is
refutable for `ε < 3/4` (majority approximate degree `√h > n^{1-ε/6}`), which is
why the good-column bound must be FIXED to `n^{2-ε/2}` (mint_21's free-`B` def is
the artifact).

## STAGE 61: `MissingLemma_Thm45PartitionSelection (ε)` — partial DISCHARGE + REDUCTION

### 61a. Markov core (DISCHARGED)

`badSpecs_mul_le_sum_nonConstCount (C) (I) (B)`:
`(badSpecs C I B).card * (B+1) ≤ ∑_{w : Spec I} nonConstCount C I (extendSpec w)`
— extracted from the inline `hmarkov` of mint_08's `exists_good_partition_fiber`.
Every spec whose column has `> B` non-constant gates contributes `≥ B+1` to the
sum.

### 61b. Small-gate partial discharge (DISCHARGED)

`thm45_smallGate (C) (I) (hB : 2*h ≤ boundBSeq ε n)`:
`(badSpecs C I (boundBSeq ε n)).card * 2^{|I|} / 2^n ≤ 0` — when `2h ≤
boundBSeq ε n` every column is good (`nonConstCount ≤ 2h ≤ B`), so `badSpecs = ∅`
and the fraction is `0` for EVERY partition. This is the regime where the size
gate itself forces goodness; it is NOT the paper's regime
(`2h ≈ n^{5/2-ε} > n^{2-ε/2}` — numeric check), so it does not close the target.

### 61c. The sub-lemma (NAMED, NOT proved) + the reduction (DISCHARGED)

`MissingLemma_Thm45AvgCoverage (ε) : Prop` — the AVERAGE non-constant-gate count
over a `partKSeq`-sized partition's columns is `boundBSeq · o(1)`: `∃ part errAvg`,
`(part C).card = partKSeq ε n`, `errAvg → 0`, and
`(∑_{w : Spec (part C)} nonConstCount C (part C) (extendSpec w)) / 2^{n-|part C|}
≤ boundBSeq ε n · errAvg n` for every size-gated `C`. This is the paper's
random-restriction content (a random column has few non-constant gates).

`thm45_of_avgCoverage (hε0 : 0 < ε) (hε1 : ε < 1) : MissingLemma_Thm45AvgCoverage
ε → MissingLemma_Thm45PartitionSelection ε` — **DISCHARGED (REDUCTION)**: Markov
(`badSpecs·(B+1) ≤ Σ nonConstCount`) + `B/(B+1) ≤ 1` gives
`badSpecs/2^{n-k} ≤ errAvg`; `partKSeq_le_self` (`⌊n^{ε/10}⌋₊ ≤ n`) turns
`badSpecs·2^k/2^n` into `badSpecs/2^{n-k}`.

**Honest gap:** the OPEN content is `MissingLemma_Thm45AvgCoverage` (the average
coverage bound). The sensitivity-averaging route (`exists_good_partition`) gives
only `badSpecs ≤ k·2^{2k}·S/(B+1)` which DIVERGES (numeric check: log2 of the
bound is `+7..+10` at `n=10⁶`), so it cannot close it; the paper's
random-restriction route (per-gate EO/Sperner bound `k·W0·2^{n-k}/√(m0+1)`,
exponent `-2ε/5 < 0`) vanishes but needs bounded weights and a support hypothesis
— the repo's model has unbounded `Int` weights, a named modelling gap. The
existing `errBadFiber` machinery (mint_08/09) is the bounded-weight instance.

## PER-LEMMA VERDICT

| Lemma (Tier B N2.B) | Verdict | Receipt |
|---|---|---|
| N2.B.4 `MissingLemma_Thm52LowDegreeFamilySpec (ε)` (mint_21 def) | **DISCHARGED** (`thm52_lowDegreeFamilySpec_discharged`): the constant-polynomial artifact; the def is NOT paper-strength | commit + EXIT=0 + trio |
| N2.B.4 paper-strength `MissingLemma_Thm52LowDegreeFamilySpecOnly (ε)` | **REDUCED** to `MissingLemma_AlmanWilliamsLowDegList (ε)`; reduction DISCHARGED (`thm52SpecOnly_of_almanWilliams`) | commit + EXIT=0 + trio |
| N2.B.5 `MissingLemma_Thm45PartitionSelection (ε)` | **PARTIAL** (small-gate case `thm45_smallGate` DISCHARGED) + **REDUCED** to `MissingLemma_Thm45AvgCoverage (ε)`; reduction DISCHARGED (`thm45_of_avgCoverage`) | commit + EXIT=0 + trio |

Neither paper-strength residue is claimed discharged: the two named sub-lemmas
(`MissingLemma_AlmanWilliamsLowDegList`, `MissingLemma_Thm45AvgCoverage`) are
`def … : Prop` (uninhabited), no instance claimed. The exact gap in each case is
named, not papered over.

## UPDATED TIER B OPEN-FIELD LIST (N2.B)

Previous (mint_21): `MissingLemma_Thm52LowDegreeFamilySpec` /
`MissingLemma_Thm45PartitionSelection` / `dial_46`.

- N2.B.1 Mint stages: D (unchanged).
- N2.B.2 `runtime_rel_scaled`: D (unchanged).
- N2.B.3 `hL`: CLOSED (unchanged).
- N2.B.4 Thm 5.2: mint_21's `MissingLemma_Thm52LowDegreeFamilySpec` now
  DISCHARGED (artifact, 60a); the true paper-strength residue is
  `MissingLemma_Thm52LowDegreeFamilySpecOnly`, now REDUCED to
  `MissingLemma_AlmanWilliamsLowDegList` (Alman-Williams'15 `1hotSUM`
  low-degree list approximation). This is the paper's engine.
- N2.B.5 `sens_bound` / Thm 4.5: `MissingLemma_Thm45PartitionSelection` now
  PARTIAL (small-gate case discharged) + REDUCED to
  `MissingLemma_Thm45AvgCoverage` (the random-restriction average-coverage
  core).
- N2.B.6 `dial_46` pipeline: O (unchanged, NOT landed).
- (N3.4 `haccUngated`, N4.2 unconditional synthesis: O, unchanged.)

N_before = 3 named (Thm52LowDegreeFamilySpec, Thm45PartitionSelection, dial_46).
N_after = 4 named (AlmanWilliamsLowDegList, Thm45AvgCoverage, dial_46, plus the
mint_21 `Thm52LowDegreeFamilySpec` which is now DISCHARGED/closed):
`Thm52LowDegreeFamilySpec` CLOSED (artifact), `Thm45PartitionSelection`
PARTIAL+reduced. The two remaining paper-strength terms are now the paper's OWN
engine lemmas (Alman-Williams list approximation; random-restriction coverage),
not hypothesis fields.

## DOPPLER FIELDS

- N_before (mint_21 after): 3 (Thm52LowDegreeFamilySpec + Thm45PartitionSelection
  + dial_46).
- N_after: 4 named, sharpened: (a) mint_21's `MissingLemma_Thm52LowDegreeFamilySpec`
  DISCHARGED as an artifact, residual re-named and REDUCED to
  `MissingLemma_AlmanWilliamsLowDegList`; (b) `MissingLemma_Thm45PartitionSelection`
  PARTIAL + REDUCED to `MissingLemma_Thm45AvgCoverage`; (c) `dial_46` unchanged.
- net shift: 3 to 4 named fields, but both mint_21 residues are now one level
  deeper (the artifact discharged; the paper-strength engine named and the
  reductions kernel-checked), verified against the fetched paper text/slides.
- depth: text depth 2 (the paper's Lemma 5.1 / Thm 5.2 / Thm 4.5 re-read from
  mint_01/mint_21 fragments plus the author slides fetched this loop).
- error_named: mint_21's `MissingLemma_Thm52LowDegreeFamilySpec` is DISCHARGEABLE
  (its "constant on the column" premise is vacuous on the hard columns, where the
  artifact reads the target); the paper-strength `SpecOnly` needs the
  Alman-Williams engine (not in-repo); the sensitivity-averaging route for
  `Thm45PartitionSelection` DIVERGES (`k·2^{2k}·S/(B+1)`), so the
  random-restriction average-coverage bound (`MissingLemma_Thm45AvgCoverage`) is
  the true gap and requires bounded weights (repo model has unbounded `Int`
  weights).

## COMMITS

- This record's Lean commit: `8fed361b` (`lean/FrontierB3bMint.lean`, Stage 60/61 +
  two named-residue defs + `#print axioms` lines). Explicit pathspecs only; no
  root oleans created (main olean written direct to `.lake/build/lib/lean`); sister
  untracked `lean/FrontierB3bShadow.olean` / `lean/buildlog.txt` untouched and
  uncommitted.
- This record commit: `papers/loop_frontierb3b_mint_22.md`.
- Addendum commit / same record commit: `papers/pathmap_verdict_strict.md`
  (N2.B.4-B.5 re-dispositioned).

## BUILD RECEIPT

- Chain: A/B oleans unchanged (A/B sources untouched since mint_19; their
  `.lake/build/lib/lean` oleans reused); main rebuilt via the serialized slot
  (wrapper, owner mint-22): `lake env lean -o
  .lake/build/lib/lean/FrontierB3bMint.olean -R . FrontierB3bMint.lean` →
  `MAIN_EXIT=0`.
- Axioms: `#print axioms` for `thm52_lowDegreeFamilySpec_discharged`,
  `thm52SpecOnly_of_almanWilliams`, `badSpecs_mul_le_sum_nonConstCount`,
  `thm45_smallGate`, `partKSeq_le_self`, `thm45_of_avgCoverage` all print
  `[propext, Classical.choice, Quot.sound]`; grep for `sorryAx` over the full
  build output is empty.
- Numeric: `mint22_numeric_check.py` (temp, not committed).
- No P=NP / P!=NP claim.
