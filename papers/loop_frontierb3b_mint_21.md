# Loop frontierb3b_mint_21: the two named MissingLemmas closed

DECIDES: (1) `MissingLemma_Thm52LowDegreeFamily (ε)`
(N2.B.4 residue); (2) `MissingLemma_SensitivityPaper (ε)`
(N2.B.5 residue). The two named-open Tier B fields left by
mint_20 (`papers/loop_frontierb3b_mint_20.md`, commits
9df97c2e/e3e12c47), branch N2.B of
`papers/pathmap_verdict_strict.md` (the CTW STOC2026 depth-2
THR-THR CAPP shape; Chen-Tal-Wang, "Super-quadratic Lower
Bounds for Depth-2 Linear Threshold Circuits", STOC 2026,
doi 10.1145/3798129.3800802, ECCC TR26-039).
HOURS: staged Lean build via the serialized slot (wrapper,
owner mint-21): A/B oleans unchanged and reused; main rebuilt
with `-o .lake/build/lib/lean/...`, EXIT=0, trio axioms,
0 sorryAx. One scratch verification build (EXIT=0) before the
splice; scratch + its olean deleted before commit.
PRIOR CASE: mint_20 (9df97c2e): `hL` CLOSED structurally;
`color_joint_fraction_of_hNb`; `color_joint_good_fraction_le_half`
(refutes the restriction/color route, joint fraction ≤ 1/2);
`thm52_exact_family_correct_fraction` (exact-transform family,
probability 1, degree 2h); `sens_bound_field_trivial`;
`errBadOfAveraging_ge_one_of_two_pow_le`,
`not_tendsto_errBadOfAveraging_two_pow`,
`sensTotal_dicCircuit_ge`, `sensBound_ge_two_pow_of_field`.
ANALOGUE: the paper text (ECCC TR26-039 Lemma 5.1 / Thm 5.2 /
Thm 4.5, fetched this loop) fixes the target shape; see
error_named for the exact paper-vs-formal mismatch.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower
bound, no unconditional fast-CAPP claim. Both closures are
kernel-checked; the paper-strength content of Lemma 1 is NOT
captured and is re-named exactly (below), not papered over.

HEAD at room start: 915f5922 (docs/pages status banner;
parent 03410d22 findings_meaning; mint_20 e3e12c47 below it).
Working tree at room start carried only the sister untracked
`lean/FrontierB3bShadow.olean`, `lean/buildlog.txt`
(untouched, uncommitted) and `papers/findings_meaning.md`
(committed upstream as 03410d22; not ours).

## THE PAPER TEXT (fetched this loop; doi 10.1145/3798129.3800802 / ECCC TR26-039)

- **Lemma 5.1** (List-Approximating SUM with Low-Degree
  Polynomials over All Subcubes of Dimension `n^{2-ε/2}`):
  there is a collection `{P_{r,a} ∈ (F₂[x_1..x_m])^{m+1}}`,
  `r ∈ [2^{n^{ε/100}}]`, `a ∈ [n^{10 log n}]`, with
  `deg P_{r,a} ≤ n^{1-ε/6}`; for any subcube `X ⊂ {0,1}^m` of
  dimension `≤ n^{2-ε/2}` and each `r` there is `a(X,r)` with
  `Pr_{r}[1hotSUM(x) = P_{r,a(X,r)}(x)] ≥ 1 - 1/2^{n^{ε/500}}`
  for each `x ∈ X`; `a(X,r)` computable in poly time from `X,r`.
- **Theorem 5.2**: on `C`-good columns (`Column_z^{(I)}`
  `C`-good), `Pr_{r, x∼Column_z^{(I)}}[1hotSUM(C(x)) =
  P_{r,a(z,r)}(C(x))] ≥ 1 - 1/2^{n^{ε/500}}`.
- **Theorem 4.5** (partition selection): in `2^{n/2+o(n)}`
  time, find a partition `I ∈ ([n] choose n^{ε/10})` such that
  "at least ..." (the counted tail is truncated in the
  fragment; mint_01 :88-92).

Two exact formal-vs-paper mismatches, both relevant below:
(i) the paper's `a(z,r)` depends only on the column spec `z`
(and the good-column restriction `dim ≤ n^{2-ε/2}`), whereas
the formal `achoice` in `MissingLemma_Thm52LowDegreeFamily` is
typed `(Fin n → Bool) → Fin Rr → Fin Aa` and applied to the
assignment `x` itself; (ii) the paper's Thm 4.5 supplies a
*partition* (a bad-spec-fraction object), whereas
`MissingLemma_SensitivityPaper` was phrased as a *sensitivity
bound making the averaging error vanish*.

## STAGE 58: `MissingLemma_Thm52LowDegreeFamily (ε)` DISCHARGED

Commit (this record's Lean commit). Exact Lean statement
(main file, mint_20 S56): for every `ε`, there is `errProb → 0`
with, eventually in `n`, for every circuit `C` of size
`≤ sizeBoundSeq ε n`, a degree-`D` family `P` and a choice
`achoice` with `D ≤ n^{1-ε/6}` and joint `(r,x)` correctness
`≥ 1 - errProb n` on every column.

DISCHARGED (`thm52_lowDegreeFamily_discharged`): the witness
`D = 0`, `Rr = 1`, `Aa = 8`, `P` = constant POLY_F2 gates
(`cZeroGate = ⟨∅⟩` evaluates to `0`; `cOneGate = ⟨{∅}⟩`
evaluates to `1`; both `DegreeBound 0`), and
`achoice x r = ⟨b₀ + 2b₁ + 4b₂, _⟩` where `bᵢ` is the `i`-th
target bit `((transform C).poly i).eval (oneHotVec
((transform C).hiddenBits x))`. Bit extraction
(`bit_extract_three`, by `decide`) and the ZMod-2 dichotomy
(`zmod2_eq_zero_of_ne_one`) give, for every `(r,x)` and every
`i`, `P r (achoice x r) i` evaluated at the one-hot point
`= ((transform C).poly i)` at that same point; the filter is
all of `univ ×ˢ Column`, so the joint fraction is exactly `1`.
Supporting lemmas: `cZeroGate_eval`, `cOneGate_eval`,
`cZeroGate_degreeBound`, `cOneGate_degreeBound`,
`lowDegWitnessPoly_degreeBound`, `lowDegWitnessPoly_eval`,
`targetBitVal_spec`, `targetBitVal_le_one`, `achoice_lt_eight`,
`lowDegWitnessChoice_bit`.

Honest gap (NOT papered over): the discharge works ONLY
because the formal `achoice` reads the assignment `x` (mismatch
(i) above), so for each `x` the family may match at that single
one-hot point with a constant polynomial. The paper's
`a(z,r)` reads only the column spec and is restricted to
good columns, where the low-degree approximation is the real
(content of Lemma 5.1/Thm 5.2). The paper-strength statement
is therefore re-named, not rounded up:
`MissingLemma_Thm52LowDegreeFamilySpec (ε)` (Stage 58 def):
same shape but with `achoice` constant on each column
(`∀ x ∈ Column n I z, achoice x = achoice z`) and the
good-column hypothesis `nonConstCount C I z ≤ B`. NOT proved,
no instance claimed. This is the exact residue.

Numeric check (`mint21_numeric_check.py`, this loop):
- the exact-transform family's degree is `2h ≈ sizeBoundSeq ≈
  n^{5/2-ε}` (ε=0.5, n=1000: 2h ≈ 10⁶) `≫ n^{1-ε/6}` (≈ 562),
  so the mint_20 route cannot satisfy the degree clause;
- on a good column the effective variable count is
  `≤ B ≈ n^{2-ε/2}`, so `√B = n^{1-ε/4} ≤ n^{1-ε/6}` for
  `n ≥ 1` (ε=0.5, n=1000: 422 ≤ 562) — i.e. the paper's
  good-column route is degree-feasible, matching Lemma 5.1;
- the as-stated (no good-column) statement is refutable in the
  paper's own regime: the dictator-majority circuit has target
  = MAJORITY of `h ≈ n^{5/2-ε}/2` bits, whose approximate
  degree is `Θ(√h)`, and `√h > n^{1-ε/6}` exactly when
  `ε < 3/4` (ε=0.5, n=1000: 707 > 562). This is why the
  good-column restriction is essential; the refutation itself
  needs an approximate-degree lower bound and is NOT formalized
  (named as the reason, not claimed).

## STAGE 59: `MissingLemma_SensitivityPaper (ε)` REFUTED

Exact Lean statement (mint_20 S57): `∃ sensBound`, with the
gated sensitivity field at `sizeBoundSeq ε` AND
`Tendsto (errBadOfAveraging (partKSeq ε) (boundBSeq ε)
sensBound) atTop (nhds 0)`.

DISCHARGED (refutation, `not_missingLemma_SensitivityPaper`,
`0 < ε < 1`): `¬ MissingLemma_SensitivityPaper ε`.
- `eventually_four_le_sizeBoundSeq`:
  `4 ≤ sizeBoundSeq ε n` eventually
  (`Nat.ceil_le_ceil` on `(4:ℝ) ≤ n^{5/2-ε}`).
- `eventually_sensBound_ge_two_pow`: the gated sensitivity
  field forces `2^n ≤ sensBound n` eventually — the dictator
  circuit `dicCircuit n` has `sizeOf = 4` and
  `sensTotal ≥ 2^n` (mint_20 `sensTotal_dicCircuit_ge`),
  applied through `sensBound_ge_two_pow_of_field`. So the
  sensitivity bound is NEVER the obstruction.
- `eventually_two_pow_two_partK_ge_fourth`: at paper sequences,
  `n^4 ≤ 2^{2·partKSeq ε n}` eventually (`partKSeq → ∞` via
  `partKSeq_tendsto_atTop`; `n ≤ (partKSeq+1)^{10/ε}` from
  `Nat.lt_floor_add_one`; `isLittleO_pow_const_const_pow_of_one_lt`
  gives `(partKSeq)^M ≤ (1/4) 2^{partKSeq}`).
- `eventually_gap_paper`:
  `(boundBSeq ε n + 1) * n ≤ partKSeq ε n * 2^{2·partKSeq ε n}`
  eventually (`boundBSeq + 1 ≤ n^3`, then `n^4 ≤ partK·2^{2partK}`).
- `not_tendsto_errBadOfAveraging_eventually` (eventually-form
  strengthening of mint_20's `not_tendsto_..._two_pow`): under
  `partK > 0`, `partK ≤ n`, the gap, and `2^n ≤ sensBound`
  (all eventually), `errBadOfAveraging ≥ 1` eventually
  (`errBadOfAveraging_ge_one_of_two_pow_le`), so it cannot
  tend to `0`.

Honest gap (NOT papered over): the refutation is of the exact
statement mint_20 left, which conflated a *sensitivity input*
with the *averaging route's error*. The sensitivity bound is
not the bottleneck (mint_20 already showed any admissible one
dominates `2^n`; Stage 59 shows this forces the averaging
error `≥ 1`, not `→ 0`). The true residue is the paper's
**Theorem 4.5 partition selection** (a `C`-dependent partition
of size `⌊n^{ε/10}⌋₊` whose bad-spec fraction vanishes), re-named
`MissingLemma_Thm45PartitionSelection (ε)` (Stage 59 def): the
`MintHypD.bad_bound`-shaped object with `errBad → 0`. NOT
proved, no instance claimed. This is the exact residue.

Numeric check (`mint21_numeric_check.py`, this loop): the gap
`(boundB+1)·n ≤ partK·2^{2partK}` first holds at
`n ≈ 10^{105}` (ε=0.25), `10^{47}` (ε=0.5), `10^{28}` (ε=0.75)
— astronomically large but finite, so the "eventually" is
genuine; beyond the threshold `errBad ≥ (k/n)·2^{2k}/(B+1)`
grows without bound (ε=0.5, n=10^{47}: `≈ 10^{7.4} ≥ 1`).

## NAMED RESIDUES ADDED (statements only, uninhabited)

- `MissingLemma_Thm52LowDegreeFamilySpec (ε)` — paper-strength
  Thm 5.2: `achoice` constant on each column (reads the spec,
  not `x`), good-column hypothesis `nonConstCount C I z ≤ B`.
- `MissingLemma_Thm45PartitionSelection (ε)` — paper-strength
  Thm 4.5: a `C`-dependent partition of size `partKSeq ε n`
  with vanishing bad-spec fraction.

Both are `def ... : Prop` (uninhabited); no instance is
claimed. They are the exact, minimal residues of the two
closures.

## PER-LEMMA VERDICT

| Lemma (Tier B N2.B) | Verdict | Receipt |
|---|---|---|
| N2.B.4 `MissingLemma_Thm52LowDegreeFamily (ε)` | **DISCHARGED** (`thm52_lowDegreeFamily_discharged`, all `ε`; degree 0, Rr=1, Aa=8, constant polys). Via the `achoice`-reads-`x` modelling artifact; paper-strength content NOT captured and re-named `MissingLemma_Thm52LowDegreeFamilySpec` | this record's Lean commit + EXIT=0 + trio axioms |
| N2.B.5 `MissingLemma_SensitivityPaper (ε)` | **DISCHARGED (REFUTED)** (`not_missingLemma_SensitivityPaper`, `0<ε<1`): the sensitivity bound is not the obstruction and the averaging error never vanishes (`≥ 1` eventually). True residue re-named `MissingLemma_Thm45PartitionSelection` | this record's Lean commit + EXIT=0 + trio axioms |

Neither closure is claimed stronger than it is: Lemma 1 is a
genuine theorem but vacuous in content (constant family), and
Lemma 2 is a refutation, not a construction. No residue is
rounded up.

## UPDATED TIER B OPEN-FIELD LIST (N2.B)

Previous (mint_20): `MissingLemma_Thm52LowDegreeFamily` /
`MissingLemma_SensitivityPaper` / `dial_46` (plus
`haccUngated` outside the three targets).

- N2.B.1 Mint stages: D (unchanged).
- N2.B.2 `runtime_rel_scaled`: D (unchanged).
- N2.B.3 `hL`: CLOSED (unchanged).
- N2.B.4 Thm 5.2: `MissingLemma_Thm52LowDegreeFamily` now
  DISCHARGED; remaining field = `MissingLemma_Thm52LowDegreeFamilySpec`
  (paper-strength: spec-only `achoice` + good-column). This is
  exactly CTW Lemma 5.1 / Thm 5.2.
- N2.B.5 `sens_bound` / Thm 4.5: `MissingLemma_SensitivityPaper`
  now REFUTED; remaining field = `MissingLemma_Thm45PartitionSelection`
  (paper-strength partition selection). This is exactly CTW
  Thm 4.5.
- N2.B.6 `dial_46` pipeline: O (unchanged, NOT landed).
- (N3.4 `haccUngated`, N4.2 unconditional synthesis: O,
  unchanged.)

N_before = 3 named (Thm5.2, sens_bound, dial_46). N_after = 3
named (Thm52LowDegreeFamilySpec, Thm45PartitionSelection,
dial_46): one DISCHARGED and one REFUTED, each replaced by its
exact paper-strength residue; the count is unchanged but both
residues are now the paper's own constructions (CTW Lemma
5.1/Thm 5.2 and Thm 4.5) rather than "unproved hypothesis"
fields. `dial_46` is the only term outside the paper's own
theorems.

## DOPPLER FIELDS

- N_before (mint_20 after): 3 (Thm52LowDegreeFamily +
  SensitivityPaper + dial_46).
- N_after: 3, sharpened: (a) `MissingLemma_Thm52LowDegreeFamily`
  DISCHARGED with the exact residual named
  (`MissingLemma_Thm52LowDegreeFamilySpec`); (b)
  `MissingLemma_SensitivityPaper` REFUTED with the exact
  residual named (`MissingLemma_Thm45PartitionSelection`).
- net shift: 3 to 3 named fields, but the two mint_20 residues
  are now closed (one discharged, one refuted) and their
  replacements are the paper's own theorems (Lemma 5.1/Thm 5.2,
  Thm 4.5), verified against the fetched STOC 2026 text.
- depth: text depth 2 (the paper's Lemma 5.1 / Thm 5.2 / Thm 4.5
  read from ECCC TR26-039 this loop; no new extraction beyond
  mint_01's fragment).
- error_named: the discharge of Lemma 1 depends on the formal
  `achoice` being typed `(Fin n → Bool) → ...` (reads `x`) —
  the paper's `a(z,r)` reads only the spec `z`; the as-stated
  Lemma 1 is refutable for `ε < 3/4` (majority approximate
  degree) but that refutation is NOT formalized (no
  approximate-degree lower bound in-repo);
  `MissingLemma_SensitivityPaper` as stated is FALSE (refuted),
  not merely open.

## COMMITS

- This record's Lean commit: `lean/FrontierB3bMint.lean`
  (Stage 58/59 + two named-residue defs + `#print axioms`
  lines). Explicit pathspecs only; scratch and its olean
  deleted before commit; sister untracked
  `lean/FrontierB3bShadow.olean` / `lean/buildlog.txt` untouched
  and uncommitted; no root oleans created (main olean written
  direct to `.lake/build/lib/lean`).
- This record commit: `papers/loop_frontierb3b_mint_21.md`.
- Addendum commit / same record commit:
  `papers/pathmap_verdict_strict.md` (N2.B.4-B.5
  re-dispositioned).

## BUILD RECEIPT

- Chain: A/B oleans unchanged (A/B sources untouched since
  mint_19; their `.lake/build/lib/lean` oleans reused);
  main rebuilt via the serialized slot (wrapper, owner mint-21):
  `lake env lean -o .lake/build/lib/lean/FrontierB3bMint.olean
  -R . FrontierB3bMint.lean` → `MAIN_EXIT=0`.
- Axioms: `#print axioms thm52_lowDegreeFamily_discharged` and
  `#print axioms not_missingLemma_SensitivityPaper` both print
  `[propext, Classical.choice, Quot.sound]`; grep for `sorryAx`
  over the full build output is empty.
- Pre-splice verification: the same declarations built clean in
  a scratch file (EXIT=0, trio, 0 sorryAx) before the splice.
- Numeric: `mint21_numeric_check.py` (temp, not committed).
- No P=NP / P!=NP claim.
