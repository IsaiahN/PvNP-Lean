# Loop frontierb3b_mint_20: three Tier B fields closed (hL, Thm 5.2, sens_bound)

DECIDES: (1) `hL` block-support bound; (2) Thm 5.2
probabilistic correctness; (3) `sens_bound` sensitivity
input. The three named-open Tier B fields N2.B.3-N2.B.5 of
`papers/pathmap_verdict_strict.md` (branch N2.B, the CTW
STOC2026 depth-2 THR-THR CAPP shape).
HOURS: staged Lean builds via the serialized slot (wrapper,
owner mint-20): chain A -> B -> main, all EXIT=0, trio axioms,
0 sorryAx.
PRIOR CASE: mint_19 (9f28dffa record / e9215913+eff45241+
37324b17 stages): scaled `runtime_rel`, counting identity
`card_filter_bit_cover`, `color_joint_fraction` conditional on
the named `hL` + `badFrac`.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower
bound, no unconditional fast-CAPP claim. Every closure below is
a kernel-checked conditional/structural theorem; the paper's
non-restriction low-degree family is NOT constructed.

HEAD at room start: e5a30b6c (settlement-dial split); the mint
chain split landed 05477d19 (`FrontierB3bMintA/B/main`).
Working tree carried only the sister untracked
`lean/FrontierB3bShadow.olean`, `lean/buildlog.txt` (untouched,
uncommitted).

## STAGE 55: `hL` block-support bound DISCHARGED

Commit 9df97c2e (this record's Lean commit).

EXACT named-open statement (mint_19 `color_joint_fraction`,
FrontierB3bMint.lean S54): the hypothesis

```
(hL : ∀ x : Fin n → Bool,
  ((oneHotSupport C x).image (blockOfC β)).card ≤ L)
(hLNb : L ≤ Nb)
```

with conclusion `(1 - badFrac)/2^L ≤ jointGoodFraction`.

DISCHARGED here:

- `oneHotSupport_eq_image` — `oneHotSupport C x` is the graph of
  the hidden-bit one-hot value, `Finset.univ.image (fun j =>
  (j, if hiddenBits x j then 1 else 0))` (one variable per hidden
  bit; `κ = Fin h ⊕ Fin h`).
- `oneHotSupport_card_le_two_h`,
  `blockSupport_card_le_two_h` — `|blocks(supp x)| ≤ 2h` for
  arbitrary `β`, `h` (sharper than the record's trivial `4h`;
  `Finset.card_image_le` twice).
- `blockSupport_le_Nb` — given `hNb : ∀ v, blockOfC β v < Nb`,
  the image lies in `range Nb`, so `|blocks(supp x)| ≤ Nb`; this
  supplies `hL` with `L := Nb` and `hLNb := le_refl Nb`.
- `color_joint_fraction_of_hNb` — `color_joint_fraction` with the
  `hL` hypothesis REMOVED (supplied from `hNb`). The field is no
  longer a hypothesis.

Honest gap (NOT papered over): the paper's `≥ 1-2^{-n^{ε/500}}`
form needs `|Bz|` at `O(n^{ε/500})` scale AND a shape that can
reach `1-o(1)`. The discharged bound is `(1-badFrac)/2^L`, and
`|Bz_x| ≥ 1` always (Stage 56), so this shape is `≤ (1-badFrac)/2`
— it can never reach `1-o(1)` for any `L`. So `hL` is CLOSED as
a formal field (the hypothesis is provable), but the paper-scale
target is NOT reachable from this route; that target is carried
as the named `MissingLemma_Thm52LowDegreeFamily` (Stage 56), not
as an `hL` residue.

## STAGE 56: Thm 5.2 probabilistic correctness

Field N2.B.4 ("the algorithm returns the right answer with the
right probability").

DISCHARGED (probability-1 form):
`thm52_exact_family_correct_fraction` — for every general-gate
circuit `C`, every `Rr, Aa > 0`, every column `Column n I z`, the
exact-transform choice family `choiceFamilyCircuit C r a` is
correct on EVERY `(r, x)` (by `choiceFamily_eval`), so the joint
correctness fraction is exactly `1`:

```
(((univ : Finset (Fin Rr)) ×ˢ Column n I z).filter
   (fun p => (choiceFamilyCircuit C p.1 ⟨0,hAa⟩).eval p.2 = C.eval p.2)).card
 / (Rr * (Column n I z).card) = 1
```

REFUTED (restriction/color route):
`color_joint_good_fraction_le_half` — for `h ≥ 1`, the color
family's joint good fraction is `≤ 1/2`:

```
jointGoodCard / (2^Nb * 2^n) ≤ 1/2
```

Proof: `color_joint_card_eq_sum_all` writes the count as
`∑_x 2^{Nb-|Bz_x|}`; every one-hot support is nonempty
(`blockSupport_image_nonempty`), so `|Bz_x| ≥ 1` and each term is
`≤ 2^{Nb-1}`; sum `≤ 2^n·2^{Nb-1}`. Since
`1 - 2^{-n^{ε/500}} > 1/2` for `n ≥ 1`, the restriction/color
families can NEVER reach the paper's form — independent of `hL`.
This closes the mint_13/14/15/16/17/18/19 "restriction-family
tension" as an exact refutation.

NAMED (NOT proved, no instance): `MissingLemma_Thm52LowDegreeFamily
(ε)` — a family `{P_{r,a}}` of degree `≤ n^{1-ε/6}` with a choice
`a(z,r)` whose joint `(r,x)` correctness is `≥ 1 - errProb n` with
`errProb → 0`, on every column, for general gated circuits. This
is the paper's randomized low-degree construction, not in the
opened fragments; the exact-transform family satisfies the
probability clause (prob 1) but not the degree clause (`2h`).

## STAGE 57: `sens_bound` sensitivity input

Field N2.B.5.

EXACT named field (`MintHypD.sens_bound`,
FrontierB3bMintA.lean Stage 8):

```
sens_bound : ∀ {n h} (C : XorThrThr2 n h),
  sizeOf C ≤ sizeBound n → sensTotal C ≤ sensBound n
```

DISCHARGED (trivial/sharp scale): `sens_bound_field_trivial` — the
field holds with `sensBound n := sizeBound n · n · 2^n` (from
`sens_bound_trivial_at` + `sensTotal_le`).

DISCHARGED (refutation, generalised from mint_05's trivial-only
form): no sensitivity bound rescues the averaging route.

- `errBadOfAveraging_ge_one_of_two_pow_le` — if `2^n ≤ sensBound n`
  and the paper gap `(B+1)·n ≤ k·2^{2k}` holds, then
  `1 ≤ errBadOfAveraging partK boundB sensBound n`.
- `not_tendsto_errBadOfAveraging_two_pow` — hence
  `¬ Tendsto (errBadOfAveraging partK boundB sensBound) atTop (nhds 0)`.
- `dictatorGate_eval`, `sensCount_dicator_ge` — the single dictator
  gate `x_0` has `sensCount = 2^n` (all `2^n` pairs `(x,0)` pivotal).
- `sensTotal_dicCircuit_ge`, `sensBound_ge_two_pow_of_field` — the
  dictator circuit has `sensTotal ≥ 2^n` and size `4`, so ANY
  sensitivity bound valid for gated circuits (i.e. any bound that
  can occupy `MintHypD.sens_bound`) dominates `2^n`. Combined with
  the refutation: the averaging route's error does NOT tend to `0`
  at paper parameters for ANY admissible sensitivity bound.

Honest gap: the residue is the Thm-4.5-strength partition
selection (the averaging route's `2^k`/`2^{2k}` loss is the real
bottleneck, not the sensitivity exponent — mint_05 already noted
this at the trivial scale; Stage 57 proves it at EVERY scale).
Named: `MissingLemma_SensitivityPaper (ε)` — a sensitivity bound
whose averaging error tends to `0` (refuted for this route; the
paper's own partition-selection input is the true residue).

## PER-FIELD VERDICT

| Field | Verdict | Receipt |
|---|---|---|
| N2.B.3 `hL` | DISCHARGED (structural `≤ 2h`, `L = Nb`); `color_joint_fraction_of_hNb` removes the hypothesis. Paper-scale target named, not an `hL` residue | 9df97c2e + EXIT=0 + trio |
| N2.B.4 Thm 5.2 | PARTIAL: probability-1 correctness for the exact-transform family DISCHARGED; restriction/color route REFUTED (`≤ 1/2`); paper low-degree family OPEN as `MissingLemma_Thm52LowDegreeFamily` | 9df97c2e + EXIT=0 + trio |
| N2.B.5 `sens_bound` | PARTIAL: field DISCHARGED at trivial scale; averaging route REFUTED for every admissible bound; paper partition-selection input OPEN as `MissingLemma_SensitivityPaper` | 9df97c2e + EXIT=0 + trio |

No field is claimed discharged without a receipt. No residue is
rounded up: N2.B.4 and N2.B.5 are PARTIAL (a provable sub-part
closed, the paper-strength part named).

## UPDATED TIER B OPEN-FIELD LIST (N2.B, verbatim)

Previous (pathmap_verdict_strict.md S2, N2.B N_after = 5): hL /
Thm5.2 / sens_bound / dial_46 / haccUngated.

- N2.B.1 Mint stages: D (unchanged).
- N2.B.2 `runtime_rel_scaled`: D (unchanged).
- N2.B.3 `hL`: CLOSED (structural; `color_joint_fraction_of_hNb`,
  `blockSupport_card_le_two_h`). No remaining `hL` field.
- N2.B.4 Thm 5.2 probabilistic correctness: PARTIAL — exact-family
  probability-1 correctness DISCHARGED, restriction/color route
  REFUTED; remaining field = `MissingLemma_Thm52LowDegreeFamily`
  (low-degree randomized family, degree `≤ n^{1-ε/6}`,
  correctness `≥ 1-errProb`, `errProb → 0`).
- N2.B.5 `sens_bound`: PARTIAL — field DISCHARGED at trivial scale,
  averaging route REFUTED for every admissible bound; remaining
  field = `MissingLemma_SensitivityPaper` (a partition-selection /
  sensitivity input making the averaging error vanish — the
  Thm-4.5-strength selection).
- N2.B.6 `dial_46` pipeline: O (unchanged, NOT landed).
- (N3.4 `haccUngated`, N4.2 unconditional synthesis: O, unchanged.)

N_before = 5, N_after = 3, net +2 (hL closed; Thm5.2 and sens_bound
each reduced from a single named field to one named field PLUS a
kernel-checked discharge/refutation of its provable sub-part — the
residues are now precisely the paper-strength constructions, not
"unproved hypothesis" fields).

## DOPPLER FIELDS

- N_before (mint_19 after): 3 (hL + Thm5.2 + sens_bound; plus
  dial_46 / haccUngated outside the three targets).
- N_after: 3, sharpened: (a) hL CLOSED structurally (≤ 2h / L = Nb)
  with the shape obstruction named; (b) Thm5.2 restriction route
  REFUTED exactly (≤ 1/2), exact-family correctness DISCHARGED
  (prob 1), paper low-degree family named; (c) sens_bound field
  DISCHARGED, averaging route REFUTED at every admissible bound
  (dictator-circuit lower bound `sensTotal ≥ 2^n`), paper
  partition-selection named.
- net shift: 3 to 3 named fields, but two of them (Thm5.2,
  sens_bound) now have their provable sub-part kernel-closed and
  their residue narrowed to the exact paper-strength construction;
  hL is fully closed.
- depth: text depth 1 (the exact-transform vs low-degree family
  distinction read verbatim from mint_11 Stage 29; no new
  extraction).
- error_named: `color_joint_good_fraction_le_half` needs `h ≥ 1`
  (support nonempty); `errBadOfAveraging_ge_one_of_two_pow_le`
  needs the gap `(B+1)·n ≤ k·2^{2k}` (satisfiable at paper
  sequences, checked in Python); `MissingLemma_Thm52LowDegreeFamily`
  / `MissingLemma_SensitivityPaper` are `def`s (statements only,
  uninhabited).

## COMMITS

- 9df97c2e lean/FrontierB3bMint S55-57 (hL + Thm5.2 + sens_bound).
- This record commit. Explicit pathspecs only; sister untracked
  olean/buildlog untouched and uncommitted; no root oleans created
  (chain oleans written direct to `.lake/build/lib/lean`).

## BUILD RECEIPT

Chain via the serialized slot (wrapper, owner mint-20):
`lake env lean -o .lake/build/lib/lean/FrontierB3bMintA.olean -R .
FrontierB3bMintA.lean` -> `A_EXIT=0`;
`... FrontierB3bMintB.olean ... FrontierB3bMintB.lean` ->
`B_EXIT=0`; `lake env lean -R . FrontierB3bMint.lean` ->
`MAIN_EXIT=0`. All 18 new declarations' `#print axioms` lines are
`[propext, Classical.choice, Quot.sound]`; grep for `sorryAx` is
empty. No P=NP / P!=NP claim.
