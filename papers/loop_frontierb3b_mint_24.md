# Loop frontierb3b_mint_24: the two mint_22 modelling gaps fixed

DECIDES: (1) MODELLING GAP 1 — the UNBOUNDED `Int` weights of the repo's
threshold-gate model, which block the random-restriction AVERAGE-COVERAGE bound
(`MissingLemma_Thm45AvgCoverage`); (2) MODELLING GAP 2 — the `achoice`
SPEC-ONLY typing, so that the paper's `a(z,r)` (which reads only the column spec
`z`) is expressible. Both gaps were named (in prose) by mint_22
(`papers/loop_frontierb3b_mint_22.md`, commits 8fed361b/aa7afcbe). Branch N2.B of
`papers/pathmap_verdict_strict.md` (the CTW STOC2026 depth-2 THR-THR CAPP shape;
Chen-Tal-Wang, "Super-quadratic Lower Bounds for Depth-2 Linear Threshold
Circuits", STOC 2026, doi 10.1145/3798129.3800802, ECCC TR26-039).
User decision 2026-12-23: proceed with (A) formalize the engines
unconditionally; process change — fix the modelling gaps FIRST, cap the
reduce-loop, parallelize the engines.
HOURS: one scratch verification build (EXIT=0, trio axioms, 0 sorryAx) before the
splice; one main-file rebuild via the serialized slot (wrapper, owner mint-24):
A/B oleans unchanged and reused, main rebuilt with `-o
.lake/build/lib/lean/FrontierB3bMint.olean`, `MAIN_EXIT=0`, trio axioms, 0
sorryAx; one python numeric check (`mint24_numeric_check.py`). Scratch file and
its artifacts deleted before commit.
PRIOR CASE: mint_22 (aa7afcbe record / 8fed361b Lean): mint_21's
`MissingLemma_Thm52LowDegreeFamilySpec` DISCHARGED as an artifact; paper-strength
`MissingLemma_Thm52LowDegreeFamilySpecOnly` (spec-only `achoice`) NAMED and
REDUCED to `MissingLemma_AlmanWilliamsLowDegList`; `MissingLemma_Thm45PartitionSelection`
PARTIAL + REDUCED to `MissingLemma_Thm45AvgCoverage`. mint_22 named two modelling
gaps in prose but did NOT fix them in the model: the coverage bound carried no
weight hypothesis (unbounded `Int` weights), and the spec-only typing was present
only inside one `def` (not first-class).
ANALOGUE: the paper text (CTW Lemma 5.1 / Thm 5.2 / Thm 4.5) fixes the target
shape; the repo's own EO/Sperner machinery (mint_07 `heo_of_boundedWeight`,
`exists_good_partition_eoOf_of_gates`; mint_08 `errBadFiber`,
`badSpecs_fraction_le_errBadFiber`) is EXACTLY the bounded-weight instance of the
coverage bound — confirming the gap is a missing hypothesis, not a missing
argument.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower bound, no
unconditional fast-CAPP claim. The deliverable is the MODEL UPGRADE: the two
previously-inexpressible statements are now WELL-FORMED named fields (they are
NOT proved — no instance claimed). The reduce-loop is CAPPED: the engines are
stated, not reduced further.

HEAD at room start: aa7afcbe (mint_22 record). Working tree at room start carried
only the sister untracked `lean/FrontierB3bShadow.olean`, `lean/buildlog.txt`
(untouched, uncommitted). A sister `lean/Mint23Scratch.lean` and
`mint25_numeric_check.py` appeared during the room (untouched, uncommitted).

## THE TWO MODELLING GAPS (from mint_22, :146-153 and :60b)

1. **UNBOUNDED `Int` weights.** `ThrGate` carries `w : Fin n → Int`
   (`FrontierB3bShadow.lean:62`), with NO bound. The paper's Thm 4.5 coverage
   route is a per-gate Erdős–Littlewood–Offord / Sperner bound
   `k·W_I·2^{n-k}/√(m0+1)`; its constant `W_I = ∑|w_j|` over the inside support
   is UNBOUNDED in the repo model. mint_22's `MissingLemma_Thm45AvgCoverage` was
   stated with NO weight hypothesis — strictly stronger than the paper's
   statement, and its numerical constant is unbound (mint_07
   `exists_large_weight_wsizeOf1`: a weighted-size-`S` gate may carry weight
   `2^{S-2}`, i.e. `W_I ~ n·2^{n^{5/2-ε}}` at paper size). So the paper's
   coverage bound could not be stated.
2. **`achoice` SPEC-ONLY typing.** The paper's `a(z,r)` reads ONLY the column
   spec `z` and cannot read the free coordinates inside the column. The repo's
   `achoice` in `MissingLemma_Thm52LowDegreeFamily` is typed
   `(Fin n → Bool) → Fin Rr → Fin Aa` and is applied to the assignment `x`.
   mint_22 introduced the spec-only typing inside
   `MissingLemma_Thm52LowDegreeFamilySpecOnly` (`(I) → Spec I → Fin Rr → Fin Aa`)
   but it was not a first-class named type.

## STAGE 62: MODELLING GAP 1 — BOUNDED-WEIGHT HYPOTHESIS (FIXED)

### 62a. The exact model change (new named field)

`BoundedWeightCircuit` (new def, reusing the in-repo
`BoundedWeight W0 g := ∀ j, (g.w j).natAbs ≤ W0`, `FrontierB3bMintA.lean:3786`):

```
def BoundedWeightCircuit {n h : Nat} (C : XorThrThr2 n h) (W : Nat) : Prop :=
  (∀ j, BoundedWeight W (C.left.hidden j)) ∧
    (∀ j, BoundedWeight W (C.right.hidden j))
```

Every hidden gate of BOTH XOR sides has weights bounded in absolute value by
`W(n)`. This is the named field the model was missing.

### 62b. The paper-faithful coverage statement (NOW EXPRESSIBLE, not proved)

```
def MissingLemma_Thm45AvgCoverageBounded (ε : ℝ) : Prop :=
  ∃ (part : ∀ {n h : Nat}, XorThrThr2 n h → Finset (Fin n))
    (errAvg : Nat → ℝ) (W : Nat → Nat),
    (∀ {n h : Nat} (C : XorThrThr2 n h), (part C).card = partKSeq ε n) ∧
    Tendsto errAvg atTop (nhds 0) ∧
    (∀ n, 0 ≤ errAvg n) ∧
    ∀ {n h : Nat} (C : XorThrThr2 n h), sizeOf C ≤ sizeBoundSeq ε n →
      BoundedWeightCircuit C (W n) →
      (∑ w : Spec (part C),
          (nonConstCount C (part C) (extendSpec w) : ℝ)) /
          (2 : ℝ) ^ (n - (part C).card) ≤
        (boundBSeq ε n : ℝ) * errAvg n
```

This is the paper's random-restriction average-coverage bound, carried UNDER the
bounded-weight hypothesis. Without the `W` field the constant `W_I` is unbound,
which is why the statement was inexpressible.

### 62c. The bounded-weight partition target + reductions (DISCHARGED)

```
def MissingLemma_Thm45PartitionSelectionBounded (ε : ℝ) : Prop :=
  ... (same as MissingLemma_Thm45PartitionSelection, plus BoundedWeightCircuit C (W n))
```

- `thm45_of_avgCoverageBounded (hε0) (hε1) : MissingLemma_Thm45AvgCoverageBounded ε
  → MissingLemma_Thm45PartitionSelectionBounded ε` — **DISCHARGED (REDUCTION)**:
  the Markov core `badSpecs_mul_le_sum_nonConstCount` with the `W` field passing
  straight through (mirrors mint_22's `thm45_of_avgCoverage`).
- `thm45AvgCoverageBounded_of_unbounded : MissingLemma_Thm45AvgCoverage ε →
  MissingLemma_Thm45AvgCoverageBounded ε` — **DISCHARGED**: mint_22's
  unbounded-weight statement implies the bounded one (drop the hypothesis); so the
  bounded form is the faithful, weaker, paper statement.

### 62d. Numeric check (`mint24_numeric_check.py`, temp, not committed)

- squared `errBadFiber` exponent at paper sequences =
  `(2·(5/2-ε) + 2·(ε/10)) − (2·(2-ε/2) + 1) = −4ε/5`, so the coverage fraction
  exponent is `−2ε/5 < 0` (ε=0.25/0.5/0.75 all verified): vanishes for
  `0<ε<1`.
- bounded-weight constant stays polynomial (`W0=O(1)`, ε=0.5, n=1000: coverage
  fraction ≈ 0.71 < 1).
- WITHOUT bounded weights `W_I` can be `~ n·2^{S-2}`, `S = n^{5/2-ε}` (ε=0.5,
  n=1000: `2^{999998}`), so the unbounded-coverage constant is NOT `O(poly)` and
  the mint_22 unbounded statement is NOT the paper's.

**VERDICT (gap 1): FIXED.** Exact new field `BoundedWeightCircuit`; exact new
statements `MissingLemma_Thm45AvgCoverageBounded` /
`MissingLemma_Thm45PartitionSelectionBounded`, now expressible; two reductions
kernel-discharged. No residual model change.

## STAGE 63: MODELLING GAP 2 — SPEC-ONLY CHOICE TYPING (FIXED)

### 63a. The exact model change (new named type)

```
abbrev SpecOnlyChoice (n Rr Aa : Nat) : Type :=
  (I : Finset (Fin n)) → Spec I → Fin Rr → Fin Aa
```

This is the paper's `a(z,r)`: it reads the partition `I`, the column spec
`w : Spec I`, and the list index `r`; the free coordinates inside `Column(I) z`
are NOT in scope. It is the typing mint_22 used inline; gap 2's fix makes it
first-class.

### 63b. Well-formedness witness (DISCHARGED)

`specOnlyChoice_val_lt (achoice : SpecOnlyChoice n Rr Aa) (I) (w) (r) :
(achoice I w r).val < Aa` — the spec-only choice lands in `Fin Aa`; the type is
inhabited by construction and its result index is in range. Kernel-checked.

### 63c. The spec-only engine (NOW WELL-FORMED, not proved)

`MissingLemma_AlmanWilliamsLowDegListSpecOnly (ε)` — the Alman-Williams 2015
low-degree `1hotSUM` list approximation, with the `achoice` binder written via
the named `SpecOnlyChoice`:

```
def MissingLemma_AlmanWilliamsLowDegListSpecOnly (ε : ℝ) : Prop :=
  ∃ errProb : Nat → ℝ, Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      ∃ (D Rr Aa : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Fin Aa → Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2))
        (achoice : SpecOnlyChoice n Rr Aa),
        ... (degree ≤ n^{1-ε/6}; whole-column match for ≥ 1-errProb of r) ...
```

`almanWilliamsSpecOnly_iff (ε) : MissingLemma_AlmanWilliamsLowDegList ε ↔
MissingLemma_AlmanWilliamsLowDegListSpecOnly ε` — **DISCHARGED** (`Iff.rfl`): the
`SpecOnlyChoice` abbrev unfolds to the paper's `(I) → Spec I → Fin Rr → Fin Aa`
binder, so the spec-only engine is DEFINITIONALLY the mint_22 engine; the
spec-only typing is now first-class and the statement is manifestly well-formed.

**VERDICT (gap 2): FIXED.** Exact new type `SpecOnlyChoice`; well-formedness
witness `specOnlyChoice_val_lt`; named spec-only engine
`MissingLemma_AlmanWilliamsLowDegListSpecOnly` definitionally equal to mint_22's
`MissingLemma_AlmanWilliamsLowDegList` (`almanWilliamsSpecOnly_iff`). No residual
model change.

## THE NOW-WELL-FORMED ENGINE STATEMENTS

Both engines are stated as well-formed `def … : Prop` (uninhabited; no instance
claimed). The reduce-loop is CAPPED here — they are NOT reduced further.

| Engine | Gap fixed | Statement | Status |
|---|---|---|---|
| Thm 5.2 engine | 2 (spec-only typing) | `MissingLemma_AlmanWilliamsLowDegListSpecOnly (ε)` (achoice : `SpecOnlyChoice n Rr Aa`) | WELL-FORMED (def typechecks); `↔` mint_22 engine by `Iff.rfl` |
| Thm 4.5 engine | 1 (bounded weights) | `MissingLemma_Thm45AvgCoverageBounded (ε)` (carries `BoundedWeightCircuit C (W n)`) | WELL-FORMED (def typechecks) |

The paper-strength targets they feed are also well-formed:
`MissingLemma_Thm52LowDegreeFamilySpecOnly (ε)` (mint_22) and
`MissingLemma_Thm45PartitionSelectionBounded (ε)` (this loop).

## PER-GAP VERDICT

| Gap | Verdict | Exact new definition | Receipt |
|---|---|---|---|
| 1. unbounded `Int` weights | **FIXED** | `BoundedWeightCircuit`; `MissingLemma_Thm45AvgCoverageBounded`; `MissingLemma_Thm45PartitionSelectionBounded`; `thm45_of_avgCoverageBounded`; `thm45AvgCoverageBounded_of_unbounded` | Lean commit 643ad8e9 + EXIT=0 + trio axioms + 0 sorryAx |
| 2. `achoice` spec-only typing | **FIXED** | `SpecOnlyChoice`; `specOnlyChoice_val_lt`; `MissingLemma_AlmanWilliamsLowDegListSpecOnly`; `almanWilliamsSpecOnly_iff` | Lean commit 643ad8e9 + EXIT=0 + trio axioms + 0 sorryAx |

No residual model change is left open. Neither engine is claimed proved.

## UPDATED TIER B OPEN-FIELD LIST (N2.B)

Previous (mint_22): 4 named (`MissingLemma_AlmanWilliamsLowDegList`,
`MissingLemma_Thm45AvgCoverage`, `dial_46`, plus the closed
`Thm52LowDegreeFamilySpec`).

- N2.B.1 Mint stages: D (unchanged).
- N2.B.2 `runtime_rel_scaled`: D (unchanged).
- N2.B.3 `hL`: CLOSED (unchanged).
- N2.B.4 Thm 5.2: the paper-strength residue is now stated via the first-class
  spec-only typing (`MissingLemma_AlmanWilliamsLowDegListSpecOnly`, gap 2 FIXED);
  the target `MissingLemma_Thm52LowDegreeFamilySpecOnly` is well-formed.
- N2.B.5 Thm 4.5: the coverage engine is now stated under the bounded-weight
  hypothesis (`MissingLemma_Thm45AvgCoverageBounded`, gap 1 FIXED); the target
  `MissingLemma_Thm45PartitionSelectionBounded` is well-formed and is
  Markov-reducible from the engine.
- N2.B.6 `dial_46` pipeline: O (unchanged, NOT landed).
- (N3.4 `haccUngated`, N4.2 unconditional synthesis: O, unchanged.)

N_before = 4 named (engines AlmanWilliamsLowDegList, Thm45AvgCoverage, plus
dial_46, plus the closed Thm52LowDegreeFamilySpec). N_after = 4 named, but the
TWO ENGINES are now MODELLED CORRECTLY: the Thm 5.2 engine carries the
first-class spec-only typing, and the Thm 4.5 engine carries the bounded-weight
hypothesis. The count is unchanged; the model is upgraded so that the
previously-inexpressible statements are well-formed. `dial_46` remains the only
term outside the paper's own theorems.

## DOPPLER FIELDS

- N_before (mint_22 after): 4 named.
- N_after: 4 named, model-corrected: (a) the Thm 4.5 coverage engine is now
  expressible only under `BoundedWeightCircuit` (gap 1 FIXED); (b) the Thm 5.2
  engine's `achoice` is now first-class spec-only (`SpecOnlyChoice`, gap 2
  FIXED).
- net shift: 4 to 4 named fields, but both modelling gaps mint_22 named in prose
  are now closed in the MODEL (named fields + reductions kernel-checked); the
  engines are stated as well-formed and the reduce-loop is capped.
- depth: text depth 2 (the paper's Lemma 5.1 / Thm 5.2 / Thm 4.5, re-read from
  mint_01/21/22 fragments).
- error_named: mint_22 named the two gaps but left the model unchanged; the
  coverage bound needs a bounded-weight hypothesis (the repo's own EO/Sperner
  machinery mint_07/mint_08 is exactly the bounded instance), and the spec-only
  typing needed a first-class named type.

## COMMITS

- This record's Lean commit: `643ad8e9` (`lean/FrontierB3bMint.lean`, Stage 62/63
  + two named-field defs + two reductions + named spec-only engine +
  `#print axioms` lines). Explicit pathspec only; scratch
  (`lean/ScratchMint24.lean`) deleted before commit; no root oleans created (main
  olean written direct to `.lake/build/lib/lean`); sister untracked
  `lean/FrontierB3bShadow.olean` / `lean/buildlog.txt` / `lean/Mint23Scratch.lean`
  / `mint25_numeric_check.py` untouched and uncommitted.
- This record commit: `papers/loop_frontierb3b_mint_24.md`.
- Addendum commit / same record commit: `papers/pathmap_verdict_strict.md`
  (N2.B.4-B.5 model upgrade).

## BUILD RECEIPT

- Chain: A/B oleans unchanged (A/B sources untouched since mint_19; their
  `.lake/build/lib/lean` oleans reused); main rebuilt via the serialized slot
  (wrapper, owner mint-24): `lake env lean -o
  .lake/build/lib/lean/FrontierB3bMint.olean -R . FrontierB3bMint.lean` →
  `MAIN_EXIT=0`.
- Axioms: `#print axioms` for `thm45_of_avgCoverageBounded`,
  `thm45AvgCoverageBounded_of_unbounded`, `specOnlyChoice_val_lt`,
  `almanWilliamsSpecOnly_iff` all print
  `[propext, Classical.choice, Quot.sound]`; grep for `sorryAx` over the full
  build output is empty (0 sorryAx, 0 errors).
- Pre-splice verification: the same declarations built clean in a scratch file
  (`ScratchMint24.lean`, EXIT=0, trio, 0 sorryAx) before the splice.
- Numeric: `mint24_numeric_check.py` (temp, not committed).
- No P=NP / P!=NP claim.
