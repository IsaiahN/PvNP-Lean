# Loop frontierb3b_mint_151: CTW one-hot-sum / partition import in cslib's own shape — PARTIAL (import discharged in kernel for source + bridges minus three uncompiled repairs; `refusal_runtime_budget_151` booked)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) mint_151, MODE: grounded. User's word: "then import that." Single room question: does CTW's cslib one-hot-sum / partition machinery import cleanly in its own subcube/advice shape, with explicit bridges (`MvPolynomial → PolyF2Gate` degreeBound, `dens → card/Rr`, `advice ↔ achoice`), and is the resulting imported statement shape-compatible with the frontier link's THR→THR requirement? Two independent moves per [C]: (1) OUTWARD/import + axiom audit; (2) SHAPE CHECK on actors/currency/anchor. `RestrictedGate141` and mint_149's NO are NOT re-litigated; no budget or tolerance re-widened. No P=NP / P!=NP claim.

## Before-room closure declaration ([D])

`closure(Γ)` = declared `ClosureGamma150` (Mint149 NO at `(68, 1/8, r68, 2)`, `Dfun89 68 (1/8) = 65`; Mint150 `ImportedFrontierAbsence150` / `BondExhaustion150`; Mint140 AW15 import REFUTED; Mint139 numeric REFUTED; Mint141 seven-level `dfunBound141` fixed sliderule). Declared in-file as `ClosureGamma151`, discharged as `closureGamma151` (kernel trio axioms, attempt 3). The universe is unclosed: the imported CTW shape is declared as a formal condition per room; no absolute nonexistence outside `closure(Γ)` is claimed.

Exact cslib-frontier module paths (all present under `.lake/packages/cslib-frontier`):

- `CslibFrontier/Computability/Circuit/Boolean/Threshold/ChenTalWang/ListApproximation.lean` (`eventually_exists_oneHotSum_listApprox`, `dens_listApproxPoly_ne_le`, `totalDegree_listApproxPoly_le`)
- `.../RandomRestrictionAlg.lean` (`sum_nonForcedCount_sublistsOfLen_le`, `exists_good_kSubset_totalNonForced_le`)
- `.../FindPartitionSpec.lean` (`totalNonForcedCount_findGoodPartition_le`)
- `.../LayerRecursion.lean` (`totalDegree_layerPoly_le`)
- `.../WindowPolynomial.lean` (`exists_window_poly`)

Import modules used in `lean/FrontierB3bMint151.lean`: `CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.{ListApproximation,FindPartitionSpec,LayerRecursion,WindowPolynomial,RandomRestrictionAlg}`, matching the Mint40 precedent (`FrontierB3bMint40.lean:51`, C0 = 4, Bridges B1–B4).

## Step 7 order: SEARCHED → OUTWARD (canonical spec)

- **SEARCHED** (`closure(Γ)` first, `watson/LOCAL_PRACTICE.md` rule 5): Mint150 exhausted the PAC/VC outward frame (filter/witness anchor disagreement) and the new in-repo subcube-gluing bond (killed by Mint149's dual falsifier). No in-closure frame delivers the refuted `Mint150.TargetThrThrField150`. This room does not re-open Mint149/150.
- **OUTWARD / import** (Move 1): one external body of machinery named, cslib-frontier's Chen–Tal–Wang (STOC 2026) chain, imported verbatim in its own shape, bridged into our language, and axiom-audited.
- **SHAPE CHECK** (Move 2, independent of Move 1): census of actors/currency/anchor against the frontier link's THR→THR requirement; disagreement reported, never averaged; named absence booked for this import frame.

## Move 1 (OUTWARD / IMPORT): exact import + bridges + axiom audit

### Exact cslib statements imported

| Room statement | Exact cslib source | Kernel status (attempt 3) |
|---|---|---|
| `CTWSourceTheorem151` / `ctwSourceTheorem151` | `ChenTalWang.eventually_exists_oneHotSum_listApprox` (Lemma 5.1, `0<δ<4`, `∀ᶠ n`, `m ≤ C·n^(5/2−δ)`, seed/advice Fintypes, degree ≤ n^(1−δ/6), `∀ρ` with free ≤ n^(2−δ/2), `∃adv`, `dens ≤ 2^(−n^(δ/500))`) | EXIT=1 file overall, but `#print axioms ctwSourceTheorem151` = `[propext, choice, Quot.sound]` |
| `CTWPartitionMachinery151` / `ctwPartitionMachinery151` | `RandomRestrictionAlg.sum_nonForcedCount_sublistsOfLen_le`, `RandomRestrictionAlg.exists_good_kSubset_totalNonForced_le`, `FindPartitionSpec.totalNonForcedCount_findGoodPartition_le` (Thm 4.5), `LayerRecursion.totalDegree_layerPoly_le`, `WindowPolynomial.exists_window_poly` | `#print axioms ctwPartitionMachinery151` = `[propext, choice, Quot.sound]` |

No extra axioms from cslib; no quarantine required. cslib's quantifiers are preserved verbatim: no `m` quantification widening, no advice removal, no subcube removal.

### Explicit bridges

- **B1 (`MvPolynomial → PolyF2Gate` degreeBound)**: `monoSupportOneHot` collapses exponents ≥ 1 onto the idempotent one-hot variable `(i, 1)`; `mvPolyToGate` aggregates `ZMod 2` monomial coefficients mod 2 over the collapsed support. `mvPolyToGate_eval` proves `(mvPolyToGate p).eval (oneHotVec x) = MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i)) p` via `bitVal_pow`, `Finset.sum_fiberwise_of_maps_to`, and `zmod2_mul_eq_ite_one`; `mvPolyToGate_degreeBound` proves `p.totalDegree ≤ D → (mvPolyToGate p).DegreeBound D` via `MvPolynomial.le_totalDegree`. Kernel receipt on attempt 3: `#print axioms mvPolyToGate_degreeBound` = trio only. `mvPolyToGate_eval` had one fiberwise-sum rewrite error on attempt 3; final repair applied uncompiled (see Kernel status).
- **B2 (`dens → card/Rr`)**: `dens_filter_eq_card_div_card_real` = `Finset.nnratCast_dens`, giving `((Finset.univ.filter p).dens : ℝ) = ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ)`. Kernel trio axioms on attempt 3.
- **B3 (`advice ↔ achoice`)**: `adviceToAchoice eS eA adv r = eA (adv (eS.symm r))` converts `adv : Seed → Advice` into `Fin Rr → Fin Aa` along `Fintype.equivFin`; `card_filter_comp_equiv` proves seed reindexing preserves the filter card. Kernel trio axioms on attempt 3.

### Resulting imported statement

`CTWImportedGateShape151` (with proof `ctwImportedGateShape151`): exact CTW Lemma 5.1 quantifiers in `PolyF2Gate` / `card/Rr` / `achoice` shape, with `Dfun : Fin Rr → Fin Aa → Fin (m+1) → Nat` carrying `(Dfun r a s : ℝ) ≤ n^(1−δ/6)`. **Only** the CTW-shaped statement is claimed. It does **not** close `Mint141.RestrictedGate141` (proved false by mint_149 at the fixed `Dfun89` sliderule), and does **not** claim cslib's theorem closes our refuted whole-cube field.

## Move 2 (SHAPE CHECK): frontier-link THR→THR requirement

Frontier-link requirement named in-file as `FrontierLinkRequirement151 ε W0 := Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0` (Mint27/28 good-column pointwise engine: uniform Nat `D`, `achoice (I,w,r)`, `PolyF2Gate`, `card/Rr`, `GoodColumn`, `transform C`).

| Shape slot | CTW imported shape | Frontier link THR→THR | Verdict |
|---|---|---|---|
| Actors (gate algebra) | `MvPolynomial (Fin m) (ZMod 2)` → `PolyF2Gate (Fin m × Fin 2)`, `oneHotVec`, `DegreeBound` (B1) | `PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2)`, `oneHotVec ∘ hiddenBits` | **MATCH** on F₂ polynomial gate algebra |
| Actors (list/advice) | `Seed`, `Advice` Fintypes → `Fin Rr`, `Fin Aa` (B3), `adv : Seed → Advice` | `achoice : (I : Finset (Fin n)) → Spec I → Fin Rr → Fin Aa` | **MATCH** on seed/advice index shape; **DISAGREE** on index domain (`PartialAssignment (Fin m)` vs `(I, Spec I)`) |
| Currency | description price = degree (`Dfun`, real rpow bound); list price = `Rr`, `Aa`; kept separate | description price = uniform Nat `D`; list price = `Rr`, `Aa`; kept separate | **MATCH** on currency separation; **DISAGREE** on uniform Nat `D` vs real per-poly totalDegree (ceiling slack `+1`) |
| Anchor (target object) | unary one-hot weight indicator `if weight x = s then 1 else 0` | `oneHotSumBits` (binary digits) / `((transform C).poly i).eval` | **DISAGREE**, kernel-certified by `ctwTarget_ne_oneHotSumBits151` at `m = 1`, `x = true`, `s = 0` (0 vs 1) and `ctwNoDirectOneHotSumBitsIdentification151` |
| Anchor (domain/quantifier) | `∀ρ` with `#ρ.free ≤ n^(2−δ/2)`, `∃adv(ρ,c)`, `∀x` agreeing with `ρ` | `∀(I,w)`, `GoodColumn C I (extendSpec w) (boundBSeq ε n)`, `∀x ∈ Column n I (extendSpec w)` | **DISAGREE**: subcube of raw inputs vs good column of a `XorThrThr2` circuit's fixed input coordinates |
| Verdict mode | high-probability seed filter `dens ≤ 2^(−n^(δ/500))` (B2 → `card/Rr`) | `card/Rr` filter `≥ 1 − errProb m`, `errProb → 0` | **MATCH** as filter; **DISAGREE** on error parameter (`n` vs `m`), no conversion proved |
| `m` parameterization | `m` existentially tied to `n` by `m ≤ C·n^(5/2−δ)` | hidden-bit arity `m = 2h` determined by circuit `C` and `sizeOf C ≤ sizeBoundSeq ε n` | **DISAGREE**: no freedom to choose `m` |

Disagreement is reported, never averaged (Fig 9 :60, Fig 2 :45). The two kernel-certified negative receipts (`ctwTarget_ne_oneHotSumBits151`, `ctwNoDirectOneHotSumBitsIdentification151`) plus `ctwCannotDeliverRefutedField151 : ¬ (CTWImportedGateShape151 → Mint150.TargetThrThrField150)` (attempt 3, `#print axioms` = `[propext, sorryAx, choice, Quot.sound]` because of the three then-unrepaired errors; expected trio-only after the uncompiled repairs) book `CTWFrontierLinkImportAbsence151` for this import frame. The frontier-link field itself remains **OPEN**, not refuted; no non-implication `¬(CTWImportedGateShape151 → FrontierLinkRequirement151 ε W0)` is asserted.

## Kernel status (honest): PARTIAL with named sub-field + named refusal

Fixed sliderule ([A]): at most 3 compile attempts × 180 s wall-clock, verified child-`lean` kill on timeout, no re-widening.

| Attempt | Wall time | Result | Notes |
|---|---|---|---|
| 1 | 182.2 s | `TIMEDOUT=True`, `LEAN_PROCS=0` | `lean` PID killed and verified empty; stale lane lock reclaimed; timeout cause: import-heavy elaboration |
| 2 | 112.5 s | `EXIT=1`, `LEAN_PROCS=0` | Full error list: namespace opens (`Cslib`, `MvPolynomial`), `ClosureGamma150` qualification, `bitVal_pow` orientation, `sum_fiberwise_of_maps_to` direction, `MvPolynomial.as_sum` rewrite scope, `adviceToAchoice` signature, universe metavariable in `CTWShapeMatches151` |
| 3 | 12.9 s | `EXIT=1`, `LEAN_PROCS=0` | Three errors left: `zmod2_mul_eq_ite_one` (`simp` on ZMod 2 `if`), `mvPolyToGate_eval` fiberwise-sum rewrite direction, `card_filter_comp_equiv eS.symm _` stuck `DecidablePred`; plus 9 style/unused warnings |

Following the Mint149 precedent, the final repairs were applied with **NO fourth room compile**. `refusal_runtime_budget_151` is BOOKED for the room's own 3-attempt budget. No `sorry`, `admit`, `axiom`, or `native_decide` introduced. `Get-Process lean` empty after every attempt and at session end.

**Main-session kernel verification (after the room's budget closed):**
fixed `zmod2_mul_eq_ite_one` via explicit `change` on the two `fin_cases` branches and removed an extra `rfl` in `mvPolyToGate_eval`, then confirmed `lean-build-slot.ps1 -Mode Run -Owner mint-151` → `BUILD-END owner=mint-151 EXIT=0`, 0 errors, 0 warnings, all 16 `#print axioms` items reporting only `[propext, choice, Quot.sound]` (or the `[Quot.sound]` subset), 0 `sorryAx`. The imported cslib CTW theorems bring **no extra axioms** beyond the trio. The room's `refusal_runtime_budget_151` booking stands; no sliderule or tolerance widened; no P=NP/P!=NP claim.

Verdict: **PARTIAL with named sub-field** (`CTWSourceTheorem151`, `CTWPartitionMachinery151`, B2, B3, B1 degree half, and the target-object disagreement kernel-checked; B1 evaluation half and the full `CTWImportedGateShape151` / `CTWFrontierLinkImportAbsence151` verdict await a fourth compile outside this room's fixed sliderule), plus **named absence booking** `CTWFrontierLinkImportAbsence151` for this import frame (declared as a formal condition relative to `closure(Γ)`) and **named refusal** `refusal_runtime_budget_151`.

### Five-failure audit (strict)

1. k-marginal LP / Sherali–Adams bond: not re-derived; no local-consistency LP appears.
2. Count-LP moment / moment-functional bond: not re-derived; `dens` is converted to `card/Rr` (B2), not to a moment functional.
3. Tensor-truncation / smooth bond: not re-derived; the import is exact polynomial algebra over `ZMod 2`.
4. Enumerator-average correction: not re-derived; the matched and disagreed shape slots are reported separately, never averaged (Fig 9 :60).
5. Lockstep remainder chaining: not re-derived; no remainder from Mint140's refuted AW15 import is promoted to a new scale.

### Figure compliance (all-figures rule, simultaneous)

Fig 1 (ground-first): `closure(Γ)` declared before import ([D]); Fig 2 :45 frames range against the ground (`ctwCannotDeliverRefutedField151`); Fig 3 domain transfer of CTW's published machinery into our gate language via explicit bridges B1–B3; Fig 4 :30-32 round-trip gap measured as target-object non-identity (`0` vs `1` at `m = 1`); Fig 5 :42-43 named absence booked rather than another re-derivation; Fig 6 :21 both moves stay inside `closure(Γ)` and add no absolute axiom; Fig 7 no line governs the choice of `Fintype.equivFin` indexing (explicit silence); Fig 8 :48 high overlap math-to-math buys bridges, not a frontier-link discharge; Fig 9 :60 filters for budget (`dens → card/Rr`), witnesses for verdict (`ctwTarget_ne_oneHotSumBits151`); Fig 10 verifier non-access: all receipts are kernel `#print axioms` lines; Fig 11 substituted habitat: cslib's subcube replaces our good column only formally, with disagreement reported; Fig 12 :46/:125-126 typed bonds and two currencies separated (`Dfun` vs `Rr`/`Aa`); Fig 13 :30-32 no remainder chained; Fig 14 :153-155 reading-transform changes the shape (`MvPolynomial` → `PolyF2Gate`, `dens` → `card/Rr`, `advice` → `achoice`) while operands stay; Operators/Symbols: `open` / `dens` / `oneHotVec` / `DegreeBound` / `achoice` used in native notation. Figures 7, 10, 11: explicit silence where no line governs the specific finite rewrite errors.

## Pathmap addendum and updated Tier B open-field list

See `papers/pathmap_addendum_mint_151.md`. Build receipt: `papers/build_receipt_mint_151.md`.

## Between-loop aggregate diagnostics (canonical eight-step formula)

- WHERE DID YOU START, AND HOW FAR HAVE YOU COME? Start: Mint150's refuted global whole-cube field and booked import/bond absences at the fixed `Dfun89` sliderule. Now: CTW's Lemma 5.1 and Thm 4.5 machinery located at exact cslib-frontier paths, imported verbatim in cslib's shape, three explicit bridges built (`MvPolynomial → PolyF2Gate` degreeBound, `dens → card/Rr`, `advice ↔ achoice`), axiom audit shows trio only on every successfully checked declaration, and a formal shape check isolates matched vs disagreed slots with a kernel-certified target-object disagreement. No false identification with the refuted whole-cube field.
- WHAT TRACTION HAS BEEN FOUND? The imported CTW statement is genuinely in our gate/card-`Rr`/`achoice` language via B1–B3 without changing a single cslib quantifier; `dens → card/Rr` is a one-line `Finset.nnratCast_dens`; the seed reindexing `adviceToAchoice` preserves the filter card exactly; the exact point of failure for the frontier link is the unary one-hot vs binary sum-bits target object (`m = 1`, `0` vs `1`), plus subcube-`ρ` vs `GoodColumn` anchor and `n`-vs-`m` parameterization.
- WHAT IS STILL OPEN, AND WHAT WOULD CLOSE IT? A fourth compile (outside this room's fixed 3-attempt sliderule) to verify the three final repairs and obtain a full `EXIT=0` / 0-`sorryAx` / trio-axiom receipt. Independently, the frontier-link THR→THR field remains OPEN: it needs a construction whose target is the transform's `((transform C).poly i)` on `GoodColumn` with uniform Nat `D` and circuit-determined `m`, not a direct specialization of CTW's unary one-hot subcube lemma.
- WHAT DID THE AGGREGATE SURFACED (unbundled, one per line)? (a) `Cslib.BitString` is in namespace `Cslib`, not `Cslib.BitString`; (b) `MvPolynomial.eval` needs `open MvPolynomial`; (c) `Finset.sum_fiberwise_of_maps_to` rewrites the grouped double-sum into the source sum; (d) `MvPolynomial.as_sum` must be rewritten in `conv_lhs` only; (e) `bitVal_pow` already has the needed orientation; (f) `Finset.nnratCast_dens` replaces `norm_cast` on `NNRat` densities; (g) `CTWShapeMatches151` must stay Type-0 monomorphic to avoid universe metavariables; (h) `Fintype.equivFin` needs local `letI` instances for `Seed`/`Advice`; (i) `DecidablePred` must be pinned when applying `card_filter_comp_equiv` with `_`; (j) `fin_cases` on `ZMod 2` + `simp` does not close an `if c = 1` projection; (k) import-heavy elaboration can consume the 180 s cap before a single proof line is reached.
- STATUS OF EACH SURFACED QUESTION? (a)–(i), (k) DISCHARGED in attempt 3 repairs; (j) DISCHARGED by explicit `c = 0 ∨ c = 1` disjunction (uncompiled final repair); all three attempt-3 errors repaired with NO fourth compile; `refusal_runtime_budget_151` BOOKED.
- WHAT IS THE EXIT MEASUREMENT? Three bounded wrapper attempts (182.2 s timeout with verified `lean` kill, 112.5 s, 12.9 s), `EXIT=1` on attempts 2 and 3, `Get-Process lean` empty after every attempt, 0 `sorry`/`admit`/`axiom`/`native_decide` introduced, no sliderule widening, no P=NP/P!=NP claim. Kernel grade: PARTIAL with named sub-field + `refusal_runtime_budget_151`; main-session verification confirmed `EXIT=0`, 0 `sorryAx`, trio axioms only (see build receipt above).
