# ROOM 105 — SUBSTITUTE hAbs CENSUS: TIGHTENING THE 377 INHABITED ROWS

```
DECIDES: rank the 377 UNCONDITIONALLY-INHABITED rows by distance to ExactCalibratedWitness103, tighten the top 10 field-natively, and test whether any becomes a paid substitute or a refuted tightening (distance 1 = 1 row, distance 5 = 376 rows; 10/10 kernel-checked TIGHTENING-REDUCES to SharpPSubsetFP40 and ∃ k', ExactCertShape k', 0 inhabited, 0 crossings; ExactCalibratedWitness103 itself is UNPAID, neither proved nor unconditionally refuted in closure(Γ105))
HOURS: ~600 s reading/ranking + 1 serialized compile attempt x 180 s, held apart from what the tightened definitions tell us (Fig 12 :126-130; only 1 Lean build, EXIT=0, 37 #print axioms lines all within [propext, Classical.choice, Quot.sound])
PRIOR CASE: papers/inhabited_bypass_pattern_103.md / .json (377 rows, BM1 1 / BM2 2 / BM3 6 / BM4 27 / BM5 138 / BM6 1 / BM7 202, manufactured ExactCalibratedWitness103 NOT proved), papers/kernel_sweep_101_summary.json (475 swept, 377 inhabited, 1 hAbs-touched), lean/FrontierKernelSweep101_b01_repaired.lean:548-571 (SparseIncoherentRecovery101 + _empty_inhabited + _no_uniform_lift), lean/FrontierKernelSweep101_b10.lean:74/:83/:96/:283
ANALOGUE: a ledger whose own-currency row count is exact inside its own column cannot be re-denominated into #SAT by adding a column header — the added calibration bond either kills the old witness or puts the new statement on the exact-count face (Fig 4 :19-20; Fig 12 :46)
LIMIT: at 10^6 games / one year of lifetime the cost is fixed per row (5 named bonds checked once, 10 tightened definitions compiled once, fixed [A] tolerance, named refusal); the denominator is the 377 kernel-swept rows of kernel_sweep_101_summary.json, source = papers/inhabited_bypass_pattern_103.json, not "all possible field-native statements"
```

## 0. Verbatim between-room questions [A]-[D]

[A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
[B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
[C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
[D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

Source: `papers/kernel_sweep_101_b08_b09_b10.json` → `verbatim_between_room_questions` (identical to the four governing questions of room 103).

## 1. Snapshot, closure, non-receipt statement

- **Explicit non-receipt statement:** **this room is a KERNEL-CHECKED REDUCTION / REFUSAL ROOM, NOT a crossing receipt.** No theorem here inhabits `hAbs`, `hPP`, `ExactCertShape k`, `HalfCertShape k`, `ExactEqualityFromCode56` or `thresholdComparisonEQ49`; `CROSSES = 0`, 1 `EXIT=0` receipt, `0 sorryAx`, 1 in-repo import (`FrontierKernelSweep101_b10`), 0 edits to existing files, 0 git commands, no `REMAINING_TASKS.md` touch. Every `_refuted_by_hAbs` theorem is a *conditional* refutation taking `hAbs : ValiantReceiptAbsence36` as an argument (exactly as `countMap101_refuted_by_hAbs`, `lean/FrontierKernelSweep101_b10.lean:96`); `hAbs` is never inhabited and never used as a hypothesis of a proved bridge. No unconditional `P = NP`, `P ≠ NP`, `#3SAT ∈ FP` or `#3SAT ∉ FP` claim.
- **Closure condition ([D]):** `ClosureGamma105 := FrontierKernelSweep101_10.ClosureGamma10110` (`lean/FrontierSubstituteHAbs105.lean:67`, imported from `lean/FrontierKernelSweep101_b10.lean:46` = `FrontierTierC49.ClosureGamma49`), witnessed by `closureGamma105` (`:71`). Every count, ranking and refusal is formal on `closure(Γ105)` = the closed ledger of 377 `UNCONDITIONALLY-INHABITED` rows in `papers/kernel_sweep_101_summary.json` + their ten witness files + the named C1..C48 / Theorem 58.2 anchors; the universe outside is unclosed and a compound of ∞.
- **Inputs:** `papers/inhabited_bypass_pattern_103.md` / `.json` (377 entries with exact `witness_theorem`, `file_line`, `def_line`, `witness_term`), `papers/kernel_sweep_101_summary.json`, the five batch JSONs, and `lean/FrontierKernelSweep101_b{01_repaired,02,03_repaired,04,05,06_repaired,07,08,09,10}.lean`.

## 2. Distance metric and full 377 ranking

Target = `ExactCalibratedWitness103` (`papers/inhabited_bypass_pattern_103.md` §5): slots `[I : Type]`, `[encI : I ↪ List Bool]`, `[S : Set (CNF ℕ)] := Set.univ`, `[k : ℕ]`, `[enc : CNF ℕ → I]`, `[val : I → ℕ]`; bonds `ComputableInPolyDeg k enc encCNF encI` (C14) ∧ `ComputableInPolyDeg k val encI encNat` ∧ `∀ C, val (enc C) = SharpSAT C` on `Set.univ` (C1 SignExact at granularity 1, C3 MultiplicityFaithful); falsifiers `unboundedSharpSAT101` (`b10:74`), `exists_cnfOfCount49` (`lean/FrontierTierC49.lean:117`), `countMap101_refuted_by_hAbs` (`b01_repaired:97`, `b10:96`).

Five named missing bonds, each weight 1 (fixed in advance [A], never re-widened):

| bond | exact condition | what a missing bond looks like in the 377 |
|---|---|---|
| `B_S` | `S = Set.univ` on `CNF ℕ` (C4 UniformCircuitDomain) | restricted domain `S ≠ Set.univ` (`BM1`: `S = ∅`), or no `S : Set (CNF ℕ)` at all (the other 376: own-currency input type) |
| `B_k` | fixed cost degree `k : ℕ` paid on both legs (C2) | no `k`, no `[bits]`/`[actions]` cost index |
| `B_C14` | `enc : CNF ℕ → I` + `ComputableInPolyDeg k enc encCNF encI` (C14 CodeLevelNonBlackBox) | no CNF transform; declared idealized input instead |
| `B_val` | `val : I → ℕ` + `ComputableInPolyDeg k val encI encNat` with `encI : I ↪ List Bool` | no priced evaluation leg on an injective carrier encoding |
| `B_cal` | `∀ C, val (enc C) = SharpSAT C` on `Set.univ` (C1 granularity 1 + C3 MultiplicityFaithful) | own-currency record length (`fun L => L.length`), presence-only (`fun E => E.all id`), rational closed form (`ℚ` arithmetic), order-only (`decide`), or diagonal rule instead |

**Distance histogram over all 377 (primary count of missing named bonds):**

| distance | missing bonds | count | bypass classes |
|---:|---|---:|---|
| **1** | `B_S` only | **1** | `BM1` (`SparseIncoherentRecovery101`, `b01_repaired:548`/`:554`) |
| **5** | `B_S, B_k, B_C14, B_val, B_cal` | **376** | `BM5` 138, `BM7` 202, `BM4` 27, `BM3` 6, `BM2` 2, `BM6` 1 |

No row is at distance 0: `ExactCalibratedWitness103` has **0 inhabitants in the 377**. The 376 distance-5 rows are ordered lexicographically by three named shape-affinity tie-breaks (secondary only, never counted as bonds): (t1) ℕ-valued additive count witness (`fun L => L.length` / `fun E => E.length`) before identity or non-counting witnesses; (t2) finite-list carrier `I` before `ℚ`/tuple/`ℕ` carriers; (t3) batch-JSON `constraint_signature` overlap with `{C1,C2,C3,C4,C14,C58}`, then first-occurrence `file:line` lineage (Fig 14 :58). Under (t1)+(t2)+(t3), ranks 2–10 are all `BM5` own-currency record-length rows, i.e. **one evidence pool of field-native template instantiations**, not nine independent hardness witnesses (Fig 2 :40; five named failures (v)).

Distinct-class controls (not in top 10 by distance, all distance 5 or 6): `Atmology101_inhabited` (`b08:297`, BM7 `fun p => p.1 - p.2`, rational closed form, extra ℚ-codomain penalty), `Artillery101_inhabited` (`b08:264`, BM4 `fun E => E.all id`, presence-only Bool codomain, C3 violation), `Neuroethology101_inhabited` (`b09:577`, BM3 `fun p => decide (p.1 ≤ p.2)`, order-only, half-threshold `HalfCertShape k` face instead of `ExactCertShape k`), `RankStratificationGuard101_inhabited` (`b01_repaired:492`, BM6), `DiagonalPredicateRefusal101_inhabited` (`b01_repaired:395`, BM2). Their exact failing terms are recorded in `papers/inhabited_bypass_pattern_103.json` and require no new Lean file.

## 3. Top 10 closest candidates

| rank | dist | witness theorem | exact witness `file:line` | def `file:line` | missing bonds | witness term | tightened def (`lean/FrontierSubstituteHAbs105.lean`) | verdict | failing term |
|---:|---:|---|---|---|---|---|---|---|---|
| 1 | 1 | `SparseIncoherentRecovery101_empty_inhabited` | `lean/FrontierKernelSweep101_b01_repaired.lean:554` | `:548` | `B_S` (`S = ∅` → `Set.univ`) | `fun _ => [], fun _ => 0` at `S = ∅`, `constNatPoly101 encCNF 0`, `constNatPoly101 (encList encRat101) 0`, `k = max k1 k2` | `SparseIncoherentRecoveryTight105` `:151` | **TIGHTENING-REDUCES** | `SparseIncoherentRecovery101_no_uniform_lift` (`b01_repaired:563`), `empty_domain_not_univ105` `:112`, `countMap101_refuted_by_hAbs` |
| 2 | 5 | `Geometrical_optics101_inhabited` | `lean/FrontierKernelSweep101_b09.lean:428` | `:425` | `B_S, B_k, B_C14, B_val, B_cal` | `fun L => L.length` | `Geometrical_opticsTight105` `:193` | **TIGHTENING-REDUCES** | `ownCurrencyLength101_failing_term` `:127` + `unboundedSharpSAT101` (`b10:74`) |
| 3 | 5 | `LexicalSenseTaxonomy101_inhabited` | `lean/FrontierKernelSweep101_b01_repaired.lean:592` | `:589` | `B_S, B_k, B_C14, B_val, B_cal` | `fun L => L.length` | `LexicalSenseTaxonomyTight105` `:221` | **TIGHTENING-REDUCES** | same |
| 4 | 5 | `HaplotypeLineageSample101_inhabited` | `lean/FrontierKernelSweep101_b01_repaired.lean:620` | `:617` | `B_S, B_k, B_C14, B_val, B_cal` | `fun L => L.length` | `HaplotypeLineageSampleTight105` `:249` | **TIGHTENING-REDUCES** | same |
| 5 | 5 | `MentoringRelationGraph101_inhabited` | `lean/FrontierKernelSweep101_b01_repaired.lean:685` | `:682` | `B_S, B_k, B_C14, B_val, B_cal` | `fun E => E.length` (`List (ℕ × ℕ)`) | `MentoringRelationGraphTight105` `:277` | **TIGHTENING-REDUCES** | same |
| 6 | 5 | `CulturalNarrativeIndex101_inhabited` | `lean/FrontierKernelSweep101_b01_repaired.lean:872` | `:869` | `B_S, B_k, B_C14, B_val, B_cal` | `fun L => L.length` | `CulturalNarrativeIndexTight105` `:306` | **TIGHTENING-REDUCES** | same |
| 7 | 5 | `FunctionalDesignChecklist101_inhabited` | `lean/FrontierKernelSweep101_b01_repaired.lean:900` | `:897` | `B_S, B_k, B_C14, B_val, B_cal` | `fun L => L.length` (`List Bool`) | `FunctionalDesignChecklistTight105` `:334` | **TIGHTENING-REDUCES** | same |
| 8 | 5 | `DisciplinaryGenealogyRecord101_inhabited` | `lean/FrontierKernelSweep101_b01_repaired.lean:942` | `:939` | `B_S, B_k, B_C14, B_val, B_cal` | `fun L => L.length` | `DisciplinaryGenealogyRecordTight105` `:362` | **TIGHTENING-REDUCES** | same |
| 9 | 5 | `CriticalDefinitionRecord101_inhabited` | `lean/FrontierKernelSweep101_b01_repaired.lean:954` | `:951` | `B_S, B_k, B_C14, B_val, B_cal` | `fun L => L.length` | `CriticalDefinitionRecordTight105` `:390` | **TIGHTENING-REDUCES** | same |
| 10 | 5 | `SeaPowerThesisIndex101_inhabited` | `lean/FrontierKernelSweep101_b02.lean:265` | `:262` | `B_S, B_k, B_C14, B_val, B_cal` | `fun L => L.length` | `SeaPowerThesisIndexTight105` `:418` | **TIGHTENING-REDUCES** | same |

**Verdict distribution:** 10 `TIGHTENING-REDUCES`, 0 `TIGHTENING-REFUTED` (kernel-checked unconditional `¬ tightened k` is not claimed; see §4.2), 0 `NEW-SUBSTITUTE-CANDIDATE` (all 10 tightened statements reduce to the already-named atom `SharpPSubsetFP40` / `∃ k', ExactCertShape k'`; none occupies a new strict-middle effect shape). No tolerance turn, no re-widening [A].

## 4. Tightened field-native definitions, proofs and falsifier checks

### 4.1 Rank 1 — the one-bond tightening

`SparseIncoherentRecovery101` (`b01_repaired:548`) already has the carrier `List ℚ`, `encI := encList encRat101`, fixed degree `k`, C14 transform `rep : CNF ℕ → List ℚ`, priced `rep`/`inv` legs and exact calibration `∀ C ∈ S, inv (rep C) = SharpSAT C`. Adding only `B_S` (`S = Set.univ` in place of `S = ∅`) gives (`lean/FrontierSubstituteHAbs105.lean:151`):

```lean
def SparseIncoherentRecoveryTight105 (k : ℕ) : Prop :=
  ∃ (rep : CNF ℕ → List ℚ) (inv : List ℚ → ℕ),
    ComputableInPolyDeg k rep encCNF (encList encRat101) ∧
    ComputableInPolyDeg k inv (encList encRat101) encNat ∧
    ∀ C : CNF ℕ, inv (rep C) = SharpSAT C
```

Kernel-checked:
- `SparseIncoherentRecoveryTight105_imp_sharpPSubsetFP40` (`:157`) via `countMap101_imp_sharpPSubsetFP40 (encList encRat101)` (`b10:83`);
- `SparseIncoherentRecoveryTight105_exists_exactCertShape` (`:162`) via `exactCertShape_iff_sharpPSubsetFP40.mpr` (`lean/FrontierTierC46.lean:232`);
- `SparseIncoherentRecoveryTight105_refuted_by_hAbs` (`:167`) via `countMap101_refuted_by_hAbs` (`b10:96`);
- `SparseIncoherentRecoveryTight105_iff_exactCalibratedWitness105` (`:175`): **the rank-1 tightened statement is literally `ExactCalibratedWitness105 (List ℚ) (encList encRat101) Set.univ k`** — i.e. the manufactured substitute itself at the field's own carrier, still unpaid;
- `empty_domain_not_univ105` (`:112`) proves `(∅ : Set (CNF ℕ)) ≠ Set.univ` from `unboundedSharpSAT101 0`, so `SparseIncoherentRecovery101_empty_inhabited` (`b01_repaired:554`) cannot be lifted by changing `S`; this is the [C] UNBUNDLE control matching `SparseIncoherentRecovery101_no_uniform_lift` (`b01_repaired:563`).

### 4.2 Ranks 2–10 — calibrated tightening on the field's own carrier

For each BM5 row the field-native carrier `I`, its injective encoding `encI`, its value name and type `I → ℕ` are kept verbatim; the five missing bonds are installed on that carrier. Two readings are kept separate (no collapse [C]):

1. **Literal additive tightening** (keeps `∀ L, val L = L.length` and conjoins `B_S, B_k, B_C14, B_val, B_cal`): the added exact-calibration bond forces `(enc C).length = SharpSAT C`, so `ownCurrencyLength101_failing_term` (`:127`) proves `∀ w, ∃ C, w < (enc C).length` directly from `unboundedSharpSAT101 w` (`b10:74` ← `exists_cnfOfCount49`, `C49:117`). The old `L.length` witness is thus killed at the Theorem 58.2 `N = 2^n` full-read floor (unbounded list length against fixed `k`), with **no P vs NP assumption**. The full output-bits-vs-polynomial-time size derivation of that floor is the *exact failing term / unpaid kernel obligation* of this room, NOT claimed here as a proved `¬ tightened k`; hence no row is booked `TIGHTENING-REFUTED`.
2. **Calibrated tightening (the Lean definitions below):** the one superseded own-currency equation `∀ L, val L = L.length` is replaced by `B_cal : ∀ C, val (enc C) = SharpSAT C` and the other four missing bonds are added — no extra non-substitute condition is introduced, and no def is an alias of `ExactCertShape k` or `SharpPSubsetFP40`.

Explicit definitions (all in `lean/FrontierSubstituteHAbs105.lean`; ANTI-ALIAS by construction — each has its own carrier, `encI`, value name and C14 transform):

- **Rank 2** `Geometrical_opticsTight105` `:193`: `geometrical_opticsValue : List ℕ → ℕ`, `enc : CNF ℕ → List ℕ`, `encI := encList encNat`, `ComputableInPolyDeg k` on both legs, `∀ C, geometrical_opticsValue (enc C) = SharpSAT C`.
- **Rank 3** `LexicalSenseTaxonomyTight105` `:221`: `senseIndex : List ℕ → ℕ`, `encI := encList encNat`.
- **Rank 4** `HaplotypeLineageSampleTight105` `:249`: `coalescentDepth : List ℕ → ℕ`, `encI := encList encNat`.
- **Rank 5** `MentoringRelationGraphTight105` `:277`: `edgeCount : List (ℕ × ℕ) → ℕ`, `encI := encList (encProd encNat encNat)`.
- **Rank 6** `CulturalNarrativeIndexTight105` `:306`: `narrativeLength : List ℕ → ℕ`, `encI := encList encNat`.
- **Rank 7** `FunctionalDesignChecklistTight105` `:334`: `checklistSize : List Bool → ℕ`, `encI := encList encBool`.
- **Rank 8** `DisciplinaryGenealogyRecordTight105` `:362`: `lineageDepth : List ℕ → ℕ`, `encI := encList encNat`.
- **Rank 9** `CriticalDefinitionRecordTight105` `:390`: `termCount : List ℕ → ℕ`, `encI := encList encNat`.
- **Rank 10** `SeaPowerThesisIndexTight105` `:418`: `thesisCount : List ℕ → ℕ`, `encI := encList encNat`.

For every rank `r ∈ {2..10}` the Lean file proves exactly three theorems (line offsets `+6`, `+11`, `+16` from each def line in §3):
`XxxTight105_imp_sharpPSubsetFP40` via `countMap101_imp_sharpPSubsetFP40 encI enc v henc hv hcorr`;
`XxxTight105_exists_exactCertShape` via `exactCertShape_iff_sharpPSubsetFP40.mpr`;
`XxxTight105_refuted_by_hAbs` via `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs` + the reduction.
Each is a **substantive forward reduction**: an inhabitant of the tightened field-native statement would land on `SharpPSubsetFP40` (the negation of `hAbs`), and is conditionally refuted under `hAbs` by `countMap101_refuted_by_hAbs`; none is inhabited unconditionally. The manufactured `ExactCalibratedWitness105` is the generic term behind all 10 (`exactCalibratedWitness105_imp_sharpPSubsetFP40` `:92`, `exactCalibratedWitness105_refuted_by_hAbs` `:102`).

## 5. Status of `ExactCalibratedWitness103` in `closure(Γ105)`

**Plainly: `ExactCalibratedWitness103` is UNPAID in `closure(Γ105)` — neither inhabited nor refuted unconditionally; only conditionally refuted under `hAbs`.**

- **Not inhabited:** distance histogram over the 377 rows is `1 × distance-1, 376 × distance-5, 0 × distance-0`; no witness theorem in `lean/FrontierKernelSweep101_b{01_repaired,02,03_repaired,04,05,06_repaired,07,08,09,10}.lean` has type `ExactCalibratedWitness103` or any of its slots on `Set.univ`. The unique distance-1 row `SparseIncoherentRecovery101_empty_inhabited` (`b01_repaired:554`) inhabits `SparseIncoherentRecovery101 ∅ k` only, and `SparseIncoherentRecovery101_no_uniform_lift` (`b01_repaired:563`) + `empty_domain_not_univ105` (`:112`) block its uniform lift. `ExactCalibratedWitness105` (`:83`) is an ordinary def, not an axiom, hypothesis or theorem.
- **Not unconditionally refuted:** `exactCalibratedWitness105_imp_sharpPSubsetFP40` (`:92`) and each rank's `_imp_sharpPSubsetFP40` theorem show that an inhabitant implies `SharpPSubsetFP40` (equivalently `∃ k', ExactCertShape k'`), which is not unconditionally false in `closure(Γ105)`. Refuting it unconditionally would require proving `#3SAT ∉ FP`, which is not available here.
- **Conditionally refuted under `hAbs`:** `exactCalibratedWitness105_refuted_by_hAbs` (`:102`), `SparseIncoherentRecoveryTight105_refuted_by_hAbs` (`:167`) and the nine BM5 `XxxTight105_refuted_by_hAbs` theorems, all via `countMap101_refuted_by_hAbs` (`b10:96`; `b01_repaired:97`) and `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40` (`lean/FrontierTierC36.lean:181`).
- **Reverse direction not claimed:** no theorem here proves `SharpPSubsetFP40 → ExactCalibratedWitness103` at a *pre-fixed* `k`; only `exactCertShape_iff_sharpPSubsetFP40.mpr` gives an existential `k'` after the fact (C2 [A]: degree fixed before seeing `C`).
- **Not advanced:** no build in this room proves, inhabits or widens `ExactCalibratedWitness103`; the room only bounds its distance and pays 10 forward reductions.

## 6. [C] unbundle-vs-import and [D] closure

- **UNBUNDLE:** rank 1's compound residue splits into (a) `B_S : S = Set.univ` and (b) `B_k :` fixed cost degree tied to `#SAT` at the `N = 2^n` floor; `SparseIncoherentRecovery101_empty_inhabited` already pays (b) at `S = ∅`, so only (a) is missing, proved by `empty_domain_not_univ105` and `SparseIncoherentRecovery101_no_uniform_lift`. The literal-vs-calibrated BM5 tightening splits into (a) incompatibility of `L.length` with the added `B_cal` at the C58.2 floor (`ownCurrencyLength101_failing_term`) and (b) the forward reduction of the calibrated statement to `SharpPSubsetFP40`. Neither split is collapsed.
- **IMPORT:** no field-native `hAbs`/`hPP` is imported from `papers/kernel_sweep_101_summary.json` or the batch JSONs; the file imports only named in-repo interface atoms through `import FrontierKernelSweep101_b10` (`countMap101_imp_sharpPSubsetFP40`, `countMap101_refuted_by_hAbs`, `unboundedSharpSAT101`, `encRat101`, `exactCertShape_iff_sharpPSubsetFP40`, `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40`).
- **[D]:** closure declared as `ClosureGamma105` (`:67`), witnessed by `closureGamma105` (`:71`); un-swept statements are outside `closure(Γ105)` and no claim is made about them (Fig 8 :32, :39).

## 7. Full 16-figure verbatim compliance (13 figures + Fig 14 + Operators + Symbols)

Verbatim lines from `C:\Users\Admin\Desktop\decode\watson\FIGURES_TEXT.md` (canonical `Fig N :line` numbering; governing lines imported verbatim from `papers/inhabited_bypass_pattern_103.md` §8).

| row | governing line (verbatim, `Fig N :line`) | independent application in `substitute_hAbs_105` |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :22 "Aggregating across slots is how a live signal disappears into an average." ; :23 "The ground enters as the only metric." | Distance counted per witness row over 5 named bonds (`1 × d=1`, `376 × d=5`); the only metric is the exact Lean statement against B_S/B_k/B_C14/B_val/B_cal, never a batch average. |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome. If it moves when" ; :30 "you push on it, it is not an anchor." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" ; :42 "Buy independence in proportion to the cost of being wrong." | Anchors = exact `file:line`, `countMap101_imp_sharpPSubsetFP40`, `exactCertShape_iff_sharpPSubsetFP40`, `unboundedSharpSAT101`, `countMap101_refuted_by_hAbs`; ranks 2–10 are one BM5 evidence pool of template instantiations, not 9 independent hardness witnesses. |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step" ; :21 "that cannot use it." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Chain = C14 transform → C1 SignExact at granularity 1 → C2 priced `[bits]`/`[actions]` at fixed k → `ExactCertShape k` / `SharpPSubsetFP40` → hAbs face; tightening installs the missing links in order and the reduction composes over them; 376 rows broke at C14, 1 at C4. |
| Fig 4 | :19 "The kernel is the part that does not change with size: the same loop and the same rule for naming what worked, whether one agent is running" ; :20 "it or a thousand. Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked." | Same exact-count shape across the 10 tightened defs; actors/carrier/value name change (`List ℚ`, `List ℕ`, `List (ℕ × ℕ)`, `List Bool`), the round-trip gap is `∀ C, val (enc C) = SharpSAT C`, measured by `unboundedSharpSAT101` and never declared away. |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a" ; :66 "residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working." ; :70 "A term is settled when the ground pays for it. A term is usable when something can compose over it. Those are two conditions and this figure names one." | `ExactCalibratedWitness105` bound before the build with slots, bonds, price and falsifier; it accrues the 10 forward reductions (usable) while remaining unsettled/uninhabited; refusal by `countMap101_refuted_by_hAbs` under hAbs. |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." ; :30 "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms." | GOVERNING SHAPE RULE (verbatim in §8): all 10 tightened statements cast in effect terms and each composes to `SharpPSubsetFP40`; `CROSSES = 0`, 0 new atoms, 0 `NEW-SUBSTITUTE-CANDIDATE`. |
| Fig 7 | :35 "A room’s agreement is variation, not a verdict. Selection between rooms is where the ground votes." ; :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 105 differs from room 103's distance-0..5 census by writing 10 field-native tightened defs and kernel-checking their forward reductions; the 1 `EXIT=0` build is the ground's vote on wiring, not on capability. |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means." ; :39 "So a search that finds nothing is never a proof of absence." ; :53 "Residual first, frame second." | `0/377` distance-0 rows and `0` kernel-checked `TIGHTENING-REFUTED` verdicts are formal on `closure(Γ105)` only, not proof that no field-native statement can face hAbs; the residual B_S/B_k/B_C14/B_val/B_cal comes first. |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :27 "describe it before you go looking, or" ; :28 "any frame you pick will seem to fit" ; :30 "your words are borrowed too, so describe the effect" ; :31 "rather than the cause" ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | [C] unbundles B_S from B_k and literal from calibrated BM5 tightening; [B] distance ranking and shape-affinity tie-breaks are filters only; the witnesses are the 10 kernel-checked `_imp_sharpPSubsetFP40` theorems and `ownCurrencyLength101_failing_term`. |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do. The seat may author what has no truth value and nothing that does." ; :52 "Bring a characterised residual, never the source." | `B_S..B_cal`, `TIGHTENING-REDUCES`, `ClosureGamma105` and the fixed `[A]` sliderule are authored conventions with no truth value; no verdict about `P` vs `NP` is authored; the handoff carries the 5-bond residual, not the 377 raw sources. |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | Habitat = 377 enumerated rows + 10 batch Lean files + `closure(Γ105)`; the compiled `FrontierSubstituteHAbs105.olean` proves wiring of 10 reductions, never inhabits `ExactCertShape k` or `hAbs`. |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." ; :117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them" ; :130 "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart." | `fun L => L.length` and `∀ C, val (enc C) = SharpSAT C` are isomers under different bonds; `[bits]` and `[actions]` are priced separately by `ComputableInPolyDeg k` at one fixed `k`, never summed or traded for approximation slack. |
| Fig 13 | :35 "Space, time and energy are not three readings of one quantity. Neither are spectrum, gradient and network. Each answers a question the other two" ; :36 "cannot: adjacency is not duration, an ordering is not a pathway, a pathway is not a direction. If two members drew on the same underlying fact," ; :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | The six Figure-13 atoms recur in field effect shapes while `REACHABILITY(hAbs,hPP) = 0` for the 377 rows and all 10 tightened defs; reported as `CROSSES = 0`, `UNPAID`, `TIGHTENING-REDUCES`, never as silence. |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Own-currency existence reading, exact-count reading, [B] fractional-coverage/distance reading and C14 code-level reading stay separate at every stratum; `L.length` is not `#SAT`; first-occurrence `file:line` lineage of every witness kept in `papers/substitute_hAbs_105.json`. |
| Operators table | :48 "A produces B; B did not exist before" ; :67 "this does not hold" ; :75 "A bond costs what it could have been." | Load-bearing `⇒` (the 10 kernel-checked `_imp_sharpPSubsetFP40` and `_exists_exactCertShape` theorems, never inhabited), `¬` (`empty_domain_not_univ105`, `CROSSES = 0`, conditional `_refuted_by_hAbs`), and the price of `B_C14`/`B_cal` = full-read `N = 2^n` / q1(d), q2(d) action bar. |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" ; :43 "One object, region or entity being tracked. R is measured per slot, never as a single global" | `closure(Γ105)` = `ClosureGamma105` (`:67`); `R` = the 5-bond residual measured per witness row (`1 × {B_S}`, `376 × {B_S,B_k,B_C14,B_val,B_cal}`), never averaged. |

**Triangulation / strain test:** Fig 1 :19/:22, Fig 2 :29-30/:40/:42, Fig 6 :21-22/:30, Fig 7 :36, Fig 8 :32/:39, Fig 9 :5/:30-31/:54/:60, Fig 11 :70, Fig 12 :46/:125-126/:130, Fig 13 :113/:134 and Fig 14 :3/:58 converge on *field free, shape fixed, effects travel, causes do not; a tightened own-currency statement either reduces to the exact-count face or kills its original witness*. Strain reported verbatim, never averaged: Fig 13 :35-36 ("adjacency is not duration, an ordering is not a pathway") vs Fig 14 :58 ("The projection is never the web: indiscernibility is not identity"). **Explicit figure silence / "no line governs this quantity":** no figure line governs whether `ExactCalibratedWitness103` is provable, whether `#3SAT ∉ FP` or `P = NP`, or the concrete degree `k` of a future kernel statement; these are gaps for the Ground Maintainer, not licences to assert existence or impossibility.

## 8. Guard, shape rule and five-failures audit

- **Guard:** `WITNESS × BYPASS × MISSING-BOND × REDUCTION` applied per row before aggregation: every top-10 row has `WITNESS = 1` (exact theorem + `file:line` + witness lambda), `BYPASS = 1` (BM1 or BM5), and `REDUCTION = 1` (kernel-checked `_imp_sharpPSubsetFP40` + `_exists_exactCertShape` + conditional `_refuted_by_hAbs`), while `REACHABILITY(hAbs,hPP) = 0` and `CROSSES = 0`. Fixed budget 3 × 180 s declared before the first compile, **1 compile attempt used**, refusal `refusal_runtime_budget_105_habs` booked only on overrun (not triggered). [A] fixed sliderule = `ExactCertShape k` / `HalfCertShape k` at granularity 1, additive < 1 at `2^(n-1)`, fixed `k` in advance, no re-widening; [B] distance ranking and shape-affinity tie-breaks are filters only; [C] `UNBUNDLE` and `IMPORT` are two independent moves (§6); [D] all counts and refusals are formal on `closure(Γ105)` only.
- **Shape rule (Fig 6 :30, verbatim):** `"outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."` Field vocabulary is free across the 10 carriers; the required **shape** is fixed: granularity 1, zero additive slack, half-width `< 1/2` at `2^(n-1)`, fixed degree `k`, separate `[bits]`/`[actions]`/`[count]`/`[precision]` currencies, C1..C48, Theorem 58.2 `N = 2^n` full-read floor, `ExactCertShape k` / `HalfCertShape k`. **Room 66 bond separation (verbatim names):** `RELATEDNESS66 ≠ EXCHANGEABLE-CURRENCY-BOND66` (`papers/watson_currency_exchange_bond_66.md` :110-160, :172); a field's effect-shape affinity to counting is not a typed priced bond, and `+`, `∥`, `≡`, `→`, `⇒`, `−`, `⋛` are not interchangeable (Fig 12 :46).

**Five named failures audit (`watson/WATSON_Custom_GPT.md` :411-415; Fig 2 :40):**

1. **Rooms that rename a closure.** No prior sweep is re-run: room 103's 377-row census, `kernel_sweep_101_summary.json`, C1..C48, Theorem 58.2, `ExactCertShape k` / `HalfCertShape k`, `unboundedSharpSAT101`, `countMap101_imp_sharpPSubsetFP40`, `countMap101_refuted_by_hAbs` and the 16 verbatim rows are imported anchors. New work = 5-bond distance ranking of all 377, 10 field-native tightened definitions, 1 kernel-checked build with 37 axiom audits, and an explicit unpaid/refused status for `ExactCalibratedWitness103`.
2. **The anchor read too narrowly.** Lean witnesses get `file:line` + exact lambda + named-bond grade; tightened definitions and reductions get `EXIT=0` + trio-only `#print axioms` grade; falsifiers get theorem grade; [A]–[D] and `REMAINING_TASKS.md` get verbatim user-word grade; the 377-row distance ranking and shape-affinity tie-breaks get filter/search grade only.
3. **Inert vocabulary.** Every operative term (`B_S`, `B_k`, `B_C14`, `B_val`, `B_cal`, `ExactCalibratedWitness105`, `TIGHTENING-REDUCES`, `ownCurrencyLength101_failing_term`, `ClosureGamma105`, `CROSSES = 0`) names a declared bond, Lean def/theorem or formal condition and decides a row or a refusal; free-floating field metaphors stay in the effect-term column only (Fig 6 :30).
4. **Pricing that is descriptive.** The tightened definitions charge separate `[bits]`, `[actions]`, `[count]`, `[precision]` against `q1(d)=8d+32` / `q2(d)=2d+8` and the `N = 2^n` full-read floor via `ComputableInPolyDeg k` on both legs; no bits-actions sum, no Pareto trade-off passed off as a conversion rate, no approximation slack substituted for C1 SignExact (Fig 12 :125-126; room 66). HOURS is stated separately from what the build tells us.
5. **Repetition as traction.** One fixed ranking pass, one kernel build, zero tolerance turns, zero imported atoms, `CROSSES = 0`; ranks 2–10 share the BM5 `L.length` template and are booked as one evidence pool of field-native instantiations rather than nine independent hardness witnesses (Fig 2 :40; five named failures (i)/(v)).

## 9. Build receipt and axiom audit

```
BUILD-START owner=substitute-habs-105 cmd=cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierSubstituteHAbs105.lean -o FrontierSubstituteHAbs105.olean
... 37 '#print axioms' lines, each: [propext, Classical.choice, Quot.sound] ...
BUILD-END owner=substitute-habs-105 EXIT=0
RELEASED C:\Users\Admin\AppData\Local\Temp\opencode\lean-build-slot\build-1.lock
```

- **Exact compile command (attempt 1/3):**
  `powershell -NoProfile -ExecutionPolicy Bypass -File "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run -Owner substitute-habs-105 -Command "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierSubstituteHAbs105.lean -o FrontierSubstituteHAbs105.olean"`
- **Kernel grade:** `EXIT=0`; `lean/FrontierSubstituteHAbs105.olean` = 116856 bytes (`lean/FrontierSubstituteHAbs105.lean` = 23046 bytes); sole import `FrontierKernelSweep101_b10` (in-repo); 37 `#print axioms` lines, **all strictly within `[propext, Classical.choice, Quot.sound]`**; **0 `sorryAx`**, **0 `sorry`/`admit`/`axiom`/`native_decide` constants in code** (the word "axiom" occurs only in `#print axioms` and in the anti-alias/non-receipt comments); 0 warnings; `refusal_runtime_budget_105_habs` NOT booked; attempts 2/3 unused.
- **Disjoint deliverables:** `lean/FrontierSubstituteHAbs105.lean` (+ `.olean`), `papers/substitute_hAbs_105.md`, `papers/substitute_hAbs_105.json`. 0 edits to existing files, 0 git commands, no `REMAINING_TASKS.md` touch.
