# ROOM 103-D — hAbs vs hPP FACE CENSUS (1,303 / 2,606 / 475)

MODE: grounded. Records-only census; 0 Lean edits, 0 builds, 0 kernel receipts, no P vs NP claim.

## Kernel-swept 475 (`faces_touched` from the verified Lean verdicts)

| faces_touched | Count |
|---|---:|
| neither | 390 |
| hPP | 61 |
| hAbs | 24 |

### Cross-tab faces_touched × verdict

| Face | REDUCED | NEW-ATOM | INHABITED | REFUTED |
|---|---:|---:|---:|---:|
| hAbs | 21 | 0 | 1 | 2 |
| hPP | 49 | 12 | 0 | 0 |
| both | 0 | 0 | 0 | 0 |
| neither | 0 | 9 | 376 | 5 |

## Combined authoritative 709 TIP kernel-swept census (475 snapshot + 234 post-snapshot, `tierc_108`)

| faces_touched | 475 snapshot | 234 post-snapshot | **Total 709** |
|---|---:|---:|---:|
| `hPP` | 61 | 24 | **85** |
| `hAbs` | 24 | 11 | **35** |
| `neither` | 390 | 199 | **589** |
| `both` | 0 | 0 | **0** |

`hPP : hAbs ≈ 2.43 : 1` in both independent sweeps (61:24 and 24:11); no kernel-swept field-native statement implies both faces. Verdict totals across 709: `REDUCED-TO-NAMED-ATOM` 95, `NEW-ATOM-CANDIDATE` 31, `UNCONDITIONALLY-INHABITED` 571, `UNCONDITIONALLY-REFUTED` 12. Neither face inhabited; `CROSSES = 0`.

### Revision after `non_tip_rescreen_107` + `mislabel_109` (770 rows)

The 2.43:1 ratio was an artifact of the generating rooms' own `TRANSLATABLE-IMPORT-PATH` paper labels. Rescreening the 1,897 excluded rows found **59 `MISLABELLED-TIP` on `hAbs`** and **2 `PLAUSIBLE` on `hPP`**; `mislabel_109` kernel-tested all 61 (`EXIT=0`, 205/205 within trio, `0 sorryAx`, b01 `[A]` overrun refused and booked) and recovered **61/61 as `REDUCED-TO-NAMED-ATOM`** (59 `hAbs` → `SharpPSubsetFP40`, 2 `hPP` → `PPEqP43`; 0 inhabited, 0 refuted, 0 new-atom).

| `faces_touched` | 709 TIP | 61 recovered | **Total 770** |
|---|---:|---:|---:|
| `hPP` | 85 | 2 | **87** |
| `hAbs` | 35 | 59 | **94** |
| `neither` | 589 | 0 | **589** |
| `both` | 0 | 0 | **0** |

Across 770 kernel-tested field-native statements: `REDUCED-TO-NAMED-ATOM` 156, `NEW-ATOM-CANDIDATE` 31, `UNCONDITIONALLY-INHABITED` 571, `UNCONDITIONALLY-REFUTED` 12. **`hAbs` now narrowly leads `hPP` (94 : 87)** once the mislabelled exclusions are restored; still no single statement implies both, neither face is inhabited, `CROSSES = 0`. Caveat: the 59 recovered `hAbs` rows are overwhelmingly one military/warfare taxonomy cluster (one evidence pool under Fig 2 :40), so their unanimity is not independent confirmation.

### Revision after `residue_119` (1,294 rows)

`residue_119` kernel-tested all **524 `PLAUSIBLE` rows** from the 1,897-row excluded residue (`non_tip_rescreen_107.json`), explicitly excluding the 59 `MISLABELLED-TIP` already recovered in `mislabel_109`. **524/524 came back `REDUCED-TO-NAMED-ATOM`** (522 `hAbs` → `SharpPSubsetFP40`, 2 `hPP` → `PPEqP43`; 10 `EXIT=0` batches, 1,070/1,070 axiom prints strictly within trio, `0 sorryAx`, 0 refusals). Generating-room paper exclusions were therefore wrong on **583 of the 1,897 rows** (59 + 524).

| `faces_touched` | 770 prior | 524 recovered | **Total 1,294** |
|---|---:|---:|---:|
| `hAbs` | 94 | 522 | **616** |
| `hPP` | 87 | 2 | **89** |
| `neither` | 589 | 0 | **589** |
| `both` | 0 | 0 | **0** |

Across 1,294 kernel-tested field-native statements: `REDUCED-TO-NAMED-ATOM` 680, `NEW-ATOM-CANDIDATE` 31, `UNCONDITIONALLY-INHABITED` 571, `UNCONDITIONALLY-REFUTED` 12. All 680 reductions remain conditional on their own field-native antecedents (none inhabited); `hAbs : hPP ≈ 6.9 : 1` after recovering the excluded pool. Still no single statement implies both faces, neither face is inhabited, `CROSSES = 0`, `REACHABILITY(hAbs, hPP) = 0`. Caveat (Fig 2 :40): the recovered rows share generative templates and evidence pools, so their unanimity is not independent confirmation of any hardness claim. Untested residue of the 1,897 excluded rows: **1,314** graded `WEAK`/`NONE`.

### Final closure after `residue_123` — ALL 2,606 library bonds kernel-tested

`residue_123` kernel-tested the final **1,314 `WEAK`/`NONE` rows**: **1,314/1,314 `REDUCED-TO-NAMED-ATOM`** (839 `hAbs` → `SharpPSubsetFP40`, 475 `hPP` → `PPEqP43` / `PEqNP_imp_PPEqP45`; 25 `EXIT=0` batches, 2,661/2,661 axiom prints strictly within trio, `0 sorryAx`, 0 refusals). Reconciliation: **59 `MISLABELLED-TIP` + 522 `PLAUSIBLE` `hAbs` + 2 `PLAUSIBLE` `hPP` + 1,314 `WEAK`/`NONE` = 1,897** — **every single excluded row was a genuine reduction**; Stage-2 paper-judgment exclusions were wrong on 100% of the excluded pool. **0 untested rows remain in the 2,606-bond library.**

| `faces_touched` | 709 TIP | 1,897 recovered excluded | **Total 2,606** |
|---|---:|---:|---:|
| `hAbs` | 35 | 1,420 | **1,455** |
| `hPP` | 85 | 477 | **562** |
| `neither` | 589 | 0 | **589** |
| `both` | 0 | 0 | **0** |

Across **2,606 kernel-tested field-native statements**: `REDUCED-TO-NAMED-ATOM` **1,992**, `NEW-ATOM-CANDIDATE` 31, `UNCONDITIONALLY-INHABITED` 571, `UNCONDITIONALLY-REFUTED` 12 (`hAbs : hPP ≈ 2.59 : 1`). All 1,992 reductions remain conditional on their own uninhabited field-native antecedents; **neither face is inhabited**, `both = 0`, `CROSSES = 0`, `REACHABILITY(hAbs, hPP) = 0`. Caveat (Fig 2 :40): the recovered rows share generative templates and evidence pools, so their unanimity is not independent confirmation.

## Full 2,606-bond generative library (textual face signal — NOISY, not authoritative)

Caution: these counts are keyword matches over the full self-insert template text (`nine_slots` names both `(A)` and `(B)` targets in every row), so they over-count and are **not** a reliable face census. The authoritative breakdown is the kernel-swept 475 `faces_touched` table above, taken from the verified Lean verdicts.

| Face signal | Count |
|---|---:|
| hAbs | 1290 |
| neither | 718 |
| hPP | 594 |
| both | 4 |

## Oracle shadow profiles — CORRECTED (2026-12-30, citation + vacuity audit)

**Prior error booked and fixed.** The earlier table wrote "Beigel 1994: `hAbs` TRUE, `hPP` TRUE" and "Green/Rothe fourth world: `hPP` FALSE", which conflated two different Beigel 1994 papers and glossed over vacuity. Beigel did not err; our ledger did.

- The oracle separation `P^{NP^A} ⊄ PP^A` (i.e. `Δ₂P^A ⊄ PP^A`) is **R. Beigel, "Perceptrons, PP, and the polynomial hierarchy", Computational Complexity 4:339–349 (1994), DOI 10.1007/BF01263422** — the "Beigel all-purpose oracle". Beigel's *other* 1994 paper in the same volume, "When do extra majority gates help? Polylog(N) majority gates are equivalent to one" (4:314–324, DOI 10.1007/BF01263420), is about AC⁰ majority gates and proves no oracle separation. Our papers previously cited the latter's title implicitly.
- In Beigel's all-purpose oracle, `P^{NP^A} ⊄ PP^A` forces `P^A ≠ NP^A` (else `P^{NP^A} = P^A ⊆ PP^A`) and `PP^A ≠ P^A`. Hence `hAbs` (`#3SAT^A ∉ FP^A`) is TRUE, and `hPP` (`P^A = NP^A → PP^A = P^A`) is **TRUE VACUOUSLY** — not a world where `P = NP` and `PP = P` coexist with exact counting hard.
- The only oracle profile that makes `hPP` genuinely FALSE is the **folklore oracle** `P^A = NP^A`, `PP^A ≠ P^A` (which also forces `hAbs` TRUE). This is a folklore construction, not a named theorem pinned to Beigel 1994.
- **Green 1993 / Rothe 1999 Thm 4.12** (`PP^A ⊄ P^{C_=P^A}`, vs published `PP ⊆ NP^{C_=P}`) kills the *bridge* `PPSubsetPCeqP48` and implies `PP^A ≠ P^A` (hence `hAbs` TRUE), but does **not** by itself falsify `hPP`; falsifying `hPP` additionally requires `P^A = NP^A`. The earlier "Green/Rothe fourth world: `hPP` FALSE" row was an overclaim and is withdrawn.

| World | Governing separation | `hAbs` | `hPP` |
|---|---|---|---|
| Beigel 1994 all-purpose oracle | `P^{NP^A} ⊄ PP^A` ⇒ `P^A ≠ NP^A`, `PP^A ≠ P^A` | TRUE | **TRUE (vacuous)** |
| PSPACE-complete oracle | `P^A = NP^A = PSPACE^A`, `#P^A ⊆ FP^A` | FALSE | TRUE |
| folklore oracle | `P^A = NP^A`, `PP^A ≠ P^A` | TRUE | **FALSE (non-vacuous)** |
| Green 1993 / Rothe 1999 | `PP^A ⊄ P^{C_=P^A}` ⇒ `PP^A ≠ P^A` | TRUE | depends on `P^A =? NP^A` |

**Governing relation (logical consequence of receipted `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40` + Lemma 17.7 + `NP ⊆ PP`; not a new Lean receipt):** `hAbs ∧ hPP ↔ ¬ PEqNP40` (uniform `P ≠ NP`), hence `¬(hAbs ∧ hPP) ↔ PEqNP40` (`P = NP`). All four oracle rows satisfy this relation; no oracle falsifies both faces. `both = 0` in the 770 kernel-tested rows is a statement about *reduction targets* (C25 direction asymmetry, room 66 currency separation), not about mutual exclusivity of `hAbs` and `hPP`; C74: a single unrelativized proof yielding both needs two opposite non-relativization directions at once.

