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

## Full 2,606-bond generative library (textual face signal — NOISY, not authoritative)

Caution: these counts are keyword matches over the full self-insert template text (`nine_slots` names both `(A)` and `(B)` targets in every row), so they over-count and are **not** a reliable face census. The authoritative breakdown is the kernel-swept 475 `faces_touched` table above, taken from the verified Lean verdicts.

| Face signal | Count |
|---|---:|
| hAbs | 1290 |
| neither | 718 |
| hPP | 594 |
| both | 4 |

## Four-world structural compatibility

| World | `hAbs` | `hPP` |
|---|---|---|
| Beigel 1994 | TRUE | TRUE |
| PSPACE oracle | FALSE | survives |
| folklore oracle | survives | FALSE |
| Green/Rothe fourth world | survives | FALSE (via `PP ⊄ P^{C_=P}`) |

**Reading:** the two faces are structurally compatible, not one-or-the-other; no oracle world falsifies both. C74: a single proof yielding both must be non-relativizing in two opposite directions at once. In the kernel-swept 475, `hPP` appears 61 times vs `hAbs` 24 times, with `both = 0` in the *reduction targets* (each field-native statement implies at most one face, consistent with C25 direction asymmetry).

