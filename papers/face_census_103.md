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

