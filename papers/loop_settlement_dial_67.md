# Loop settlement_dial_67: CODING-THEORY ANALOGUE — `RM(1,k)` WEIGHT ENUMERATOR vs ORTH WALL-A RESIDUAL (EXACT GROUND TEST, `n = 8, 12, 16`). Verdict: **NON-SMOOTH PARITY (TRUE WALL)** — the analogue *contains* the object (ORTH `W_1` rows = `RM(1,k)` balanced codewords up to sign, exact) and the enumerator predicts the 4-way correlation *average* exactly (MacWilliams error `0`), but the smooth (weight-only) correction removes only `1/22` (k=3) / `1/46` (k=4) of the `L∞` 4-way residual and injects off-class error — the residual is concentrated exactly on the parity class `a⊕b⊕c⊕d = 0` (off-class moments exactly `0`), varying within the class by `rank{a,b,c}` (`−1/256, 3/256, 11/256` at k=3), which no function of the weight enumerator can resolve.

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object (Tier B governs
settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned but carried open).
**Python-first** per user rule. **Records + Python only**; scripts in temp
(`C:\Users\Admin\AppData\Local\Temp\opencode\dial67\`, **uncommitted**). **No Lean edits,
no build slot.** **No P=NP/P!=NP claim**, no TC0 lower-bound claim.

HEAD check: start **`1007c856`** (`papers watson_wall_a_residual: Fig12/14 traversal …`).
This room commits only `papers/loop_settlement_dial_67.md`.

## Scope and evidence stamps (matching `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| Exact `RM(1,k)` weight enumerators, brute-force dual weight distributions, MacWilliams verification, 4-way correlation, and 4-way pre-activation moments on `{±1}^n` (`k = 3, 4`; all arithmetic exact integers/`Fraction`) | **Python exact computation**, not a Lean kernel proof |
| Exact `2^n` ORTH ground `P[C(x)=1]` at `n = 8, 12, 16` (circuit reconstructed from dial_65 §1 spec; cross-validated digit-for-digit against dial_65 grounds) | **Python exact computation** (full `2^n` enumeration) |
| Sphere-shell estimates (`N = 200,000`, seeded) | **Python seeded Monte Carlo**, not exact; cross-checks published dial_66 LAT-SPHERE residuals within MC error |
| Verdict NON-SMOOTH PARITY | **scoped negative**, tested families (`RM(1,k)`, Sylvester `H_8, H_16`, Paley `H_12`) and the enumerator-level (weight-only) correction class only; not a universal circuit lower bound |

```
DECIDES:     whether Wall A (Sylvester/Hadamard ORTH residual, dial_65/66) is a named
             code-theoretic object with a closed form: the first-order Reed-Muller
             code RM(1,k) IS the Sylvester Hadamard rows, and its weight distribution
             is known exactly via MacWilliams identities. If the RM(1,k) enumerator
             predicts the ORTH residual, the Wall-A correction is SMOOTH and T assembles;
             if the residual is concentrated on specific weights/parity classes, it is
             NON-SMOOTH PARITY (true wall).
             GROUND RESULT (exact, k=3,4 = H_8, H_16; ORTH n=8,12,16):
               - RM(1,k) enumerator exact: A = {0:1, 2^{k-1}:2^{k+1}-2, 2^k:1};
                 MacWilliams prediction matches brute-force dual (RM(k-2,k):
                 k=3 -> RM(0,3) repetition {0,4,8}; k=4 -> extended Hamming
                 {0,4:140,6:448,8:870,10:448,12:140,16:1}) with error 0, size
                 check |C|.|C^perp| = 2^n exact.
               - ORTH W_1 rows = RM(1,k) balanced codewords up to sign + constant
                 row (histograms: ORTH {0:1, n/2:n-1} vs RM {0:1, n/2:2^{k+1}-2, n:1}):
                 the analogue CONTAINS the object exactly.
               - Predicted vs measured 4-way correlation: 1/8 = 1/8 (k=3),
                 1/16 = 1/16 (k=4), error 0. The enumerator predicts the
                 class AVERAGE exactly.
               - But the residual is parity-concentrated: 4-way pre-activation
                 moment E_x[u_a u_b u_c u_d]/n^4 is EXACTLY 0 on every
                 off-parity quadruple (a^b^c^d != 0), and on the parity class
                 takes values {-1/256, 3/256, 11/256} (k=3), {-1/2048, 7/2048,
                 23/2048} (k=4) with mean 1/512 / 1/4096 and within-class
                 spread 3/64 / 3/256, varying by rank{a,b,c}.
               - Best weight-only (constant/enumerator-average) correction:
                 L-infinity 4-way residual 11/256 -> 21/512 (k=3, reduction 1/22),
                 23/2048 -> 45/4096 (k=4, reduction 1/46), PLUS off-class error
                 1/512 / 1/4096 created where none existed. Sphere-shell circuit
                 residual baseline 0.094 (n=8) / 0.047 (n=12) reproduced vs
                 dial_66 (0.0952/0.0468); the weight-only correction leaves the
                 within-class spread untouched. NON-SMOOTH PARITY.
HOURS:       1 exact Python campaign (d67b.py, seconds-minutes on CPU); no Lean.
PRIOR CASE:  dial_65 (Wall A discrete-vs-Gaussian lattice gap on Sylvester ORTH;
             GF(2)^k 4-way character identities named as cause); dial_66 (sphere
             proxy pays on 6/7 families, ORTH 0.047->0.029 persists, residual
             question handed to this dial); watson_wall_a_residual Fig12/14
             (Wall A = priced GF(2)^k 4-way bond, smooth-correctable rejected).
ANALOGUE:    error-correcting codes — RM(1,k) / MacWilliams / Krawtchouk duality.
LIMIT:       exact at H_8, H_16 (Sylvester) + Paley H_12 circuit; sphere numbers MC
             (SE ~1e-3); scoped to the enumerator-level correction class. Does not
             rule out using the full dual code structure (parity characters
             themselves) as correction features — but that is the discrete object,
             not a smooth enumerator term.
```

---

## §1. TEST INSTANCES

**ORTH circuit** (reconstructed from dial_65 §1, independently re-verified): `x ∈ {±1}^n → s_1 = sign(W_1 x + b_1)`, `W_1` = Sylvester `H_8` / Paley `H_12` / Sylvester `H_16`, `b_1 = −1`; Layer 2 = cyclic Maj of window `n/2+1` (odd, no tie); Top = Maj `θ = n/2+1` (`sign(Σ s_2 − 1)`). Hadamard orthogonality `W_1 W_1^T = n I_n` asserted exactly.

**RM(1,k)**: all `2^{k+1}` affine ±1 vectors `(−1)^{a_0 + a·y}`, `a ∈ GF(2)^k` — exactly the Sylvester rows with both signs.

## §2. EXACT COMPARISON TABLES

### Table 1 — RM(1,k) weight histogram vs ORTH W_1 row histogram

| `k` (`n`) | `A_RM(1,k)` (brute force) | Known form match | `A_ORTH rows` | Relation |
|---|---|---|---|---|
| 3 (8) | `0:1, 4:14, 8:1` | ✓ `{0:1, 4:2⁴−2, 8:1}` | `0:1, 4:7` | ORTH = RM balanced codewords up to sign + constant row |
| 4 (16) | `0:1, 8:30, 16:1` | ✓ | `0:1, 8:15` | same |

### Table 2 — MacWilliams verification (predicted dual vs brute-force dual)

| `k` | Predicted `B` (MacWilliams transform) | Brute-force `B` | Max err | `\|C\|·\|C^⊥\| = 2^n` |
|---|---|---|---|---|
| 3 | `{0:1, 4:14, 8:1}` | `{0:1, 4:14, 8:1}` (RM(0,3)) | `0` | ✓ (16·16 = 256) |
| 4 | `{0:1, 4:140, 6:448, 8:870, 10:448, 12:140, 16:1}` | identical (RM(2,4), ext. Hamming) | `0` | ✓ (32·2048 = 65536) |

### Table 3 — Predicted vs measured 4-way correlation + parity concentration

| `k` | Measured `C4` | RM theory | Err | Off-class moments | On-class values | Mean on / gap | Spread |
|---|---|---|---|---|---|---|---|
| 3 | `1/8` | `1/8` | `0` | all exactly `0` | `−1/256, 3/256, 11/256` | `1/512` | `3/64` |
| 4 | `1/16` | `1/16` | `0` | all exactly `0` | `−1/2048, 7/2048, 23/2048` | `1/4096` | `3/256` |

### Table 4 — ORTH residual before/after RM correction

| Quantity | Before (sphere/Gaussian smooth) | After best enumerator-average correction |
|---|---|---|
| 4-way `L∞` residual, k=3 | `11/256` | `21/512` (reduction `1/22`) |
| 4-way `L∞` residual, k=4 | `23/2048` | `45/4096` (reduction `1/46`) |
| Off-class error | `0` | `−1/512` / `−1/4096` (created by correction) |
| Within-class spread | `3/64` / `3/256` | unchanged (constant cannot resolve rank dependence) |
| Circuit sphere residual (MC baseline vs exact ground) | `0.094` (n=8), `0.047` (n=12), `0.074` (n=16) — dial_66: `0.0952/0.0468` ✓ | weight-only term cannot touch it (all ORTH rows share weight `n/2`) |

**Baseline reproduction:** exact ORTH grounds `1/4` (n=8), `453/2048 = 0.22119` (n=12), `263/1024 = 0.25684` (n=16) match dial_65 to all digits; seeded sphere-shell (`N = 200,000`) residuals match dial_66 LAT-SPHERE (`0.0952/0.0468`) within MC error.

---

## §3. VERDICT — NON-SMOOTH PARITY (TRUE WALL)

1. **Not WRONG ANALOGUE:** the object is contained exactly — ORTH `W_1` rows are `RM(1,k)` balanced codewords up to sign; the enumerator and MacWilliams identity are exact (error `0` everywhere), and the predicted 4-way average matches brute force to the last integer. The Wall A cause (dial_65's `GF(2)^k` 4-way character identity) *is* the `RM(1,k)` ↔ `RM(k−2,k)` MacWilliams duality in disguise.
2. **Not SMOOTH CORRECTION:** the correction the enumerator can supply is a function of Hamming weight only. On ORTH every row has the *same* weight (`n/2`), so a weight-only correction is a constant in `n`; the true 4-way signal is `≠ 0` only on the parity class `a⊕b⊕c⊕d = 0` (fraction `2^{−k}` of quadruples) and *varies within that class* by `rank{a,b,c}`. The best constant correction reduces the `L∞` residual by just `1/22` (k=3) / `1/46` (k=4), leaves the entire within-class spread (`3/64`, `3/256`) intact, and creates off-class error where the smooth proxy was exactly right. The residual is concentrated on specific parity quadruples — the BLOCK "nb jump" pattern, not a smooth cumulant perturbation (consistent with dial_65: Edgeworth moved `F1` by `< 0.003`).
3. **Consequence:** any correction that *does* resolve the residual must use the parity character structure itself (i.e. the full dual code / discrete `GF(2)^k` characters), which is precisely the lattice object the smooth proxy was supposed to avoid pricing. The enumerator is a certified name for the *average* of the wall, not a closed form for the wall.

## §4. EXACT RESIDUAL (READY FOR NEXT TURN)

**Exact 4-way residual:** within-class spread `3/64` (k=3), `3/256` (k=4) over on-parity values `{−1/256, 3/256, 11/256}` / `{−1/2048, 7/2048, 23/2048}` (normalized by `n⁴`); parity gap (mean on-class minus off-class) `1/512` / `1/4096`. **Exact circuit residual:** sphere-shell proxy on ORTH `0.094 / 0.047 / 0.074` at `n = 8 / 12 / 16` (dial_66 reports `0.0952 / 0.0587 / 0.0468 / 0.0293` at `n = 8 / 10 / 12 / 14`), untouched by any weight-only term.

**Next-turn question:** can a correction using the *full* dual code structure — e.g. low-weight dual codewords (`RM(2,4)` weight-4 count `140`) as discrete correction features — price the within-class rank dependence (`3/64`, `3/256`) in poly time, i.e. is Wall A exactly a finite dual-weight expansion, or does resolving it require the `2^{Θ(k)}` character table?

## §Receipts

- **Build: NONE** (records + Python only; no Lean edits; no build slot).
- **Scripts (temp, uncommitted):** `C:\Users\Admin\AppData\Local\Temp\opencode\dial67\d67b.py` → `out2.json` (exact RM/MacWilliams/dual enumeration, exact `2^n` ORTH ground at `n = 8, 12, 16`, vectorized exact 4-way moments `k = 3, 4`, seeded sphere MC `N = 200,000` cross-check vs dial_66).
- **HEAD:** start `1007c856`. Committed file: `papers/loop_settlement_dial_67.md` only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.
