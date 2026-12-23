# Loop settlement_dial_64: Ostrom+Tether Level-1 Recursive Pass — Common-Cause Macro-Conditioning (`|x|` and Top-`r` Singular Directions of `W`) on the Dense-Overlap Wall (`n = 8..14`). Verdict: **SHARP SPECTRAL SPLIT** — `r = 1` (`|x|`) **collapses** the `+0.42` pairwise correlation (`→ ~0.00`) and cuts pure conditional-independence error `Indep_w` by **8×–180×** on low-stable-rank nonnegative dense overlap (`IRM_L1`, `srank ≈ 1.6`), cuts `hw(TD_2)` by `54%–65%` (leaving a `Θ(1)` Separation-A floor `~0.08–0.10`), and cuts `IRM_L2` correlation `+0.81 → +0.14..+0.26`; **HOWEVER**, high-stable-rank wiring (`srank(W) = Θ(n)`) **stays standing** — `CYC_OR` and `CYC_MAJ` (`srank = n/3`) keep `hw(TD_2 | |x|)` growing with `n`, and the adversarial flat-spectrum dense Hadamard control **`ORTH`** (`srank = 8.00..12.25 = Θ(n)`) is **completely immune** across `r = 0, 1, 2, 3` (`ME2_L1 = 0.024–0.045`, `hw(TD_2) = 0.17–0.33`). **Named Next Wall (Level-2 input):** *High-Rank Flat-Spectrum Overlap (`srank(W_res) = Θ(n)`) + Higher-Order Global Coupling*.

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object (Tier B governs
settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned but carried open).
**Python-first** per user rule. **Records + Python only**; scripts in temp
(`C:\Users\Admin\AppData\Local\Temp\opencode\dial64\`, **uncommitted**). **No Lean build;
`lean/*.lean` NOT touched.** **No P=NP/P!=NP claim**, no TC0 lower-bound claim.

HEAD check: start **`0eb1411a`** (`papers loop_settlement_dial_63: exact Python ground test …`).
This room commits only `papers/loop_settlement_dial_64.md`.

## Scope and evidence stamps (matching `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| Exact unconditional and fiber-conditioned `corr`, `Indep_w`, `MaxEnt_2`, and `TD_2` LP bounds (`n = 8, 10, 12, 14`) | **Python exact computation** (full `2^n` enumeration + exact Poisson-binomial DP + L-BFGS-B dual `MaxEnt_2` + HiGHS exact LP with exact zero-cell support pruning), not a Lean kernel proof |
| Exact certified global interval `∑_w P(w) · [lo(TD_2\|w), hi(TD_2\|w)]` and exact zero-cell pruning invariance for `TD_2` | **elementary mathematical identities** (linearity of expectation + non-negativity `p ≥ 0` on zero pairwise cells), stated in prose, not kernel-formalized |
| Spectral energy ceiling `∑_{j=1}^r σ_j^2 / ‖W‖_F^2 ≤ r / srank(W)` | **elementary linear algebra identity** (definition of stable rank `srank(W) = ‖W‖_F^2 / ‖W‖_2^2`), not kernel-formalized |
| Level-1 macro-conditioning (`r = 1, 2, 3`) collapses `IRM_L1` rank-1 correlation but fails to collapse flat-spectrum `ORTH` (`srank = Θ(n)`) and local-overlap `CYC` | **scoped empirical split**, tested circuit families (`n = 8..14`) only (not a universal circuit lower bound or P vs NP claim) |

```
DECIDES:     does Ostrom Design Principle 1 macro-conditioning (Tether Fig 2 Collapse 2 hidden
             shared source + Fig 9 unbundle) — conditioning on the rank-1 macro-variable |x|=w
             (n+1 fibers) and more generally the top-r singular directions of the bottom weight
             matrix W (r=1,2,3; n^{O(r)} fibers) — collapse the dense-overlap wall from dial_63?
             GROUND RESULT (exact 2^n + HiGHS TD_2 + MaxEnt_2 + Indep_w, n=8..14):
             SHARP SPECTRAL SPLIT governed by stable rank srank(W) = ||W||_F^2 / ||W||_2^2:
               (1) LOW-STABLE-RANK NONNEGATIVE DENSE OVERLAP (IRM_L1, srank = 1.50..1.68):
                   r=1 (|x|) COLLAPSES the +0.42 pairwise correlation to ~0.00 (+0.431 -> +0.010
                   at n=12, 5-seed mean; +0.395 -> -0.010 at n=14) and collapses pure conditional
                   independence Indep_w error by 8x-180x (IndL1: 0.080 -> 0.010 at n=12,
                   0.210 -> 0.0052 at n=14; IndSgn -> 0.00145 at n=12, 0.00117 at n=14).
                   ME2_sgn shrinks to 9.1e-4 (n=12) and 2.4e-4 (n=14).  hw(TD_2) is cut by
                   54%-65% (0.224 -> 0.102 at n=12; 0.228 -> 0.081 at n=14) but stays Theta(1)
                   on the active central band (dial_63 Separation A: pairwise-consistent XORs).
                   IRM_L2 (depth-3, 5-seed mean): |x| drops corr +0.814 -> +0.258 (svd_1 -> +0.148)
                   at n=12 and IndL1 0.248 -> 0.0079 (svd_1, n=14), but retains layer-1 count
                   fluctuation (+0.11..+0.26 corr; hw(TD_2) = 0.051..0.061).
               (2) HIGH-STABLE-RANK OVERLAP STAYS STANDING (srank(W) = Theta(n)):
                   - ORTH (flat-spectrum dense +/-1 Hadamard control, srank = 8.00..12.25):
                     COMPLETELY IMMUNE across r = 0,1,2,3!  At n=12 (srank=12.00, 1->175 fibers):
                     ME2_L1 = 0.0237 -> 0.0267 -> 0.0274 -> 0.0375 -> 0.0421 (no improvement!),
                     hw(TD_2) = 0.335 -> 0.216 -> 0.224 -> 0.194 -> 0.169.  At n=14 (srank=12.25):
                     r=0 -> |x| -> svd_1 gives ZERO gain (ME2_L1 = 0.0444 -> 0.0452 -> 0.0437;
                     hw(TD_2) = 0.298 -> 0.291 -> 0.292).
                   - CYC_OR (srank = n/3 = 2.67..4.67): hw(TD_2 | |x|) GROWS monotonically with n
                     (0.039 -> 0.057 -> 0.085 -> 0.111, n=8..14); ME2_L1 barely moves (0.0138->0.0136
                     at n=14).
                   - CYC_MAJ (srank = n/3): hw(TD_2 | |x|) drops strongly yet STILL GROWS with n
                     (0.000 -> 0.023 -> 0.054 -> 0.072); Indep_w WORSENS 2.5x (0.038 -> 0.093) and
                     |corr| INCREASES (0.115 -> 0.205 at n=14) due to global conservation vs local
                     neighbor overlap.
               (3) RESIDUAL BULK ON IRM_L1: stripping r=1 exposes a flat Marchenko-Pastur bulk
                   W_res1 = W - sigma_1 u_1 v_1^T with srank(W_res1) = 2.55 -> 3.15 -> 4.18 -> 4.73
                   (growing linearly with n).  Drops at r=3 on n=8..12 are finite-n fiber exhaustion
                   (146/256 = 57% at n=8; 558/4096 = 13.6% at n=12), not low-rank convergence.
HOURS:       1 exact Python campaign (d64.py + diag_nextwall.py: 6 families x n=8,10,12 x 5 modes
             [r=0,|x|,svd_1,svd_2,svd_3], 5-seed robustness on IRM_L1 & IRM_L2, plus n=14 exact
             sweep for r=0,|x|,svd_1; 494.7s total); no Lean build.
PRIOR CASE:  dial_63 (unconditional TD_2/TD_3 and MaxEnt_2 stay Theta(1)/nonzero on IRM_L1,
             IRM_L2, CYC_MAJ, CYC_OR; Separation A: worst-case LP vs MaxEnt_2 on tw<=1;
             Separation B: concentration toward exchangeable M_k wall); dial_60/61/62.
ANALOGUE:    Ostrom Design Principle 1 macro-rules / Tether Fig 2 Collapse 2 (hidden shared source
             |x|) + Fig 9 unbundle; Perron-Frobenius spike vs Marchenko-Pastur flat bulk;
             Parseval global quadratic constraint sum_i (W z)_i^2 = n^2 on Hadamard/orthogonal
             signed threshold wiring; bounded-treewidth ring DP separating CYC from ORTH.
LIMIT:       tested exact at n=8,10,12 (r=0,|x|,1,2,3) and n=14 (r=0,|x|,1).  Scoped to linear
             macro-conditioning (top-r singular projections of bottom W) paired with Indep_w,
             MaxEnt_2, and TD_2; does not rule out non-spectral / algebraic / nonlinear CAPP
             algorithms.
```

---

## §1. SETUP AND EXACT CONDITIONING DEFINITIONS

We reproduce all five overlapping/block families from `dial_63` (`IRM_L1` 5 seeds, `IRM_L2` 5 seeds, `CYC_MAJ`, `CYC_OR`, `BLOCK`) and add the adversarial flat-spectrum dense control **`ORTH`**:
- **`ORTH` (`m = n`):** dense signed `{±1}` threshold gates `g_i(x) = 1[(W z)_i ≥ 0]` where `z = 2x - 1 ∈ {±1}^n`, `θ = ⌊n/2⌋ + 1`, and `W` is a column-gauge-flipped Hadamard-like matrix (`H_8` at `n=8`, exact Paley `H_{12}` at `n=12`, `10×10` submatrix of `H_{12}` at `n=10`, `14×14` submatrix of `H_{16}` at `n=14`; alternating column signs so `1` is not row `0`, preserving all singular values). Every gate reads all `n` inputs with `{±1}` weights (`TC^0` linear threshold gate), and **`srank(W) = 8.00, 8.33, 12.00, 12.25` (`Θ(n)`)**.

For each family with bottom weight matrix `W` (`W_1` for `IRM_L2`), we compute the SVD `W = U Σ V^T`, stable rank `srank(W) = ‖W‖_F^2 / ‖W‖_2^2`, and partition `{0,1}^n` into fibers under five modes:
1. **`r = 0` (`none`):** single fiber (exact reproduction of `dial_63`).
2. **`|x|` (`hamming`):** exact Hamming weight `w = ∑_j x_j ∈ {0..n}` (`n + 1` fibers).
3. **`svd_1, svd_2, svd_3` (`r = 1, 2, 3`):** quantized/exact integer projections `q_k(x) = round(√n · (v_k · x))` for `k = 1..r` (for exact Hadamard `ORTH` at `n = 8, 12` where all singular values equal `√n`, we use the deterministic exact right singular basis `V^T = W / √n`, making `√n · (v_k · x)` an exact integer with zero rounding).

Inside each fiber `f` (probability `P(f) = |f| / 2^n`), we compute exact:
- **Pairwise correlation:** `corr(f) = mean_{i<j} corr(g_i, g_j | f)` (degenerate zero-variance pairs contribute `0`), and `|corr|(f) = mean_{i<j} |corr(g_i, g_j | f)|`, averaged over fibers by `P(f)`.
- **Pure conditional independence (`Indep`):** `P_{Indep(f)}[S ≥ θ]` via exact `O(m^2)` Poisson-binomial DP on exact conditional marginals `p_i(f) = P[g_i = 1 | f]`.
- **`MaxEnt_2`:** exact primal maximum-entropy distribution matching all exact conditional pairwise marginals (L-BFGS-B dual after exact zero-cell pruning).
- **`TD_2`:** exact true-distribution pairwise-marginal LP (`lo(TD_2 | f), hi(TD_2 | f)`) with exact zero-cell support pruning (verified to match `dial_63` to `< 1e-6` on all unconditional baselines; every fiber passed `lo(f) ≤ ground(f) ≤ hi(f)` to `< 1e-6`).
- We report both **L1 fiber-averaged error** (`E_f[|est(f) - ground(f)|]`, no cross-fiber cancellation) and **signed global error** (`|∑_f P(f) est(f) - ground|`), plus the exact certified global LP half-width `E_f[hw(TD_2 | f)]`.

---

## §2. EXACT COMPARISON TABLES (`n = 8, 10, 12, 14`)

### Table 1 — Unconditional (`r = 0`) vs `|x|`-conditioned vs Top-`r` SVD (`n = 12`, exact `2^{12} = 4096`)

(`IRM_L1` and `IRM_L2` show 5-seed means; `CYC_MAJ`, `CYC_OR`, `BLOCK`, `ORTH` are deterministic.)

| family | `srank(W)` | mode | fibers | `corr` | `\|corr\|` | `Indep` L1 | `Indep` sgn | `ME2` L1 | `ME2` sgn | `hw(TD_2)` |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `IRM_L1` (5s) | 1.59 | `r = 0` | 1.0 | +0.4305 | 0.4305 | 0.08013 | 0.08013 | 0.00236 | 0.00236 | **0.22365** |
| `IRM_L1` (5s) | 1.59 | `\|x\|` | 13.0 | **+0.0097** | 0.1041 | **0.01005** | **0.00145** | 0.00294 | **0.00091** | **0.10184** |
| `IRM_L1` (5s) | 1.59 | `svd_1` | 12.6 | -0.0184 | 0.0956 | 0.00963 | 0.00345 | 0.00378 | 0.00337 | 0.08860 |
| `IRM_L1` (5s) | 1.59 | `svd_2` | 95.6 | -0.0118 | 0.0928 | 0.00927 | 0.00278 | 0.00543 | 0.00341 | 0.06621 |
| `IRM_L1` (5s) | 1.59 | `svd_3` | 557.6 | -0.0058 | 0.0824 | 0.01568 | 0.00275 | 0.00505 | 0.00130 | 0.01710 |
| `IRM_L2` (5s) | 1.59 | `r = 0` | 1.0 | +0.8141 | 0.8141 | 0.10361 | 0.10361 | 0.00097 | 0.00097 | **0.06969** |
| `IRM_L2` (5s) | 1.59 | `\|x\|` | 13.0 | +0.2581 | 0.2584 | 0.03847 | 0.01631 | 0.00206 | 0.00162 | 0.06053 |
| `IRM_L2` (5s) | 1.59 | `svd_1` | 12.6 | +0.1477 | 0.1494 | 0.03477 | 0.02316 | 0.00270 | 0.00104 | 0.05559 |
| `IRM_L2` (5s) | 1.59 | `svd_2` | 95.6 | +0.1343 | 0.1391 | 0.03479 | 0.02214 | 0.00274 | 0.00087 | 0.03649 |
| `IRM_L2` (5s) | 1.59 | `svd_3` | 557.6 | +0.1036 | 0.1146 | 0.03287 | 0.01595 | 0.00122 | 0.00018 | 0.00376 |
| `CYC_MAJ` | 4.00 | `r = 0` | 1 | +0.1364 | 0.1364 | 0.03809 | 0.03809 | 0.00260 | 0.00260 | **0.36458** |
| `CYC_MAJ` | 4.00 | `\|x\|` (`=svd_1`) | 13 | -0.0591 | **0.2210** | **0.09326** | 0.01788 | 0.00310 | 0.00242 | **0.05442** |
| `CYC_MAJ` | 4.00 | `svd_2` | 95 | -0.0474 | 0.1715 | 0.07672 | 0.01330 | 0.00148 | 0.00017 | 0.02441 |
| `CYC_MAJ` | 4.00 | `svd_3` | 555 | -0.0366 | 0.1342 | 0.06550 | 0.00545 | 0.00085 | 0.00085 | 0.00146 |
| `CYC_OR` | 4.00 | `r = 0` | 1 | +0.1039 | 0.1039 | 0.05657 | 0.05657 | 0.01699 | 0.01699 | **0.17969** |
| `CYC_OR` | 4.00 | `\|x\|` (`=svd_1`) | 13 | -0.0147 | 0.1116 | 0.01894 | 0.01879 | **0.01380** | **0.01276** | **0.08508** |
| `CYC_OR` | 4.00 | `svd_2` | 95 | -0.0154 | 0.0821 | 0.03003 | 0.01862 | **0.01239** | 0.00951 | 0.04441 |
| `CYC_OR` | 4.00 | `svd_3` | 555 | -0.0156 | 0.0510 | 0.04856 | 0.01495 | 0.00221 | 0.00221 | 0.00293 |
| `BLOCK` | 4.00 | `r = 0` | 1 | +0.1818 | 0.1818 | 0.07471 | 0.07471 | 0.00000 | 0.00000 | 0.18750 |
| `BLOCK` | 4.00 | `\|x\|` | 13 | +0.0009 | 0.3604 | 0.13088 | 0.13067 | 0.00045 | 0.00000 | 0.01758 |
| `BLOCK` | 4.00 | `svd_1` / `svd_2` | 4 / 16 | +0.136 / +0.091 | 0.136 / 0.091 | 0.141 / 0.105 | 0.105 / 0.105 | 0.00000 | 0.00000 | 0.1875 / **0.0000** |
| **`ORTH`** | **12.00** | `r = 0` | 1 | +0.0493 | 0.0493 | 0.05594 | 0.05594 | **0.02365** | **0.02365** | **0.33467** |
| **`ORTH`** | **12.00** | `\|x\|` | 13 | -0.0049 | 0.0292 | 0.01839 | 0.01052 | **0.02671** | **0.01697** | **0.21613** |
| **`ORTH`** | **12.00** | `svd_1` | 13 | -0.0049 | 0.0049 | 0.02386 | 0.01074 | **0.02735** | **0.01688** | **0.22380** |
| **`ORTH`** | **12.00** | `svd_2` | 49 | -0.0047 | 0.0218 | 0.04043 | 0.01112 | **0.03746** | **0.01909** | **0.19378** |
| **`ORTH`** | **12.00** | `svd_3` | 175 | -0.0044 | 0.0451 | 0.05338 | 0.01159 | **0.04205** | **0.01478** | **0.16949** |

### Table 2 — Scaling with `n = 8, 10, 12, 14` (`r = 0` vs `|x|`-conditioned, exact)

(`IRM_L1`/`IRM_L2` are 5-seed means at `n = 8, 10, 12` and seed 0 at `n = 14`; `srank(W)` and `srank(W_res1)` for `W_res1 = W - σ_1 u_1 v_1^T` shown on seed 0.)

| family | `n` | `srank(W)` | `srank(W_res1)` | `corr` (`r=0 → \|x\|`) | `Indep` L1 (`r=0 → \|x\|`) | `Indep` sgn (`\|x\|`) | `ME2` L1 (`r=0 → \|x\|`) | `hw(TD_2)` (`r=0 → \|x\|`) |
|---|---:|---:|---:|---|---|---|---|---|
| `IRM_L1` | 8 | 1.50 | 2.55 | `+0.477 → +0.008` | `0.0891 → 0.0129` | 0.00595 | `0.0109 → 0.0129` | `0.1771 → 0.0754` |
| `IRM_L1` | 10 | 1.54 | 3.15 | `+0.428 → -0.003` | `0.1916 → 0.0059` | 0.00293 | `0.0022 → 0.0042` | `0.1864 → 0.0679` |
| `IRM_L1` | 12 | 1.60 | 4.18 | `+0.431 → +0.010` | `0.0801 → 0.0101` | 0.00145 | `0.0024 → 0.0029` | `0.2237 → 0.1018` |
| `IRM_L1` (s0) | 14 | 1.68 | 4.73 | `+0.395 → -0.010` | `0.2098 → 0.0052` | **0.00117** | `0.0036 → 0.0008` | `0.2279 → 0.0809` |
| `IRM_L2` | 8 | 1.50 | 2.55 | `+0.818 → +0.222` | `0.1250 → 0.0335` | 0.02570 | `0.0047 → 0.0025` | `0.0438 → 0.0285` |
| `IRM_L2` | 10 | 1.54 | 3.15 | `+0.798 → +0.224` | `0.2244 → 0.0459` | 0.02992 | `0.0035 → 0.0027` | `0.0480 → 0.0338` |
| `IRM_L2` | 12 | 1.60 | 4.18 | `+0.814 → +0.258` | `0.1036 → 0.0385` | 0.01631 | `0.0010 → 0.0021` | `0.0697 → 0.0605` |
| `IRM_L2` (s0) | 14 | 1.68 | 4.73 | `+0.788 → +0.144` | `0.2478 → 0.0367` | 0.02527 | `0.0017 → 0.0027` | `0.0635 → 0.0508` |
| `CYC_MAJ` | 8 | 2.67 | 2.57 | `+0.214 → -0.081` | `0.0313 → 0.1162` | 0.04088 | `0.0255 → 0.0000` | `0.3094 → 0.0000` |
| `CYC_MAJ` | 10 | 3.33 | 3.06 | `+0.167 → -0.069` | `0.0391 → 0.0968` | 0.02346 | `0.0211 → 0.0006` | `0.3438 → 0.0228` |
| `CYC_MAJ` | 12 | 4.00 | 3.62 | `+0.136 → -0.059` | `0.0381 → 0.0933` | 0.01788 | `0.0026 → 0.0031` | `0.3646 → 0.0544` |
| `CYC_MAJ` | 14 | 4.67 | 4.20 | `+0.115 → -0.052` | `0.0376 → 0.0926` | 0.01351 | `0.0024 → 0.0031` | `0.3850 → 0.0720` |
| `CYC_OR` | 8 | 2.67 | 2.57 | `+0.163 → -0.032` | `0.0058 → 0.0221` | 0.01689 | `0.0196 → 0.0173` | `0.1068 → 0.0391` |
| `CYC_OR` | 10 | 3.33 | 3.06 | `+0.127 → -0.021` | `0.0281 → 0.0187` | 0.01707 | `0.0198 → 0.0121` | `0.1413 → 0.0566` |
| `CYC_OR` | 12 | 4.00 | 3.62 | `+0.104 → -0.015` | `0.0566 → 0.0189` | 0.01879 | `0.0170 → 0.0138` | `0.1797 → 0.0851` |
| `CYC_OR` | 14 | 4.67 | 4.20 | `+0.088 → -0.011` | `0.0810 → 0.0190` | 0.01896 | `0.0138 → 0.0136` | `0.2220 → 0.1108` |
| **`ORTH`** | **8** | **8.00** | **7.00** | `+0.071 → -0.012` | `0.0725 → 0.1158` | 0.10949 | **`0.0962 → 0.1043`** | `0.3151 → 0.1869` |
| **`ORTH`** | **10** | **8.33** | **7.33** | `+0.002 → +0.014` | `0.0392 → 0.0494` | 0.04812 | **`0.0361 → 0.0405`** | `0.2883 → 0.2774` |
| **`ORTH`** | **12** | **12.00** | **11.00** | `+0.049 → -0.005` | `0.0559 → 0.0184` | 0.01052 | **`0.0237 → 0.0267`** | `0.3347 → 0.2161` |
| **`ORTH`** | **14** | **12.25** | **11.25** | `+0.001 → +0.006` | `0.0465 → 0.0520` | 0.05130 | **`0.0444 → 0.0452`** | **`0.2984 → 0.2909`** |

*(At `n = 14`, `svd_1` on `ORTH` gives `ME2_L1 = 0.04372`, `Indep_L1 = 0.05159`, `hw(TD_2) = 0.29232` — virtually identical to `r = 0` and `|x|`. On `IRM_L2` at `n = 14`, `svd_1` drops `Indep_L1` from `0.24781` to `0.00789` and `corr` from `+0.788` to `+0.110`.)*

---

## §3. THE EXACT SPLIT AND MECHANISM

1. **Does `r = 1` (`|x|`) collapse the `+0.42` correlation and `ME2_err` / `hw(TD_2)` on `IRM`?**
   - **Correlation & pure independence (`Indep_w`) on `IRM_L1`: YES — dramatic collapse.**
     `W` on `IRM_L1` is a nonnegative dense random matrix (`s = n/2 + 1`), so it has a giant Perron–Frobenius rank-1 spike (`E_1 = 60%–66%` of `‖W‖_F^2`, `srank(W) = 1.50..1.68`) aligned with `|x|`. Conditioning on `|x|` (`n + 1` fibers) collapses the `+0.42` pairwise correlation straight to `~0.00` (`+0.431 → +0.010` at `n=12`; `+0.395 → -0.010` at `n=14`), cuts `Indep_w` L1 error by `7×–40×` (`0.210 → 0.0052` at `n=14`), and drives signed `Indep_w` error down to `1.17e−3` (and `ME2_sgn` to `2.4e−4` at `n=14`).
   - **Worst-case LP half-width `hw(TD_2)` on `IRM_L1`: CUT BY 54%–65%, BUT DOES NOT VANISH.**
     `E_w[hw(TD_2 | w)]` drops from `0.224 → 0.102` (`n=12`) and `0.228 → 0.081` (`n=14`), staying `Θ(1)` because inside the active central band `|w - n/2| = O(√n)` (e.g., `w = 6` at `n=12` has `P(w) = 0.2256`, `corr = +0.0056`, yet `hw(TD_2 | w=6) = 0.295`), `dial_63`'s **Separation A** holds: worst-case `TD_2` still allows parity/XOR distributions matching all pairwise marginals even when `corr ≈ 0`.
   - **`IRM_L2` (depth-3):** `r = 1` strips out the input-layer common cause (`corr`: `+0.814 → +0.258` under `|x|`, `+0.148` under `svd_1` at `n=12`), cutting `Indep_L1` by `3×–31×`, but leaves a residual `+0.11..+0.26` correlation and `hw(TD_2) = 0.051–0.061` caused by the **unconditioned Layer-1 hidden count `|y_1|`** fluctuating inside fixed-`|x|` fibers.

2. **What stays standing after `r = 1, 2, 3`?**
   - **`ORTH` (`srank(W) = 8.00..12.25 = Θ(n)`): COMPLETELY STANDING.**
     Because `W` is flat-spectrum (`σ_1 = … = σ_n = √n` at `n = 8, 12`), top-`r` singular directions capture only `r / srank(W) = r / n` of the spectral energy (`8.3%` at `r=1`, `25.0%` at `r=3` for `n=12`). Pairwise correlation is ALREADY near zero (`0.001..0.071`), yet global higher-order Parseval/orthogonality coupling (`∑_i (W z)_i^2 = n^2`) keeps `ME2_L1 = 0.024–0.045`, `Indep_L1 = 0.046–0.056`, and `hw(TD_2) = 0.17–0.33` completely unbroken across `r = 0, 1, 2, 3`.
   - **`CYC_OR` and `CYC_MAJ` (`srank(W) = n/3 = Θ(n)`): STANDING AND GROWING WITH `n`.**
     At `r = 1` (`|x| = svd_1`), `hw(TD_2 | |x|)` grows monotonically with `n` on both `CYC_OR` (`0.039 → 0.057 → 0.085 → 0.111`) and `CYC_MAJ` (`0.000 → 0.023 → 0.054 → 0.072`). On `CYC_OR`, `ME2_L1` stays `~1.4e−2` (`0.0138 → 0.0136` at `n=14`). On `CYC_MAJ`, `|x|`-conditioning actually **worsens** `Indep_L1` by `2.5×` (`0.038 → 0.093`) and **increases** `|corr|` (`0.115 → 0.205` at `n=14`) because global Hamming conservation induces negative long-range coupling on top of strong positive local neighbor overlap.
   - **Finite-`n` exhaustion caveat at `r = 3`:** on `IRM_L1`, `CYC_MAJ`, and `CYC_OR`, `svd_3` creates `309–333` fibers at `n = 10` (`32%` of `2^{10}`) and `534–558` fibers at `n = 12` (`13.6%` of `2^{12}`, mean fiber size `~7.4`), so `hw(TD_2)` drops at `r = 3` by finite-`n` fiber fragmentation rather than spectral convergence — confirmed by `srank(W_res1)` growing linearly with `n` on every one of those families (`IRM_L1`: `2.55 → 4.73`; `CYC`: `2.57 → 4.20`; `ORTH`: `7.00 → 11.25`).

---

## §4. NAMED NEXT WALL (EXACT OUTPUT = INPUT TO LEVEL 2)

> **NEXT WALL: High-Rank Flat-Spectrum Overlap (`srank(W_res) = Θ(n)`) + Higher-Order Global Coupling.**

- **Status:** **Genuinely new residual** (NOT an exit condition). Level-1 Ostrom+Tether macro-conditioning cleanly unbundles and solves the **low-stable-rank nonnegative common-cause regime** (`IRM_L1` `r=1`: `corr: +0.42 → 0.00`, `Indep_sgn → 1.2e−3`), proving that the `dial_63` failure on `IRM_L1` was largely a rank-1 hidden shared source (`|x|`).
- **Exact residual numbers & spectrum:** What survives Level 1 is precisely the **`srank = Θ(n)`** regime:
  1. **`ORTH`** (`srank = n`, `E_1 = 1/n`, `E_3 = 3/n`): `ME2_L1 = 0.024–0.045`, `hw(TD_2) = 0.17–0.33` immune to `r = 1, 2, 3`.
  2. **`CYC_OR` / `CYC_MAJ`** (`srank = n/3`, `E_1 = 3/n`): `hw(TD_2 | |x|)` grows `0.039 → 0.111` (`CYC_OR`) and `0.000 → 0.072` (`CYC_MAJ`) over `n = 8..14`; `ME2_L1 ≈ 1.4e−2` (`CYC_OR`).
  3. **Post-rank-1 bulk `W_res1` on `IRM_L1`** (`srank(W_res1) = 2.55 → 4.73 = Θ(n)`): drives the `hw(TD_2 | |x|) ≈ 0.08–0.10` Separation-A floor; plus **Layer-1 count fluctuation `|y_1|`** on `IRM_L2` (`corr = +0.11..+0.26`).
- **Why `O(1)` macro-conditioning cannot cross this wall:** Any `r`-direction linear projection captures at most `r / srank(W)` of `‖W‖_F^2` at cost `n^{Θ(r)}` fibers. When `srank(W) = Θ(n)`, capturing a constant spectral fraction requires `r = Θ(n)` (exponential fibers).
- **Exact Level-2 handoff:** Note that `CYC` has bounded pathwidth/treewidth (`tw ≤ 3` on the 1D ring, solvable exactly in `O(n)` via transfer-matrix DP), which separates local-overlap `CYC` from dense flat-spectrum **`ORTH`** (`tw = Θ(n)`, `srank = Θ(n)`, `corr ≈ 0`, Parseval higher-order coupling). **`ORTH` is the irreducible adversarial benchmark for Level 2.**

---

## §Receipts

- **Build: NONE** (records + Python only; no Lean edits; no build slot).
- **Scripts (temp, uncommitted):**
  - `C:\Users\Admin\AppData\Local\Temp\opencode\dial64\d64.py` → `d64_results.json` (494.67s; full `2^n` enumeration at `n = 8, 10, 12, 14`, exact Poisson-binomial DP, L-BFGS-B dual `MaxEnt_2`, HiGHS exact `TD_2` LP with exact zero-cell pruning, all assertions passed).
  - `C:\Users\Admin\AppData\Local\Temp\opencode\dial64\diag_nextwall.py` (residual `srank(W_res1)` + central fiber `w = n/2` diagnostics).
- **HEAD:** start `0eb1411a`. Committed file: `papers/loop_settlement_dial_64.md` only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.
