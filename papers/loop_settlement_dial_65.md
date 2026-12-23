# Loop settlement_dial_65: EQUIDISTANT WHITE-BOX SWEEP ON PIECE 3 — 6 geometric/algebraic white-box families (`F1`–`F6`) using exact `(W_1, b_1, W_2, b_2, w_3, b_3)` on flat-spectrum, high-stable-rank, dense-overlap depth-3 threshold circuits (`ORTH`, `CYC_MAJ`, `CYC_OR`, plus `IRM` contrast) at `n = 8, 10, 12, 14` (plus `n = 16` sign-crossing / Sylvester rebound check). Verdict: **MIXED / SHARP TWO-WALL SEPARATION (SCOPED NEGATIVE FOR UNIVERSAL POLY-TIME WHITE-BOX CLOSURE)** — `CYC_MAJ` **PAYS** (`F1`/`F3`/`F4`/`F5` all vanish to `< 10^{-3}` by `n = 14, 16`), whereas **NO single tested white-box family vanishes uniformly across `ORTH` AND `CYC_OR`**: analytical moment-propagation (`F1`, `F2`, `F3`, `F4`) hits a **permanent growing `Θ(1)` Layer-2 Gaussian-closure wall** on `CYC_OR` (`0.221 → 0.270 → 0.284` even with 100% exact discrete Layer-1 `(m_1, C_1)`), continuous relaxations (`F1`, `F3`, `F5`) hit a **persistent discrete-vs-Gaussian lattice gap** on Sylvester Walsh-Hadamard `ORTH` (`H_8: 0.108`, `H_{12}: 0.055`, rebounding to `H_{16}: 0.081` because orthogonal rows are uncorrelated in `N(0, I_n)` yet correlated on `{±1}^n`), `F4` (exact discrete CF) cuts the `ORTH` lattice gap by 2×–16× (`0.045, 0.003, 0.022`) without escaping `CYC_OR`, `F6` (spectral sketch) pays on low-rank `IRM` (`0.000–0.017`) but breaks on flat-spectrum `ORTH` (`0.12–0.29`), and `F2` (`tanh(β u)` MF/TAP) diverges as `β → ∞` (`0.08–0.47`).

Scope: **carried-blocker side-investigation** into Piece 3 of the depth-3 TC0 object (Tier B
governs settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned but carried open).
**Python-first** per user rule. **Records + Python only**; scripts in temp
(`C:\Users\Admin\AppData\Local\Temp\opencode\dial65\`, **uncommitted**). **No Lean build;
`lean/*.lean` NOT touched.** **No P=NP/P!=NP claim**, no TC0 lower-bound claim.

HEAD check: start **`0eb1411a`** (`papers loop_settlement_dial_63: exact Python ground test …`).
This room commits only `papers/loop_settlement_dial_65.md`.

## Scope and evidence stamps (matching `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| Exact `2^n` ground `P[C(x) = 1]`, layer moments `(m_1, C_1, m_2, C_2)`, and exact evaluations of `F1`–`F4`, `F6` at `n = 8, 10, 12, 14` (and `n = 16` check) | **Python exact computation** (full `2^n` enumeration), not a Lean kernel proof |
| `F5` continuous volume proxy (`[-1,1]^n`, `[-√3,√3]^n`, `N(0, I_n)`, sphere `‖x‖ = √n`) | **Python seeded Monte Carlo** (`N = 200,000`, standard error `< 0.0011`), not exact `#P` polytope volume |
| Exact `O(n)` discrete characteristic-function inversion identity (`F4`) achieving `m_1, C_1` error `0.0000` for `K ≥ 8` | **elementary mathematical identity** (`sign(k) = (1/π) ∫_0^π sin(kt) cot(t/2) dt` for nonzero integer `k`) verified numerically against `2^n` ground |
| No single tested white-box family vanishes uniformly across `ORTH` and `CYC_OR` | **scoped negative**, tested families (`F1`–`F6`) and instances (`n = 8..16`) only (not a universal circuit lower bound or P vs NP claim) |

```
DECIDES:     when we abandon black-box / output-distribution summaries (dial_49, 50, 62, 63)
             and use the exact weight matrices (W_1, b_1, W_2, b_2, w_3, b_3) directly via 6
             genuinely distinct WHITE-BOX geometric/algebraic families (F1 Sheppard/arcsine,
             F2 tanh(beta u) MF/TAP, F3 Goemans-Williamson angles, F4 exact discrete CF
             factorization, F5 continuous polytope/Gaussian-ball volume, F6 spectral/split-cube
             sketch), does any family achieve vanishing error (-> 0 as n grows) on Piece 3
             (flat-spectrum ORTH, high-stable-rank CYC_MAJ, CYC_OR)?
             GROUND RESULT (exact 2^n at n=8,10,12,14 + n=16 check):
               - CYC_MAJ PAYS: F1(shep) = 0.0262 -> 0.0130 -> 0.0040 -> 0.0002 -> 0.0004 (n=8..16);
                 F3, F4(K=32), and F5(gauss) all vanish similarly (< 5e-3 by n=14,16).
               - NO SINGLE FAMILY PAYS UNIFORMLY ACROSS ORTH + CYC_OR:
                 * Wall A (Discrete-vs-Gaussian lattice gap on ORTH): F5(gauss) = 0.108 -> 0.059
                   -> 0.055 -> 0.031 -> 0.081 (rebounds on Sylvester H_16!); F1(shep) tracks it
                   closely (0.097 -> 0.073 -> 0.051 -> 0.031 -> 0.077). F4(K=32) eliminates
                   Layer-1 lattice error (m1_err=0, C1_err=0) and cuts ORTH error 2x-16x
                   (0.045, 0.073, 0.003, 0.031, 0.022) but leaves Layer-2 higher-order residual.
                 * Wall B (Layer-2 Gaussian-closure gap on CYC_OR): F1, F2, F3, AND F4 ALL hit
                   a permanent GROWING Theta(1) wall (0.221 -> 0.265 -> 0.258 -> 0.270 -> 0.284)
                   even with 100% exact Layer-1 (m1, C1), because Layer-2 3-AND is small-fan-in
                   and skewed (permanent m2_linf = 0.3658). F5(gauss) avoids Wall B (~0.01) by
                   evaluating the exact nonlinear Layer 2 on N(0,I_n).
                 * Wall C (Flat-spectrum truncation on ORTH): F6 pays on low-rank IRM (sr~1.6,
                   err 0.000-0.017) but fails on flat-spectrum ORTH (sr=n, err 0.12-0.29).
                 * Wall D (Homotopy susceptibility collapse): F2 MF/TAP fails at large beta
                   (0.08-0.47 at beta=8) across all 4 instances.
HOURS:       1 exact Python campaign (d65.py: 4 instances x 4 sizes n=8..14 x 6 families x
             equidistant grids, 5.2s total; plus check_signs_n16.py at n=8..16, ~3s); no Lean.
PRIOR CASE:  dial_49 (global moment LP M_k); dial_60/61 (read-layer exchangeability defect);
             dial_62 (13 poly-range black-box states fail on general d=3 IRM); dial_63
             (Sherali-Adams / Kikuchi k=2,3 local-marginal LP stays Theta(1) on IRM/CYC).
ANALOGUE:    Sheppard (1899) arcsine law & Edgeworth cumulant expansion; TAP/Onsager reaction
             in spin glasses; Goemans-Williamson / Charikar hyperplane rounding; Gil-Pelaez
             characteristic-function inversion; continuous polytope vs lattice counting;
             Parseval / Walsh-Hadamard 4-way algebraic dependencies on {-1,+1}^n.
LIMIT:       exact enumeration at n=8..16; F5 uses 200k MC samples (SE < 1.1e-3); scoped to
             the 6 tested white-box families on the 4 depth-3 instances. Does not rule out
             hybrid discrete-CF + non-Gaussian Layer-2 closure or non-tested white-box methods.
```

---

## §1. TEST INSTANCES (DEPTH-3 `THR ∘ THR ∘ THR`, ZERO-TIE `±1` ENCODING)

All four instances are depth-3 threshold circuits `x ∈ {±1}^n → s_1 = sign(W_1 x + b_1) → s_2 = sign(W_2 s_1 + b_2) → 1[w_3 · s_2 + b_3 > 0]` with odd-integer pre-activations (zero ties on `{±1}^n`, verified by assertion) and nontrivial acceptance probabilities away from `0.5`:

| Instance | Layer 1 `(W_1, b_1)` | `sr(W_1)` (`n=8..14`) | Layer 2 `(W_2, b_2)` | Top | Exact ground (`n=8, 10, 12, 14`) |
|---|---|---:|---|---|---|
| **`ORTH`** | Exact orthogonal `W_1 W_1^T = d I_n`: Sylvester `H_8`, Paley conf. `C_{10}`, Paley `H_{12}`, Paley conf. `C_{14}` (`H_{16}` at `n=16`); `b_1 = -1` (even `d`), `0` (odd `d`) | **8.00, 10.00, 12.00, 14.00** (100% flat) | Dense cyclic Maj (`s_2 = n/2+1`, `b_{01} = s_2/2+1`) | Maj (`θ=n/2+1`) | `0.25000, 0.32715, 0.22119, 0.31879` (`0.25684` at `n=16`) |
| **`CYC_MAJ`** | Cyclic Maj (`s=3, b_{01}=2`) | `2.67, 3.33, 4.00, 4.67` (`n/3`) | Cyclic Maj (`s=3, b_{01}=2`) | Maj (`θ=n/2+1`) | `0.39453, 0.41602, 0.43115, 0.43970` (`0.44417` at `n=16`) |
| **`CYC_OR`** | Cyclic OR (`s=3, b_{01}=1`) | `2.67, 3.33, 4.00, 4.67` (`n/3`) | Cyclic 3-AND (`s=3, b_{01}=3`) | Maj (`θ=n/2+1`) | `0.73047, 0.79395, 0.80249, 0.82819` (`0.85466` at `n=16`) |
| **`IRM`** | Exact `dial_62`/`63` `IRM_L2`: random `(n/2+1)`-subsets (seed 0) | `1.50, 1.54, 1.60, 1.68` (`O(1)` spiked) | Random `(n/2+1)`-subsets (seed 2) | Maj (`θ=n/2+1`) | `0.48828, 0.25293, 0.49390, 0.27246` (`0.49260` at `n=16`) |

---

## §2. EXACT COMPARISON TABLE (`family × instance × n`, `|estimate − ground|`)

All values exact from `d65.py` (`d65_results.json`), showing the representative / best equidistant parameter per family alongside the full parameter-grid behavior and runtime complexity class (`m = n`).

### Table 1 — Summary comparison across all 6 white-box families (`|est − ground|`)

| Family (grid point) | Complexity | Instance | `n = 8` | `n = 10` | `n = 12` | `n = 14` | `n = 16` (check) | Scaling trend |
|---|---|---|---:|---:|---:|---:|---:|---|
| **F1** Sheppard (`sheppard`) | `O(n^3)` | `ORTH` | 0.09670 | 0.07283 | 0.05107 | 0.03088 | **0.07739** | **Non-monotone / rebounds on `H_{16}`** |
| **F1** Edgeworth (`edgeworth`) | `O(n^3)` | `ORTH` | 0.09337 | 0.07283 | 0.04888 | 0.03088 | — | Marginal gain (`≤ 0.003`) over Sheppard |
| **F1** Sheppard (`sheppard`) | `O(n^3)` | `CYC_MAJ` | 0.02616 | 0.01296 | 0.00395 | **0.00018** | **0.00043** | **PAYS (`→ 0`, `m`-dep. CLT)** |
| **F1** Sheppard (`sheppard`) | `O(n^3)` | `CYC_OR` | 0.22126 | 0.26529 | 0.25774 | 0.26960 | **0.28388** | **FAILS (`Θ(1)` growing)** |
| **F1** Sheppard (`sheppard`) | `O(n^3)` | `IRM` | 0.04414 | 0.05243 | 0.03113 | 0.02828 | 0.02081 | Slow decay (`~O(1/√n)`) |
| **F2** TAP (`β = 1.0`) | `O(n^3)` | `ORTH` | 0.09058 | 0.07206 | 0.05952 | 0.02060 | — | Sensitive to `β`; `β=4,8` → `0.16–0.26` |
| **F2** TAP (`β = 4.0`) | `O(n^3)` | `ORTH` | 0.18139 | 0.24342 | 0.06217 | 0.15631 | — | **FAILS (`Θ(1)`, susceptibility collapse)** |
| **F2** TAP (`β = 1.0`) | `O(n^3)` | `CYC_MAJ` | 0.02215 | 0.01292 | 0.00800 | 0.00808 | — | `β=8`: `0.084–0.105` (**FAILS** as `β→∞`) |
| **F2** TAP (`β = 2.0`) | `O(n^3)` | `CYC_OR` | 0.23313 | 0.29322 | 0.30025 | 0.32448 | — | **FAILS (`Θ(1)` growing, `0.23–0.49`)** |
| **F2** TAP (`β = 1.0`) | `O(n^3)` | `IRM` | 0.04333 | 0.08844 | 0.02257 | 0.08037 | — | **FAILS (`β=4,8` → `0.13–0.27`)** |
| **F3** GW Angle (`α = 0.0`) | `O(n^3)` | `ORTH` | 0.09179 | 0.07102 | 0.04621 | 0.02960 | — | Tracks F1 (`α=1.0` erratic: `0.076` at `n=12`) |
| **F3** GW Angle (`α = 0.0..2.0`) | `O(n^3)` | `CYC_MAJ` | 0.02616 | 0.01296 | 0.00395 | **0.00018** | — | **PAYS** (equals F1 at `b_1=b_2=0`) |
| **F3** GW Angle (`α = 1.0`) | `O(n^3)` | `CYC_OR` | 0.36927 | 0.42831 | 0.43395 | 0.45765 | — | **FAILS (`Θ(1)` growing, all `α ≥ 0.21`)** |
| **F3** GW Angle (`α = 0.0`) | `O(n^3)` | `IRM` | 0.04414 | 0.04790 | 0.03113 | 0.02487 | — | Tracks F1 (`α=0.5,2.0` → `0.13–0.15`) |
| **F4** Exact CF (`K = 32`) | `O(K^2 n^3)` | `ORTH` | 0.04510 | 0.07283 | **0.00322** | 0.03088 | **0.02187** | **Cuts `H_n` error 2×–16×**; slow `~O(1/√n)` |
| **F4** Exact CF (`K = 32`) | `O(K^2 n^3)` | `CYC_MAJ` | 0.02686 | 0.01358 | 0.00452 | **0.00071** | **0.00006** | **PAYS (`→ 0`)** |
| **F4** Exact CF (`K = 32`) | `O(K^2 n^3)` | `CYC_OR` | 0.22440 | 0.26879 | 0.26156 | 0.27371 | **0.28824** | **FAILS (`Θ(1)` growing — exact L1 not enough!)** |
| **F4** Exact CF (`K = 32`) | `O(K^2 n^3)` | `IRM` | 0.04379 | 0.04389 | 0.03096 | 0.02222 | 0.02070 | Slow decay (`~O(1/√n)`) |
| **F5** Gauss ball (`N(0,I_n)`) | `O(N_{mc} n^2)`* | `ORTH` | 0.10800 | 0.05929 | 0.05467 | 0.03065 | **0.08098** | **FAILS on Sylvester `H_8, H_{16}` (lattice gap)** |
| **F5** Gauss ball (`N(0,I_n)`) | `O(N_{mc} n^2)`* | `CYC_MAJ` | 0.02718 | 0.02064 | 0.00894 | 0.00333 | 0.00432 | **PAYS (`→ 0`)** |
| **F5** Gauss ball (`N(0,I_n)`) | `O(N_{mc} n^2)`* | `CYC_OR` | 0.01149 | 0.02822 | 0.01150 | **0.00645** | 0.01404 | **SMALL (`~0.01`, avoids Wall B!)** |
| **F5** Gauss ball (`N(0,I_n)`) | `O(N_{mc} n^2)`* | `IRM` | **0.00096** | 0.00774 | **0.00006** | **0.00182** | **0.00133** | **PAYS (`< 0.008` everywhere)** |
| **F6** Joint SVD (`r = 4`) | `O(B^r n)`** | `ORTH` | 0.24219 | 0.11621 | 0.21924 | 0.17816 | — | **FAILS (`Θ(1)`, flat spectrum `sr=n`)** |
| **F6** Split-cube (`r = 4`) | `O(2^{n/2} n r)` | `ORTH` | 0.00000† | 0.11230 | 0.19434 | 0.12274 | — | **FAILS once `r < n/2` (`0.11–0.19`)** |
| **F6** Joint SVD (`r = 4`) | `O(B^r n)`** | `CYC_MAJ` | 0.01172 | 0.00488 | 0.00513 | 0.00494 | — | Small (`~0.005`), degrades at `r=2` (`0.06–0.09`) |
| **F6** Joint SVD (`r = 4`) | `O(B^r n)`** | `CYC_OR` | 0.02344 | 0.00293 | 0.07520 | 0.09485 | — | **FAILS (grows with `n` as `r/n → 0`)** |
| **F6** Joint SVD (`r = 4`) | `O(B^r n)`** | `IRM` | **0.00000** | **0.00098** | 0.00513 | 0.01709 | — | **PAYS on spiked low-rank `IRM` (`r=6`: `< 0.004`)** |

\* `F5`: randomized Monte Carlo proxy is `O(N_{mc} n^2)`; exact deterministic polytope volume is `#P`-hard.
\*\* `F6`: poly-time `O(B^r n)` for fixed `r` with `B`-bin quantization, or `O(2^{n/2} n r)` exact split-cube; `†` at `n=8`, `n/2=4 = r` is full rank.

### Table 2 — Layer-by-layer error diagnostics (`F1_shep` vs `F4_K32` vs Layer-1/Layer-2 Oracles)

`oracle_L1` = exact true `(m_1, C_1)` pushed through Sheppard at Layer 2 → Top; `oracle_L2` = exact true `(m_2, C_2)` pushed through normal CDF at Top.

| Instance | `n` | `oracle_L2` | `oracle_L1` | `F1_shep`: `(m1, C1, m2, C2)` | `F4_K32`: `(m1, C1, m2, C2)` | `var3` (`F4 / true`) |
|---|---:|---:|---:|---|---|---|
| `ORTH` (`H_8`) | 8 | 0.03736 | 0.04510 | `(0.0029, 0.0616, 0.0578, 0.1270)` | `(0.0000, 0.0000, 0.0032, 0.0341)` | `28.50 / 30.11` |
| `ORTH` (`C_{10}`) | 10 | 0.05750 | 0.07283 | `(0.0000, 0.0000, 0.0513, 0.0491)` | `(0.0000, 0.0000, 0.0513, 0.0491)` | `39.78 / 43.79` |
| `ORTH` (`H_{12}`) | 12 | 0.02130 | 0.00322 | `(0.0016, 0.0448, 0.0566, 0.1704)` | `(0.0000, 0.0000, 0.0033, 0.0737)` | `60.99 / 70.78` |
| `ORTH` (`C_{14}`) | 14 | 0.01465 | 0.03088 | `(0.0000, 0.0000, 0.0117, 0.0607)` | `(0.0000, 0.0000, 0.0117, 0.0607)` | `75.71 / 86.92` |
| `CYC_MAJ` | 14 | 0.00008 | 0.00071 | `(0.0000, 0.0185, 0.0000, 0.0118)` | `(0.0000, 0.0000, 0.0000, 0.0139)` | `44.48 / 43.31` |
| `CYC_OR` | 14 | 0.01657 | **0.27371** | `(0.0018, 0.0067, **0.3610**, 0.0680)` | `(0.0000, 0.0000, **0.3658**, 0.0690)` | `41.19 / 35.00` |
| `IRM` | 14 | 0.00174 | 0.02222 | `(0.0029, 0.0155, 0.0472, 0.0624)` | `(0.0000, 0.0000, 0.0377, 0.0501)` | `119.45 / 129.07` |

---

## §3. WHAT PAYS vs WHAT DOESN'T PAY — AND THE FOUR EXACT FAILING TERMS

### What PAYS (within scope)
1. **Symmetric local-dependency circuits (`CYC_MAJ`) PAY under `F1`, `F3`, `F4`, `F5`:**
   `F1(sheppard)` drops `0.02616 → 0.01296 → 0.00395 → 0.00018 → 0.00043` (`n = 8..16`), and `F4(K=32)` hits `0.00006` at `n = 16`. Why: `b_1 = b_2 = 0` enforces exact symmetry (`m_1 = m_2 = 0`), and finite band-width (`s = 3`) makes Layer 2 a 4-dependent stationary sequence whose sum obeys the `m`-dependent CLT with variance matched within `1.5%`.
2. **Exact discrete Layer-1 CF (`F4`) PAYS decisively over Gaussian `F1` on Hadamard `ORTH` (`H_8, H_{12}, H_{16}`):**
   `F4` achieves `m1_err = 0.0000, C1_err = 0.0000` in polynomial time (`K = 8` already exact!), slashing error on `H_8` (`0.0967 → 0.0451`), `H_{12}` (`0.0511 → 0.0032`), and `H_{16}` (`0.0774 → 0.0219`).
3. **Low-rank spiked circuits (`IRM`, `sr(W_1) ≈ 1.6`) PAY under `F5` (`< 0.008`) and `F6` (`r = 4, 6`: `0.000–0.017`).**

### What DOESN'T PAY — exact failing term for every failing family
1. **Wall A — Discrete-vs-Gaussian Lattice Gap on Sylvester Hadamard `ORTH` (breaks `F1`, `F3`, `F5`):**
   - *Direct answer to the F1 key question:* On `ORTH` with `W_1 W_1^T = n I_n`, the Gaussian orthant error **DOES NOT vanish monotonically** — `F5(gauss_ball)` is `0.1080` (`H_8`), `0.0547` (`H_{12}`), and **rebounds to `0.0810` on `H_{16}`** (`F1(shep)` rebounds `0.0511 → 0.0774`).
   - *Exact failing term:* Under `x ~ N(0, I_n)`, orthogonal rows `W_1 W_1^T = n I_n` produce **independent** Layer-1 gates (`C_1^{gauss}` diagonal). On `{±1}^n`, however, orthogonal rows of `H_{2^k}` are **uncorrelated (`E[u_i u_j] = 0`) yet strongly dependent** via discrete Parseval (`∑ (w_i · x)^2 = n^2` deterministically) and `GF(2)^k` 4-way character identities (`w_a · x + w_b · x + w_c · x + w_{a⊕b⊕c} · x ≡ 0 mod 4`), creating nonzero off-diagonal `C_{1,ij}` (`C1_frob = 0.0616` at `n=8`, `0.0448` at `n=12`) whenever `b_1 ≠ 0`, and 4-way higher-order orthant correlations even when `b_1 = 0` (`C_{10}, C_{14}`).
   - *Why Edgeworth (`F1_edge`) barely helps:* 4th-cumulant `O(1/n)` corrections move `F1` by `< 0.003` because the Sylvester resonance is a lattice/parity effect, not a smooth low-order cumulant perturbation.
2. **Wall B — Layer-2 Gaussian Pre-Activation Closure Gap on `CYC_OR` (breaks `F1`, `F2`, `F3`, AND `F4`):**
   - *Exact failing term:* `CYC_OR` has the **exact same `W_1, W_2` as `CYC_MAJ`**, differing only in thresholds (`OR` at Layer 1, `3-AND` at Layer 2). Even when `F4(K=32)` supplies **100% exact** discrete Layer-1 `(m_1, C_1)` (`m1_err = C1_err = 0.0000`), replacing the skewed small-fan-in (`s = 3`) Layer-2 pre-activation `u_2 = W_2 s_1 + b_2` by a Gaussian `N(μ_2, Σ_2)` produces a **permanent constant bias `m2_linf = 0.3658`** (`p_2^{est} = 0.567` vs `p_2^{true} = 0.750`) at every `n = 8..16`, driving top-gate error to **`0.221 → 0.265 → 0.258 → 0.270 → 0.284`** (`Θ(1)` growing). Meanwhile `F5(gauss_ball)` stays `~0.01` because it evaluates the exact nonlinear Layer 2 without Gaussian closure!
3. **Wall C — Flat-Spectrum Truncation Gap on `ORTH` (breaks `F6`):**
   - *Exact failing term:* On `ORTH`, all `n` singular values of `W_1` are equal (`sr(W_1) = n`), so any fixed-rank `r` SVD sketch discards `(n - r)/n → 1` of Frobenius energy, leaving `0.12–0.29` error for `joint_r2/r4/r6` and `0.11–0.19` for `split_r2/r4` once `r < n/2`. On `CYC_OR` (`sr(W_1) = n/3`), `joint_r4` error also grows `0.023 → 0.075 → 0.095`.
4. **Wall D — Homotopy Susceptibility Collapse as `β → ∞` (breaks `F2`):**
   - *Exact failing term:* In `F2`, small `β` (`0.5`) smears thresholds (`0.12–0.49` error), while large `β` (`4.0, 8.0`) concentrates `sech^2(β u)` on a `O(1/β)` sliver around `0`, causing linear-response TAP off-diagonal covariance `χ_i χ_j Σ_{ij}` to collapse onto naive diagonal MF (`TAP_b8 ≈ MF_b8`, error `0.08–0.47` across all 4 instances).

---

## §4. EXACT RESIDUAL (READY FOR NEXT TURN)

The sweep cleanly **splits the Piece 3 white-box obstruction into two orthogonal, individually solvable pieces that no single tested family solves simultaneously**:
1. **`F4` (exact discrete CF)** solves **Wall A (Layer-1 discrete lattice correlation)** in poly-time (`m1_err = C1_err = 0` on `H_n`), but fails **Wall B (non-Gaussian Layer-2 pre-activation)** on `CYC_OR` (`0.27–0.29` error) and still loses Layer-2 higher-order correlations on `ORTH` (`0.022–0.073`).
2. **`F5` (Gaussian-ball nonlinear evaluation)** solves **Wall B (exact nonlinear Layer-2)** on `CYC_OR` (`~0.01`) and `IRM` (`< 0.008`), but fails **Wall A (discrete-vs-Gaussian lattice gap)** on Sylvester `ORTH` (`H_8: 0.108`, `H_{16}: 0.081`).

**Exact residual question for the next dial:** Can a **hybrid white-box estimator** — using **exact discrete Layer-1 `k`-way CF** (`F4`, `k = 2, 3`) for small-fan-in / skewed Layer-2 gates (exact discrete `E[s_{2,i}]` when fan-in `s_2 = O(1)`, killing Wall B on `CYC_OR`) combined with **discrete-lattice-corrected / cumulant-matched Layer-2 propagation** — close **both** `ORTH` (`H_8, H_{12}, H_{16}`) and `CYC_OR` simultaneously, OR does `W_1 = H_{2^k}` composed with dense `W_2` (or `W_2 = H_{2^k}`) preserve an irreducible `Θ(1)` 4-way discrete-orthant residual that no poly-time `k`-way CF can kill?

---

## §Receipts

- **Build: NONE** (records + Python only; no Lean edits; no build slot; sister untracked files
  in `lean/` untouched).
- **Scripts (temp, uncommitted):**
  - `C:\Users\Admin\AppData\Local\Temp\opencode\dial65\d65.py` → `d65_results.json` (5.2s; exact `2^n` ground for `n = 8, 10, 12, 14`, all 6 families across equidistant grids + layer diagnostics).
  - `C:\Users\Admin\AppData\Local\Temp\opencode\dial65\check_signs_n16.py` (signed errors `n = 8..16`, confirming `CYC_MAJ → 0` and Sylvester `H_{16}` rebound).
- **HEAD:** start `0eb1411a`. Committed file: `papers/loop_settlement_dial_65.md` only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C.
  No kernel evidence.
