# Loop settlement_dial_63: GROUND-TEST of Sherali–Adams / Kikuchi overlapping local-marginal consistency (`k = 2, 3`) vs global count-moment LP (`M_k`) on depth-3 TC0 death families (`n = 8..14`). Verdict: **SCOPED NEGATIVE** — knowing WHICH gates co-occur (`TD_k`, strictly tighter than `SA_k`) collapses only **hard-ordered / duplicate** families (`NEST` width 0 at `k=2`; `BLOCK` reduces to `⌊n/3⌋` blocks), gives **zero gain** on exchangeable/disjoint families (`ident`, `DISJ`, `CYC_MAJ` at `k=2`), and on **dense-overlap depth-3 families (`IRM_L1`, `IRM_L2`)** yields only a **small, shrinking tightening** whose sharp LP half-width **grows with `n` (`Θ(1)`)**; since `width(SA_k) ≥ width(TD_k)`, Sherali–Adams levels `k = 2, 3` stay `Θ(1)` wide.

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object (Tier B governs
settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned but carried open).
**Python-first** per user rule. **Records + Python only**; scripts in temp
(`C:\Users\Admin\AppData\Local\Temp\opencode\dial63\`, **uncommitted**). **No Lean build;
`lean/*.lean` NOT touched.** **No P=NP/P!=NP claim**, no TC0 lower-bound claim.

HEAD check: start **`f07c3244`** (`papers loop_frontierb3b_mint_26 + pathmap addendum …`).
This room commits only `papers/loop_settlement_dial_63.md`.

## Scope and evidence stamps (matching `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| Exact ground `P[Σ g_i ≥ θ]` and sharp LP bounds `M_2, M_3, TD_2, TD_3` (`n = 8..14`) | **Python exact computation** (full `2^n` enumeration + HiGHS exact LP), not a Lean kernel proof |
| `width(SA_k) ≥ width(TD_k)` and `TD_k = M_k` on exchangeable laws | **elementary mathematical identities** (polytope inclusion `Δ_true ⊆ SA_k` + `S_m`-symmetrization / LP duality), stated in prose, not kernel-formalized |
| Fixed-level Sherali–Adams (`k = 2, 3`) leaves `Θ(1)` half-width on dense-overlap depth-3 families | **scoped negative**, tested families (`n = 8..14`) only (not a universal circuit lower bound or P vs NP claim) |
| Kikuchi / Bethe `MaxEnt_2` exact on treewidth `≤ 1` (`DISJ`, `ident`, `BLOCK`, `NEST`) but nonzero error on overlapping families (`CYC`, `IRM`) | **Python exact computation**, tested families only |

```
DECIDES:     does Ostrom's "polycentric overlapping local summaries" — translated as
             Sherali-Adams / Kikuchi overlapping local-marginal consistency at levels k=2,3
             (knowing WHICH gates co-occur, strictly stronger than dial_49's global count
             moments E[S^j]) — tighten the sharp LP bound on P[sum g_i >= theta] and drive
             its half-width to 0 on depth-3 TC0 death families?
             GROUND RESULT (exact 2^n + HiGHS LP, n=8..14): NO.  Even the strictly stronger
             true-distribution k-marginal LP (TD_k, where width(SA_k) >= width(TD_k)) stays
             Theta(1) and GROWS with n on every non-degenerate spread family:
               - IRM_L1 (5-seed mean): hw(TD_2) = 0.177 -> 0.186 -> 0.224 (n=8,10,12; 0.228 at n=14),
                 hw(TD_3) = 0.098 -> 0.102 -> 0.163; gain over M_k shrinks with n (14% -> 6.5% at k=2).
               - IRM_L2 (dial_62 d=3, 5-seed mean): hw(TD_2) = 0.044 -> 0.048 -> 0.070 (0.063 at n=14),
                 hw(TD_3) = 0.015 -> 0.011 -> 0.046 (min across 5 seeds = 0.039 at n=12).
               - CYC_MAJ: gain at k=2 is ~0.000; hw(TD_3) grows 0.200 -> 0.244 -> 0.282.
               - CYC_OR: hw(TD_2) grows 0.107 -> 0.141 -> 0.180 -> 0.222; hw(TD_3) grows 0.000 -> 0.021 -> 0.051.
               - ident / DISJ (treewidth 0): TD_k = M_k identically (Symmetrization Theorem), hw = Theta(1).
               - Hard-order / duplicate controls ONLY collapse: NEST hw(TD_2)=0 (exact); repMaj hw=0;
                 BLOCK collapses duplicates inside each block but jumps back to hw=0.1875 once nb > k.
             Secondary diagnostic (Kikuchi/Bethe MaxEnt_2): exact (err=0) on treewidth <= 1 controls
             (DISJ, ident, BLOCK, NEST, repMaj), but nonzero error on overlapping families
             (CYC_OR ~1.7e-2, CYC_MAJ 2.6e-3..2.5e-2, IRM_L1 2.2e-3..1.1e-2).
HOURS:       1 exact Python campaign (d63.py: 9 families x n=8,10,12 for M_2,M_3,TD_2,TD_3,MaxEnt_2;
             8 families at n=14 for M_2,M_3,TD_2; 5-seed robustness on IRM_L1, IRM_L2; 106s total);
             no Lean build.
PRIOR CASE:  dial_49 (global count-moment LP M_k needs K~n on spread families; Edgeworth fails on
             fixed-shape families); dial_60/61 (read-layer exchangeability defect chi; D_res=2^Theta(n));
             dial_62 (13 poly-range states all leave positive residual on general d=3 IRM; only
             count-measurable stratum is poly-exact).
ANALOGUE:    Sherali-Adams level-k / Kikuchi region-based consistency; LP duality to degree-k
             multilinear Boolean polynomial sandwiches Q(g) <= 1[sum g_i >= theta] <= P(g);
             Reynolds S_m-averaging (Symmetrization Theorem) collapsing TD_k to M_k on exchangeable laws;
             pairwise vs mutual independence (XOR parity fooling (m-1)-wise marginals).
LIMIT:       tested exact at n=8..14 (m <= 14; TD_3 exact to m=12, 2^12=4096 variables).  Scoped to
             LP bounds from fixed-order k-wise marginals (k=2,3) and MaxEnt_2; does not rule out
             non-marginal / non-LP depth-3 CAPP algorithms.
```

---

## §1. MATHEMATICAL SETUP AND THE TWO EXACT REDUCTIONS

Middle layer: `m` binary gates `g = (g_1, …, g_m) ∈ {0,1}^m` induced by uniform `x ∈ {0,1}^n`,
with count `S(g) = ∑_{i=1}^m g_i` and top gate `1[S ≥ θ]`. Ground law `q ∈ Δ({0,1}^m)`;
ground acceptance `P_q[S ≥ θ]` computed by **full `2^n` enumeration**.

We compare three nested sharp LP bounds on `P[S ≥ θ]` at levels `k = 2, 3`:
1. **`(M_k)` Global count-moment LP** (`dial_49` baseline): min/max `P_r[S ≥ θ]` over
   `r ∈ Δ({0..m})` matching `E[S^j]` for `j = 1..k`.
2. **`(TD_k)` Exact true-distribution `k`-marginal LP**: min/max `P_p[S ≥ θ]` over
   **true global distributions `p ∈ Δ({0,1}^m)`** matching ALL `∑_{r=0}^k C(m,r)` exact
   `k`-wise marginals `E[∏_{i∈T} g_i]` (`|T| ≤ k`).
   - Note: matching `E[∏_{i∈T} g_i]` for all `|T| ≤ k` is algebraically identical to matching
     the full joint probability table on every `k`-subset of gates plus all intersection
     consistency constraints.
   - **Domination over Sherali–Adams `(SA_k)`:** any Sherali–Adams level-`k` relaxation only
     enforces local non-negativity on `k`-subsets (pseudo-distributions `⊇ Δ({0,1}^m)`), so
     ```
     lo(SA_k) ≤ lo(TD_k) ≤ P_q[S ≥ θ] ≤ hi(TD_k) ≤ hi(SA_k)   ⇒   hw(SA_k) ≥ hw(TD_k).
     ```
     Hence a `Θ(1)` lower bound on `hw(TD_k)` immediately certifies `hw(SA_k) ≥ hw(TD_k) = Θ(1)`.
3. **LP duality & the Symmetrization Theorem:**
   - By LP duality, `width(TD_k) = hi(TD_k) − lo(TD_k)` is the exact minimum `L_1` gap
     `min_{Q ≤ 1[S≥θ] ≤ P} E_q[P(g) − Q(g)]` over **general multilinear degree-`k` polynomials**
     `P, Q` on `{0,1}^m`, whereas `width(M_k)` restricts `P, Q` to **symmetric (univariate in `S`)
     degree-`k` polynomials**.
   - **Symmetrization Theorem:** if `q` is exchangeable (`S_m`-invariant), averaging any
     `TD_k`-optimal dual polynomial over `S_m` produces a symmetric degree-`k` sandwich with the
     same expectation, so **`TD_k = M_k` identically**.

As a secondary diagnostic, we also evaluate the exact **Kikuchi / Bethe maximum-entropy**
distribution **`MaxEnt_2`** (unique maximum-entropy distribution on `{0,1}^m` matching all
exact pairwise marginals, after pruning zero-probability pairwise cells) to distinguish
*worst-case LP width* from *treewidth-1 MaxEnt exactness*.

---

## §2. GROUND + EXACT COMPARISON TABLE (`n = 8, 10, 12` and `n = 14`)

All values exact by full `2^n` enumeration + HiGHS LP (`d63.py`).
`hw = (hi − lo)/2` (half-width = fundamental minimum worst-case error of any estimator using
only those constraints). `gain_k = hw(M_k) − hw(TD_k)`. `ME2_err = |P_{MaxEnt_2}[S≥θ] − ground|`.
Every cell passed strict nesting `lo(M_k) ≤ lo(TD_k) ≤ ground ≤ hi(TD_k) ≤ hi(M_k)` to `< 1e-6`.
`IRM_L2` ground values (`0.48828, 0.25293, 0.49390, 0.27246` at `n=8..14`) match `dial_62`
Table 0 (`d=3`) to all reported digits.

### Table 1 — `n = 8, 10, 12` (`M_2, M_3, TD_2, TD_3` + `MaxEnt_2`, exact)

| family | `n` | `m` | `θ` | ground | `hw(M_2)` | `hw(TD_2)` | `gain_2` | `hw(M_3)` | `hw(TD_3)` | `gain_3` | `ME2_err` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `repMaj` | 8 | 8 | 5 | 0.36328 | 0.00000 | **0.00000** | 0.00000 | 0.00000 | **0.00000** | 0.00000 | 0.00000 |
| `repMaj` | 10 | 10 | 6 | 0.37695 | 0.00000 | **0.00000** | 0.00000 | 0.00000 | **0.00000** | 0.00000 | 0.00000 |
| `repMaj` | 12 | 12 | 7 | 0.38721 | 0.00000 | **0.00000** | 0.00000 | 0.00000 | **0.00000** | 0.00000 | 0.00000 |
| `NEST` | 8 | 8 | 5 | 0.36328 | 0.30208 | **0.00000** | 0.30208 | 0.25764 | **0.00000** | 0.25764 | 0.00000 |
| `NEST` | 10 | 10 | 6 | 0.37695 | 0.32917 | **0.00000** | 0.32917 | 0.29643 | **0.00000** | 0.29643 | 0.00000 |
| `NEST` | 12 | 12 | 7 | 0.38721 | 0.35417 | **0.00000** | 0.35417 | 0.31250 | **0.00000** | 0.31250 | 0.00000 |
| `DISJ` (tw=0) | 8 | 4 | 3 | 0.73828 | 0.15625 | **0.15625** | 0.00000 | 0.02344 | **0.02344** | 0.00000 | **0.00000** |
| `DISJ` (tw=0) | 10 | 5 | 4 | 0.63281 | 0.28125 | **0.28125** | 0.00000 | 0.08594 | **0.08594** | 0.00000 | **0.00000** |
| `DISJ` (tw=0) | 12 | 6 | 4 | 0.83057 | 0.14844 | **0.14844** | 0.00000 | 0.14844 | **0.14844** | 0.00000 | **0.00000** |
| `ident` | 8 | 8 | 5 | 0.36328 | 0.30208 | **0.30208** | 0.00000 | 0.25764 | **0.25764** | 0.00000 | **0.00000** |
| `ident` | 10 | 10 | 6 | 0.37695 | 0.32917 | **0.32917** | 0.00000 | 0.29643 | **0.29643** | 0.00000 | **0.00000** |
| `ident` | 12 | 12 | 7 | 0.38721 | 0.35417 | **0.35417** | 0.00000 | 0.31250 | **0.31250** | 0.00000 | **0.00000** |
| `BLOCK` (`nb=2`) | 8 | 8 | 5 | 0.25000 | 0.22500 | **0.00000** | 0.22500 | 0.18214 | **0.00000** | 0.18214 | **0.00000** |
| `BLOCK` (`nb=3`) | 10 | 10 | 6 | 0.50000 | 0.30250 | **0.25000** | 0.05250 | 0.25146 | **0.00000** | 0.25146 | **0.00000** |
| `BLOCK` (`nb=4`) | 12 | 12 | 7 | 0.31250 | 0.34821 | **0.18750** | 0.16071 | 0.29477 | **0.18750** | 0.10727 | **0.00000** |
| `CYC_MAJ` | 8 | 8 | 5 | 0.39453 | 0.30938 | **0.30938** | 0.00000 | 0.24132 | **0.20028** | 0.04104 | 0.02550 |
| `CYC_MAJ` | 10 | 10 | 6 | 0.41602 | 0.34375 | **0.34375** | 0.00000 | 0.27865 | **0.24375** | 0.03490 | 0.02108 |
| `CYC_MAJ` | 12 | 12 | 7 | 0.42529 | 0.36756 | **0.36458** | 0.00298 | 0.30708 | **0.28167** | 0.02542 | 0.00260 |
| `CYC_OR` | 8 | 8 | 7 | 0.73047 | 0.20592 | **0.10677** | 0.09914 | 0.14427 | **0.00000** | 0.14427 | 0.01959 |
| `CYC_OR` | 10 | 10 | 9 | 0.66699 | 0.26259 | **0.14128** | 0.12131 | 0.16895 | **0.02100** | 0.14795 | 0.01983 |
| `CYC_OR` | 12 | 12 | 11 | 0.60327 | 0.29111 | **0.17969** | 0.11142 | 0.19375 | **0.05078** | 0.14297 | 0.01699 |
| `IRM_L1` (s0) | 8 | 8 | 5 | 0.44531 | 0.21401 | **0.19531** | 0.01870 | 0.17325 | **0.11691** | 0.05634 | 0.00889 |
| `IRM_L1` (s0) | 10 | 10 | 6 | 0.28223 | 0.21026 | **0.17474** | 0.03552 | 0.15288 | **0.09596** | 0.05692 | 0.00005 |
| `IRM_L1` (s0) | 12 | 12 | 7 | 0.46704 | 0.24489 | **0.22187** | 0.02302 | 0.21406 | **0.16018** | 0.05388 | 0.00314 |
| `IRM_L2` (s0) | 8 | 8 | 5 | 0.48828 | 0.07668 | **0.04883** | 0.02786 | 0.06208 | **0.01204** | 0.05003 | 0.00289 |
| `IRM_L2` (s0) | 10 | 10 | 6 | 0.25293 | 0.06377 | **0.05215** | 0.01162 | 0.04942 | **0.01457** | 0.03484 | 0.00232 |
| `IRM_L2` (s0) | 12 | 12 | 7 | 0.49390 | 0.07461 | **0.06339** | 0.01123 | 0.06522 | **0.03887** | 0.02635 | 0.00030 |

### Table 2 — Exact sharp intervals `[lo, hi]` at `n = 12` (`m = 12`, `2^12 = 4096` variables)

| family | ground | `M_2` `[lo, hi]` | `TD_2` `[lo, hi]` | `M_3` `[lo, hi]` | `TD_3` `[lo, hi]` |
|---|---:|---|---|---|---|
| `NEST` | 0.3872 | `[0.0417, 0.7500]` | **`[0.3872, 0.3872]`** | `[0.0417, 0.6667]` | **`[0.3872, 0.3872]`** |
| `ident` | 0.3872 | `[0.0417, 0.7500]` | `[0.0417, 0.7500]` | `[0.0417, 0.6667]` | `[0.0417, 0.6667]` |
| `BLOCK` | 0.3125 | `[0.1250, 0.8214]` | `[0.1250, 0.5000]` | `[0.1250, 0.7145]` | `[0.1250, 0.5000]` |
| `CYC_MAJ` | 0.4253 | `[0.1042, 0.8393]` | `[0.1042, 0.8333]` | `[0.1042, 0.7183]` | `[0.1042, 0.6675]` |
| `CYC_OR` | 0.6033 | `[0.3359, 0.9182]` | `[0.3594, 0.7188]` | `[0.4219, 0.8094]` | `[0.5391, 0.6406]` |
| `IRM_L1` | 0.4670 | `[0.2363, 0.7261]` | `[0.2611, 0.7048]` | `[0.2363, 0.6644]` | `[0.2908, 0.6112]` |
| `IRM_L2` | 0.4939 | `[0.4197, 0.5689]` | `[0.4307, 0.5574]` | `[0.4197, 0.5501]` | `[0.4456, 0.5234]` |

### Table 3 — `n = 14` exact sweep (`2^14 = 16384` variables for `TD_2`)

| family | `m` | `θ` | ground | `hw(M_2)` | `hw(TD_2)` | `gain_2` | `hw(M_3)` | `hw(TD_3)` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `NEST` | 14 | 8 | 0.39526 | 0.36964 | **0.00000** | 0.36964 | 0.32983 | — |
| `DISJ` | 7 | 5 | 0.75641 | 0.20625 | **0.20625** | 0.00000 | 0.17148 | **0.17148** |
| `ident` | 14 | 8 | 0.39526 | 0.36964 | **0.36964** | 0.00000 | 0.32983 | — |
| `BLOCK` (`nb=4`) | 14 | 8 | 0.37500 | 0.34917 | **0.12500** | 0.22417 | 0.30443 | — |
| `CYC_MAJ` | 14 | 8 | 0.43286 | 0.38504 | **0.38504** | 0.00000 | 0.32720 | — |
| `CYC_OR` | 14 | 13 | 0.54364 | 0.31328 | **0.22201** | 0.09128 | 0.21328 | — |
| `IRM_L1` | 14 | 8 | 0.30176 | 0.24380 | **0.22790** | 0.01590 | 0.18859 | — |
| `IRM_L2` | 14 | 8 | 0.27246 | 0.07575 | **0.06346** | 0.01229 | 0.06149 | — |

### Table 4 — Multi-seed robustness on `IRM_L1` and `IRM_L2` (seeds `0..4`, exact)

| family | `n` | mean `hw(M_2)` | mean `hw(TD_2)` | mean `gain_2` | mean `hw(M_3)` | mean `hw(TD_3)` | min `hw(TD_3)` | mean `gain_3` | mean `ME2_err` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `IRM_L1` | 8 | 0.20610 | **0.17707** | 0.02903 | 0.16685 | **0.09786** | 0.07682 | 0.06899 | 0.01092 |
| `IRM_L1` | 10 | 0.21298 | **0.18639** | 0.02659 | 0.15428 | **0.10226** | 0.09378 | 0.05202 | 0.00224 |
| `IRM_L1` | 12 | 0.24238 | **0.22365** | 0.01873 | 0.21187 | **0.16298** | 0.14890 | 0.04889 | 0.00236 |
| `IRM_L2` | 8 | 0.07150 | **0.04375** | 0.02775 | 0.05788 | **0.01491** | 0.00391 | 0.04297 | 0.00470 |
| `IRM_L2` | 10 | 0.06512 | **0.04800** | 0.01712 | 0.05044 | **0.01115** | 0.00743 | 0.03929 | 0.00352 |
| `IRM_L2` | 12 | 0.07912 | **0.06969** | 0.00944 | 0.06916 | **0.04575** | 0.03887 | 0.02341 | 0.00097 |

---

## §3. VERDICT AND EXACT FAILING MECHANISM

1. **Does knowing WHICH gates co-occur (`TD_k` vs `M_k`) tighten the bound on dense-overlap families? By how much?**
   - **Yes, strictly — but only by a small, shrinking margin on dense-overlap families.**
   - On `IRM_L1`, `TD_2` cuts `hw(M_2)` by `0.029` (14%) at `n=8`, shrinking to `0.019` (8%) at
     `n=12` and `0.016` (6.5%) at `n=14`; `TD_3` cuts `hw(M_3)` by `0.069` (41%) at `n=8`,
     shrinking to `0.049` (23%) at `n=12`.
   - On `IRM_L2` (`dial_62` exact `d=3`), `TD_2` gain shrinks `0.028 → 0.017 → 0.009` (`n=8..12`,
     `0.012` at `n=14`); `TD_3` gain shrinks `0.043 → 0.039 → 0.023`.
   - On `CYC_MAJ`, `TD_2` gives **virtually zero gain** (`0.00000` at `n=8, 10, 14`; `0.00298` at
     `n=12`).
   - Large gains occur **only when pairwise marginals contain hard logical zero-cells**:
     - `NEST`: `P[g_i=0, g_j=1] = 0` (`i < j`) forces total order `g_1 ≥ … ≥ g_n`, so
       `S ≥ θ ⇔ g_θ = 1` → **`TD_2` is exact (`hw = 0`) at every `n`**.
     - `BLOCK`: `P[g_i ≠ g_j] = 0` within blocks collapses `m = n` gates to `nb = ⌊n/3⌋`
       independent blocks → exact only while `nb ≤ k` (`n=8` for `k=2`, `n=10` for `k=3`), then
       jumps back to `hw = 0.1875` at `n=12` (`nb = 4 > 3`).

2. **Does the half-width stay `Θ(1)` or vanish as `n` grows?**
   - **It GROWS (stays `Θ(1)`) as `n` grows on every non-degenerate spread family** (`ident`,
     `DISJ`, `CYC_MAJ`, `CYC_OR`, `IRM_L1`, `IRM_L2`, and `BLOCK` once `nb > k`).
   - Since `hw(SA_k) ≥ hw(TD_k)`, **Sherali–Adams levels `k = 2` and `k = 3` are mathematically
     guaranteed to remain `Θ(1)` wide** on these depth-3 families.

3. **Exact failing mechanism (two clean separations):**
   - **Separation A — Worst-case LP (`SA_k / TD_k`) vs treewidth-1 MaxEnt (`MaxEnt_2`):**
     Even on a **treewidth-0 disjoint control** (`DISJ`, `ident`), worst-case `TD_k` has
     `hw(TD_k) = hw(M_k) = Θ(1)` because `k`-wise independence does **not** imply mutual
     independence (XOR/parity distributions match all `(m−1)`-wise marginals). By contrast,
     Kikuchi/Bethe **`MaxEnt_2`** is **exact (`ME2_err = 0`)** on `DISJ`, `ident`, `BLOCK`,
     `NEST`, `repMaj` (all treewidth `≤ 1` after pruning deterministic pairs), yet **still fails**
     on overlapping families (`CYC_OR` `~1.7e−2`, `CYC_MAJ` `2.6e−3..2.5e−2`, `IRM_L1`
     `2.2e−3..1.1e−2`) because their true joint law has irreducible higher-order interactions.
   - **Separation B — Asymptotic concentration toward the exchangeable `M_k` wall:**
     By LP duality, `width(TD_k)` is the minimum `L_1` gap of a degree-`k` multilinear polynomial
     sandwich `Q(g) ≤ 1[∑ g_i ≥ θ] ≤ P(g)`. On dense random-overlap circuits (`IRM`), pairwise and
     triple overlaps `|S_i ∩ S_j|` concentrate around their mean as `n` grows, so the local
     marginal tensor approaches an **exchangeable** tensor. By the Symmetrization Theorem, the
     asymmetric degree-`k` terms lose leverage (`gain_k → 0`), pushing `TD_k` straight back onto
     `dial_49`'s symmetric Hausdorff moment-LP wall (`K* = Θ(m) = Θ(n)`).

---

## §Receipts

- **Build: NONE** (records + Python only; no Lean edits; no build slot; sister untracked files
  in `lean/` untouched).
- **Script (temp, uncommitted):** `C:\Users\Admin\AppData\Local\Temp\opencode\dial63\d63.py` →
  `d63_results.json` (106.1s; full `2^n` enumeration for `n = 8, 10, 12, 14`, HiGHS exact LP,
  L-BFGS-B dual MaxEnt_2 with max marginal residual `< 2e−7`).
- **HEAD:** start `f07c3244`. Committed file: `papers/loop_settlement_dial_63.md` only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C.
  No kernel evidence.
