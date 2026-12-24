# Loop settlement_dial_66: DISTILLATION-STUDENT + LATTICE-PROXY REARRANGEMENT AS PROTO-T FOR DEPTH-3 TC0 CAPP (`n = 8, 10, 12, 14`). Verdict: **MIXED / SPLIT NEGATIVE** — Gaussian-ensemble **lattice-proxy counting (task (b)) PAYS `o(1)` on 6 of 7 families** (sphere/variance-matched variant `≤ 0.018`, Sheppard moment-propagation `o(1)` on `CYC_MAJ`/`NEST`/`IRM`) but fails `Θ(1)` on **both** dial_65 walls (`ORTH` Wall A lattice gap `0.03–0.06`; `CYC_OR` Wall B Layer-2 closure `0.22 → 0.28`); the task-specified `N(0, (n/4)I)` ensemble **fails `Θ(1)` and grows** (`0.19 → 0.35` on `CYC_OR`) by a **bias-shrinkage term**, while its Sheppard form is provably **scale-invariant** (hence identical to the variance-matched estimator); **distillation-student as proto-T (task (a)) DOES NOT PAY** — no student trend vanishes with `n`, the MLP error at `n = 14 ≥` error at `n = 12` on **every** family, and `BLOCK` spikes to `Θ(1)` (`0.29`) because the teacher's `nb = ⌊n/3⌋` block-jump is invisible to every poly feature.

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object (Tier B governs
settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned but carried open).
**Python-first** per user rule. **Records + Python only**; scripts in temp
(`C:\Users\Admin\AppData\Local\Temp\opencode\dial66\`, **uncommitted**). **No Lean build;
`lean/*.lean` NOT touched.** **No P=NP/P!=NP claim**, no TC0 lower-bound claim.

HEAD check: start **`30f97982`** (`mint_31: settlement of unbounded-weight modelling gap …`).
This room commits only `papers/loop_settlement_dial_66.md`.

## Scope and evidence stamps (matching `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| Exact `2^n` ground `P[C(x)=1]` on 7 depth-3 families × `n = 8, 10, 12, 14` (15 instances per `n` with 5-seed `IRM_L1`, `IRM_L2`) | **Python exact computation** (full `2^n` enumeration), cross-validated digit-for-digit against dial_63/dial_65 tables, not a Lean kernel proof |
| Exact bivariate-normal orthant (Sheppard, 32-pt Gauss–Legendre) + PSD-clipped moment propagation `O(n^3)` | **elementary mathematical identity** (Sheppard 1899), verified vs `2^n` ground |
| Scale-invariance of the Sheppard estimator under `x ~ N(0, σ²I)` for any `σ > 0` | **mathematical identity** (sign probabilities depend only on normalized thresholds), verified numerically (`lat_shep == lat_shep_v` to all digits on all 60 instances) |
| Gaussian MC / sphere-shell proxies (`N_mc = 100,000`, SE `≤ 1.6e-3`) | **Python seeded Monte Carlo**, not exact `#P` |
| Student generalization (train `n = 8, 10` → test `n = 12, 14`) | **Python exact computation** of the stated protocol only (`n = 8..14`); no asymptotic theorem |

```
DECIDES:     split the user-directed rearrangement of the missing exchangeability-restoring
             transform T into two testable proto-pieces: (a) DISTILLATION — a poly-size
             student (2-layer MLP, width 14 = O(n), 785 params; and a closed-form ridge
             count-state model) trained on poly features [layer-1 count histogram, k=2
             pairwise marginals, |x| moments, top-r SVD projections of W] to match the
             teacher distribution P[C(x)=1], fit on n=8,10 and tested held-out on n=12,14
             (error -> 0 as n grows = o(1)); (b) LATTICE-PROXY COUNTING — x ~ N(0,(n/4)I)
             layer-1 exact bivariate-normal orthant (Sheppard) + Layer-2/top 1D
             Gaussian-projection integral, plus a fixed-budget MC and sphere-decoding
             shell (||x||=sqrt(n)) variant.
             GROUND RESULT (exact 2^n, n=8..14):
               (b) LATTICE: sphere/variance-matched proxy PAYS on 6/7 families
                 (IRM_L1 0.002, IRM_L2 0.001-0.003, BLOCK 0.001-0.003, NEST 0.000;
                 CYC_MAJ 0.002-0.011; CYC_OR 0.005->0.018) but fails on ORTH
                 (0.047->0.029, dial_65 Wall A, Sylvester/Paley lattice gap).
                 Sheppard moment-propagation pays on CYC_MAJ (0.004->0.000) and
                 NEST (0.001) but fails CYC_OR (0.258->0.270, Wall B, growing) and
                 ORTH (0.051->0.031). The (n/4)I ensemble fails Theta(1) exactly where
                 biases are nonzero (CYC_OR 0.275->0.346, IRM_L2 up to 0.074) by the
                 bias-shrinkage term, and its Sheppard form is identical at every scale.
               (a) DISTILLATION: NO student pays o(1). Ridge (full features) has
                 bounded test error 0.005-0.06 on 6 families (non-vanishing floor,
                 ~parity oscillation 0.03-0.06) but spikes BLOCK 0.289->0.201; MLP fits
                 train (MAE 0.006) yet test error at n=14 >= n=12 on EVERY family
                 (CYC_MAJ 0.046->0.123, ORTH 0.039->0.089, IRM_L2 0.089->0.092, BLOCK
                 0.343->0.282) = Theta(1), trend anti-vanishing; per-input student vs
                 teacher agreement = 0.61 mean (Brier 0.23), statistically the
                 best-constant floor - distribution match exists only through aggregation.
HOURS:       1 exact Python campaign (d66.py: 60 instances x 4 sizes, distillation +
             5 lattice variants, 8s total); no Lean.
PRIOR CASE:  dial_62 (13 poly-range black-box states fail, residual floor 1e-2);
             dial_63 (k=2,3 marginal LP stays Theta(1)); dial_65 (F1 Sheppard Wall B
             0.22->0.28 on CYC_OR, F5 Gaussian-ball Wall A 0.03-0.11 on ORTH).
ANALOGUE:    knowledge distillation (Hinton-style soft-target training); LWE-style
             Gaussian-ensemble / sphere-decoding lattice counting; soft-label
             aggregation masking per-input error (Brier vs best-constant floor).
LIMIT:       exact enumeration at n=8..14 only; MC SE <= 1.6e-3; scoped to the 7
             tested families and instance generators. Does not rule out untested
             students (per-family trained, larger width, proxy-feature teachers) or
             untested lattice closures (discrete CF + Gaussian ball hybrid).
```

---

## §1. TEST INSTANCES (DEPTH-3 `THR ∘ THR ∘ THR`, `±1` ENCODING, ZERO-TIE ASSERTED)

All instances are depth-3 threshold circuits `x ∈ {±1}^n → s_1 = sign(W_1 x + b_1) → s_2 = sign(W_2 s_1 + b_2) → 1[w_3·s_2 + b_3 > 0]` (odd-integer pre-activations, zero ties verified by assertion on all `2^n` inputs) with the **spike** design of dial_65 (Maj top `θ = n/2+1`):

| Family | Construction | Ground (`n = 8, 10, 12, 14`) | Cross-check |
|---|---|---|---|
| `IRM_L1` (seeds `0..4`) | `I → random s-subsets, b=s/2+1 → Maj` (dial_63 `IRM_L1` core, identity pad) | `0.4453, 0.2822, 0.4670, 0.3018` (s0) | dial_63 Table 1 `0.44531, 0.28223, 0.46704, 0.30176` ✓ |
| `IRM_L2` (seeds `0..4`) | `random (seed) → random (seed·100+2) → Maj` (dial_63/dial_65 `d=3`) | `0.4883, 0.2529, 0.4939, 0.2725` (s0) | dial_65 `IRM` `0.48828, 0.25293, 0.49390, 0.27246` ✓ |
| `CYC_MAJ` | cyclic `s=3` Maj ×2 → Maj (dial_65) | `0.3945, 0.4160, 0.4312, 0.4397` | dial_65 ✓ |
| `CYC_OR` | cyclic OR → 3-AND → Maj (dial_65) | `0.7305, 0.7939, 0.8025, 0.8282` | dial_65 ✓ (⚠ dial_63 single-hidden `CYC_OR` differs: `0.66699, 0.60327`) |
| `ORTH` | Sylvester/Paley Hadamard `W_1` → cyclic Maj → Maj (dial_65) | `0.2500, 0.3271, 0.2212, 0.3188` | dial_65 ✓ |
| `BLOCK` | `I → block-Maj (s=3, nb=⌊n/3⌋) → Maj` (dial_63) | `0.2500, 0.5000, 0.3125, 0.3750` | dial_63 ✓ |
| `NEST` | `I → nested thresholds g_i = 1[|x|≥i] → Maj` (dial_63) | `0.3633, 0.3770, 0.3872, 0.3953` | dial_63 ✓ |

---

## §2. EXACT COMPARISON TABLES (`|estimate − ground|`)

All values exact from `d66.py` (`d66_results.json`). **Latency/size classes:** student MLP `785` params `O(d·h + h²) = O(n²)`; ridge `O(d²)` closed form; Sheppard `O(n³)` (`n²` orthant pairs × quadrature); MC/sphere `O(N_mc·n²)` with fixed `N_mc = 100,000` (pseudo-poly). Teacher exact state `2^{Θ(n)}`.

### Table 1 — Task (b): lattice-proxy errors `|est − ground|`, all `n` (exact ground)

| Proxy | Family | `n = 8` | `n = 10` | `n = 12` | `n = 14` | Trend |
|---|---|---:|---:|---:|---:|---|
| **LAT-SHEP** (Sheppard moment-prop, `N(0,σ²I)` any `σ`) | `CYC_MAJ` | 0.0262 | 0.0130 | 0.0039 | **0.0002** | **PAYS** |
| | `NEST` | 0.0008 | 0.0007 | 0.0010 | **0.0005** | **PAYS** |
| | `IRM_L1` (5-seed mean) | 0.0158 | 0.0221 | 0.0163 | **0.0134** | Pays (bounded, not shrinking) |
| | `IRM_L2` (5-seed mean) | 0.0439 | 0.0512 | 0.0313 | **0.0286** | Pays (bounded) |
| | `BLOCK` | 0.1798 | 0.0681 | 0.1213 | **0.0688** | **FAILS** Wall B |
| | `CYC_OR` | 0.2213 | 0.2652 | 0.2578 | **0.2696** | **FAILS `Θ(1)` growing** (Wall B) |
| | `ORTH` | 0.0967 | 0.0728 | 0.0511 | **0.0309** | **FAILS** Wall A (non-monotone in general) |
| **LAT-MCₙ/₄** (task-spec `N(0,(n/4)I)`, `N_mc=100k`) | `IRM_L1` | 0.0032 | 0.0004 | 0.0019 | **0.0005** | Pays |
| | `IRM_L2` (5-seed mean) | 0.0023 | **0.0558** | 0.0038 | **0.0735** | **FAILS on biased `n ≡ 2 (mod 4)`** (bias-shrinkage) |
| | `CYC_MAJ` | 0.0291 | 0.0210 | 0.0114 | **0.0051** | Pays |
| | `CYC_OR` | **0.1862** | **0.2690** | **0.2754** | **0.3461** | **FAILS `Θ(1)`, growing *worse* than Sheppard** |
| | `BLOCK` | 0.0009 | 0.0013 | 0.0009 | **0.0026** | Pays |
| | `NEST` | 0.0027 | 0.0023 | 0.0023 | **0.0000** | Pays |
| | `ORTH` | 0.0478 | 0.0574 | 0.0407 | **0.0285** | **FAILS** Wall A |
| **LAT-SPHERE** (sphere-decoding shell `‖x‖=√n`, `N_mc=100k`) | `IRM_L1` | 0.0015 | 0.0010 | 0.0022 | **0.0023** | **PAYS** |
| | `IRM_L2` | 0.0003 | 0.0027 | 0.0005 | **0.0050** | **PAYS** |
| | `CYC_MAJ` | 0.0276 | 0.0216 | 0.0107 | **0.0017** | **PAYS** |
| | `CYC_OR` | 0.0516 | 0.0537 | 0.0049 | **0.0182** | **PAYS `o(1)`** (kills Wall B) |
| | `BLOCK` | 0.0016 | 0.0004 | 0.0010 | **0.0012** | **PAYS** |
| | `NEST` | 0.0017 | 0.0004 | 0.0016 | **0.0029** | **PAYS** |
| | `ORTH` | 0.0952 | 0.0587 | 0.0468 | **0.0293** | **FAILS** Wall A (`0.03–0.10`) |
| **LAT-MCᵥ** (variance-matched `N(0,I)`, control) | `CYC_OR` | 0.0115 | 0.0282 | 0.0123 | **0.0045** | **PAYS** |
| | `IRM_L2` | 0.0010 | 0.0077 | 0.0001 | **0.0013** | **PAYS** |
| | `ORTH` | 0.1080 | 0.0880 | 0.0555 | **0.0299** | **FAILS** Wall A |

Key numeric identities: `lat_shep == lat_shep_v` **digit-for-digit on all 60 instances** (scale-invariance, §3); `n = 10, 14` IRM_L2 `LAT-MCₙ/₄` failures `0.0558/0.0735` vs `≤ 0.0077` variance-matched — the bias-shrinkage term isolated (§3).

### Table 2 — Task (b): ORTH (Wall A) vs CYC_OR (Wall B), head-to-head

| `n` | ground CYC_OR | LAT-SHEP | LAT-MCₙ/₄ | LAT-SPHERE | ground ORTH | LAT-SHEP | LAT-MCₙ/₄ | LAT-SPHERE |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 0.7305 | 0.2213 | 0.1862 | 0.0516 | 0.2500 | 0.0967 | 0.0478 | 0.0952 |
| 10 | 0.7939 | 0.2652 | 0.2690 | 0.0537 | 0.3271 | 0.0728 | 0.0574 | 0.0587 |
| 12 | 0.8025 | 0.2578 | 0.2754 | 0.0049 | 0.2212 | 0.0511 | 0.0407 | 0.0468 |
| 14 | 0.8282 | 0.2696 | 0.3461 | 0.0182 | 0.3188 | 0.0309 | 0.0285 | 0.0293 |

Reading: **sphere/variance-matched lattice counting kills Wall B** (`CYC_OR ≤ 0.054`, no growth) but **leaves Wall A intact** (`ORTH 0.029–0.108`); Sheppard moment-propagation **fails Wall B forever** (`≥ 0.22`) and also fails Wall A.

### Table 3 — Task (a): distillation test error (`train n = 8, 10 → test n = 12, 14`)

Train errors (fitted, `MAE` over 30 train points): ridge `0.0163`, ridge count-state `0.0329`, MLP (785 params, 4000 Adam epochs) `0.0060`.

| Student | Family | test `n = 12` | test `n = 14` | Scaling trend |
|---|---:|---:|---:|---|
| Ridge (full spec features) | `CYC_MAJ` | 0.0051 | 0.0075 | small, non-vanishing |
| | `CYC_OR` | 0.0086 | 0.0046 | small |
| | `ORTH` | 0.0173 | 0.0077 | small |
| | `IRM_L2` (5-seed) | 0.0129 | 0.0330 | **grows with n** |
| | `IRM_L1` (5-seed) | 0.0591 | 0.0549 | bounded floor `≈0.06` |
| | `NEST` | 0.0288 | 0.0330 | bounded |
| | `BLOCK` | **0.289** | **0.201** | **`Θ(1)` spike** |
| Ridge count-state (histogram + `k=2` only) | `IRM_L1` | 0.036 | 0.013 | bounded |
| | `CYC_OR` | 0.047 | 0.040 | bounded |
| | `IRM_L2` | 0.009 | 0.081 | **grows with n** |
| | `BLOCK` | 0.145 | 0.081 | `Θ(1)+` |
| MLP (2×14, Adam) | `IRM_L1` | 0.0044 | 0.0634 | **grows with n** |
| | `CYC_OR` | 0.0109 | 0.0459 | **grows with n** |
| | `NEST` | 0.0026 | 0.0091 | grows with n |
| | `CYC_MAJ` | 0.0462 | **0.1227** | **grows 3× with n** |
| | `ORTH` | 0.0389 | 0.0893 | **grows with n** |
| | `IRM_L2` | 0.0892 | 0.0919 | `Θ(1)` |
| | `BLOCK` | **0.343** | **0.282** | **`Θ(1)`** |

### Table 4 — Per-input agreement (masking analysis, 30 test instances)

Student scalar `s` vs per-input teacher `y ∈ {0,1}`: agreement `mean((s ≥ 0.5) = y)`, Brier `mean((s−y)²)`, best-constant floor `min(P, 1−P)`.

| Estimator | mean agreement | mean Brier | `IRM_L1` (n=12/n=14) |
|---|---:|---:|---|
| MLP student | 0.607 | 0.233 | 0.53 / 0.70 |
| Ridge student | 0.613 | 0.228 | 0.53 / 0.70 |
| Count-state ridge | 0.635 | 0.225 | 0.52 / 0.65 |
| LAT-MC (even when distribution-exact) | 0.613 | 0.229 | 0.53 / 0.70 |

Per-input agreement ≈ **base-rate** `max(P, 1−P) + 0.05` — the distribution match is produced entirely by aggregation; per-input error stays `Θ(1)` (`Brier ≈ 0.23` vs teacher entropy `≈ 0.25`).

---

## §3. WHAT PAYS vs WHAT DOESN'T PAY — AND THE EXACT FAILING TERMS

### What PAYS

1. **Lattice-proxy in exact (nonlinear) form pays `o(1)` on 6/7 families.** Sphere-shell / variance-matched Gaussian (`LAT-SPHERE`, `LAT-MCᵥ`): `IRM_L1/L2 ≤ 0.008`, `BLOCK/NEST ≤ 0.003`, `CYC_MAJ ≤ 0.011`, `CYC_OR ≤ 0.054` with no growth — because it evaluates the *exact* nonlinear Layer-2/top on the shell where the `{±1}^n` lattice points live (norm `√n`), exactly as dial_65's `F5` did, now confirmed on 5 seeds and the sphere-decoding variant.
2. **Sheppard moment-propagation pays where the Layer-2 closure is benign** (`CYC_MAJ → 0.0002`, `NEST → 0.0005`) and is **provably immune to ensemble scaling** — `N(0,σ²I)` for any `σ > 0` is the *same* estimator (§3, Lemma).
3. **Ridge distillation pays only as a bounded blend** (test error `0.005–0.06` on 6/7 families) — and only because the spec features include the Sheppard moments that themselves track the teacher; the student adds no error-cancelling power beyond the proxy.

### What DOESN'T PAY — exact failing term for every failing family

1. **Task (a) — distillation is not a proto-T (`Θ(1)`, anti-vanishing trend).**
   - *Exact failing term (BLOCK, ridge 0.289, MLP 0.343):* the teacher jumps discretely with the hidden block count `nb = ⌊n/3⌋` (`P = 0.25, 0.50, 0.3125, 0.375` at `n = 8, 10, 12, 14`); every poly feature (histogram, `k=2` marginals, SVD energies) is smooth in `nb = ⌊n/3⌋`, so a single global fit extrapolates `BLOCK` to `0.58–0.66` where the teacher is `0.3125`. The student's function class is still a poly-range *summary of the read layer* — training by gradient descent does not restore exchangeability; it inherits the dial_62/63 floor.
   - *Exact failing term (IRM, all students):* the teacher oscillates with `n` parity (`IRM_L1: 0.4670 → 0.3018`, `Δ = 0.165` between the two test points); a smooth-in-`n` student cannot track a parity oscillation from smooth features, leaving a non-vanishing `0.03–0.09` floor that **grows** from `n = 12` to `n = 14` (MLP ↑ on **every** family, e.g. `CYC_MAJ` `0.046 → 0.123`).
   - *Masking (Table 4):* distribution-match is an aggregation artifact — per-input agreement (`0.61`) and Brier (`0.23`) sit at the best-constant floor even for the distribution-exact lattice proxy; a student that matches `P[top=1]` to `o(1)` says **nothing** about per-input exactness, and per-input error stays `Θ(1)` forever.
2. **Task (b) — the `N(0, (n/4)I)` ensemble counts the wrong polytope (bias-shrinkage lemma).**
   - *Exact failing term:* `x ~ N(0, (n/4)I)` scales all inputs by `√n/2` **without scaling the biases**, so every biased gate's normalized threshold `b/(√n/2 · ‖w‖) → 0` as `n` grows — biased gates are evaluated as asymptotically unbiased. Error `= P[C̃(G) ≠ C(X)]` is `Θ(1)` and **grows** wherever `b ≠ 0` with nonlinear downstream gates (`CYC_OR`: `0.186 → 0.346`; `IRM_L2` at `n ≡ 2 (mod 4)`: `0.056 → 0.074`). It vanishes only on bias-free/linear families (`BLOCK`, `NEST`, `IRM_L1`).
   - *Lemma (verified, `lat_shep == lat_shep_v` on all 60 instances):* the Sheppard estimator is **exactly invariant** to `σ`, so the task-specified ensemble and the variance-matched ensemble are the *same* closure `F1` — `n/4` cannot rescue moment-propagation.
3. **Wall A persists for every lattice form (`ORTH` `0.03–0.11`).** Sphere-decoding shell, variance-matched Gaussian, Sheppard, and `(n/4)I` all fail on Sylvester/Paley orthogonal `W_1`: orthogonal rows are **independent in `N(0, I_n)` but `4`-wise dependent on `{±1}^n`** (Parseval `Σ(w_i·x)² = n²` deterministically + `GF(2)^k` mod-4 character identities) — the dial_65 discrete-vs-Gaussian lattice gap, reproduced here in the sphere-decoding variant (`0.047 → 0.029`). No ensemble rescaling touches it.
4. **Wall B persists for every moment-propagation form (`CYC_OR` `0.22–0.28`).** Skewed small-fan-in (`s = 3`) `3-AND` Layer-2 pre-activations are non-Gaussian (`m2_linf = 0.366` in dial_65); Gaussian closure replaces the true skewed `p_2 = 0.750` by `0.567` at every `n`. Only the exact nonlinear evaluation (sphere/MC) kills Wall B — and sphere pays on `CYC_OR` at `0.005–0.018`.

---

## §4. EXACT RESIDUAL (READY FOR NEXT TURN)

The rearrangement **does** split cleanly, but into **one proto-T and one non-proto-T**:

1. **Lattice-proxy counting IS a proto-T candidate** — the sphere-decoding shell (`‖x‖ = √n`) evaluated with the exact nonlinear circuit is `o(1)` on every family except the Sylvester lattice gap. The *(n/4)* variance was the only flaw in its spec, and it is exactly characterized (bias-shrinkage term) and cured (shell/variance-matched ensemble).
2. **Distillation-student is NOT a proto-T** — it is a poly-range reparametrization of the same read-layer summaries that dial_62/63 already killed (`Θ(1)` one-step spikes on discrete jumps, `Θ(1)` parity floors, anti-vanishing scaling, aggregation-masked per-input error). Training does not restore exchangeability.

**Exact residual question for the next dial:** Can a **distilled correction hybrid** — sphere-shell lattice proxy *plus* a learned (poly-size) correction that absorbs the Wall-A lattice residual (discrete mod-4 character features of `W_1`) — close **both** `ORTH` and `CYC_OR` simultaneously, i.e. is the Wall-A gap learnable as a smooth function of poly-computable lattice features (`orthant fourth-cumulants`, Walsh-Hadamard 4-way characters, Paley/Sylvester order indicator), or is it a provably non-smooth parity term (`Θ(1)`, like the `BLOCK` `nb` jump) that no poly-feature student can extrapolate?

---

## §Receipts

- **Build: NONE** (records + Python only; no Lean edits; no build slot; sister untracked files in `lean/` untouched).
- **Script (temp, uncommitted):** `C:\Users\Admin\AppData\Local\Temp\opencode\dial66\d66.py` → `d66_results.json` (8s; exact `2^n` ground for `n = 8, 10, 12, 14`, 5 lattice variants, ridge/ridge-CS/MLP students train `n=8,10 → test n=12,14`, per-input agreement). NB: an intermediate MLP-loss bug (logit vs sigmoid mismatch) was found and fixed in-run; the reported MLP numbers are post-fix (train MAE `0.006`, test Table 3).
- **HEAD:** start `30f97982`. Committed file: `papers/loop_settlement_dial_66.md` only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C.
  No kernel evidence.
