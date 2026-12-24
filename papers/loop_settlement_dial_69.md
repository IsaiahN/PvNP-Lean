# Loop settlement_dial_69: PRICE THE WALL-A PARITY BOND — RANK-FEATURE BOND, DUAL-CODE LOW-WEIGHT FIT, AND COUNT-COMPRESSED-TOP TN FULL RESIDUAL (EXACT GROUND TEST, `n = 8, 12, 16`, `H_{2^k}` `k = 3, 4`; `n = 20` EXTRAPOLATION). Verdict: **HIGHER-ORDER WALL — THE 4-WAY BOND IS PRICED POLY BY EQUALITY PATTERNS (NOT BY RANK), BUT THE 8-WAY QUAD-PARITY TERM REMAINS** — the exact 4-way correlation on the on-parity class is a function of the **equality pattern** of `(a,b,c,d)`, `E[u_a u_b u_c u_d] = n²(δ_{ab}+δ_{ac}+δ_{ad}) − 2n` (verified on all quadruples, generic `δ`'s computable in `O(1)`), which is **not** a function of `rank{a,b,c}` at all (`rank 1 → {3/256, 11/256}`, `rank 2 → {−1/256, 3/256}` at `k=3`, so *no* polynomial in rank exists); low-weight dual-code (`w ≤ 4`) intersection counts separate the same three classes and admit an exact rational linear fit, but with only 3 distinct feature vectors the fit is underdetermined redescription, not a uniform pricing; and the count-compressed-top TN plus the 4-way bond does **not** close the full residual — the 6-way moments are equality-priced too, but the **8-way moments split inside a fixed equality class** by the 4-subset xor pattern (`(2,2,2,2)`: `5/131072` vs `21/131072` at `k=3`), the degree-≤4 Fourier-in-`s₁` TN residual is nonzero (`39/1024`, `703/32768`, `107815/33554432` at `n = 8, 12, 16`), and the Sylvester equality formula already fails on Paley (`n=12` distinct moments split `−1/2592` vs `1/2592`; `n=20` distinct `−1/20000` vs Sylvester `−1/4000`).

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object (Tier B governs
settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned but carried open).
**Python-first** per user rule. **Records + Python only**; scripts in temp
(`C:\Users\Admin\AppData\Local\Temp\opencode\dial69\`, **uncommitted**). **No Lean edits,
no build slot.** **No P=NP/P!=NP claim**, no TC0 lower-bound claim.

HEAD check: start **`f78dab51`** (`papers watson_T_shape_derivation: …`).
This room commits only `papers/loop_settlement_dial_69.md`.

## Scope and evidence stamps (matching `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| Exact 4-way / 6-way / 8-way pre-activation moments on `{±1}^n`, rank tables, equality-pattern tables, dual-code enumerations and rational linear fits at `k = 3, 4` (all arithmetic exact integers/`Fraction`) | **Python exact computation**, not a Lean kernel proof |
| Exact `2^n` ORTH ground `P[C(x)=1]`, exact count distributions, exact Fourier-in-`s₁` truncated predictions at `n = 8, 12, 16`, Paley-20 sampled moments (`2^20` chunked enumeration) | **Python exact computation** (full `2^n` enumeration; `n=20` sampled quadruples only, stated below) |
| 8-way moments at `k=4` | **Python exact computation** on 2502 sampled candidates (seeded); `k=3` 8-way and all 6-way at `k=3` exhaustive |
| Verdict HIGHER-ORDER WALL | **scoped negative**, tested families (`H_8, H_16` Sylvester; Paley `H_12, H_20`) and the order-4/6 bond class only; not a universal circuit lower bound |

```
DECIDES:     dial_68's transported residual question: can the Wall-A bond be priced in
             poly time, or is it the 2^{Θ(k)} character table? Concretely: (1) is the
             exact 4-way correlation a polynomial (low-degree) function of rank{a,b,c}
             over the on-class (a⊕b⊕c⊕d=0) for ORTH — rank is O(n^3)-computable, so a
             low-degree polynomial in rank would price the bond; (2) do dual-code
             low-weight counts (RM(2,4) weight-4 count 140) linearly determine the rank
             dependence; (3) does the count-compressed-top TN + rank-feature bond close
             the FULL ORTH residual, or does a higher-order (6-way?) term remain?
             GROUND RESULT (exact, H_8/H_16 Sylvester, Paley H_12, Paley H_20 sample):
               - RANK IS NOT A FUNCTION: k=3 rank table 0:{11/256}, 1:{3/256,11/256},
                 2:{-1/256,3/256}, 3:{-1/256}; k=4 rank 1:{7/2048,23/2048},
                 2:{-1/2048,7/2048}. No function of rank alone — hence no polynomial
                 in rank — exists. Rank is a lossy proxy.
               - EQUALITY PATTERN IS THE TRUE FEATURE: on-class moment takes exactly
                 3 values {−2n, n^2−2n, 3n^2−2n} by equality type
                 (1,1,1,1)/(2,2)/(4,), formula E = n^2(delta_ab+delta_ac+delta_ad)-2n
                 verified on ALL 512 (k=3) / 4096 (k=4) on-class quadruples; off-class
                 moments exactly 0 (3584 checked exhaustively k=3, 20011 sampled k=4).
                 delta features are O(1) per quadruple: the 4-way bond IS priced poly,
                 but by equality, not rank. Its parity-indicator factor has character
                 bond dimension n = 2^k (poly in n), not 2^{Theta(n)}.
               - DUAL-CODE FIT EXISTS BUT IS REDESCRIPTION: w<=4 intersection counts
                 take exactly 3 distinct vectors (one per moment value) at both k;
                 exact rational fits exist (k=4, w=4: coeffs 551/3225600,
                 -103/537600, 229/1612800, 0, 0 over 276 points). 5 unknowns, 3
                 constraints: underdetermined; coeffs change with k (k=3 fit differs);
                 counting the dual codewords themselves costs the full dual
                 (2048 at k=4, 2^{n-k} in general). Separating the classes is
                 equivalent to classifying Q by affine type — directly O(1).
               - FULL RESIDUAL DOES NOT CLOSE AT ORDER 4: 6-way is equality-priced
                 (eq determines: k=3 values {0,1/1024,-1/1024,3/1024,23/1024} by type),
                 but 8-WAY SPLITS inside an equality class by the 4-subset xor count
                 ((2,2,2,2): 5/131072 vs 21/131072 at k=3; distinct (1^8):
                 -5/16777216 vs 11/16777216 at k=4) — the genuine new residual, a
                 (4+4)-block quad-parity term. Degree-<=4 Fourier-in-s1 TN residual
                 39/1024 (n=8), 703/32768 (n=12), 107815/33554432 (n=16) != 0.
               - SYLVESTER-SPECIFIC: Paley H_12 distinct-quadruple moments split
                 (-1/2592 vs 1/2592) inside one equality class; Paley H_20 distinct
                 -1/20000 vs Sylvester -1/4000. Equality pricing does not transfer
                 off Sylvester/RM; count-compressed-top scalar P is a degenerate
                 test (F(s) is count-measurable except at count n/2, which Sylvester
                 realized S1 counts avoid: Model-A residual 0 at n=8,16, 9/2048 at n=12).
HOURS:       1 exact Python campaign (3 scripts); no Lean.
PRIOR CASE:  dial_65 (Wall A lattice gap; GF(2)^k 4-way identities); dial_66 (sphere
             proxy pays 6/7, ORTH 0.047->0.029); dial_67 (enumerator exact for average,
             weight-only correction 1/22-1/46, on-class spread 3/64-3/256 by rank);
             dial_68 (TN truncation pays local families, ORTH rank 2^{n/2} flat spectrum).
ANALOGUE:    tensor networks / parity-character bonds; Reed-Muller duality (RM(1,k) vs
             RM(k-2,k)); Walsh-Fourier truncation of the top gate.
LIMIT:       exact at H_8, H_16 + Paley H_12; H_20 sampled (12 quadruples, full 2^20
             enumeration each); 8-way at k=4 sampled (2502 candidates); scoped to the
             tested bond classes. Does not rule out untested bond orders (e.g. a bond
             indexed by all 4-subset xor patterns uniformly in n) as a pricing of the
             full distribution.
```

---

## §1. TEST INSTANCES

**ORTH circuit** (dial_67 reconstruction, re-verified): `s₁ = sign(Hx − 1)`, Layer 2 = cyclic Maj window `n/2+1`, Top = Maj `θ = n/2+1`. `H` = Sylvester `H_8, H_16` (`H_{a,y} = (−1)^{a·y}`, row indices = `GF(2)^k` elements, `rank` = `GF(2)`-rank of index vectors); Paley `H_12` (`q=11`) and `H_20` (`q=19`) for transfer checks (`H Hᵀ = nI` asserted). Grounds reproduce dial_67 (`1/4`, `453/2048`, `263/1024`).

## §2. EXACT COMPARISON TABLES

### Table 1 — Exact 4-way correlation by `rank{a,b,c}` (on-class, normalized by `n⁴`)

| `k` | `rank 0` | `rank 1` | `rank 2` | `rank 3` | `rank 4` | Rank a function? |
|---|---|---|---|---|---|---|
| 3 (`n=8`) | `11/256` (1) | `3/256` (42), `11/256` (7) | `−1/256` (168), `3/256` (126) | `−1/256` (168) | — | **NO** (splits at rank 1, 2) |
| 4 (`n=16`) | `23/2048` (1) | `7/2048` (90), `23/2048` (15) | `−1/2048` (840), `7/2048` (630) | `−1/2048` (2520) | — | **NO** |

Reading: at both `k`, one rank value carries two distinct moments, so **no function of rank alone — polynomial or otherwise — can price the 4-way correlation**. Rank `≥ 3` happens to be constant here only because the remaining equality types collapse, not because rank determines the value.

### Table 2 — Exact 4-way correlation by equality pattern (the priced feature)

| Equality type | `k=3` value | count | `k=4` value | count | Formula `E[u_a u_b u_c u_d]` |
|---|---|---|---|---|---|
| `(4,)` all equal | `11/256` | 8 | `23/2048` | 16 | `3n² − 2n` |
| `(2,2)` two pairs | `3/256` | 168 | `7/2048` | 720 | `n² − 2n` |
| `(1,1,1,1)` distinct | `−1/256` | 336 | `−1/2048` | 3360 | `−2n` |

All 512 / 4096 on-class quadruples satisfy `E = n²(δ_{ab}+δ_{ac}+δ_{ad}) − 2n` exactly (brute-checked); off-class moments are exactly `0`. The three dial_67 values are the three equality types, and `rank{a,b,c}` in dial_67 was a correlated proxy: e.g. all-equal with `a≠0` has rank 1, two-pair with `a=b=0` has rank 1, etc. The `δ`'s are `O(1)` per quadruple — **the 4-way bond is priced in poly time by equality patterns, linearly in the three `δ` indicators**.

### Table 3 — Dual-code low-weight linear fit (exact rational)

Dual weight histograms reproduce dial_67 (`k=3: {0:1,4:14,8:1}`; `k=4: {0:1,4:140,6:448,8:870,10:448,12:140,16:1}`). Features `N_{w,t}(Q)` = # dual codewords of weight `w` with `|supp ∩ Q| = t`, `Q = {a,b,c,d}`.

| Fit (features) | `k=3` (50 pts) | `k=4` (276 pts) | Distinct feature vectors |
|---|---|---|---|
| `w=4, t=0..4` | exact: `87/12544, −5/6272, −17/18816, 0, 0` | exact: `551/3225600, −103/537600, 229/1612800, 0, 0` | 3 (both `k`) |
| `w ≤ 4` (10 feats) | exact (coeffs collapse to `w=4,t=0,1` only) | exact (`1603/83968` + `5/146944, −3/9184`) | 3 |
| `w ≤ 6`, `w ≤ 8` | exact, extra coeffs `0` | exact, extra coeffs `0` | 3 |

Reading: the fit exists with residual **exactly 0**, but the `w≤4` features take only **3 distinct vectors** — one per equality class — so 5 (or 20) unknowns fit 3 equations. The coefficients are non-unique, `k`-dependent, and carry no uniform closed form; and enumerating the dual costs `|C^⊥| = 2048` at `k=4` (`2^{n−k−1}` in general). The dual code *separates* the classes (it is the same affine-type classification), but it does not *compress* them: pricing via dual counts presupposes counting the dual, whose weight-4 count (140 at `k=4`; in general a poly-in-`n` subspace count) must itself be derived. **Redescription, not a poly pricing scheme.**

### Table 4 — Full ORTH residual before/after bond pricing

| Model | `n=8` | `n=12` (Paley) | `n=16` | Closes? |
|---|---|---|---|---|
| Count-compressed top (Model A: exact count dist × uniform-within-count avg of `F = Top∘L2`) | **0** (`1/4 = 1/4`) | `9/2048 ≈ 0.0044` | **0** (`263/1024`) | Degenerate: `F(s)` is count-measurable except at count `n/2`, and realized Sylvester `s₁` counts avoid `n/2` (`n=8` counts `{0,1,3,5,7}`; `n=16` has no 8). Scalar `P` cannot see the bond. |
| + 4-way rank/equality bond (Fourier-in-`s₁`, degree ≤ 4) | `39/1024 ≈ 0.038` | `703/32768 ≈ 0.021` | `107815/33554432 ≈ 0.0032` | **NO** (nonzero at all sizes; degree ≤ 6 residuals `135/2048`, `8267/262144`, `342813/67108864`, still nonzero) |
| 6-way moments after equality bond | determined by equality type (5 types, residual 0) | — (Paley: equality already fails at order 4) | determined by equality type (6 types, sampled, residual 0) | closes at order 6 on Sylvester |
| **8-way moments after equality bond** | splits: `(2,2,2,2)` → `5/131072` vs `21/131072` (spread `1/8192`); distinct → `−3/131072` | — | splits: distinct `(1⁸)` → `−5/16777216` vs `11/16777216` (spread `1/1048576`); `(2,2,2,2)` → `123/16777216` vs `155/16777216`. Split is exactly by # of 4-subset xors = 0 | **NO — new residual: the (4+4)-block quad-parity term** |

Extrapolation (`n=20`, Paley `H_20`, full `2^20` per quadruple): all-equal `29/4000 = (3n²−2n)/n⁴` ✓ and two-pair `9/4000 = (n²−2n)/n⁴` ✓ match the *universal* part of the formula, but distinct `−1/20000` ≠ Sylvester `−2n/n⁴ = −1/4000` and triple `(2,1,1)` gives `0` ≠ `9/4000`. The Sylvester equality formula is a group-structure identity, not a Hadamard identity. Paley `H_12` already shows this at order 4 (distinct splits `−1/2592` vs `1/2592`).

Ancillary: `s₁`-space 4-way moments (distinct index sets, Sylvester) are also not rank-priced at `n=16`: rank 3 splits (`−127/8192` vs `81/8192`), rank 4 gives `81/8192` — a threshold at maximal rank, not a smooth low-degree function that transfers across the bond.

---

## §3. VERDICT — HIGHER-ORDER WALL (4-WAY SUB-BOND PRICED; 8-WAY QUAD-PARITY TERM REMAINS)

1. **Rank-feature bond: REJECTED as priced, but not because it is exponential — because rank is the wrong feature.** No function (hence no polynomial) of `rank{a,b,c}` reproduces the 4-way correlation: rank 1 and rank 2 each carry two values at both `k=3,4` (Table 1). The dial_67 statement "varying by `rank{a,b,c}`" was a true correlation, not a determination.
2. **Equality-pattern bond: PRICED POLY at order 4 (and 6).** The closed form `E = n²(δ_{ab}+δ_{ac}+δ_{ad}) − 2n` on the parity class (0 off it) is linear in three `O(1)`-computable indicators; as a tensor bond its parity-indicator factor has character bond dimension `n = 2^k`, poly in `n` for Sylvester. So the 4-way piece of Wall A is **not** a `2^{Θ(n)}` object — but this pricing is Sylvester/`RM(1,k)`-specific (fails Paley at order 4, `n=20` at order 4 for distinct/triple types) and it is *not* what dial_68's bisecting-SVD bond truncation was measuring (that tensor's flat spectrum to `2^{n/2}` is the full sign-cell tensor, a different object from the 4-way moment tensor).
3. **Dual-code low-weight pricing: EXISTS AS FIT, FAILS AS PRICING.** Exact rational fits with residual 0, but 3 distinct feature vectors for 3 moment values (underdetermined, `k`-dependent coefficients), and dual enumeration itself is exponential in `n`. It names the classes; it does not compress them beyond the direct affine-type classification.
4. **Full TN: DOES NOT CLOSE — the residual moves to order 8.** Six-way moments on Sylvester are equality-priced (every even-block partition into `≤ 6` forces lower equalities given total xor 0), but 8-way moments split inside an equality class by the number of 4-subset xors vanishing — the `(4+4)`-block term, a genuine quad-parity character dependence. Consistent with this, the degree-≤4 (and ≤6) Fourier-in-`s₁` count-compressed TN leaves nonzero full residual at all tested sizes. Pricing the full distribution therefore needs quad-parity features at order 8, and by the same block-partition argument, `2m`-way moments need block-xor features up to size `2m−2`: the bond is priced *per fixed order* by block-xor patterns, but the number of distinct block-pattern types grows with the order, and exactness for the threshold top (which has Fourier degree up to `n` in `s₁`) needs all orders. That growth — not the order-4 character table — is the Wall-A bond's unpriced remainder.

## §4. EXACT RESIDUAL (READY FOR NEXT TURN)

**Exact residuals:** (i) Order-8 quad-parity spread: `16/131072 = 1/8192` (`k=3`, type `(2,2,2,2)`, values `5/131072` vs `21/131072`); `16/16777216 = 1/1048576` (`k=4`, distinct `(1⁸)`, values `−5/16777216` vs `11/16777216`) — sign/magnitude set by the 4-subset xor pattern (fp4 = 6 vs 14 / 22). (ii) Degree-≤4 Fourier-in-`s₁` TN full residual `39/1024` (`n=8`), `703/32768` (`n=12`), `107815/33554432` (`n=16`); degree-≤6 `135/2048`, `8267/262144`, `342813/67108864`. (iii) Paley transfer gap: distinct-quadruple moment `−1/2592` vs `1/2592` at `n=12`, `−1/20000` vs Sylvester `−1/4000` at `n=20`.

**Next-turn question:** is the order-`2m` block-xor bond priced by a *single* poly-size family uniformly in `m` — e.g. is the full law of `(u_a)_{a∈S}` a function of the `GF(2)`-matroid of `S` with a number of types polynomial in `|S|` (equivalently: does the 8-way quad-parity dependence extend to a poly-size "block-xor profile" bond that closes the degree-≤8 Fourier residual), or does the count of matroid/block types grow super-poly in `m` (pushing the wall to all orders)? The `IRM_L1` arm from dial_68 (dense random overlap, no parity structure) remains to be settled separately.

## §Receipts

- **Build: NONE** (records + Python only; no Lean edits; no build slot).
- **Scripts (temp, uncommitted):** `C:\Users\Admin\AppData\Local\Temp\opencode\dial69\d69.py` → `d69_results.json` (rank/equality tables, dual fits, 6-way, Fourier-in-`s₁` TN, Paley-12, Paley-20 sample), `d69b.py` → `d69b_results.json` (theory-scaling check, off-class check, count-only Model A, 8-way moments), `d69c.py` → `d69c_results.json` (count-measurability of `F`).
- **HEAD:** start `f78dab51`. Committed file: `papers/loop_settlement_dial_69.md` only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.
