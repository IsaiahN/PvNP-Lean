# Loop settlement dial_71: ground test of the hash route (`RemainingField_SymmThresholdBits γ`) — Python exact, scoped split negative

## Scope and evidence stamps (per `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| Exact F₂ (ANF) degrees of sum bits, one-hot bits, thresholds, and hard families at m = 8, 12, 16, 20 | **Python exact computation**, tested families only (symmetric via subset-Möbius on weights; non-symmetric via full Möbius on the 2^m table) |
| Best symmetric degree-≤D F₂ approximant, average error (full 2^{D+1} enumeration) | **Python exact computation**, symmetric class only |
| Best symmetric randomized pointwise error (minimax LP over all symmetric degree-≤D polynomials) | **Python exact computation**, symmetric class only (HiGHS LP; a hash draw is a mixture of deterministic polynomials, so the mixture formulation loses nothing within the symmetric class) |
| Hash model error curve err=(1/2)^k at degree O(√(m·k)) | **model simulation only**, not a measurement; compared against the exact tables below |
| Best degree-D error for non-symmetric families (iterated Maj, cyclic, OS heavy+light, nested band, random-subset Maj) | **not computed** — only exact ANF degree + descriptive Fourier tail reported (see residual item 2) |
| Any P=NP / P≠NP claim | **none made** |

HEAD at test time: `ef3bf8e7` (dial_70). Records + Python only; no Lean edits, no build slot.
Scripts (uncommitted, provisional): `C:\Users\Admin\AppData\Local\Temp\opencode\dial71\dial71.py`,
output `results.json` in the same directory.
Field (mint_33): per bit, ≥ 1−err of the random choices compute the bit (pointwise in x),
`(m+1)·err → 0`, degree `D ≤ m^{1/2+γ}`, γ ∈ {0.1, 0.25, 0.5}.
Budgets D = ⌊m^{1/2+γ}⌋: m=8 → 3/4/8; m=12 → 4/6/12; m=16 → 5/8/16; m=20 → 6/9/20.
γ = 0.5 gives D = m (degenerate: the exact ANF always fits; the field is vacuous there —
marked DEGENERATE in the data, not counted as survival).

## Method (exact, symmetric core)

For a symmetric f with values v_w on weights 0..m, every symmetric degree-≤D F₂ polynomial is
v'_w = Σ_{j≤D} c_j·(C(w,j) mod 2) (mod 2), c ∈ F₂^{D+1} — so the best such approximant is a
full enumeration of 2^{D+1} candidates. Exact ANF degree: a_j = Σ_w C(j,w)·v_w (mod 2),
degree = max{j : a_j = 1}. Two error notions are kept separate throughout:
**average** (uniform x, binomial-weighted) and **pointwise** (max over weight classes of the
per-class error probability under the best distribution over candidates — the minimax LP,
which is the field's actual error notion). They differ sharply; most of this record is that difference.

## Table 1 — exact ANF degree vs budget (symmetric core)

| f | m=8 | m=12 | m=16 | m=20 | vs D(γ=0.25) = 4/6/8/9 |
|---|---|---|---|---|---|
| Maj_m | 8 | 8 | 16 | 16 | exact fit fails at every m (deg ≈ m, rising) |
| Exact_{m/2} (one-hot) | 7 | 7 | 15 | 15 | fails |
| Exact_{2m/3} (one-hot) | 7 | 12 | 15 | 15 | fails |
| Exact_1 (one-hot) | 7 | 11 | 15 | 19 | fails |
| Thresh_{≥t} (t=m/2 etc.) | 8 | 8–12 | 16 | 16–20 | fails |
| sumbit b₀ (parity) | 1 | 1 | 1 | 1 | **fits (exact, err 0)** |
| sumbit b₁ | 2 | 2 | 2 | 2 | **fits (exact, err 0)** |
| sumbit b₂ | 4 | 4 | 4 | 4 | fits at γ=0.25 only (D=4 fails at m=8/γ=0.1) |
| sumbit b₃ | 8 | 8 | 8 | 8 | fits at γ=0.25 for m≥16 only |
| sumbit b₄ | — | — | 16 | 16 | fails at both γ ≤ 0.25 |

Binary sum-bit ANF degrees are exactly 2^t, so b_t escapes the budget as soon as m grows a
bit further (b₄ at m=16 already needs 16 > 9). The field's actual objects in mint_33 are the
one-hot bits (`oneHotSumBits`, i.e. Exact_k), whose ANF degree is ≈ m — outside every
non-degenerate budget. Non-symmetric families (full 2^m Möbius): iteratedMaj 4/8/8/8;
randSubsetMaj 4/4/8/8; cyclicWeighted 8/11/16/19; OS_heavyLight_sqrt 8/12/13/20;
nestedBand 7/12/15/15 — all linear or near-linear in m, above budget D = m^{0.6}–m^{0.75}
at m ≥ 12 (iteratedMaj/randSubsetMaj are the only near-misses, and only at m = 8).

## Table 2 — achieved error at budget, symmetric core (exact)

Pointwise minimax err_pw (field notion) and average err_avg, at γ = 0.1 / γ = 0.25:

| f | err_pw γ=0.1 (m=8/12/16/20) | err_pw γ=0.25 | (m+1)·err_pw γ=0.25 | err_avg γ=0.1 | err_avg γ=0.25 |
|---|---|---|---|---|---|
| Maj_m | 0.5 / 0.5 / 0.5 / 0.5 | 0.5 / 0.5 / 0.5 / 0.5 | 4.5 / 6.5 / 8.5 / 10.5 (grows) | .176/.023/.049/.078 | .004/.023/0/.0002 |
| Exact_{m/2} | 0.5/0.25/0.5/0.5 | 0.25/0.125/0.25/0.25 | 2.25/1.63/4.25/5.25 | .008/.032/.056/.074 | .008/.032/0/.0004 |
| Exact_{2m/3} | 0.5 all m | 0.25/0.5/0.25/0.25 | 2.25/6.5/4.25/5.25 | .031/.121/.057/.074 | .031/.033/.002/.015 |
| b₀, b₁ | 0 all m | 0 all m | 0 | 0 | 0 |
| b₂ | 0.5/0/0/0 | 0 all m | 0 | .180/0/0/0 | 0 |
| b₃ | 0.5 all m | 0.5/0.5/0/0 | 4.5/6.5/0/0 | .004/.073/.049/.078 | .004/.023/0/0 |
| b₄ | —/—/0.5/0.5 | —/—/0.5/0.5 | —/—/8.5/10.5 | —/—/0/.006 | —/—/0/.006 |
| Thresh_{≥m/2} | 0.5 all m | 0.5 all m | 4.5→10.5 (grows) | = Maj | = Maj |

Two trends:
1. **Pointwise: no decay at all.** err_pw = 0.5 (a coin flip — no distribution over symmetric
   degree-≤D polynomials beats guessing at some weight class) for Maj, every threshold, most
   one-hot bits and high sum-bits, at both γ = 0.1 and γ = 0.25, at every m. Consequently
   `(m+1)·err_pw` grows linearly (4.5 → 10.5 for Maj at γ=0.25) — the exact opposite of the
   field's `(m+1)·err → 0`. Against dial_70: DNF/Fourier coverage stayed Θ(1) too, but the
   hash pointwise error is worse (0.5 vs 0.2–0.5) and does not even dip at m=12.
2. **Average: decays at γ=0.25 for m ≥ 16, not at γ=0.1.** err_avg for Maj at γ=0.25 is
   0.0039/0.0225/0/0.0002 and (m+1)·err_avg = 0.035/0.29/0/0.004 — but non-monotonically
   (m=8,12 are the worst, not the best), and at γ=0.1 err_avg ends at 0.078 with
   (m+1)·err_avg = 1.64 and rising. The low average errors exploit binomial tail weights
   (mismatches only where C(m,w) is tiny); pointwise those same weights count equally —
   that is exactly the average/pointwise split in the table.

## Table 3 — hash model curve vs measured (model, not measurement)

Model: err = (1/2)^k with degree ≈ √(m·k), inverted at budget: k = D²/m.

| m | γ=0.1: D, k, err_model, (m+1)·err_model | γ=0.25: D, k, err_model, (m+1)·err_model |
|---|---|---|
| 8 | 3, 1.13, 0.459, 4.13 | 4, 2.0, 0.250, 2.25 |
| 12 | 4, 1.33, 0.397, 5.16 | 6, 3.0, 0.125, 1.63 |
| 16 | 5, 1.56, 0.339, 5.76 | 8, 4.0, 0.063, 1.06 |
| 20 | 6, 1.80, 0.287, 6.03 | 9, 4.05, 0.060, 1.27 |

Even granting the model, (m+1)·err_model is Θ(1) and growing at γ=0.1 (4.1→6.0) and only
falls to ≈1.1–1.3 at γ=0.25 — the field budget `(m+1)·err → 0` is not met at any tested m
(it would need asymptotically larger k, i.e. the model's own constants are not inside the
budget at these m). Measured pointwise error (0.5) is strictly above the model prediction
(0.06–0.46) at every (m, γ) on the hard rows: the model's error curve is not realized by
any symmetric randomized degree-≤D polynomial on these families.

## Comparison with dial_70

dial_70 killed DNF (width) and, by contrapositive via `fourierField_implies_dnfField`,
Fourier. This test: exact ANF degree — the quantity the hash route prices — is linear
(≈ m) for Maj/one-hot/thresholds, vs DNF width linear in dial_70; the symmetric exact
degrees reproduce dial_70's width obstruction in degree language. The new content is the
pointwise minimax: the hash route's selling point (randomization beats the deterministic
degree bound) fails in the symmetric class — randomization over symmetric degree-≤D
polynomials buys nothing pointwise (0.5 = coin flip), while under average error at
γ=0.25 it buys a lot. So the hash route does not decay where DNF stayed Θ(1); on the
field's pointwise notion it is *more* stuck than DNF was.

## Verdict: HASH FAILS (pointwise, symmetric core) — SPLIT in detail

- **Fails:** `RemainingField_SymmThresholdBits γ` as stated (pointwise, γ ∈ {0.1, 0.25},
  tested families). Pointwise err stays 0.5 and (m+1)·err grows; exact ANF degree is linear;
  the model curve is not realized and does not itself meet the (m+1)·err budget at tested m.
- **Survives (trivially, not via hashing):** sum-bits b₀, b₁ (exact ANF degree 1, 2 ≤ D,
  err 0 at all m); b₂ at γ=0.25; b₃ at γ=0.25 for m ≥ 16. These survive because their exact
  F₂ degree is already inside the budget — no RS/hash machinery is involved or needed.
- **Would survive under an amended (average-error) field:** at γ=0.25 the symmetric
  average error decays (though non-monotonically, and only at m ≥ 16 in the tested range).
  An average-error restatement is a different field and is not what mint_33 states.
- γ=0.5 is vacuous (D=m) and is not counted as survival.

This kills the last Alman–Williams route on its own symmetric-threshold core, scoped to the
tested families and the symmetric polynomial class (see residual item 2 for the exact scope
boundary). Per the dial-71 brief, this triggers the EXCH/Ostrom fallback as the next route.

## Exact residual for next turn

1. **Close-or-kill decision on `RemainingField_SymmThresholdBits γ`**: recommend marking it
   refuted-on-tested-families (pointwise, symmetric class; Python exact, scoped) and routing
   to the EXCH/Ostrom fallback. No Lean change is made by this record; mint_33 stays
   NAMED/CAPPED until a decision loop updates it.
2. **Scope boundary (explicit gap):** best degree-D error was computed exactly only over
   *symmetric* polynomials (averaging + minimax LP). Non-symmetric randomized degree-D
   polynomials (the full AW draw, if its polynomials are not symmetric) were not optimized —
   the minimax over all degree-≤D F₂ polynomials is intractable by enumeration at m=20
   (dim Σ_{j≤D} C(m,j) ≈ 10^5) and needs a dedicated LP/duality argument (e.g. LP bound over
   the evaluation code on weight representatives, or a Krawtchouk-type bound for F₂ degree).
   Note Fourier tail does **not** supply this bound (parity: F₂-degree 1, Fourier degree m —
   checked during this loop; the tail column in `results.json` is descriptive only).
   A non-symmetric pointwise test is the one experiment that could still rescue the route.
3. **Average-error amendment (if pursued):** re-run the average column at more m values
   (odd m, non-power-of-2 m) to check whether the γ=0.25 decay at m=16,20 is a Lucas/binomial
   alignment artefact of the tested m, before claiming anything about an average-error field.

## Reproduction

`python C:\Users\Admin\AppData\Local\Temp\opencode\dial71\dial71.py` → `results.json`
(per-row ANF degree, budget, err_avg, err_pw_minimax, Fourier tail, plus the hash model
curve). Exact methods: symmetric enumeration over 2^{D+1} candidates, subset-Möbius ANF
degree, HiGHS minimax LP (scipy), FWHT tails, full 2^m Möbius for non-symmetric families.
