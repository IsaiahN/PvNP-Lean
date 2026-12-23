# Loop settlement_dial_10: wire-truncation estimator — decay-profile survivor, equal-weight exact failure, amplification recurrence

Scope: Tier C frontier link, manufacture round 10. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_09 `8a751858`, clean for our files at finish-check
(sister tip moves during loop, recorded in receipts).

DECIDES: truncate wires to the HHTT total budget
`n^{1+δ(d)}`, bound acceptance change by dropped-weight
anticoncentration, PRG-estimate the truncated circuit (§15),
and compose the error over d levels. HOURS: exact flip
probabilities (recomputed this room); one kernel build.
PRIOR: dial_09 (HHTT wire budget + tightness), dial_08/09
amplification `A_ℓ = Θ(√m_ℓ)` (anticoncentration = total
influence), gen_02 (nested exp-weight thresholds).

## 1. TRUNCATION ERROR BY WEIGHT PROFILE (exact terms)

Setup: gate `S = Σ w_i x_i ≥ t`, x uniform bits. Keep the
largest-|w_i| wires (total budget across circuit
`n^{1+δ(d)}`, δ(d)=2^{−O(d)} from dial_09); dropped sum D.
Flip bound (candidate-internal anticoncentration for linear
forms): flip requires `|S−t| ≤ |D|`, and for sums of
independent bits `Pr[|S−t| ≤ r] ≤ C·r/σ_S + (max atom term)`,
σ_S = ‖w‖₂/2, giving `Pr[flip] ≲ C·σ_D/σ_S` with
σ_D² = Σ_{dropped} w_i²/4. Exact computations (recomputed):

- Majority (equal weights, keep W of n wires, threshold
  (n+1)/2): flip = Pr[Maj_{kept} ≠ Maj_n] exactly:
  n=101: W=10 → **0.500000** (kept sum < threshold always,
  truncated gate ≡ 0); W=50 → 0.500000; W=90 → 0.376947.
  σ_D/σ_S = √((n−W)/n) = 0.9492 / 0.7106 / 0.3300 resp.
  Equal-weight truncation is catastrophic at every W<n
  fraction bounded away from 1.
- Exponential weights w_i = 2^i (nested/comparison gates):
  at t = 2^{n−1} flip = **0 exactly** (top kept bits decide);
  generic t (n=12, W=4): flip = 0.005859 (t=1000),
  0.008789 (t=1500), 0.000000 (t=2048) vs σ-ratio 2^{−4}=0.0625.
  Geometric decay truncates essentially free.
- Polynomial decay w_i = i^{−α} (keep largest = i ≤ W):
  σ_D²/σ_S² ≈ [W^{1−2α}/(2α−1)] / ζ(2α) for α>1/2 (integral
  form): α=1, W=100, n=10000: ratio ≈ √(0.01/1.645) ≈ 0.078;
  α=3/2: ≈ 0.0064; α=1/2: σ_D²/σ_S² ≈ ln(n/W)/ln n ≈ 0.5
  at W=100, n=10000 (ratio ≈0.71 — no decay benefit).

Budget arithmetic (total wires): size-n^c circuit, fanin ≤ n
per gate (distinct inputs; replicated wires only worse), total
wires up to Θ(n^{c+1}). Meeting `n^{1+δ}` total forces
per-gate kept `W ≈ n^{1+δ−c}` (uniform allocation):
- c ≥ 2 + δ: W ≤ 1 — truncation drops (almost) everything;
- c = 1+δ boundary: W = Θ(1);
- c = 1: W = n^δ → ∞ (the only regime with W → ∞ at fixed d).
Per-gate-budget reading (W = n^{1+δ} per gate) does not meet
the HHTT *total* budget (total ≤ n^c·n^{1+δ} ≫ n^{1+δ}), so
the §15 PRG does not apply — recorded as the alternative
reading's exact failure.

## 2. RECURRENCE IN d AND DISPOSITION

Truncation error at level ℓ is τ_ℓ ≤ C·(σ_D/σ_S)_ℓ per gate
(acceptance units). Upper majority gates amplify exactly as
in dial_09 L2 (anticoncentration = total-influence factor,
no contraction): `E_{ℓ+1} ≤ A_ℓ·E_ℓ + τ_ℓ`,
`A_ℓ = Θ(√m_ℓ)`, solved
`E_d ≤ Σ_ℓ τ_ℓ·∏_{k>ℓ}A_k ≤ τ_max·Θ(min(1, n^{c(d−1)/2}))`
(gen_01 aligned-family form). PRG error on the truncated
circuit is 2^{−n^δ} (dial_09), negligible against τ terms.
Survivor regime (all conditions needed):
(i) geometric (or α>1/2 polynomial with exponent gain)
weight decay at every gate, giving τ ≤ C·ρ^W (geometric) resp.
C·W^{-(α−1/2)};
(ii) total-wire budget met after truncation with W → ∞:
requires c < 1+δ(d) in the uniform-allocation accounting
(in practice c ≤ 1 at fixed d, or non-uniform allocation
skewed to high-weight gates — allocation is part of the
candidate, budget is on the truncated total);
(iii) amplification absorbed: τ·n^{c(d−1)/2} = o(1) — for
geometric decay τ = ρ^{n^{1+δ−c}} beats any fixed-d
polynomial amplification; for polynomial decay need
(1+δ−c)(α−1/2) > c(d−1)/2.
Uniformity in d: δ(d) = 2^{−O(d)} shrinks the budget exponent
toward 1 as d grows; at c ≥ 1+δ(d) the W→∞ regime closes
(fixed-d statements only, skeleton per-(d,c) fields).
Checks (decay+budget class): 1 PASS restricted (fixed d,c in
regime (i)–(iii)); 2 PASS restricted (τ·amplification = o(1)
there); 3 PASS candidate-internal truncation bound +
opened HHTT at the truncated wire total (dial_09 quotes
carried); 4 PASS restricted (seed enumeration
2^{O(n^{1−δ})}·eval, δ=δ(d)>0 per fixed d); 5 PASS (§16).
**Disposition: conditional survivor at decay-profile,
budget-met class, MILESTONE-ONLY** (`WireTruncEstimatorHyp`,
`SepTc0Trunc`, `transfer_iff_hierarchyStep_Tc0Trunc`,
`tc0Trunc_prog_instance_final`; content in
`accurate_truncbounded`).

General FAIL (exact term): equal-weight majority truncation.
On F_repMaj^d with n^c replicated Maj_n gates (total wires
Θ(n^{c+1})), any budget-meeting truncation keeps
W ≤ n^{1+δ−c} wires per gate on average: flip probability per
gate is 0.500000 (n=101, W=10 and W=50, exact) resp.
Θ(√((n−W)/n)) → Θ(1) whenever W/n bounded away from 1 —
and W/n = n^{δ−c} → 0 for every fixed c ≥ 1 with δ=δ(d)<1
at d ≥ 2 (δ(d) ≤ 1/2 at d≥1 schematic). τ_ℓ = Θ(1) at level 1
already, amplified: E_d = Θ(1) for all d ≥ 2. Truncation
error does NOT contract through upper majority gates — it
amplifies by the same Θ(√m) total-influence factor that
refused L2 contraction in dial_09 (anticoncentration bounds
flip probability by dropped/total σ-ratio; for equal weights
that ratio is Θ(1), and upper gates are equally sensitive).
`MissingLemma_WireTruncationHyp.accurate` refused general.
Nested-MAJORITY note: exp-weight nested gates truncate
essentially free (flip ≈ 0.006–0.009 at n=12, W=4, generic t;
0 at t=2^{n−1}) — the survivor regime is real but its
boundary is exactly the weight-decay profile, not depth.

## DOPPLER

Cluster: truncation + budget terms. N_before 2
(general truncation error term; budget-regime uniformity);
N_after 2 (decay-profile condition (iii) exponent inequality;
δ(d)-shrinking budget boundary at c ≥ 1+δ(d)); net 0
(general term closed negatively with exact 1/2 term, survivor
regime spawned as quantified class); zoom +2 (σ-ratio,
then amplification recurrence); error_named yes (Maj flip
0.500000 exact; σ_D/σ_S regimes). ETA undefined.

## STOP

Wire-truncation + PRG: survivor exactly on decay-profile
circuits meeting the truncated total-wire budget with
exponent condition (iii), MILESTONE-ONLY; equal-weight
majority (F_repMaj^d) fails by exact flip 1/2 amplified —
truncation error amplifies like L2, never contracts below
the σ-ratio. No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §16 append. Warnings linter-only.
- Axioms: all `#print axioms` (76 incl. five new §16 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `33a3f49d` (dial_07) / dial_09 `8a751858`
  banked; finish-check tip `b7fa8b1e` (sister commits during
  loop); our files only in this commit.
- Numerics: Maj truncation flips exact (binomial sums:
  0.500000@W=10,50 n=101; 0.376947@W=90), exp-weight flips
  brute n=12, σ-ratios analytic — scratch python in temp,
  recomputed this room. One discarded computation: an
  initial polynomial-decay σ-ratio summed the wrong tail
  (kept vs dropped); quoted values use dropped = smallest
  weights (i>W for w_i=i^{−α}).
