# Loop settlement_dial_42: MFCS25 stacking obstruction kernel-proved (pattern exponent vs shape) + depth-2 balanced moment conditional survivor

Scope: Tier C frontier link (estimator sprint); GCT line
closed per sprint direction after dial_44. No P=NP/P!=NP
claim; milestone-only labels carried. HEAD at start:
`ef8e1722` (watson_tc0est_01) / dial_43 `65b181ae` lineage.

DECIDES: (1) MFCS25 stacking test (recurrence + exact
break term); (2) Qin balance regime via banked depth-2
moment methods. HOURS: kernel theorems (§52); numeric
exponent tables (python). PRIOR: watson_tc0est_01
(Limaye Thm 20 quote: ACC0∘3PTF, s≤2^{n^eps(d)},
M≤2^{n^delta}, runtime O*(2^{n-n^eps(d)}) exact;
Qin: seed Õ(κ^{6+2eps}...), κ=min{k,m-k+1}), dial_14
(depth-2 moment survivor sketch; Gaussian closure fail),
dial_52 (§52 momentSum).

## 1. STACKING VERDICT: FAILS — pattern factor per level

MFCS25 counts assignments for ONE bottom 3-PTF layer
under ACC0 (watson C7, opened quote). Stacked estimator
for depth-d TC0 must, at each level, enumerate bottom-gate
output patterns jointly (middle outputs are latent):
pattern count per level `2^{m}` with `m = Θ(n^c)` gates.
Cost model `stackedCost c d n` (§52 def) recurses
`T_{d+1}(n) = 2^{n^c}·T_d(n)`, and
`stackedCost_ge` (DISCHARGED by induction):
`T_d(n) ≥ 2^{d·n^c}`.
Break arithmetic (DISCHARGED `stacked_exponent_ge` +
`stack_no_shape`): any runtime obeying the pattern lower
bound `2^{d·n^c}` (field `runtime_ge`) admits NO
`Tc0RuntimeShape` certificate at any `d≥2, c≥1`:
budget exponent `n − c₀n^δ` vs pattern exponent
`d·n^c ≥ n + (M+1)` eventually (choose `n=M+2` in proof;
gap `d·n^c − (n−c₀n^δ) ≥ n^c + c₀n^δ → ∞`).
Numeric terms (python): n=10⁴,d=2,c=1: stacked exponent
20000 vs budget ≈9997; n=10⁶,d=3,c=2: 3·10¹² vs ≈10⁶.
The `d·n^{eps}` compounding hoped for in tasking does
not occur: MFCS saving `n^{eps(d)}` is per single bottom
layer under ACC0 top (restriction complexity), and
stacking requires joint pattern enumeration at EVERY
level — exponent multiplies by gates-per-level, not by
eps. Exact failing term: `2^{n^c}` pattern factor per
level, compounded `d` times. Named field
`MissingLemma_MFCSStackHyp` (accurate + `runtime_ge`);
`mfcsStack_no_shape` conditional corollary DISCHARGED.

## 2. QIN BALANCE REGIME: CONDITIONAL SURVIVOR (depth-2, milestone-only)

Qin seed `κ^{6+2eps}` at balanced `κ=Θ(m)`, `m=n^c`
seed `n^{6c}` trivial (watson C4). Alternative banked
route: order-`r` moment closure with Venn-region joint
moments (dial_14 survivor sketch: cost exp(O(n/log n)),
bias O(1/r), depth≤2 only). Kernel pieces (§52):
`choose_le_pow_my` (`C(m,r) ≤ m^r`) and `momentSum_le`
(`Σ_{k≤r}C(m,k)2^k ≤ (r+1)(2m)^r`) DISCHARGED.
Cost at `r = n/log²n`, `m=n^c` (python):
log₂cost ≤ r·log₂(2m)+log₂(r+1): n=10⁶,c=2: ≈102864
≪ n=10⁶ (fits shape with room); bias scale 1/r ≈ 4·10⁻⁴.
Distinguished from dial_14 Gaussian failure (bias Θ(1),
e.g. −0.180004 shifted-threshold term): LP-midpoint
moment closure bias `δ_r/2` form vs Gaussian closure.
Named field `MissingLemma_Depth2BalancedMomentHyp`
(NOT inhabited; milestone-only): fields include
`err_le : err c n ≤ (log₂n)²/n` (n≥4),
`runtime_le : runtime c n ≤ (r+1)(2n^c)^r` with
`r = n/(log₂n)²`, balanced-head guard
`gates/4 ≤ κ`, plus `fast`. Verdict: conditional
survivor at depth-2 balanced heads only; depth≥3 and
general wires remain uninhabited (watson G1/G2).

## DOPPLER

Cluster: stacking/moment terms. N_before 2 (stacking
fits?; balanced depth-2 survivor?); N_after 2 (stacking
refuted kernel-exact; depth-2 moment conditional field
with cost/bias terms); zoom +1 (pattern-enumeration
level); error_named yes (pattern factor compounding
term; Gaussian-vs-LP closure distinction). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §50+§52 combined file (single clean build;
  overlap disclosure in dial_44 record applies to the
  prior aborted launches, not this build).
- Axioms: all `#print axioms` (271 incl. §52 prints:
  stackedCost_ge, stacked_exponent_ge, stack_no_shape,
  mfcsStack_no_shape, choose_le_pow_my, momentSum_le,
  depth2BalancedMoment_conditional) subsets of trio or
  none; `sorryAx` none; source grep `sorry|admit` no hits.
- HEAD at start `ef8e1722`/`65b181ae`; our files only in
  this commit (joint file commit with dial_44 §50).
- Numerics: python exponent/cost tables (scratch,
  uncommitted): stacking exponents vs budget at
  n=10⁴/10⁶; moment log-cost at n=10⁴/10⁶/10⁸.
