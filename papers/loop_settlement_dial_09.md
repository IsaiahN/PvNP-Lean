# Loop settlement_dial_09: PRG estimator (HHTT wire-bounded survivor) + L2-composition and small-bias refusals

Scope: Tier C frontier link, manufacture round 9 (PRG and
L2-approximation strata). No P=NP/P!=NP claim, no TC0 claim;
milestone-only labels carried. HEAD at start: `33a3f49d`
(dial_07), dial_08 banked beneath sister tip at finish-check.

DECIDES: (1) PRG sample-space estimator — required object,
opened seed lengths, candidate fooling recursion; (2) L2
polynomial composition with anticoncentration — recurrence
solved or exact failing term. HOURS: opened-source fetch
(author page + CCC abstract, quotes below), exact numeric
pass (L1 Fourier norms by FWHT/brute force, recomputed);
one kernel build. PRIOR: dial_03 (shared-block Cov term),
dial_08 (δ_r shape bias), gen_03 (product-degree kill),
gen_01 (amplification recurrence).

## 1. PRG ESTIMATOR: wire-bounded SURVIVOR via opened HHTT theorem; general TC0 outside wire budget

Required object (precise): explicit sample space
S ⊆ {0,1}^n, |S| = 2^s, s ≤ n − n^Ω(1), fooling every depth-d
size-≤n^c threshold circuit's acceptance within o(1):
`|Pr_{x∈S}[C(x)=1] − Pr_uniform[C=1]| = o(1)` uniformly over
the class. Estimator = average over S (deterministic,
runtime 2^s·size).

Opened sources (fetched this room, quotes exact):
- Hatami–Hoza–Tal–Tell, FOCS 2021 / ECCC TR21-002 (author page
  fetched): "This PRG fools circuits with depth d∈N and
  n^{1+δ} wires, where δ = 2^{−O(d)}, using seed length
  O(n^{1−δ}) and with error 2^{−n^δ}. This tightly matches
  the best known lower bounds for this circuit class."
  (wires = wire count, not gate count.)
- Kumar, CCC 2023 (DROPS abstract fetched): GC⁰(log m)
  interpolation class (gates constant above weight log m):
  "seed length O((log m)^{d−1} log(m/ε) log log(m)) PRG against
  size-m depth-d GC⁰(log m) circuits" — strictly weaker class
  than TC0 (biased gates only above threshold log m).

Candidate (zoomed from small-bias, §2): enumerate the HHTT
sample space. On the wire-bounded class
(wires ≤ n^{1+δ(d)}, δ(d) = 2^{−O(d)}): seed
s = O(n^{1−δ}), runtime 2^s·poly(n) ≤ M·2^{n−c₀n^{δ/2}}·… fits
Tc0RuntimeShape at each fixed d (δ(d) > 0 fixed per class;
skeleton fields are per-(d,c)), error 2^{−n^δ} = o(1).
Nested-MAJORITY test: subfamilies with wires ≤ n^{1+δ}
(e.g. ≤ n^{δ} nested gates over n inputs) inherit error
≤ 2^{−n^δ} by the theorem — no recomputation needed, and no
claim beyond the wire budget: the dial_03/gen_02 nested
family with Θ(n^c) gates over n inputs has Θ(n^{c+1}) wires,
outside budget for every fixed δ(d) once c ≥ 1, so HHTT gives
nothing there (exact failing term outside class: wires
n^{c+1} vs budget n^{1+δ(d)}).
Uniformity in d: δ(d) = 2^{−O(d)} → 0; per fixed d the shape
fits, but ∀d quantifier with d growing in n (d = ω(log n))
makes δ(d)·log n → s → n: the class and the saving both
degenerate — recorded as the uniformity boundary (skeleton
fields are ∀d c with per-(d,c) constants, so fixed-d
survival is the honest statement).
Checks (wire-bounded class): 1 PASS-restricted (∀d,c inside
wire budget); 2 PASS (error 2^{−n^δ}); 3 PASS at restricted
class (opened HHTT theorem, quoted above; GC⁰ result is
strictly weaker and not used for TC0); 4 PASS restricted
(runtime shape at fixed d); 5 PASS (§15 kernel).
**Disposition: conditional survivor at wire-bounded TC0,
MILESTONE-ONLY** (`PrgTc0EstimatorHyp`, `SepTc0Wire`,
`transfer_iff_hierarchyStep_Tc0Wire`,
`tc0Wire_prog_instance_final`; fooling content carried by
`accurate_wirebounded`, discharged by citation at paper level,
not formalized). General TC0 (wires Θ(n^{c+1})): FAIL by the
wire term above; no opened source fools it at seed
≤ n − n^Ω(1).

Small-bias sub-candidate (dial round, refused): ε-biased
space, seed O(log(n/ε)). Per-gate fooling ≤ ε·‖ĝ‖₁ (Fourier:
acceptance difference = Σ Ŝ·bias_S): measured ‖Maj_m‖₁ =
3.5, 6, 10.375, 18.25 (m=5,7,9,11); comparison (nested
threshold) gates max_t ‖·‖₁ ≈ 0.72n (brute force n≤10);
AND_k ‖·‖₁ ≤ 3 (analytic). Composed whole-circuit L1 at test
sizes is polynomial (Maj∘Maj/Maj∘AND FWHT: 7.0@9 … 50.7@16;
dial_03 shared family 81.5@n=18). Influence recursion over
levels needs layer-output independence (dial_03 Cov term is
exactly the obstruction when supports overlap). Decisive
refusal at general class: HHTT tightness (opened quote:
seed O(n^{1−δ}) "tightly matches the best known lower
bounds") — an ε-biased space with ε = 2^{−n^δ} has seed
O(n^δ) ≪ n^{1−δ} and would contradict that lower-bound
matching on the wire-bounded class; so per-gate fooling
cannot compose to general depth-d fooling at that seed.
`MissingLemma_SmallBiasTc0Hyp.accurate` refused (general);
restricted disjoint/independent recursion is §9's class.

## 2. L2-APPROXIMATION COMPOSITION: FAIL — anticoncentration does not contract below total influence; η(D) term

Candidate: replace each threshold gate by degree-D polynomial
(Razborov-type L2 approximation, per-gate L2 error η(D)),
truncating back to degree D after each level (re-approximation
in original inputs), cost/Space per level n^{O(D)} via moments.
Error propagation (candidate-internal): a Maj_m gate's output
L2-sensitivity to child errors is its total influence
Θ(√m) (not an anticoncentration contraction): if children
have L2 errors η_i, gate sum error L2 ≤ Σ_i (influence-weighted)
→ acceptance error ≤ Θ(√m)·η̄ per level — the same
amplification A_ℓ = Θ(√m_ℓ) as gen_01/dial_01 (anticoncentration
Pr[|S−t|≤Δ] ≤ O(Δ·√m/‖w‖) gives flip probability ≤ C·Δ/√m·√m =
C·Δ with Δ = √m·η̄, i.e. factor Θ(√m) again; Carbery–Wright
deg-D form gives factor D·Δ^{1/D} ≥ Δ-side no contraction for
Δ ≪ 1 at D ≥ 2). Recurrence: `E_{ℓ+1} ≤ A_ℓ·E_ℓ + η_ℓ`,
`A_ℓ = Θ(√m_ℓ)`, solved `E_d ≤ Σ_ℓ η_ℓ·∏_{k>ℓ}A_k`.
Per-level η(D) for Maj_m: best degree-D L2 error² =
W_{>D}(Maj_m) = Θ(1) for D = o(√m) (Fourier weight of Maj_m
concentrates at levels Θ(√m); gen_03 exact anchors
W_{>1}(Maj₁₁)=0.333817), decaying only for D ≫ √m.
Uniformity: need η(D) ≪ ∏A⁻¹ ≈ n^{−c(d−1)/2}, i.e.
D²/m ≫ c(d−1)/2·log n with m ≤ n^c: at (d,c)=(3,2),
D ≫ n·√log n ⇒ moment cost 2^{Θ(D log n)} ≫ 2^n — FAIL
check 4 by exact term D log n at (3,2) (same incompatibility
shape as gen_01, now with D²/m in place of r). At c=1, fixed
d≥3: D = √(nd)·ω(1) fits cost — recorded as the in-region
conditional pass, NOT a ∀(d,c) pass. Truncation term at upper
levels: re-approximating a depth-ℓ function by degree-D
polynomial in original inputs is the whole-circuit Fourier
tail (dial_01 B-R1 benchmark: D needed ≈ 15–41 at n=25–121
already at depth 2, growing ~n^{0.44} there) — ungrounded as
a uniform field (no opened source bounds depth-d truncation
at D = poly(n^{<1}) uniformly in d). Checks: 1 FAIL ((3,2)
term above); 2 FAIL outside c(d−1)<2-type region / Θ(1)
after composition at fixed D; 3 FAIL
`MissingLemma_L2ApproxCompositionHyp.accurate` (Razborov
opened only for Maj gates over Boolean inputs, not for
truncated depth-d composition — gen_03 disposition carried);
4 PASS conditional in-region (2^{O(D log n)}), FAIL at
(3,2); 5 PASS as bound field (§15). **Disposition: FAIL
general; anticoncentration answers the product-degree form
of gen_03 only by relocating the failure to η(D) vs A^d,
which is the same incompatibility in D²/m coordinates.**

## DOPPLER

Cluster: PRG/L2 terms. N_before 2 (general TC0 PRG at seed
≤ n−n^Ω(1) — open as stated; L2 truncation uniformity term);
N_after 2 (wire-budget term: wires Θ(n^{c+1}) vs n^{1+δ(d)};
truncation-tail term at depth ≥3); net 0 (wire-bounded
survivor spawned at restricted class, general term refined to
wire measure); zoom +2 (seed parameter δ(d), then degree D);
error_named yes (wire term n^{c+1} vs n^{1+δ(d)}; η(D)=Θ(1)
for D=o(√m)). ETA undefined.

## STOP

PRG: conditional survivor at wire-bounded TC0 via opened
HHTT (seed O(n^{1−δ(d)}), error 2^{−n^δ}, wires ≤ n^{1+δ(d)}),
MILESTONE-ONLY; general TC0 outside wire budget, small-bias
refused by tightness + independence term. L2 composition:
FAIL — recurrence solved, anticoncentration = influence
amplification in disguise, η(D) vs A^d incompatibility at
(3,2). No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §15 append. Warnings linter-only.
- Axioms: all `#print axioms` (71 incl. six new §15 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `33a3f49d` (dial_07) with dial_08 `317b35e1`
  banked; sister commits landed during the loop (finish-check
  tip `6034f07f`); our files only in this commit.
- Opened sources fetched this room: Hoza author page (HHTT
  abstract verbatim), DROPS CCC 2023 abstract (Kumar GC0).
  FOCS PDF direct fetch failed (recorded; author-page quote
  used instead, same text as proceedings abstract).
- Numerics: L1 Fourier norms (Maj_m brute force, comparison
  max over t n≤10, composed families FWHT n≤18, AND_k analytic
  ≤3), HHTT seed/saving table at n=10⁶ — scratch python in
  temp, recomputed this room. One discarded computation: a
  lexicographic threshold at exactly 2^{n−1} is a dictator
  (L1=1); quoted comparison values are max over all t.
