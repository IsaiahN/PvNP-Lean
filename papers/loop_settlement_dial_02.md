# Loop settlement_dial_02: ACC0[MAJ] restricted estimator (M4) + star tomography analogue refutation

Scope label: original critical path, Tier C frontier link,
manufacture round 2. CONDITIONAL/restricted shapes only. No
P=NP claim, no P!=NP claim, no circuit lower bound claim, no
algorithm claim for TC0 or for general ACC0[MAJ]. `SepTC0`
remains milestone-not-settlement (dial_01); `SepAccMaj` below is
MILESTONE-ONLY at a restricted subclass, explicitly not TC0.

HEAD check (start of room, `git log` in PvNP-Lean): `37bd4466
loop_settlement_dial_01: TC0 dial-turn skeleton ...` — dial_01 is
HEAD and our two dial_01 files are clean in the tree.

DECIDES: (1) manufacture the census M4 sub-target — a depth>2
ACC0[MAJ] estimator by majority-gate restriction, with tie
quantification and error composition in `d`, dispositioned per
ground check, PASS only as a restricted-class conditional
survivor; (2) prove or refute a Hamming-star tomography analogue
at depth ≥ 3 with mixed charge `o(n)` on iterated MAJORITY;
(3) bind any survivor/refutation shape in
`lean/SettlementDialShadow.lean` (appended §8), kernel EXIT=0.
HOURS: census M-list re-read, dial_01 kill terms re-read as the
prior case, one candidate-internal numeric pass (exact tie
probabilities by trinomial convolution; scratch script in room
temp, values quoted below recomputed this room), one kernel
build; held apart from results.
PRIOR CASE: loop_settlement_dial_01 (Part 1 skeleton conditional;
Part 2 star fail: coverage `2^n`, mixed charge inherited,
η₁ = 0.479103; algebraic fail: `D₁ = n^(α/d)`); loop_tc0_gen_02
(product-law bias term, nested family); loop_tc0_gen_03
(amplification `A(Maj_m)`, C5′′ recurrence form).
ANALOGUE: census M3/M4 depth-3 test quoted below.
LIMIT: forall `(d, c)` inside each stated class; restricted-class
passes are never recorded as TC0 or general ACC0[MAJ] passes.

## CENSUS TARGETS (quoted verbatim, loop_settlement_census_01 §5)

- M3 (line 103): "Depth >= 3 TC0 estimator (Tier B mechanism
  extension) | Deterministic estimator at depth d >= 3 with root
  error tending to 0 (tc0_candidates_03:330-331 via
  loop_doppler_retro_01 line 123) | Candidate at depth 3 measured
  against the named bias floor: root bias must beat the
  fixed-order delta_r > 0 obstruction (bias 0.1 at round 3) on
  iterated-MAJORITY families | NEXP notin TC0 milestone only."
- M4 (line 104): "ACC0 with majority gates at depth > 2 (TC0
  manufacture continuation) | CAPP-style algorithm for ACC0[MAJ]
  at depth > 2 with nontrivial speedup | Same depth-3 test as M3
  restricted to majority gates; first failure term named per
  candidate as in tc0 rounds 1-3 | NEXP notin ACC0[MAJ]-type
  milestone only. Labelled milestone-only; does not settle."

Chain for this room, explicit: census M4 → candidate R1
(restriction-collapse on majority gates, §A) → ground checks →
rescope R2 (disjoint-support subclass DP, §B, survivor) → census
M3 unchanged (no TC0 estimator claimed); and dial_01 star fail →
candidate partition families (§C) → computed charge lower bound
(refutation for star/product families) → rescope: no depth≥3
tomography analogue outside the disjoint subclass.

## CLASS DEFINITIONS (precise, candidate-internal where the census is silent)

ACC0[MAJ] (general, for reference only): constant-depth-`d`
(`d > 2` here), poly-size (`≤ n^c`) circuits over `n` inputs with
gates AND, OR, NOT (unbounded fan-in) and MAJORITY gates
(unweighted threshold `Σ > m/2`; even fan-in padded to odd, tie
rule fixed as strict majority). No estimator is claimed for this
general class.

ACC0[MAJ]-disjoint (restricted subclass, the M4 survivor class):
the same gates/depth/size, plus every gate's child subcircuits
have pairwise disjoint input supports (read-once in the support
sense; sharing of wires between sibling subtrees is forbidden,
sharing the same input inside one subtree is already excluded by
pairwise disjointness at the lowest gate that joins them).
Depth `d > 2` arbitrary, size `≤ n^c`, quantifiers `∀ d, ∀ c`
inside this subclass.

Balanced family (tie analysis): iterated MAJORITY with disjoint
blocks, `Maj_{m_d} ∘ … ∘ Maj_{m_1}`, fan-ins `m_ℓ`, each level-ℓ
gate fed by disjoint level-(ℓ−1) outputs, each marginally fair
and (disjoint supports ⇒) independent given any input
restriction. F_repMaj^d (dial_01): level 1 is `n^c` copies of
`Maj_n`, upper levels majority; true acceptance `1/2`.

## A. CANDIDATE R1: restriction-collapse estimator on majority gates

Shape: random restriction `ρ_q` (each input live w.p. `q`, else
uniform fixed bit); propagate: a `Maj_m` gate collapses to a
constant iff the fixed votes decide it (`|#1_fix − #0_fix| > L`,
`L` = live inputs to the gate), else remains majority over its
live inputs; charge the level-ℓ tie (undetermined) probability
`τ_ℓ` per gate; estimate acceptance from the collapsed circuit.

Tie quantification (exact trinomial convolution, recomputed this
room; candidate-internal). `Pr[undetermined]` for `Maj_m`:

- m=21: q=0.5 → 0.987155; q=0.1 → 0.358007; q=0.01 → 0.036989.
- m=101: q=0.5 → 1.000000; q=0.1 → 0.687511; q=0.01 → 0.080251;
  q=0.001 → 0.008038; q=10⁻⁴ → 0.000804.

Scaling form (local-limit derivation, candidate-internal):
`τ(m,q) ≈ (2/√(2π))·√m·q = Θ(√m·q)` for `m q² ≪ 1` (check:
m=101, q=0.01 gives 0.0806 vs exact 0.080251). Per-level
composition on the balanced family (disjoint blocks ⇒ children
independent given `ρ`; determined children are fixed votes,
undetermined children are the live inputs at the next level, so
the effective live probability at level ℓ is `τ_{ℓ−1}`):

`τ_ℓ ≈ (0.8·√m_ℓ)·τ_{ℓ−1}`, hence `τ_d ≈ q·∏_{ℓ≤d}(0.8√m_ℓ)`.

Two regimes, both exact terms for check 1/2: (i) shrinking
fan-in `m_ℓ = n^{1/d}` (iterated Maj on `n` inputs):
`τ_d ≈ 0.8^d·√n·q` — needs `q ≪ n^{-c-1/2}` for a union bound
over `≤ n^c` gates; (ii) fixed fan-in `m` at every level:
`τ_d ≈ (0.8√m)^d·q`, the dial_01 amplification form
(`A(11) = 2.707` vs `0.8√11 = 2.65`) — needs `q` exponentially
small in `d`. In both regimes the collapse-probability side can
be made `o(1)` by choice of `q = q(d, c)` (the skeleton fields
are quantified `∀ d c`, so `q` may depend on `(d, c)`).

Exact failing term (check 2, averaging): a single restriction's
collapsed estimate is a bit. On the balanced family (true
acceptance `1/2`) it is wrong by exactly `1/2` whenever the top
gate collapses, which is w.h.p. in the regime above:
`E_ρ|est(ρ) − acc| = 1/2` exactly on this family. Averaging over
restrictions is exact (`E_ρ acc(C|ρ) = acc(C)`) but is the
`2^n` coverage identity (dial_01 A-R1); deterministically
finding an averaging set of restrictions with `o(1)` bias —
equivalently verifying one — is the original counting problem.
At the collapse regime `q ≪ n^{-1}` the live count is `< 1` in
expectation, so restrictions are essentially random assignments
and no small explicit averaging family is produced by the
candidate. R1 checks: 1 PASS-form (collapse side, quantified
above); 2 FAIL (exact term `1/2`); 3 FAIL (no opened
deterministic averaging-at-this-density source; randomized
restriction estimation is not the deterministic skeleton form);
4 FAIL (coverage/search term `2^n`); 5 PASS as a shape only (the
estimator fields §8 bind the survivor R2, not R1).

## B. CANDIDATE R2 (zoom): distribution DP on the disjoint subclass — CONDITIONAL SURVIVOR (MILESTONE-ONLY)

Zoom from the restriction instrument to the exact instrument it
was approximating: on ACC0[MAJ]-disjoint, sibling subtrees have
disjoint supports, hence independent outputs under uniform
inputs. Bottom-up DP: each gate returns the acceptance
probability of its subtree; a `Maj_m` gate over independent
Bernoulli(`p_j`) children returns `Pr[Σ > m/2]` by
Poisson-binomial convolution (`O(m²)`), AND/OR/NOT likewise
(`O(m)`). Total time polynomial in size (hence in `Tc0RuntimeShape`
at the skeleton's constant-suppressed grade), error exactly `0`,
at every depth `d > 2` and size exponent `c` inside the subclass.
This is a candidate-internal exact derivation (independence is
disjointness, nothing external is invoked); in Lean it is bound
as the named field `AccMajEstimatorHyp.accurate_disjoint` (§8),
not formalized — same packaging as every sister skeleton, stated
here rather than disguised.

Rescope boundary (load-bearing): outside disjointness the DP
convolution is the gen_02 product law and fails by its exact
bias term (η₁ = 0.479103 at m = 101 on F_nested). The subclass
restriction is therefore not cosmetic: R2 is a survivor for
ACC0[MAJ]-disjoint only, M3/TC0 unchanged.

Checks R2: 1 PASS restricted (`∀ d > 2, ∀ c`, disjoint subclass);
2 PASS restricted (error `0`); 3 PASS candidate-internal (exact
independence computation; no external gate theorem invoked, and
none is claimed for the transfer diagonalization, which stays
the named `AccMajSepTransferHyp.transfer` field);
4 PASS restricted (polynomial DP ≪ `2^{n−n^δ}`; runtime field
`fast` carried in Lean); 5 PASS (kernel §8 below).
Disposition: **conditional survivor at the restricted class,
labelled MILESTONE-ONLY.** Remaining named items for M4: the
restricted transfer field, the four verdict Props at import, and
Lean formalization of the DP correctness field (packaging, not
a new mathematical term at the paper level).

## C. STAR TOMOGRAPHY ANALOGUE AT DEPTH ≥ 3: REFUTATION FOR STAR/PRODUCT FAMILIES, TRADEOFF BOUND FOR SUBCUBES

Question: a partition family of `{0,1}^n` with mixed charge
`o(n)` on iterated MAJORITY at depth `d ≥ 3`, charge =
`mixedVars` = number of live input variables in gates with
nonzero mixed residual on the cell (dial_01 definition).
Families computed (candidate-internal, exact where stated):

(a) Hamming-star products / any product cell `A × B` with no
coordinate fixed and both half-projections non-singleton on the
gate support. On F_repMaj^d (every `d ≥ 2`): each level-1
`Maj_n` is undetermined on every such cell (no votes fixed, both
values attained) and genuinely mixed, so `mixedVars = n` —
exactly, at every cell, every block size, every radius.
On disjoint iterated Maj with halves aligned to top-level
blocks: level-1 gates can be one-sided (charge 0 at level 1),
but the top majority gate reads children from both halves and
is undetermined on the cell, so its support charge is `n`.
Depth-recursive product partitions: the top gate always straddles
some recursion level's halves unless a side is fixed/singleton,
in which case the family is subcube-type, case (b).
Refutation term: `mixedVars = n` (not `o(n)`) for star/product
families on both test families, all `d ≥ 2`.

(b) Regular subcube partitions (`ℓ` live coordinates per cell,
`2^{n−ℓ}` cells). On F_repMaj: `E[charge] = ℓ·Pr[|margin| ≤ ℓ]`
over the `n−ℓ` fixed votes; exact values recomputed this room:
n=101, ℓ=5 → 1.9497; ℓ=10 → 7.0553; ℓ=20 → 19.4869;
n=401, ℓ=20 → 13.8894; ℓ=40 → 38.5951. Local-limit lower bound
(candidate-internal): `E[charge] ≥ c·ℓ²/√n` in this regime
(numeric ratio to `ℓ²/√n` between 0.48 and 0.71 in all five
cases), so charge `o(n)` forces `ℓ = o(n^{3/4})` — but the
coverage identity `#cells · 2^ℓ = 2^n` makes independent per-cell
processing total `2^n` at every `ℓ`: no saving without
cross-cell aggregation. The only aggregation exhibited is the
block-sum profile of §B, whose count is `(k+1)^{n/k}` on disjoint
iterated Maj (log₂ = 345.9 at n=1000, k=10; 66.6 at k=100,
recomputed) — i.e. exactly the disjoint subclass DP, unavailable
for general depth≥3 circuits (shared supports: profile =
joint pattern of undetermined children, `2^{#undet}` range).

Verdict: **refuted for Hamming-star/product partition families**
(charge `= n` exact); **tradeoff bound for subcube families**
(`E[charge] ≳ ℓ²/√n` and coverage `2^n`). This extends dial_01
R2 from a dichotomy on one estimator to a bound statement over
the named partition families. No depth≥3 tomography analogue
for general THR/TC0 is constructed; the disjoint-profile
aggregation is §B's restricted survivor, not a TC0 mechanism.

## GROUND-TEST TABLE (this round)

1 forall (d,c) in stated class; 2 error o(1)/progress;
3 opened/internal support; 4 runtime; 5 kernel shape.

- R1 restriction-collapse (general ACC0[MAJ]): 1 PASS-form on
  collapse side only (`τ_d ≈ q·∏0.8√m_ℓ`, quantified);
  2 FAIL exact term 1/2 (single-restriction estimate, balanced
  family); 3 FAIL; 4 FAIL coverage `2^n`; 5 shape PASS (§8).
- R2 distribution DP (ACC0[MAJ]-disjoint): 1 PASS restricted;
  2 PASS restricted (err 0); 3 PASS candidate-internal exact;
  4 PASS restricted (poly); 5 PASS (§8 kernel). MILESTONE-ONLY.
- C star/product partitions: charge `= n` exact (refuted);
  C subcube partitions: `E[charge] ≥ cℓ²/√n` + coverage `2^n`
  (tradeoff bound); checks 1–4 FAIL as an estimator mechanism
  outside the disjoint subclass; 5 shape PASS (dial_01 §6 fields).

## KERNEL NOTE

`lean/SettlementDialShadow.lean` §8 appended this round (sisters
untouched): `SepAccMaj`, `AccMajEstimatorHyp` (disjoint-guarded
accuracy field), projections `accMajEstimator_accurate_conditional`
/`_runtime_conditional`, constructions
`accMajEstimator_of_sepTC0Hyp` (general ⇒ restricted) and
`accMajEstimator_of_star` (star budget as restriction),
`AccMajSepTransferHyp`, `HierarchyStepAccMajHyp`,
`transfer_iff_hierarchyStep_AccMaj`, `sepAccMaj_of_estimator`,
`AccMajPinHypV3`, `accMaj_prog_instance_final` (five-conjunct
mirror, milestone-only). Build receipt in §Receipts.

## DOPPLER FIELDS (instrument readings, not evidence)

Counting rule as dial_01/gen_03 (N = distinct named open terms
for the targeted cluster; net = closed − spawned; ETA undefined
at rate 0; error_named yes on a named failing term). Cluster:
M4 estimator manufacture.

- N_before 3 ESTIMATE (general ACC0[MAJ] estimator term, star
  mixed-charge term, restricted transfer term — the transfer
  term carried from dial_01, not spawned here); N_after 2
  ESTIMATE (restricted transfer field; Lean formalization of the
  DP field — packaging term, counted here so the closure is not
  double-counted: the subclass estimator term closes at the
  paper level by §B's exact DP, the star-charge term closes as
  the §C bound for the named families); net shift +1 by count;
  zoom depth +2 (class, then support restriction, then
  estimator instrument); error_named yes (exact terms: single-
  restriction error `1/2`; star/product charge `= n`;
  subcube `E[charge] ≥ cℓ²/√n`).
- Combined ETA: undefined (M3/TC0 estimator closure rate remains
  0; the M4 closure is subclass-only and does not rate the TC0
  term).

## STOP CONDITION

M4 disposition: conditional survivor at ACC0[MAJ]-disjoint
(MILESTONE-ONLY, not TC0, not general ACC0[MAJ]), with the
restriction-collapse candidate refuted on its exact averaging
term and zoomed into the DP survivor. Star tomography analogue:
refuted for star/product families (charge `= n`), tradeoff bound
for subcubes; no general depth≥3 construction. M3 (TC0 estimator)
unchanged by this room. No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`, `lake env
  lean SettlementDialShadow.lean` in PvNP-Lean/lean) →
  BUILD-END EXIT=0 on the first attempt for the §8 append.
  Warnings: linter unused-binder-name only, no errors.
- Axioms: all `#print axioms` declarations (33 total incl. the
  seven new §8 prints) report subsets of the standard trio or no
  axioms; `sorryAx` in none. Source grep `sorry|admit` in
  `SettlementDialShadow.lean`: no hits.
- HEAD/census recheck at finish: dial_01 `37bd4466` was HEAD at
  start; unrelated sister commits landed during the loop
  (HEAD at finish `4881c0bd`); census M3/M4 statements quoted
  from `loop_settlement_census_01.md:103-104` as landed.
- Numerics: exact tie probabilities, subcube charges, and
  profile counts recomputed this room by a scratch python script
  (temp dir, not committed); values quoted inline.
- Commits: `lean/SettlementDialShadow.lean` (append §8) +
  `papers/loop_settlement_dial_02.md` only (hash in room report).
