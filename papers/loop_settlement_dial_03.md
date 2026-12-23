# Loop settlement_dial_03: general partition charge/savings tradeoff + non-disjoint ACC0[MAJ] correlated-DP failure

Scope: Tier C frontier link, manufacture round 3. All bounds
below are candidate-internal derivations for the named families
(exact counting shown); no P=NP/P!=NP claim, no TC0 claim.
`SepTC0`/`SepAccMaj`/`SepAccMajGen` are milestone-not-settlement
shapes (dial_01/02).

HEAD check (start): `013dff33 loop_settlement_dial_02` is HEAD
in PvNP-Lean; our dial_02 files clean.

DECIDES: (1) extend the dial_02 star refutation to ALL subcube
partitions on F_repMaj^d — a mixed-charge lower bound, or an
escaping partition with computed charge and cost; (2) test the
distribution DP on general (overlapping-support) ACC0[MAJ] with
computed bias — survivor or exact failing term; (3) bind the
rescope in Lean §9. HOURS: derivation + one exact numeric pass
(binomial sums, recomputed this room; scratch script in temp);
one kernel build. PRIOR: dial_01 (star enumerate/drop dichotomy),
dial_02 (star/product charge = n; DP survivor on disjoint
subclass; restriction tie scaling τ ≈ 0.8√m·q), gen_02
(product-law bias 0.479103 on F_nested; mean-gap term 0.1),
gen_03 (amplification recurrence form).

## 1. GENERAL PARTITION BOUND ON F_repMaj^d: tradeoff theorem + charge-only escapes

Setup. F_repMaj^d (any fixed d ≥ 2; copy layers pad to d ≥ 3):
level 1 is copies of Maj_n (n odd), every upper level is majority
over copies of the level below, so the whole circuit computes
Maj_n. A cell S ⊆ {0,1}^n is *mixed* iff Maj_n is nonconstant on
S; mixedVars(S) = ℓ_S (live/varying coordinates of S) if mixed,
else 0 (support is all coordinates). Partitions are into
subcubes (products of stars are handled in dial_02: charge = n).
μ := total mass of mixed cells `Σ_{S mixed}|S|/2^n`;
Ē := size-weighted E[mixedVars] ≥ μ (mixed ⇒ ℓ_S ≥ 1);
savings exponent `s := n − log₂(#cells)`. Theorem (candidate-
internal, proof below): for every subcube partition,

  **μ + 2^{−s} ≥ A_n := C(n,(n+1)/2)/2^n**,  hence
  **Ē ≥ A_n/2  OR  s ≤ 1 − log₂(A_n/2) = (1/2)·log₂(πn/2) + O(1)**.

Proof. Let M⁺ = {x : Σx = (n+1)/2}, |M⁺| = C(n,(n+1)/2). A
constant-1 subcube contains at most one M⁺ point: const-1 ⇒
fixed ones a ≥ (n+1)/2, and an M⁺ point in it needs
a + (live ones) = (n+1)/2, forcing a = (n+1)/2 and live ones = 0
— exactly one point. A constant-0 subcube contains no M⁺ point.
A mixed subcube contains at most |S| M⁺ points. Counting M⁺
over the partition: `|M⁺| ≤ #cells + Σ_{mixed}|S|`, divide by
2^n: `A_n ≤ 2^{−s} + μ`. ∎ (Depth-independence: the function is
Maj_n at every level of F_repMaj^d, so B(n,d) = B(n) for all
d ≥ 2; the d-dependence enters only through copy-layer count.)

Charge-only form is FALSE — two escaping partitions, computed:
(i) Sequential decision-tree partition (fix coordinates in order
until a strict majority of fixed votes decides Maj_n): every
cell is Maj-constant, so mixedVars = 0 on all cells (max charge
0, average 0 — refuting "a cell with mixedVars = n or avg ≥ B>0"
as a charge-only statement). Exact cell count: const-1 leaves
stop exactly at (n+1)/2 fixed ones, each containing exactly one
M⁺ point, and symmetrically below, so #cells = 2·C(n,(n+1)/2)
exactly; savings s_DT = n − log₂(2·C(n,(n+1)/2)): n=101 → 2.665,
n=401 → 3.652, n=11 → 1.148 (recomputed; grows as
(1/2)log₂(πn/2) − 1, never n^δ). Per-cell processing ≥ #cells,
so runtime ≥ 2^{n−s_DT}: no `2^{n−n^δ}` saving.
(ii) Pair partition (perfect matching along e₁): cells
{x, x+e₁}; mixed iff the remaining n−1 coordinates tie exactly,
max charge 1, E[charge] = C(n−1,(n−1)/2)/2^{n−1} ≈ √(2/(π(n−1)))
(n=101: 0.079589, recomputed), #cells = 2^{n−1}, s = 1.
Both escapes saturate the tradeoff dichotomy above (E=0 forces
s ≤ (1/2)log₂n + O(1); pairs have E ≈ A_n·√2 > A_n/2).

Decision on `MissingLemma_StarMixedBoundHyp`: as a charge-only
field it is satisfiable trivially (charge 0, decision tree) and
therefore insufficient for an estimator speedup. The deciding
field is joint: `MissingLemma_PartitionChargeTradeoffHyp`
(bound in Lean §9 verbatim: `mu + 2^{-s} ≥ C(n,(n+1)/2)/2^n ∧
avgCharge ≥ mu`) plus a savings field `s ≥ n^δ`. Under both,
the tradeoff forces Ē ≥ A_n − n^{−δ}·… i.e. Ē ≥ A_n/2 for large
n — still `o(n)`, so charge magnitude is not the obstruction;
the obstruction is that savings `s ≥ n^δ` with Ē small is
impossible, and Ē ≥ A_n/2 at savings regime means a constant
fraction (≈√(2/(πn))) of mass sits in mixed cells each costing
enumeration — the estimator-relevant cost is #cells, bounded
below by the same inequality. Scope note: arbitrary-set cells
(not subcubes/products) escape trivially (Maj⁻¹(0)/Maj⁻¹(1) as
two cells, charge 0, #cells=2) but are outside the stated
subcube/product scope and have no subcube processing cost model.

## 2. NON-DISJOINT ACC0[MAJ]: correlated DP fails on shared-block family (exact term)

Computed family (depth 2, padded to any depth ≥ 3 by triple-copy
Maj identity layers, acceptance/bias unchanged): shared block
σ ∈ {0,1}³ common to all level-1 gates; private blocks of 3 bits
per gate; `y_j = Maj₇(shared, private_j, const 1)`; top
`z = Maj_m(y_1,…,y_m)`. All gates are unweighted majority (the
const-1 wire is a constant input), sizes polynomial, supports
overlap exactly on the shared block.
Exact numbers (recomputed this room by binomial sums):
p(σ) = Pr[y_j=1|σ] for σ=0,1,2,3 is 1/8, 1/2, 7/8, 1 with weights
1/8, 3/8, 3/8, 1/8; marginal p̄ = 0.656250 (mean-gap over 1/2:
0.156250, cf. gen_02's 0.1 term); Cov(y_i,y_j) = E[p(σ)²]−p̄² =
0.507812 − 0.430664 = 0.077148 > 0. True acceptance
`E_σ[Pr(Maj_m Bern p(σ))]` vs product-DP `Pr(Maj_m Bern p̄)`:
m=5 bias +0.090967; m=11 +0.174407; m=21 +0.243960; m=51
+0.301793; m=101 +0.311880; limit m→∞: true → 0.687500
(= (3·½+3·1+1·1)/8), product → 1, **bias → 5/16 = 0.312500**.
Tie scaling on the same gates (dial_02): Maj₇ undetermined prob
under ρ_q is 0.216576/0.021873/0.002187 at q=0.1/0.01/0.001
(formula 0.8√7·q: 0.211660/0.021166/0.002117) — tie collapse is
not the obstruction; correlation through σ is.
Error composition in d: copy-layer padding embeds the depth-2
term at every depth ≥ 3 with bias unchanged, so total DP error
≥ 0.311880 (m=101) for all d — not o(1).

Exact failing term / breaking structure: DP convolution at a
Maj gate requires (mutual) independence of its children. A
shared input block feeding ≥2 children with nonconstant
conditional marginal p(σ) (spread here [1/8, 1], the dominant-
influence/common-cause structure) makes children an exchangeable
mixture; the product law replaces `E_σ F(p(σ))` by `F(E_σ p(σ))`
and the Jensen gap at the majority threshold is the computed
bias. This is the gen_02 middle-wire term in Maj-only form
(nested-threshold bias 0.479103 there; 5/16 here), and it breaks
convolution at the first gate whose children share a
pivotal-probability-positive common input.

Checks (general ACC0[MAJ] DP): 1 FAIL (family at every d≥3,
every c with m gates); 2 FAIL (exact term 0.311880, m=101);
3 FAIL `MissingLemma_CorrelatedMajDPHyp.accurate_general`
(no opened source; computed refusal); 4 PASS (DP is poly-time —
runtime was never the term); 5 PASS as bound field (§9).

Rescope survivor: ACC0[MAJ]-indep — children mutually
independent at every gate (strictly weaker restriction than
disjoint supports; disjoint ⇒ independent). DP convolution is
exact there (same candidate-internal argument as dial_02 §B,
independence now the named predicate). Checks restricted: 1–5
PASS at the class, MILESTONE-ONLY. Bound in Lean §9:
`AccMajGenEstimatorHyp` (`accurate_indep`), `SepAccMajGen`,
`AccMajGenSepTransferHyp`, `transfer_iff_hierarchyStep_AccMajGen`,
`sepAccMajGen_of_estimator`, `AccMajGenPinHypV3`,
`accMajGen_prog_instance_final`, plus constructions
`accMajGenEstimator_of_sepTC0Hyp` and
`accMajEstimator_of_accMajGenEstimator` (restriction direction;
the converse is false and not asserted). `SepAccMajGen` is
milestone-not-settlement; general ACC0[MAJ] has no survivor.

## 3. KERNEL NOTE

§9 appended; build in §Receipts. New named fields verbatim:
`MissingLemma_CorrelatedMajDPHyp.accurate_general` (refused
off-class above), `MissingLemma_PartitionChargeTradeoffHyp.bound`
+ `.charge_ge_mu`, `AccMajGenEstimatorHyp.accurate_indep`,
`AccMajGenSepTransferHyp.transfer`.

## DOPPLER (instrument, not evidence)

Cluster: general-partition + general-MAJ estimator terms.
N_before 2 ESTIMATE (star mixed bound field as sufficient
estimator field; general ACC0[MAJ] DP term); N_after 2 ESTIMATE
(partition tradeoff field — the sufficient field is now joint
charge+savings; correlated-DP field, refused off-class); net 0
(charge-only sufficiency term closed negatively, joint tradeoff
term spawned; general-DP term refined to the independence
rescope); zoom +2 (partition cost model, then support-overlap
structure); error_named yes (5/16 limit bias; s_DT = Θ(log n)
exact cell count 2·C(n,(n+1)/2)). ETA undefined (TC0 rate 0).

## STOP

(1) Charge-only bound FALSE (decision-tree escape, charge 0,
#cells = 2·C(n,(n+1)/2) exact); correct statement is the
tradeoff μ + 2^{−s} ≥ A_n for all subcube partitions on
F_repMaj^d, all d ≥ 2 — decides `MissingLemma_StarMixedBoundHyp`
as insufficient alone. (2) General ACC0[MAJ] DP FAILS by exact
shared-block bias (0.311880 @m=101, limit 5/16); survivor
rescopied to ACC0[MAJ]-indep, MILESTONE-ONLY, §9 kernel-bound.
No P=NP/P!=NP claim.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`, `lake env
  lean SettlementDialShadow.lean`) → BUILD-END EXIT=0 for the §9
  append (one in-room correction before building: restriction
  direction of the §8↔§9 estimator construction, corrected to
  `accMajEstimator_of_accMajGenEstimator`). Warnings: linter
  unused-binder-name only.
- Axioms: all `#print axioms` declarations (41 incl. eight new
  §9 prints) subsets of the standard trio or none; `sorryAx` in
  none. Source grep `sorry|admit`: no hits.
- HEAD at start and finish: dial_02 `013dff33` (no sister commits
  landed during this loop at finish-check time).
- Numerics: shared-block bias table, tie probabilities, middle-
  layer/decision-tree/pair-partition counts recomputed this room
  (scratch python, temp, uncommitted).
