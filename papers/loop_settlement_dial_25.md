# Loop settlement_dial_25: sensitivity route CLOSED (sens/bs/deg ≤ n kernel-proved) + log-rank transfer refuted by DISJ family

Scope: Tier C frontier link + settlement-route diversity.
No P=NP/P!=NP claim. HEAD at start: dial_24 `badb9697`.

DECIDES: (1) whether sensitivity/degree inequalities can
yield superpolynomial circuit-size lower bounds (closure
test); (2) rank-to-size transfer shape test on explicit
matrix families (DISJ, INDEX-type, random). HOURS: kernel
closure bounds + exact counterexample arithmetic; one build
(with in-room proof repairs, receipts). PRIOR: dial_24
(KW monotone-grade; log-rank open UB O(rank)/LB Ω̃(log²rank);
sensitivity Huang 2019 named transfer), dial_23 (skeletons).

## 1. SENSITIVITY ROUTE: CLOSED for superpolynomial bounds (kernel-proved caps)

Kernel bounds (§31, DISCHARGED): for f : (Fin n → Bool) → Bool,
- `sensAt_le`: sensitivity at any input ≤ n (filter card ≤ univ).
- `blockFamily_card_le`: any family of pairwise disjoint
  sensitive blocks has ≤ n members (choose one coordinate per
  block, injective by disjointness) — so bs(f) ≤ n in the
  block-count form.
- `fourierDeg_le`: Fourier degree (max |S| with nonzero Walsh
  coefficient, integer-valued) ≤ n (every S ⊆ univ, card ≤ n).
Known inequalities (opened context dial_24: Huang 2019
resolution — sensitivity polynomially related to degree/block
sensitivity, survey arXiv:1912.05406 fetched): every
sens/bs/deg-based size inequality in the literature has the
form size ≥ (measure) or size ≥ (measure)/O(1) or dt ≥ bs —
all measures ≤ n by the kernel bounds above, hence any such
lower bound is ≤ n (decision-tree bounds dt ≥ bs also cap at
dt ≤ 2^n trivially but bs ≤ n caps the *derived* bound).
Even granting the strongest named form
`MissingLemma_SensToSizeHyp.size_ge_deg` (deg f ≤ sizeOf f,
§31 field), conclusion deg f ≤ n ⟹ size lower bounds via
degree alone are ≤ n: **superpolynomial bounds cannot come
from sens/bs/deg alone — route CLOSED for superpoly**,
exact term: measures capped at n. (Escaping inequalities
would need a measure not bounded by n — none in the
sens/bs/deg family; decision-tree complexity itself can be
2^n but dt ≥ size fails in general (Maj_n: dt=2^n leaves vs
size n gates — dt is an upper-bound measure for circuits,
not a lower-bound tool via sens).) §31 field
`MissingLemma_SensToSizeHyp` retained as the exact refused
transfer shape: its conclusion cap is the kernel theorem
`fourierDeg_le`.

## 2. LOG-RANK TRANSFER TEST: REFUTED by DISJ family (exact counterexample)

Transfer shape tested: `size(f) ≥ g(D(f))` with
g(s) = 2^{s^Ω(1)} (needed for superpoly from D=Θ(n)-type
bounds). Counterexample (candidate-internal exact):
DISJ_n (Alice x, Bob y ∈ {0,1}^n; output 1 iff x∧y=0):
- Deterministic communication D(DISJ_n) ≥ n (fooling set
  {(A, [n]∖A) : A ⊆ [n]} of size 2^n — dial_24 search-text
  Sherstov quote "easily seen to be a fooling set for
  DISJ_n, whence D(DISJ_n) ≥ n... tight bound D = n+1";
  each 1-rectangle contains ≤1 fooling pair ⇒ D ≥ n by
  rectangle counting, candidate-internal recomputation of
  the argument).
- Circuit size O(n): AND_i ¬(x_i∧y_i) formula, Θ(n) gates.
Hence size = Θ(n) with D = Θ(n): any transfer
size ≥ 2^{D^Ω(1)} is false (would force 2^{n^Ω(1)} ≤ O(n)).
Exact failing term: **D=Θ(n), size=Θ(n)** on DISJ_n.
INDEX-type matrices: D(INDEX_n)=Θ(log n) two-sided
(one-way log n + 1 bit), size poly — consistent, no
separation. Random matrices: D≈n, rank≈n (log-rank tight-ish
regime) — size of the associated functions is not governed
by D. Verdict: **rank-to-size transfer in superpoly form
REFUTED**; §31 `MissingLemma_RankToSizeHyp` (field
`size_ge : 2^{D n} ≤ sizeOf n`) recorded as refused shape.
What remains true (dial_24): KW monotone depth transfer
only. Log-rank conjecture itself (D vs log rank) stays open
per fetched page — irrelevant to size transfer by the DISJ
counterexample: even resolving it polynomially would not
yield superpoly size bounds via g.

## DOPPLER

Cluster: closure terms. N_before 2 (sens-route viability;
rank-transfer shape); N_after 2 (cap n on sens/bs/deg;
DISJ D-vs-size gap) — both closed as exact terms; net 0
(closures, not spawns); zoom +1 (measure caps);
error_named yes (deg≤n kernel; DISJ Θ(n)/Θ(n) exact).
ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §31 append (attempt 4; failures: placeholder
  sorries in first block-family draft (replaced by subtype-
  choice injOn proof), simp no-progress on Finset.mem_range
  (term proof), congr closing goal early (extra lines removed)
  — all in-room proof engineering, final build clean).
- Axioms: all `#print axioms` (140 incl. §31 prints) subsets
  of trio or none (`sensToSize_conditional` trio via field
  projection; `rankToSize_conditional` propext only);
  `sorryAx` none in final build; source grep `sorry|admit`
  no hits (pre-commit check).
- HEAD at start `badb9697` (dial_24); sister commits landed
  during loop (tip `286afdf7` at finish-check); our files only.
- DISJ fooling-set count and measure caps are exact
  candidate-internal arguments (no new numeric pass needed).
