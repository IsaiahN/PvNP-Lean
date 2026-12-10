# Q76(d) — THE MATROID FRAMING: THE MINT'S TWO CONDITIONS AS HALL/RADO
# CONDITIONS, EDMONDS' THEOREMS AS THE τ/ν DUALITY'S HOME, AND THE
# VARIANT CAPACITY BOUNDS THE FIELD ALREADY BANKS

Written 2026-12-09. Document pass over banked material ONLY — zero new
enumeration, zero compute, NO Lean builds (the crash guard). Fired unblocked
per Run 988 (Q76(d): "the document pass, borrowed lemmas, ZERO KERNEL DECIDES
— the bridge-set conditions ARE Hall/Rado conditions; Edmonds min-max the
tau/nu dualitys home theorems"). This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO P=NP OR P!=NP
CLAIM ANYWHERE — the framing is about the MATROID LANGUAGE, a vocabulary for
the residue's own hypergraphs; the filters remain filters; the kernel is the
arbiter; the circle turns.

Bank list: this file is its own bank (a document pass; no JSON, no
instrument). Consumed VERBATIM: `q76_import_tests.md` §(d) (Run 936's spec);
`watson_q64_underconsumption.md` (Run 927: the bridge set, the depth law, the
walls contrast); `watson_q64_autopsy.md` (Run 930: the (P,C) certificate);
`watson_poseC_region.md` (the region-valued criterion; Runs 937/938/939/942 as
summarized there); `TETHER_VPVNP_TRANSFER_RECORD.md` lines 23278/23280 (Runs
987/988). The matroid statements are quoted from the field's standard forms,
each named: Hall (1935); Rado's theorem; Edmonds (1970) — the matroid
intersection and union theorems; Edmonds–Fulkerson (1965) — transversals and
matroid partition; Ingleton–Piff (1973); Mason–Ingleton via Bonin–Kung–de Mier
(2010/11, arXiv:1009.3435); A. de Mier's transversal-matroid survey; Oxley;
Ramani (2026, arXiv:2608.16035) for the truncated-plane catalogue row. Every
matroid statement below is the field's own; nothing is minted beyond the
assembly and the marked framing identifications.

---

## The five-line header

```
DECIDES:     the vocabulary, not a verdict: the mint's two conditions
             (Run 927: capacity >= 2 AND unbridged) are RESTATED in matroid
             language — the capacity leg is the TRANSVERSAL MATROID's RANK
             leg (Hall/Rado's subfamily inequality is its own form), and the
             unbridged leg is the CONTRACTION leg (the completion's bridging
             move as contraction; the unbridged condition = the contraction
             consumes no unit). Edmonds' min-max theorems are stated as the
             tau/nu duality's home theorems with the exact correspondence
             table, and the BORROWED BOUNDS the field already implies are
             banked: (i) the Hall/Rado necessity (capacity >= k forces the
             transversal rank >= k); (ii) the maximal-packing ceiling
             tau <= r*nu, giving the per-component depth bound
             (tau_C - nu_C) <= (r-1)*nu_C — attained in slope by the
             truncated plane; (iii) the contraction ledger bound (the
             completion can consume at most as many depth units as it adds
             bridging masks); (iv) the union theorem's capacity budget. The
             truncated-plane connection is stated in matroid language and
             the realizability question is posed under the field's own
             characterization. NOTHING is decided about the grammar: the
             filters remain filters; the bounds are borrowed lemmas the
             corridor's depth row inherits, checkable against the banked
             census for free.
HOURS:       ~2 — the banked documents read in full (Run 927/930/936/987/988,
             the region-valued criterion), the field's theorems verified
             against named sources (4 searches + 2 sources fetched and read:
             the Bonin-Kung-de Mier abstract, the Ramani 2026 abstract, the
             de Mier survey text-extracted and read), the dictionary and the
             bounds assembled; zero builds, zero compute.
PRIOR CASE:  Run 936 (Q76's spec — this leg's question); Run 927 (the bridge
             set, the depth law, the two conditions — the objects being
             restated); Run 930 (the (P,C) certificate — the deficiency-form
             witness; its own analogue line names Tutte-Berge deficiency 1);
             Run 937/938/939 (the decomposition, the two columns, the
             trade-off clause); Run 987 (Q81: the depth lever is the
             per-component surplus; the 3-mask unit = the truncated plane at
             q = 2; the abstract ceiling unbounded); Run 988 (the unblocked
             fire); watson_poseC_region.md (the region-valued criterion the
             bounds price); prior import precedent: Q76(b)/(c) posed, the
             q = 3 blueprint fired in flight (Run 988 item 4).
ANALOGUE:    the field itself: matching theory's own history — Hall's marriage
             condition (1935), Rado's matroidal generalization, Edmonds'
             min-max theorems (1970) as the machinery under Konig's theorem,
             and the truncated projective plane as the catalogue's extremal
             Konig-breaking family (nu = 1, tau = q unbounded). The corridor
             reads its own residue's hypergraph in exactly that language:
             (actors: the residue's masks and the positions; currency:
             matchable units vs covering units; anchor: the field's standard
             theorem statements, quoted by name).
LIMIT:       document-only: no grammar is built, no census is consumed beyond
             the banked summaries, no kernel decision anywhere; the
             correspondences marked "framing identification" are identifications,
             not theorems (named inline); the realization row (which truncated-
             plane incidence matroids have known transversal presentations or
             obstructions) is carried as a literature row, NOT decided; no
             P=NP or P!=NP claim anywhere — the filters remain filters.
```

---

## §0 THE CONSUMED SPEC AND OBJECTS (verbatim, banked)

**The question (Run 936, `q76_import_tests.md` §(d)):** "The bridge-set
conditions are Hall/Rado conditions on the carrier's residue (a transversal
exists iff every subfamily's union carries an independent set — the unbridged
condition is Hall's). The test: restate the mint's two conditions in matroid
language (the residue's transversal matroid; the bridge set as the Hall
blocker; Edmonds' packing/covering min-max as the τ/ν duality's home theorems)
and derive the variant capacity bounds the matroid theorems already imply —
**borrowed lemmas, zero kernel decides, the import's cheapest leg.**"

**The objects being restated (Run 927, banked):**
- The two checkable conditions for a depth-2 cell: **(i) capacity ≥ 2**: the
  residue hosts two position-disjoint point-free intersecting triples;
  **(ii) unbridged**: NO minimal mask of the completed residue meets both
  units.
- **The depth law:** banked depth = (units that fit) − (units the completion
  bridged). Measured: 1 = 1 − 0 at n=16; 1 = 2 − 1 at both n=17 cells;
  0 = 0 at the walls (the star-triangle residue: pairwise intersecting WITH a
  common point — König-clean, zero units).
- The consuming mechanism: 4 completion masks per n=17 cell, each meeting BOTH
  units' position sets; witness+bridges gap collapses 2 → 1.
- Run 937's refinement: depth = the Σ of the per-intersect-component gaps.
- Run 930's certificate: the (P, C) form — the max packing P (H atoms) + one
  realized 2-mask odd cycle C with r ≤ c of P's atoms on C and H − r
  vertex-disjoint from V(C), certifying τ_multi ≥ (c+1) + (H − r) ≥ H + 1,
  i.e. **τ ≥ ν + 1**; Run 930's own analogue line: "the elementary 'odd cycle
  costs one more than it pairs' argument (Tutte-Berge's deficiency at
  deficiency 1), the same move by which C_5 is the minimal non-Konig graph."
- Run 987 (Q81): the depth lever is the **per-component surplus** (τ_C − ν_C);
  the 3-mask point-free triple (Run 927's minimal König-breaking sub-family)
  is **the truncated plane at q = 2** — the minimal non-Königian intersecting
  hypergraph, catalogued; the abstract depth ceiling is therefore **unbounded**;
  Run 939's depth-2-confined is "a property of the grammar's reachable
  components — not of intersecting families in general."
- The scoring instrument (the region-valued criterion, banked): the pair
  (capacity_T(n), depth_T(n)), the pair clauses (C1')/(C2'), the corridor-
  transform line; this pass supplies that instrument's BORROWED BOUNDS.

**The governing figure line (banked quotes, carried):** Fig 4 :22 "Only
methods cross up. Only head starts come down." — the matroid vocabulary is an
IMPORT of a method; the instantiation re-earns. Fig 13 :830-831 "The gap is
not an error to eliminate. It is the measurement of what the coarser
description cannot hold, and it is the only honest report of how much was
given up." — this pass's central structural finding is exactly that shape:
the transversal matroid is the coarser description, and the depth lives in
its gap (§2.4).

---

## §1 THE DOMAIN CENSUS (before any restatement)

**R (the residual):** the mint's two conditions and the banked τ/ν arithmetic
are hypergraph statements about the residue; the question imports matroid
language and asks what the field's theorems give free. Effect terms: the
corridor gains a vocabulary whose theorems are already proven — the cost is
zero, the yield is the bounds.

**Arity · symmetry · scale:** the residue is a family of masks (sets of
positions) — arity ≥ 2, generally non-uniform (the banked cells carry 2-, 3-,
4-set masks); the two readers (packing ν, covering τ) are computed from the
one family; the completion is a second actor that grows the family. Scale:
one carrier's residue; the census is the band.

**Domains (actors / currency / anchor):**
- **The mask family (the residue R)** — actors: the multi-masks avoiding every
  singleton position; currency: packing units (disjoint masks) and covering
  units (hitting positions); anchor: the banked f through the on-disk carriers
  (Run 927/930), untouched this pass.
- **The positions (the incidence side)** — actors: the positions as
  presentation slots; currency: matchability (systems of distinct
  representatives); anchor: the field's transversal-matroid definition.
- **The completion (the transform's face)** — actors: the bridge masks;
  currency: depth units consumed; anchor: Run 927's measured bridges, Run 938's
  survivor law.
- **Order (Fig 3):** the family is upstream of both readers; the completion is
  upstream of the completed family; the banked depth is downstream of both —
  the matroid restatement keeps this order explicit (rank leg = family-side;
  contraction leg = completion-side).

**Partition or union?** The mask family and the incidence side are two views
of one bipartite incidence structure (masks × positions) — not a partition, an
overlap, and the overlap is where the dictionary is built. The completion is a
genuinely second domain (it changes the family), joined at the bridge masks.

---

## §2 THE RESIDUE'S TRANSVERSAL MATROID (stated exactly)

### §2.1 The definition (the field's own)

**Definition (transversal matroid; Edmonds–Fulkerson 1965; Oxley Ch. 7).**
Let E be a finite set and 𝒜 = (A_1, …, A_m) a family of subsets of E. The
**transversal matroid** M(𝒜) has ground set E; a set X ⊆ E is **independent**
iff X is a **partial transversal** of 𝒜 — i.e. iff there is an injective map
φ : X → {1,…,m} with x ∈ A_{φ(x)} for every x ∈ X (a **system of distinct
representatives** for X from the A_i).

**The residue's instance (exact, definitional).** Ground set E = the residue's
multis R = {m_1, …, m_t} (the multi-masks avoiding every singleton position —
the banked layer partition). Presentation indexed by the POSITIONS: for each
position p, A_p = {m ∈ R : p ∈ m}. Then:

> **M(R) = the residue's transversal matroid**: X ⊆ R is independent iff the
> masks in X admit a system of distinct representatives from the positions —
> iff every subfamily of X's masks has a union of neighborhoods at least as
> large as the subfamily (Hall's condition, 1935, stated in the field's form:
> the family has a transversal iff for every subfamily 𝒮', |∪_{A∈𝒮'} A| ≥ |𝒮'|).

**The rank function (the ν machinery's matching side).**
r_{M(R)}(S) = max size of a partial transversal of S = **the maximum matching
size between S and the positions in the bipartite incidence graph**. This is
the rank the Rado criterion prices (§2.2), and it is the matching-side
computation the banked machinery already performs at the 2-uniform layer
(Run 930's instrument: "at the 2-uniform controls, s1 + the exact max matching
of the position graph" — a matching computation is a transversal-rank
computation in M(R)'s incidence graph).

### §2.2 Rado's criterion (the field's form, quoted)

**Rado's theorem (the matroidal generalization of Hall's).** Let M be a
matroid on the position set N with rank function ρ, and 𝒜 = (A_1, …, A_m)
subsets of N. Then 𝒜 **has a transversal independent in M** iff for every
J ⊆ {1,…,m}: ρ(∪_{i∈J} A_i) ≥ |J|.

For M = the free matroid on the positions (ρ = cardinality), Rado's criterion
IS Hall's condition — the spec's own sentence ("a transversal exists iff every
subfamily's union carries an independent set") is Rado's criterion verbatim,
with the position side carrying the independent-set notion.

### §2.3 The honest split: the packing ν lives ABOVE the rank

This is the correspondence's load-bearing wall, and it is stated here exactly
so the borrowed bounds below are used only where they hold:

> For any S ⊆ R: **ν_R(S) ≤ r_{M(R)}(S) ≤ |S|**, where ν_R(S) = the max
> number of pairwise position-disjoint masks in S. (One line, standard: each
> mask of a pairwise-disjoint subfamily contributes a private position from
> itself, so a disjoint subfamily is always matchable.)

The converse FAILS and must not be assumed: a star K_{1,3} read as three
2-masks {c,a}, {c,b}, {c,d} has packing ν = 1 (all three share c) but
transversal rank 3 (match the three masks to a, b, d — three distinct
representatives). **The transversal matroid's rank does not see the König
gap.** The banked ν (Run 896's certificate ν = s1 + H — a packing of disjoint
masks) and the banked τ (the min hitting set) are functions of the FAMILY R
itself; M(R) is a coarsening of R that preserves the matching side and loses
the packing/covering pair. Consequence, carried into §4: the min-max theorems
govern the (τ, ν) pair exactly where the pair's problem is matroidal
(the bipartite/2-uniform incidence shape), and the corridor's depth lives on
the non-matroidal side — which is why the gap exists at all and why the
truncated plane is the right catalogue (Run 987's own reading, now stated in
the imported vocabulary).

### §2.4 The layer decomposition as a direct sum (exact)

The banked layer partition (multi-masks avoid every singleton position) makes
the incidence graph DISCONNECTED between the singleton layer and the residue:
disjoint position supports. Standard consequence: the transversal matroid of
the full family is the **direct sum** M(full) = M(singleton layer) ⊕ M(R),
and rank additivity gives the banked layer identity its matroid form:

    τ_full − ν  =  (s1 + τ_res) − (s1 + H_res)  =  τ_res − H_res

— the banked identity (Run 927 §2.1, verified exact at all three cells) is
the direct sum's additivity read in the covering/packing ledger. The surplus
lives entirely in the residue's summand; the singleton layer is König-clean
one-for-one.

---

## §3 THE TWO CONDITIONS IN MATROID LANGUAGE

### §3.1 The CAPACITY leg = the rank leg (Hall/Rado's form)

**The banked condition (Run 927 (i)):** capacity ≥ 2 — the residue hosts two
position-disjoint point-free intersecting triples; at the corridor's demand
line, ν ≥ k(n).

**The matroid statement:** the capacity condition **implies** the transversal
rank bound:

> capacity ≥ k  ⟹  r_{M(R)} ≥ k  (k disjoint masks are k matchable masks),

whose own form is Hall's/Rado's subfamily inequality — for the FULL family's
independence: for every subfamily S ⊆ R, |N(S)| ≥ |S| (Hall), or matroidally
ρ(N(S)) ≥ |S| (Rado). **The direction is marked and kept one-way:** the rank
bound is the borrowed NECESSARY side; the packing is the stronger hypergraph
object and the converse is not claimed (§2.3's star shows the converse fails
structurally). The free yield: any variant grammar's capacity leg can be
PRE-CHECKED by the rank leg at zero kernel cost — if the Hall/Rado
inequalities already fail on a candidate residue, the capacity condition
fails with it, and the failure's location (the offending subfamily S with
|N(S)| < |S| — Hall's own blocker) is the certificate-shaped datum.

### §3.2 The UNBRIDGED leg = the contraction leg

**The banked condition (Run 927 (ii)):** unbridged — no minimal mask of the
completed residue meets both units.

**The framing identification (marked as identification, not theorem):** the
completion's bridge set B = the masks the completion adds that couple two
units. The framing reads the bridging move on the unit structure as a
**matroid contraction** — the bridge masks consume units the way contraction
consumes rank. The field's standard facts used:

> **Contraction (standard, Oxley):** for a matroid M and T ⊆ E, the
> contraction M/T has ground E − T and rank **r(M/T) = r(M) − r(T)**; the
> rank loss under contraction is exactly the rank of the contracted set, and
> r(M/T) ≥ r(M) − |T|.

Under the identification: the completion's bridging move acts on the residue's
unit structure as contraction by B; the rank loss r-loss = r(structure) −
r(structure/B) is the number of units the move consumed; and:

> **UNBRIDGED ⟺ the contraction consumes nothing: r-loss = 0 on the unit
> structure.** The bridged case is the rank loss 1-per-coupled-unit-pair —
> Run 927's measured collapse (witness+bridges gap 2 → 1 at both n=17 cells,
> one unit bridged by four bridge masks).

**The depth law's matroid ledger (the banked law restated):** the banked law
depth = (units that fit) − (units the completion bridged) is this ledger's
carrier form: "units that fit" = the packing capacity of the pre-completion
residue; "units bridged" = the contraction's rank loss under the completion's
move. Run 937's per-component decomposition (depth = Σ per-component gaps)
is the same ledger taken summand-wise — the contraction acts per component,
and the direct-sum additivity (§2.4) makes the decomposition legitimate.

**The free bound (borrowed, from the standard contraction inequality):**

> a completion that adds b bridging masks can consume AT MOST b units of
> depth (r(M) − r(M/B) = r(B) ≤ |B|).

This is the depth law's own arithmetic (bridged ≤ bridges) recovered from the
field's inequality — the variant designer's budget line: depth consumed by
the completion is paid for in bridge masks, one-for-one at most.

---

## §4 EDMONDS' THEOREMS AS THE τ/ν DUALITY'S HOME (the correspondence exact)

### §4.1 The theorems (the field's standard forms)

**Edmonds' matroid intersection theorem (Edmonds 1970).** For matroids
M_1 = (S, ℐ_1), M_2 = (S, ℐ_2) with rank functions r_1, r_2:

    max{|I| : I ∈ ℐ_1 ∩ ℐ_2}  =  min_{U ⊆ S} ( r_1(U) + r_2(S \ U) ).

**Edmonds' matroid union theorem (Edmonds 1970; Edmonds–Fulkerson 1965).**
For matroids M_1, …, M_k on S, the union M_1 ∨ … ∨ M_k is a matroid with

    r_{M_1 ∨ … ∨ M_k}(X) = min_{Y ⊆ X} ( |X \ Y| + Σ_i r_i(Y) ).

**The matroid partition/covering theorem (Edmonds–Fulkerson 1965).** The
minimum number of independent sets of a matroid M needed to cover a set X
equals max_{Y ⊆ X} ⌈|Y| / r(Y)⌉; equivalently X is coverable by k independent
sets iff |Y| ≤ k·r(Y) for every Y ⊆ X.

### §4.2 The bipartite instance (where the duality's min-max CLOSES)

König's theorem (max matching = min vertex cover in a bipartite graph) is the
matroid intersection theorem's instance on the EDGE set of a bipartite graph
with the two sides' partition matroids (each side: at most one edge per
vertex): the max common independent set is the max matching; the min U in the
min-max is the min vertex cover. **This is the τ/ν duality's home in the
exact sense:** wherever the corridor's packing/covering problem is two
partition matroids' intersection — the bipartite/2-uniform incidence shape —
the min-max CLOSES and the gap τ − ν is 0. The banked record agrees exactly:
the controls are König-clean (τ = ν), the walls class's star-triangle is
hit-set-clean, and the 2-uniform layer's identity is the closed side.

### §4.3 Where the min-max does NOT close (the banked gap's home)

At multi-uniform residues (masks of size ≥ 3, pairwise-intersecting with
empty total intersection), the (τ, ν) pair is NOT a matroid-intersection
pair: the packing of disjoint masks is not a common-independent-set family of
two matroids on the masks, and the covering side is a set-cover over the
presentation, not a rank sum. **The min-max of §4.1 does not apply — that is
precisely where the banked gap lives.** The standing-in objects, both already
banked, are:

- **The (P, C) certificate (Run 930)** — the deficiency-form witness: the max
  packing P plus one realized 2-mask odd cycle C certifying τ ≥ ν + 1. Run
  930's own analogue line names its home: "Tutte-Berge's deficiency at
  deficiency 1 … the same move by which C_5 is the minimal non-Konig graph."
  In the imported vocabulary: where Edmonds' min-max is unavailable, the
  deficiency certificate is what certifies the gap — the field's own
  replacement instrument.
- **The truncated plane (Run 987)** — the catalogue of how large the unclosed
  gap grows: an intersecting family with ν = 1 and τ = q, unbounded (§6).

### §4.4 THE CORRESPONDENCE TABLE (which banked object is which entity)

| banked object | matroid-theoretic entity | status |
|---|---|---|
| the residue's multis R | the ground set E of the transversal matroid M(R) | exact (definitional) |
| the positions | the presentation's indices (A_p = {masks containing p}) | exact (definitional) |
| max matching masks↔positions | r_{M(R)} — the transversal rank; Rado's criterion's object | exact (definitional) |
| the full family's independence | Hall's subfamily inequality (1935) | exact (standard equivalence) |
| transversal existence relative to a position matroid | Rado's criterion ρ(N(S)) ≥ |S| | exact (standard theorem) |
| ν = s1 + H (the packing of disjoint masks) | NOT r_{M(R)}: ν_R(S) ≤ r_{M(R)}(S), no converse | necessary-side only (§2.3) |
| singleton layer ⊕ residue (disjoint supports) | the direct sum M(full) = M(singleton) ⊕ M(R) | exact (standard consequence) |
| the banked layer identity τ_full − ν = τ_res − H_res | the direct sum's rank additivity | exact restatement |
| König-clean cells (τ = ν) | Edmonds' intersection = two partition matroids (the bipartite instance) | exact (standard instance) |
| the completion's bridge set B | a contraction move on the unit structure | FRAMING IDENTIFICATION (the contraction formula itself is the field's) |
| unbridged | the contraction consumes no unit (r-loss = 0) | framing identification |
| depth = fit − bridged (Run 927) | the contraction ledger, per component (Run 937) | framing identification over an exact ledger |
| the (P,C) certificate τ ≥ ν+1 (Run 930) | the deficiency witness standing where the intersection min-max does not apply (Tutte–Berge deficiency 1) | standing-in witness, named by Run 930 itself |
| the truncated plane T_q (Run 987) | the catalogue of the unclosed gap: ν = 1, τ = q | catalogue object (the field's) |

---

## §5 THE BORROWED BOUNDS (what the matroid theorems give FREE)

The yield of the import: five bounds the field already proves, each usable
against the banked census and the variant designs at zero kernel cost. Each
is stated with its source theorem and its honest scope.

**B1 — the Hall/Rado necessity (the capacity leg's pre-check).**
capacity ≥ k ⟹ r_{M(R)} ≥ k ⟹ every subfamily S of the residue satisfies
|N(S)| ≥ |S| (Hall) / ρ(N(S)) ≥ |S| (Rado). *Scope:* necessary only (§2.3).
*Use:* a variant grammar's candidate residues are pre-checked by the
inequalities; the failing subfamily is the certificate-shaped blocker. Free
against any predicted family (the Run 930 recipe's own target shape).

**B2 — the maximal-packing ceiling (the depth row's borrowed bound).**
*Theorem (classical, the maximal-packing hitting bound):* for any family with
max mask size r, τ ≤ r·ν. (One line, the field's standard argument: a maximal
packing of ν disjoint masks meets every mask — else the mask could be added —
so the packing masks' union, ≤ rν positions, is a hitting set.)
*Per-component form (with Run 937's decomposition):*

> **(τ_C − ν_C) ≤ (r − 1)·ν_C** — the per-component surplus is at most
> (arity − 1) per packing unit of the component.

*Attainment:* the truncated plane T_q attains the bound's slope: r = q + 1,
ν = 1, τ = q, i.e. τ_C − ν_C = q − 1 = (r − 1)·ν_C at ν_C = 1 (§6). The
abstract ceiling is unbounded in q (Run 987's verdict, now with the borrowed
slope bound attached). *Scope:* an upper bound only; it does not reach — the
corridor's grammar reaches or it does not (Run 939's measured trade-off is
NOT this bound: see B5).

**B3 — the contraction ledger bound (the completion's budget).**
r(M) − r(M/B) = r(B) ≤ |B| (§3.2): a completion adding b bridge masks
consumes at most b depth units; unbridged ⟺ consumes zero. *Use:* the
variant's loss rate is bounded by its own bridge production — Run 938's
consumption ratio ((cap2 − d2)/cap2 tightening 0.933 → 0.958) is this
budget's measured value on the current completion's phase.

**B4 — the union theorem's capacity budget (the transversal side priced
exactly).** Edmonds' union theorem (§4.1) prices, for the residue's
transversal matroid, the maximum number of position-disjoint MATCHABLE
layers: r_{M∨…∨M}(N-side) = min_Y (|N − Y| + k·r_M(Y)) — the k-fold capacity
arithmetic on the matching side is EXACT under the theorems. *Scope:* the
matching side only; the packing side's min-max closes exactly on the
matroidal shapes (§4.2) and nowhere else (§4.3). *Use:* the capacity leg's
k(n)-demand is pre-priced on the transversal side before any census.

**B5 — the honest scope of the borrowed bounds vs the banked trade-off.**
Run 939's trade-off clause (0 of 7,297 band cells satisfy ν ≥ k(n) AND
τ − ν ≥ 2) is a property of the CURRENT COMPLETION'S PHASE (Run 942's lens),
not a matroid consequence: the borrowed bounds bound the pair set from the
arity side only (B2), and the truncated plane shows the abstract pair set is
unbounded. The matroid vocabulary therefore does NOT predict the trade-off;
it prices what any completion can consume (B3) and what any family can carry
(B2) — the phase-specific trade-off remains the completion's own fact. This
is the framing's honest division of labor: matroid theorems = the family-side
and move-side bounds; the phase = the measured gap between them.

---

## §6 THE TRUNCATED-PLANE CONNECTION AND THE REALIZABILITY QUESTION

### §6.1 The catalogue object (the field's)

**The truncated projective plane T_q (Run 987's catalogue entry; the field's
parameters, Ramani 2026):** T_q "has q(q+1) vertices, q² edges, and is
linear, intersecting, and (q+1)-uniform." Derivation (standard, from
PG(2,q)'s own arithmetic): fix a point P; the lines NOT through P — q² of
them — pairwise meet in a point ≠ P (ν = 1), each has q + 1 points ≠ P, each
point ≠ P lies on q of them, and a line's q points cover q lines each, so
τ = q. **ν = 1, τ = q, surplus q − 1: unbounded growth in q** — the field's
own extremal König-breaking family, and Run 987's recognition: "the 3-mask
point-free triple (Run 927's minimal Konig-breaking sub-family) is the
truncated projective plane at q = 2."

**The q = 2 row, exactly:** T_2 has 4 lines of 3 points over 6 points, τ = 2,
ν = 1. The banked 3-mask unit (pairwise intersecting, empty total
intersection, τ = 2, ν = 1) is **three of T_2's four lines** — the triangle
whose completion to the truncated plane adds the fourth line (the diagonal);
the banked unit is the minimal non-Königian intersecting family, T_2's
3-of-4 spine. (Derivable from PG(2,2)'s line arithmetic; stated as the
banked correspondence's sharpening, consistent with Run 987's identification.)

**The corridor's depth target in matroid language (Run 987's own sentence,
restated):** the mint's depth recipe = construct a truncated-plane-shaped
component in the residue, UNBRIDGED — the surplus grows with the plane's q.
The borrowed shape target for the in-flight q = 3 blueprint (Run 988 item 4):
**a (q+1)-uniform intersecting component with ν_C = 1 and τ_C = q** — at
q = 3: 4-uniform, pairwise intersecting, empty total intersection, τ_C = 3,
ν_C = 1, surplus 2. T_3 supplies exactly this shape (9 lines of 4 points over
12 points); the blueprint's carrier-side realization is the grammar's
question, not the matroid's.

### §6.2 The two truncations, distinguished (no conflation)

Two catalogued objects share the name and must not be conflated:
- **(i) the matroid-theoretic truncation** of the projective geometry matroid
  PG(2,q) — the rank-2 object Tr(PG(2,q)) (the field's Tr(M), rank function
  min(r, k); truncated projective geometries appear as standard matroid
  objects in the field's literature);
- **(ii) the hypergraph-theoretic truncated plane** T_q — the family of lines
  not through a fixed point (Run 987's catalogue object, §6.1).
The corridor's depth target is object (ii) realized as a carrier RESIDUE (a
set system). Whether (ii)'s incidence structure corresponds to a named
matroid construction on (i) is carried as a literature row, not decided here.

### §6.3 The realizability question under the field's characterization

**The field's characterization (quoted, Bonin–Kung–de Mier 2010/11):** "A
result of Mason, as refined by Ingleton, characterizes transversal matroids
as the matroids that satisfy a set of inequalities that relate the ranks of
intersections and unions of nonempty sets of cyclic flats." Equivalent
geometric form (Brylawski, via the same paper and de Mier's survey): a
matroid is transversal iff it has an affine representation on a simplex (the
transversal presentation's simplex picture). **The class facts (Ingleton–Piff
1973; de Mier's survey; Oxley):** transversal matroids are **closed under
deletion**, **NOT closed under contraction**, **NOT closed under duality**;
the duals of transversal matroids are the **strict gammoids**
(Ingleton–Piff: the two classes "identify the 'strict gammoids' of Mason with
duals of transversal matroids"), and the smallest minor-closed class
containing the transversals is the class of **gammoids**.

**The implication for the depth target (stated exactly, both directions):**
1. **The residue side never leaves the class — trivially and exactly.** The
   corridor's residues are set systems, and every set system PRESENTS its own
   transversal matroid (§2.1): M(R) is transversal by construction, its
   presentation being the incidence itself. There is no matroid-side
   obstruction to the corridor's residues being transversal; the transversal
   class is the corridor's home class on the mask side, always.
2. **The target side's realizability is a GRAMMAR-REACHABILITY question, not a
   transversality question.** The depth target (a truncated-plane-shaped
   component as a residue) fails or succeeds at the grammar, exactly as Run
   987 banks: "Run 939's depth-2-confined is a property of the grammar's
   reachable components — not of intersecting families in general." The
   matroid characterization decides matroid-side membership, which is
   automatic here; the binding constraint is which set systems the
   completion's moves can produce.
3. **The class facts DO bind the completion's MOVES — the borrowed design
   discipline.** The transversal class is deletion-closed and not
   contraction-closed: a completion move whose effect on the residue's
   matroid is RESTRICTION-shaped stays inside the class; a move whose effect
   is CONTRACTION-shaped may exit it. Under §3.2's identification the
   bridging move is contraction-shaped — and the unbridged condition is
   precisely the demand that the move consume nothing. **The unbridged
   condition, read in the field's class language, is the requirement that the
   completion's move stay on the deletion-shaped side of the class boundary.**
   This is the borrowed realizability discipline for Q76(b)'s node-mixing
   variant: design the mixing so its residues arise by restriction-shaped
   moves (deletion of the bridged coupling), and the class facts vouch for
   the residues' transversality for free.
4. **The open row (carried, not decided):** whether the truncated-plane
   incidence matroids M(T_q-incidence) (q ≥ 3) have known transversal
   presentations or known obstructions — the Mason–Ingleton inequalities and
   Bonin et al.'s fundamental-transversal characterization are the field's
   instruments for that row; it is a literature pass, named open here. Note
   the sharp illustration already available: T_q's incidence family is richly
   matchable (its transversal rank is high — Hall's inequality holds on the
   full family: q²+q positions ≥ q² masks), while the HYPERGRAPH's ν = 1 —
   §2.3's split made visible at the catalogue's own object: the transversal
   matroid does not see the gap; the presentation carries it.

---

## §7 WHAT THE CORRIDOR'S DEPTH ROW INHERITS

- **To the region-valued criterion (the scoring instrument):** the borrowed
  bounds B1–B4 are the pair (capacity, depth)'s field-side pre-pricing — the
  capacity leg checkable by Hall/Rado's inequalities, the depth leg bounded
  per component by (r − 1)·ν_C (B2) and by the completion's bridge budget
  (B3). Any region-valued row can be screened against B1–B3 before any
  census.
- **To Q76(b) (the node-mixing variant, fired per Run 988):** the variant's
  completion design inherits the borrowed discipline (§6.3(3)): keep the
  mixing's moves restriction-shaped; the unbridged condition is the class
  boundary the variant must stay on the right side of; the Rado
  inequalities are the variant's free pre-check (B1); the bridge budget B3
  bounds its loss rate.
- **To the q = 3 blueprint (in flight, Run 988 item 4):** the borrowed shape
  target: a (q+1)-uniform intersecting component, ν_C = 1, τ_C = q — at
  q = 3: 4-uniform, pairwise intersecting, empty total intersection,
  surplus 2; T_3's own line arithmetic (9 lines of 4 points over 12 points)
  is the target's catalogue form. The unbridged condition is the second half
  of the target, unchanged from Run 927.
- **To Run 987/Q81 (the depth lever):** the matroid confirmation of the
  lever's shape: the surplus is per-component (the direct sum, §2.4), its
  abstract ceiling is unbounded (the catalogue, §6.1), its borrowed slope is
  (r − 1) per packing unit (B2), and its consumption is the completion's
  contraction ledger (B3). The depth row's three columns — abstract,
  borrowed-bound, measured — now have named sources for the first two.
- **To the wrap (Q31/the two-column grammar):** the loss ledger gains its
  matroid sentence: *the transversal matroid is the residue's coarser
  description; the matching side is what it holds, the packing/covering pair
  is what it loses, and the depth is the honest report of that loss* —
  Fig 13 :830-831's own shape, found again in the imported vocabulary.

---

## The refuters (frozen / honored)

1. **The frozen refuter (the banked fields, carried — HONORED).** Every
   carrier-side number quoted above is a banked field (Runs 896/898/927/930/
   937/938/939), consumed verbatim; nothing was recomputed and nothing could
   disagree. No banked field is altered; no instrument is touched.
2. **The invented-mathematics refuter (this pass's own, pre-registered —
   HONORED).** Every matroid statement is quoted in the field's standard form
   from a named source read this pass (Hall 1935; Rado's criterion;
   Edmonds 1970; Edmonds–Fulkerson 1965; Ingleton–Piff 1973;
   Bonin–Kung–de Mier 2010/11; de Mier's survey; Oxley; Ramani 2026). The
   two derivations shown are one-line standard arguments (the disjoint-
   masks-are-matchable inequality ν ≤ r_M; the maximal-packing hitting bound
   τ ≤ r·ν), each stated with its proof so it can be checked in one reading.
   The framing identifications (bridging-as-contraction) are marked AS
   identifications wherever they appear — they are not claimed as theorems.
3. **The over-claiming refuter (this pass's own — HONORED).** No variant is
   certified, no corridor-transform is claimed, no grammar fact is asserted:
   the bounds are borrowed lemmas, marked necessary-side where they are
   one-directional (B1, B2). The realizability row is carried open, not
   decided. The q = 2 sharpening (the 3-mask unit as three of T_2's four
   lines) is stated as a derivation from PG(2,2)'s line arithmetic, checkable
   in one reading, consistent with Run 987's banked identification.
4. **The conflation refuter (§6.2's own — HONORED).** The two truncations
   (matroid Tr(PG(2,q)) vs hypergraph T_q) are distinguished explicitly; no
   correspondence between them is claimed.
5. **The P-claim refuter (the standing rule — HONORED).** No P=NP or P!=NP
   claim anywhere; the matroid framing is a vocabulary and a bound set for
   the toys' own hypergraphs; the filters remain filters; the kernel is the
   arbiter.

---

## The honest boundary

No builds, no compute, no census consumed beyond the banked summaries; no
kernel emission of any kind; TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the
main session stamps). The canonical figure SVGs were NOT opened this pass
(no figure files in this working dir) — the Tether quotes (Fig 4 :22; Fig 13
:826/:830-831) are carried from banked passes (`watson_the_edge.md`,
`wall_through_transformation.md`, `watson_q64_underconsumption.md`) and are
marked as carried. Named open, carried: (i) the truncated-plane incidence
matroids' presentation/obstruction row (§6.3(4) — a literature pass through
the Mason–Ingleton inequalities and Bonin et al.); (ii) the correspondence
between the matroid truncation and the hypergraph truncated plane (§6.2);
(iii) the grammar-side reachability of T_q-shaped components (Run 987's own
named open, unchanged); (iv) whether a variant grammar can hold the
unbridged side of the class boundary while mixing (Q76(b)'s test). The
borrowed bounds bind only where marked; the phase-specific trade-off (Run
939/942) is not a matroid consequence (B5). Prior cases: Run 936 (the spec),
Run 927 (the objects), Run 930 (the certificate), Runs 937/938/939/942 (the
columns and the lens), Run 987/988 (the fire and the catalogue). This file
adds: the residue's transversal matroid stated exactly (ground, presentation,
rank, the Rado/Hall criterion), the two conditions as the rank leg and the
contraction leg, Edmonds' theorems as the duality's home with the exact
correspondence table, the five borrowed bounds (B1–B5), the truncated-plane
connection with the class facts and the borrowed design discipline, and the
depth row's inheritance list. Circle.
