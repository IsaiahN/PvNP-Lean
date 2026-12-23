# WATSON — Tier 3 import hunt (cycle 03): is the depth-2 CTW counting object
# genuinely DIFFERENT from the cumulant object, and does it EXTEND to depth 3?

Date: 2026-12-23. HEAD at write: **`5ded9506`** (`papers tier3_loop_cycle02:
WATSON-2 floor_tails FORECAST REFUTED`) + uncommitted tree (sister session's
uncommitted `lean/SettlementDialShadow.lean` edit + untracked
`lean/FrontierB3bShadow.olean`, `lean/buildlog.txt` present throughout,
**untouched by this record**).

Scope: **CARRIED-BLOCKER side-investigation.** Per user ruling 2026-12-23,
TIER B (depth-2 THR∘THR CAPP) GOVERNS the frontier-link done-when; depth-3 TC0
(THR∘THR∘THR) is UNABANDONED but carried open, NOT the settlement gate. This is
NOT frontier-link work and carries **NO kernel evidence**. Records + websearch/
webfetch only; python scratch in `Temp\opencode\watson_import\` uncommitted.
**No Lean build, no Lean edit, no slot.** No P=NP/P!=NP claim.
Mode: **specified** (the object is the depth-2 CTW / Williams-pipeline counting
object for a fixed depth-2 threshold circuit, and its depth-3 extension; the
field's standard theorems — Paturi approximate degree, Alman–Chan–Williams
probabilistic polynomials, Coppersmith rectangular multiplication, Chen–Williams
THR∘THR↔MAJ∘MAJ, Kane–Williams LO restrictions — are the ground for the
readings).

Reader note: this is **cycle 03** of the Tier-3 relocation loop. Cycle 01
`papers/tier3_loop_cycle01.md` relocated the wall to a density floor
`r >= n^{c(d-1)/2}/δ` and killed the density leg (dial_49). Cycle 02
`papers/tier3_loop_cycle02.md` + `papers/watson_tier3_floor_tails.md` REFUTED the
tail forecast (the tail object IS the c.g.f. object IS the moment object) and
left ONE unresolved candidate: the **depth-2 CTW / Chen-Jin-Williams COUNTING
object** (multiscale counting + signed rectangular multiplication + polynomial
method) — an ALGORITHMIC counting object, not a moment object. Cycle 03 is the
import hunt for that object.

---

## QUESTION

Effect terms. The predecessor left a structural residual (cycle 02):

```
RESIDUAL = { non-moment τ : τ returns P[S>=θ] to o(1) at sub-exp cost }
         = EMPTY in the current closure
```

The one candidate WATSON-2 did not resolve is the **depth-2 CTW counting
object**: the deterministic counting/estimation pipeline for a depth-2
threshold circuit `C = THR ∘ THR` (equivalently `SYM ∘ THR`), built from
*multiscale counting + signed rectangular multiplication + polynomial method*.
It is the pipeline in dial_46 / cobble stage (0)–(6)
(`papers/watson_learning_stability_refs.md` §TC0 estimator pipeline). The
question this loop decides:

> **(1)** Is that counting object genuinely DIFFERENT from the cumulant object,
> or a slaving of it? (The polynomial method approximates the FUNCTION; the
> moment method the DISTRIBUTION — are they DUAL at the same degree floor?)
> **(2)** Does the counting object EXTEND to depth 3, or does the
> polynomial-method degree blow up to `~n` for sign/threshold (the known wall)?
> **(3)** If it is blocked, name the EXACT missing object in effect terms
> (arity / symmetry / scale) so the import can be searched: what would a `τ`
> have to BE?

Options and where each leads:
- **DISTINCT + EXTENDS:** the counting object is a new atom; depth-3 survives;
  it IS the import (Fig 6 :23, Fig 9 :19).
- **SAME OBJECT / BLOCKED:** its estimable half is a re-reading of the moment
  bond (Fig 12 :5/:94/:117) and its distinct half is the wall itself (dial_48);
  this is a scoped genuine-absence/import statement (Fig 6/8/9), a net-zero
  Doppler cycle.

---

## DOMAIN CENSUS (R = arity / symmetry / scale)

- **R (the object).** A deterministic estimator / counter of the acceptance
  probability `acceptProb(C)` of a depth-2 threshold circuit
  `C = THR∘THR` (top gate one threshold over `m` bottom LTFs), equivalently a
  functional of the middle count-vector. Arity `m = n^c` bottom LTFs of arity
  `n`; **symmetry** = the top gate is symmetric (reads the count
  `N = Σ_i g_i`); **scale** `n→∞`. The object is **ALGORITHMIC** (a counting /
  evaluation procedure), not a closed-form distributional quantity.
  The top consumption is again the **tail** `P[N ≥ θ]` = `acceptProb`.
- **Domains, actors / currency / anchor:**
  - circuit complexity (home): gates / circuit size & wires / the explicit hard
    language (CAPP = the canonical tail problem).
  - algebraic & tensor-network contraction (Wu–Wang 2026): symmetric relations
    and an affine subsystem / the **branch budget** `B = Σ_j log₂(d_j+1)` /
    the exact model count.
  - statistics / SoS (low-degree likelihood ratio, LDLR): the planted vs null
    distributions / the **degree D** of the LR projection / the null
    distribution.
  - additive combinatorics (Littlewood–Offord): the coefficient multiset / the
    concentration function / the arithmetic structure of the weights.
  - complexity (Williams ACC⁰ method): the circuit / the low-degree polynomial
    representation (Razborov–Smolensky) / the evaluated truth-table.
- **Partition or union.** The counting object is a **UNION of two pieces** —
  **(A) an ESTIMATION representation** (polynomial method: a low-degree
  polynomial approximation of the top symmetric gate, or the interpolated
  unary-weight expansion), and **(B) a DECORRELATION / EXACT step**
  (random restriction + exact residualization / tensor-network contraction).
  Keep them separated; the whole finding is that (A) is the moment object and
  (B) is the wall.
- **Order by dependency.** (A) estimation representation is upstream (it FIXES
  the degree = the moment order); (B) decorrelation is the depth-reduction
  step; the depth-3 break is last.

---

## TETHER (primary — the figures decide)

Verbatim from `watson/FIGURES_TEXT.md`. Strain-tested line by line: each quoted
line must govern the **object-identity / reach / reading-transform** quantity,
not a different quantity, or the domain is re-censused.

- **Fig 12 :5** "A set of ingredients is not one. The bond is the rest of the
  information, and it is the half nothing was recording."
  **Fig 12 :94** "The arrangement is the substance."
  **Fig 12 :117** "isomer. Same atoms, different bond, different substance. The
  difference is invisible in the formula and decisive in the behaviour."
  → THE decisive figure for (1). The counting object's two readings — polynomial
  method (approximate the FUNCTION) and moment method (truncate the
  DISTRIBUTION) — are two **spellings of the same bond**: the same atoms (the
  gates), and the same arrangement (the middle law). They are **isomers at the
  same substance** iff they are dual at the same degree. Below, the world
  proves they are (Paturi degree = moment order); so the counting object's
  estimation half is a **change of notation**, not a new substance (Fig 6 :21
  "MINT composes inside the closure"). *Governs the arrangement/isomer
  quantity → no strain.*
- **Fig 6 :21** "MINT composes inside the closure and can never add an atom."
  **Fig 6 :23** "No frame escapes its own closure. The bound moves only on
  contact with a frame whose closure differs."
  **Fig 6 :27** "Which is why some unreachability is depth and some is genuine
  absence, and from inside the frame the two look the same."
  **Fig 6 :29-30** "inward: is our representation adequate to hold it? ...
  outward: does another frame already hold it?"
  → the polynomial method ∘ moment method stays **inside the closure** (no new
  atom); the counting object's distinct half is an **outward** question (does a
  frame whose closure differs already hold τ?). *Governs the reachability
  quantity → corroborates.*
- **Fig 8 :39** "So a search that finds nothing is never a proof of absence."
  **Fig 8 :40-43** "Underivable-in-principle and unreachable-at-this-budget are
  different facts, and they issue different instructions."
  **Fig 8 :53** "Residual first, frame second."
  → refuting the counting object is **not** an absence proof; the residual is
  described by arity/symmetry/scale **before** matching a frame. *Governs
  absence-vs-budget → corroborates.*
- **Fig 9 :19** "the witness is always imported"
  **Fig 9 :22** "arity · symmetry · scale"
  **Fig 9 :60** "Use filters for the budget and witnesses for the verdict.
  Never let a filter hand you a verdict."
  → the counting object is a deterministic **estimator = a filter**; it can
  never hand the verdict (the ground = exact `acceptProb`). *Governs the
  witness/filter quantity → corroborates R14-3.*
- **Fig 14 :147** "The reading-composition is legal and unbounded, and its cost
  is the open question."
  **Fig 14 :154-155 (R14-2)** "the class inherits the cost-open status of the
  only banked structure-acting operator: negation joins nothing, and what a
  unary operator costs is open. (Fig 12 :136-137.) A reading-transform is that
  class's central case: it changes the bond, not the operands."
  → the counting object is a **reading-transform** (it changes the bond — the
  representation — not the operands) and the figures name its **cost OPEN**.
  This is exactly the cycle-02 residual, now in instrument-theoretic name.
  *Governs the reading-transform/cost quantity → corroborates.*
- **Fig 5 :42-45** "The acceptance test is a bargain, not a threshold. A new
  term is worth having when stating it, plus what remains unexplained after it,
  costs less than what was unexplained before ... This is minimum description
  length, Rissanen 1978."
  → each added polynomial degree / moment order is an **MDL-priced term**:
  admitted iff its description cost is less than the confusion it removes. The
  polynomial-method degree floor IS the MDL point at which the bargain stops
  paying. *Governs the mint/compression quantity → corroborates.*
- **Fig 2 :29-31** "An anchor is whatever settles the question and does not
  change its answer because of what any frame thinks ... Independence, between
  two frames, is how little they draw on the same evidence."
  **Fig 2 :40** "disqualifying for a verdict: agreement about the world is
  worthless when the agreeing frames share an evidence pool"
  → the polynomial-method reading and the moment-method reading **share the
  evidence pool** (both are functions of the same gate vector / its moments);
  their "agreement" is ONE witness, not two. *Governs the
  independence/anchor quantity → corroborates.*
- **Fig 13 :115** "The set is closed. The arrangements are not. That gap is why
  import exists."
  **Fig 13 :118** "So a frame can search without end and still not arrive:
  infinite effort inside a finite reach."
  → depth-3 is a new **arrangement** over the same kinds; the moment basis is
  closed and the arrangements (which representation, which restriction) are
  unbounded — the r ≫ n^{c(d-1)/2} vs r·log n = o(n) trap. *Governs the
  closure/reach quantity → corroborates.*
- **Operators :80** "A relation that fails all seven is not an operator you are
  missing; it is a claim that has not been made yet."
  → if the counting object is not a new operator (it is a reading-transform, not
  a bond), then "the counting operator" is a claim not yet made, and does not
  move the wall. *Governs the operator-count quantity → corroborates.*

**Triangulation.** Figs 12 (:5/:94/:117 isomer), 6 (:21/:23/:29-30 closure &
import), 14 (:147 cost open; :154-155 reading-transform), 9 (:19/:22/:60
filter-not-verdict), 8 (:39 no absence proof), 5 (MDL bargain), 2 (:40 shared
evidence pool), 13 (:115/:118 closure vs arrangements) concur with LOW mutual
overlap: **the counting object is a reading-transform of the same bond**; its
estimation half is inside the closure (no new atom); its distinct half is an
outward (import) question; its cost is OPEN; it is a filter, not a verdict; and
its refutation is never a proof of absence. **TRIANGULATED.**

**Gap named.** No figure answers *the numeric order* at which the
reading-transform's degree must be truncated (it names the cost OPEN). The
figures fix the SHAPE (isomer, inside-closure, cost-open, filter-not-verdict,
import-licensed) and are **SILENT** on the exponent. That silence is
information: a gap for the Ground Maintainer, never a licence for the world to
decide.

### All-figures compliance (the all-figures rule)

| Fig | governing line (verbatim) | upheld here |
|---|---|---|
| 1 :27 | "a frame cannot score itself with a quantity it also produces" | the counting estimator cannot certify its own tail error |
| 2 :40 | "agreement ... worthless when the agreeing frames share an evidence pool" | polynomial-method and moment-method readings are ONE evidence pool |
| 3 :19 | "Optimising a link that already works cannot rescue one that does not." | re-reading the estimation link does not repair the decorrelation link |
| 4 :31 | "The gap is not an error to eliminate ... what the coarser description cannot hold" | the polynomial truncation gap IS the round-trip gap |
| 5 :43-45 | MDL bargain, Rissanen 1978 | each degree/moment is priced by the confusion it removes |
| 6 :21,:23,:27 | "MINT composes inside the closure" / closure differs / depth vs absence | estimation half inside closure; decorrelation half an import question |
| 7 :35 | "A room's agreement is variation, not a verdict." | same-object routes are variation, not witnesses |
| 8 :39,:41 | "a search that finds nothing is never a proof of absence" / underivable vs unreachable | refutation is "no distinct object found", not absence |
| 9 :19,:22,:60 | witness imported / arity·symmetry·scale / filter-not-verdict | residual described; the counter is a filter |
| 10 :42 | "A verifier that can reconstruct the claim cannot verify it." | a counter that builds the middle law cannot certify it |
| 11 :39 | "capability is a property of agent-and-habitat, never of the agent alone" | the object is a property of circuit-and-ground, not the estimator |
| 12 :5,:94,:117 | "A set of ingredients is not one." / arrangement / isomer | polynomial vs moment are isomers at the same substance |
| 13 :115,:118 | "The set is closed. The arrangements are not." / finite reach | depth-3 is a new arrangement over a closed moment set |
| 14 :147,:154-155 | cost open / reading-transform "changes the bond, not the operands" | the counting object is a reading-transform; cost OPEN |
| Op :80 | "A relation that fails all seven ... is a claim that has not been made yet." | no eighth counting operator inside the closure |
| Sym | "the ground: whatever settles the question ..." | ground = exact `acceptProb` |

No figure is strained.

---

## WORLD (secondary — each source read; corroboration only)

Notation disambiguation (the brief lists both): **Chen–Williams, CCC 2019**
(LIPIcs.CCC.2019.19, "Stronger Connections … via PCPs of Proximity", authors
Lijie Chen & R. Ryan Williams) is the THR∘THR↔MAJ∘MAJ equivalence paper;
**Chen–Jin–Williams, FOCS 2019** ("Hardness Magnification for all Sparse NP
Languages") is the magnification paper — there is no "Chen-Jin-Williams CCC
2019". Both are read below and kept separate.

**1. The depth-2 counting object's estimation half — polynomial method
(Alman–Chan–Williams; Williams).** Alman, Chan & Williams, *FOCS 2016*
(arXiv:1608.04355), "Polynomial Representations of Threshold Functions and
Algorithmic Applications": "We design new polynomials for representing
threshold functions in three different regimes: probabilistic polynomials of
low degree … polynomial threshold functions (PTFs) with 'nice' threshold
behavior … and a new notion of probabilistic PTFs." The opened discussion
records the tight bound: "Alman and Williams [AW15] designed a probabilistic
polynomial for `TH_θ` which already achieves a **tight degree bound of
`Θ(√(n log s))`**" (fetched snippet, tmc.web.engr.illinois.edu/thr8_16.pdf).
Williams, *STOC 2014* (arXiv:1401.2444, "New algorithms and lower bounds for
circuits with linear threshold gates"): evaluates "an arbitrary symmetric
function of `2^{n^{o(1)}}` `ACC∘THR` circuits … on all possible inputs, in
`2^n·poly(n)` time"; the method is the **polynomial method** (low-degree
polynomial representations of the circuit + fast truth-table evaluation).
*Predicts:* the estimation half is a **low-degree polynomial approximation of
the top symmetric gate**, whose degree is `Θ(√(n log s))` for `TH_θ`.
*Corroborates:* (A) is a degree-`Θ(√m)` polynomial object.

**2. The counting object's rank half — rectangular multiplication
(Coppersmith; Alman–Williams).** Alman & Williams, *STOC 2017*, "Probabilistic
rank and matrix rigidity"; Coppersmith, *SIAM J. Comput.* 11 (1982). Williams'
SAT algorithms "split the `n` variables into two subsets … the `2^{n/2}×2^{n/2}`
matrix obtained by evaluating the circuit on all pairs … is (a simple function
of) a low-rank matrix. By using fast algorithms for rectangular matrix
multiplication … this leads to satisfiability algorithms for classes such as
`ACC⁰∘LTF`" (Limaye et al., op. cit., §1). The rank is bounded by the number of
monomials of the polynomial representation. *Predicts:* the rank is a function
of the SAME degree as (A). *Corroborates:* (A) and the rank are the same degree
quantity.

**3. The counting object's decorrelation half — CTW STOC 2026 + the pipeline.**
L. Chen, A. Tal & Y. Wang, *STOC 2026* / ECCC TR26-039, "Superquadratic Lower
Bounds for Depth-2 Linear Threshold Circuits" (opened via ECCC PDF fetch).
Opened quote: "we prove that there is a function `f ∈ E^NP` that requires
`n^{2.5−ε}`-size `THR∘THR` circuits for any `ε>0`. We obtain our new results by
designing a new `2^{n−n^{Ω(ε)}}`-time …" [algorithm]; the ACM abstract title is
"Superquadratic Lower Bounds for Depth-2 Linear Threshold Circuits"
(DOI 10.1145/3798129.3800802). Secondary commentary (lacker.io, *not* a primary
source, labelled SEARCH-summary): "their approach **pushes polynomial-method
representations of threshold functions** (following Alman–Chan–Williams) past
the quadratic regime." The pipeline is exactly cobble stage (0)–(6)
(`papers/watson_learning_stability_refs.md`): MAJ-normalize → random
restriction → exact residualization (scalar offset per column) → multiscale
counting → **signed rectangular multiplication** (Peres noise stability +
Coppersmith) → probabilistic-rank bottom layer. *Predicts:* the CTW advance is
on the **wire axis at depth two** (`n^{2.5−ε}` = gate exponent 2.5; runtime
`2^{n−n^Ω(1)}`), and the object is (A) ∘ (B) with (B) = restriction +
exact residualization. *Corroborates:* the object = estimation half ∘
decorrelation half.

**4. Chen–Williams, CCC 2019 — THR∘THR ↔ MAJ∘MAJ (opened via DROPS OAI
record).** Lijie Chen & R. Ryan Williams, "Stronger Connections Between Circuit
Analysis and Circuit Lower Bounds, via PCPs of Proximity", LIPIcs.CCC.2019.19.
Opened quote: "There is a non-trivial (`2^n/n^{ω(1)}` time) `1/poly(n)`-error
CAPP algorithm for `poly(n)`-size `THR∘THR` circuits **if and only if** there
is such an algorithm for `poly(n)`-size `MAJ∘MAJ`"; "We show equivalences
between algorithmic analysis of `THR∘THR` and these weaker classes … proved via
new simulations of THR circuits by circuits with MAJ gates." *Predicts:*
depth-2 CAPP is equivalent across THR/MAJ bases — a **basis change**, not a new
object. *Corroborates the isomer reading (Fig 12 :117).*

**5. Chen–Jin–Williams, FOCS 2019 — hardness magnification (opened via ECCC
TR19-118 / FOCS 2019).** Opened quote (Theorem 1.1 item 7): "`L_β ∉
TC_{d+O(log 1/ε)}[n^{1+ε}]`, then `C ⊄ TC_d[n^k]` for all `k`, for all
constants `d`." *Predicts:* the depth-3 route is **magnification** (an
`n^{1+ε}` TC lower bound for a sparse NP language implies NP lower bounds),
i.e. it converts a lower bound into a larger one — it does **not** supply a
counting object. *Corroborates:* magnification is a route, not an atom.

**6. Kane–Williams, STOC 2016 — the LO random restrictions (opened via
arXiv:1511.07860).** Opened quotes: "The key is a new random restriction lemma
for linear threshold functions. Our main analytical tool is the Littlewood-Offord
Lemma from additive combinatorics." Lemma 1.1: "`Pr_{ρ∼R_P}[f is not forced to
a constant by ρ] = O(|P|/√n)`." "There is no `MAJ∘LTF∘LTF` circuit of
`o(n^{3/2}/log³n)` gates or `o(n^{5/2}/log^{7/2}n)` wires that computes `B_n`."
And the Simons Institute review: "The first lower bound uses random
restrictions, while the second lower bound uses the **polynomial method**; both
results are still the state-of-the-art." *Predicts:* the two known depth-3
techniques are **LO random restrictions** and the **polynomial method** — BOTH
are the LO/moment objects. *Corroborates:* the depth-3 frontier is fenced by the
same two objects; no third counting object exists.

**7. Limaye–Srinivasan–Srinivasan, MFCS 2025 — probabilistic rank, and the
DEGREE BLOW-UP stated inside the paper (opened via DROPS HTML).** Opened
quotes: "Probabilistic Representations by low-degree polynomials … or Low
rank, which allows for an efficient reduction to rectangular matrix
multiplication"; "we use a related notion of **probabilistic rank** to obtain
satisfiability algorithms for circuit classes contained in `ACC⁰∘3-PTF`." And
**Remark 2, verbatim**: "Another reason our result does not work for `d`-PTFs
for `d≥4` is that the analogous decomposition … yields a decomposition with
`m ≥ n²` terms, and **the probabilistic degree of the Majority function on `m`
variables is `Ω(m)`**. Thus, we only get a polynomial of degree `Ω(n)`, which
does not yield a suitably non-trivial bound on the probabilistic rank of these
PTFs." *Predicts:* the polynomial-method degree for a majority/sign top is
`Ω(arity)` — for `m ≥ n²` terms it is `Ω(n)`; the method's reach stops exactly
where the decomposition degree exceeds `o(n)`. *Corroborates the depth-3 wall:
the polynomial-method degree blows up to `~n` for sign/threshold beyond the
depth-2 (quadratic) regime.*

**8. Tamaki, Springer 2025 — depth-2 exact counting (opened via
Springer/DROPS).** Opened quote: "a deterministic algorithm that, given a
depth 2 circuit `C` with `n` variables and `m` gates, where each gate is either
symmetric or linear threshold, runs in time `2^{n−Ω((n/(√m·poly(log n)))^c)}`
and counts the number of satisfying assignments"; super-polynomial saving only
if `m = O(n²/log^b n)`. *Predicts:* exact depth-2 counting is bounded by a
**sub-quadratic gate count**; at `m = n^c`, `c ≥ 2`, the saving vanishes.
*Corroborates:* even the exact counting object stops at depth two + sub-quadratic
gates.

**9. OUTSIDE complexity — Wu & Wang, arXiv:2611.02560 (2026), "Circuit Lower
Bounds for Extended Gate Bases from Subexponential Counting" (opened via arXiv
HTML).** This is a genuinely different 2026 object: **exact** counting via
**(i) affine characters** (`2^r[R x = d] = Σ_y (−1)^{y·d}(−1)^{(R^T y)·x}`) and
**(ii) unit-separated interpolation of symmetric gates**
(`[y = f(Σ_i b_i)] = Σ_{j=0}^{d} c_{j,y} ∏_i α_j^{b_i}` in a ring `R_p`),
composed with a **tensor-network contraction** theorem, giving exact counts in
time `(s+ℒ)^{O(1)}·2^{B+r+O(s/√log s)}` where `B = Σ_j log₂(d_j+1)` and `r` is
the affine rank. Opened quote: "The interpolation coefficients … [are] a finite
unramified extension of `ℤ/2^pℤ` … the complete sum is `2^r` times the desired
count"; "**These statements have no depth or fanout restriction. They include
majority and exact-Hamming-weight gates.**"; and on depth: "Tamaki gives
counting algorithms and `E^NP` lower bounds for depth-two circuits with
symmetric and threshold gates; **our symmetric-gate statement allows arbitrary
depth under the stated exceptional-gate budget.**" *Predicts (scrutinised):*
the object is **exact and depth-unrestricted**, but it **charges each symmetric
gate `log₂(arity)` in the branch exponent** `B`. For a depth-3 `THR∘THR∘THR`
circuit with `g = n^c` gates each of arity `Θ(n)`, `B = Θ(n^c log n) ≫
N/√log N`, so `2^B` is worse than brute force — **the arbitrary-depth claim is
under a budget that poly-many high-arity gates violate.** *Corroborates:* even
an exact algebraic interpolation/contraction object pays the arity in the
exponent; the depth-3 wall is "poly-many high-arity correlated gates."
*Provenance caveat (WATSON honesty):* this source cites two extraordinary 2026
preprints — "[5] OpenAI, *The Exponential Time Hypothesis is False*" and
"[2] Claude (Anthropic), *A `2^{o(n)}` Time Algorithm for 3-SAT*" — whose
content this room did **not** open and does **not** rely on; the structural
object above is read on its own and used only as an outside analogy.

**10. OUTSIDE complexity — the low-degree likelihood ratio / SoS
(statistical-computational gaps).** arXiv:2506.10748 "Computational Complexity
of Statistics: New Insights from Low-Degree Polynomials": "The following result
shows that `k ≈ √n` is the threshold for both detection and recovery by
`O(log n)`-degree polynomials. This matches the conjectured computational
threshold." arXiv:2605.30113 "Low-degree estimation thresholds in planted
hypergraphs and tensor PCA": "the central object is the **low-degree likelihood
ratio**". *Predicts:* outside complexity, the standard object for a
planted/correlated detection threshold is again the **degree-D projection of the
likelihood ratio** = a moment functional of order D, and its threshold is
`√n`-degree — the SAME degree floor. *Corroborates the duality:* even in
statistics/SoS the object is the moment object at order D.

**World tally.** 10 threads read (9 opened primaries + 1 secondary summary
labelled). Grading: every opened source **corroborates** the figures' reading —
the counting object is (A) a degree-`Θ(√m)` polynomial/moment object (sources
1, 2, 7, 10) composed with (B) a decorrelation/exact step (sources 3, 8, 9);
the depth-3 frontier is fenced by exactly the two objects LO and polynomial
method (source 6); the basis change THR↔MAJ is a re-reading (source 4);
magnification is a route, not an atom (source 5). **None conflicts.**

---

## DIAL cross-check (what the repo already fixed)

- **dial_46 / dial_48 (cobble pipeline).** `papers/loop_settlement_dial_48.md`:
  33 pipeline points × 10 families × n{30,40,60,80}, **0/33 core PASS**. The
  **restriction stage is the depth-3 driver**, ahead of both δ and counting:
  the depth-3 scalar-collapse probability is `≤ 2.4e-06` at `n=80` for all δ
  (0-1 nonconstant L1 fraction 1.0000), i.e. the exact-residualization step
  (cobble stage (3)) **does not exist at depth 3** for any generated point.
  Counting is never reached at depth 3. Best-bias point P17 fails on runtime
  (log₂cost 110.5 vs bound 71.1). This is the measured refutation of the
  **distinct half (B)** of the counting object.
- **dial_49 (density leg).** `papers/tier3_loop_cycle01.md`: the LP route (sharp
  Chebyshev–Markov on the tail) needs `K = Θ(m) = Θ(n)` (support `{0..m}`); the
  Edgeworth route needs standardized cumulants `λ_k = o(1)`, false on the
  correlated families (domtail λ3=1.155, repMaj λ4=−1.968); spread fixed-shape
  families kill BOTH; restriction coupling NULL (measure-preserving,
  n=8 enum diff 0.00). This is the measured refutation of the **estimation half
  (A)** beyond order `n^{c(d-1)/2}/δ`.
- **cycle 02 / floor_tails (WATSON-2).** The tail object IS the c.g.f. object IS
  the moment object; the genuinely non-moment objects (LO / anti-concentration /
  Stein) return **bounds in the hardness direction**, never the value.
- **dial_44 S52 (stacking).** `papers/loop_settlement_dial_44+42` in record:
  `stack_no_shape` — any runtime obeying the per-level pattern lower bound
  admits no `Tc0RuntimeShape` at `d≥2, c≥1`; the per-level `2^{n^c}` factor
  compounds `d` levels vs the `n^{c_0 n^δ}` budget. This is the exact term for
  "poly-many high-arity gates blow up the branch exponent" (Wu–Wang's `B`).

**Reading for this loop.** dial_48 refutes (B) at depth 3 exactly; dial_49
refutes (A) beyond the floor; cycle 02 shows the non-moment objects are bounds.
Cycle 03 adds the **duality theorem** (A = moment object) and the **outside
objects** (Wu–Wang exact interpolation; LDLR) — both of which re-encounter the
same degree/budget floor. No third object survives.

---

## FORECAST — explicit test

Forecast to test (from cycle 02): *"the depth-2 CTW counting object is
structurally DIFFERENT from the cumulant object (multiscale counting + signed
rectangular multiplication + polynomial method), and it EXTENDS to depth 3, so
it IS the import and depth-3 survives."*

**Verdict on the forecast: REFUTED — the counting object is NOT genuinely
distinct, and it does NOT extend.** Precisely:

**(i) The estimation half (A) is the DUAL of the moment object — same degree
floor.** The top gate is symmetric, so `acceptProb = E_x[f(N)]` with
`N = Σ_{i=1}^m g_i`. Let `P_D` be a degree-`D` polynomial with `P_D(N)=f(N)`
on `{0..m}`; then

```
E[f(N)] = E[P_D(N)] = Σ_{k≤D} c_k · E[N^k] = ⟨coeffs(P_D), moments(N)⟩ .
```

The polynomial method (approximate the **function**) and the moment method
(truncate the **distribution**) pair as the **same bilinear form** — a fact
sanity-checked numerically in `Temp\opencode\watson_import\duality_check.py`
(m=6, threshold 4: binomial-basis coeffs `[0,0,0,0,1,−4,10]`, moment functional
`= 11/32 =` exact `P[N≥4]`; non-evidence, scratch only). The floors coincide:
Paturi's 1/3-approximate degree of a symmetric threshold is `Θ(√m)` (exact
`Θ(m)`), and Alman–Chan–Williams' tight probabilistic-polynomial degree for
`TH_θ` is `Θ(√(n log s))`. **Polynomial-method degree = moment order.** The
low-rank/rectangular-multiplication half is bounded by the number of monomials
of `P_D`, again a function of the same `D`. So (A) is a **change of notation**,
not an atom (Fig 12 :117; Fig 6 :21; Fig 2 :40 — one evidence pool).

**(ii) The decorrelation half (B) is the wall itself, refuted at depth 3.**
(B) = random restriction + exact residualization, the only genuinely algorithmic
(non-moment) ingredient. dial_48 §2.3 measures it exactly: the depth-3
scalar-collapse probability is `≤ 2.4e-06` at `n=80` (all δ) — **the
residualization does not exist at depth 3**, so counting is never reached.
dial_49 §5: the restriction is **measure-preserving** (NULL coupling), so a
restriction-based import cannot help. Williams' ACC⁰ method gives `NEXP ⊄
ACC⁰` (not TC⁰); the depth-2 CTW advance is on the **wire axis at depth two**
(`n^{2.5−ε}` gates); depth-3 TC⁰ has **no** nontrivial SAT/CAPP in opened
literature (lacker.io problem record; `papers/loop_litwatch_tc0_01.md`
INHABITS-GENERAL: none).

**(iii) The degree blows up to `~n` for sign/threshold beyond depth two — stated
inside the opened sources.** Paturi: exact degree of the symmetric threshold is
`Θ(m)`. Alman–Chan–Williams: probabilistic degree of `TH_θ` is `Θ(√(n log s))`
in the low-degree regime; beyond the quadratic decomposition the degree degrades.
Limaye et al. MFCS 2025 Remark 2 (opened): "the probabilistic degree of the
Majority function on `m` variables is `Ω(m)`. Thus, we only get a polynomial of
degree `Ω(n)`." Wu–Wang 2026 (opened): exact interpolation charges
`B = Σ_j log₂(d_j+1)`; poly-many high-arity symmetric gates give `B = poly(n)`,
blowing up `2^B`. The three independent statements agree: **the degree/budget of
every representation of the sign top gate over poly-many high-arity correlated
middle gates is `Ω(m) = Ω(n^c)`.** This is the quoted-form wall: the polynomial
method needs degree `~n` for sign/threshold (Paturi / ACW / Limaye Remark 2).

**(iv) The genuinely distinct objects are bounds or routes, not values.**
Littlewood-Offord / anti-concentration (Kane–Williams, opened) is an **upper
bound** on the concentration function — the hardness direction. Chen–Williams
CCC 2019 (opened): THR∘THR↔MAJ∘MAJ is a **basis equivalence** (a re-reading).
Chen–Jin–Williams FOCS 2019 (opened): hardness magnification is a **route** that
turns an `n^{1+ε}` lower bound into a larger one — it supplies no counting
object. The LDLR/SoS object is again a **moment functional of order D**.
None returns `acceptProb`.

---

## VERDICT (from the figures)

The figures decide; the world and the repo corroborate.

**The depth-2 CTW counting object is NOT genuinely distinct from the
cumulant/moment object, and it does NOT extend to depth 3.** It decomposes as
`(A) estimation ∘ (B) decorrelation`:

1. **(A) is the moment object's dual.** The polynomial method (approximate the
   function) and the moment method (truncate the distribution) are the **same
   bilinear form** `⟨coeffs(P_D), moments(N)⟩` at the **same degree floor**
   `Θ(√m)` (approx) / `Θ(m)` (exact) — Paturi = Alman–Chan–Williams = the
   moment order (Fig 12 :5/:94/:117 isomer; Fig 6 :21; Fig 2 :40). Importing
   (A) **adds no atom**.
2. **(B) is the wall itself.** The exact-residualization/decorrelation step is
   the only non-moment ingredient, and it is refuted at depth 3 by dial_48
   (`≤ 2.4e-06`) with NULL coupling (dial_49 §5). Importing (B) **moves no
   wall** — it IS the wall.
3. **The degree blow-up is quoted, not inferred.** Paturi `Θ(m)`; Alman–Chan–
   Williams `Θ(√(n log s))`; Limaye Remark 2 `Ω(m)=Ω(n)`; Wu–Wang `B=poly(n)`.
   Every representation of the sign top over poly-many high-arity correlated
   middle gates has degree/budget `Ω(n^c)`.
4. **The counter is a filter, never the verdict** (Fig 9 :60, R14-3): a
   deterministic estimator cannot hand `acceptProb`; only the ground does.

**cost if wrong:** loops spent re-reading the same bond (estimation) or
re-running the same refuted restriction (decorrelation) — a rename/re-run
failure (Fig 1 :22). **undoable:** yes — record-only, no kernel claim, no Lean,
no slot. **reversed by:** (i) an explicit depth-3 estimator with polynomial
degree `o(√m)` on the correlated middle law that is `o(1)`-accurate (refutes the
Paturi/ACW degree floor — would be a major circuit result); or (ii) a
decorrelation `τ`, NOT a restriction, that makes poly-many high-arity middle
gates behave as if independent to `o(1)` while preserving the tail (refutes
dial_48/dial_49); or (iii) a **non-natural** object (constructive, large, and
yet not broken by the Naor–Reingold TC⁰ PRF — refutes the natural-proofs
barrier's applicability).

---

## STRUCTURAL STATEMENT OF THE MISSING OBJECT (effect terms)

Let the top gate be symmetric of 1/3-approximate degree `D = Θ(√m)` (Paturi;
exact `Θ(m)`), `m = n^c` middle gates sharing inputs. The missing object is a
functional `τ` with:

```
τ estimates P[S>=θ] to error o(1)                       (accuracy)
τ is evaluable at cost 2^{n-n^{Ω(1)}}                    (cost)
```

and `τ` is:

- **NON-MOMENT:** not a functional of the cumulant sequence / c.g.f. / the
  low-degree likelihood ratio of order `D` (else dial_49's floor applies:
  `D >= n^{c(d-1)/2}/δ`, empty at depth 3);
- **NON-LOW-DEGREE:** not a degree-`o(√m)` polynomial representation of the top
  symmetric gate (Paturi's degree floor; exact degree `Θ(m)`);
- **NON-NATURAL:** not both **constructive** (evaluable in time `poly(2^n)`) and
  **large** (accepts a `1/2^{Ω(n)}` fraction of random functions) — because the
  Naor–Reingold PRF family lives in TC⁰, so the Razborov–Rudich natural-proofs
  barrier applies in full to TC⁰; the object must be evaluated by an algorithm,
  not by truth-table statistics of random functions.

**Effect terms (arity / symmetry / scale).** arity `m = n^c` **correlated**
summands; symmetry = **symmetric (count-vector) top gate**; scale `n→∞`. In the
Tether's instrument-theoretic name (Fig 14 :154-155, R14-2) the object is the
depth-3 instance of the **reading-transform** whose cost is OPEN — concretely
the C8 `MissingLemma_MiddleDecorrelationHyp`
(`lean/FrontierTC0Shadow.lean`), constrained to be **non-natural**:

```
MissingLemma = a non-natural, non-moment decorrelation functional τ
  that, after restriction, makes poly-many high-arity middle gates behave as
  if independent to o(1) while preserving P[S>=θ].
```

In one sentence: *the counting object is `(moment object) ∘ (the wall)`; its
estimation half adds no atom (Fig 12 isomer; Fig 6 :21), its decorrelation half
is the wall re-encountered (dial_48 `≤2.4e-06`; dial_49 NULL coupling), and the
missing object is a non-natural, non-moment decorrelation functional of the
correlated middle law — which is the C8 object at depth 3.* This is a precise
re-statement of the carried blocker, NOT a proof and NOT a frontier jump; no
P=NP/P!=NP claim.

---

## CYCLE-03 DISPOSITION — the three closing answers

**(i) Is the counting object distinct, and does it extend?** Not distinct at its
core, and it does not extend. Its estimable half (polynomial method /
rectangular rank) is the **exact dual of the moment/cumulant object at the same
degree floor** `Θ(√m)` (Paturi = Alman–Chan–Williams = the moment order); its
only genuinely non-moment half (restriction + exact residualization / tensor
contraction) is **refuted at depth 3** by dial_48 (`≤2.4e-06`) with NULL
coupling (dial_49). The degree blows up to `Ω(m)=Ω(n)` for sign/threshold beyond
the depth-2 (quadratic) regime (Limaye MFCS 2025 Remark 2; Paturi; Wu–Wang
`B=poly(n)`). So the counting object is `(moment object) ∘ (the wall)`.

**(ii) The exact effect-term statement of the missing object.** *Import adds no
atom on the estimation half, and names the wall on the decorrelation half.* The
missing object is a **non-natural, non-moment decorrelation functional `τ`** of
the correlated middle law: arity `m=n^c` correlated summands, symmetric
(count-vector) top gate, scale `n→∞`; `τ` must be non-moment (not the cumulant
sequence / LDLR), non-low-degree (not the degree-`o(√m)` polynomial of the sign
top), and non-natural (Naor–Reingold TC⁰ PRF defeats the natural-proofs route).
It is the C8 `MissingLemma_MiddleDecorrelationHyp`, constrained non-natural —
i.e. the depth-3 instance of the Tether's **reading-transform with cost OPEN**
(Fig 14 :147, R14-2).

**(iii) Stop-condition.** This does **not** cleanly fire stop-condition (b) as a
genuine-absence **proof**, and it does **not** leave a clean live import either:
it finds **no genuinely distinct object** (the estimation half is the same
object; the distinct half is the wall), so the **net Doppler shift across cycles
01 → 02 → 03 is ZERO** and **stop-condition (c) fires as well**. Per the Tether
it is a **scoped genuine-absence/import statement** (Fig 6 :27 "from inside the
frame the two look the same"; Fig 9 :19 "the witness is always imported"), with
the standing caveat that **a search that finds nothing is never a proof of
absence** (Fig 8 :39; Fig 9 :44) — the non-natural/algorithmic-method direction
is named but not exhibited. **Disposition:** the depth-3 relocation track is at
a scoped genuine-absence verdict; the automation may **pause** per the cycle-02
disposition, with the non-natural decorrelation object recorded as the single
open import direction and the Fig 8 honesty caveat attached.

---

## SOURCES

Tether figures (PRIMARY): `watson/FIGURES_TEXT.md` — Fig 12 :5,:94,:117;
Fig 6 :21,:23,:27,:29-30; Fig 8 :39,:40-43,:53; Fig 9 :19,:22,:60;
Fig 14 :147,:154-155; Fig 5 :42-45; Fig 2 :29-31,:40; Fig 13 :115,:118;
Fig 1 :27; Fig 3 :19; Fig 4 :31; Fig 7 :35; Fig 10 :42; Fig 11 :39;
Operators :80; Symbols (ground).

World (SECONDARY; read, quoted above):
1. Alman, Chan & Williams, "Polynomial Representations of Threshold Functions
   and Algorithmic Applications", FOCS 2016 — https://arxiv.org/abs/1608.04355
   (tight probabilistic-polynomial degree `Θ(√(n log s))` quoted from the
   opened discussion, tmc.web.engr.illinois.edu/thr8_16.pdf).
2. Williams, "New algorithms and lower bounds for circuits with linear threshold
   gates" (STOC 2014) — https://arxiv.org/abs/1401.2444 (ACC∘THR polynomial
   method; `NEXP ⊄ ACC∘THR`).
3. Chen, Tal & Wang, "Superquadratic Lower Bounds for Depth-2 Linear Threshold
   Circuits", STOC 2026 / ECCC TR26-039 (opened via ECCC PDF text fetch) —
   https://dl.acm.org/doi/10.1145/3798129.3800802 ; secondary summary
   (SEARCH-summary, not relied on): https://lacker.io/complexity/problems/circuit-sat-frontier-beyond-acc0-thr.html
4. Chen & Williams, "Stronger Connections Between Circuit Analysis and Circuit
   Lower Bounds, via PCPs of Proximity", CCC 2019 — DOI
   10.4230/LIPIcs.CCC.2019.19 (opened via DROPS OAI record).
5. Chen, Jin & Williams, "Hardness Magnification for all Sparse NP Languages",
   FOCS 2019 — ECCC TR19-118,
   https://eccc.weizmann.ac.il/report/2019/118/ (opened).
6. Kane & Williams, "Super-Linear Gate and Super-Quadratic Wire Lower Bounds for
   Depth-Two and Depth-Three Threshold Circuits", STOC 2016 —
   https://arxiv.org/abs/1511.07860 (opened; LO restriction lemma quoted).
7. Limaye, Srinivasan & Srinivasan, "#SAT-Algorithms for Classes of Threshold
   Circuits Based on Probabilistic Rank", MFCS 2025 — DOI
   10.4230/LIPIcs.MFCS.2025.67 (opened HTML; Remark 2 quoted).
8. Tamaki, "A Satisfiability Algorithm for Depth Two Circuits with a
   Sub-Quadratic Number of Symmetric and Threshold Gates" (Springer 2025) — DOI
   10.1007/978-981-96-0668-9_20 (opened).
9. Wu & Wang, "Circuit Lower Bounds for Extended Gate Bases from Subexponential
   Counting", arXiv:2611.02560 (2026) — https://arxiv.org/html/2611.02560v1
   (opened; affine-character + unit-interpolation + tensor-network contraction;
   provenance caveat noted for its extraordinary cited preprints).
10. "Computational Complexity of Statistics: New Insights from Low-Degree
    Polynomials", arXiv:2506.10748 — https://arxiv.org/html/2506.10748v1 ;
    "Low-degree estimation thresholds in planted hypergraphs and tensor PCA",
    arXiv:2605.30113 (both opened via abstract/HTML; LDLR = degree-D moment
    object).

In-repo banked rows (read): `papers/watson_tier3_floor_tails.md`;
`papers/watson_tier3_degree_relocated.md`; `papers/watson_tier3_parallels.md`;
`papers/tier3_loop_cycle01.md`; `papers/tier3_loop_cycle02.md`;
`papers/loop_settlement_dial_48.md`; `papers/loop_settlement_dial_47.md`;
`papers/loop_watson_tc0est_01.md`; `papers/loop_litwatch_tc0_01.md`;
`papers/watson_learning_stability_refs.md`.

Scratch (python-only, uncommitted, **not** used to produce a number cited as
evidence): `Temp\opencode\watson_import\duality_check.py` (duality identity
`E[P_D(N)] = Σ_k c_k E[N^k]` sanity-checked m=6; non-evidence). No Lean build;
`lean/*.lean` untouched (sister session's uncommitted edits present throughout);
no kernel evidence; no P=NP/P!=NP claim. Tier B governs settlement.
