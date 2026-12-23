# WATSON — Tier 3 (depth-3 TC0) TAIL floor: is the density-reconstruction
# floor `r >= n^{c(d-1)/2}/delta` fundamental for threshold-circuit TAILS?

Date: 2026-12-23. HEAD at write: **`c74df64c`** (`papers tier3_loop_cycle01:
consume dial_49 density-leg result`) + uncommitted tree (sister session's
uncommitted `lean/SettlementDialShadow.lean` edit + untracked
`lean/FrontierB3bShadow.olean`, `lean/buildlog.txt` present throughout,
**untouched by this record**).

Scope: **CARRIED-BLOCKER side-investigation.** Per user ruling 2026-12-23,
TIER B (depth-2 THR∘THR CAPP) GOVERNS the frontier-link done-when; depth-3 TC0
(THR∘THR∘THR) is UNABANDONED but carried open, NOT the settlement gate. This is
NOT frontier-link work and carries **NO kernel evidence**. Records + websearch/
webfetch only; python scratch in `Temp\opencode\watson_floor\` uncommitted.
**No Lean build, no Lean edit, no slot.** No P=NP/P!=NP claim.
Mode: **specified** (the object is a tail estimator for a fixed depth-3
threshold circuit; the field's standard theorems — Cramér, Littlewood-Offord,
saddle-point, Stein — are the ground for the readings; the depth-3 object itself
has no kernel).

Reader note: the "animating object" here is the one `cycle01` spawned — the
**TAIL-ONLY estimator**, a candidate to beat the density floor because the top
gate consumes only the CDF value `P[S>=theta]`, not the density of `S`.

---

## QUESTION

The predecessor relocated the Tier-3 wall to a **density-reconstruction floor**
(`papers/watson_tier3_degree_relocated.md`; `papers/tier3_loop_cycle01.md`):
an estimator that factors through moments/cumulants of the middle scalar
`S = Σ_i α_i g_i(x)` up to order `r` has per-level shape bias `δ_r = Θ(1/r)`,
composed over `d` layers to `E_d = Θ(min(1, n^{c(d-1)/2}/r))`, so the accuracy
floor is `r >= n^{c(d-1)/2}/delta` while the cost ceiling is
`r log n <= n^{1-Omega(1)}` — empty for `c(d-1) >= 2` (depth 3, `c=2`).
`cycle01` observed the top gate needs only the **TAIL** `P[S>=theta]` (a CDF
value), not the density, and spawned this loop.

Effect terms. The question this loop decides:

> **Is the floor `r >= n^{c(d-1)/2}/delta` FUNDAMENTAL for threshold-circuit
> TAILS, or can a NON-MOMENT object (large-deviations rate function /
> Littlewood-Offord / anti-concentration / saddle-point) compute the tail
> `P[S>=theta]` to `o(1)` error at sub-exponential cost below the floor?**

Two options and where each leads:
- **FUNDAMENTAL:** the tail floor equals the density floor; depth-3 tail
  estimation is NOT a bounded object in the current closure; the relocation
  "density -> tail" does not move the wall (an import/absence verdict, stop).
- **BEATABLE:** a bounded-order tail object survives at depth 3 where density
  reconstruction does not; the top gate's coarser consumption (one CDF value)
  buys a genuinely smaller object.

---

## DOMAIN CENSUS (R = arity / symmetry / scale)

- **R (the object).** A single CDF value `P[S>=theta]` of the middle scalar
  `S(x)=Σ_{i=1}^m α_i g_i(x)`, `g_i(x)=1[w_i·x>=b_i] in {0,1}`, `x` uniform on
  `{0,1}^n`. Arity `m = n^c` middle gates feeding ONE **symmetric** top gate
  (sign/threshold; exact degree `Θ(m)`, 1/3-approximate degree `Θ(√m)`,
  Paturi). Symmetry: the top reads the **count vector** / empirical law of the
  middle outputs. Scale: `n→∞`, `m=n^c`, `c>=1`; the middle gates **share
  inputs**, so the outputs are **correlated** — the difficulty is the
  correlation, not the summation. The consumed quantity is a **functional of
  the middle law** (one tail value), not the law.
- **Domains, actors / currency / anchor:**
  - large deviations: the summand sequence / rate function `I` / the tail
    exponent `exp(-nI)`.
  - additive combinatorics: the coefficient multiset / concentration function
    `Q(t)=sup_I P[S in I]` / the arithmetic structure of the weights.
  - saddle-point statistics: the sample mean / the c.g.f. `K(t)` / the CDF
    value `F(x)`.
  - Stein / concentration: dependent summands / dependency degree `D` / the
    normal-approximation error.
  - circuit complexity (home field): middle LTFs / acceptance probability / the
    explicit hard language (CAPP = the canonical tail problem).
- **Partition or union.** The tail estimator is a **UNION** of two conditions —
  an **object-identity** condition (is the "non-moment" object a NEW object or a
  reparametrization of the moment object?) AND a **regime** condition (which
  families the object is accurate on). Keep them separated.
- **Order by dependency.** Object-identity is upstream (it decides whether the
  floor can even move); the family-regime split is downstream; the complexity
  barrier (CAPP) is last.

---

## TETHER (primary — the figures decide)

Verbatim from `watson/FIGURES_TEXT.md`. Strain-tested line by line: each quoted
line must govern the **tail / CDF-value / estimator-object** quantity, not a
different quantity, or the domain is re-censused.

- **Fig 12 :5** "A set of ingredients is not one. The bond is the rest of the
  information, and it is the half nothing was recording."
  **Fig 12 :94** "The arrangement is the substance."
  **Fig 12 :125-126** "A composition costs in two currencies, and they do not
  add. Bits price the description. Actions price finding out whether it holds."
  → the tail is a value **of the arrangement** (the middle law). The
  "non-moment object" of the forecast is a **change of notation** for the same
  arrangement: the c.g.f. `λ(k)=Σ κ_j k^j/j!` records exactly the same bond
  (the cumulants) as the density. Fig 12 `:125-126` prices the object in two
  currencies: the tail's description cost is the number of cumulants, and its
  action cost is the ground evaluation — the two do not add, and the forecast
  tries to buy the tail with the wrong currency. *Governs the
  arrangement/object-identity quantity -> no strain.*

- **Fig 4 :27-29** "The transform between scales loses information, and that is
  the point. Going up throws away detail; that is what makes the result
  reapplicable. But it means the trip is not reversible, and something carried
  up and brought back down will not match what was sent."
  **Fig 4 :31** "The gap is not an error to eliminate. It is the measurement of
  what the coarser description cannot hold, and it is the only honest report of
  how much was given up."
  → the Cramér/saddle-point tail is a **coarse description** of the middle law;
  the Cramér-series truncation error is the round-trip **gap** `δ_r`, "what the
  coarser description cannot hold" — not eliminable, only measurable. The
  forecast's "bounded-order mgf" is exactly a coarser description whose gap is
  `δ_r`. *Governs the truncation-error quantity -> corroborates the predecessor.*

- **Fig 5 :42-45** "The acceptance test is a bargain, not a threshold. A new
  term is worth having when stating it, plus what remains unexplained after it,
  costs less than what was unexplained before ... This is minimum description
  length, Rissanen 1978."
  **Fig 5 :48** "Its own output is never a measure of success."
  → each Cramér-series correction term is an **MDL-priced term**: admitted iff
  its description cost (one cumulant) is less than the confusion
  (`δ_{r+1}-δ_r`) it removes; the saddle-point's leading term is not its own
  proof of success. *Governs the mint/compression quantity -> corroborates.*

- **Fig 14 :57** "Every reading composes the web with the reading term, and
  every composition is lossy."
  **Fig 14 :59-60** "And the discarded readings do not vanish: the detail a
  crossing discards reappears above it as noise (Fig 13 :32). The hard region's
  amplifying residual is the web's adjacency that the linear reading had no
  slots for, re-entering as un-rankable residue."
  **Fig 14 :147** "The reading-composition is legal and unbounded, and its cost
  is the open question."
  **Fig 14 :156-157 (R14-3)** "projections are never verdicts: filters for the
  budget, witnesses for the verdict. (Fig 9 :60.)"
  → THE decisive line. Reading the tail through the rate function is a
  **reading**; the discarded high-order cumulants **re-enter as the Cramér
  remainder** (`δ_r`); and the COST of the reading-composition is **OPEN** — the
  figures do not claim a bounded tail object, they name its cost as open.
  R14-3: the rate-function estimator is a **filter**, never the verdict.
  *Governs the truncation-as-reading quantity -> corroborates: the figures
  assert the relocation and leave the cost open.*

- **Fig 6 :21** "MINT composes inside the closure and can never add an atom."
  **Fig 6 :27** "Which is why some unreachability is depth and some is genuine
  absence, and from inside the frame the two look the same."
  **Fig 6 :23** "No frame escapes its own closure. The bound moves only on
  contact with a frame whose closure differs."
  **Fig 6 :29-30** "inward: is our representation adequate to hold it? ...
  outward: does another frame already hold it?"
  → a bounded-order tail object is either (INWARD) reachable inside the
  closure or (OUTWARD) an IMPORT. A rate function is not a new atom — it is the
  same c.g.f. atom read differently — so it does not move the wall (Fig 6 :21);
  the tail-vs-density distinction is a **reading**, and from inside the two look
  the same (:27). Import from a frame whose closure **differs** is the only
  move. *Governs the reachability quantity -> corroborates the import reading.*

- **Fig 8 :32** "Closure is idempotent. Composing inside a closed set never
  leaves it, so no search, however long, adds an atom."
  **Fig 8 :39** "So a search that finds nothing is never a proof of absence."
  **Fig 8 :40-43** "Underivable-in-principle and unreachable-at-this-budget are
  different facts, and they issue different instructions."
  **Fig 8 :53** "Residual first, frame second."
  → the "no bounded-order non-moment tail object" outcome is a search that
  found nothing, which is **not** a proof of absence; `cycle01`'s residual is
  described by arity/symmetry/scale (Fig 9 :22) before matching a frame.
  *Governs absence-vs-budget -> corroborates.*

- **Fig 9 :19** "the witness is always imported"
  **Fig 9 :22** "arity · symmetry · scale"
  **Fig 9 :44** "Only a sealed room can be searched to the end, and no frame is
  a sealed room. So searching and finding nothing proves nothing."
  **Fig 9 :60** "Use filters for the budget and witnesses for the verdict.
  Never let a filter hand you a verdict."
  → the tail witness (if any) is **imported**; describing the residual by
  arity/symmetry/scale is step one; and a rate-function estimator that returns a
  value is a **filter** until a ground event confirms it. *Governs the
  witness/filter quantity -> corroborates.*

- **Fig 2 :29-31** "An anchor is whatever settles the question and does not
  change its answer because of what any frame thinks ... Independence, between
  two frames, is how little they draw on the same evidence."
  **Fig 2 :40** "disqualifying for a verdict: agreement about the world is
  worthless when the agreeing frames share an evidence pool"
  → the rate function and the density reconstruction **share the evidence pool**
  (both are functions of the same c.g.f. / cumulant sequence); their "agreement"
  is one witness, not two. The ground is the exact `P[S>=theta]`. *Governs the
  independence/anchor quantity -> corroborates.*

**Triangulation.** Figs 12 (arrangement/object-identity), 4 (lossy round trip),
5 (MDL bargain), 14 (:59-60 discarded detail re-enters; :147 cost OPEN; R14-3
filter-not-verdict), 6/8/9 (reach vs absence; witness imported;
arity/symmetry/scale), 2 (:40 shared evidence pool) concur with LOW mutual
overlap: the non-moment object is a **re-reading of the same bond**, its
truncation is a **priced lossy reading**, its cost is **OPEN**, and the tail
witness is **imported**. **TRIANGULATED.**

**Gap named.** No figure answers *the numeric order* `r(n)` at which the tail
reading must be truncated. The figures fix the SHAPE (relocation, MDL-bargain,
cost-open, import-licensed) and are **SILENT** on the exponent. That silence is
information: a gap for the Ground Maintainer, never a licence for the world to
decide.

### All-figures compliance (per `watson/LOCAL_PRACTICE.md`, the all-figures rule)

| Fig | governing line (verbatim) | upheld here |
|---|---|---|
| 1 :19,:22 | "The residual is indexed by object slot, not aggregated." / "Aggregating across slots is how a live signal disappears into an average." | verdicts kept per family (dial_49), never averaged |
| 2 :40 | "agreement about the world is worthless when the agreeing frames share an evidence pool" | rate-function and density reconstruction are ONE evidence pool |
| 3 :19 | "Optimising a link that already works cannot rescue one that does not." | the tail-vs-density re-reading optimises a working link; the break is upstream (the c.g.f. object) |
| 4 :31 | "The gap is not an error to eliminate ... what the coarser description cannot hold" | Cramér truncation error is the round-trip gap `δ_r` |
| 5 :43-45 | MDL bargain, Rissanen 1978 | each Cramér term priced by the confusion it removes |
| 6 :21,:27 | "MINT composes inside the closure and can never add an atom." / depth vs genuine absence | the rate function is not a new atom; tail-vs-density is a reading |
| 7 :35 | "A room's agreement is variation, not a verdict." | same-object routes are variation, not independent witnesses |
| 8 :39,:41 | "a search that finds nothing is never a proof of absence" / underivable vs unreachable | the refutation is "no bounded-order tail object found", not absence |
| 9 :19,:22,:60 | "the witness is always imported" / "arity · symmetry · scale" / "filters for the budget ... verdict" | residual described by arity/symmetry/scale; rate function is a filter |
| 10 :42 | "A verifier that can reconstruct the claim cannot verify it." | a tail estimator cannot certify its own tail error |
| 11 :39 | "capability is a property of agent-and-habitat, never of the agent alone" | the tail object is a property of object-and-ground, not of the estimator alone |
| 12 :5,:94 | "A set of ingredients is not one." / "The arrangement is the substance." | the c.g.f. and the density record the same bond |
| 13 :115,:118 | "The set is closed. The arrangements are not." / "infinite effort inside a finite reach" | tail readings are arrangements over a closed moment set |
| 14 :59-60,:147 | discarded detail re-enters as noise / "its cost is the open question" | the Cramér remainder is the re-entering noise; cost OPEN |
| Op :80 | "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | no eighth tail operator exists inside the closure |
| Sym | "the ground: whatever settles the question ..." | ground = exact `P[S>=theta]` |

No figure is strained.

---

## WORLD (secondary — each source read; corroboration only)

**1. Large deviations — Cramér / Bahadur-Rao / Gärtner-Ellis.**
Bahadur & Ranga Rao, *Ann. Math. Statist.* 31 (1960), "On Deviations of the
Sample Mean": define `ψ(t)=e^{-at}φ(t)`, `φ` the m.g.f.; the tail is
`p_n = ρ^n/(2πn)^{1/2} · b_n[1+o(1)]` with `ρ=inf_t ψ(t)`, and a full expansion
`[1 + c_{1,n}/n + ... + c_{k,n}/n^k][1+O(1/n^{k+1})]` **under Cramér's
condition**. Touchette, *Phys. Rep.* 478 (2009): Gärtner-Ellis rate function
`I(a)=sup_k{ka-λ(k)}`. Joutard, *Ann. Inst. Stat. Math.* 65 (2013), "Strong
large deviations for arbitrary sequences": the expansion is
`P(Z_n>=a)=exp(-b_n I(a)+H(τ_a))/(σ_aτ_a√(2πb_n))[1+o(1)]` and his Assumption
(A.2) requires the **normalized c.g.f. to STABILIZE** (`φ_n(t)=φ(t)+b_n^{-1}H(t)
+o(b_n^{-1})`). *Predicts:* the tail is `exp(-nI(a))` reconstructed from
`λ = c.g.f.`; the object is `λ`, i.e. the full c.g.f. — **the same object as the
cumulant sequence**. *Corroborates the figures' object-identity reading; the
rate function is a re-reading of the bond, not a new atom.*

**2. Cramér series / method of cumulants — divergence.**
Döring, Jansen & Schubert, arXiv:2102.01459 (2021), "The Method of Cumulants
for the Normal Approximation": the Cramér/Statulevičius condition
`|κ_j| <= (j!)^{1+γ}/Δ^{j-2}`; "When γ=0, the condition implies that the
cumulant generating function φ(t)=log E[exp(tX)] ... is finite for |t|<Δ. This
is precisely Cramér's condition of finite exponential moments." "The bounds are
more intriguing for γ>0. In that case the Taylor expansions Σκ_j t^j/j! of the
cumulant generating function can have **zero radius of convergence** ..."
"it is **not clear at all that the coefficients of a divergent Taylor expansion
carry enough information** to allow for rigorous statements." Cramér
corrections: `P(X>=x)=e^{L(x)}P(Z>=x)(1+O((x+1)/Δ))`, `|L(x)|=O(x^3/Δ)`.
Petrov, "On large deviations for sums of independent random variables": the
k-th Cramér coefficient is "expressed in terms of the cumulants ... of order up
to and including k+3"; the expansion holds only for `x=o(√n)`. And (random
matrices panorama, 2017): "At scale x=O(√n) this 'correction' reasoning breaks
and it is not possible, in general, to give an equivalent for the tails ... in
terms of the normal ones." *Predicts:* the tail **correction** is a cumulant
series whose truncation error is `δ_r`-shaped and which DIVERGES past the
Cramér radius; a "bounded-order mgf" is a truncated cumulant sequence = the same
moment object. *Corroborates: the floor is fundamental for the tail.*

**3. Saddle-point — Lugannani-Rice.**
Lugannani & Rice, *Adv. Appl. Prob.* 12 (1980), "Saddle point approximation for
the distribution of the sum of independent random variables": the CDF tail
`P(X<=x) ~ Φ(n^{1/2}W) - φ(n^{1/2}W)n^{-1/2}(1/U - 1/W)` with
`W=sgn(T)[2(TK'(T)-K(T))]^{1/2}`, `U=T√(K''(T))`, `T` solving the saddle-point
equation `K'(T)=x`; relative error `O(n^{-3/2})` in the normal range, `O(n^{-1})`
generally. Arevalillo, *Statist. Probab. Letters* (2024) on the empirical
Lugannani-Rice: "The computation of `x_LR` is **unfeasible unless the CGF of the
distribution is known**"; the empirical saddlepoint "does not necessarily
outperform the normal one." *Predicts:* the tail is recovered from the c.g.f.
`K(t)` — **the same object** as the moment sequence; without `K` the formula is
vacuous. *Corroborates: the tail object is the c.g.f.; no new atom.*

**4. Littlewood-Offord / anti-concentration — a BOUND, not a value.**
Littlewood & Offord (1943), Erdős, *Bull. AMS* 51 (1945): for positive `v_i`,
`P[Σ ε_i v_i ∈ I] <= C·n^{-1/2}`; Sárközy & Szemerédi, *Acta Arith.* 11 (1965),
"Über ein Problem von Erdős und Moser": distinct `v_i` improve the concentration
to `(1+ε)·(8/√π)·2^n/n^{3/2}`; Halász, *Period. Math. Hungar.* 8 (1977),
"Estimates for the concentration function": `Q(0) <= C_k (R_k/n)^{1/(2k+1/2)}`
from the additive-energy count `R_k`. Krishnapur, "Anti-concentration
inequalities" (IISc lecture notes): concentration function `Q_X(t)=sup P[|X-a|<=t]`;
"an upper bound for `Q_X(t)` is called an anti-concentration inequality." All of
these are **upper bounds** on concentration — the **hardness direction**. They
certify that the distribution is spread (hence hard) but **do not compute
`P[S>=θ]`**. *Predicts:* LO/AC is a witness for "the distribution is maximally
non-Gaussian/hard", i.e. exactly the regime where the estimator class dies.
*Corroborates: LO is the wrong direction to beat the floor; it is a
hardness bound.*

**5. Stein / concentration for correlated summands.**
Ross, *Probab. Surveys* 8 (2011), "Fundamentals of Stein's method": dependency
neighborhoods bound `d_W(W,Z) <= D^2/σ^3 ΣE|X_i|^3 + √28 D^{3/2}/σ^2
√(ΣE X_i^4)`, `D = max_i |N_i|`; "under some conditions a CLT holds even with
D growing with n". Baldi & Rinott, *Ann. Probab.* 17 (1989): `|P(W<=w)-Φ(w)| <=
32(1+√6)Q^{1/2}`, `Q=|V|D^2B^3/σ^3`. *Predicts:* the CLT error is controlled by
the **dependency degree `D`** — the cost is the correlation. At depth 3, `D` is
`Θ(n^c)` (gates share inputs), so the bound grows; no `o(1)`. *Corroborates: the
correlation is the quantity that breaks every value-returning object.*

**6. Moment problem — tail bounds from moments (the exact floor).**
Royden, *Ann. Math. Statist.* (1953), "Bounds on a distribution function when
its first n moments are given": given `M_0..M_{2k}`, `F_d(d-) <= F(d) <=
F_d(d)`; the width is governed by the Christoffel-Darboux kernel. Hürlimann,
*J. Inequal. Appl.* (2015), "An explicit version of the Chebyshev-Markov-
Stieltjes inequalities": `Σ_{x_i<x} p(x_i) <= F_X(x) <= Σ_{x_i<x} p(x_i)+p(x)`
with `p` the inverse Christoffel-Darboux kernel — a **sharp bound on the CDF
(hence the TAIL)** from the first `2k` moments. *Predicts:* any `K`-moment
reconstruction of the tail is floored by the half-width of this LP interval —
**the same floor for the tail as for the density**. *Corroborates: the tail
floor equals the density floor.*

**7. Circuit complexity — the CAPP barrier (the tail IS CAPP).**
Chen, Jin, Williams et al., CCC 2019, "Stronger Connections Between Circuit
Analysis and Circuit Lower Bounds, via PCPs of Proximity": "There is a
non-trivial `(2^n/n^{ω(1)})` time `1/poly(n)`-error CAPP algorithm for
`poly(n)`-size THR∘THR circuits **if and only if** there is such an algorithm
for `poly(n)`-size MAJ∘MAJ"; and "for any constant `d`, if CAPP for `poly(n)`-
size `LT_d` circuits with error `δ` can be solved in `2^n/n^{ω(1)}` time, then
`NEXP ⊄ LT_d`." Kane & Williams, STOC 2016, "Super-linear gate and
super-quadratic wire lower bounds for depth-two and depth-three threshold
circuits": the depth-3 lower bounds are "via random restriction methods"; the
Random-Restriction-on-LTF Lemma is `Pr_ρ[f not forced to a constant] = O(|P|/√n)`,
and "our main analytical tool is the Littlewood-Offord Lemma." Nag, Zenodo
10.5281/zenodo.22382524 (2026), "Wire-Charged Restrictions: Touching and the
Root-Fan-In Frontier": gets a deterministic `2^{n-n^{δ_ε}}`-time acceptance-
probability (CAPP = tail) algorithm and `n^{3-ε}`-wire lower bound for THR∘THR,
and identifies "the exponent-3 barrier of the present black-box method" plus "a
Live-Literal Lemma whose proof would raise the wire exponent to (3.5)";
"once the survivors are black-box Boolean inputs to an arbitrary symmetric top,
a uniform analyzer must handle tops majority among them — whose `F_2`-probabilistic
degree is `Ω(√R)`"; and `k^3 W <= n^3` "exponent 3 is the wall". *Predicts:* the
field itself confirms the tail/acceptance-probability problem (CAPP) hits a wall
that no bounded-order object dissolves; restriction-based lower bounds use
anti-concentration (LO) precisely because it is the hardness tool. *Corroborates
the fundamental-floor verdict.*

**World tally.** 7 threads read. Grading: every source **corroborates** the
figures' object-identity reading (the tail object IS the c.g.f./moment object for
Cramér/saddle-point/LP; LO/AC/Stein are bounds in the hardness direction). None
conflicts with the figures. The forecast's "bounded-order mgf" is refuted by
sources 2, 4, 5; its mechanism is exactly right and exactly conditional.

---

## DIAL_49 (density leg, commit `3ac55b59`) — what it fixes for this loop

`papers/loop_settlement_dial_49.md` built the accepted depth-3 moment-hierarchy
residualizer EXACTLY (10 death families, n=30/40/60/80; exact moments
`E[S^k]=Σ_j S2(k,j)·j!·S'_j` via dial_48 gate-product sums; validated vs brute
n<=16 diff 0; randSubEns vs 200-seed avg 7e-4). Its exact result:

- **LP route (sharp Chebyshev-Markov on `P[S>=θ]`):** the bound half-width at
  fixed `K` is a **fundamental floor on ANY K-moment reconstruction** of the
  TAIL, `Θ(1)` for `K` independent of `n`; support is `{0..m}`, `m=n`, so exact
  only at `K=m=Θ(n)`. Fails spread/Gaussian-like families (n=80, K=8: ident
  `[0.2366,0.7406]` floor 0.252; thrshift 0.447; exp/randSub 0.27; shared
  0.261); succeeds only on **2-atom** families (repMaj/domtail width 0 at K=2).
- **Edgeworth route:** the remainder `φ(z)·(λ_K/K!)·He_{K-1}(z)` does not decay
  when standardized cumulants `λ_k=O(1)` in `n` (domtail `λ3=+1.155`,
  `λ4=-0.667`; repMaj `λ4=-1.968`; shared `λ4=-0.857`). Fails non-Gaussian;
  succeeds only CLT-like (`λ4=-2/n->0`: ident, thrshift).
- **Every family defeats >=1 route; spread-fixed-shape families (nested/exp/
  randSubEns/shared) kill BOTH.**
- **Gaussianity proxy INVERTED:** `corr(|λ4|, LP width K=8) = -0.73` (the LP
  succeeds on the MOST non-Gaussian, 2-atom families, fails on Gaussian ones).
- **Coupling NULL:** the dial_48 symmetric restriction is EXACTLY
  measure-preserving (n=8 enum diff `0.00e+00`) ⇒ law of `S`, ALL moments,
  cumulants and `P[S>=θ]` are identical to unrestricted; zero-fix restriction
  only INTENSIFIES non-Gaussianity (`λ4` explodes) or goes degenerate. "The
  circuit is by then nearly constant."
- **Order:** depth-3 needs `K=Θ(m)=Θ(n)`; the required order **grows with `n`,
  not with depth `d` alone**. The incompatible pair: (LP) a moment order
  `K=n^{o(1)}` that pins a `Θ(n)`-support measure, vs (Edgeworth)
  `λ_k(g_correlated)=o(1)` for correlated middle gates.

**Reading for this loop.** dial_49 was run on the **moment/LP and
Edgeworth** objects. Its LP half-width is a floor specifically on
**K-moment reconstruction of the TAIL** (Royden/Hürlimann = world source 6),
and its Edgeworth remainder is a floor on the **cumulant/mgf** object. So
dial_49 already contains the two objects the forecast hoped would beat the
floor — and both hit `Θ(1)`/non-decay. This WATSON loop adds the third and
fourth objects (rate function / LO / saddle-point) and asks whether ANY of
them escapes. It does not (below).

---

## FORECAST — explicit test

Forecast to test (from `cycle01` / the brief): *"the floor is BEATABLE for the
TAIL even when the density needs high order — because Cramér/saddle-point
extract the tail from the mgf (a single function, evaluable at bounded order),
so sub-exponential tail estimation survives at depth 3."*

**Verdict on the forecast: REFUTED — the floor is FUNDAMENTAL for the tail.**
The mechanism is a **representation**, not a **reduction**, and the tail's
required order is `ALSO >= n^{c(d-1)/2}/δ`. Precisely:

**(i) Object identity — the "non-moment" objects are the moment object.** The
rate function `I(a)=sup_k{ka-λ(k)}` and the saddle-point/Lugannani-Rice CDF are
**both functions of the c.g.f.** `λ(k)=log E[e^{kS}]=Σ_j κ_j k^j/j!` (world 1,
3). Evaluating `λ` at the saddle point `k*` requires the joint law of the gate
vector; its exact evaluation `log(2^{-n}Σ_x e^{k*S(x)})` is the counting
problem (the object dial_49 built). A "bounded-order" evaluation of `λ` is the
truncated c.g.f. `λ_r(k)=Σ_{j<=r} κ_j k^j/j!` = **the same cumulant object at
order `r`**. There is no new atom (Fig 6 :21, Fig 12 :5/:94): the tail is a
different **reading** of the same bond.

**(ii) The correction is the same `δ_r`.** The saddle-point leading term is not
the tail; the tail is `exp(-nI·)` times the **Cramér(-Petrov) series** whose
k-th coefficient depends on cumulants up to order `k+3` (Petrov) and whose
remainder is `O(x^3/Δ)` — small only for `x=o(Δ)` (Cramér/Statulevičius radius;
world 2). Past `Δ` the series **diverges** (zero radius of convergence, γ>0).
At depth 3 the effective fluctuation `x` scales as `n^{c(d-1)/2}` (dial_08
amplification), so the order needed is `r ≳ n^{c(d-1)/2}/δ`. This is exactly the
`δ_r=Θ(1/r)` shape bias (Fig 4 :31 gap; Fig 14 :59-60 re-entering noise).

**(iii) The exact floor is a floor on the TAIL.** dial_49's sharp
Chebyshev-Markov half-width (Royden/Hürlimann, world 6) is a **fundamental
lower bound on error for ANY `K`-moment reconstruction of `P[S>=θ]`** — the
tail, not the density — and it is `Θ(1)` for `K` independent of `n`, needing
`K=Θ(m)` on spread families. Since the rate function factors through the same
moments, the tail via the rate function is bounded below by the same floor:
`r >= n^{c(d-1)/2}/δ`.

**(iv) The genuinely non-moment objects are bounds, not values.** Littlewood-
Offord / anti-concentration (world 4) give **upper** bounds on the concentration
function — the hardness direction. Stein/concentration (world 5) bounds the CLT
error by the dependency degree `D`, which is `Θ(n^c)` and grows. Neither returns
`P[S>=θ]`. LO/AC is a **witness of maximal hardness**, i.e. the reason the
estimator class dies, not a way around it.

**(v) The forecast is CORRECT in one restricted regime.** In the
**large-deviation regime** (`θ` far in the tail), the LEADING term
`exp(-nI(θ/n))` needs `λ` at a single `k*`. IF the gates were independent (or
mean-field), `λ` factors and the tail is `O(1)`-computable — this is exactly the
**depth ≤ 2 / dial_14 survivor** (`r=n/log²n`, bias `o(1)`). On adversarial
depth-3 circuits the gates are correlated (independence bias `-0.18`, dial_14),
so `λ` does not factor and the correction series carries `δ_r`. The relocation
"density -> tail" does not move the wall because the wall lives in the c.g.f.
(the object **common** to both).

**(vi) Address of the three dial_49 questions (explicit).**

1. **Does the LP/Edgeworth dichotomy PREDICT the tail-route split?** **Yes, and
   the split is the same one.** The tail routes partition exactly as the
   moment routes: the **Cramér/saddle-point** route shares the c.g.f. object
   with **Edgeworth** and succeeds precisely on Gaussian-like/CLT families
   (`λ_k->0`, analytic c.g.f.) and fails on the fixed-shape non-Gaussian
   (`λ_k=O(1)`) families where the Cramér series diverges; the **LP** route
   succeeds on the **discrete/low-support/2-atom** families (where moments pin
   the measure) and fails on spread families; **Littlewood-Offord** is native to
   the **discrete/low-support** regime (its bounds are tight there) but returns a
   bound, not a value. So the discrete/low-support families and the Gaussian-like
   families split the tail routes **exactly as they split the density routes** —
   and the spread fixed-shape families defeat every tail route too.

2. **Is a SINGLE tail object possible on BOTH regimes, or is the dichotomy
   fundamental (an import is needed)?** **The dichotomy is fundamental; an import
   is needed.** A single tail object good on both would have to (LP-side) pin a
   `Θ(n)`-support measure from `n^{o(1)}` moments **AND** (saddle-point-side)
   have `λ_k=o(1)` for correlated gates — the exact incompatible pair dial_49
   names. Both conditions are conditions on the **same** c.g.f./moment object;
   they are met on **opposite** family classes (`corr(|λ4|,LP width) = -0.73`).
   Because moments determine the measure (uniqueness) but reconstruction is
   unstable, no bounded-order object covers both; the split is structural, not a
   gap in the search (Fig 8 :40-43; Fig 14 :147). Hence: **import** (Fig 6 :23,
   Fig 9 :19) — the witness must come from a frame whose closure differs.

3. **Does the NULL restriction coupling mean no restriction-based import can
   help?** **Yes.** dial_49 §5: the dial_48 symmetric restriction is EXACTLY
   measure-preserving ⇒ the law of `S`, all moments, cumulants and `P[S>=θ]` are
   identical to unrestricted (`n=8` enum diff `0.00e+00`); zero-fix restriction
   only INTENSIFIES non-Gaussianity. A restriction-based import (the Williams /
   CAPP depth-reduction paradigm: restrict, then analyze the restricted circuit)
   acts by **changing the distribution**; since the distribution is
   restriction-invariant (measure-preserving model) or made worse (zero-fix),
   the restriction frame **cannot** supply the witness. The witness must come
   from **outside** the restriction frame (Fig 6 :23 "contact with a frame whose
   closure differs" — and a restriction is not such a frame; it is the same
   frame with fewer live variables).

---

## VERDICT (from the figures)

The figures decide; the world and dial_49 corroborate.

**The floor `r >= n^{c(d-1)/2}/δ` is FUNDAMENTAL for threshold-circuit TAILS
at depth 3. The forecast is REFUTED.** The "non-moment" objects the forecast
names are not new atoms — they are **readings of the same c.g.f./moment bond**
(Cramér rate function, saddle-point/Lugannani-Rice, and the LP are all functions
of `λ`; Fig 12 :5/:94; Fig 6 :21), their truncation error is the same `δ_r`
round-trip gap (Fig 4 :31; Fig 14 :59-60), and their cost is **OPEN** (Fig 14
:147). The genuinely non-moment objects (Littlewood-Offord, anti-concentration,
Stein) return **bounds in the hardness direction**, never the tail value (Fig 9
:60: a bound is a filter, not a witness).

1. **Object identity.** The tail object equals the c.g.f. object equals the
   moment object. Change of variable, not reduction (Fig 12 :5/:94).
2. **Floor.** dial_49's sharp LP half-width is a floor on **any** `K`-moment
   reconstruction of `P[S>=θ]` (the tail), `Θ(1)` for `K` independent of `n`;
   the rate-function tail factors through the same moments, so it inherits the
   same floor (Fig 4 :31).
3. **Correction.** The saddle-point leading term needs the Cramér series, whose
   truncation is `δ_r`-shaped and diverges past the Cramér radius; at depth 3
   the order is `r ≳ n^{c(d-1)/2}/δ` (Fig 14 :59-60; world 2).
4. **Dichotomy fundamental.** The tail routes inherit dial_49's two-sided
   split; spread fixed-shape families defeat every route; no single object
   covers both (Fig 8 :40-43; Fig 14 :147).
5. **Import required, restriction cannot supply it.** The witness is imported
   (Fig 9 :19); restriction is measure-preserving / intensifying, so the import
   must come from **outside** the restriction frame (Fig 6 :23).
6. **The estimator is a filter, not a witness** (Fig 9 :60, R14-3): a
   rate-function value cannot hand the verdict; only the ground (exact
   `P[S>=θ]`) does.

**cost if wrong:** loops spent re-reading the same bond in new words — a
re-derivation of the banked relocation (Fig 1 :22 / rename failure; the shape is
already in dial_08/dial_14/dial_49). **undoable:** yes — record-only, no kernel
claim, no Lean, no slot. **reversed by:** (i) an explicit depth-3 tail estimator
with `r = O(1/δ)` order INDEPENDENT of `n` that is `o(1)`-accurate on BOTH a
spread fixed-shape family AND a CLT-like family (this would refute dial_49's
incompatible pair); or (ii) a proof that a single non-moment object (not a
function of the c.g.f.) computes `P[S>=θ]` on the spread families at
sub-exponential cost; or (iii) a restriction-based depth reduction that is NOT
measure-preserving yet preserves the tail to `o(1)` (this would refute the NULL
coupling).

---

## STRUCTURAL STATEMENT OF THE RESIDUAL

Let the top gate be symmetric of 1/3-approximate degree `D=Θ(√m)` (Paturi;
exact degree `Θ(m)`), `m=n^c` middle gates. The **tail** `P[S>=θ]` is the
acceptance probability (CAPP). The expected object would be a functional `τ`
with:

```
τ estimates P[S>=θ] to error o(1)   (accuracy)
τ is evaluable at order r, r·log n <= n^{1-Omega(1)}   (cost)
```

Every candidate `τ` falls into one of two classes:
- `τ` **factors through the c.g.f./moments** (Cramér rate function,
  saddle-point/LR, LP, Edgeworth). Then dial_49's floor applies:
  `r >= n^{c(d-1)/2}/δ` ⟹ empty intersection with the cost ceiling for
  `c(d-1) >= 2` (depth 3).
- `τ` is **genuinely non-moment** (Littlewood-Offord, anti-concentration,
  Stein). Then `τ` returns a **bound** (hardness direction), not the tail value;
  it is a filter, not a witness (Fig 9 :60).

```
RESIDUAL = { non-moment τ : τ returns P[S>=θ] to o(1) at sub-exp cost }
         = empty in the current closure
```

The residual is **not** an atomic object inside the closure (Fig 6 :21, Fig 8
:32). By arity/symmetry/scale it is: arity `m=n^c` correlated summands;
symmetry = symmetric (count-vector) top gate; scale `n→∞`. The figures read this
as an **IMPORT** (Fig 6 :23,:29-30; Fig 8 :53; Fig 9 :19,:22): the missing
object is characterised in effect terms and a frame whose closure differs must
supply it. The rate-function frame (large-deviation theory) supplies the
**shape** (the tail is `exp(-nI)` times a Cramér series), but its object — the
c.g.f. — is the **same** counting object, so importing it adds no atom and
moves no wall (Fig 6 :24 "a wrong atom costs more than starting from
primitives"). And a search that finds nothing is **never a proof of absence**
(Fig 8 :39; Fig 9 :44).

In one sentence: *the density -> tail relocation does NOT move the Tier-3 wall;
the tail's required order is `ALSO >= n^{c(d-1)/2}/δ`, because the Cramér/saddle-
point "tail object" is a re-reading of the same c.g.f./moment bond, its
truncation error is the same `δ_r` gap, the genuinely non-moment objects
(Littlewood-Offord / anti-concentration / Stein) return hardness bounds rather
than the tail value, and the restriction frame is measure-preserving so it
cannot supply the witness — the tail witness must be an import from outside the
restriction frame.* This is a precise re-statement of the carried blocker, NOT a
proof and NOT a frontier jump; no P=NP/P!=NP claim.

---

## SOURCES

Tether figures (PRIMARY): `watson/FIGURES_TEXT.md` — Fig 12 :5,:94,:125-126;
Fig 4 :27-29,:31; Fig 5 :42-45,:48; Fig 14 :57,:59-60,:147,:156-157; Fig 6
:21,:23,:27,:29-30; Fig 8 :32,:39,:40-43,:53; Fig 9 :19,:22,:44,:60; Fig 2
:29-31,:40; Fig 1 :19,:22; Fig 3 :19; Fig 7 :35; Fig 10 :42; Fig 11 :39;
Fig 13 :115,:118; Operators :80; Symbols (ground).

World (SECONDARY; read, quoted above):
1. Bahadur & Ranga Rao, "On Deviations of the Sample Mean", *Ann. Math.
   Statist.* 31 (1960) — https://doi.org/10.1214/aoms/1177705674
2. Joutard, "Strong large deviations for arbitrary sequences of random
   variables", *Ann. Inst. Stat. Math.* 65 (2013) —
   https://www.ism.ac.jp/editsec/aism/pdf/10463_2012_Article_361.pdf
3. Touchette, "The large deviation approach to statistical mechanics",
   *Phys. Rep.* 478 (2009).
4. Döring, Jansen & Schubert, "The Method of Cumulants for the Normal
   Approximation" (2021) — https://arxiv.org/abs/2102.01459
5. Petrov, "On large deviations for sums of independent random variables" —
   https://www.maths.usyd.edu.au/u/pubs/publist/preprints/2007/petrov-2.pdf
6. Lugannani & Rice, "Saddle point approximation for the distribution of the
   sum of independent random variables", *Adv. Appl. Prob.* 12 (1980) —
   https://doi.org/10.2307/1426607 ; Arevalillo (2024) on the empirical
   Lugannani-Rice — https://doi.org/10.1016/j.spl.2024.110105
7. Littlewood & Offord (1943); Erdős, *Bull. AMS* 51 (1945) —
   https://doi.org/10.1090/s0002-9904-1945-08454-7 ; Sárközy & Szemerédi,
   *Acta Arith.* 11 (1965) — https://doi.org/10.4064/aa-11-2-205-208 ;
   Halász, *Period. Math. Hungar.* 8 (1977) —
   https://doi.org/10.1007/bf02018403 ; Krishnapur, "Anti-concentration
   inequalities" — https://math.iisc.ac.in/~manju/anti-concentration.pdf
8. Ross, "Fundamentals of Stein's method", *Probab. Surveys* 8 (2011) —
   https://arxiv.org/pdf/1109.1880 ; Baldi & Rinott, *Ann. Probab.* 17 (1989) —
   https://doi.org/10.1214/aop/1176991178
9. Royden, "Bounds on a distribution function when its first n moments are
   given", *Ann. Math. Statist.* (1953) —
   https://doi.org/10.1214/aoms/1177728977 ; Hürlimann, "An explicit version
   of the Chebyshev-Markov-Stieltjes inequalities", *J. Inequal. Appl.* (2015)
   — https://doi.org/10.1186/s13660-015-0709-1
10. Chen, Jin, Williams et al., "Stronger Connections Between Circuit Analysis
    and Circuit Lower Bounds, via PCPs of Proximity", CCC 2019 —
    https://drops.dagstuhl.de/storage/00lipics/lipics-vol137-ccc2019/LIPIcs.CCC.2019.19/LIPIcs.CCC.2019.19.pdf
11. Kane & Williams, "Super-linear gate and super-quadratic wire lower bounds
    for depth-two and depth-three threshold circuits", STOC 2016 —
    https://arxiv.org/abs/1511.07860
12. Nag, "Wire-Charged Restrictions: Touching and the Root-Fan-In Frontier"
    (2026) — https://doi.org/10.5281/zenodo.22382524

In-repo banked rows (read): `papers/watson_tier3_degree_relocated.md`;
`papers/tier3_loop_cycle01.md`; `papers/watson_tier3_parallels.md`;
`papers/loop_settlement_dial_49.md`; `papers/loop_settlement_dial_08.md`;
`papers/loop_settlement_dial_13.md`; `papers/loop_settlement_dial_14.md`.

Scratch (python-only, uncommitted, **not** used to produce a number cited as
evidence): `Temp\opencode\watson_floor\` (this loop cites no self-produced
number; all figures are from sources read). No Lean build; `lean/*.lean`
untouched (sister session's uncommitted edits present throughout); no kernel
evidence; no P=NP/P!=NP claim. Tier B governs settlement.
