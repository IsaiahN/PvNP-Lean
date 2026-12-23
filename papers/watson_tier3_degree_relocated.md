# WATSON — Tier 3 (depth-3 TC0) relocated difficulty: estimating a high-degree symmetric function of a distribution

Date: 2026-12-23. HEAD at write: `6e2a686a` (papers watson_tier3_parallels) + uncommitted tree.
Scope: CARRIED-BLOCKER side-investigation. Per user ruling 2026-12-23, TIER B
(depth-2 THR∘THR CAPP) GOVERNS the frontier-link done-when; depth-3 TC0
(THR∘THR∘THR) is UNABANDONED but carried open, NOT the settlement gate.
This record is user-directed, into the carried blocker. It is NOT frontier-link
work and carries NO kernel evidence. No P=NP/P!=NP claim. Tether figures are
PRIMARY and decide; world sources are SECONDARY and only corroborate. Reader
note: the "degree" here is a variant reading of the Tier-3 collapse (top gate =
high-degree symmetric function of the middle-layer output distribution), accepted
by the user from `papers/watson_tier3_parallels.md`; it is a re-framing of the
same wall, not a new lower bound.

---

## QUESTION

The Tier-3 collapse was reframed (predecessor record, accepted) to: *"the top
gate is a high-DEGREE function (sign, degree ~n) of the middle-layer output
distribution."* The question this loop decides:

> How is a high-degree symmetric function of a DISTRIBUTION estimated without
> enumerating its support — across non-math fields — and does any method convert
> the degree-n evaluation into a **bounded, layer-propagating object**?

Effect terms. The top gate reads the empirical law of the m middle-layer outputs
`g_1(x),…,g_m(x)` (x uniform on \{0,1\}^n). Written as a scalar it is
`S(x)=Σ_i α_i g_i(x)` and the top gate is `sign(S−θ)` (resp. `1[S≥θ]`); its
expectation over x is the acceptance probability. Two things must be true for a
cheap estimator: (a) the distribution of `S` must be recoverable from a bounded
number of its low-order moments/cumulants — *without* summing over its `O(m)`
support points or `2^n` inputs; (b) those moments must themselves be computable in
polynomial time. The loop tests whether ANY field supplies such a bounded object,
and whether the object survives the adversarial (death) families.

---

## DOMAIN CENSUS (R = arity / symmetry / scale)

- **R (the object).** Arity m = n^c middle gates feeding ONE **symmetric** top
  gate (sign/threshold; exact degree Θ(m), 1/3-approximate degree Θ(√m) —
  Paturi). Symmetry: the top gate is invariant under permuting the middle outputs,
  so it is a function of the **count vector** `(N_0,…,N_1)` / of the **empirical
  measure** — i.e. of the middle-layer output distribution. Scale: n→∞, m=n^c
  with c≥1; the middle gates share inputs, so their outputs are **correlated**
  (the whole difficulty is the correlation, not the summation).
- **Domains, actors / currency / anchor:**
  - stat-mech: spins per scale / free energy, cumulant generating function /
    experiment.
  - probability: summand r.v.s / distribution function, marshalling moments /
    exact tail probability.
  - signal processing: samples of a process / cumulants + polyspectra / the
    process's true higher-order spectrum.
  - numerical analysis: grid / quadrature nodes / integration residual / the PDE
    or integrand value.
  - field theory: coupling order, Feynman graphs / vacuum energy / physical
    observable.
  - circuit complexity (the home field): middle gates / acceptance probability /
    the explicit hard language.
- **Partition or union.** The estimator is a UNION of two conditions — *accuracy*
  (order r large enough to beat the shape bias) AND *cost* (order r small enough
  that the moments are computable) — not one. Keep them separated; this is the
  whole finding.
- **Order by dependency.** The moment/cumulant object is upstream (it is what the
  top gate reads); the cost of computing those moments is downstream; the
  adversarial-family test is last.

---

## TETHER (primary — the figures decide)

Verbatim from `watson/FIGURES_TEXT.md`. Strain-tested line by line: each quoted
line must govern the **distribution/arrangement** quantity (the middle law), not
a different quantity, or the domain is re-censused.

- **Fig 12 :5** "A set of ingredients is not one. The bond is the rest of the
  information, and it is the half nothing was recording."
  **Fig 12 :94** "The arrangement is the substance."
  **Fig 12 :23** "this bond is symmetric, so the four are one term"
  → the middle-layer OUTPUT DISTRIBUTION *is* the arrangement over the gate
  outputs; symmetry (the top gate is symmetric) is exactly what makes the
  count-vector the carrier. The estimator that records only the gates ("the
  ingredients") and not their joint law ("the bond") has recorded half of itself.
  *Governs the arrangement quantity → no strain.* Corroborates the predecessor's
  Fig 12 reading.

- **Fig 12 :103-104** "Composition is recursive, and the level decides what is
  irreducible. A settled molecule becomes an atom for whatever composes over
  it. So irreducible is a fact about a level and never about the world, and there
  is no bottom"
  → this is the Tether's own charter for a **bounded, layer-propagating object**:
  a fixed-order summary at one level is an atom for the next. It licenses the
  K-cumulant vector as the propagated object. *Governs the layer-propagation
  quantity.* Corroborates.

- **Fig 4 :27-28** "The transform between scales loses information, and that is
  the point. Going up throws away detail; that is what makes the result
  reapplicable. But it means the trip is not reversible, and something carried up
  and brought back down will not match what was sent."
  **Fig 4 :31** "The gap is not an error to eliminate. It is the measurement of
  what the coarser description cannot hold, and it is the only honest report of
  how much was given up."
  → a cumulant truncation is exactly a **lossy coarse description**; the
  truncation error `δ_r` is the round-trip GAP, and Fig 4 says the gap is the
  honest report — not eliminable, only measurable. *Governs the truncation-error
  quantity.* Corroborates.

- **Fig 5 :26** "and then: does the new term cost less to state than the confusion
  it removes?"
  **Fig 5 :43** "A new term is worth having when stating it, plus what remains
  unexplained after it, costs less than what was unexplained before. A term that
  explains everything by saying nothing fails this, and so does a term that
  explains one occasion perfectly."
  **Fig 5 :45** "This is minimum description length, Rissanen 1978"
  → each additional cumulant is a **term whose admission is priced by the MDL
  bargain**: the K+1-th cumulant is admitted iff its description cost is less
  than the confusion (δ_{K+1}−δ_K) it removes. The bargain is exactly the
  accuracy/cost split of the census. *Governs the mint/compression quantity.*
  Corroborates.

- **Fig 2 :29** "An anchor is whatever settles the question and does not change
  its answer because of what any frame thinks."
  **Fig 2 :31** "Independence, between two frames, is how little they draw on the
  same evidence."
  **Fig 2 :40** "disqualifying for a verdict: agreement about the world is
  worthless when the agreeing frames share an evidence pool"
  **Fig 2 :42** "Buy independence in proportion to the cost of being wrong."
  → the cumulant estimate is a FRAME reading the middle law; the GROUND is the
  exact acceptance probability. A moment-closure estimator cannot certify its own
  error (it "shares the evidence pool" with its own truncation): see Fig 5 :67
  "a frame cannot certify its own completeness". Corroborates the relocation to
  Gaussianity. *Governs the anchor/independence quantity.*

- **Fig 13 :115** "The set is closed. The arrangements are not. That gap is why
  import exists."
  **Fig 13 :118** "So a frame can search without end and still not arrive:
  infinite effort inside a finite reach."
  → the MOMENT BASIS is closed (the moments of a fixed distribution are fixed);
  the ARRANGEMENTS (which combinations/orders you track, and how you close the
  hierarchy) are unbounded. Fig 13 :118 is the Tether's statement of exactly the
  (r ≫ n^{c(d-1)/2}) vs (r·log n = o(n)) trap: infinite effort, finite reach.
  *Governs the closure/reach quantity.* Corroborates.

- **Fig 14 :57-60 (the reading law)** "Every reading composes the web with the
  reading term, and every composition is lossy. The projection is never the web:
  indiscernibility is not identity … And the discarded readings do not vanish:
  the detail a crossing discards reappears above it as noise (Fig 13 :32). The
  hard region's amplifying residual is the web's adjacency that the linear
  reading had no slots for, re-entering as un-rankable residue."
  **Fig 14 :147** "The reading-composition is legal and unbounded, and its cost
  is the open question."
  → THE decisive line for this question. The truncation is a *reading*; the
  discarded high-order cumulants **re-enter as noise** (this is `δ_r`, the shape
  bias); and the COST of the reading-composition is **OPEN** — the figures do not
  claim a bounded object, they name its cost as the open item. *Governs the
  truncation-as-reading quantity.* Corroborates: the figures assert the
  RELOCATION and leave the cost open, which is precisely the residual.

- **Fig 1 :27** "They are frame-internal. A frame cannot score itself with a
  quantity it also produces." **Fig 9 :60** "Use filters for the budget and
  witnesses for the verdict. Never let a filter hand you a verdict."
  → a moment-closure estimator that outputs the LP midpoint is a FILTER for the
  budget; only a ground event (the exact acceptance, or a per-object witness)
  hands the verdict. Corroborates.

**Triangulation.** Figs 12 (arrangement), 4 (lossy round trip), 5 (MDL bargain),
13 (:115/:118 closure vs arrangements), 14 (:57-60 discarded detail re-enters;
:147 cost open), 2 (:42 independence) concur with LOW mutual overlap: the object
is an arrangement/measure; the truncation is a priced lossy reading; the cost of
the reading-composition is open. **TRIANGULATED.**

**Gap named.** No figure answers *the numeric order* r(n) at which the reading
must be truncated. The figures fix the SHAPE (relocation, MDL-bargain, cost-open)
and are SILENT on the exponent. That silence is information: it is a gap for the
Ground Maintainer, never a licence for the world to decide.

---

## WORLD (secondary — each source read; corroboration only)

**1. Statistical mechanics — cumulant expansion / linked-cluster theorem.**
Fermi/QM note + Springer chapter: the linked-cluster theorem states "the
perturbative corrections to the n-th cumulant are determined by all **connected**
Feynman diagrams with n external legs"; Mayer/fermi.ai: "the very same algebra is
the cumulant expansion of probability theory (ln of a moment generating function
keeps only connected correlations)". *Predicts:* a distribution is summarised by
its cumulants (connected correlations), layer by layer. *Corroborates* the
arrangement reading (Fig 12): the object is a connected-correlation hierarchy.
But the same source: the higher cumulants are **not** dropped — they are the
whole expansion.

**2. Probability — Edgeworth expansion; the asymptotic (divergent) series.**
Sellentin, Jaffe & Heavens, *A&A* / arXiv:1709.03452 (2017), "On the use of the
Edgeworth expansion in cosmology I": "the only distribution known which has a
finite number of cumulants is the Gaussian"; "number of samples n→∞ ⇒ convergence
(towards a Gaussian); number of terms N→∞ ⇒ DIVERGENCE"; "adding higher order
terms can lead to a rapid deterioration of the approximation". And: "The error of
O(n^{-N/2+1}) refers only to the precision of the characteristic function when it
is truncated after N terms. It is then unrepresentative of the error on the
probability density function." *Predicts:* the K-cumulant object is bounded **iff
you stay in the CLT regime**; it is not an unconditionally convergent object.
*Corroborates* the relocation; and it directly **refutes the forecast's "bounded
object" phrasing** — the Edgeworth series is divergent, so no finite K is
"canonical".

**3. Probability — Berry-Esseen.**
Berry 1941 / Esseen 1942; bound `sup_x|F_n(x)−Φ(x)| ≤ Cρ/(σ³√n)`, C≤0.4748
(Shevtsova 2011). Sources: MIT 6.436 notes; Wikipedia. *Crucially:* "For laws on
a lattice, the jumps by themselves force an error of the order 1/√n, and no
better bound is possible" — the atom at the mean forces the rate. *Predicts:*
the O(1/√n) CLT error is a HARD floor for lattice laws, and the theorem needs
**independent** summands. *Corroborates:* on the correlated/nested middle layer
Berry-Esseen does not apply, which is where the estimator dies (matches dial_08:
"Berry–Esseen does not rescue: it controls sums of independent summands").

**4. Probability — large deviations: Cramér / Varadhan, saddle-point.**
Touchette, *Physics Reports* 478 (2009) "The large deviation approach to
statistical mechanics" (Gärtner-Ellis: rate function `I(a)=sup_k{ka−λ(k)}`);
Bahadur & Ranga Rao, *Ann. Math. Statist.* 31 (1960) "On Deviations of the Sample
Mean": `p_n = ρ^n/(2πn)^{1/2} b_n [1+o(1)]`, with a full expansion and O(1/n^{k+1})
remainder **under the Cramér condition** (finite mgf in a neighbourhood) or a
lattice condition (their Cases 1–3). arXiv:1206.2592: `P(S_n>xσ)=
e^{−nΛ*(x/√n)}M(x)[1+O((1+x)/√n)]`, Cramér series relation. *Predicts:* the
saddle point converts a degree-n evaluation into an O(1) evaluation of the
cumulant generating function **provided the Cramér condition holds**; the error
degrades to O(1) when the deviation x reaches the √n scale. *Corroborates* the
relocation to Gaussianity/Cramér, and *conflicts* with any claim that the object
is n-independent: the validity region is (0, β_c).

**5. Probability — Stein's method (dependency graphs).**
Ross, *Probability Surveys* / arXiv:1109.1880 (2011); Chen-Shao 2004. Bound:
`d_W(W,Z) ≤ D²/σ³ ΣE|X_i|³ + √(26/π) D^{3/2}/σ² (ΣE X_i^4)^{1/2}`, D = max
dependency degree. *Predicts:* the CLT error is controlled by the **dependency
degree** D — the correlation structure is the cost. *Corroborates:* the middle
layer's shared-input correlation is the quantity that breaks the bound (D is not
small).

**6. Probability — method of moments / moment problem.**
Shohat-Tamarkin/Hamburger/Hausdorff; "Recent developments on the moment problem"
(Springer 2017): moment-determinacy iff the mgf exists on a neighbourhood
(**Cramér's condition** (h2)); a finite range/bounded support ⇒ determinate
(Kshirsagar; Hausdorff 1921). *Predicts:* on bounded support the moments DO
determine the law in principle — so there is no *in-principle* obstruction — but
determinacy is about uniqueness, not stable reconstruction. *Partially
corroborates / sharpens:* "no in-principle obstruction" ≠ "bounded computable
object"; the wall is computational + conditioning, not a non-identifiability.

**7. Signal processing — higher-order statistics / polyspectra.**
Mendel, *Proc. IEEE* 79 (1991) "Tutorial on higher-order statistics": "Cumulants…
are blind to any kind of a Gaussian process, whereas correlation is not"; "for
Gaussian signals only, all cumulant spectra of order greater than two are
identically zero"; IEEE Tech Navigator: bispectrum (3rd), trispectrum (4th).
*Predicts:* cumulants famously **vanish for Gaussian**; the non-Gaussian residue
lives in order ≥3 and is estimated by polyspectra. *Corroborates* the relocation:
if the middle law is Gaussian, order-2 (covariance) suffices; if not, you need
order ≥3 and up — and HOS estimation cost grows with order.

**8. Numerical analysis — sparse grids (Smolyak) and quasi-Monte Carlo.**
Barthelmann et al. 2000 / Bungartz-Griebel 2004: error
`‖f−f_I‖_∞ ≤ C_{D,r} M_I^{−r}(log M_I)^{(r+2)(D−1)+1}` vs tensor-product
`M^{−r/D}` — "the sparse grid replaces the 1/D exponent with a logarithmic
correction", but "the dependence of the quadrature error on the dimension in its
logarithmic term will cause problems for high-dimensional integrands". QMC /
Koksma-Hlawka: error `O((log N)^s/N)`, and "for s even as small as 10, n needs to
be about 10^39". *Predicts:* high-dim integration is `(1/δ)^{Θ(1)}` for smooth
integrands, but the log-power is linear in dimension D — the curse returns
without a smoothness/effective-dimension assumption. *Corroborates:* every method
pays in the smoothness/Gaussianity currency; the adversarial families zero it.

**9. Physics — Feynman-diagram / perturbative series (divergent asymptotics).**
EPJ H 2024 "The development of computational methods for Feynman diagrams":
"the perturbative expansion described by Feynman diagrams does not converge, but
is at best asymptotic"; Boyd 1999 "The Devil's Invention": "**Optimal Truncation
Rule**: the minimum error in an asymptotic series is usually achieved by
truncating the series so as to retain the smallest term"; the optimal order is
`N_* ≃ A/g`, error `∼e^{−A/g}`; Dyson's collapse (λ→−λ) forbids a nonzero radius.
*Predicts:* the bounded object exists but its order `N_* ∼ 1/coupling` is
coupling-dependent, and beyond the critical coupling the series is useless.
*Corroborates:* the truncation order is NOT universal — it is `n`-dependent
(`N_* ≃ A/g` with g the small parameter), exactly the forecast's weak point.

**10. Statistical mechanics — high-temperature / Plefka / TAP expansion.**
Plefka 1982; Georges-Yedidia-Kotliar; arXiv:1906.08479: "We performed an
expansion of Φ_J(β) close to β=0, which implies that this expansion is thus valid
in the region (0, β_c)… β_c is the first non-analyticity". *Predicts:* the
mean-field (leading-order) expansion is systematically correctable order by order
**inside a convergence region**; beyond β_c it breaks. *Corroborates* the
Cramér/Gaussianity relocation (the region of validity is the wall).

**11. Circuit complexity — approximate degree (Paturi).**
Paturi, *STOC 1992* "On the degree of polynomials that approximate symmetric
Boolean functions": the 1/3-approximate degree of a symmetric f is
`Θ(√(n(n−Γ(f))))`; the symmetric t-threshold is `Θ(√(nt))`. *Predicts:* a
symmetric top gate over m middle bits is exactly representable only from moments
up to order `m`, and 1/3-approximately from order `Θ(√m)`. *Corroborates:* this IS
the "degree ~n" reframing, made precise — the moment order needed is Θ(√m)
(constant error) to Θ(m) (exact).

**12. Circuit complexity — anticoncentration (Littlewood-Offord) and the
depth-3 frontier.**
Erdős-Littlewood-Offord (1943/45): `P(Σ ε_i a_i ∈ I) ≤ C(n,⌊n/2⌋)/2^n = O(n^{−1/2})`.
Kane & Williams, *STOC 2016*: depth-3 TC0 needs `n^{1.5−o(1)}` gates for an
explicit function, proved "via random restriction methods" and Littlewood-Offord
("instead of insisting that every bottom-layer gate is reduced, we use
Littlewood-Offord to calculate the probability that single gate is either forced
to a constant or depends on at most one variable"). STACS 2017 (MAJ_k∘MAJ_k):
"the minimum value of k for which there exists a MAJ_k∘MAJ_k circuit that
computes MAJ_n correctly on 2/3 fraction of all inputs is Θ(n^{1/2})" — i.e. the
**random-subset majority** construction. Nag 2026 (zenodo): "raising the
wire-exponent frontier for these classes from 3 to 7/2… SYM∘THR circuits…
correlation lower bounds". *Predicts:* the hard families are engineered so the
middle correlation survives every restriction and Littlewood-Offord is TIGHT —
the maximally-anti-concentrated / maximal-dependence case. *Corroborates:* the
death families are exactly where no smoothness/Gaussianity is available.

**World tally.** 12 sources read. Grading: sources 2, 4, 9 **conflict with the
strong form of the forecast** ("K = O(1/δ) independent of n"); the rest
corroborate the relocation. The conflict is a guide to re-census (the figures
already say the cost is OPEN, Fig 14 :147), not a licence to flip the figure.

---

## FORECAST — explicit test

Forecast to test: *"the canonical non-math answer is Edgeworth/cumulant truncation
+ large-deviation saddle point — track the first K cumulants of the middle scalar
S=Σα_i g_i(x), evaluate P[S≥θ] to error ~n^{−K/2}, with K=O(1/δ) INDEPENDENT of
n. This RELOCATES the wall to: how Gaussian/nice must the middle distribution be,
and adversarial death families (random-subset Maj, nested thresholds) are
non-Gaussian (concentrated/bimodal) where cumulants do not truncate."*

**Verdict on the forecast: CORROBORATED in mechanism; REFUTED in the
"K independent of n" clause** — and the repo has already measured both halves.

- *Corroborated — mechanism.* Sources 1–10 all reduce to cumulant/Edgeworth
  truncation + saddle point; sources 2 and 9 add that the object is a **divergent
  asymptotic series**, so "the canonical answer" is exactly right and exactly
  conditional (Cramér condition / convergence region / optimal truncation
  N_*≃A/g). The relocation to Gaussianity is confirmed by sources 6, 7, 10
  (determinacy ↔ mgf/Cramér; cumulants vanish for Gaussian; TAP valid only in
  (0,β_c)).

- *Corroborated — death families.* In-repo `loop_settlement_dial_13.md`: the
  "random-subset Maj (adversarial)" family "defeats all three methods" —
  `g_j = Maj(S_j)`, S_j random (n/2)-subsets, top Maj_m, m=n. `loop_settlement_
  dial_14.md` computes the limit law: with ρ≈1/2 common overlap,
  `Σ_j sign(Y_j)/m →ᵈ 2Φ(Z_0)−1`, a **non-Gaussian limit law** of variance
  `E[(2Φ(Z)−1)²] = 1/3` (checked here analytically: ∫Φ²φ dz = 1/3 by parts;
  dial_14 quotes ≈0.3348 — same non-zero variance). The repo's exact small-n
  enumeration gives Θ(1) bias at shifted thresholds (−0.015666 at n=12, −0.028993
  at n=16; limit −0.0353 at θ=0.2). **The death families are non-Gaussian exactly
  as the forecast says.**

- *Refuted — "K independent of n".* `loop_settlement_dial_08.md` measures the
  order-r closure bias `δ_r = Θ(1/r)` (banked values at r=1,2,3,5,9,19 give
  r·δ_r bounded — re-checked here) and the **d-level recurrence**
  `E_{l+1} ≤ A_ℓ·E_l + δ_r ⟹ E_d = Θ(min(1, n^{c(d−1)/2}/r))`. So the required
  order is `r ≫ n^{c(d−1)/2}/δ`, which is **n-dependent** (amplified by the
  d-layer composition), while the moment cost is `r·log n = o(n)`. At
  (d,c)=(3,2) these are incompatible by a factor `~n²/log n` (checked here:
  r_acc/r_cost ≈ 10^4 at n=10³, 2×10^7 at n=10⁶, 3×10^10 at n=10⁹). The forecast's
  "K = O(1/δ), independent of n" holds **only at depth ≤ 2** (dial_14 §2: the
  order-r LP midpoint is a conditional survivor at depth≤2 with r=n/log²n,
  bias O(1/r)=o(1), cost exp(O(n/log n))). At depth 3 the composition re-introduces
  the n-dependence. **The forecast is exact about the mechanism and wrong about
  the n-independence; the wrong clause is precisely the residual.**

---

## VERDICT (from the figures)

The figures decide; the world corroborates.

**Yes, there is a bounded object — the K-cumulant (equivalently, order-r
moment) truncation — and it IS the layer-propagating object the figures license
(Fig 12 :103-104: "a settled molecule becomes an atom for whatever composes over
it … there is no bottom"). The truncation converts the degree-n evaluation into
O(K) work per layer. BUT the figures name its cost and its gap as OPEN:**

1. **The object is a lossy reading, not the distribution** (Fig 4 :27-28,
   Fig 14 :57). The truncation error δ_r is the round-trip gap "the coarser
   description cannot hold" (Fig 4 :31) — not eliminable, only measurable.

2. **Each added cumulant is an MDL-priced term** (Fig 5 :26,:43,:45): admitted
   iff its description cost is less than the confusion it removes. This is the
   accuracy/cost split.

3. **The discarded high-order detail re-enters as noise** (Fig 14 :59-60):
   "the amplifying residual is the web's adjacency that the linear reading had no
   slots for, re-entering as un-rankable residue." This is δ_r's shape bias.

4. **The cost of the reading-composition is OPEN** (Fig 14 :147). The figures do
   NOT claim the object is bounded for free; they assert the relocation and leave
   the exponent open (a gap for the Ground Maintainer).

5. **The estimator is a filter, not a witness** (Fig 1 :27, Fig 9 :60): a
   moment-closure midpoint cannot hand the verdict; only the ground (exact
   acceptance / per-object witness) does.

So the figures' verdict is: **the relocated problem HAS a bounded object (the
K-cumulant truncation), and that object is exactly where the wall reappears** —
its required order is set by the Gaussianity/Cramér condition, and on the
adversarial families that condition fails and the object "re-hits the degree
wall." The figures fix the SHAPE and are silent on the exponent.

**cost if wrong:** loops spent re-deriving the same relocation (the shape is
already banked in dial_08/dial_14; a re-derivation in new words is a Fig 1 :22 /
rename failure). **undoable:** yes — record-only, no kernel claim, no Lean, no
slot. **reversed by:** (i) an estimator that evaluates `P[S≥θ]` to constant error
at depth 3 with `r = O(1/δ)` moment order INDEPENDENT of n at sub-exponential cost
(this would refute the dial_08 recurrence); or (ii) a proof that no bounded-order
object exists on the random-subset-Maj / nested-threshold families.

---

## STRUCTURAL STATEMENT OF THE RESIDUAL

Let the top gate be symmetric of 1/3-approximate degree `D = Θ(√m)` (Paturi;
exact degree Θ(m)), m = n^c middle gates. Model an estimator that factors through
moments/cumulants of order ≤ r of the middle vector; its per-level shape bias is
`δ_r = Θ(1/r)` (dial_08). Composition over d layers amplifies the per-level bias
(dial_08 recurrence):

```
E_d(r)  =  Θ( min(1,  n^{c(d-1)/2} / r) ).        (accuracy)
Cost(r) =  exp( O( r · log(mn) ) ).               (cost)
```

The estimator is admissible iff BOTH:

```
r  ≥  n^{c(d-1)/2} / δ        (accuracy floor)
r  ≤  n^{1-Ω(1)} / log n      (cost ceiling)
```

**The residual is the gap between the two floors:**

```
RESIDUAL  =  { r : r ≥ n^{c(d-1)/2}/δ }  ∩  { r : r·log n ≤ n^{1-Ω(1)} }
          =  ∅      for   c(d−1)/2  ≥  1−Ω(1),   i.e. for   c(d−1) ≥ 2.
```

- **Depth 2 (d=2): no amplification** (`n^{c(d-1)/2}=n^0=1`) ⟹ a fixed small r
  works; the object is genuinely bounded (dial_14 §2 conditional survivor,
  r=n/log²n, cost exp(O(n/log n)), bias o(1)). **This is the bounded object the
  forecast predicted — and it is real at depth ≤ 2.**
- **Depth 3 (d=3):** amplification `n^{c(d-1)/2}=n^c`; the floor `r ≥ n^c/δ`
  collides with the ceiling `r·log n ≤ n^{1-Ω(1)}` for c ≥ 2 (c(d−1)=2c ≥ 2).
  **Incompatible.** The bounded object exists in the closure but is unreachable at
  budget.
- **Adversarial families:** random-subset Maj (`g_j=Maj(S_j)`, |S_j|=n/2,
  corr≈1/2) and nested thresholds are the maximal-dependence case; their middle
  law is non-Gaussian (`E[(2Φ(Z)−1)²]=1/3≠0`), Berry-Esseen does not apply (it
  needs independent summands), and the cumulant hierarchy does not truncate at
  bounded order. **The degree wall is re-hit exactly there.**

In one sentence: *the relocated problem has a bounded object (K-cumulant
truncation) at depth ≤ 2; at depth 3 the composition amplifies the per-level
shape bias δ_r=Θ(1/r) by n^{c(d-1)/2}, so the accuracy floor r ≥ n^{c(d-1)/2}/δ
meets the cost ceiling r·log n = o(n) and the object re-hits the degree wall
exactly on the non-Gaussian adversarial families — the residual is the empty
intersection of the accuracy floor and the cost ceiling, and it is non-empty at
depth 3 for every c ≥ 2.* This is a precise re-statement of the carried blocker,
NOT a proof and NOT a frontier jump; no P=NP/P!=NP claim.

---

## SOURCES

Tether figures (PRIMARY): `watson/FIGURES_TEXT.md` — Fig 12 :5,:23,:94,:103-104;
Fig 4 :27-28,:31; Fig 5 :26,:43,:45,:67; Fig 2 :29,:31,:40,:42; Fig 13 :115,:118;
Fig 14 :57-60,:147; Fig 1 :27; Fig 9 :60.

In-repo banked rows (read): `papers/watson_tier3_parallels.md` (predecessor);
`papers/loop_settlement_dial_08.md` (δ_r, d-level recurrence, Berry-Esseen
refusal); `papers/loop_settlement_dial_13.md` (random-subset Maj defeats all
methods); `papers/loop_settlement_dial_14.md` (non-Gaussian limit law, depth-2
moment survivor); `papers/room_aw_boolean_degree.md` (polynomial method cannot
separate TC0).

World (SECONDARY; read, quoted above):
1. Sellentin, Jaffe & Heavens, "On the use of the Edgeworth expansion in
   cosmology I" (2017) — https://arxiv.org/abs/1709.03452
2. Berry (1941) / Esseen (1942); MIT 6.436J Lecture 17 —
   https://ocw.mit.edu/courses/6-436j-fundamentals-of-probability-fall-2018/f44fa78f05ac31a4ba2bd82f599dcf60_MIT6_436JF18_lec17.pdf
3. Bahadur & Ranga Rao, "On Deviations of the Sample Mean", Ann. Math. Statist.
   31 (1960) — https://doi.org/10.1214/aoms/1177705674
4. Touchette, "The large deviation approach to statistical mechanics", Phys. Rep.
   478 (2009) —
   https://courses.physics.ucsd.edu/2019/Spring/physics235/Touchette_Large%20Deviations.pdf
5. Ross, "Fundamentals of Stein's method", Probab. Surveys (2011) —
   https://arxiv.org/pdf/1109.1880
6. "Recent developments on the moment problem", J. Stat. Distrib. Appl. (2017) —
   https://link.springer.com/article/10.1186/s40488-017-0059-2
7. Mendel, "Tutorial on higher-order statistics (spectra) in signal processing
   and system theory", Proc. IEEE 79 (1991) —
   https://sipi.usc.edu/~mendel/publications/HOSATutorial.pdf
8. Bungartz & Griebel, "Sparse grids" (2004); Barthelmann et al. (2000) —
   https://ins.uni-bonn.de/media/public/publication-media/focm.pdf?pk=202
9. "The development of computational methods for Feynman diagrams", EPJ H (2024)
   — https://link.springer.com/article/10.1140/epjh/s13129-024-00067-6 ;
   Boyd, "The Devil's Invention" (1999) —
   https://websites.umich.edu/jpboyd/boydactaapplicreview.pdf
10. Plefka (1982); "High-temperature expansions and message passing algorithms"
    (2019) — https://iopscience.iop.org/article/10.1088/1742-5468/ab4bbb
11. Paturi, "On the degree of polynomials that approximate symmetric Boolean
    functions", STOC 1992 —
    https://cseweb.ucsd.edu/~paturi/myPapers/pubs/Paturi_1992_stoc.pdf
12. Kane & Williams, "Super-linear gate and super-quadratic wire lower bounds for
    depth-two and depth-three threshold circuits", STOC 2016 —
    https://arxiv.org/pdf/1511.07860 ; "Computing Majority by Constant Depth
    Majority Circuits with Low Fan-in Gates", STACS 2017 —
    https://drops.dagstuhl.de/storage/00lipics/lipics-vol066-stacs2017/LIPIcs.STACS.2017.49/LIPIcs.STACS.2017.49.pdf ;
    Nag, "Wire–Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold
    Circuits" (2026) — https://zenodo.org/records/23925761

Scratch (python-only, uncommitted): `Temp\opencode\watson_degree\check.py`
(δ_r order; limit-law variance 1/3; Paturi Θ(√m); (3,2) incompatibility).
No Lean build; no kernel evidence; no P=NP/P!=NP claim.
