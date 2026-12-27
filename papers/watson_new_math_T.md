# WATSON: new math for the depth-3 TC0 window — the reading-transform T

QUESTION: Derive (as an ordinary construction, not a proof of any verdict)
the needed new math for the depth-3 TC0 window
`Tc0OpenHyp → DetAddOpen` — what is the object T that closes the window,
its shape, price, and the measurement that would end the search?

Status: records-only derivation. No Lean edits, no Python ground tests in
this room. No P=NP / P!=NP claim. No TC0 lower-bound claim.

```
DECIDES:     if the χ-bond transform is pat4-closed at poly description
             price -> we bank T as a priced-or-open construction and hand
             it to the next room's Python ground test; if the fine
             structure re-splits at order 8 in the χ-bond -> we bank T as
             a priced NON-solution (named object that does not compute T)
             and retire the shape. A = B -> do not run anything.
HOURS:       this record only (reading + derivation); ground tests belong
             to the next room, priced separately in S5.
PRIOR CASE:  banked_orth_traceless (dial_49/63-69 refutation ledger);
             banked_depth3_split; banked_nway_lockstep; dial_72/73/74;
             watson_T_shape_derivation (Fig 12 + Fig 14 R14-2 derivation).
ANALOGUE:    gauge-theory dimensional reduction (KK) and exchangeability
             mixtures (de Finetti) — see S7; both read, quoted, and
             judged corroborates|conflicts there.
LIMIT:       at n=10^6 / one year of lifetime, description cost must stay
             poly(n) and composition cost is the named open leaf; a
             construction whose composition cost grows 2^{Theta(n)} on the
             traceless arm is not T, however cheap to state (Fig 12
             two currencies). See S8 exit condition.
```

---

## DOMAIN CENSUS (before any figure line is chosen)

R: arity 2-with-two-readers (a circuit arrangement read by the count
recursion and by the parity/χ structure it discards — one field, two
readings, a seam); symmetry: the count reading is symmetric under gate
permutation, the χ reading is not (parity is order-sensitive) — the
asymmetry is the object; scale: step (one recursion turn), cycle (one
order ladder), level (one molecule settling into an atom).

- **The web / circuit:** actors = weight atoms `{W1,b1,W2,b2,w3,b3}` +
  arrangement bonds; currency = exact `{0,1}^n` inputs and exact integer
  moment entries `S`; anchor = the exact `2^n` ground enumerator
  (`P[top=1]`, exact integer `S`).
- **The count reading:** actors = the EXCH recursion + count classes
  (n+1 of them); currency = bits (description); anchor = `D_res = 2^{Theta(n)}`
  joint state it cannot compress.
- **The χ reading:** actors = parity characters / pat4 xor-patterns;
  currency = actions (finding out whether the bond holds); anchor = the
  same exact ground, read separately.
- **Union:** count ∩ χ = the web read twice. It is a compound, not a
  partition: neither reading alone is the object (Fig 9 :54-58 discipline:
  unbundle before searching again).
- Order (Fig 3): operands first, bond second, transform third, recursion
  re-fired last. Nothing above the break is diagnosable before the bond
  lands.

---

## S1 — STUBBORN PROBLEM: the depth-3 traceless wall

The wall, banked with exact failing terms (`banked_orth_traceless.md`,
`banked_depth3_split.md`, `banked_what_is_removed.md`,
`banked_why_depth3_hard.md`):

- ORTH/Hadamard flat-spectrum bottom layers (`W1W1ᵀ = nI`, every row
  weight `n/2`) carry information **not in weights, counts, singular
  directions, or low-order jointly computed statistics** — stored in
  parity relations between rows. Orthogonalization **removes coordinate
  identity and every additive summary** (weight, spectrum, count,
  low-order moments); what remains is relational structure (parity
  patterns of subsets), which has no poly-size summary of the count type.
- Exact failing terms (do not re-dial): moments/cumulants need
  `K = Theta(n)`; Sheppard `err 0.097→0.077` rebounds on H₁₆; k-marginal
  LP (TD_k/SA_k, dial_63) half-width `Theta(1)` and growing;
  macro-conditioning r=1 collapses IRM (+0.42→0) but ORTH stays stably
  high-rank; six white-box families hit Walls A–D; distillation MLP
  error grows n=12→14 on every family; RM(1,k) correction resolves only
  1/22 (k=3) / 1/46 (k=4) with off-class moments exactly 0; tensor
  truncation needs rank `2^{n/2}` full; rank features are not a function
  (k=3: rank1→{3/256,11/256}).
- The **4→8 jump**: 4-way is equality-priced (`n`-poly bond); 8-way splits
  inside equality classes by 4-subset xor pattern
  (`(2,2,2,2)`: 5/131072 vs 21/131072; distinct: −5/16777216 vs
  11/16777216, dial_69). The 8-way quad-parity spread (1/8192 at k=3,
  1/1048576 at k=4) remains: each even order is bond-priced poly, the
  next order carries a new split.
- **16-way self-similarity falsified** (dial_72): at m=16 the 4-submask
  pattern already determines `S` exactly (pat4 resolves fully,
  pat8 adds nothing) — so the split plateaus at the 4-block level on
  core scope rather than compounding. The wall sits between orders (at
  order 6), not inside a self-similar remainder chain.
- **dial_72/73 lockstep breaks**: "remainder at order m equals input at
  order m+2" has precision exactly `0/10192` (4→6), `0/181540` (6→8),
  `14/58716` (8→16, recall 14/14 re-enters buried in new distinctions).
  At unit steps (dial_73) precision is exactly 0 at every unit link
  3→4 … 7→8 on ORTH/BLOCK, identical across step sizes
  σ∈{1,2,doubling,m−1,m−2} — ex-nihilo is not a step-size artefact.
  Consumed distinctions refine lower consumed ones (83%/90% at m=8),
  but the discarded remainder is empty on ORTH/BLOCK: refinement of
  consumed ≠ chaining of discarded.
- **dial_74 emergence fails on the unsplit poset**: the `K_X`-cell poset
  is exactly family-blind (identical 884 atoms / 3930 covers for
  ORTH/CYC/IRM/NEST at n=8; determination 0.6000 = base rate). With
  `S`-refined bonds the relation signal separates {ORTH,BLOCK} from
  {CYC,IRM,NEST} — dial_72's pays/plateau split — not the
  traced/traceless labels. The bond poset must carry `S` to be a poset
  of bonds.

**Obstruction, exact:** on the traceless arm, the information the next
layer needs is in a representation no count-based or low-order method
reads, and the parity-level trace does not compress: the xor bitmap is
exact at every order (Xmax = 0) at exponential budget `B_X` (2, 9, 93,
2519, 10630 at m=2,4,6,8,16, n=16), while the poly type consumer pays
only up to order 6 and splits at 8 and 16 (spread 1.9e-6, 1.9e-8).
Everything else is banked. The remaining object is the reading-transform
`T` (discrete χ-class bond) with remainder shrinking rather than growing.

---

## S2 — ABSTRACTION: the essential structure

From all banked measurements, the state that matters is the
**parity-class bond**, not the weights, not the spectrum, not the
counts. The flat map's composition determines the lockstep — and the
lockstep is broken (S1), so the flat map is the wrong composition.
Candidate shape for `T`, per figure:

- Slots: the exact weight atoms `{W1,b1,W2,b2,w3,b3}` are held fixed
  (C4 white-box). The operands do not change.
- Bonds: `T` changes the bond, not the operands. The flat
  exchangeable/count bond is replaced by a discrete χ-class bond
  (count classes × parity/pat4 classes) per operand-pair. This is the
  Fig 14 R14-2 operator — see TETHER below.
- Falsifier: the χ-bond must make the discarded remainder **shrink** at
  every order, not just one (banked_nway_lockstep: "`T` must make the
  remainder shrink at every order, not just one"). The dial_72/73
  precision counts are the falsifier's yardstick.
- Prices: two currencies, held apart (below). Description price is
  logarithmic in the bond vocabulary; composition cost is open.
- Level discipline: a settled molecule becomes an atom at the next
  level, so `T`'s output must be a settled term the recursion can
  compose over — and settling is necessary, not sufficient (Fig 5
  amendment).

---

## S3 — NEW OBJECTS AND DEFINITIONS

One line per object (next to Notion's definitions table):

1. **`χBond` — the discrete parity-class bond.** Object: a typed
   relation between two operands recording which count/parity class the
   pair falls in. Verbatim figure: Fig 12 :46, Fig 14 :155 (below).
2. **Pat4-Bond atom** — the 4-submask xor-pattern cell, the exact atom
   at order ≥8 on the Sylvester/ORTH arm (dial_72: pat4 resolves fully,
   pat8 redundant). Verbatim figure: Fig 12 :103-104 level decides
   irreducible (below).
3. **Partial-exchangeability clock** — a per-level local potential that
   reads χ classes (frame-relative conversion: each layer prices its
   own descent; traceless layers have no local clock yet — `Tc0OpenHyp`
   is that absence, banked_frame_relative_conversion). Verbatim
   figure: Fig 13 :21-22 "gradient: a difference that can be spent"
   (below).
4. **Histogram-broken tractable subunit** — the type-level cell
   (partition type + parity) where the consumer pays at poly budget
   (≤ order 6 on ORTH; BLOCK at all orders). The subunit is the level
   at which `T`'s description is priced; the fine structure is the
   remainder. Verbatim figure: Fig 12 :99-100 bond price (below).
5. **Central-curvature approximator** — a reading of the web through
   the χ channel: counts classes as curvature, parity classes as the
   discrete fan the gradient reading discards. Verbatim figure:
   Fig 14 :40-41 "gradient reads the spendable … discards the count →
   it re-enters as the discrete fan" (below).

Figures govern 1, 2, 4, 5 directly. Object 3 (the local clock) is
**not governed by any figure line** — gap for Isaiah (see S8). The
banked frame-relative conversion supplies it from the corpus, not the
figures; the world does not decide it either.

---

## S4 — GENERALIZE / RELAX: what loses the wall its teeth

Candidate relaxations; each names which banked refutation it evades and
which it must still defeat.

**(R1) Average-approximability instead of pointwise.** Replace
`|estimate − acceptProb| ≤ err(n)` pointwise (the `Tc0EstimatorHyp`
field) by average-over-restrictions accuracy (the `MissingLemma_
ExplicitRestrictionFamilyHyp` field, deterministic sampling form
deliberately absent in the shadow file). *Evades:* dial_63's
`Theta(1)` half-width (a pointwise width — an average width can decay
while pointwise stays `Theta(1)`). *Must still defeat:* dial_66's
anti-vanishing (no student trend vanishes with n on any family — an
average trend must be exhibited, not assumed) and the derandomization
field the shadow skeleton refuses to admit.

**(R2) Bounded-weight / symmetric subfamilies.** Restrict the window
to circuits whose bottom layer is symmetric (cyclic/block/nested —
the dial_68 pays arm) or bounded-weight, where the count-measurable
cover already discharges the EXCH recursion exactly
(`{χ=0} ↝ {count-measurable}`, banked). *Evades:* the entire
traceless ledger (ORTH row is out of scope by construction).
*Must still defeat:* the charge that this re-derives the traced side —
it must state its scope in the first line and never claim the
traceless arm (banked_depth3_split PIL: "do not claim depth-3
solved/solvable from the traced side").

**(R3) Random-weight vs adversarial-weight.** On random-weight
families the χ-extent is a concentration quantity; the worst case
(adversarial weights at the `2^{n/2}` truncation bound) is out of
scope. *Evades:* dial_68's `2^{n/2}` rank (a worst-case bound, not a
typical one). *Must still defeat:* dial_72's CYC/IRM/NEST plateau —
randomness of weights does not fix intake mismatch (the parity-pattern
intake is mismatched to cyclic/overlap geometry at both levels), so
R3 must name its family class too.

**(R4) Closure under pat4 only (the dial_72 open question as a
relaxation).** Take the level structure to be type → pat4 → identity,
with 8-submask levels provably redundant for Sylvester. *Evades:*
the exponential `B_X` growth at orders ≥8 (pat4 budget is the
paying budget). *Must still defeat:* dial_74's open question — whether
pat4-sufficiency coincides with zero `S`-splitting inside pat4 cells —
and the IRM_L1 arm, where pat4 has no labels to offer (dense overlap,
no parity structure). R4 is arm-scoped until L3b discriminates.

---

## S5 — PROVE / TEST / COUNTEREXAMPLES: the five-failure audit

The contraction must not re-derive the banked rename-closure traps.
Audit (strict):

1. **k-marginal LP / Sherali–Adams** (dial_63): any derivation whose
   bond is a k-wise marginal consistency constraint re-derives
   `width(SA_k) ≳ width(TD_k) = Theta(1)` at k=2,3. *Reject.*
2. **Count-LP moment / moment functionals** (dial_49/65/67): any bond
   that is a smooth moment functional re-derives `K = Theta(n)` needed
   and Sheppard rebound. *Reject.*
3. **Tensor-truncation / smooth bonds** (dial_68): any SVD-truncated
   bond re-derives rank `2^{n/2}` on ORTH. *Reject.* The derived bond
   is discrete-labelled (parity characters, `2^k = n` on Sylvester).
4. **Enumerator-average corrections** (dial_67 / wall-A room): a
   weight-only correction re-derives the 1/22 removal rate and
   off-class error injection. The transform is not a feature to add;
   it is a re-typing of the bond (T_shape_derivation §3, audit #4).
5. **Lockstep remainder chaining** (dial_72/73): any derivation that
   promotes the discarded remainder to the next order's input
   re-derives precision 0 at every tested link. The banked positive
   is refinement of *consumed* distinctions (83%/90%) — which is not
   remainder chaining and must not be conflated with it.

**Discriminating ground tests (NEXT STEP — this room runs none;
the next room owns them):**

- (T1) pat4-sufficiency as theorem: `K_T + pat4 = K_X` exactly on
  Sylvester (dial_72 §4 next-turn). Pass: equality of cell counts at
  m=8,16 on the full core scope. Fail: any pat4 cell with `S` split.
- (T2) `T` drives `χ → 0` and `o(1)`-preserves `P[top=1]` on ORTH
  (T_shape_derivation L3a): exact `2^n` ground, n=8,10,12,14(,16);
  pass = post-transform recursion error ≤ 0.005, monotone-down in n;
  fail = floor ≥ 0.02 non-trending.
- (T3) IRM_L1 arm (L3b): bond labels exist (shape extends) or no
  labels (shape is arm-scoped; two bonds owed). Decided by the same
  exact ground, separately.
- (T4) Regression (L4): T keeps paying on CYC_MAJ/CYC_OR/BLOCK/NEST
  where dial_68 already pays. A transform breaking a paid family is
  rejected even if T2 passes.
- (T5) Expansion-independence as theorem (dial_73 §4): image `K_X`-
  equivalence coincides for all `add-k` expansions. Pass/fail is a
  cell-count identity.

---

## S6 — NOTATION: the language the next room uses

`T : (g, B_exch) ↦ (same operands, B_χ)` — the reading-transform on
the bonded arrangement (molecule), indexed by the read layer. Typed
variables:

```
g        : white-box circuit description {W1,b1,W2,b2,w3,b3}
B_exch   : flat exchangeable / count bond (the input bond)
B_χ      : χ-class bond (count classes × parity/pat4 classes)
χ        : exchangeability defect (the order parameter T must kill)
B_T(m)   : #type cells at order m (poly budget, histogram level)
B_X(m)   : #xor/pat4 cells at order m (bitmap budget, exact)
D_m      : discarded remainder at order m (same-K_T pairs, S different)
B_σ(m)   : cumulative budget under ladder σ
err(n)   : pointwise error bound (Tc0EstimatorHyp) or avg-restriction
           error (MissingLemma_ExplicitRestrictionFamilyHyp)
```

Units of the price: **bits price the description, actions price
finding out whether it holds — they do not add** (Fig 12 :125-130,
below). Description: `|T| = (k+1)·log2(|atoms|+1) + (k−1)·log2(|bonds|)`
(Operators :77; Fig 12 :42). Composition cost: open (R14-1/R14-2).
The next room writes one reading per line, instrument named, and
never lets a projection hand down a verdict (Fig 9 :60, R14-3).

---

## S7 — BRIDGES: candidates from OTHER areas

Each bridge is READ (not snippet), quoted, with venue/year, prediction,
and corroborates|conflicts vs the Tether derivation.

**B1. Measure theory — de Finetti exchangeability.**
de Finetti, B., *La probabilité n'existe pas*, Springer Lecture Notes
in Economics and Mathematical Systems 57 (1974); theorem c. 1937.
Quote (read): "exchangeable observations are conditionally independent
relative to some latent variable… exchangeable sequences are mixtures
of i.i.d. sequences" — "there is some probability measure m on the
interval [0,1] and some random variable Y such that… the conditional
probability distribution of the whole sequence given the value of Y
is… conditionally independent given Y" (Wikipedia, *De Finetti's
theorem*, retrieved 2026-12-27; refs: de Finetti 1974; Diaconis &
Freedman, *Annals of Probability* 8 (1980)).
Predicts here: the count reading's latent variable is exactly the
mixing measure Y; the χ defect is the failure of conditional
independence given Y, and a χ-bond is the conditioning that restores
it — the latent variable made white-box. Corroborates the S2
abstraction (T = the conditioning that makes the read layer
exchangeable). Conflicts: nothing — de Finetti needs infinite
exchangeability; our sequences are finite (extendibility is the named
caveat, quoted above: "the theorem is not generally true in [the
finite] case"). **Corroborates, with the finite-length caveat named.**

**B2. Representation theory — Peter–Weyl / character theory.**
Peter & Weyl, *Mathematische Annalen* 92 (1927); Weyl character
theory. Quote (read): "Every irreducible representation (τ,Vτ) of a
compact group into a Hilbert space is finite-dimensional and there
exists an inner product on Vτ such that τ is unitary… Vρ is the direct
Hilbert sum of the isotypes Vρ(τ)" and "the characters of irreducible
representations of G form an orthonormal set" (Wikipedia, *Representation
theory of finite groups*, retrieved 2026-12-27; refs: Serre 1977;
Fulton & Harris 1991; Echterhoff & Deitmar 2009).
Predicts here: the parity characters of the Sylvester/ORTH arm form a
finite orthonormal basis of the read layer, so a discrete-labelled
bond exists with `2^k = n` labels and polyz-size description — the
representation-theoretic ground of the discrete-bond derivation
(T_shape_derivation §2b). Corroborates the bond's poly range. Silent
on composition cost (existence of a basis is not a cheap transform).
**Corroborates, scope-limited to existence.**

**B3. Gauge theory — Kaluza–Klein dimensional reduction.**
Kaluza, T., *Sitzungsber. Preuss. Akad. Wiss. Berlin* (1921); Klein,
O., *Zeitschrift für Physik* 37 (1926). Quote (read): "there are three
dimensions of space and one of time but with an additional spatial
dimension in the shape of a tiny circle… the identification of
electric charge with motion in the fifth dimension" and "the extra
fifth dimension can be understood to be the circle group U(1)…
gauge symmetry is the symmetry of circular compact dimensions"
(Wikipedia, *Kaluza–Klein theory*, retrieved 2026-12-27; refs:
Kaluza 1921; Klein 1926; Appelquist, Chodos & Freund 1987, Addison–Wesley).
Predicts here: the compact (cyclic) hidden coordinate — the χ class —
looks from the reduced (count) theory like a charge/internal label;
reducing along it (T) moves information between the two readings the
same way KK moves it between gravity and electromagnetism.
Corroborates the T_shape KK re-derivation. **Corroborates as an
analogue; KK is not evidence for the circuit claim** (its own
predictions failed, Electron mass off by 10¹⁸ — read, same source).

**B4. Iterative refinement via the characteristic equation —
Cayley–Hamilton.** Cayley, A., *Philos. Trans. R. Soc. Lond.* 148
(1858); Frobenius, F., *J. Reine Angew. Math.* 84 (1878). Quote
(read): "every square matrix over a commutative ring… satisfies its
own characteristic equation… `pA(A)=0`… An can be expressed as a
linear combination of the lower matrix powers of A" (Wikipedia,
*Cayley–Hamilton theorem*, retrieved 2026-12-27; refs: Cayley 1858;
Frobenius 1878).
Predicts here: every order `m ≥ n` moment is a linear combination of
lower orders (the mass law / moment ladder is an annihilating-polynomial
fact, not a miracle), and the recurrence coefficients are trace
identities — a candidate closed form for the `B_T` doubling ladder.
Corroborates the order ladder's algebra. **Corroborates the recurrence
shape; silent on the pat4 split, which is not a polynomial identity.**
The finite-length caveat of B1 has its analogue here: C–H is exact,
so any deviation measured on the ORTH arm is in the reading, not the
algebra — a useful discriminator for T5.

**B5. No-cloning / information erasure — thermodynamics.**
Wootters & Zurek, *Nature* 299 (1982); Dieks, D., *Phys. Lett. A* 92
(1982). Quote (read): "it is impossible to create an independent and
identical copy of an arbitrary unknown quantum state… There is no
unitary operator U on H⊗H such that for all normalised states…
`U(|ϕ⟩A⊗|e⟩B) = e^{iα}|ϕ⟩A⊗|ϕ⟩B`" (Wikipedia, *No-cloning theorem*,
retrieved 2026-12-27; refs: Wootters & Zurek, *Nature* 299 (1982);
Dieks 1982). Predicts here: a transform that copies the χ structure
into the count reading without the exact weights (black-box) must
fail — the white-box premise C4 is the no-cloning premise in circuit
language. Corroborates C4 and the dial_63/66 black-box blindness.
**Corroborates the white-box constraint.**

Bridges not used, named: Navier–Stokes order-by-order correction —
rejected: the correction series there is an asymptotic expansion in
a small parameter, and our wall is not asymptotic (the spread decays
~n^{−m/2} while `B_X` explodes — the two do not share a small
parameter). Naming the rejection keeps the bridge list honest.

---

## S8 — RIGORIZATION: what would make T Lean-checkable, and the exit

In effect terms, the Lean shape would be:

- **Theorem shape:** a conditional construction theorem —
  `Tc0EstimatorHyp` instance (estimate, err, runtime, accurate) **plus**
  the named transfer field (`Tc0TransferHyp.transfer`, mirroring
  `ThrThrLowerHyp.transfer` / Williams Thm 1.3) gives `NoTc0Shape`.
  Hypothesis composition only; the estimator field is the unproven
  step (FrontierTC0Shadow.lean: "The slot existing as a term is not an
  instance: no inhabitant is given").
- **Hypothesis shape:** `err → 0` pointwise (or avg-restriction form,
  R1) with runtime in `Tc0RuntimeShape`
  (`t n ≤ M·2^{n − c·n^{α}} + M`) — the DetAddOpen ε-rate (1/poly) is
  the named hypothesis field, not a definition.
- **Guard term:** the wheel's namesake — `Filter.Tendsto err atTop
  (nhds 0)` **and** a per-level local clock field (the
  partial-exchangeability clock, S3 object 3), because the wheel's
  slots (CappThrThrHyp, CappRuntimeShape, Tc0OpenHyp) are empty by
  declaration: the guard is the field that would fill them.

**Named gap after the pass:** the local clock (S3-3) is not governed by
any figure line — a gap for Isaiah, never let the world decide. Also
open: the Fig 14 composition cost (R14-1: "a composition holding two
readings in one pass at preserved cost would end the duality; its
proven non-existence would complete it" — Fig 14 :150-151), and the
Fig 5 sufficiency amendment (settled ≠ composable, Fig 5 :69-72).

**Exit condition (the measurement that ends the search):** run T1–T5
(S5) on the exact `2^n` ground. If pat4-sufficiency fails (any pat4
cell splits on `S` at m=8 or 16, core scope), or the post-transform
recursion error floors ≥ 0.02 non-trending in n on ORTH, the χ-bond
shape is refuted as a computation of T: bank it as a priced
non-solution and retire the shape. If T1–T4 pass and T3 returns "no
labels" on IRM_L1, the honest verdict is two bonds, and C5 as a
universal claim is refuted in its current form. Either outcome ends
the search as posed.

---

## TETHER (primary, verbatim) — derivation per domain

**Fig 12 (The Bond) — outputs T's object type (carrier).**
Fig 12 :46: *"A bond is the typed relation between two operands.
There are seven, they are not interchangeable, and which one holds is
not recoverable from the operands."* → T's state is the bond; the
operands are held fixed.
Fig 12 :99-100: *"A bond costs what it could have been, and nothing
more. The price of an arrangement is the choice it records, so it is
logarithmic in the number of bonds available."* → the poly range is
conceivable only on the discrete-label reading of "bond".
Fig 12 :103-104: *"Composition is recursive, and the level decides
what is irreducible."* / *"A settled molecule becomes an atom for
whatever composes over it. So irreducible is a fact about a level and
never about the world, and there is no bottom."* → pat4 / type /
identity are level-relative atoms, not world properties.
Fig 12 :125-126: *"A composition costs in two currencies, and they do
not add."* / *"Bits price the description. Actions price finding out
whether it holds."* → the two prices are held apart (S6).
[triangulated with Fig 14 below]

**Fig 14 (The Six Readings) — outputs T's operator type.**
Fig 14 :153-155: *"A reading-transform is that class's central case:
it changes the bond, not the operands"* and *"the class inherits the
cost-open status of the only banked structure-acting operator:
negation joins nothing, and what a unary operator costs is open."*
→ T is a bond-changing reading-transform, priced-or-open.
Fig 14 :40-41: *"gradient reads the spendable … discards the count →
it re-enters as the discrete fan."* → the χ channel is the discarded
reading re-entering.
Fig 14 :156-157: *"projections are never verdicts: filters for the
budget, witnesses for the verdict."* → T is a filter composition;
the ground discharges it.
[triangulated with Fig 12 above]

**Fig 4 (The Membrane) — outputs the round-trip discipline.**
Fig 4 :30-31: *"So take the round trip and measure the gap. Without
it you are navigating by dead reckoning."* Fig 4 :31-32: *"The gap is
not an error to eliminate. It is the measurement of what the coarser
description cannot hold."* → the shrinking-remainder test (S2/S5) is
the measured gap, reported, never eliminated by fiat. [single-source]

**Fig 13 (Minimum Viable Set) — outputs the lockstep / remainder law.**
Fig 13 :27-28: *"They alternate, and the alternation is where both
the recursion and the randomness come from."* Fig 13 :30-32: *"And
because each turn leaves a remainder (the residual) that re-enters
the next, it is also where the randomness comes from."* → the
remainder re-enters is a figure law; dial_72/73 measure where it
breaks (precision 0) — the break is the residual in effect terms.
[triangulated with banked_nway_lockstep measurement]

**Fig 2 — outputs the validation filter.**
Fig 2 :45: *"Frames range against the ground. They do not negotiate
with it."* Fig 2 :40: *"agreement about the world is worthless when
the agreeing frames share an evidence pool."* → no T-candidate is
banked by proxy-agreement; only the exact ground discharges it. →
The `S`/cell falsifier and the T1–T5 tests are ground measures, not
agreement among poly-size proxies. [triangulated with Fig 9 below]

**Fig 9 (Leave/Arrive/Search) — outputs the verdict discipline.**
Fig 9 :60: *"Use filters for the budget and witnesses for the verdict.
Never let a filter hand you a verdict."* Fig 9 :27-28: *"describe it
before you go looking, or any frame you pick will seem to fit."*
→ S1 states the obstruction in effect terms before any figure line.
[single-source]

**Fig 5 — outputs the mint discipline.**
Fig 5 :42-43: *"A new term is worth having when stating it, plus what
remains unexplained after it, costs less than what was unexplained
before."* Fig 5 :69-70: *"settling is necessary for a term to be
composed over, and it is not sufficient."* → T must pass the bargain
(and settling buys nothing about composability). [single-source]

**Fig 6 — outputs the null (non-import) constraint.**
Fig 6 :21: *"MINT composes inside the closure and can never add an
atom."* → T adds no atom; its material is in the closure. [single-source]

**Gap (plainly):** no figure line governs the per-level local clock
(S3-3) — what prices a layer's descent from inside that layer. The
corpus's frame-relative conversion names it; the figures do not.
Gap for Isaiah. The world does not decide it.

---

## WORLD (secondary, each source read — see S7)

- **Measure theory:** de Finetti (1974, Springer LNE 57), *"exchangeable
  sequences are mixtures of i.i.d. sequences."* Predicts the χ-bond is
  the conditioning on the mixing measure. **Corroborates** (finite-
  length extendibility caveat named).
- **Representation theory:** Peter & Weyl (1927, *Math. Ann.* 92),
  *"every irreducible representation of a compact group… is
  finite-dimensional… Vρ is the direct Hilbert sum of the isotypes."*
  Predicts the discrete parity basis with poly labels exists.
  **Corroborates** (existence, not composition cost).
- **Gauge theory:** Kaluza (1921, *Preuss. Akad. Wiss.*) & Klein (1926,
  *Z. Phys.* 37), *"gauge symmetry is the symmetry of circular compact
  dimensions."* Predicts the χ class is a compact-coordinate charge.
  **Corroborates as analogue** (KK's own predictions failed — read and
  reported, not hidden).
- **Iterative refinement (Cayley–Hamilton):** Cayley (1858, *Phil.
  Trans.* 148) & Frobenius (1878, *J. Reine Angew. Math.* 84),
  *"every square matrix… satisfies its own characteristic equation."*
  Predicts the order ladder satisfies an exact recurrence.
  **Corroborates the recurrence shape; silent on the pat4 split.**
- **No-cloning / erasure:** Wootters & Zurek (1982, *Nature* 299),
  *"it is impossible to create an independent and identical copy of an
  arbitrary unknown quantum state."* Predicts black-box χ copying
  fails; white-box is required. **Corroborates C4.**

No world source conflicts with the figure verdict; two are
scope-limited as stated (B2 composition cost, B4 pat4 split).

---

## TRIANGULATE

- Bond-as-carrier: **triangulated** (Fig 12 :46, :99-100 + Fig 14
  :153-155, low overlap: composition law vs reading law).
- Priced-or-open cost status: **triangulated** (Fig 14 :147-150 cost-open
  + Fig 12 :125-126 two currencies, low overlap).
- Validation-by-ground-only: **triangulated** (Fig 2 :45 + Fig 9 :60).
- Remainder-re-enters law: **single-source** (Fig 13 :30-32), measured
  and broken on ORTH/BLOCK by dial_72/73.
- Local clock: **gap** (no governing figure line).

---

## VERDICT (from the figures)

**T is a bond-changing reading-transform on the bonded arrangement —
same white-box operands, discrete χ-class bond (count × pat4 classes),
count functional preserved by the projection pair — and it is a
priced-or-open construction, not a proof of any verdict.** Its
description price is poly (logarithmic in the bond vocabulary,
`2^k = n` labels on Sylvester); its composition cost is the named open
leaf (R14-1). It must make the discarded remainder shrink at every
order; the dial_72/73 precision counts are its falsifier. If the
falsifier fires, T is banked as a priced non-solution and the shape is
retired.

- Cost if wrong: one named object's proof effort, plus whatever built
  on it retiring — cheap in bits, expensive in actions (Fig 12's two
  currencies, kept apart).
- Undoable: yes — T is a reading, not a recorded atom; refusing it
  removes no term (Fig 5 refusal discipline).
- Reversed by: the S8 exit measurement (T1–T5, exact ground).
- The local clock (S3-3) remains a named gap after this pass.

## Sources

- [De Finetti's theorem](https://en.wikipedia.org/wiki/De_Finetti%27s_theorem)
  (read 2026-12-27; refs: de Finetti, Springer LNE 57 (1974);
  Diaconis & Freedman, *Ann. Probab.* 8 (1980))
- [Kaluza–Klein theory](https://en.wikipedia.org/wiki/Kaluza%E2%80%93Klein_theory)
  (read 2026-12-27; refs: Kaluza 1921; Klein 1926; Appelquist et al.
  1987)
- [Cayley–Hamilton theorem](https://en.wikipedia.org/wiki/Cayley%E2%80%93Hamilton_theorem)
  (read 2026-12-27; refs: Cayley 1858; Frobenius 1878)
- [No-cloning theorem](https://en.wikipedia.org/wiki/No-cloning_theorem)
  (read 2026-12-27; refs: Wootters & Zurek, *Nature* 299 (1982);
  Dieks, *Phys. Lett. A* 92 (1982))
- [Representation theory of finite groups](https://en.wikipedia.org/wiki/Representation_theory_of_finite_groups)
  (read 2026-12-27; refs: Serre 1977; Fulton & Harris 1991)
- Tether figures: `watson/FIGURES_TEXT.md` (opened every time;
  verbatim `Fig N :line` cited above)
