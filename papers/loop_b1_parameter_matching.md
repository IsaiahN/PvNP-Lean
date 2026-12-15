# LOOP - B1: THE EXACT PARAMETER MATCHING OF THE GapLearn -> Gap-MK^tP EDGE

*Mode: grounded (Tether primary, world secondary). Read-only pass: no record
edits, no commits, no builds, no lower bound attempted. One output file, this one.
No P = NP or P != NP claim is made anywhere. Per-object readings are kept apart
and never averaged: K^t vs K, Gap-MK^tP vs MK^tP, worst case vs average case,
the exact problem vs the gap problem, GapLearn's `δ` vs Gap-MK^tP's `δ`, and -
decisively - the three different Hirahara-Nanashima papers that a single "HN26"
label has been covering.*

---

## QUESTION

**B1**, as named in `loop_mktp_gaplearn_bridge.md` (Run 1473), LEGO OWED:

> "The exact parameter matching of the `GapLearn -> Gap-MK^tP` edge that HN's
> proof crosses: which `(σ,ℓ,s,δ)` of GapLearn correspond to which `(δ,τ)` of
> `Gap-MK^tP`. A restatement of an existing proof step, zero compute. **Smallest
> live piece.**"

The bridging room established (not re-derived here): MK^tP and GapLearn are two
referents on one web, not two names for one referent; they are isomers (same MDL
atom, different bond); their agreement at the OWF node is convergence, not a
bridge; and the one-way edge `Gap-MK^tP => agnostic learning` is the only place
their closures differ. B1 is the claim that a proof already crosses that edge, so
the matching is a **restatement** and needs **zero compute**.

The sub-questions, kept separate:

1. In HN26's proof, where exactly is Gap-MK^tP used, and with which parameters?
2. What is the exact map from GapLearn's parameters `[σ, ℓ, s, δ]` to
   Gap-MK^tP's `[δ, τ]`?
3. Is the map a reduction, a subroutine call, or merely a shared regime?
4. What does writing it down buy - does it give B2 (a two-node reduction) for
   free, or only clarity?
5. What is the smallest further piece?

**Two notation warnings, recorded before any reading.**

- **There are two `δ`s.** In the GapLearn/HN26 reduction (`Lemma 6.7`) `δ` is a
  **confidence / failure probability**. In `Gap-MK^tP` (Kabanets-Kolokolova,
  `loop_gap_mktp_alg.md` W1, Def 3.1) `δ` is an **additive length gap in bits**.
  Below I write `δ_Learn` for the first and `δ_K` for the second. They are not
  the same quantity and are never added.
- **"HN26" is not one paper.** In the survey W2 the reference `[78]` is
  Hirahara-Nanashima **FOCS 2021** ("On worst-case learning in relativized
  Heuristica"), `[81]` is Hirahara-Nanashima **STOC 2026** ("Complexity-theoretic
  universal inductive inference"), and W1 is Hirahara-Nanashima **STOC 2026**
  ("A Sharp Characterization of Pessiland"). The parent room's `H6` attributed
  the `Gap-MINKT -> agnostic learning` edge to "HN26" via the survey §5.1.2; the
  survey's `[78]` there is the **2021** paper. Each paper's edge is read
  separately below.

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 - "R, described" / "arity ·
symmetry · scale"; Fig 8 :53 - "Residual first, frame second"):
*the correspondence between the parameter tuple of the agnostic-learning promise
problem and the parameter tuple of the gap decision problem for time-bounded
Kolmogorov complexity, as they meet inside one proof.*

- **arity. Not two places but five.** (i) **GapLearn** as a promise problem over
  `(1^n, 1^s, E)` with `(ε, γ, σ, ℓ)`. (ii) **Gap-MK^tP** as a promise problem
  over `(x, 1^s, 1^t)` with `(δ_K, τ)`. (iii) The **approximator** `K̃` (equivalently
  the time-bounded universal probability `q^t = -log Q^t`). (iv) The **time-bounded
  universal distribution** `Q^t` with advice `z`. (v) The **reduction target** -
  in W1 an inverter for an auxiliary-input one-way function `f_z`, not a
  Gap-MK^tP decider. A statement about any one is not a statement about the
  others (Fig 1 :19 - "The residual is indexed by object slot, not aggregated").
- **symmetry. Ordered / asymmetric.** The edge runs *from* the compression object
  *into* the learner (the learner is specified to use the `K^t`-universal
  next-bit predictor; the compression estimate is used inside the prediction).
  Under an ordered bond, swapping the operands is a different term
  (Fig 12 :72-74). The symmetric-looking `OWF` node is a *different* edge and is
  not this one.
- **scale. Two scales, never averaged.** GapLearn is a promise problem about a
  *distribution* behind a sample oracle, at the average-case scale (HeurBPP).
  Gap-MK^tP is a worst-case promise problem about a single string. The place they
  meet in W1 is the extrapolation lemma, which is a statement about the
  distribution of samples (average over `z'` and over samples), with a
  worst-case time bound `t`.
- **domains by actors / currency / anchor:**

| domain | actors | currency | anchor |
|---|---|---|---|
| GapLearn (W1 Def 1.2) | example oracle `E`, hypothesis `h`, sampler advice `α` | hypothesis length `s`, advice `ℓ`, factor `σ`, gap `(ε,γ)` | the distribution's advice complexity `ℓ` |
| Gap-MK^tP (KK Def 3.1-3.2) | the promise sets, the approximator `K̃` | additive error `δ_K`, time `t` vs `τ(t)` | the sandwich `K^{τ(t)} - δ_K ≤ K̃ ≤ K^t` |
| `K^t` vs `K` (survey Def 2.30) | the randomized decider `A` | additive error `O(log n)` | `K(x) ≤ A(x,1^t) ≤ K^t(x)+O(log n)` |
| the universal distribution `Q^t` (W1 lines 986-995) | the `t`-bit program `Π`, advice `z` | `q^t = -log Q^t`, depth `cd^t = q^t - K` | the universal machine `U` |
| the reduction target (W1 §6.2) | the AIOWF inverter `I`, the oracle machine `h^I` | inversion probability | the auxiliary-input function `f_z` |

- **anchor.** The proved statements (W1's Lemma 3.9, 6.5, 6.7, Prop B.5; W2's
  Def 2.29, 2.30, Thm 5.2), never the agreement of the frames (Fig 2 :31,
  :40-41).
- **Partition or union?** A **union** of overlapping conditions, not a partition:
  "the same parameter", "a reduction", "a subroutine specification", and "a shared
  regime" are different statements. By Fig 9 :54-58 the question is unbundled
  before it is searched: (a) does a parameter of one have a *counterpart* in the
  other? (b) is the edge a *black-box reduction*? (c) is it a *specification* used
  inside one proof? (d) is it only a *shared regime*?
- **Order by dependency.** definitions (W1 Def 1.2, 3.6, 3.11) -> the universal
  distribution and depth (W1 lines 986-995) -> the depth bound (Lemma 3.9,
  Eq (15)) -> the extrapolation lemma (6.5, Claim 6.6) -> the reduction to
  inversion (6.7, Thm 6.8) -> the parameter comparison against Gap-MK^tP
  (W2 Def 2.29-2.30, Thm 5.2). Upstream first.

---

## TETHER

Every line below is quoted verbatim from `watson/FIGURES_TEXT.md` (Fig N :line),
then strain-tested against B1. Quoted before the world was consulted.

### Fig 12 - The Bond (identity, isomer, and the two currencies)

> Fig 12 :66 - "identity"
> Fig 12 :67 - "two names, one referent"
> Fig 12 :69 - "substitute one for the other. Is anything lost? No."

*Strain-test - the decisive one.* The identity bond is defined by its test, not
its name: substitute one operand for the other; if nothing is lost they are one
term. Substitute GapLearn's tuple `(σ,ℓ,s,ε,γ,δ_Learn)` for Gap-MK^tP's
`(δ_K,τ)`: the learning side loses the example oracle, the distribution, the
multiplicative factor `σ`, and the two error parameters `ε,γ`; the K^t side loses
the additive bit gap and the time blow-up. Something is lost, in both directions.
So the parameter matching is **not an identity** - there is no bijection between
the tuples.

> Fig 12 :94 - "The arrangement is the substance."
> Fig 12 :95 - "Two entries with an identical ingredient set are not variants of one thing. They are different things whose notation cannot tell them apart, and the difference is carried entirely by the bond."
> Fig 12 :96 - "... the difference is carried entirely by the bond. Two entries can share every ingredient and be inverses of one another."

*Strain-test.* The shared "ingredient" is the additive slack between a fast upper bound and a slow lower bound. But the *bond* differs: GapLearn's slack is a **multiplicative factor on hypothesis length** (`σ·s` vs `s`) plus an **agreement gap** (`1-ε` vs `1/2+γ/2`); Gap-MK^tP's slack is an **additive number of bits** (`s+δ_K`) and a **time blow-up** `τ(t)`. Same ingredient word ("gap"), different bond. This is the core of the answer: `σ` is not `δ_K`.

> Fig 12 :117 - "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour."

*Strain-test.* The two `δ`s are an isomer pair in the strict sense: identical glyph, identical "ingredient set" (a small parameter), different referent (`δ_Learn` = failure probability; `δ_K` = bit gap), and the difference is invisible in the notation `(…,δ,…)` and decisive in what the statement means. Recorded as a real object, not a typo.

> Fig 12 :125 - "A composition costs in two currencies, and they do not add."
> Fig 12 :126 - "Bits price the description. Actions price finding out whether it holds."

*Strain-test.* This governs the map directly. `δ_K` is priced in **bits**
(a description-length gap); `τ` is priced in **actions** (a time blow-up). The
matching must carry them in separate columns and must never form a single "cost".
`t = t_m(z) = M_m(|z|)·τ(|z|)` is the place where the two currencies meet in W1,
and it is a product, not a sum - the time bound is the action budget, the sample
count is the bit-side budget.

> Fig 12 :72 - "Under a symmetric bond, k operands have k! spellings and one term, so a code that charges for the sequence overcharges by log₂(k!) while"
> Fig 12 :73 - "the bond term undercharges. Both wrong, in opposite directions, and only one is usually noticed. Under an ordered bond, different orders"
> Fig 12 :74 - "are different terms, and charging for the sequence is correct."

*Strain-test.* The `GapLearn -> Gap-MK^tP` edge is **ordered**: the learner consumes the compression estimate, not conversely. So the parameter tuple must be written in order, and the reverse matching (`Gap-MK^tP -> GapLearn`) is a different term - which is exactly why the survey states two different theorems for two directions ([78]'s refutation-to-Gap-MINKT and [81]'s GapK^t-vs-K-to-extrapolation).

### Fig 14 - The Six Readings (one web, two instruments)

> Fig 14 :4 - "A reading is a use, not a term: the six are the only members, and no reading is a seventh."
> Fig 14 :6 - "Every term reads the web as itself."
> Fig 14 :7 - "Each reading is complete for one question and blind to what the other readings hold"

*Strain-test.* The parameter matching is a **reading**, not a term: the same web (description lengths over programs) read as "hypothesis length + advice" on the learning side and as "additive bit gap + time blow-up" on the compression side. Each reading is complete for its own question and blind to the other's - the learning tuple does not see `τ`, and the `K^t` tuple does not see `σ`. That blindness is the source of the mismatch recorded below (G1).

> Fig 14 :53 - "The definitions' cross-references are the reading's vocabulary,"

*Strain-test.* The map is exactly the cross-reference table between the two definitions: `s`, `ℓ`, `ε`, `γ`, `σ` on one side; `s`, `δ_K`, `t`, `τ` on the other. The shared symbol `s` is the one genuine cross-reference - and even it plays different roles (hypothesis length vs complexity threshold).

> Fig 14 :57 - "Every reading composes the web with the reading term, and every composition is lossy."
> Fig 14 :58 - "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)."
> Fig 14 :61 - "The path and the tree are the same web under two instruments. The difference lives in the reading, not in the nodes."
> Fig 14 :87 - "The difference lives in the reading, not in the nodes: the two projections are the same web, and the complementarity is the instruments' independence."

*Strain-test.* Even the exact matching, if written perfectly, would be **lossy**: it is a projection of the web, not the web. `σ` is precisely the coordinate that the projection drops (G1). The lineage must be kept: the GapLearn parameter came from the learning instrument, the `δ_K, τ` from the compression instrument, and a matched table must say which instrument produced each column.

### Fig 9 - Leave, Arrive, Search (the verdict vs the filter)

> Fig 9 :21 - "R, described"
> Fig 9 :22 - "arity · symmetry · scale"
> Fig 9 :26 - "R's own predicates name the habitat that holds φ*"
> Fig 9 :27 - "describe it before you go looking, or"
> Fig 9 :28 - "any frame you pick will seem to fit"

*Strain-test.* The residual's predicates (an additive-bit gap, a time blow-up, a multiplicative hypothesis factor, an advice length, two error parameters) were fixed above before the sources were opened, so a frame that "seems to fit" (a casual `σ ↔ 2^{δ_K}`) can be rejected rather than adopted.

> Fig 9 :44 - "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
> Fig 9 :60 - "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

*Strain-test.* The parameter table is a **filter** (it prices the budget of the comparison); it is not a verdict that the two problems reduce to each other. The verdict - "is this a reduction?" - needs a witness (a stated reduction), not the agreement of the parameters.

---

## WORLD

Secondary. Sources opened are named with author, venue, year, and section. Anything not opened is named and attributed nothing beyond what a read source reports.

### W1 - Hirahara & Nanashima, "A Sharp Characterization of Pessiland", STOC 2026 (ECCC TR26-052 rev.1), local text `banks/tr26052_fetched/TR26-052_rev1_FETCHED_2026-12-11.txt`

Opened (the fetched rev.1 text) and read: Definition 1.2, 3.6, 3.11; Lemma 3.9, 3.10; Lemma 5.1; Theorem 6.1, Lemma 6.3, 6.5, Claim 6.6, Lemma 6.7, Theorem 6.8; Theorem 1.5, 1.9, 1.12, Cor 1.6; Appendix B Prop B.5. Line numbers are the local text's.

**(a) The learning object.**

> Definition 1.2 (GapLearn), lines 152-169: "For σ,ℓ ∈ N and ε,γ ∈ [0,1], the problem Gap^{ε,γ}_{σ}Learn[ℓ] is defined as follows. Given parameters 1^n and 1^s and access to an example oracle E, where the oracle E returns random and independent samples drawn from a distribution over {0,1}^n × {0,1} that is promised to be samplable with advice complexity ℓ, distinguish the following two cases: (Yes Cases) There exists a linear-time program h of length s such that Pr_{(x,b)~E}[h(x) = b] ≥ 1−ε. (No Cases) For all programs h of length at most σ·s, Pr_{(x,b)~E}[h(x) = b] ≤ 1/2 + γ/2."

> Definition 3.11 (Advice complexity of sampling), lines 1034-1041: "A distribution D over {0,1}^n is said to be samplable with advice complexity ℓ if there exists a function α: {0,1}^{22n} -> {0,1}^{≤ℓ} such that U(α(r);r,n) halts for every r, outputs an element of {0,1}^n ∪ {⊥}, and Pr_{r~{0,1}^{22n}}[U(α(r);r,n) = ⊥] ≤ 1/4. Moreover, conditioned on U(α(r);r,n) ≠ ⊥, its output distribution is required to have statistical distance at most 2^{-2n} from D."

**(b) The compression object.**

> Definition 3.6 (Kolmogorov complexity), lines 937-942: "For every t ∈ N and every x,z ∈ {0,1}^*, we define the t-time-bounded Kolmogorov complexity of x given z as Kt(x|z) = min_{Π∈{0,1}^*} {|Π| : U^t(Π;z) = x}. We also define the (time-unbounded) Kolmogorov complexity of x given z as K(x|z) = lim_{t→∞} Kt(x|z)."

> Lines 986-995 (the universal probability and computational depth): "For every t ∈ N and every string y, we define the distribution Qt as a distribution of Ut(Π,y) for Π ~ {0,1}^t. ... q^t(x|y) = −log Pr_{Π~{0,1}^t}[Ut(Π,y) = x]. For every t ∈ N and x ∈ {0,1}^*, the t-time-bounded computational depth cd^t(x|y) of x given y is defined as cd^t(x|y) := q^t(x|y) − K(x|y)."

**(c) The depth bounds - this is the `K^t`-approximation edge.**

> Lemma 3.9 ([cf. HN23]), lines 999-1004: "For every samplable distribution D = {D_z}_{z∈{0,1}^*}, for any large enough polynomial τ, it holds that for every z ∈ {0,1}^*, every i ∈ N, and every t ≥ τ(|z|), Pr_{x~D_z[i]}[cd^t(x|z) ≤ 2log t] ≥ 1 − 1/t."

> Lemma 3.10 / Eq. (15), lines 2083 and 1013: "E_{(X,B)~D^{⊗m}(z,z')}[cd^t(XB|z)] ≤ 2log t + 1/θ_z ≤ C_dep log|z|."

*Reads.* `cd^t = q^t − K` is **literally the additive gap between the approximator `q^t` and the time-unbounded complexity `K`**, on samples from a samplable distribution, bounded by `2 log t` with high probability and by `C_dep log|z|` in expectation. That is the whole `GapK^t-vs-K` content used: the "gap" half of Gap-MK^tP is `cd^t`, in bits. The lower half of the sandwich is proved here; the upper half (`q^t ≤ K^t + O(log n)`, which is what makes it an *approximation of `K^t`* rather than of `K`) is **not** what Lemma 3.9 states, and I did not find it stated in what I read.

**(d) Where the time parameter comes from.**

> Lemma 6.5, lines 2038-2044: "there is a polynomial-time computable polynomially bounded time bound t = t_m(z) such that, if η(z) ≤ η_0 for every long enough z ∈ Z, then for every long enough z ∈ Z, Pr_{z'} [ m(z,z') < c·(s(z,z')+log|z|) or Pr_{(x1,b1),...,(xm,bm),i,Next1} [ Next_1(xb_{<i}; Q^t_{|z}) = b_i ] ≥ 1−ε ] ≥ 1−o_{|z|}(1)."

> Line 2061: "t_m(z) := M_m(|z|)·τ(|z|)."

> Claim 6.6, lines 2113-2116: "For each z' and each (x,b) ~ (X,B), Pr[(Q^t|z)_{[mn+m]} = xb | (Q^t|z)_{[mn]} = x] ≥ 2^{−c_0(s + cd^t(x,b|z) + γ_{x,b}^{0.75}m + log|z|)}, where γ_{x,b} = |{i ∈ [m] : h(x_i) ≠ b_i}|/m for the size-s program h in the statement."

> Claim 6.6 proof, line 2196: "Pr[Q^{2t}_{|z} = xb] ≤ Pr[Q^t_{|z} = xb]·2^{cd^t(x,b|z)}."

*Reads.* The time bound is `t = M_m(|z|)·τ(|z|) = m·poly(|z|)` (sample count times a polynomial). The only time blow-up used is `Q^t -> Q^{2t}`, i.e. **`τ(t) = 2t`** at this step. The exponent carries `s + cd^t + γ^{0.75}m + log|z|`, and the sample-size constant is `c = C_1 c_0^2 ε^{-2}` (line 2049). The `γ^{0.75}m` term is the description of the error vector of Hamming weight `γm` (Fact 3.8, lines 982-985).

**(e) The GapLearn parameter map from DMMSA (the exact tuple on the learning side).**

> Lemma 5.1, lines 1630-1633, 1637, 1641: "There exists a universal constant c_U ≥ 0 such that the following holds. Let ℓ ∈ N, σ ≥ 1, ε ∈ [0,1], and γ ∈ (0,1]. The problem Gap^{ε,γ}_{σ} S_ℓ-DMMSA is reducible to Gap^{ε,5γ}_{0.49σ}Learn[ℓ+2⌈log(ℓ+1)⌉+c_U] ... s' := ⌈2sλ⌉ ... {E_{z,z'}} is samplable with advice complexity at most ℓ+2⌈log(ℓ+1)⌉+c_U."

**(f) The reduction chain and its target.**

> Theorem 6.1, lines 1959-1961: "For every constant γ ∈ [0,1/5), there exists C > 0 such that for every ε(ℓ) = o(1) and every sufficiently large ℓ ∈ N, Gap^{ε(ℓ),γ}_{C·ℓ} S_ℓ-DMMSA is in coAM."

> Lemma 6.3, lines 2010-2013: "... Gap^{ε(ℓ),γ}_{C·ℓ} S_ℓ-DMMSA is reducible to inverting an auxiliary-input function f = {f_z} via a description-restricted context-sensitive FAIN reduction."

> Theorem 6.8 ([IL90; HN23]), lines 2236-2247: "For every samplable distribution D = {D_z}, ... there exist a polynomial-time randomized nonadaptive oracle machine UE and an auxiliary-input function {f_z} such that for every long enough z ∈ Z and every oracle I that inverts f_z, Pr_{x~D_z}[ ∀i ∈ [|x|] Δ_tv( UE^I(z,x_{[i-1]}), Next_1(x_{[i-1]}; Q^t(z)_{|z}) ) ≤ 1/|z|^c ] ≥ 1 − 1/|z|^c."

*Reads.* The efficiency of the extrapolation does **not** come from a `Gap-MK^tP` algorithm. `Q^t` is an exponential-time object; the polynomial-time sampler of `Next_1` comes from `UE` given an **inverter for `f_z`** (Theorem 6.8). So in W1 the `K^t` object is used as an intermediate **specification**, and it is the AIOWF inversion - not a Gap-MK^tP decider - that makes it efficient.

**(g) The time-unbounded coding theorem.**

> Proposition B.5, lines 3750-3756: "Let D = {D_n} be a family of distributions such that Support(D_n) ⊆ {0,1}^n, and let ℓ: N -> N satisfy ℓ(n) ≥ 1 and ℓ(n) = o(n). The following are equivalent. 1. D is samplable with advice complexity O(ℓ(n)) for all sufficiently large n. 2. Δ_∞(D_n ∥ m_n) = O(ℓ(n)) for all sufficiently large n. 3. D_n has a coding property with error O(ℓ(n)) for all sufficiently large n."

with (Def B.2, lines 3725-3728) "K(x|n) ≤ −log D(x) + A".

*Reads.* For the **time-unbounded** `K`, the advice `ℓ` is *exactly* an additive gap: `ℓ` ⟺ `−log m_n(x) ≤ −log D_n(x) + O(ℓ)` ⟺ `K(x|n) ≤ −log D_n(x) + O(ℓ)`. This is the clean `ℓ ↔ δ` correspondence - but for `K`, not for `K^t`. The `K^t` version is the depth bound (c), where the same `ℓ` shows up as `log|z|` inside the `cd^t` budget.

**(h) The headline theorems.**

> Theorem 1.5, lines 203-213: "There exists a constant C such that for all functions ε(ℓ),γ(ℓ) = o(1), the following are equivalent for all sufficiently large ℓ: • There exists an infinitely-often one-way function. • (Gap^{ε(ℓ),γ(ℓ)}_{σ(ℓ)}Learn[ℓ],D) ∉ HeurBPP for σ(ℓ) := C·ℓ and for some polynomial-time samplable distribution D. • (Gap^{ε(ℓ),γ(ℓ)}_{σ(n)}Learn[ℓ],D) ∉ HeurBPP for some σ(n) satisfying C·ℓ ≤ σ(n) ≤ n^{O(1)} and for some polynomial-time samplable distribution D."

> Theorem 1.12, lines 403-406: "Let γ, C, ℓ, and ε be as in Theorem 1.5. Suppose there is a randomized polynomial-time parametric-honest nonadaptive reduction from a paddable language L to Gap^{ε,γ}_{σ}Learn[ℓ] for σ(ℓ) := C·ℓ. Then L ∈ coAM."

### W2 - Goldberg, Nanashima & Oliveira, "Learning, Compression, and Meta-Complexity", arXiv:2610.16535v1 (12 Oct 2026), survey

Opened (HTML full text `arxiv.org/html/2610.16535v1`) and read: §2.4.4, §4.3, §5.1.2, §5.2.2, and the reference entries `[78]`, `[81]`, `[85]`.

> Definition 2.29 (MINKT): "(x,1^s,1^t) is a yes-instance of MINKT if and only if K^t(x) ≤ s."

> Footnote 6 (the gap version), lines 1299-1301: "A bit more formally, in this promise problem we are interested in distinguishing K^t(x) ≤ s from K^{poly(t)}(x) ≥ s + O(log n). We say that 'Gap-MINKT ∈ P' if there is a polynomial-time algorithm that solves this problem on every input."

> Definition 2.30 (GapK^t-vs-K): "We say that GapK^t-vs-K ∈ pr-BPP if there is a randomized polynomial-time algorithm A such that for every input x ∈ {0,1}^* of length n and every time bound t ∈ N, Pr_A[ K(x) ≤ A(x,1^t) ≤ K^t(x) + O(log n) ] ≥ 2/3."

> §4.3 (Figure 5): "The left side of the diagram starts from the average-case easiness of NP promised by Heuristica and passes to meta-complexity via 'Gap-MINKT ∈ P', i.e., the worst-case easiness of estimating time-bounded Kolmogorov complexity." ... "the right side records that the weakest of these paradises is already tied to the nonexistence of one-way functions and to average-case algorithms for estimating time-bounded Kolmogorov complexity."

> §5.1.2, on `[78]`: "The key contribution of [78] consists in reducing correlative RRHS Refutation to Gap-MINKT. The intuition is that samples drawn according to the 'random' case are of high complexity with high probability, whereas the K^t complexity of samples from the 'correlative' case can be bounded."

> §5.1.2, same paragraph: "Hirahara and Nanashima [78] build on [118] to prove that efficient agnostic learning of P/poly over distributions in PSAMP/poly is possible under the assumption that DistNP ⊆ AvgP."

> §5.2.2, Theorem 5.2 ([81, Theorem 2.1]): "If GapK^t-vs-K ∈ pr-BPP, then (m,n,s,t,ε,δ)-extrapolation can be solved in randomized time poly(n,m,s,t,1/ε,1/δ) for m ≥ Õ(n^2·s·ε^{-6}·δ^{-5})."

> §5.2.2, Definition 5.3 (Time-Bounded Universal Distribution with Advice): "Fix t ∈ N and an advice string z ∈ {0,1}^*. The t-time-bounded universal distribution Q_{t,z} is the distribution induced by the random variable U^r(w,z,1^t), where w ~ U_t is chosen uniformly from {0,1}^t." ... "q^t(y|z) := −log Q_{t,z}(y)."

> §5.2.2, on `[78]`: "In the case of [78], a coding theorem holds for K^t under the stronger assumption of average-case easiness of NP."

> References: "[78] S. Hirahara and M. Nanashima (2021). On worst-case learning in relativized Heuristica. In FOCS, pp. 751-758." ; "[81] S. Hirahara and M. Nanashima (2026). Complexity-theoretic universal inductive inference. In STOC." ; "[85] S. Hirahara (2021). Average-case hardness of NP from exponential worst-case hardness assumptions. In STOC, pp. 292-302."

*Reads.* (i) The survey's formal `Gap-MINKT` is the additive-gap promise problem with `δ_K = O(log n)` and `τ(t) = poly(t)` - exactly the `(δ, τ)` tuple B1 asks about. (ii) The survey's `GapK^t-vs-K` is the sandwich formulation with `K̃ = A`, `δ_K = O(log n)`, lower bound `K`. (iii) The survey attributes the `Gap-MINKT -> agnostic learning` edge to `[78]` = HN **2021**, and the `GapK^t-vs-K -> extrapolation` theorem to `[81]` = HN **2026 (STOC, Complexity-theoretic universal inductive inference)** - *not* to W1 (Pessiland). (iv) The survey states the `Gap-MK^tP -> learning` direction as a genuine randomized reduction (Thm 5.2).

### W3 - Liu & Pass, "On One-way Functions and Kolmogorov Complexity", arXiv:2009.11514, FOCS 2020

Opened (arXiv abstract) and read:

> Abstract: "For every polynomial t(n) ≥ (1+ε)n, ε>0, the following are equivalent: - One-way functions exists ...; - t-time bounded Kolmogorov Complexity, K^t, is mildly hard-on-average (i.e., there exists a polynomial p(n)>0 such that no PPT algorithm can compute K^t, for more than a 1−1/p(n) fraction of n-bit strings)."

*Reads.* The average-case `K^t` hardness and OWF existence are equivalent. This is the symmetric `OWF` node, not the ordered `Gap-MK^tP -> learning` edge; it is quoted only to keep the two edges apart.

### W4 - named and NOT opened

- Hirahara & Nanashima, "Complexity-theoretic universal inductive inference", STOC 2026, ECCC 2025/092 - only the abstract was read, as it appeared in a search result: "We construct a polynomial-time universal inductive inference algorithm that extrapolates a sequence of symbols generated by any unknown t-time randomized Turing machine in time polynomial in t, assuming that time-bounded Kolmogorov complexity can be computed in average polynomial time." The full text was not opened.
- Hirahara & Nanashima, "On worst-case learning in relativized Heuristica", FOCS 2021 - **not opened**; cited only as the survey W2 reports it.
- Kabanets & Kolokolova, "Chain Rules for Time-Bounded Kolmogorov Complexity", STOC 2026 - the `Gap-MK^tP` definition is cited through `loop_gap_mktp_alg.md`, which read it in full.
- Razborov-Rudich (natural proofs), Ilango-Loff-Oliveira, Carmosino et al. - named only, as the bridge room reports them.

### What the world says, sub-question by sub-question

**(1) Where is Gap-MK^tP used, with which parameters?**
In W1 it is **not** used as a black box. What is used is the approximator `q^t = −log Q^t` and its additive gap `cd^t = q^t − K` to the time-unbounded complexity, at `t = t_m(z) = M_m(|z|)·τ(|z|)`, with `cd^t ≤ 2 log t` w.h.p. (Lemma 3.9) and `E[cd^t] ≤ C_dep log|z|` (Eq 15), and with the time blow-up `2t` at Claim 6.6. In the survey W2 the formal object is `Gap-MINKT`: distinguish `K^t(x) ≤ s` from `K^{poly(t)}(x) ≥ s + O(log n)` (footnote 6), equivalently `GapK^t-vs-K ∈ pr-BPP` with `K(x) ≤ A(x,1^t) ≤ K^t(x)+O(log n)`. So `δ_K = O(log n) = O(log t)` and `τ(t) = poly(t)` (the `2t` of the proof is a concrete instance).

**(2) The exact map.**
Read directly from W1:
- `s` (hypothesis length) -> the `K^t` threshold `s`; and the sample complexity `m ≥ c·(s + log|z|)` (Lemma 6.5).
- `ε` (yes error) -> the sample-size constant `c = C_1 c_0^2 ε^{-2}` and the KL budget `2ε^2` (lines 2049, 2143).
- `γ` (no-case correlation gap) -> the `γ_{x,b}^{0.75}·m` term in the `q^t` exponent (Claim 6.6; Fact 3.8).
- `ℓ` (advice) -> `log|z|` in the exponent, and (for time-unbounded `K`) the coding error `O(ℓ)` (Prop B.5).
- `δ_Learn` (confidence) -> the `1−δ` of Lemma 6.7; **no** relation to `δ_K`.
- `σ` -> **no counterpart** (see G1).
- `δ_K` = `cd^t` = `q^t − K ≤ 2 log t` w.h.p.; `E[cd^t] ≤ C_dep log|z|`.
- `τ(t)` = `2t` at Claim 6.6; `poly(t)` in the survey's Def 2.29.
This is a **partial** map: five entries matched, one (`σ`) unmatched, and one (`δ`) only a name-collision.

**(3) Reduction, subroutine call, or shared regime?**
A **subroutine specification inside a reduction**, not a black-box two-node reduction and not merely a shared regime. The learner is specified to output `Next_1(·; Q^t)` (the `K^t`-universal predictor); the exact inequality `cd^t ≤ 2 log t` is *consumed* (so not a shared regime); but the polynomial-time realization is by inverting an AIOWF (Thm 6.8), not by calling a Gap-MK^tP decider. The survey W2's Thm 5.2 is the closest to a genuine two-node algorithmic reduction (`GapK^t-vs-K ∈ pr-BPP -> extrapolation`), and it is a different paper (`[81]`) and randomized.

**(4) What writing it down buys.**
Clarity and a sharp negative: it shows the exact edge is `GapLearn -> (specifies Q^t, gap cd^t = O(log t), τ = 2t) -> AIOWF inversion`, and that `σ` is not carried across. It does **not** give B2 (a reduction between the exact GapLearn and the exact MK^tP) for free. What it does give is the precise missing hypothesis: a poly-time `K̃` with the full sandwich `K ≤ K̃ ≤ K^t + O(log)`, which is `GapK^t-vs-K ∈ pr-BPP` (survey Def 2.30), and for which the survey already records the `pr-BPP` -> extrapolation reduction (Thm 5.2). Whether deterministic `Gap-MINKT ∈ P` suffices is a derandomization, not read.

**(5) Smallest further piece.**
Pin the upper half of the sandwich in W1, `q^t ≤ K^t + O(log t)` (or show the edge needs only the lower half `cd^t = q^t − K`), which is a reading of the existing proof with zero compute. After that: the derandomization `pr-BPP -> P` (or `HeurP`) of `GapK^t-vs-K`, and the `σ` conversion (G1).

---

## TRIANGULATE

**Figures' verdict (first).** The Tether's shape for B1: the parameter matching is a **reading**, not an identity (Fig 14 :4-7, :57-61); the two tuples share an ingredient word ("gap") but not a bond, and are **isomers**, not variants (Fig 12 :94-96, :117); the edge is **ordered**, so the order of the tuple matters and the reverse is a different term (Fig 12 :72-74); and the matching costs in **two currencies that do not add** - bits for `δ_K`, actions for `τ` (Fig 12 :125-126). A parameter table is a **filter**, not a verdict (Fig 9 :60).

**World: corroborates the shape, and narrows the GAP.**

| figure claim | world source | match |
|---|---|---|
| not identity; a reading, lossy | W1 Lemma 6.5 vs W2 Def 2.30: the learning tuple and the `(δ_K,τ)` tuple do not correspond 1-1; `σ` is dropped | corroborates |
| isomer: same glyph, different referent | `δ_Learn` (W1 Lemma 6.7, confidence) vs `δ_K` (W2 Def 2.29/2.30, bit gap) | corroborates |
| ordered bond; reverse is a different term | W2 §5.1.2 ([78]: refutation -> Gap-MINKT) vs §5.2.2 ([81]: GapK^t-vs-K -> extrapolation) - two theorems, two directions | corroborates |
| two currencies do not add | W1 line 2061 `t = M_m(|z|)·τ(|z|)`: a product of a bit-side count and an action-side time bound; Claim 6.6 `τ = 2t` | corroborates |
| filter, not verdict | W2 Thm 5.2 is a reduction *statement*, not the exact GapLearn-MK^tP edge; the exact equivalence is not read | corroborates (the GAP narrows, does not close) |

**What the world adds that the figures do not:** the exact definitions (W1 Def 1.2, 3.6, 3.11; W2 Def 2.29, 2.30), the depth bounds (W1 Lemma 3.9, Eq 15), the time parameter (W1 line 2061), the GapLearn tuple from DMMSA (W1 Lemma 5.1), the `pr-BPP -> extrapolation` reduction (W2 Thm 5.2), and the paper-identity correction (`[78]` = HN 2021, `[81]` = HN 2026b, W1 = HN 2026a Pessiland).

**Silent.** No figure names GapLearn, MK^tP, K^t, `σ`, `δ`, `τ`, or `Q^t`. The Tether decides the *shape* of the correspondence (a lossy reading, an isomer, an ordered bond, two currencies), never the mathematics.

**Conflicts / strains (a conflict re-censuses).**

1. *The parent room's `H6` ("HN reduces correlative RRHS refutation to Gap-MINKT ... W3 §5.1.2; W1 §6.1") vs the survey's actual reference.* The survey's §5.1.2 sentence is about `[78]` = HN **FOCS 2021**. W1 §6.1 is a different proof (the `Q^t`/`cd^t` extrapolation). Re-census: the attribution joined two papers under one label. Per-object: `[78]`'s edge is `RRHS refutation -> Gap-MINKT`; W1's edge is `GapLearn -> Q^t specification -> AIOWF inversion`; `[81]`'s edge is `GapK^t-vs-K -> extrapolation`. The GAP is real and is now stated per paper.
2. *The two `δ`s.* Re-census: same glyph, different referent (Fig 12 :117). Not a contradiction; a notation collision. Keep `δ_Learn` and `δ_K` apart.
3. *`σ = O(ℓ)` (W1 Thm 1.5) vs `δ_K = O(log t)` (W2 Def 2.29).* Re-census: these are different currencies. If one tried to force `σs` against `s + δ_K`, one would need `δ_K ≈ (σ−1)s = Ω(ℓ·s)` bits, which is far above the `O(log t)` the coding theorem supplies. So the `σ` regime of the learning theorem is **not** reached by the `K^t` edge - a quantitative mismatch, not a contradiction.
4. *`K` vs `K^t`.* W1's depth is `q^t − K` (time-unbounded `K` in the subtractand) while `Q^t` is time-bounded. Re-census: the measure is mixed at this step; the survey's `GapK^t-vs-K` names exactly that mixture. Recorded, not resolved.

No surviving conflict with the figures' shape.

---

## THE LEGO LIST

Smallest pieces, each separately tagged. No averaging.

### HELD

- **H1.** GapLearn (W1 Def 1.2): `(1^n,1^s,E)`, advice `ℓ`, Yes `∃h, |h|=s, Pr[h=b] ≥ 1−ε`, No `∀h, |h| ≤ σs, Pr[h=b] ≤ 1/2+γ/2`.
- **H2.** `K^t(x|z) = min{|Π| : U^t(Π;z) = x}` (W1 Def 3.6); `Q^t`, `q^t = −log Q^t`, `cd^t = q^t − K` (W1 lines 986-995).
- **H3.** Sampling advice `ℓ` for time-unbounded `K` is an additive coding gap: `ℓ` ⟺ `Δ_∞(D∥m_n)=O(ℓ)` ⟺ `K(x|n) ≤ −log D(x)+O(ℓ)` (W1 Prop B.5, Def B.2).
- **H4.** For samples from a samplable `D`: `cd^t ≤ 2log t` w.h.p. (W1 Lemma 3.9) and `E[cd^t] ≤ C_dep log|z|` (W1 Eq 15).
- **H5.** `t = t_m(z) := M_m(|z|)·τ(|z|)` (W1 line 2061); the Claim 6.6 comparison is `Q^{2t}` vs `Q^t`, i.e. `τ = 2t` (W1 line 2196).
- **H6.** Claim 6.6 exponent: `c_0(s + cd^t(x,b|z) + γ^{0.75}m + log|z|)`; sample constant `c = C_1 c_0^2 ε^{-2}` (W1 lines 2115, 2049).
- **H7.** GapLearn tuple from DMMSA: `Gap^{ε,γ}_σ S_ℓ-DMMSA -> Gap^{ε,5γ}_{0.49σ}Learn[ℓ+2⌈log(ℓ+1)⌉+c_U]`, `s' = ⌈2sλ⌉` (W1 Lemma 5.1).
- **H8.** `Gap^{ε(ℓ),γ}_{C·ℓ} S_ℓ-DMMSA ∈ coAM` (W1 Thm 6.1), via a description-restricted context-sensitive FAIN reduction to inverting an AIOWF (W1 Lemma 6.3, Thm 6.8).
- **H9.** Formal Gap-MINKT: distinguish `K^t(x) ≤ s` from `K^{poly(t)}(x) ≥ s+O(log n)` (W2 footnote 6); `GapK^t-vs-K ∈ pr-BPP`: `K(x) ≤ A(x,1^t) ≤ K^t(x)+O(log n)` w.p. 2/3 (W2 Def 2.30).
- **H10.** `GapK^t-vs-K ∈ pr-BPP` -> extrapolation in randomized poly time, `m ≥ Õ(n^2 s ε^{-6} δ^{-5})` (W2 Thm 5.2, citing `[81, Theorem 2.1]`).
- **H11.** Paper identities: `[78]` = HN FOCS 2021; `[81]` = HN STOC 2026 "Complexity-theoretic universal inductive inference" (ECCC 2025/092); W1 = HN STOC 2026 "A Sharp Characterization of Pessiland" (W2 references; W4 abstract).
- **H12.** Liu-Pass: `OWF` ⟺ `K^t` mildly hard-on-average (W3 abstract) - the symmetric node, kept apart.

### OWED (named)

- **O1.** The upper half of the sandwich in W1: a stated `q^t(y|z) ≤ K^t(y|z) + O(log)` (or a proof that the edge needs only the lower half `cd^t = q^t − K`). A reading, zero compute.
- **O2.** The `σ` conversion: what, if anything, `σ = O(ℓ)` corresponds to on the `K^t` side. No source read gives one; the natural multiplicative-vs-additive conversion is not an identity (G1).
- **O3.** `Gap-MINKT ∈ P` (deterministic) -> extrapolation, i.e., derandomizing W2 Thm 5.2 from `pr-BPP` to `P` (or `HeurP`).
- **O4.** The exact constant in `Gap-MINKT`'s `O(log n)` as used by `[78]`/`[81]` (not opened; only the survey's statement read).
- **O5.** Whether the exact GapLearn (agnostic, advice `ℓ`, hypothesis program) reduces to `Gap-MINKT` at matched parameters - the survey's `[78]` is the closest statement and is a different (2021) paper with `DistNP ⊆ AvgP` as the hypothesis.

### UNREACHABLE (named reading)

- **U1.** A two-node reduction `GapLearn ≤_p MK^tP` obtained *from the parameter matching alone*. The matching is a specification; the efficiency in W1 comes from the AIOWF inverter, not from the `K^t` object. Under Fig 9 :60 (a filter is not a verdict) and Fig 12 :72-74 (an ordered bond's reverse is a different term), the matching cannot by itself yield the reduction.
- **U2.** Any lower bound against any circuit class - route ceiling, never attempted. Nothing here proves or disproves one.
- **U3.** Treating `δ_Learn` and `δ_K` as one parameter. Under Fig 12 :117 they are isomers; identifying them would be the flat-formula error.

### GAP

- **G1.** `σ` has no `Gap-MK^tP` counterpart. On the learning side `σ` is a multiplicative factor on hypothesis length; on the compression side `δ_K` is additive in bits. Forcing `σs ↔ s+δ_K` needs `δ_K ≈ (σ−1)s`, which at `σ = O(ℓ)` is `Ω(ℓ·s)` bits, far above the `O(log t)` the coding theorem gives. (Confirmed quantitatively from W1 Lemma 6.5 + W2 footnote 6.)
- **G2.** The two `δ`s are different referents: `δ_Learn` is a failure probability (W1 Lemma 6.7), `δ_K` is a length gap (KK Def 3.1; W2 footnote 6).
- **G3.** The "HN26" label covers at least three papers with three different edges (H11); the parent room's attribution of the Gap-MINKT edge to "HN26" via the survey is the 2021 paper's edge.
- **G4.** Measure mixture: W1's `cd^t` subtracts time-unbounded `K` while `Q^t` is time-bounded; the survey's `GapK^t-vs-K` names the mixture but no source read pins the exact measure at every step of W1.
- **G5.** No source read states a reduction between the *exact* GapLearn of HN26 and *exact* MK^tP. The connection is the `Q^t` specification plus the survey's `pr-BPP` extrapolation theorem for a different problem (`GapK^t-vs-K`).

---

## VERDICT

**The edge is a specification, not a black-box reduction. The exact map is partial: five entries match, `σ` does not, and the two `δ`s are isomers.**

1. **Where Gap-MK^tP is used, with which parameters.** In W1 it is not called as a decider. The `K^t`-universal predictor `Next_1(·; Q^t)` is used inside the extrapolation step (`Lemma 6.5`, `Claim 6.6`), with `t = M_m(|z|)·τ(|z|)`, additive depth gap `cd^t = q^t − K ≤ 2 log t` w.h.p. (Lemma 3.9) and `E[cd^t] ≤ C_dep log|z|` (Eq 15), and time blow-up `τ(t) = 2t` (Claim 6.6). In the survey's formal language this is `Gap-MINKT` with `δ_K = O(log n)` and `τ(t) = poly(t)` (`Def 2.29`, footnote 6), equivalently `GapK^t-vs-K ∈ pr-BPP` (`Def 2.30`).
2. **The exact map.** `s -> s` (threshold and sample size `m ≥ c(s+log|z|)`); `ε -> c = C_1 c_0^2 ε^{-2}` and KL `2ε^2`; `γ -> γ^{0.75}m`; `ℓ -> log|z|` (and `O(ℓ)` for time-unbounded `K`, Prop B.5); `δ_Learn -> 1−δ` confidence only; `σ -> nothing`; `δ_K = cd^t = O(log t)`; `τ = 2t` (or `poly(t)`); `t = m·poly(|z|)`. Bits (`δ_K`) and actions (`τ`) stay in separate columns.
3. **Reduction, subroutine, or regime.** A **subroutine specification inside a reduction** (ordered: learning consumes compression). It is more than a shared regime (the exact inequality is consumed) and less than a two-node reduction (no Gap-MK^tP decider is called; the poly-time step is AIOWF inversion, Thm 6.8). The genuine `Gap-MK^tP -> learning` reduction exists in the literature only for the survey's `GapK^t-vs-K` and only in `pr-BPP` (`[81]`, W2 Thm 5.2).
4. **What it buys.** Clarity and a sharp negative: it locates the one unmatched parameter (`σ`) and the one mixed measure (`K` vs `K^t`), and it states exactly what B2 would need (a poly-time `K̃` with the full sandwich `K ≤ K̃ ≤ K^t + O(log)`). It does **not** give B2 for free.
5. **Smallest further piece.** `O1`: pin `q^t ≤ K^t + O(log)` in W1 (or show the edge needs only the lower half). Then `O3` (derandomize `pr-BPP` to `P`) and `O2` (the `σ` conversion).

**What a closing would prove.** An exact map would let the learning room's `GapLearn` parameters be read directly against the corridor's `Gap-MK^tP` parameters, transferring the `coAM` cap and the factor bounds across. It would give **no circuit lower bound** and settle **nothing** about P vs NP.

**Cost if wrong (if the tuples really matched exactly).** The corridor would treat `σ` as if it were `δ_K`, i.e., would believe a `O(log t)`-bit approximation gives the `σ = O(ℓ)` learning gap, overstating what the compression edge delivers. **Undoable:** yes - this is a reading, not a record edit.

**Reversal conditions.**
- **To HELD (an exact map):** a stated `σ ↔ δ_K` conversion in a source, or a proof that `q^t ≤ K^t + O(log)` with the matching constants (O1, O2).
- **To a two-node reduction (B2):** an explicit `GapLearn ≤_p MK^tP` or `MK^tP ≤_p GapLearn`, or a deterministic `Gap-MINKT ∈ P -> extrapolation` (O3).
- **To a re-census of the paper label:** if "HN26" continues to be written as one paper, the per-paper split in H11 is the correction.

Route ceiling stated: this loop attempted no lower bound against any circuit class. No P = NP or P != NP claim is made anywhere in this document. P vs NP: OPEN.

---

## SOURCES

Read in this loop:

- `watson/FIGURES_TEXT.md` - Figures 1, 2, 8, 9, 12, 13, 14. Primary.
- `PvNP-Lean/papers/loop_mktp_gaplearn_bridge.md` (Run 1473) - the parent room that named B1.
- `PvNP-Lean/papers/loop_gap_mktp_alg.md` - the `Gap-MK^tP` definition (KK Def 3.1-3.2) and the sandwich (Lemma 3.3).
- `PvNP-Lean/papers/hn26_convention_reading.md` - the GapLearn definition and the oracle convention.
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland", STOC 2026, ECCC TR26-052 rev.1 - `banks/tr26052_fetched/TR26-052_rev1_FETCHED_2026-12-11.txt`: Definition 1.2, 3.6, 3.11, B.2; Lemma 3.9, 3.10, 5.1, 6.3, 6.5, 6.7; Claim 6.6; Theorem 1.5, 1.9, 1.12, 6.1, 6.8; Eq (15); Prop B.5. (W1)
- H. Goldberg, M. Nanashima, I. C. Oliveira, "Learning, Compression, and Meta-Complexity", arXiv:2610.16535v1 (12 Oct 2026) - HTML full text opened: §2.4.4 (Def 2.29, 2.30, footnote 6), §4.3 (Figure 5), §5.1.2, §5.2.2 (Thm 5.2, Def 5.3, 5.4), references `[78]`, `[81]`, `[85]`. (W2)
- Y. Liu, R. Pass, "On One-way Functions and Kolmogorov Complexity", arXiv:2009.11514, FOCS 2020 - arXiv abstract opened. (W3)

Named but NOT opened (content cited only as a read source reports it):

- S. Hirahara, M. Nanashima, "Complexity-theoretic universal inductive inference", STOC 2026, ECCC 2025/092 - only the abstract, read in a search result; full text not opened. (W4)
- S. Hirahara, M. Nanashima, "On worst-case learning in relativized Heuristica", FOCS 2021 - quoted via W2.
- V. Kabanets, A. Kolokolova, "Chain Rules for Time-Bounded Kolmogorov Complexity", STOC 2026 - quoted via `loop_gap_mktp_alg.md`.
- Razborov-Rudich; Ilango-Loff-Oliveira; Carmosino-Impagliazzo-Kabanets-Kolokolova; Hirahara "NP-Hardness of Learning Programs and Partial MCSP" (FOCS 2022) - named only, as prior rooms report them.
