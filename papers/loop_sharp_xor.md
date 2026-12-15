# The sharp XOR lemma at t = 2: is α₂ ≤ α₁² with no slack?

Read-only WATSON-Tether loop on one atom. No P vs NP claim is made or implied, and no lower bound against any circuit class is attempted (route-ceiling). The only lower bounds quoted are lower bounds on *reductions* (GNW95's size/error tradeoff; LTW05 as inherited from the parent loop), never on circuits. The Tether half was run against `watson/FIGURES_TEXT.md` (cited `Fig N :line`); the World half against sources opened in this loop (listed in SOURCES, with what was actually read). Each hardness regime and each advantage normalization is read separately; nothing is averaged across them.

Seat header (compact):

```
DECIDES:     if α₂ ≤ α₁² holds with no slack for injective f in the exponential regime
             -> the two-instance inequality's XOR route (T8 of loop_two_instance) is HELD,
                and with Holmgren-Lombardi the CRH rung collapses;
             if a no-slack sharp form is refuted even for injective f -> the XOR route dies.
HOURS:       one loop; World half costs 5 searches (capped) plus the opened texts below.
PRIOR CASE:  loop_two_instance.md - T8 "Sharp XOR at t=2 ... α₂ ≤ α₁² (no slack)" OWED;
             best known α₂ ≤ α₁² + 1/p (derived from GNW95 Lemma 2 + GL).
ANALOGUE:    two independent instruments on one field (Fig 2 :31). Their separate readings
             multiply information-theoretically; a joint reading that beats the product
             would be a shared evidence pool the independence was supposed to forbid.
LIMIT:       at t=2 the XOR event is ONE bonded term under S₂ (Fig 12 :92-93); the sharp
             claim is about the bond's price in the success currency, which the figures
             say is a different currency from the bits that price the arrangement.
```

---

## QUESTION

The two-instance loop (`papers/loop_two_instance.md`) reduced OWPF-from-OWP to the two-instance inequality and named, as a route into it (its T8), the **sharp XOR lemma at t = 2**:

$$\alpha_2 \le \alpha_1^2 \quad\text{(no slack)}.$$

This loop runs that single atom down: state it with all quantifiers, say whether it is known, what the best bound with slack is, where the slack comes from, whether a proof would be black-box and whether it needs injectivity, and name the smallest further piece if it is not known.

---

## DOMAIN CENSUS

**R: the residual.** The gap between the proved bound and the sharp one,
$$\alpha_2 \le \alpha_1^2 + 1/p \quad(\text{best known}) \qquad\text{vs.}\qquad \alpha_2 \le \alpha_1^2 \quad(\text{sharp}),$$
in the regime where α₁ is exponentially small and f is injective. The elementary bracket is $\alpha_1^2 \le \alpha_2 \le \alpha_1$ (lower: two independent runs; upper: predicting each coordinate separately is a special joint predictor).

- **arity 3:** (the function f, the predicate h, the repetition count t = 2), plus an explicit fourth slot, the *hardness regime* (polynomial α₁ ≥ 1/poly vs. exponential α₁ = 2^{-Ω(n)}), and a fifth, the *advantage normalization* (correlation/bias vs. success-above-½ vs. distinguishing/total-variation). These are kept separate because they are decided by different sources and do not convert into one another for free.
- **symmetry:** the XOR/parity event is invariant under $\mathbb S_2$ (swap the two coordinates); $2! = 2$ spellings, one term (Fig 12 :92-93). The *advantage* is also symmetric. But any reduction that extracts a single inverter must break the symmetry by naming one coordinate - that coordinate choice is the bond that must not be charged twice.
- **scale:** one reading per (f-family, regime, normalization, technique). Never averaged (Fig 1 :19, :42).

**Domains by actors / currency / anchor:**

| domain | actors | currency | anchor |
|---|---|---|---|
| D1 the primitive | f, predicate h, single-instance advantage α₁ | correlation of a predictor with h | a uniform challenge (oracle) |
| D2 the two copies | $(x_1,x_2)$, the XOR event, the $\mathbb S_2$ symmetry, advantage α₂ | $\alpha_1^2$, $t=2$ | the product experiment |
| D3 the adversary / reduction | circuit C of size s, oracle access to a XOR-predictor | actions (runs of C), bits (description of C) | C's input-output relation |
| D4 the proof technique | hard-core lemma, GL decoding, list-decoding, measure/reconstruction | reduction efficiency (size loss) vs. additive error | the ground (a proof) |
| D5 the verdict | sharp or not; OWPF; CRH | - | the ground, which does not update |

Dependency order: primitive → two copies → adversary → reduction → verdict.

---

## TETHER

### 1. The XOR of two copies is ONE bonded term under S₂, not two ingredients

Fig 12 :92-93 "Symmetry is what decides whether an arrangement is a new thing. Under a symmetric bond, k operands have k! spellings and one term, so a code that charges for the sequence overcharges by log₂(k!) while the bond term undercharges. Both wrong, in opposite directions, and only one is usually noticed."

Fig 12 :94 "The arrangement is the substance."

READING: at t = 2 the XOR event has 2! = 2 spellings and one term. Writing the joint advantage as the product $\alpha_1\cdot\alpha_1$ is the "undercharging" collapse (two ingredients, no bond); charging the two coordinates as an ordered pair is the "overcharging" collapse. The sharp lemma is precisely a claim about the single bonded term. Strain test: the line governs the *bookkeeping of arrangements*, not the arithmetic of a probability; it says the bond exists and must be priced, not that its price is zero. Supported, not decisive.

### 2. The bond costs what it could have been - the sharp claim says its success-price is zero

Fig 12 :99 "A bond costs what it could have been, and nothing more."

Fig 12 :101 "A bond that costs nothing is a bond that carries nothing, which is the flat case."

READING: this is where the Tether *strains against* the sharp statement. "A bond that costs nothing is a bond that carries nothing" says that a bond whose price is exactly zero is the degenerate flat case - the arrangement adds nothing over the ingredients. The sharp lemma $\alpha_2 = \alpha_1^2$ says exactly that in the success currency: the two-copy arrangement is worth no more than the independent product. Read one way, that is the flat collapse the figure warns against; read the other way, it is the honest statement that the XOR of independent instances carries no extra structure beyond the ingredients. The figure does not decide between these readings. **Strain recorded.** What rescues the sharp claim from the "flat" objection is the next line.

### 3. Two currencies, and they do not add - so a zero price in one does not force a zero price in the other

Fig 12 :125 "A composition costs in two currencies, and they do not add."

Fig 12 :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them and will not notice the shortfall."

READING: the bond's *bits* price is $\log_2|\text{bonds}|$ (with eight bonds, ≈ 3 bits at t = 2). Its *success/action* price is a separate reading. So Fig 12 :101 ("a bond that costs nothing carries nothing") applies to a bond free in *both* currencies; the sharp lemma only asserts the success-price is zero beyond the product, while the description-price is positive. Strain test: the two-currency line is exactly what makes "zero in one currency, positive in the other" coherent rather than contradictory. This reading supports the sharp claim as a *priced* bond (positive in bits) whose *success* increment is zero - not the flat case. But the figure still does not prove the success-increment is zero; it only removes the apparent contradiction.

### 4. The two copies are independent searchers; independence is the parameter

Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are. Independence is what makes agreement mean something."

Fig 6 :53 "And it inherits Figure 8's condition directly: searchers drawing on the same evidence are one searcher wearing many names. Independence decides whether more of them buy more search or only more spelling, which makes it the parameter rather than a caveat."

READING: for $f$ injective the two preimages $x_1,x_2$ are independent uniform and the two challenges are distinct uniform points - maximal independence, no shared evidence pool. So the two-copy experiment is two genuinely independent instruments, which is exactly the best case for a product law. Strain test: independence makes agreement *meaningful*; it does not force the joint success to *equal* the product (the figure's own wording: "what makes agreement mean something", not "what makes it multiply"). Supported, not decisive.

### 5. Repetition is more search at the same reach; the closure does not change

Fig 6 :49 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."

READING: $f\times f$ is more search in the same reach; it adds no atom. This supports treating the two-copy problem as a genuinely *harder search* over independent searchers (so the sharp bound is plausible), and simultaneously warns that repetition alone will not mint a new atom - if the sharp bound is an atom not in the closure, more copies will not find it. It does not decide which.

### 6. The object is the joint, per slot, never an average, and never self-scored

Fig 1 :19 "The residual is indexed by object slot, not aggregated."

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

Fig 1 :27 "A frame cannot score itself with a quantity it also produces."

READING: $\alpha_2$ is the joint event over two slots. A proof that bounds the *average* success over coordinates, or the expected number of coordinates inverted, is exactly the aggregation the figure forbids - the joint can be far below the average. This is also where the proof-technique slack of the World half lives (§3 below): every known proof extracts a single coordinate from the joint by an averaging/measure step, and that extraction is the aggregation. The sharp lemma would need an extraction with no aggregation loss. Supported.

### 7. Progress per handoff needs both factors; at t = 2 there is one handoff and S is missing

Fig 7 :26 "progress per handoff: R = h² × S"

Fig 7 :37-39 "Progress per handoff has two factors. Zero either and the chain runs in place: the bracket's fidelity across the handoff / the ground's pressure on the room."

READING: at t = 2 the bracket fidelity $h^2$ is high (independence, §4) and the ground's pressure $S$ - a proof of the sharp bound - is exactly what is missing. The chain travels but does not close; the failure is on $S$, not $h^2$. Strain test: this is about chains of rooms, not probability; used only to locate the missing factor.

### 8. Underivable vs. unreachable at budget - the load-bearing gap

Fig 8 :40-41 "Scope. These prove the metaframe underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."

READING: the sharp bound may be in the permutation's closure and merely unfound (remedy: more search / better analysis), or underivable (remedy: import). The figures do not decide. This is the GAP.

### 9. A reading-composition's cost is the open question

Fig 14 :146-147 "Partial complementarity theorems, in any domain's own language: named setups proven unable to hold the two readings at once. The complete statement is what is open; ... The reading-composition is legal and unbounded, and its cost is the open question."

READING: composing the two single-copy readings into a joint reading is legal and its cost is open - which is literally the slack question. The figure says the cost is open, not that it is zero. This leans against asserting the sharp (zero-cost) form without proof.

### 10. The whole is not the parts arranged

Fig 13 :47 "If the whole carries a property neither part has, the whole is not the parts arranged."

READING: if the two-copy XOR carries advantage beyond $\alpha_1^2$, then it is not the parts arranged and the bond has content. The sharp lemma asserts the whole carries *no* property beyond the product - i.e., it *is* the parts arranged. This is the opposite strain to §2. The figures hold both: Fig 12 :94 "the arrangement is the substance" and Fig 13 :47 "the whole is not the parts arranged" push toward a positive bond, while the sharp equality asserts a zero success-bond. Not decided.

**Tether status:** the reading - "the XOR of two copies is one bonded term under S₂ (Fig 12 :92-94); its bond has a positive *bits* price but a *success* price that is a separate currency (Fig 12 :99-101, :125-126); the two copies are maximally independent instruments (Fig 2 :31; Fig 6 :49-53); the object is the joint, never the average, and the extraction of one coordinate is exactly the aggregation the figures forbid (Fig 1 :19, :22, :27); the missing factor at t = 2 is $S$ (Fig 7 :26-39); whether the atom is in the closure is undecided (Fig 8 :40-43); a reading-composition's cost is the open question (Fig 14 :146-147)" - is supported across low-overlap figures. It is **triangulated** on: *the object is the joint bonded term over independent slots, and the sharp claim is a zero success-price with a positive description-price.* It is **strained** on: *whether a zero success-price is the "flat collapse" (Fig 12 :101) or the substance (Fig 12 :94; Fig 13 :47).* The figures do **not** say whether the success-price is exactly zero - that is the GAP the World must address.

---

## WORLD (opened and read sources only)

The World half was capped at 5 searches; all 5 were used. The sources below were read as returned text (the GNW95 PDF itself could not be fetched in this loop - `application/pdf` unsupported - so its text is read through the search-returned passages, quoted verbatim and marked).

### 1. GNW95: the sharp form is exactly the "obvious bound", and it is not known

Oded Goldreich, Noam Nisan, Avi Wigderson, *On Yao's XOR-Lemma*, ECCC TR95-050 (rev. 2010). Read: the passage stating Lemma 1, Lemma 2 and the slack.

- "Lemma 2 (XOR Lemma – Levin's version): Yao's version holds with δ′ = δ and p = 1. Lemma 2 still contains some slackness; specifically, the closest one wants to get to the 'obvious' bound of δ^{(t)}(n) = δ(n)^{t(n)}, the more one losses in terms of the complexity bounds (i.e., bounds on circuit size). In particular, if one wishes to have s′(t(n)·n) = s(n)/poly(n), then one can only get a result for ε(n) = 1/poly(n) (i.e., get δ^{(t)}(n) = δ(n)^{t(n)} + 1/p(n), for any polynomial p). We do not know how to remove this slackness."
- "in Impagliazzo's proof ... δ′(n) = (1+δ(n))/2 + o(1−δ(n)) and p(n) = 2, whereas in our proof ... δ′(n) = √((1+δ(n))/2) and p(n) = o(n). Levin's proof does even better; it establishes [Lemma 2]."

Here **δ is the correlation (advantage)** and **t is the repetition count**. At t = 2 the "obvious bound" is δ(2) = δ², and the proved bound is δ² + 1/p with size loss poly(n, p). This is the direct source for the parent's T8.

### 2. Kabanets' lecture notes: the hard-core proof and where its ε slack comes from

Valentine Kabanets (scribe Hoda Akbari), *Hardness Amplification: Yao's XOR Lemma*, SFU COSC 881 notes, 2011. Read: the statement of Lemma 1 and the proof's slack remark, plus the advantage definition.

- Advantage: "advAlg = Pr_{X̄}[Alg(X̄) is correct] − Pr_{X̄}[Alg(X̄) is incorrect]."
- Lemma 1 (non-uniform): "f^{⊕k} is ½ − (ε/2 − (1−2δ)^k/2)-hard for size s₀ = s·poly(ε,δ)."
- "The only difference of ε/2 is to account for the fact that the function is not completely random, but there is ε/2 slack between our function and the actual random coin flip."

This is the explicit origin of the slack in the hard-core proof: the hard-core set gives advantage ε (not zero) on the dense set, and the mixture bound is $(1-2\delta)^k$ plus that ε.

### 3. Arora-Barak, Chapter 19: the t = 2 mixture decomposition

Sanjeev Arora, Boaz Barak, *Computational Complexity: A Modern Approach*, Ch. 19 (§19.1). Read: the k = 2 proof of Yao's XOR lemma from Impagliazzo's hard-core lemma.

- Theorem 19.2 (Yao): "if > 2(1−δ)^k then H^{1/2+}_{avg}(f^{⊕k}) ≥ (²/400n) H^{1−δ}_{avg}(f)."
- The k = 2 decomposition: "$(U_n)^2 = (1-δ)^2 G^2 + (1-δ)δ GH + δ(1-δ) HG + δ^2 H^2$" and then "the coefficients on the right-hand side of (19.5) sum up to less than 1, the averaging principle implies that at least one of these probabilities must be larger than the left-hand side."

This shows the t = 2 slack concretely: the joint advantage is spread over four terms whose coefficients sum to $1-(1-\delta)^2\delta^... <1$, and the averaging picks ONE term; the factor lost in the averaging is the slack. The bound is in terms of the *error* δ, giving $(1-\delta)^2$, not $\alpha_1^2$.

### 4. O'Donnell lecture notes: the hard-core set theorem is the engine

Ryan O'Donnell (scribe Eric Blais), *Hardness amplification*, CMU 15-859 notes, 2007. Read: Impagliazzo's hard-core set theorem and Yao's XOR lemma.

- Theorem 2.2 (Impagliazzo '95): "If g : {−1,1}^m → {−1,1} is 1−-hard for size s, it has a γ-hard-core set H against size s₀, with |H| ≥ ·2^m, s₀ = Ω(γ²/log(1/γ))·s."
- Theorem 3.1 (Yao): "If g is (1−)-hard for size s, then h(x_1,...,x_n) = g(x_1)···g(x_n) is ½ + (1−)^n + γ-hard for size Ω(γ²log(1/γ))·s."

Again: the hard-core exponent $(1-)^n$ plus the additive γ, with a size loss in γ. At t = 2, $(1-)^2 + \gamma$.

### 5. IJKW10: the k-XOR code is optimally list-decodable - the optimality is up to constants

Russell Impagliazzo, Ragesh Jaiswal, Valentine Kabanets, Avi Wigderson, *Uniform Direct Product Theorems: Simplified, Optimized, and Derandomized*, SIAM J. Comput. 39(4), 2010. Read: abstract and the k-XOR code remarks.

- "The k-XOR code is efficiently, locally, δ-approximately (1/2 + , O(1/²))-list-decodable, for δ = O((log 1/)/k)."
- "The parameters achieved by our list-decoding algorithm are information-theoretically optimal (to within constant factors). In particular, the list size is O(1/), which matches the list size lower bound ... (up to a constant factor)."

What this gives at t = 2: the list-decoding view has list size $O(1/\epsilon)$ and error $O(\log(1/\epsilon)/k)$ - optimal only *up to constant factors*, i.e., there is a constant-factor slack that is not removed. It is the finite-k, information-theoretic statement of the same tradeoff.

### 6. Manning-Tessaro: the XOR advantage is Σα_i + γ, with γ removable only by size loss

A. Manning, S. Tessaro, *Computational Indistinguishability Amplification*, ePrint 2009/396. Read: the XOR-lemma passage.

- "if for bits B₁,...,B_m the advantage in guessing B_i given some correlated information X_i is at most α_i for any algorithm with complexity t₀, then no algorithm with complexity t has advantage more than ∏α_i + γ in guessing their XOR-sum, i.e., B₁⊕···⊕B_m, given X₁,...,X_m, where γ can be made arbitrarily small, at the cost of making t smaller with respect to t₀."
- "In terms of distinguishing advantages δ_i, the bound is 2^{m−1}∏δ_i + γ."

At t = 2 the prediction form is $\alpha_2 \le \alpha_1^2 + \gamma$; the distinguishing form is $2\delta^2 + \gamma$ (the constant 2 is normalization-specific and is *not* the same statement). Both are "up to γ", and γ costs circuit size.

### 7. The ideal XOR lemma can be FALSE at k = 2 in a neighbouring setting

*Norms, XOR lemmas, and lower bounds for polynomials and protocols*, Theory of Computing 4 (2008), article 7. Read: the remark on tightness.

- "in this work we prove that the 'ideal' XOR lemma, i.e., replacing 2^c·ε^{m/2^k} simply by ε^m in Theorem 1.3, is actually false for k = 2 and c = 2 (Claim 3.13). It would be interesting to find the correct bound."

This is the communication/polynomial-norm setting, not the circuit setting, but it is a direct warning that the no-slack ideal form can fail at exactly k = 2 in a related setting - so the sharp t = 2 form is not a free tautology.

### 8. Watanabe-Yasunaga: the standard XOR lemma is stated with an ε-gap and an ε² size loss

Shun Watanabe, Kenji Yasunaga, *Bit-Security Preserving Hardness Amplification*, ePrint 2023/795. Read: the standard XOR lemma statement.

- Proposition 1 (XOR lemma): "For ε ≥ 2(1−δ)^k, ... Pr_{x1,...,xk}[C(x_1,...,x_k) = f^{⊕k}(x_1,...,x_k)] ≤ ½ + ε for every circuit C of size at most s for s = Ω(ε² ln(1/δ))·H^{1−δ}_{avg}(f)."

The size loss is $\Omega(\epsilon^2\ln(1/\delta))$ - the multiplicative cost of pushing the additive error to ε.

---

## TRIANGULATE

Per sub-question: figures' verdict first, then the World, then the mark. Kept per regime and per normalization.

### Q1 - the precise statement

The advantage (correlation) of a predictor $C$ for the two-copy XOR:
$$\mathrm{adv}_2(C) = \Big|\,2\Pr_{x_1,x_2\leftarrow U_n}\!\big[C(f(x_1),f(x_2)) = h(x_1)\oplus h(x_2)\big]-1\Big| = \Big|\,\mathbb E\,(-1)^{C(f(x_1),f(x_2))-h(x_1)-h(x_2)}\Big|,$$
and $\alpha_2(s) = \max_{|C|\le s}\mathrm{adv}_2(C)$; likewise $\alpha_1(s) = \max_{|C|\le s}\big|2\Pr[C(f(x))=h(x)]-1\big|$.

**Sharp XOR at t = 2 (no slack):** there is a polynomial $q$ such that for every family $f$, every $h$, every $n$ and every $s$,
$$\boxed{\ \alpha_2(s) \;\le\; \alpha_1(q(n)\cdot s)^2\ }$$
equivalently: for every $\epsilon>0$, if $h$ is $\epsilon$-hardcore for $f$ against size $s$, then $h^{\oplus 2}$ has advantage at most $\epsilon^2$ against size $s/\mathrm{poly}(n,1/\epsilon)$.

Two readings matter and are kept apart:
- The **lower bound** $\alpha_2 \ge \alpha_1^2$ always holds (predict each coordinate with its own optimal predictor; independence makes the correlations multiply - the exact identity $\Pr(\hat p\oplus\hat q = p\oplus q) = \tfrac12 + \tfrac{\alpha_p\alpha_q}{2}$ is stated verbatim in the *Strong XOR Lemma for Information Complexity* abstract, arXiv 2411.13015). So "sharp" means $\alpha_2 = \alpha_1^2$, not merely ≤.
- The "no slack" is the absence of the additive $1/p$ (GNW95) and of the additive $\gamma$ (Manning-Tessaro).

Tether: the XOR event is one bonded term under $\mathbb S_2$ (Fig 12 :92-93), never the average of coordinates (Fig 1 :19, :22). World: GNW95's "obvious bound" is exactly $\delta^t = \alpha_1^2$ at $t=2$. **Corroborates** on shape; the figures give the joint-one-term shape, the World gives the quantifiers and the square.

### Q2 - is it known

**No, not with no slack.** Best known (GNW95, Levin's version): for every polynomial $p$,
$$\alpha_2 \le \alpha_1^2 + \tfrac1p, \qquad s' = \frac{s}{\mathrm{poly}(n,p)} - \mathrm{poly}(n).$$
Equivalently $\alpha_2 \le \alpha_1^2 + \gamma$ with $\gamma$ removable only at a size cost (Manning-Tessaro). Weaker forms from other proofs: Impagliazzo's hard-core proof gives $\big(\tfrac{1+\alpha_1}{2}\big)^2 + \epsilon$ (GNW95: $\delta' = (1+\delta)/2$), Goldreich's gives $\sqrt{(1+\alpha_1)/2}^{\,2} + \dots$, and the error-parameterized statement gives $(1-\delta)^2 + \gamma$ (Arora-Barak Thm 19.2; O'Donnell Thm 3.1; Watanabe-Yasunaga Prop. 1). GNW95 state plainly: "We do not know how to remove this slackness."

Tether: underivable vs. unreachable undecided (Fig 8 :40-43). World: open, with a named tradeoff. **OWED.**

### Q3 - where the slack comes from

Three sources, all the same obstruction seen in three proofs:

1. **Hard-core / mixture proof** (Arora-Barak, O'Donnell, Kabanets). The joint input distribution is written as a mixture over which coordinates land in the hard-core set $H$: $(U_n)^2 = (1-\delta)^2G^2 + (1-\delta)\delta GH + \delta(1-\delta)HG + \delta^2H^2$. The XOR advantage on the whole is at most the largest conditional advantage *times the total mixture weight*, and the mixture weights sum to less than 1, so the averaging that extracts a single coordinate loses a factor. The leftover is the additive $\epsilon$ (Kabanets: "there is ε/2 slack between our function and the actual random coin flip"). In error parameters this is the gap between $(1-\delta)^2$ (proved) and $(1-2\delta)^2$ (the information-theoretic optimum).

2. **Reconstruction / measure proof** (Levin's version in GNW95). This gets the optimal correlation $\delta' = \delta$ but must locate the heavy coordinate by a measure argument whose estimation error is $1/p$, unless the reduction is allowed to run $\mathrm{poly}(1/\epsilon)$.

3. **Size/error tradeoff** (GNW95, Manning-Tessaro, Watanabe-Yasunaga, IJKW10). The additive slack and the circuit-size loss are one tradeoff: to squeeze $1/p\to$ negligible you must spend $\mathrm{poly}(n,p)$ (or $\mathrm{poly}(1/\epsilon)$) in size. IJKW's list-decoding is optimal "up to constant factors" - a constant-factor slack is information-theoretically forced at finite $k$.

This is exactly Fig 1 :22 ("Aggregating across slots is how a live signal disappears into an average"): every known proof extracts one coordinate from the joint by an averaging step, and that aggregation is the loss. Tether: two currencies that do not add (Fig 12 :125-126) - the slack is paid in the action/size currency. **Corroborates** the source of slack; the sharp form would be a per-slot extraction with no aggregation loss.

### Q4 - would a proof be black-box, and does it need injectivity

**Black-box.** The known XOR reductions are black-box (they use the XOR-predictor as an oracle). In the *polynomial* regime ($\alpha_1 \ge 1/\mathrm{poly}$) the reduction runs the predictor $\mathrm{poly}(1/\epsilon)$ times, which is efficient, so a black-box proof of the $+1/p$ statement is what exists and the slack can already be pushed to negligible there. In the *exponential* regime ($\alpha_1 = 2^{-\Omega(n)}$) a black-box reduction must run the predictor $\sim 1/\alpha_2 = 2^{\Omega(n)}$ times (the reduction-efficiency obstruction), so it cannot be efficient; Holmgren-Lombardi assert the proof must be "necessarily non-black-box techniques" (FOCS 2018 abstract, read in the parent loop). Moreover a black-box proof in this regime combined with HL18's OWPF→CRH construction would contradict Simon's separation of CRH from OWP. So: **non-black-box in the exponential regime; black-box not ruled out in the polynomial regime.**

**Injectivity.** The XOR lemma as a statement needs no injectivity. But the no-slack form cannot hold for arbitrary $f$: the dream (no-slack) form is refuted in general for non-injective one-way functions by the DreamXOR counterexample (Badrinarayanan-Ishai-Khurana-Sahai-Wichs, ITC 2022, under iO) - established in the parent loop, **not re-opened here**. Injectivity is exactly what blocks that counterexample (the parent loop quotes DreamXOR: had the weak OWF been injective, the direct-product counterexample would have yielded a XOR counterexample). So injectivity is *needed to make the sharp statement even plausible*, and a proof would exploit it (unique preimage; range = domain; the GL bit $b(x,r)=\langle x,r\rangle$ over $g(x,r)=(f(x),r)$ is injective iff $f$ is). Whether injectivity is *sufficient* is precisely the open question. A caution from a neighbouring setting: the "ideal" XOR lemma is false at $k=2$ in the polynomial/protocol setting (Theory of Computing 4 (2008) a7, Claim 3.13), so the sharp form is not automatic even with structure.

### Q5 - the smallest further piece

Nested, smallest first:

1. **A super-polynomial gain over the trivial product for a $2^{-n}$-hard permutation:** $\alpha_2 \le \alpha_1\cdot 2^{-\omega(\log n)}$ (parent T7). Since $\alpha_1\le 2^{-n}$, this gives $\alpha_2\le 2^{-n-\omega(\log n)}$, exactly HL18's target. This is *weaker* than the sharp square ($2^{-2n}$) and is the smallest sufficient piece for the CRH rung.
2. **A partial gain at t = 2 in the exponential regime:** $\alpha_2 \le \alpha_1^{2}\cdot c$ for any constant $c<1$, or even $\alpha_2 \le \alpha_1^{1+c}$ for a constant $c<1$ - any exponent strictly between the trivial $1$ and the sharp $2$.
3. **The sharp t = 2 for injective f:** $\alpha_2 \le \alpha_1^2$ (no slack), which via GL would give the full two-instance inequality $\varepsilon_2 \le O(\delta^2)$ in the exponential regime (parent T8 → T6).

The smallest *atom* inside the sharp lemma is the **removal of the additive $1/p$ at fixed polynomial size** - i.e., closing the GNW95 tradeoff in one direction: prove $\alpha_2 \le \alpha_1^2 + \mathrm{negl}$ with $s' = s/\mathrm{poly}$ (or $\alpha_2 \le \alpha_1^2$ exactly). GNW95 name this open; no opened source proves it for injective $f$.

---

## THE LEGO LIST

Narrowed to the smallest pieces. Per object, per regime, never averaged.

| # | Piece | State | Governed by |
|---|---|---|---|
| X1 | The precise sharp statement: $\alpha_2(s) \le \alpha_1(q(n)s)^2$, no additive term | **HELD** (stated in Q1) | Fig 12 :92-93 |
| X2 | Lower bound $\alpha_2 \ge \alpha_1^2$ (independent prediction; correlations multiply) | **HELD** (elementary; exact identity in arXiv 2411.13015) | Fig 2 :31 |
| X3 | $\alpha_2 \le \alpha_1^2 + 1/p$, $s'=s/\mathrm{poly}(n,p)$ | **HELD** (GNW95, Levin's version) | Fig 12 :125-126 |
| X4 | Hard-core form: $\mathrm{adv}_2 \le (1-\delta)^2 + \gamma$ (error params) | **HELD but weaker** (Arora-Barak 19.2; O'Donnell 3.1; Kabanets) | Fig 1 :22 |
| X5 | Impagliazzo's $\delta'=(1+\delta)/2$, Goldreich's $\delta'=\sqrt{(1+\delta)/2}$ | **HELD but weaker** (GNW95) | Fig 12 :99-101 |
| X6 | Sharp form for *arbitrary* f | **UNREACHABLE in general** - the dream/no-slack form is refuted for non-injective OWFs (DreamXOR, under iO; parent loop, not re-opened here) | Fig 8 :40-43 |
| X7 | Sharp t = 2 for *injective* f in the exponential regime | **OWED** (mint named: *sharp t = 2 XOR for injective hardcore bits*) | Fig 14 :146-147 |
| X8 | $\alpha_2 \le \alpha_1\cdot 2^{-\omega(\log n)}$ for a $2^{-n}$-hard permutation | **OWED** - the smallest sufficient piece (parent T7) | Fig 7 :26 |
| X9 | Is the sharp atom in the permutation's closure (more search) or outside (import)? | **GAP** | Fig 8 :40-43; Fig 6 :49 |
| X10 | Can the additive slack be replaced by negligible at fixed poly size? | **OWED** (GNW95: "We do not know how to remove this slackness"; IJKW optimal only up to constants) | Fig 12 :125-126 |
| X11 | The success-price of the $\mathbb S_2$ bond is exactly zero (with positive bits-price) | **CONTESTED between figure lines** | Fig 12 :94, :101; Fig 13 :47 |

**One sentence:** the two copies are one bonded term over maximally independent slots (Fig 12 :92-93; Fig 2 :31), so the sharp lemma is the claim that the bond's *success*-price is zero while its *bits*-price stays positive (Fig 12 :125-126); the World proves the product up to an additive $1/p$ that trades against circuit size (GNW95), every known proof loses that term in the averaging step that extracts one coordinate from the joint (Fig 1 :22), the no-slack form is false for arbitrary non-injective $f$ (DreamXOR, parent loop), and the injective exponential-regime case is open.

---

## VERDICT

**Q1 - precise.** $\alpha_2(s) \le \alpha_1(q(n)s)^2$ for a polynomial $q$ (equivalently: $\epsilon$-hardcore single implies $\epsilon^2$-hardcore two-copy XOR, at a $\mathrm{poly}(n,1/\epsilon)$ size loss), where $\alpha_k$ is the correlation advantage $\big|2\Pr[\text{predict}] - 1\big|$. Since $\alpha_2 \ge \alpha_1^2$ always, sharp = equality.

**Q2 - known?** **No, not with no slack.** Best known is $\alpha_2 \le \alpha_1^2 + 1/p$ for every polynomial $p$, at size $s/\mathrm{poly}(n,p)$ (GNW95). GNW95: "We do not know how to remove this slackness."

**Q3 - slack's origin.** The averaging/mixture step that extracts a single coordinate from the joint (hard-core proofs), the measure-estimation error (Levin), and the size/error tradeoff - all paid in the size/action currency, all the aggregation Fig 1 :22 forbids.

**Q4 - black-box? injectivity?** Non-black-box in the exponential regime (HL18; reduction-efficiency); black-box is fine in the polynomial regime. Injectivity: not needed in the statement, but needed for the sharp form to be plausible (the general counterexample is non-injective); sufficiency is the open question.

**Q5 - smallest piece.** X8 ($\alpha_2 \le \alpha_1\cdot 2^{-\omega(\log n)}$ for a $2^{-n}$-hard permutation) is the smallest *sufficient* piece; the smallest *atom inside* the sharp lemma is X10 (remove the additive $1/p$ at fixed poly size).

**The Tether's own verdict.** The XOR of two copies is one bonded term over independent slots, so the sharp lemma is the claim that the arrangement's success-price is a constant (in fact zero beyond the product) while its bits-price is positive. The figures split on whether a zero success-price is the flat collapse (Fig 12 :101) or the substance (Fig 12 :94; Fig 13 :47) - the same split the World shows between "optimal up to constants" and "no slack". The mint is **OWED for injective f** and **UNREACHABLE for general f**: the no-slack form is refuted in general, and the injective exponential-regime case is exactly where nothing opened decides.

**Answer to the literal question.** *Is α₂ ≤ α₁² with no slack?* For arbitrary f: **no** (the dream/no-slack form is refuted in general for non-injective OWFs). For injective f (permutations) in the exponential regime: **open**; the best proved bound is $\alpha_2 \le \alpha_1^2 + 1/p$.

**Reversal conditions** (each would reverse the current reading):

- A proof of X7 (sharp t = 2 for injective f) would make parent T8 HELD, and with GL the two-instance inequality T6 HELD, and with HL18 collapse the CRH rung. The positive reversal.
- An injective counterexample with $\alpha_2 \ge \alpha_1^{1+o(1)}$ (or $\varepsilon_2 = \delta^{1-o(1)}$) would refute the sharp form and kill the XOR route into HL18's permutation program.
- A proof that the additive $1/p$ is *necessary* even for injective f (at polynomial size) would settle the sharp lemma negatively and force the weaker X8 as the only target.
- A black-box proof of even X8 would contradict Simon's separation (given HL18), forcing a re-reading of the black-box question.
- A proof that $\alpha_2 = \alpha_1$ exactly for some injective family would make the bond carry everything - the opposite extreme.

**Cost if wrong:** effort spent on an atom that may be an import and may not exist for permutations. **Undoable:** yes - every piece is priced and separable; nothing here is banked as proved.

---

## SOURCES

**Figures.** `watson/FIGURES_TEXT.md` (Fig N :line). Used: Fig 1 :19, :22, :27, :42; Fig 2 :31; Fig 6 :49, :53; Fig 7 :26, :37-39; Fig 8 :40-43; Fig 12 :92-94, :99-101, :125-126; Fig 13 :47; Fig 14 :146-147, :160.

**Parent loop (read, not re-derived).** `PvNP-Lean/papers/loop_two_instance.md` - T5, T6, T7, T8, the bracket $\delta^2 \le \varepsilon_2 \le \delta$, and the DreamXOR/HL18 context. DreamXOR and HL18 are cited from there and were **not re-opened** in this loop.

**World (opened and read in this loop - text as returned).**

- Oded Goldreich, Noam Nisan, Avi Wigderson, *On Yao's XOR-Lemma*, ECCC TR95-050 (rev. 2010). Read via search-returned text of the PDF (the PDF itself could not be fetched here: `application/pdf` unsupported). Lemma 1, Lemma 2, the slackness passage, and the three proofs' $\delta'$ values quoted verbatim.
- Valentine Kabanets (scribe Hoda Akbari), *Hardness Amplification: Yao's XOR Lemma*, SFU COSC 881 lecture notes, 2011. Read: advantage definition, Lemma 1, the "ε/2 slack" remark.
- Sanjeev Arora, Boaz Barak, *Computational Complexity: A Modern Approach*, Ch. 19 §19.1. Read: Theorem 19.2 and the k = 2 mixture decomposition.
- Ryan O'Donnell (scribe Eric Blais), *Hardness amplification*, CMU 15-859 notes, 2007. Read: Theorem 2.2 (hard-core set) and Theorem 3.1 (Yao XOR).
- Russell Impagliazzo, Ragesh Jaiswal, Valentine Kabanets, Avi Wigderson, *Uniform Direct Product Theorems: Simplified, Optimized, and Derandomized*, SIAM J. Comput. 39(4), 2010. Read: abstract and the k-XOR code remarks (Theorem 1.11, optimality up to constant factors).
- A. Manning, S. Tessaro, *Computational Indistinguishability Amplification*, ePrint 2009/396. Read: the XOR-lemma passage ($\prod\alpha_i + \gamma$; $2^{m-1}\prod\delta_i$).
- *Norms, XOR lemmas, and lower bounds for polynomials and protocols*, Theory of Computing 4 (2008), article 7. Read: the remark that the ideal XOR lemma is false for $k=2, c=2$ (Claim 3.13).
- Shun Watanabe, Kenji Yasunaga, *Bit-Security Preserving Hardness Amplification*, ePrint 2023/795. Read: Proposition 1 (standard XOR lemma) and the $\epsilon^2$ size loss.
- *Strong XOR Lemma for Information Complexity*, arXiv 2411.13015 (abstract). Read: the exact product identity $\Pr(\hat p\oplus\hat q = p\oplus q) = \tfrac12 + \tfrac{\alpha_p\alpha_q}{2}$ for independent predictions.

**Used only through the parent loop, not opened here (not a verdict source).** Holmgren-Lombardi FOCS 2018 (non-black-box assertion); Badrinarayanan-Ishai-Khurana-Sahai-Wichs ITC 2022 (DreamXOR); Lin-Trevisan-Wee TCC 2005; Goldreich-Levin STOC 1989 (the decoding step); Yao FOCS 1982.
