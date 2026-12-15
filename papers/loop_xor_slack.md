# Removing the 1/p slack: can α₂ ≤ α₁² + 1/p become α₂ ≤ α₁² + o(1) at fixed polynomial size?

Read-only WATSON-Tether loop on one atom (X10 of `loop_sharp_xor.md`). No P vs NP claim is made or implied, and no lower bound against any circuit class is attempted (route-ceiling). The only lower bounds quoted are lower bounds on *reductions* (GNW95; Grinberg-Shaltiel-Viola via Shaltiel), never on circuits. The Tether half was run against `watson/FIGURES_TEXT.md` (cited `Fig N :line`); the World half used 5 web searches and the sources opened below. Each hardness regime, size regime and advantage normalization is read separately; nothing is averaged across them.

Seat header (compact):

```
DECIDES:     whether the additive 1/p in α₂ ≤ α₁² + 1/p can be pushed to o(1)
             (or to 0) at a fixed polynomial size loss.
             -> if yes for injective f: X10 HELD, sharp t=2 XOR (X7) HELD,
                with GL the two-instance inequality HELD, with HL18 the CRH rung.
             -> if no even for injective f: only the weaker X8 survives as a target.
HOURS:       one loop; World half 5 searches (capped) + opened texts below.
PRIOR CASE:  loop_sharp_xor.md X10 "can the additive slack be replaced by negligible
             at fixed poly size" OWED; best known α₂ ≤ α₁² + 1/p (GNW95).
ANALOGUE:    two instruments measuring one field at a fixed budget (Fig 2 :31; Fig 4 :30-32).
             Their readings multiply only up to the resolution the instrument can afford;
             a finer reading costs a finer instrument (size), not a cleverer average.
LIMIT:       the "no slack" form is a claim that the XOR whole IS the parts arranged
             (Fig 13 :47). The figures hold that the arrangement can be more than the
             parts, so they do not force the sharp equality and do not forbid a real bond.
```

---

## QUESTION

`loop_sharp_xor.md` narrowed the sharp-XOR route to **X10**: *can the additive slack in the GNW95 bound be replaced by negligible (or removed) at fixed polynomial size?* Precisely:

- Known (GNW95, Levin's proof): for every polynomial $p$,
$$\alpha_2 \le \alpha_1^2 + \tfrac1p, \qquad s' = \frac{s}{\operatorname{poly}(n,p)} - \operatorname{poly}(n).$$
- The target family:
  - **(A) additive $o(1)$ at fixed size:** $\alpha_2 \le \alpha_1^2 + \varepsilon(n)$ with $\varepsilon = o(1)$, at a size loss $s' = s/\operatorname{poly}(n)$ *independent of the error target*.
  - **(B) multiplicative:** $\alpha_2 \le (1+o(1))\,\alpha_1^2$ at $s' = s/\operatorname{poly}(n)$.
  - **(C) exact:** $\alpha_2 \le \alpha_1^2$.

Each is read for general $f$ and for injective $f$ separately. The literal question is: *is the 1/p removable, and if not, why, and what is the smallest thing left?*

---

## DOMAIN CENSUS

**R: the residual.** The gap between the target and what is proved,
$$\big(\alpha_1^2\big) \;\longleftarrow\; \big(\alpha_1^2 + \tfrac1p\big) \;\longleftarrow\; \big(\alpha_1\big),$$
in the regime where $\alpha_1$ may be exponentially small and $f$ may be injective. The elementary bracket is
$$\alpha_1^2 \le \alpha_2 \le \alpha_1$$
(lower: two independent runs of the optimal single predictor, correlations multiply; upper: predicting each coordinate separately is a special joint predictor).

- **arity 3:** (the function $f$, the predicate $h$, the repetition $t=2$), plus three kept-separate slots: the **hardness regime** (polynomial $\alpha_1 \ge 1/\mathrm{poly}$ vs exponential $\alpha_1 = 2^{-\Omega(n)}$), the **advantage normalization** (correlation/bias vs success-above-½ vs distinguishing/TV), and the **size regime** (fixed polynomial loss $s/\mathrm{poly}(n)$ vs error-dependent loss $s/\mathrm{poly}(n,1/\varepsilon)$). "At fixed polynomial size" pins the third slot; that is what distinguishes X10 from the already-proved X3.
- **symmetry:** the XOR event is invariant under $\mathbb S_2$ (swap the two coordinates): $2!=2$ spellings, one term (Fig 12 :92-93). A single-inverter extraction must break the symmetry by naming a coordinate - that naming is the bond, and it is charged once.
- **scale:** one reading per (f-family, regime, normalization, size regime, technique). Never averaged (Fig 1 :19, :42).

**Domains by actors / currency / anchor** (only D4 and D5 change from `loop_sharp_xor.md`; the rest are inherited):

| domain | actors | currency | anchor |
|---|---|---|---|
| D1 the primitive | $f$, predicate $h$, single-instance advantage $\alpha_1$ | correlation of a predictor with $h$ | a uniform challenge (oracle) |
| D2 the two copies | $(x_1,x_2)$, the XOR event, the $\mathbb S_2$ symmetry, advantage $\alpha_2$ | $\alpha_1^2$, $t=2$ | the product experiment |
| D3 the adversary / reduction | circuit $C$ of size $s$, oracle access to a XOR-predictor | actions (runs of $C$), bits (description of $C$) | $C$'s input-output relation |
| **D4 the proof technique** | hard-core lemma, GL decoding, list-decoding, measure/reconstruction, **or a non-black-box reduction** | **reduction efficiency (size loss) vs additive error, at fixed size** | the ground (a proof) |
| **D5 the verdict** | **is A/B/C true generally? injectively?** | - | the ground, which does not update |

Dependency order: primitive → two copies → adversary → reduction → verdict.

---

## TETHER (primary, verbatim)

The question's quantities are: *the bond's price*, *the two currencies (bits vs actions/size)*, *the size budget*, *the lossy transform between a coarse description and the truth*, and *whether the whole is the parts arranged*. Grepped for `symmetry|arrangement|independence|settle|bond|measure`; the governing lines follow, each quoted before concluding.

### T1. The bond is one term under $\mathbb S_2$; the arrangement is the substance

Fig 12 :92-93 "Symmetry is what decides whether an arrangement is a new thing. Under a symmetric bond, k operands have k! spellings and one term, so a code that charges for the sequence overcharges by log₂(k!) while the bond term undercharges. Both wrong, in opposite directions, and only one is usually noticed."

Fig 12 :94 "The arrangement is the substance."

READING: at $t=2$ the XOR is one bonded term. Neither "two ingredients, no bond" (undercharge) nor "ordered pair of coordinates" (overcharge) is the sharp form. The sharp form is a statement about the single term's price. Strain test: this governs the *bookkeeping*, not the arithmetic; it says the bond exists and must be priced, not that its price is zero. **Supported, not decisive.**

### T2. Two currencies, and they do not add - so a zero price in one is not a zero price in the other

Fig 12 :125-126 "A composition costs in two currencies, and they do not add. … Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them and will not notice the shortfall."

Fig 12 :99-101 "A bond costs what it could have been, and nothing more. … A bond that costs nothing is a bond that carries nothing, which is the flat case."

READING: the $1/p$ is paid in the **action/size** currency; $\alpha_1^2$ lives in the **success** currency. "Remove $1/p$ at fixed size" asks for a zero action-price at a fixed budget while the success-price stays $\alpha_1^2$. Fig 12 :101 warns that a bond free in *both* currencies is the flat, empty case; but the sharp claim only needs the success-increment to vanish, while the bits/action price is positive. The two-currency line is exactly what makes "zero in one, positive in the other" coherent - and exactly what says you cannot pay the action price with success-currency cleverness. **Strain recorded:** the figures say the currencies are separate; they do not say the action price can be driven to zero at fixed budget.

### T3. At a fixed budget, the gap is the honest report of what the coarser description cannot hold

Fig 4 :27 "The transform between scales loses information, and that is the point."

Fig 4 :30-32 "So take the round trip and measure the gap. … The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

READING: "fixed polynomial size" fixes the coarser description. The $1/p$ is precisely the gap of the round trip at that resolution. The figure says the gap is *what the coarser description cannot hold* - i.e. it shrinks only by refining the description (spending size), not by a better argument at the same size. **This is the strongest Tether reading against (A) at fixed size.** Strain test: the line governs abstraction/concretisation between scales, and the size/error tradeoff is exactly such a transform. Supported.

### T4. The object is the joint, per slot, never an average

Fig 1 :19 "The residual is indexed by object slot, not aggregated."

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

READING: every known proof extracts one coordinate from the joint by an averaging/measure step; that aggregation *is* the $1/p$. A proof of (A) would need a per-slot extraction with no aggregation loss. **Supported.**

### T5. Underivable vs unreachable-at-budget - is the 1/p a wall or a budget limit?

Fig 8 :40-43 "Scope. These prove the metaframe underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

READING: this is the load-bearing distinction for X10. If the $1/p$ is merely *unreachable at this budget*, then (A) at fixed size is impossible by definition, but $1/p \to 0$ with growing size is available - which GNW95 already proves. If it is *underivable*, no amount of size helps and the target must change. The figures do not decide which; the World must (see T-triangulate). **GAP flagged to the World.**

### T6. More search at the same reach, or a new atom?

Fig 6 :49 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."

Fig 6 :53 "… searchers drawing on the same evidence are one searcher wearing many names. Independence decides whether more of them buy more search or only more spelling, which makes it the parameter rather than a caveat."

READING: if the sharp bound is in the closure and merely unfound, more analysis (same atoms) suffices; if it needs a new atom, only an import can move the wall. Since the black-box technique is one technique wearing many names (see World §3), this leans "new atom needed". **Supported.**

### T7. The whole versus the parts arranged - the figures do not force the sharp equality

Fig 13 :47 "If the whole carries a property neither part has, the whole is not the parts arranged."

READING: this is the decisive Tether line for the *truth* of (A)/(C). The sharp form $\alpha_2 = \alpha_1^2$ asserts the XOR whole *is* the parts arranged (carries no property beyond the product). Fig 13 :47 says that if the whole carries a property neither part has, that assertion is false. Together with Fig 12 :94 ("the arrangement is the substance") the figures lean **toward the bond having content** - i.e. toward the sharp equality being *false in general*, not merely unproved. Strain test: the line is about composition of kinds in the minimum set; used here only as the general principle "whole may exceed parts". **Supported as a principle; it does not by itself refute the sharp form.**

### T8. The limit cannot be self-certified; the witness is imported

Fig 14 :146-147 "… The complete statement is what is open; a collapse would be a composition holding both readings in one pass, and a completion its proven non-existence. The reading-composition is legal and unbounded, and its cost is the open question."

Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported."

READING: the cost of composing the two single-copy readings into a joint reading is *open* in the figures, and a bound on it cannot be certified from inside the same instrument. A proof that $1/p$ is removable, or that it is not, would be an import (a new technique / a counterexample), not more of the same averaging. **Supported.**

### T9. Independence is what makes agreement mean something, not what makes it multiply

Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence. … Independence is what makes agreement mean something."

Fig 2 :40-41 "Correlation has valence. disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool …"

READING: injectivity gives the two copies independent uniform preimages - maximal independence - which is the *best* case for a product law but does not force equality. Independence is a precondition, not the theorem. **Supported, not decisive.**

**Tether status.** The reading - "the XOR is one bonded term (Fig 12 :92-94) whose success-price and action-price are separate currencies (Fig 12 :125-126); at a fixed budget the additive term is the round-trip gap the coarser description cannot hold (Fig 4 :27-32); every known proof loses it to an averaging step (Fig 1 :22); whether it is a budget limit or a real wall is exactly the undecided underivable/unreachable split (Fig 8 :40-43); the sharp equality asserts the whole is the parts arranged, which Fig 13 :47 does not force; and the cost is explicitly open (Fig 14 :146-147)" - is supported across low-overlap figures. It is **triangulated** on: *the $1/p$ is an action/size-currency gap, and at fixed size the figures give no reason it should vanish.* It is **strained** on: *whether the bond's success-increment is exactly zero* (Fig 12 :101 flat-collapse vs Fig 12 :94 / Fig 13 :47 substance). The figures do **not** decide whether (A) is true - that is the GAP the World addresses.

---

## WORLD (opened and read sources only)

5 searches used (capped). Sources are read as returned text; where a PDF could not be fetched (`application/pdf` unsupported) I say so and quote only the search-returned passages, marked.

### 1. GNW95 state the target as the "dream XOR lemma" and name it open

Oded Goldreich, Noam Nisan, Avi Wigderson, *On Yao's XOR-Lemma*, ECCC TR95-050 (rev. 2010). Read: the slackness passage, the dream-XOR statement, and the hard-core Lemma 6.

- "Lemma 2 still contains some slackness; specifically, the closest one wants to get to the 'obvious' bound of δ^{(t)}(n) = δ(n)^{t(n)}, the more one losses in terms of the complexity bounds (i.e., bounds on circuit size). In particular, if one wishes to have s′(t(n)·n) = s(n)/poly(n), then one can only get a result for ε(n) = 1/poly(n) (i.e., get δ^{(t)}(n) = δ(n)^{t(n)} + 1/p(n), for any polynomial p). **We do not know how to remove this slackness. We even do not know if it can be reduced 'a little'** as follows."
- The "dream" instance they then state (quoted by Viola, §2 below): $f^{\oplus 2}$ has correlation $\le \epsilon^2 + 2^{-\log^2 n}$ with circuits of size $s/n^b$.

So **(A) at fixed polynomial size is exactly the dream XOR lemma** - additive $o(1)$ ($2^{-\log^2 n}$) at a fixed polynomial size loss ($s/n^b$). GNW95 name it open; they do not prove it.

### 2. Viola 2026 refutes the dream XOR lemma

Emanuele Viola, *Revisiting the XOR lemma* (merged with *The dream XOR lemma is false*), ECCC TR26-033, revision 1 (Aug 2026). Read via search-returned text of the PDF (the PDF itself could not be fetched here: `application/pdf` unsupported).

- Abstract: "**I refute the dream XOR lemma** conjecture as stated in a 1995 paper by Goldreich, Nisan, and Wigderson. The counterexample applies even to an XOR lemma for low-degree polynomials. I give new, very simple proofs of the XOR lemma which improve on the parameters of previous proofs. For example, the loss in circuit size is reduced quadratically."
- Theorem 1: "Let n and k be even and let S be a set of functions from [2]^n to [2]. There is f : [2]^n → [2] that has correlation ≤ 2^{−n/2}·c log(2^{n/2}·|S|) with any function in S, but f^{⊕k} has correlation ≥ (2^{−n/2})^{k/2} with a quadratic polynomial modulo 2 in kn variables."
- The instantiation: "To refute the dream XOR lemma let S be the functions computed by circuits of size n^a … We can apply Theorem 1 … and obtain f with correlation ε ≤ … but the correlation of f^{⊕2} with a circuit of size ca log n is ≥ n^{−10a}."

READING: taking $S$ = size-$n^a$ circuits, $f$ has correlation $\le \epsilon$ with every size-$n^a$ circuit, yet $f^{\oplus 2}$ has correlation $\ge \epsilon^{1+o(1)}$ (in fact $\gg \epsilon^2$) with a *quadratic polynomial* - a small circuit. So **(A), (B), (C) are all FALSE for general $f$** when the XOR-predictor is allowed to be a low-degree polynomial. Note $f$ here is $[2]^n \to [2]$ (a boolean function), so the injectivity question of the parent's OWF formulation does not apply to this statement as read; whether the counterexample survives under an injective (and one-way) presentation is not addressed in what I read.

### 3. GSV18: the slack cannot be removed by any black-box reduction

Ronen Shaltiel, *Is it possible to improve Yao's XOR lemma using reductions that exploit the efficiency of their oracle?*, ECCC TR20-094 (rev. 2023). Read: the abstract (Grinberg-Shaltiel-Viola FOCS 2018 was read only through this abstract, not opened).

- "Known proofs of this lemma cannot achieve ε = 1/k^{ω(1)}, and even for ε = 1/k, we do not know how to replace P/poly by AC⁰[parity]."
- "Grinberg, Shaltiel and Viola (FOCS 2018) (building on a sequence of earlier works) showed that these limitations **cannot be circumvented by black-box reductions**."
- This paper "extend[s] the previous limitations … to several types of class reductions, giving evidence that class reductions cannot yield the desired improvements."

READING: a proof that removes the slack (even to $\epsilon = 1/k^{\omega(1)}$) **cannot be black-box**. This is the reduction-level analogue of the parent's "non-black-box in the exponential regime", here already in the polynomial-hardness regime.

### 4. Arora-Barak: the mixture decomposition is where the slack is created

Sanjeev Arora, Boaz Barak, *Computational Complexity: A Modern Approach*, Ch. 19 §19.1. Read: Theorem 19.2 and the $k=2$ proof.

- Theorem 19.2: "if ε > 2(1−δ)^k then H^{1/2+ε}_{avg}(f^{⊕k}) ≥ ε²/(400n) · H^{1−δ}_{avg}(f)."
- The mixture: "Pr[C(X)=f^{⊕k}(X)] ≤ (1−δ)^k + ½ + (1−δ)^k" - the extracted coordinate is bounded by the total mixture weight.

READING: the proof gets $(1-\delta)^2$, not $(1-2\delta)^2 = \alpha_1^2$. The gap $(1-\delta)^2 - (1-2\delta)^2 = 2\delta - 3\delta^2$ is the slack, born in the averaging step (T4).

### 5. O'Donnell and Rubinfeld notes: the same $(1-\delta)^k$ vs $(1-2\delta)^k$ gap, and the approach is tight

Ryan O'Donnell (scribe Eric Blais), *Hardness amplification*, CMU 15-859 notes, Lecture 17, 2007. Read: Theorem 3.1 and the tightness remark.

- Theorem 3.1: "If g is (1−ε)-hard for size s, then h = g(x^1)···g(x^n) is ½ + (1−ε)^n + γ-hard for size Ω(γ²log(1/εγ))·s."
- "Remark 1.4 The theorem is essentially tight."

Ronitt Rubinfeld, *Hardness amplification* notes (MIT), read: the XOR lemma proof. "note the similarity between the ½−(ε′+(1−δ)^k) term in Theorem 5 and the ½+(1−2δ)^k term in this equation. (We can think of the ε′ term … as noise.)"

READING: $(1-\delta)^k$ is what is proved; $(1-2\delta)^k$ is the information-theoretic optimum; the difference is exactly the additive noise term. "Essentially tight" means the noise-stability approach cannot close it.

### 6. IJKW10: optimal only up to constant factors

Russell Impagliazzo, Ragesh Jaiswal, Valentine Kabanets, Avi Wigderson, *Uniform Direct Product Theorems: Simplified, Optimized, and Derandomized*, SIAM J. Comput. 39(4), 2010 (ECCC TR08-079). Read: abstract.

- "The parameters achieved by our list-decoding algorithm are information-theoretically optimal (to within constant factors). In particular, the list size is O(1/ε), which matches the list size lower bound … (up to a constant factor)."

READING: even the optimal list-decoding view carries a constant-factor slack; it does not remove the additive term.

---

## TRIANGULATE

Per sub-question. Figures' verdict first, then the World, then the mark. Kept per regime and per injectivity.

### Q1 - What "remove the 1/p" means and at what size

**Statement.** With $\alpha_k$ the correlation advantage, the target family is (A) $\alpha_2 \le \alpha_1^2 + o(1)$ at $s'=s/\mathrm{poly}(n)$, (B) $\alpha_2 \le (1+o(1))\alpha_1^2$, (C) $\alpha_2 \le \alpha_1^2$; the lower bound $\alpha_2 \ge \alpha_1^2$ always holds, so (C) is equality. **(A) at fixed polynomial size is verbatim GNW95's "dream XOR lemma"** ($\epsilon^2 + 2^{-\log^2 n}$ at size $s/n^b$).

Tether: one bonded term (Fig 12 :92-93), the $1/p$ in the action/size currency (Fig 12 :125-126), the object is the joint not the average (Fig 1 :19). World: GNW95's "obvious bound" is $\delta^t=\alpha_1^2$; the dream form is the fixed-size version. **Corroborates on shape.**

### Q2 - What is known; is there any o(1) version

- $\alpha_2 \le \alpha_1^2 + 1/p$ at $s/\mathrm{poly}(n,p)$: **HELD** (GNW95, Levin).
- Quadratic improvement of the size loss at the same additive error: **HELD but weaker** (Viola 2026: "the loss in circuit size is reduced quadratically").
- An $o(1)$ *additive* version at fixed polynomial size for general $f$: **NO**. Viola 2026 refutes the dream XOR lemma. So there is no $o(1)$ version at fixed size in general.
- For injective / one-way $f$: **OPEN** - nothing I opened decides it.

Tether: underivable vs unreachable undecided (Fig 8 :40-43). World: false in general, open injectively. **UNREACHABLE in general; OWED injectively.**

### Q3 - The obstruction: why does 1/p appear

Three descriptions, one obstruction:

1. **Averaging/mixture** (Arora-Barak 19.2, O'Donnell 3.1, Rubinfeld): the joint is a mixture over which coordinates land in the hard-core set; the weights sum to $<1$, so extracting one coordinate loses a factor. Proved $(1-\delta)^2$, optimum $(1-2\delta)^2$. This is Fig 1 :22 exactly.
2. **Measure estimation** (Levin's proof in GNW95): locating the heavy coordinate has estimation error $1/p$ unless the reduction runs $\mathrm{poly}(1/\epsilon)$.
3. **Size/error tradeoff at a fixed budget**: to squeeze $1/p \to 0$ you spend $\mathrm{poly}(n,p)$; at a *fixed* size the round-trip gap is what the coarser description cannot hold (Fig 4 :27-32).

And Viola 2026 shows the obstruction is not just the proof: there are $f$ for which $f^{\oplus 2}$ genuinely carries correlation beyond $\epsilon^2$ (witnessed by a quadratic polynomial). That is Fig 13 :47 - the whole *does* carry a property neither part has. Tether: two currencies (Fig 12 :125-126); World: mixture loss $+$ a real counterexample. **Corroborates the source of the slack; the counterexample shows it is sometimes a real wall, not only a proof artifact.**

### Q4 - Would a proof be black-box? Does it need injectivity

**Black-box.** No. GSV18 (via Shaltiel TR20-094) show black-box reductions cannot even reach $\epsilon = 1/k^{\omega(1)}$; class reductions are also limited. So any proof removing the slack must be non-black-box. Tether: one technique wearing many names (Fig 6 :53); the witness is imported (Fig 14 :152). **Corroborates.**

**Injectivity.** In the OWF/hardcore formulation, injectivity of $f$ is a restriction the XOR lemma does not otherwise impose. Two cases:
- If $f$ is injective *and efficiently invertible* (e.g. a permutation that is not one-way), the predictor can recover $x$ from $f(x)$, so $\alpha_1,\alpha_2$ coincide with the general XOR lemma for the boolean function $h$ - and Viola's counterexample applies. So injectivity alone does not save (A).
- If $f$ is injective *and one-way* (a one-way permutation), a size-$s$ predictor cannot invert, so it genuinely differs from the general setting - and this is **OPEN**. The parent's DreamXOR (BIKSW 2022, non-injective, under iO) is a different, weaker counterexample and was not re-opened.

### Q5 - The smallest further piece

After this loop, "remove the $1/p$" is **not** the smallest piece any more: in general it is refuted, and by GSV18 no black-box proof can reach it. The smallest pieces that remain:

1. **An injective-OWF counterexample or an injective-OWF proof** for $(1+o(1))\alpha_1^2$ - this is the true open atom, and it is smaller than full (A) because it is one regime (injective, exponential) and one normalization.
2. **A non-black-box reduction reaching $\epsilon = 1/k^{\omega(1)}$** (the GSV18 barrier is exactly here).
3. For the CRH rung, the parent's **X8** ($\alpha_2 \le \alpha_1\cdot 2^{-\omega(\log n)}$ for a $2^{-n}$-hard permutation) - which needs only a *super-polynomial* gain, not the full removal.

---

## THE LEGO LIST

Narrowed to the smallest pieces. Per object, per regime, per injectivity, never averaged.

| # | Piece | State | Governed by |
|---|---|---|---|
| S1 | (A) $\alpha_2 \le \alpha_1^2 + o(1)$ at fixed poly size | **STATED** (= GNW95 dream XOR) | Fig 12 :125-126 |
| S2 | (B) $\alpha_2 \le (1+o(1))\alpha_1^2$ | **STATED** (stronger than A) | Fig 4 :30-32 |
| S3 | (C) $\alpha_2 \le \alpha_1^2$ | **STATED** (= since $\ge$) | Fig 13 :47 |
| S4 | Lower bound $\alpha_2 \ge \alpha_1^2$ | **HELD** | Fig 2 :31 |
| S5 | $\alpha_2 \le \alpha_1^2 + 1/p$, $s'=s/\mathrm{poly}(n,p)$ | **HELD** (GNW95 Levin) | Fig 12 :125-126 |
| S6 | Quadratic size-loss improvement at the same additive error | **HELD but weaker** (Viola 2026) | Fig 12 :99-101 |
| S7 | (A)/(B)/(C) for *general* $f$ | **UNREACHABLE** - dream XOR refuted (Viola 2026, quadratic-polynomial witness) | Fig 13 :47; Fig 8 :40-43 |
| S8 | Remove the slack by a *black-box* reduction | **UNREACHABLE** (GSV18; class reductions limited, Shaltiel) | Fig 6 :53; Fig 14 :152 |
| S9 | (A)/(B) for *injective, efficiently-invertible* $f$ | **UNREACHABLE** - reduces to S7 | Fig 8 :40-43 |
| S10 | (A)/(B)/(C) for *injective one-way* $f$ (permutations) | **OWED** (mint named: *injective sharp t=2 XOR*) | Fig 8 :40-43; Fig 14 :146-147 |
| S11 | Is the $1/p$ a budget limit or a real wall? | **ANSWERED in general: real wall** (Viola counterexample); **OPEN injectively** | Fig 8 :40-43 |
| S12 | Non-black-box reduction reaching $\epsilon=1/k^{\omega(1)}$ | **OWED** | Fig 14 :152 |
| S13 | X8: $\alpha_2 \le \alpha_1\cdot 2^{-\omega(\log n)}$ for a $2^{-n}$-hard permutation | **OWED** - smallest sufficient for CRH | Fig 7 :26 |

**One sentence:** the two copies are one bonded term over independent slots (Fig 12 :92-93; Fig 2 :31); the $1/p$ is an action/size-currency gap that at a fixed budget is the round-trip loss of a coarse description (Fig 4 :27-32), lost in every known proof to an averaging step (Fig 1 :22); in general the additive slack **cannot** be pushed to $o(1)$ at fixed size - Viola 2026 refutes the dream XOR lemma with a quadratic-polynomial witness, which is Fig 13 :47's "the whole carries a property neither part has" - and no black-box reduction can do it (GSV18); the only open atom left is the injective one-way case.

---

## VERDICT

**Q1 - precise.** The target family is (A) $\alpha_2 \le \alpha_1^2 + o(1)$ at $s'=s/\mathrm{poly}(n)$, (B) $(1+o(1))\alpha_1^2$, (C) $\alpha_1^2$; with $\alpha_k$ the correlation advantage and $\alpha_2 \ge \alpha_1^2$ always. **(A) at fixed polynomial size is exactly GNW95's "dream XOR lemma".**

**Q2 - known / is there an o(1) version?** Best proved is $\alpha_2 \le \alpha_1^2 + 1/p$ at $s/\mathrm{poly}(n,p)$ (GNW95). There is **no** $o(1)$ version at fixed polynomial size for general $f$: **Viola 2026 refutes the dream XOR lemma.** For injective one-way $f$: **open**.

**Q3 - obstruction.** The mixture/averaging step (extracting one coordinate loses a factor: proved $(1-\delta)^2$ vs optimum $(1-2\delta)^2$), the measure-estimation error, and the size/error tradeoff at a fixed budget. In general it is more than a proof artifact: some $f$ genuinely have $f^{\oplus 2}$ correlation exceeding $\epsilon^2$ (a quadratic-polynomial witness).

**Q4 - black-box? injectivity?** No black-box proof can remove the slack (GSV18; class reductions limited). Injectivity alone does not help when $f$ is efficiently invertible; for injective *one-way* $f$ the question is open and is the only surviving case.

**Q5 - smallest further piece.** The injective one-way atom (S10) - or, for the CRH rung, the weaker X8 (S13), which needs only a super-polynomial gain.

**The Tether's own verdict.** At a fixed size the $1/p$ is the gap a coarser description cannot hold (Fig 4 :30-32), paid in a currency that does not convert into success (Fig 12 :125-126); the sharp equality would assert the whole is the parts arranged, which Fig 13 :47 explicitly does not guarantee. The figures therefore do not promise (A), and the World confirms it is false in general. The mint is **UNREACHABLE for general $f$** and **OWED for injective one-way $f$**.

**Answer to the literal question.** *Can $\alpha_2 \le \alpha_1^2 + 1/p$ be improved to $\alpha_2 \le \alpha_1^2 + o(1)$ at fixed polynomial size, or to exactly $\alpha_1^2$?* **Not for general $f$**: even the $o(1)$ additive form at fixed size (the dream XOR lemma) is false (Viola 2026), and no black-box reduction can do better than a power of the error (GSV18). **For injective one-way $f$: unknown** - the best proved bound remains $\alpha_2 \le \alpha_1^2 + 1/p$.

**Reversal conditions** (each would reverse the current reading):

- An injective (one-way) counterexample with $\alpha_2 \ge \alpha_1^{1+o(1)}$ would refute the sharp form even injectively and kill the XOR route to the CRH rung; an injective proof of (B) would make X10 and X7 HELD and, with GL and HL18, collapse the CRH rung.
- A proof that the quadratic-polynomial witness of Viola 2026 can be made injective and one-way would move S10 from OWED to UNREACHABLE.
- A non-black-box reduction reaching $\epsilon = 1/k^{\omega(1)}$ would overturn the GSV18 barrier's practical force (it would not refute GSV18, but would change what is reachable).
- A proof that $\alpha_2 = \alpha_1$ exactly for some injective family would make the bond carry everything - the opposite extreme from the flat case.

**Cost if wrong:** effort spent on an atom that, in general, is refuted and, injectively, may be an import that does not exist. **Undoable:** yes - every piece is priced and separable; nothing here is banked as proved.

---

## SOURCES

**Figures.** `watson/FIGURES_TEXT.md` (Fig N :line). Used: Fig 1 :19, :22, :42; Fig 2 :31, :40-41; Fig 4 :27, :30-32; Fig 6 :49, :53; Fig 7 :26; Fig 8 :40-43; Fig 12 :92-94, :99-101, :125-126; Fig 13 :47; Fig 14 :146-147, :152.

**Parent loop (read, not re-derived).** `PvNP-Lean/papers/loop_sharp_xor.md` - X1-X11, the bracket $\alpha_1^2 \le \alpha_2 \le \alpha_1$, and the DreamXOR/HL18 context. DreamXOR (BIKSW, ITC 2022) and HL18 were **not reopened** here.

**World (opened and read in this loop - text as returned).**

- Oded Goldreich, Noam Nisan, Avi Wigderson, *On Yao's XOR-Lemma*, ECCC TR95-050 (rev. 2010). Read via search-returned text of the PDF (the PDF itself could not be fetched: `application/pdf` unsupported). The slackness passage, the dream-XOR statement, hard-core Lemma 6.
- Emanuele Viola, *Revisiting the XOR lemma* (merged with *The dream XOR lemma is false*), ECCC TR26-033, rev. 1, 2026. Read via search-returned text of the PDF (PDF fetch unsupported). Abstract and Theorem 1 quoted verbatim.
- Ronen Shaltiel, *Is it possible to improve Yao's XOR lemma using reductions that exploit the efficiency of their oracle?*, ECCC TR20-094 (rev. 2023). Read: the abstract. Grinberg-Shaltiel-Viola (FOCS 2018) is cited **through this abstract only**, not opened.
- Sanjeev Arora, Boaz Barak, *Computational Complexity: A Modern Approach*, Ch. 19 §19.1. Read: Theorem 19.2 and the $k=2$ mixture proof.
- Ryan O'Donnell (scribe Eric Blais), *Hardness amplification*, CMU 15-859 notes, Lecture 17, 2007. Read: Theorem 3.1 and Remark 1.4 ("essentially tight").
- Ronitt Rubinfeld, *Hardness amplification* lecture notes (MIT). Read: the XOR-lemma proof and the $(1-\delta)^k$ vs $(1-2\delta)^k$ comparison.
- Russell Impagliazzo, Ragesh Jaiswal, Valentine Kabanets, Avi Wigderson, *Uniform Direct Product Theorems: Simplified, Optimized, and Derandomized*, SIAM J. Comput. 39(4), 2010 (ECCC TR08-079). Read: the abstract (optimality up to constant factors).

**Used only through the parent loop, not opened here (not a verdict source).** Holmgren-Lombardi FOCS 2018; Badrinarayanan-Ishai-Khurana-Sahai-Wichs ITC 2022 (DreamXOR); Goldreich-Levin STOC 1989; Yao FOCS 1982; Impagliazzo's hard-core lemma (1995).
