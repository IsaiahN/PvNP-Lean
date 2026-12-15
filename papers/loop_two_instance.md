# The two-instance inequality for one-way permutations

Read-only WATSON-Tether loop. No P vs NP claim is made or implied, and no lower bound against any circuit class is attempted (route-ceiling). The only lower bounds quoted are lower bounds on classes of *reductions* (Lin-Trevisan-Wee 2005; the reduction-efficiency observation of Dodis-Jain-Moran-Wichs 2012), not on circuits. The Tether half was run against `watson/FIGURES_TEXT.md` (cited `Fig N :line`); the World half against sources I opened and read in this loop. Each domain and each hardness regime is read separately; nothing is averaged across functions, regimes or rungs.

Seat header (compact):

```
DECIDES:     if the 2-fold batch is optimally hard (ε₂ ≤ O(δ²)) -> the OWPF-from-OWP mint is HELD and, with HL18, the CRH rung collapses;
             if a OWP exists with ε₂ = δ^{1-o(1)} -> the mint is UNREACHABLE and HL18's permutation program dies.
HOURS:       one loop; the World half costs 5 searches (capped) plus 6 opened documents.
PRIOR CASE:  loop_owpf_owp.md - OWPF-from-OWP OWED; weak->strong for permutations HELD nearly tight black-box (LTW05/GIL+90); smallest live piece named: the two-instance inequality.
ANALOGUE:    two independent instruments pointed at the same field (Fig 2 :31): their readings are independent, but a joint reading that is right more often than the product of the two marginals would be a shared evidence pool - exactly what injectivity forbids and what the inequality must rule out.
LIMIT:       at k = 2 the batch event is ONE term under S2 (Fig 12 :92-94); the limit case is k growing: the direct product route only reaches δ^k at k ~ (1/δ) log(1/ε) copies (LTW05), so k = 2 is the far end from what repetition proves.
```

---

## QUESTION

The OWPF-from-OWP loop (`papers/loop_owpf_owp.md`) found OWPF-from-OWP **OWED**, with the weak->strong leg already nearly optimal black-box for permutations (LTW05 Theorem 1) and the *optimal batch product* leg untouched. It named the **two-instance inequality** as the smallest live piece. This loop runs that piece down.

**The inequality (sub-question 1), stated with all quantifiers.**

Let $f=\{f_n\}$, $f_n:\{0,1\}^n\to\{0,1\}^n$, be a permutation family with a $\mathrm{poly}(n)$-size circuit. Write $U_n$ for the uniform distribution on $\{0,1\}^n$.

*Single-instance hardness at $(s,\delta)$:*
$$\tag{H1}\forall A,\ |A|\le s(n):\quad \Pr_{x\leftarrow U_n}\big[A(f_n(x))=x\big]\le \delta(n).$$
Because $f_n$ is a permutation this equals $\Pr_{y\leftarrow U_n}[A(y)=f_n^{-1}(y)]\le\delta(n)$.

*Two-instance (batch) hardness at $(s',\varepsilon_2)$:*
$$\tag{H2}\forall B,\ |B|\le s'(n):\quad \Pr_{x_1,x_2\leftarrow U_n}\big[B(f_n(x_1),f_n(x_2))=(x_1,x_2)\big]\le \varepsilon_2(n).$$
The two challenges $y_i=f_n(x_i)$ are independent uniform, and the preimages are independent uniform.

*The two-instance inequality:*
$$\boxed{\ \exists c>0\ \forall f,s,\delta:\quad (H1)\ \Longrightarrow\ \exists s'=\frac{s}{\mathrm{poly}(n,1/\delta)}:\quad (H2)\ \text{at}\ \varepsilon_2=c\,\delta^2.\ }$$
In words: if no size-$s$ circuit inverts one challenge with probability above $\delta$, then no size-$s'$ circuit inverts *both* independent challenges with probability above a constant times $\delta^2$. The size loss $s'$ is part of the statement, not a detail.

In HL18's normalization: a $k$-OWPF is $(s,\delta)$-secure if every size-$s$ circuit inverts all $k$ challenges with probability at most $O(\delta)$, and the underlying single function is $\delta^{1/k}$-secure. At $k=2$ the inequality says a $(s,\delta_f)$-hard injective $f$ gives a $(s',O(\delta_f^2))$-secure 2-OWPF. HL18's target is $2^{-n-\omega(\log n)}$; since for a permutation $\delta_f\ge 2^{-n}$ (guessing), $\delta_f^2\ge 2^{-2n}$, so the target $2^{-n-\omega(\log n)}$ is **weaker** than the inequality whenever $\delta_f\le 2^{-n/2-\omega(\log n)/2}$ - in particular for exponentially hard permutations.

Sub-questions: (2) is it known, and what do IJKW10 / LTW05 / the XOR lemma give at $k=2$; (3) the best known bound for $f\times f$ both challenges; (4) what a proof would need and whether it would be black-box; (5) the smallest further piece.

---

## DOMAIN CENSUS

**R: the residual between the elementary two-instance bracket and the optimal-product claim.** The bracket is $\delta^2\le\varepsilon_2\le\delta$; the claim is that the top meets the bottom up to a constant.

- **arity 3**: (the permutation $f$, the repetition count $k=2$, the reduction/technique class). A fourth slot - the *hardness regime* (polynomial $\delta\ge1/\mathrm{poly}$ vs exponential $\delta=2^{-\Omega(n)}$) - is kept explicit because the two regimes are decided by different sources and must not be averaged.
- **symmetry**: the *batch event* is symmetric under $\mathbb S_2$ (swap the two challenges): $2!$ spellings, one term (Fig 12 :92-94). But the *inequality* is asymmetric ($\le$, not $=$), and so is any reduction that must name one coordinate to extract a single inverter - the coordinate choice is the bond that must not be charged twice. $f\times f$ is symmetric in its two coordinates; the reduction to one instance breaks that symmetry.
- **scale**: one reading per (permutation family, regime, technique). A family is a family, a reduction is a class. Readings are kept per object, never averaged (Fig 1 :19, :42).

**Domains by actors / currency / anchor** (one line each, then ordered by dependency):

| domain | actors | currency | anchor |
|---|---|---|---|
| D1 the primitive | a OWP $f$, its injectivity, its single-inversion hardness $\delta$ | inversion probability | the oracle world (a uniform challenge $y$) |
| D2 the two instances | two independent uniform challenges, the product distribution, the $\mathbb S_2$ symmetry | $\delta^2$, $k=2$ | the product experiment |
| D3 the batch adversary | circuit $B$, size $s'$, batch success $\varepsilon_2$ | actions (runs of $B$), bits (description of $B$) | $B$'s input-output relation |
| D4 the reduction / proof | GL decoding, XOR lemma, direct product, hard-core lemma; query count $q$, size loss, additive slack $1/p$ | reduction efficiency / loss | the ground (a proof) |
| D5 the verdict | OWPF exists, CRH, Simon bypass | - | the ground, which does not update |

Order by dependency: primitive -> two instances -> adversary -> reduction -> verdict.

---

## TETHER (primary)

### 1. The two instances are independent instruments, and independence is what makes a joint reading mean anything

Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are. Independence is what makes agreement mean something."

Fig 2 :42 "Buy independence in proportion to the cost of being wrong."

READING: for a permutation the two challenges are independent by construction - distinct uniform points, distinct preimages, no shared evidence (this is the same line the OWPF-from-OWP loop used). So the two-instance event is a joint reading of two genuinely independent instruments, which is the best case for a product law. The cost of being wrong here is the CRH rung (Fig 2 :42), so independence is worth buying in full. What the figure does **not** say is that independent instruments *must* multiply: independence makes agreement meaningful, it does not force the joint success to equal the product. Strain test: the line governs whether two frames are really two; it does not govern the arithmetic of their joint success. Supported, not decisive.

### 2. Repetition is more search at the same reach, and the closure does not change

Fig 6 :49 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."

Fig 6 :50 "Fails by spending budget on a region already swept. Distribute the search, and keep the searchers independent."

Fig 6 :53 "And it inherits Figure 8's condition directly: searchers drawing on the same evidence are one searcher wearing many names. Independence decides whether more of them buy more search or only more spelling, which makes it the parameter rather than a caveat."

READING: $f\times f$ is more search within the same reach; it adds no atom. For a permutation the searchers are maximally independent, so repetition is honest more-search and should buy search, not spelling. But "more search at the same reach" also says the *closure* does not change: at $k=2$ you have visited one more region, not acquired a new atom. So this line supports the inequality being *plausible* (independent searchers) and simultaneously says repetition alone will not mint it if it is a new atom. It does not decide which.

### 3. The batch event is one bonded term, not two ingredients

Fig 12 :92-93 "Symmetry is what decides whether an arrangement is a new thing. Under a symmetric bond, k operands have k! spellings and one term, so a code that charges for the sequence overcharges by log₂(k!) while the bond term undercharges. Both wrong, in opposite directions, and only one is usually noticed."

Fig 12 :94 "The arrangement is the substance."

READING: at $k=2$ the batch event has $2!=2$ spellings and one term. The "flat formula" that writes the joint success as $\delta\cdot\delta$ (two ingredients, no bond) is the *undercharging* collapse; the "ordered sequence" that charges the two inversions separately is the *overcharging* collapse. The correct object is the single bonded term. This is the Tether's exact content for the inequality: the inequality is a claim about the *bond* between the two inversions, and a proof must price it rather than assume it away. The figure says the arrangement is the substance; it does not say the arrangement is free.

### 4. A bond costs what it could have been - the inequality is a claim that the price is a constant

Fig 12 :99 "A bond costs what it could have been, and nothing more."

Fig 12 :101 "A bond that costs nothing is a bond that carries nothing, which is the flat case."

Fig 12 :42-44 "|φ| = (k+1)·log₂(|atoms|+1) + (k−1)·log₂(|bonds|)" ... "one bond type costs nothing; seven cost 2.8 bits each" ... "→ the arrangement is priced or it is free".

READING: with $|bonds|=8$ (Operators table :92) and $k=2$ the bond term is $1\cdot\log_2 8=3$ bits over the ingredients. The two-instance inequality asserts that this bond's price in the *success* currency is at most a constant factor - not that it is zero. Independently solving pays $\delta^2$ (the ingredients) and the inequality says the bond adds at most $O(1)$ times that. Fig 12 :101 warns that a proof claiming the bond is exactly free is the flat case; the inequality is the weaker, priced claim. The figures do not decide whether the price is a constant - that is the residual.

### 5. Per slot, never aggregated; no self-scoring

Fig 1 :19 "The residual is indexed by object slot, not aggregated."

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

Fig 1 :27 "A frame cannot score itself with a quantity it also produces."

READING: $\varepsilon_2$ is the joint event over two slots. A proof that bounds the *average* success over the two coordinates, or the expected number inverted, is exactly the aggregation the figure forbids: the joint can be far below the average. And a proof that certifies the batch hardness from the primitive's own advantage is the self-scoring collapse. This rules out a family of would-be proofs (marginal/averaging arguments) and says the object is the joint.

### 6. Progress per handoff needs both factors

Fig 7 :26 "progress per handoff: R = h² × S"

Fig 7 :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced."

Fig 7 :37-39 "Progress per handoff has two factors. Zero either and the chain runs in place: the bracket's fidelity across the handoff / the ground's pressure on the room."

READING: at $k=2$ there is one handoff. The bracket's fidelity $h^2$ is high (the instances differ, independence holds); the ground's pressure $S$ - a proof that the joint is at $\delta^2$ - is exactly what is missing. So the chain travels but does not close: the failure is on the $S$ factor, not on $h^2$. Strain test: this line is about chains of rooms, not about probability bounds; it locates *which* factor is missing, which is what I use it for.

### 7. Settling is necessary and not sufficient

Fig 5 :70 "A term is settled when the ground pays for it. A term is usable when something can compose over it. Those are two conditions and this figure names one."

Fig 5 :71 "Whether a settled term can be composed over is a fact about how it composes, not about what it paid."

READING: even a correct proof of the two-instance inequality would have to show the resulting OWPF *composes* with HL18's CRH construction - a separate condition. Keep the two apart: proved is not usable.

### 8. Underivable vs unreachable at budget - the load-bearing gap

Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."

Fig 8 :40-41 "Scope. These prove the metaframe underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."

Fig 8 :42 "Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

READING: if the optimal-product atom is already in the permutation's closure and merely unfound, more search ($k$ larger, better analysis) is the remedy; if it is underivable, it must be imported. The figures say these issue different instructions and do not decide which case holds. This is the GAP.

### 9. Two currencies, and they do not add

Fig 12 :125 "A composition costs in two currencies, and they do not add."

Fig 12 :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them and will not notice the shortfall."

Fig 12 :130 "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."

READING: a proof of the inequality must pay in **bits** (the description of the reduction) and in **actions** (the number of runs of the batch adversary). The known routes pay bits but are stopped by actions: the dream XOR slack $1/p$ and the $\mathrm{poly}(1/\delta)$ blowup are action costs. The figure says not to collapse the two into one efficiency figure - which is why "the reduction is efficient" is not one question.

**Tether status:** the reading - "the two instances are independent instruments (Fig 2 :31, :42); repetition is independence-gated more-search that adds no atom (Fig 6 :49-54, :21-24); the batch event is ONE bonded term under $\mathbb S_2$ whose bond must be priced (Fig 12 :92-94, :99-101, :42-44); the object is the joint, never an average (Fig 1 :19, :22, :27); one handoff with $h^2$ high and $S$ missing (Fig 7 :26, :36-39); settling is not usability (Fig 5 :70-71); underivable-vs-unreachable undecided (Fig 8 :32, :40-43); bits and actions do not add (Fig 12 :125-130)" - is supported across low-overlap figures (Fig 1, 2, 5, 6, 7, 8, 12). It is **triangulated** on: *the object is the joint bonded term over independent slots*, and *the proof cost has two non-additive currencies*. What the figures do **not** say is whether the bond's success-price is a constant (the inequality) or whether the atom is in the closure - a **GAP** the world must address.

---

## WORLD (secondary, opened and read sources only)

Opened and read in this loop: the full text (PDF, text-extracted) of LTW05, IJKW10, GNW95, DJMW12 and Badrinarayanan-Ishai-Khurana-Sahai-Wichs (DreamXOR, ITC 2022); the abstract HTML page of HL18. The HL18 and LTW05 PDFs were fetched to disk and extracted; the HL18 PDF itself returned 403, so only its abstract page is read. Goldreich-Levin was **not** opened here; it is used only through the derivation marked below.

### 1. The named target - Holmgren, Lombardi (FOCS 2018)

Read: abstract page of [ePrint 2018/385](https://eprint.iacr.org/2018/385) (PDF blocked, 403).

- "our security notion requires that every polynomial time algorithm has at most $2^{-n-\omega(\log(n))}$ probability of inverting two independent challenges."
- "More generally, we consider the problem of simultaneously inverting $k$ functions $f_1,\ldots,f_k$, which we say constitute a 'one-way product function' (OWPF)."
- "proving (with necessarily non-black-box techniques) that parallel repetition amplifies the hardness of specific one-way functions -- for example, all one-way permutations -- suffices to directly bypass Simon's impossibility result."

What this establishes: the two-instance event is the definition of 2-OWPF, the target is $2^{-n-\omega(\log n)}$, all one-way permutations are the named surviving case, and the authors assert the proof must be non-black-box. It does **not** prove the inequality - it names it open.

### 2. The direct-product yardstick - Lin, Trevisan, Wee (TCC 2005)

Read: full text of [LTW05 PDF](https://lucatrevisan.github.io/pubs/LTW05.pdf), text-extracted.

- "The 'direct product' construction is a simple approach to prove amplification of hardness results. Given a weak one-way function $f()$ we define a new function $f'()$ as $f'(x_1,x_2,\ldots,x_{q(n)})=(f(x_1),f(x_2),\ldots,f(x_{q(n)}))$, where $q(n)$ is a polynomial." ... "Furthermore, if $f()$ is a permutation then $f'()$ is a permutation."
- "In comparison, the direct product construction has $q = O(\frac1\delta \log\frac1\epsilon)$, which is tight, but $\ell = nq$."
- Theorem 1: "Let $F^{(\cdot)}$ be a fully black-box construction of $\epsilon(n)$-secure functions from $(1-\delta(n))$-secure permutations ... Then $q \ge \Omega(\frac1\delta\log\frac1\epsilon)$ and $\ell \ge n - O(\log q) + \Omega(\log\frac1\epsilon)$."
- "For one-way permutations, we do have a security-preserving construction due to Goldreich et al. [GIL+90] based on random walks on expanders."

At $k=2$: the direct product needs $q=O(\frac1\delta\log\frac1\epsilon)$ copies to reach $\epsilon$-security, so with $q=2$ one gets only $\epsilon=e^{-\Omega(\delta_{\mathrm{gap}})}$ where $\delta_{\mathrm{gap}}=1-\delta$ is the weak-OWF gap - a bound that improves on trivial only when the single-instance hardness is close to $1$. Theorem 1 says the $q$ is tight for fully black-box reductions: at $q=2$ you cannot reach exponential $\epsilon$ by this route. That is a lower bound on *reductions*, not on circuits, and not a refutation of the inequality.

### 3. The optimal direct product theorem - Impagliazzo, Jaiswal, Kabanets, Wigderson (SICOMP 2010)

Read: full text of [IJKW10 PDF](https://cseweb.ucsd.edu/~russell/siam.pdf), text-extracted.

- Abstract: "Given a circuit $C$ that computes $f^k$ on at least $\epsilon$ fraction of inputs, the algorithm $A$ outputs with probability at least $3/4$ a list of $O(1/\epsilon)$ circuits such that at least one of the circuits on the list computes $f$ on more than $1-\delta'$ fraction of inputs, for $\delta' = O((\log 1/\epsilon)/k)$."
- Theorem 1.1: "if $f$ is $\delta$-hard for $\mathrm{BPTIME}(t)/\!/_{\log t}$, then $f^k$ is $(1-\epsilon)$-hard for $\mathrm{BPTIME}(t^{1/c})/\!/_{(1/c)\log t}$", under $\epsilon \le e^{-\delta k/c}$ and $\epsilon > t^{-1/c}$.
- Remark 1.3: "If a function $f$ is computable on at most $1-\delta$ fraction of inputs by some circuit, then using $k$ (independent) copies of that circuit we can compute $f^k$ on $(1-\delta)^k \ge e^{-\delta k}$ fraction of input $k$-tuples. Theorem 1.2 shows that this is the best possible, up to a constant factor $c$."

At $k=2$: a 2-batch solver with success $\epsilon$ yields a list of $O(1/\epsilon)$ circuits one of which inverts $f$ with success $1-O(\log(1/\epsilon))$. If $f$ is $(s,\delta)$-hard this forces $1-O(\log(1/\epsilon))\le\delta$, i.e. $\epsilon\le e^{-\Omega(1-\delta)}$ - exactly the weak-OWF regime, and nothing for small $\delta$. Note: Theorem 1.1 is stated for Boolean $f$; the inversion case is the arbitrary-range instance that their framework (Definition 1.4, intersection codes) is built for, so I apply the *framework*, not the Boolean statement verbatim.

### 4. The XOR lemma and its slack - Goldreich, Nisan, Wigderson (ECCC TR95-050)

Read: full text of [GNW95 PDF](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/GNW95/GNW95.pdf), text-extracted (Levin's version, Lemma 2; the dream version, Lemma 3).

- "Lemma 2 still contains some slackness; specifically, the closest one wants to get to the 'obvious' bound of $\epsilon_t(n)=\epsilon_0(n)^{t(n)}$, the more one losses in terms of the complexity bounds (i.e., bounds on circuit size). In particular, if one insists on having $s'(t(n)\cdot n)=s(n)/\mathrm{poly}(n)$ then one only gets a result only for $\epsilon(n)=1/\mathrm{poly}(n)$ (i.e., $\epsilon_t(n)=\epsilon_0(n)^{t(n)}+1/p(n)$, for any polynomial $p$). We do not know how to remove this slackness."
- "Lemma 3 (XOR Lemma - dream version - a conjecture): For some fixed negligible function $\nu$ ... Yao's version holds with $\epsilon^{(t)}(n)=\nu$".

At $k=2$: the known XOR lemma gives $\alpha_2\le\alpha_1^2+1/p$ for every polynomial $p$, with a circuit-size loss $\mathrm{poly}(n,p)$; the dream version (no slack) is a conjecture, and the next source refutes it in general.

### 5. The counterexamples and the reduction-efficiency barrier - Dodis, Jain, Moran, Wichs (TCC 2012)

Read: full text of [DJMW12 PDF](https://cs.nyu.edu/~dodis/ps/hard-amp.pdf), text-extracted.

- "assume we wanted to show that the $k$-wise direct product amplifies hardness down to some very small probability $\epsilon$. Then we would need an efficient reduction that uses an adversary $A$ breaking the security of the $k$-wise direct product with probability $\epsilon$, to break the security of a single instance with a much larger probability, say one half. Unfortunately, the reduction cannot get 'anything useful' from the attacker $A$ until it succeeds at least once. And since $A$ only succeeds with small probability $\epsilon$, the reduction is forced to run $A$ at least (and usually much more than) $1/\epsilon$ times ... In other words, the reduction is only efficient as long as $\epsilon$ is an inverse polynomial ... it also tells us that black-box reductions cannot prove any stronger bounds beyond negligible ... For example, we cannot even prove that the $k$-wise direct product of a weak one-way function will amplify hardness to $n^{-\log n}$ security ... no matter how many repetitions $k$ we take."
- Result 2: "Assuming the existence of extended second preimage resistant (ESPR) hash functions, there exist one-way relations and one-way functions for which the direct product does not amplify security beyond negligible."

What this establishes: for the direct-product route, black-box reductions stop at negligible because the reduction must run the adversary $1/\epsilon$ times. At the OWPF target $\epsilon=2^{-2n}$ that is $2^{2n}$ runs - hopeless in the action currency (Fig 12 :125-130). The counterexample is for OWFs/relations, not permutations, and it is not injective (see §6). It is a barrier to a *class of proofs*, not a refutation of the inequality.

### 6. Injectivity is the missing piece - Badrinarayanan, Ishai, Khurana, Sahai, Wichs (ITC 2022)

Read: full text of [DreamXOR PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol230-itc2022/LIPIcs.ITC.2022.10/LIPIcs.ITC.2022.10.pdf), text-extracted.

- "Had their weak one-way function also been injective, then their counter-example to the dream direct-product lemma would have also immediately yielded a counter-example to the XOR lemma by taking the hard-core bits of the function. However, their weak one-way function was not injective, in which case the ability to find some pre-images and break one-wayness, does not imply the ability to find the correct hard-core bits and break the XOR lemma."

What this establishes: the opened source itself says the DJMW counterexample stops exactly at injectivity. For permutations, the counterexample route is blocked at its own stated obstruction. This is corroboration for the permutation case being genuinely different - not a proof of the inequality.

### 7. Derived, not read: the XOR + Goldreich-Levin route

Marked **SINGLE-SOURCE-BY-DERIVATION**: from GNW95's Lemma-2 statement plus the Goldreich-Levin decoding (not opened here), one obtains a partial product bound. Let $b(x,r)=\langle x,r\rangle$, $g(x,r)=(f(x),r)$, and let $\alpha_1$ be the best advantage for predicting $b$ from $g$ with size-$\mathrm{poly}$ circuits.

1. A batch inverter $B$ with success $\varepsilon_2$ gives an XOR-predictor: run $B$ on $(y_1,y_2)$, compute the two inner products, and with probability $1/2$ output that XOR, else a random bit. Its advantage is $\ge\varepsilon_2/4$.
2. GNW95 Lemma 2: $\alpha_2\le\alpha_1^2+1/p$.
3. Goldreich-Levin: a predictor of advantage $\alpha_1$ yields a size-$\mathrm{poly}(n,1/\alpha_1)\cdot s$ inverter of success $\Omega(\alpha_1)$ (the list is checked against the known $y=f(x)$, so there is no list-size loss). Hence $\alpha_1\le O(\delta)$ whenever the inverter fits in size $s$.
4. Therefore $\varepsilon_2\le O(\delta^2)+4/p$, at size $s'=s/\mathrm{poly}(n,1/\delta,p)$.

Consequence: in the **polynomial-hardness regime** ($\delta\ge1/\mathrm{poly}$) this gives the product bound up to an additive negligible. In the **exponential regime** ($\delta=2^{-\Omega(n)}$) step 3 needs $\mathrm{poly}(1/\delta)=2^{O(n)}$ size and the bound is vacuous - which is exactly where OWPF lives. No opened source states this; I derive it and mark it.

---

## TRIANGULATE

Per sub-question: the figures' verdict first, then the world, then the mark. Kept per object and per regime.

| sub-question | Tether verdict (figure) | World (read) | Triangulation |
|---|---|---|---|
| Q1 precise statement | the batch is one bonded term over independent slots, per slot, never averaged (Fig 12 :92-94; Fig 1 :19) | HL18 abstract: inverting two independent challenges $\le 2^{-n-\omega(\log n)}$; general $(s,\delta)$ OWPF definition | **Corroborates.** The figure gives the shape (joint, one term); the world gives the quantifiers. |
| Q2 is it known | underivable vs unreachable undecided (Fig 8 :40-43) | IJKW at $k=2$: $\epsilon\le e^{-\Omega(1-\delta)}$; LTW direct product needs $q\sim\frac1\delta\log\frac1\epsilon$; XOR at $k=2$: $\alpha_1^2+1/p$; HL18 leave it open | **OWED**, with a partial **HELD** only in the polynomial regime (derived). Not known in the exponential regime. |
| Q3 best known bound for $f\times f$ | per object, no average; the bond is priced (Fig 12 :99-101) | bracket $\delta^2\le\varepsilon_2\le\delta$; product $+$ negl for $\delta\ge1/\mathrm{poly}$ (derived); $e^{-\Omega(1-\delta)}$ in the weak regime | Bracket **HELD**; target $\varepsilon_2\le O(\delta^2)$ **OWED** in the exponential regime. |
| Q4 what a proof needs / black-box | mint cannot add an atom (Fig 6 :21); import moves the wall (Fig 6 :22-23); two readings compose, cost open (Fig 14 :147); no self-scoring (Fig 1 :27) | HL18: "necessarily non-black-box"; DJMW: black-box direct-product reductions cannot pass negligible; Simon separation | **Corroborates** on non-black-box; **GAP** on the proof itself. |
| Q5 smallest piece | the next room must differ (Fig 7 :36); underivable vs unreachable (Fig 8 :40-43) | HL18 name all OWPs; injectivity is the stated obstruction in DreamXOR; GIL+90 amplifies any OWP to exponential single-instance hardness | **Corroborates**: a super-polynomial gain for an exponentially hard permutation is the smallest sufficient piece. |

**Conflicts kept and not averaged:**

- **HL18's "necessarily non-black-box" vs LTW05's nearly-tight black-box amplification for permutations.** Different objects: LTW05 amplifies *single-instance* security (weak -> $\epsilon$-secure), HL18 needs the *optimal batch product*. A permutation can be exponentially $\epsilon$-secure and still fail the batch product. Neither settles the other.
- **DJMW/DreamXOR counterexamples vs the permutation case.** Per object: the counterexamples are for non-injective OWFs, and the opened DreamXOR text says injectivity is exactly what blocks their extension. This does not prove the inequality for permutations; it removes the only known refutation.
- **XOR slack vs dream XOR.** The dream XOR lemma is refuted in general (DreamXOR, under iO). That is a statement about general OWFs; it says the additive slack in the XOR route cannot be removed in general, not that the permutation case fails.

---

## THE LEGO LIST

Narrowed to the smallest pieces. Each is per object, never averaged.

| # | Piece | State | Governed by |
|---|---|---|---|
| T1 | The precise two-instance statement (H1 -> H2 at $c\delta^2$, size loss) | **HELD** (stated above) | Fig 12 :92-94 |
| T2 | $\varepsilon_2\le\delta$: inverting both implies inverting the first | **HELD** (trivial reduction, size $+O(n)$) | Fig 1 :19 |
| T3 | $\delta^2\le\varepsilon_2$: independent solving (two runs) | **HELD** (elementary: the two challenges and the two runs are independent) | Fig 2 :31 |
| T4 | Direct product at $k=2$: $(1-\delta)$-secure -> $\varepsilon_2\le e^{-\Omega(\delta)}$ | **HELD but weak** (Yao/LTW05/IJKW10) | Fig 6 :49-54 |
| T5 | $\varepsilon_2\le O(\delta^2)+1/p$ when $\delta\ge1/\mathrm{poly}$ | **HELD by derivation** (SINGLE-SOURCE-BY-DERIVATION: GNW95 Lemma 2 + GL, not opened) | Fig 12 :125-130 |
| T6 | Two-instance inequality $\varepsilon_2\le O(\delta^2)$ in the exponential regime | **OWED** (mint named: *optimal 2-fold direct product for injective OWFs*) | Fig 6 :21-23; Fig 7 :26 |
| T7 | Super-polynomial gain $\varepsilon_2\le\delta\cdot2^{-\omega(\log n)}$ for a $2^{-n}$-hard permutation (sufficient for HL18) | **OWED** - the smallest sufficient piece | Fig 7 :36; Fig 8 :40-43 |
| T8 | Sharp XOR at $t=2$ for GL hardcore bits of a permutation: $\alpha_2\le\alpha_1^2$ (no slack) | **OWED** - a named route into T6 | Fig 12 :99-101 |
| T9 | Is the optimal-product atom in the permutation's closure (more search) or outside (import)? | **GAP** | Fig 8 :32, :40-43 |
| T10 | Technique class for T6 | **HELD as non-black-box** (HL18 assertion; Simon) with a **conflict** on the weaker leg (LTW05) | Fig 14 :147, :151 |
| T11 | T6 + HL18 => CRH from OWP => bypass Simon | **HELD conditionally** (HL18's implication; antecedent T6 OWED) | Fig 12 :104 |

**One sentence:** the two challenges are independent instruments and the batch event is one bonded term (Fig 2 :31; Fig 12 :92-94), so the inequality is a claim about the bond's price being a constant; the weak->strong and direct-product routes prove only the weak-OWF end and stop at negligible (LTW05; IJKW10; DJMW12), the XOR+GL route proves the product up to negligible only for polynomial hardness, and the exponential regime - the OWPF target - is exactly where no opened source decides.

---

## VERDICT

**Q1 - the inequality, precisely.** $\exists c>0$ such that for every permutation family $f$ and every $(s,\delta)$ with (H1), there is $s'=s/\mathrm{poly}(n,1/\delta)$ with (H2) at $\varepsilon_2=c\delta^2$. Equivalently $\varepsilon_2(f\times f,s')\le c\delta^2$ whenever $\varepsilon_1(f,s)\le\delta$. At $k=2$ this is the optimal direct product for injective functions, in HL18's normalization a $(s,\delta_f)$-hard injective $f$ giving a $(s',O(\delta_f^2))$-secure 2-OWPF.

**Q2 - is it known.** **No**, not in the needed regime. At $k=2$:
- **IJKW10** gives only a list of $O(1/\epsilon)$ inverters one of which succeeds with $1-O(\log(1/\epsilon))$ - a bound $\epsilon\le e^{-\Omega(1-\delta)}$ that is useful only for weak OWPs.
- **LTW05** gives $\epsilon=e^{-\Omega(\delta_{\mathrm{gap}})}$ at $q=2$ and proves the $q$ is tight for fully black-box reductions: the $k=2$ case is exactly where the direct-product route bottoms out.
- **The XOR lemma** (GNW95 Lemma 2) gives $\alpha_2\le\alpha_1^2+1/p$ at $t=2$, hence (derived) $\varepsilon_2\le O(\delta^2)+1/p$ - but the GL step costs $\mathrm{poly}(1/\delta)$, so this is non-vacuous only when $\delta\ge1/\mathrm{poly}$.
- **HL18** name the case open; no opened source proves the exponential-regime inequality.

**Q3 - the best known bound for $f\times f$ both challenges.** The elementary bracket
$$\delta^2\ \le\ \varepsilon_2\ \le\ \delta$$
(the lower bound by two independent runs, the upper because inverting both inverts the first), plus: $\varepsilon_2\le O(\delta^2)+1/p$ in the polynomial regime (T5, derived), and $\varepsilon_2\le e^{-\Omega(1-\delta)}$ in the weak regime (T4). In the exponential regime no opened source gives a bound of the form $\delta^{1+\alpha}$ for any constant $\alpha>0$ - the bracket is all that is proved there.

**Q4 - what a proof would need, and would it be black-box.** A proof must take a batch inverter of success $\epsilon$ and produce a single inverter of success $>\delta$ whenever $\epsilon>c\delta^2$. Since $\delta<\sqrt{\epsilon/c}$ in that range, this is **square-root amplification** of a search problem's success probability - far beyond what any direct-product reduction gives ($\sim\epsilon$ by planting, or $1-O(\log(1/\epsilon)/k)$ by list decoding). It would therefore be **non-black-box**: the DJMW reduction-efficiency paragraph rules out black-box direct-product reductions past negligible (the reduction must run the adversary $1/\epsilon$ times, $2^{2n}$ at the target), HL18 assert "necessarily non-black-box techniques", and a black-box proof of the inequality combined with HL18's OWPF->CRH would contradict Simon's separation of CRH from OWP. The proof must use the code/structure of $f$ (injectivity, the group structure of the range), not only oracle access. It must also, per Fig 5 :70-71, show the resulting OWPF is *usable*, not merely settled.

**Q5 - the smallest further piece.** Three nested targets, smallest first:
1. **T7 (the smallest sufficient piece):** for a permutation that is $2^{-n}$-hard, prove $\varepsilon_2\le\delta\cdot2^{-\omega(\log n)}$ - any super-polynomial gain over the trivial upper bound. Since $\delta\le2^{-n}$ this gives $\varepsilon_2\le2^{-n-\omega(\log n)}$, exactly HL18's target, and with HL18 it collapses the CRH rung. This is far weaker than $\delta^2$.
2. **T8 (a named route):** prove the sharp XOR lemma at $t=2$ for GL hardcore bits of a permutation, $\alpha_2\le\alpha_1^2$ with no additive slack; then T5's derivation gives the full inequality.
3. **T6 (the full mint):** the two-instance inequality at $c\delta^2$ for every $(s,\delta)$-hard permutation.

**The Tether's own verdict.** The two challenges are independent instruments and the batch event is one bonded term, so the inequality is the priced-bond claim: the arrangement adds at most a constant. Repetition is more search and cannot mint the atom (Fig 6 :21); whether the atom is already in the permutation's closure or must be imported is undecided (Fig 8 :40-43); the proof cost is two currencies that do not add (Fig 12 :125-130). So the mint is **OWED, not HELD**: the right kind of move, with the atom's price still unproved. The specific case is genuinely narrower than the general one - the only known counterexamples are non-injective and stop at injectivity by their own account - but nothing in this loop proves it.

**Reversal conditions** (each would reverse the current reading):

- A proof of T6 or T7 would make OWPF-from-OWP HELD and, with HL18, collapse the CRH rung. The positive reversal.
- A OWP with $\varepsilon_2=\delta^{1-o(1)}$ (equivalently an injective version of the DJMW/DreamXOR counterexample) would refute the inequality and kill HL18's permutation program.
- A black-box reduction proving even T7 would contradict Simon's separation (given HL18's construction), so it would force a re-reading of Q4/T10.
- A proof that $f\times f$ for permutations has $\varepsilon_2=\delta$ exactly would make the $\mathbb S_2$ bond carry everything - the opposite extreme.

**Cost if wrong:** effort spent chasing an atom that may be an import and may not exist for permutations. **Undoable:** yes - every piece is priced and separable; nothing here is banked as proved.

---

## SOURCES

**Figures.** `watson/FIGURES_TEXT.md` (Fig N :line). Used: Fig 1 :19, :22, :27, :42; Fig 2 :31, :40-42; Fig 5 :70-71; Fig 6 :21-24, :49-54; Fig 7 :26, :36-39; Fig 8 :32, :40-43; Fig 12 :42-44, :92-94, :99-101, :104, :125-130; Fig 14 :147, :151. Operators table :92.

**World (opened and read in this loop).**

- Justin Holmgren, Alex Lombardi, *Cryptographic Hashing From Strong One-Way Functions (Or: One-Way Product Functions and Their Applications)*, FOCS 2018. **Abstract page read** at [ePrint 2018/385](https://eprint.iacr.org/2018/385) (PDF returned 403).
- Henry Lin, Luca Trevisan, Hoeteck Wee, *On Hardness Amplification of One-Way Functions*, TCC 2005. **Full text read** from [PDF](https://lucatrevisan.github.io/pubs/LTW05.pdf) (text-extracted).
- Russell Impagliazzo, Ragesh Jaiswal, Valentine Kabanets, Avi Wigderson, *Uniform Direct Product Theorems: Simplified, Optimized, and Derandomized*, SIAM J. Comput. 39(4), 1637-1665, 2010. **Full text read** from [PDF](https://cseweb.ucsd.edu/~russell/siam.pdf) (text-extracted).
- Oded Goldreich, Noam Nisan, Avi Wigderson, *On Yao's XOR-Lemma*, ECCC TR95-050 (rev. 2010). **Full text read** from [PDF](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/GNW95/GNW95.pdf) (text-extracted).
- Yevgeniy Dodis, Abhishek Jain, Tal Moran, Daniel Wichs, *Counterexamples to Hardness Amplification Beyond Negligible*, TCC 2012. **Full text read** from [PDF](https://cs.nyu.edu/~dodis/ps/hard-amp.pdf) (text-extracted).
- Saikrishna Badrinarayanan, Yuval Ishai, Dakshita Khurana, Amit Sahai, Daniel Wichs, *Refuting the Dream XOR Lemma via Ideal Obfuscation and Resettable MPC*, ITC 2022, LIPIcs vol. 230, 10. **Full text read** from [PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol230-itc2022/LIPIcs.ITC.2022.10/LIPIcs.ITC.2022.10.pdf) (text-extracted).

**Used only through a derivation, not opened here (not a verdict source).**

- Oded Goldreich, Leonid Levin, *A hard-core predicate for all one-way functions*, STOC 1989 - the Goldreich-Levin decoding step in §7/T5. Attributed through GNW95's and IJKW10's citation, never quoted directly.
- Oded Goldreich, Russell Impagliazzo, Leonid Levin, Ramarathnam Venkatesan, David Zuckerman, *Security preserving amplification of hardness*, FOCS 1990 - the expander-walk amplification of permutations, read here through LTW05 §5, not opened.
- A. C. Yao, *Theory and applications of trapdoor functions*, FOCS 1982 - the direct product / XOR origin, read through LTW05 and GNW95, not opened.
