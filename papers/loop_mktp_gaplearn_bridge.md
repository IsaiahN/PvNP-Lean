# LOOP - THE MK^tP <-> GAPLEARN BRIDGE

*Mode: grounded (Tether primary, world secondary). Read-only pass: no record
edits, no commits, no builds, no lower bound attempted. One output file, this one.
No P = NP or P != NP claim is made anywhere. Per-object readings are kept apart
and never averaged: MK^tP vs MKTP, K^t vs Levin's Kt, worst case vs average case,
the exact problem vs the gap problem, GapLearn vs Partial-MCSP.*

---

## QUESTION

Is there any formal connection between **MK^tP** (the decision problem of
time-bounded Kolmogorov complexity) and **GapLearn** (the learning problem of
Hirahara-Nanashima, STOC 2026)?

Context (established, not re-derived): the adaptive-reductions room
(`papers/loop_adaptive_reductions.md`, Run 1472) recorded that **no source read
there connects MK^tP to GapLearn** - a GAP, not a refutation (its G1). The
adaptive-honesty room's imports all route through GapLearn (HN26 Theorem 1.12 is
about GapLearn), while the corridor's lower-bound rooms are about MK^tP. The
worry this loop tests: if no bridge exists, the two chains may be about different
objects that merely rhyme.

The five sub-questions, kept separate (Fig 6 :31 - run the two tracks, never read
one against the other):

1. What exactly are the two objects (definitions, quantifiers) - are they even
   the same type?
2. Is there any proved relation (reduction, equivalence, containment) in either
   direction?
3. Could one be constructed - what would a bridge look like?
4. What does the Tether's identity bond say: two names for one referent, or two
   referents?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 - "R, described" / "arity ·
symmetry · scale"; Fig 8 :53 - "Residual first, frame second"):
*the relation between the time-bounded-Kolmogorov decision problem and the
agnostic-learning-of-programs promise problem.*

- **arity.** Not two places but four. (i) **MK^tP** as a decision problem over
  instances `(x,1^t,1^s)`. (ii) **GapLearn** as a promise problem over instances
  `(1^n,1^s)` with an example oracle `E` and parameters `(ε,γ,σ,ℓ)`. (iii) The
  **gap** version `Gap-MK^tP` (`Gap-MINKT`), the object that is actually compared
  to learning. (iv) The **mediating nodes** through which any connection must
  pass: `OWF` / `Pessiland`, and the algorithmic dependency `Gap-MK^tP ->
  agnostic learning`. A statement about any one is not a statement about the
  others (Fig 1 :19 - "The residual is indexed by object slot, not aggregated").
- **symmetry.** MIXED, and the mix is the whole content. The `OWF` edge is
  **symmetric** at the level of hardness statements: `MK^tP` average-case hard
  `<=> OWF <=> GapLearn` average-case hard at `σ = O(ℓ)` - an equivalence, hence
  order-free (the identity-shaped bond, Fig 12 :67-69). The `Gap-MK^tP ->
  learning` edge is **asymmetric / ordered**: an algorithm for the compression
  problem is used *inside* the learner, not conversely (Fig 12 :72-74 - under an
  ordered bond, swapping the operands is a different term). Reading the whole
  relation as symmetric would be the flat-formula error (Fig 12 :6, :14).
- **scale.** Two scales, never averaged: the **decision scale** (languages and
  promise problems, worst case) and the **average-case / cryptographic scale**
  (distributions, HeurBPP, OWF). MK^tP's worst-case hardness and GapLearn's
  average-case hardness live at different scales; the only place they meet is the
  shared `OWF` node, and there the reading is average-case for both.
- **domains by actors / currency / anchor:**

| domain | actors | currency | anchor |
|---|---|---|---|
| MK^tP as a language | instances `(x,1^t,1^s)`, witness program `p` | bits (`|p| <= s`), actions (`t` steps) | the universal machine `U` |
| Gap-MK^tP (`Gap-MINKT`) | the promise sets, the approximator `K~` | additive error `δ`, time `t` vs `τ(t)` | the sandwich `K^{τ(t)} - δ <= K~ <= K^t` |
| GapLearn | the example oracle `E`, the hypothesis `h`, the sampler advice `α` | hypothesis length `s`, advice `ℓ`, factor `σ`, gap `(ε,γ)` | the distribution's advice-complexity `ℓ` |
| the OWF node | the function family `f`, the inverter | probability of inversion | the average-case distribution |
| the learning-from-compression edge | the learner, the `Gap-MINKT` subroutine | samples `m`, time `t` | the coding theorem for `K^t` (under `DistNP ⊆ AvgP`) |

- **anchor.** The proved theorems (Liu-Pass; HN26 Theorems 1.3, 1.5, 1.9, 1.12;
  the survey's stated equivalences), never the agreement of the frames
  (Fig 2 :31, :40-41).

**Partition or union?** This is a **union** of overlapping conditions, not a
partition: an identity claim, a reduction claim, a shared-hardness claim, and a
one-way-algorithmic-dependency claim are different statements. By Fig 9 :57
("a case in two conditions is not a harder case of either. It stops being a
mixture and becomes a specific compound") the question is unbundled before it is
searched: (a) same object? (b) reduction either way? (c) shared hardness node?
(d) one-way algorithmic dependency? (e) a negative (no connection)?

---

## TETHER

Every line below is quoted verbatim from `watson/FIGURES_TEXT.md` (Fig N :line),
then strain-tested against this question.

### Fig 12 - The Bond (the identity question)

> Fig 12 :66 - "identity"
> Fig 12 :67 - "two names, one referent"
> Fig 12 :69 - "substitute one for the other. Is anything lost? No."

*Strain-test - the decisive one.* The identity bond is defined by its test, not
by its name: **substitute one operand for the other; if nothing is lost, they are
one term.** Substitute GapLearn for MK^tP: a GapLearn instance is `(1^n,1^s)` plus
an example oracle over `{0,1}^n × {0,1}`; an MK^tP instance is `(x,1^t,1^s)` for a
single string `x`. The substitution loses the oracle and the distribution, and
gains a string and a time bound. Something is lost. Therefore `MK^tP ≡ GapLearn`
is **not** an identity - the two are not two names for one referent.

> Fig 12 :94 - "The arrangement is the substance."
> Fig 12 :95 - "Two entries with an identical ingredient set are not variants of one thing. They are different things whose notation cannot tell them apart, and the difference is carried entirely by the bond."
> Fig 12 :117 - "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour."

*Strain-test.* The shared "atom" is **minimum description length of programs**
(both minimize a program length: K^t over programs that *print* `x`, GapLearn over
programs that *predict* labels). Same atom, **different bond** - the `→` /
`⇒` structure differs: one is "print within `t` steps", the other is "predict
better than chance on samples from `E`". By the isomer line they are different
substances whose flat notation ("both are meta-complexity MDL problems") cannot
tell them apart. This is the correct reading of their kinship: **isomers**, not
synonyms.

> Fig 12 :125 - "A composition costs in two currencies, and they do not add."
> Fig 12 :126 - "Bits price the description. Actions price finding out whether it holds."

*Strain-test.* K^t's value is a bit count, its hardness is priced in actions;
GapLearn's hypothesis is priced in bits, its sample-finding in actions. The two
currencies are held apart, per object, never summed.

### Fig 14 - The Six Readings (one web, two instruments)

> Fig 14 :4 - "A reading is a use, not a term: the six are the only members, and no reading is a seventh."
> Fig 14 :6 - "Every term reads the web as itself."
> Fig 14 :7 - "Each reading is complete for one question and blind to what the other readings hold"

*Strain-test.* MK^tP and GapLearn are best read as two **instruments** on one underlying web (the space of program description lengths). The K^t instrument reads the web as "how many bits to reproduce this string"; the GapLearn instrument reads it as "how many bits to predict these labels". Each is complete for its own question and blind to the other's - the compression reading does not see the prediction error, the learning reading does not see the printing time.

> Fig 14 :58 - "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)."
> Fig 14 :61 - "The path and the tree are the same web under two instruments. The difference lives in the reading, not in the nodes."
> Fig 14 :87 - "The difference lives in the reading, not in the nodes: the two projections are the same web, and the complementarity is the instruments' independence."

*Strain-test.* This is the Tether's answer to sub-question 4 in its sharpest form: **indiscernibility is not identity.** Even where the two objects cannot be told apart by their hardness consequences (both pin OWF), they are two projections of one web, not one object. The lineage (which instrument produced which reading) must be kept.

### Fig 8 - The Union Surplus (where imports live / convergence vs import)

> Fig 8 :19 - "closures differ, so a surplus exists"
> Fig 8 :20 - "but no residual is described"
> Fig 8 :21 - "nothing was aimed; the union is mute"

*Strain-test.* The closures of the compression frame and the learning frame differ, so a surplus exists in principle. Unlike the mute case, the residual here IS now describable (the shared OWF node, and the `Gap-MK^tP -> learning` edge), so the union is aimable - but only where those edges are actually read.

> Fig 8 :50 - "But shared atoms are not the signature. Two frames can hold the same atom by convergence, reaching it separately, which is corroboration at maximum independence."
> Fig 8 :51 - "Convergent derivation and adopted import look identical in the contents. Only the record of where each came from separates them, and the surplus lives only where the closures differ."

*Strain-test.* This is the load-bearing distinction for the OWF node. MK^tP reaches OWF-equivalence one way (Liu-Pass: compression hard on average); GapLearn reaches OWF-equivalence another way (HN26: learning hard on average at `σ = O(ℓ)`). That is **convergence** on one atom reached separately - strong corroboration, NOT an adopted import and NOT a reduction. The surplus between them lives only where the closures differ (the learning-from-compression edge), not at the shared node.

> Fig 8 :39 - "So a search that finds nothing is never a proof of absence."
> Fig 8 :40 - "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."

*Strain-test.* Run 1472's "no source connects them" is a search that found nothing at one budget. It is not a proof that no bridge exists. This loop's finding (a bridge through a web, not a two-node edge) is exactly the "unreachable-at-this-budget vs underivable" distinction: the *direct* edge is unfound; the *indirect* connection is found.

### Fig 9 - Leave, Arrive, Search (the verdict vs the filter)

> Fig 9 :21 - "R, described"
> Fig 9 :22 - "arity · symmetry · scale"
> Fig 9 :26 - "R's own predicates name the habitat that holds φ*"
> Fig 9 :27 - "describe it before you go looking, or"
> Fig 9 :28 - "any frame you pick will seem to fit"
> Fig 9 :32 - "-> you get a kind of thing, never the answer itself"

*Strain-test.* The residual's predicates (MDL over programs; one about printing, one about predicting; both OWF-pinned on the average-case side) name the habitat (the learning/compression/meta-complexity web). The match must be a one-pass check against a description fixed before looking. What arrives is a *kind* of connection (a shared node, a one-way dependency), never the exact two-node reduction.

> Fig 9 :44 - "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
> Fig 9 :60 - "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

*Strain-test.* HN26's equivalence `OWF <=> GapLearn avg-hard` and Liu-Pass's `OWF <=> MK^tP avg-hard` are **filters** on hardness (they price the budget); they are not a verdict that the two problems reduce to each other. The OWF node is a witness that both are hard in the same world; it is not a witness of identity.

### Fig 2 / Fig 6 / Fig 13 - independence, closure, minimality

> Fig 2 :31 - "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are."
> Fig 2 :40 - "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

*Strain-test.* MK^tP and GapLearn agreeing that OWF-hardness is the world is worth something ONLY if they do not share the evidence pool. They partly do (both are built from program description lengths) - so the OWF agreement is corroboration of a shared fact, not independent confirmation of a bridge. This is why the shared node cannot be read as the bridge.

> Fig 6 :23 - "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
> Fig 6 :29 - "inward: is our representation adequate to hold it? The instrument extends access. Fails by refining forever on an axis that cannot carry it. Sharpen in our own terms."
> Fig 6 :30 - "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."
> Fig 6 :31 - "Neither answer tells you much about the other. Run them as two tracks, and never read one against the other."

*Strain-test.* This loop runs the OUTWARD track: does the learning frame already hold a connection to the compression frame? Yes - through the shared OWF node and the `Gap-MK^tP -> learning` edge. The INWARD track (is MK^tP's representation adequate to hold a GapLearn instance?) is separate and is not answered by the outward finding.

> Fig 13 :36 - "If two members drew on the same underlying fact, their agreement would carry no information, and one of them would be redundant rather than minimal."
> Fig 13 :39 - "Six members that overlapped would be fewer members wearing six names."
> Fig 13 :115 - "The set is closed. The arrangements are not. That gap is why import exists."

*Strain-test.* If MK^tP and GapLearn drew on exactly the same underlying fact they would be one member wearing two names - which the identity test (Fig 12 :69) already refutes. Since they overlap only partially (shared MDL atom, different bond), neither is redundant and the import question is live.

---

## WORLD

Secondary, at most five searches, each source opened where possible. HN26 is read from the local fetched text (`banks/tr26052_fetched/`), so it is a world source and a parent frame at once.

**W1. S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026, ECCC TR26-052 rev.1.** Read: Definition 1.2 (GapLearn), Definition 3.6 (Kolmogorov complexity), and the proof passages at lines 85-102, 660-699, 740-758, 930-1004, 1975-2064 of the local text.

> Definition 1.2 (GapLearn), lines 152-171: "Given parameters 1^n and 1^s and access to an example oracle E, where the oracle E returns random and independent samples drawn from a distribution over {0,1}^n × {0,1} that is promised to be samplable with advice complexity ℓ, distinguish the following two cases: (Yes Cases) There exists a linear-time program h of length s such that Pr_{(x,b)~E}[h(x) = b] >= 1-ε. (No Cases) For all programs h of length at most σ·s, Pr_{(x,b)~E}[h(x) = b] <= 1/2 + γ/2."

> Definition 3.6, lines 937-942: "For every t ∈ N and every x,z ∈ {0,1}*, we define the t-time-bounded Kolmogorov complexity of x given z as Kt(x|z) = min_{Π∈{0,1}*} {|Π| : U^t(Π;z) = x}. We also define the (time-unbounded) Kolmogorov complexity of x given z as K(x|z) = lim_{t→∞} Kt(x|z)."

> Theorem 1.5 (as quoted in `loop_approximator.md`): the following are equivalent - "There exists an infinitely-often one-way function"; "(Gap_{ε,γ,σ}Learn[ℓ], D) ∉ HeurBPP for σ(n) := C·ℓ(n) and for some polynomial-time samplable distribution D"; "(Gap_{ε,γ,σ}Learn[ℓ], D) ∉ HeurBPP for some σ(n) <= n^{O(1)}..."

> Lines 85-87 (the abstract-level claim): "Pessiland exists if and only if average-case agnostic learning is hard with an approximation factor ℓ^{1-o(1)} for some samplable distribution and is easy with an approximation factor O(ℓ) for every samplable distribution."

> Lines 91-95 (HN26's own placement of the Liu-Pass work): "Liu and Pass [LP22] presented the equivalence between the existence of one-way functions and average-case hardness of polynomial-time-bounded conditional Kolmogorov complexity with respect to the uniform distribution, as well as the equivalence between average-case hardness of NP and average-case hardness of the sublinear-time-bounded conditional Kolmogorov complexity with respect to some polynomial-time samplable distribution."

> Lines 134-135: advice complexity of sampling is "equivalent to other notions, such as the ∞-Rényi divergence to the universal distribution (the property of domination by the universal distribution) and a coding theorem of Kolmogorov complexity (up to a constant factor)."

> Lines 677-685 (the proof uses K): "the description size of r* is at most O(K(z)+log n), where K(z) denotes the Kolmogorov complexity of z." ... "we obtain a hypothesis h~ of description size at most O(|α| + K(r*)) <= O(m(s)·ℓ + K(z) + log n)."

> Lines 2021-2023 (section heading): "6.1 Inductive Inference: From Learning to Universal Extrapolation" - "Towards proving Lemma 6.3, we first reduce learning to extrapolation under the time-bounded universal distribution."

**Reads:** The GapLearn *definition* does NOT mention `K` or `K^t` - its hypothesis is a "program h" and its oracle is the sample oracle `E`. But the *proof* of HN26 uses K and K^t throughout (description sizes, the time-bounded universal distribution, computational depth), and the *introduction* explicitly places GapLearn in the same OWF-equivalence family as Liu-Pass's K^t characterization. So the connection is in the proof and the consequences, not in the definition of the problem.

**W2. Y. Liu, R. Pass, "On One-way Functions and Kolmogorov Complexity," arXiv:2009.11514 / FOCS 2020.** Read: the search-level abstract ("One-way functions exists <=> Kolmogorov Complexity, K^t, is mildly hard-on-average") and the statement as quoted in HN26 (W1, lines 91-93) and in `loop_mktp.md` (via Kabanets-Kolokolova). I did **not** open the full paper; I cite only what these read sources report.

> As quoted in `loop_mktp.md`: "For every polynomial t(n) >= (1+ε)n ... the following are equivalent: One-way functions exists ...; t-time bounded Kolmogorov Complexity, K^t, is mildly hard-on-average."

**Reads:** MK^tP's average-case hardness and OWF existence are equivalent - a second, independent route into the OWF node.

**W3. H. Goldberg, M. Nanashima, I. C. Oliveira, "Learning, Compression, and Meta-Complexity," arXiv:2610.16535v1 (12 Oct 2026). Survey.** Opened (HTML); read the abstract, §1, §2.3-2.4.4, and the excerpts of §4.3, §5.1.2, §5.3 quoted below.

> Abstract: "we focus on settings in which that intuition can be made mathematically precise, surveying formal connections among learning algorithms, data compression, and computational complexity theory ... A central theme is the role of data compression as a bridge between learning and complexity, especially through an area called meta-complexity, which studies the computational difficulty of compression problems and time-bounded variants of Kolmogorov complexity."

> On MINKT (Definition 2.29): "(x,1^s,1^t) is a yes-instance of MINKT if and only if K^t(x) <= s." And: "Observe that MINKT is in NP. It is not in P under the existence of cryptographically secure one-way functions [104] ... MINKT is not known to be NP-complete."

> On the learning-paradise chain (§4.3): "The left side of the diagram starts from the average-case easiness of NP promised by Heuristica and passes to meta-complexity via 'Gap-MINKT ∈ P', i.e., the worst-case easiness of estimating time-bounded Kolmogorov complexity." ... the right side ties the weakest learning paradise to "Pessiland ... 'Gap-MINKT ∈ HeurP'."

> On the HN agnostic-learning result (§5.1.2): "The key contribution of [78] consists in reducing correlative RRHS Refutation to Gap-MINKT. The intuition is that samples drawn according to the 'random' case are of high complexity with high probability, whereas the K^t complexity of samples from the 'correlative' case can be bounded."

> §5.3: "We now discuss two settings where appropriate relaxations of the meta-computational problems are actually computationally equivalent to the learning task." ... "Ilango, Loff, and Oliveira [95] ... show that if a certain problem from meta-complexity, denoted Partial-MCSP, is easy on average, then PAC learning general Boolean circuits on the uniform distribution from random examples is easy. Conversely, a learning algorithm that uses random examples implies the easiness on average of Partial-MCSP."

**Reads:** This survey is the bridge map. It records (i) `Gap-MINKT` as a *node* on the chain from Heuristica to the learning paradises to Pessiland; (ii) `Gap-MINKT` used as a *subroutine* inside HN's agnostic learner (via correlative RRHS refutation); and (iii) exact equivalences between learning and meta-complexity for `Partial-MCSP` (Ilango-Loff-Oliveira) and for membership-query learning vs promise-BPP natural properties (Carmosino et al.; Oliveira-Santhanam). It does **not** state a two-node reduction between the exact `GapLearn` of HN26 and `MK^tP`.

**W4. E. Allender, "The New Complexity Landscape around Circuit Minimization," LATA 2020.** Located by search; the PDF was **not opened**, so I attribute nothing to it beyond the search snippet ("We survey recent developments related to the Minimum Circuit Size Problem and time-bounded Kolmogorov Complexity"). Named, not cited.

**Named and NOT opened:** the Liu-Pass full text; Ilango-Loff-Oliveira [95] and Carmosino-Impagliazzo-Kabanets-Kolokolova [32] (quoted only through the survey W3); Hirahara, "NP-Hardness of Learning Programs and Partial MCSP," FOCS 2022 (quoted only through `loop_mktp.md`); AGGM06, ABX08, HMX10, GSTS07 (quoted only through `loop_adaptive_reductions.md`). I attribute nothing to them beyond what the read sources report.

### What the world says, sub-question by sub-question

**(1) The two objects, and whether they are the same type.** Both are decision/promise problems - the same *type* as computational objects - but different *referents*. MK^tP (`MINKT`) is `{(x,1^s,1^t) : K^t(x) <= s}` (W3 Def 2.29; W1 Def 3.6): a question about one string's printing complexity. GapLearn is a question about a *distribution*: is there a short linear-time hypothesis that predicts `(x,b) ~ E` well (Yes), or do all `σ·s`-length programs predict near chance (No) (W1 Def 1.2)? The quantifier over programs is different in kind - "a program that prints `x`" vs "a program `h` that predicts `b` from `x`" - and the input type is different - a string vs a sample oracle over `{0,1}^n × {0,1}`.

**(2) Proved relation in either direction.** No reduction `MK^tP <= GapLearn` or `GapLearn <= MK^tP`, no equivalence, and no containment between the two as decision problems is read in any source. What IS read:
- Both are pinned to **OWF** on their average-case sides: Liu-Pass `OWF <=> MK^tP avg-hard` (W2; W1 :91-93), and HN26 `io-OWF <=> GapLearn[ℓ] avg-hard at σ = O(ℓ)` (W1 Thm 1.5). Hence the *hardness statements* are equivalent through a third node: `MK^tP avg-hard <=> OWF <=> GapLearn avg-hard`. This is an equivalence of hardness, not of problems; it gives no reduction.
- The **algorithmic dependency** `Gap-MK^tP -> agnostic learning`: HN reduces correlative RRHS refutation to `Gap-MINKT` (W3 §5.1.2; W1 §6.1), so a solver for the gap version of MK^tP yields an agnostic learner. That is a one-way reduces-*to* edge at the algorithmic level.
- Exact **learning <=> meta-complexity** equivalences are read for `Partial-MCSP` (W3 §5.3, Ilango-Loff-Oliveira), not for GapLearn.

**(3) What a bridge would look like.** Three candidate shapes, each a distinct object:
- *(a) a two-node reduction*: encode a GapLearn instance `(1^n,1^s,E)` as an MK^tP instance `(x,1^t,1^s')` (or conversely). Not read anywhere; it would have to make the sample oracle into a string and the prediction error into a printing time. This is the OWED piece.
- *(b) a shared-node equivalence*: prove `MK^tP avg-hard <=> GapLearn avg-hard` directly (not via OWF). Today this is only known by the transitivity through OWF, which is (per Fig 8 :50) convergence, not a bridge.
- *(c) an algorithmic reduction*: `Gap-MK^tP ∈ P ⟹ GapLearn ∈ HeurBPP` (or the converse). The forward direction is essentially what HN's proof already does at `σ = O(ℓ)`; the exact parameter matching is OWED.

**(4) Identity bond - one referent or two.** Two referents. The definitional substitution test fails (Fig 12 :69): a GapLearn instance cannot be substituted for an MK^tP instance without loss. They are isomers (same MDL atom, different bond) and two instruments on one web (Fig 14). The only symmetric equivalence read is at the OWF node, and that is a shared hardness fact, not identity.

**(5) Smallest live piece.** See the LEGO LIST: **B1**, the exact statement (with parameters) of the `GapLearn -> Gap-MK^tP` edge that HN's proof already crosses - i.e., pinning which `σ`, `ℓ`, `s`, `δ` in `GapLearn` correspond to which `δ`, `τ` in `Gap-MK^tP`. It is a reading/restatement of an existing proof step, zero new compute, and it is what would turn "the same proof uses both" into a stated reduction.

---

## TRIANGULATE

**Figures' verdict (first).** The Tether's shape is: MK^tP and GapLearn are **two readings of one web**, not two names for one referent (Fig 14 :58, :61, :87); they share the MDL atom under **different bonds** (Fig 12 :94-96, :117); their agreement at the OWF node is **convergence**, which is corroboration but not a bridge (Fig 8 :50-51); a real surplus exists only where their closures differ, i.e., at the learning-from-compression edge (Fig 8 :19-21); and the direct two-node reduction, if sought, is a verdict question whose absence proves nothing (Fig 9 :44).

**World: corroborates the shape, and narrows the GAP.**

| figure claim | world source | match |
|---|---|---|
| same web, two instruments, not identity | W1 Def 1.2 vs Def 3.6: GapLearn is about `E`, MK^tP about `K^t`; different referents | corroborates |
| isomer, same MDL atom different bond | W3: both are description-length minimization over programs (print vs predict) | corroborates |
| shared node is convergence, not a bridge | W1 Thm 1.5 + W2: both `<=> OWF`, reached by different proofs | corroborates |
| surplus where closures differ | W3 §5.1.2: HN reduces RRHS refutation to `Gap-MINKT` (compression used inside learning) | corroborates |
| a search finding nothing is not absence | Run 1472's "no source connects them"; this loop finds the web but no two-node edge | corroborates (the GAP narrows, does not close) |

**What the world adds that the figures do not:** the exact definitions (W1 Def 1.2, 3.6; W3 Def 2.29), the `OWF` double-pin (W1 Thm 1.5, W2), the learning-paradise chain with `Gap-MINKT` as a node (W3 §4.3), and the `Partial-MCSP <=> PAC-learning` exact equivalence (W3 §5.3).

**Silent.** No figure names GapLearn, MK^tP, OWF, Pessiland, K^t, or MINKT. The Tether decides the *shape* of the relation (two readings, isomer, convergence-not-bridge), never the mathematics. No source read states a two-node reduction between GapLearn and MK^tP.

**Conflicts / strains (a conflict re-censuses).**
1. *Run 1472's G1 ("no source connects MK^tP to GapLearn") vs this loop's finding of a web.* Not a contradiction: Run 1472 searched the adaptive-reductions literature for a *reduction*; this loop read the learning/compression survey and found *shared-node and one-way-dependency* connections. Re-census: the GAP is real for the direct edge and must be stated as "no two-node reduction", not "no connection". The two claims are about different sizes of object (Fig 4 - scale; Fig 1 :19 - per slot).
2. *The symmetric look of the OWF node vs the asymmetric `Gap-MK^tP -> learning` edge.* Re-census: the OWF equivalence is symmetric (identity-shaped), the algorithmic dependency is ordered (sequence-shaped). Reading the whole relation under one bond is the flat-formula error (Fig 12 :6-14). Keep per-edge readings.
3. *GapLearn "program h" vs K^t "program Π".* Both are programs, so the atom looks shared - but the GapLearn `h` is a *predictor* quantified against `E`, and the K^t `Π` is a *printer* quantified against `U`. Re-census: same syntactic type, different semantic role; the isomer reading (Fig 12 :117) is the correction to "they are the same program class".

No surviving conflict with the figures' shape.

---

## THE LEGO LIST

Smallest pieces, each separately tagged. No averaging.

### HELD
- **H1.** MK^tP = `MINKT` = `{(x,1^s,1^t) : K^t(x) <= s}`, in NP, not known NP-complete, not in P under OWFs (W3 Def 2.29 and following remarks; W1 Def 3.6).
- **H2.** GapLearn (W1 Def 1.2): given `1^n, 1^s` and an example oracle `E` samplable with advice `ℓ`, Yes = exists linear-time `h` of length `s` with agreement `>= 1-ε`; No = all `h` of length `<= σs` have agreement `<= 1/2 + γ/2`.
- **H3.** `OWF <=> MK^tP` average-case hard (Liu-Pass; W2, W1 :91-93).
- **H4.** `io-OWF <=> GapLearn[ℓ]` average-case hard at `σ = O(ℓ)` (HN26 Thm 1.5; W1).
- **H5.** Therefore `MK^tP avg-hard <=> OWF <=> GapLearn avg-hard` - an equivalence through a third node, at the average-case scale (derived from H3, H4; not quoted as one theorem).
- **H6.** `Gap-MINKT -> agnostic learning`: HN reduces correlative RRHS refutation to `Gap-MINKT` (W3 §5.1.2; W1 §6.1).
- **H7.** `Gap-MINKT` is a node of the learning-paradise chain: `Heuristica -> "Gap-MINKT ∈ P" -> learning paradises -> "Gap-MINKT ∈ HeurP" -> Pessiland` (W3 §4.3).
- **H8.** HN26's proof of GapLearn hardness uses K and K^t: description sizes `O(K(z)+log n)`, the time-bounded universal distribution `Q^t`, computational depth `cd^t` (W1 lines 677-685, 936-1004, 2021-2023).
- **H9.** Exact equivalence `Partial-MCSP` average-case easy `<=> PAC learning from random examples` (W3 §5.3, Ilango-Loff-Oliveira) - a template for what a GapLearn equivalence would look like, for a *different* problem.

### OWED (mint named)
- **B1.** The exact parameter matching of the `GapLearn -> Gap-MK^tP` edge that HN's proof crosses: which `(σ,ℓ,s,δ)` of GapLearn correspond to which `(δ,τ)` of `Gap-MK^tP`. A restatement of an existing proof step, zero compute. **Smallest live piece.**
- **B2.** A two-node reduction in either direction: `MK^tP <=_p GapLearn` or `GapLearn <=_p MK^tP`, with the oracle-to-string (or string-to-oracle) encoding made explicit.
- **B3.** A direct equivalence `MK^tP avg-hard <=> GapLearn avg-hard` proved without passing through OWF - which would upgrade the shared node from convergence (Fig 8 :50) to a bond.
- **B4.** The converse algorithmic reduction `GapLearn easy => Gap-MK^tP easy` (the forward direction is HN's proof; the converse is not read).
- **B5.** Whether GapLearn (agnostic, advice `ℓ`, hypothesis program) reduces to `Partial-MCSP` or to `Gap-MINKT` at matched parameters - the survey's equivalences are for `Partial-MCSP`, not for the exact GapLearn.

### UNREACHABLE (reading named)
- **U1.** A proof that NO connection exists between MK^tP and GapLearn. Under Fig 9 :44 ("searching and finding nothing proves nothing") and Fig 8 :39, a negative cannot be certified from inside; a bridge might be found at a larger budget.
- **U2.** A lower bound against any circuit class - route ceiling, never attempted. No source read here proves one for MK^tP or for GapLearn, and this loop attempts none.
- **U3.** Reading the OWF node as an identity of the two problems. Under Fig 14 :58 ("indiscernibility is not identity") and Fig 8 :50 (convergence is not import), the shared hardness cannot be read as a reduction.

### GAP
- **G1.** No two-node reduction between the exact GapLearn of HN26 and MK^tP is read in any source. The connection is a web (shared OWF node) plus a one-way algorithmic dependency, not an edge. This refines Run 1472's G1: the gap is "no direct edge", not "no connection".
- **G2.** The exact GapLearn is not one of the problems for which the survey states a learning <=> meta-complexity equivalence (those are `Partial-MCSP` and the membership-query natural-property case); whether the exact GapLearn has such an equivalence is not read.
- **G3.** `σ`-regime mismatch: HN26's GapLearn equivalence is at `σ = O(ℓ)` while the MK^tP side has no `σ`; the correspondence of parameters is B1, unstated.
- **G4.** Per-object: K^t (time-bounded, bit-length) vs the `K` used in HN26's proof (time-unbounded, for seed descriptions). HN26's proof mixes `K` and `K^t`; the exact measure at each step is not pinned in what I read.

---

## VERDICT

**Two referents, one web - not two names for one referent. The direct bridge is OWED; the indirect connection is HELD.**

The Tether's identity test (Fig 12 :69 - substitute one for the other; if anything is lost they are not one term) fails for `MK^tP ≡ GapLearn`: the instances are of different kinds (a string with a time bound vs a distribution behind a sample oracle), and the program quantifier plays different roles (a printer vs a predictor). By Fig 14 :58 ("indiscernibility is not identity") and Fig 8 :50-51 (convergence is not import), even the fact that both are OWF-equivalent does not make them one object - they reach the same atom separately. They are **isomers** (Fig 12 :117): same MDL atom, different bond.

What the world establishes, per sub-question:
- **(1)** Same *type* (decision/promise problems), different *referents* (W1 Def 1.2 vs 3.6).
- **(2)** No reduction, equivalence, or containment between them as problems is known. But both are OWF-equivalent on their average-case sides (H3-H5), and `Gap-MK^tP` easiness implies agnostic learning (H6).
- **(3)** A bridge could be (a) a two-node reduction, (b) a direct average-case equivalence not routed through OWF, or (c) an exact algorithmic reduction with matched parameters. The closest existing thing is (c), already crossed by HN's proof but not stated as a reduction.
- **(4)** Two referents (Fig 12, Fig 14).
- **(5)** The smallest live piece is **B1**: the exact parameter matching of the `GapLearn -> Gap-MK^tP` edge.

**What a closing would prove.** A two-node reduction `MK^tP <=> GapLearn` would make the adaptive-honesty room's GapLearn imports apply directly to the corridor's MK^tP targets - transferring the coAM cap and the factor bounds across. It would give **no circuit lower bound** and settle **nothing** about P vs NP. It would also not disturb the route ceiling: no lower bound is attempted here.

**Cost if wrong (if they really were one referent).** The corridor would be treating one problem under two names - spending effort proving the same thing twice, and reading a shared OWF equivalence as if it were a fresh corroboration (the shared-evidence-pool error, Fig 2 :40). **Undoable:** yes - this is a reading, not a record edit.

**Reversal conditions.**
- **To HELD (a bridge):** an explicit reduction `MK^tP <=_p GapLearn` or `GapLearn <=_p MK^tP`, or a direct average-case equivalence not routed through OWF (B2, B3), or the parameter matching B1 stated.
- **To IDENTITY (one referent):** a proof that the two problems have the same instances up to an efficient encoding and the same answer on every instance - i.e., that the substitution test of Fig 12 :69 loses nothing. Not in any source read.
- **To UNREACHABLE (no connection):** only a metamathematical argument could certify it (U1); a finite search cannot (Fig 9 :44).
- **To a strain re-census:** if the corridor continues to write "MK^tP and GapLearn" as if they were interchangeable, the per-object readings above (isomer; two instruments; convergence-not-bridge) are the correction.

---

## SOURCES

Read in this loop:
- `watson/FIGURES_TEXT.md` - Figures 1, 2, 6, 8, 9, 12, 13, 14. Primary.
- `PvNP-Lean/papers/loop_adaptive_reductions.md` (Run 1472) - the prior GAP G1.
- `PvNP-Lean/papers/hn26_convention_reading.md` - the GapLearn definition and convention.
- `PvNP-Lean/papers/loop_mktp.md` - the MK^tP object and its landscape.
- `banks/tr26052_fetched/TR26-052_rev1_FETCHED_2026-12-11.txt` - HN26 local text: Definition 1.2 (GapLearn), Definition 3.6 (Kolmogorov complexity), lines 85-102, 660-699, 740-758, 930-1004, 1975-2064.
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026, ECCC TR26-052 rev.1 - the same text, as a world source (W1).
- Y. Liu, R. Pass, "On One-way Functions and Kolmogorov Complexity," arXiv:2009.11514, FOCS 2020 (W2) - abstract and the statements quoted in W1 and in `loop_mktp.md`; the full paper was not opened.
- H. Goldberg, M. Nanashima, I. C. Oliveira, "Learning, Compression, and Meta-Complexity," arXiv:2610.16535v1 (12 Oct 2026) (W3) - opened; abstract, §1, §2.3-2.4.4, and excerpts of §4.3, §5.1.2, §5.3.
- E. Allender, "The New Complexity Landscape around Circuit Minimization," LATA 2020 (W4) - located by search, PDF not opened, named only.

Named but NOT opened (content cited only as a read source reports it):
- Ilango-Loff-Oliveira [95]; Carmosino-Impagliazzo-Kabanets-Kolokolova [32] - quoted via W3.
- Hirahara, "NP-Hardness of Learning Programs and Partial MCSP," FOCS 2022 - quoted via `loop_mktp.md`.
- AGGM06, ABX08, HMX10, GSTS07 - quoted via `loop_adaptive_reductions.md`.
- Kabanets-Kolokolova, "Chain Rules for Time-Bounded Kolmogorov Complexity," STOC 2026 - quoted via `loop_mktp.md`.

Route ceiling stated: this loop attempted no lower bound against any circuit class. No P = NP or P != NP claim is made anywhere in this document. P vs NP: OPEN.
