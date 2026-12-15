# WATSON-Tether loop - THE COORDINATE QUESTION: is Hir22's `A` the same coordinate as Wee's `O`?

Read-only loop. Grade: read-grade. No builds, no record edits, no commits.
Subagent output. Sources: the Tether figures (`watson/FIGURES_TEXT.md`, read at the
governing lines), the parent rooms `loop_rel_cor14.md` (Run 1450), `loop_sigma1_weeo.md`
(Run 1448), `loop_wee_oracle.md`, `hn26_convention_reading.md`, the local HN26 rev.1 text
(`banks/tr26052_fetched/TR26-052_rev1_FETCHED_2026-12-11.txt`), and the published
sources opened this run (Hirahara FOCS 2022 full version; Wee TCC 2006; listed in
SOURCES; nothing is cited that was not read).

No claim about P vs NP is made anywhere in this note. No lower bound against any
circuit class is attempted. Where a source states a collapse or a separation of
relativized classes, it is reported as the source states it, never asserted about the
unrelativized world. An oracle reading is a CONTACT, never a verdict.

---

## QUESTION

**R.** Does Hirahara's oracle `A` of FOCS 2022 (Appendix B, Proposition B.1: `Gap^{t,2ε}Learn^A ∈ BPP^A`
and `NP^A ⊄ BPP^A`) sit in the **same coordinate** as Wee's oracle `O` (TCC 2006, "Finding
Pessiland": relative to which Pessiland exists and `NP^O ⊄ P^O`)?

**Why it matters** (parent `loop_rel_cor14.md`, Run 1450): the relativized-Cor-1.4 loop left
open whether Hir22's `A` (or the PCP-refuting oracle) could be Wee's `O` or a relative with
the same structure. If it could, Cor 1.4 would **not** relativize (reversal condition (iii)),
because `GapLearn^O` would be in `BPP^O` while `DistNP^O ⊄ HeurBPP^O`. If it could not, the
relativizing route stays open. This loop reads the two constructions at the source and asks
what "same coordinate" can mean here and whichreading is held.

**Sub-questions.**

1. How exactly is Hir22's `A` built, and what does it realize?
2. How exactly is Wee's `O` built, and what does it realize?
3. Do they share a coordinate - could `A` be `O`, or a relative of `O` with the same
   structure? What would prove or refute it?
4. What are the consequences of each answer (shared: Cor 1.4 does not relativize; not
   shared: the route stays open)?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

**R's arity.** Four slots, read separately (Fig 9 :22 "arity · symmetry · scale"):

| slot | the object | status |
|---|---|---|
| a | Hir22's oracle `O_H = A + B` (the set, and what it decides) | fixed by the construction |
| b | Wee's oracle `O_W = (V^π, V_f, T, PSPACE)` | fixed by the construction |
| c | the relation between them: Turing reduction one way, the other, or both | the unread slot |
| d | the property to be transferred: `GapLearn` easiness (at which `σ`, which gap, which convention) and `DistNP` hardness | read per oracle, per parameter, per convention |

**R's symmetry.** `c` is symmetric only in its mutual reading; the constructions are
strongly asymmetric. `O_W` explicitly contains a PSPACE oracle; `O_H` is a diagonalization
plus a self-referential encoding, with no PSPACE oracle. `d` is **directional and not
monotone**: as the oracle grows, `GapLearn^X`'s Yes case gets easier (more powerful
hypotheses) and its No case gets harder (more powerful hypotheses to rule out). So
easiness at a weaker oracle does not transfer upward, and hardness at a stronger oracle
does not transfer downward.

**R's scale.** Per oracle, per approximation factor `σ`, per gap `ε, γ`, per hypothesis
convention (`h` plain vs `h^O`), per program size `s`.

**Domains, by actors / currency / anchor** (Fig 4 :20; Fig 10 :68):

| | this question |
|---|---|
| **actors** | in `O_H`: the encoding set `A`, the sparse diagonalization set `B`, the machines `M_e`; in `O_W`: `V^π`, `V_f`, `T`, the PSPACE oracle; across both: `MINLT`, `GapLearn`, `NP`, `BPP`, `HeurBPP` |
| **currency** | two (Fig 12 :125-130): *bits* (program size `s`, the `σ·s` No-case length, the `O(log^2 n)`-bit description of `B`) and *actions* (oracle queries, samples from `E`) |
| **anchor** | the oracles' membership answers, which do not update on what the loop hopes (Fig 2 :29-33); and the combinatorial count `2^n > 4n^{log n}` in `B`'s diagonalization, which is arithmetic and does not move |

**Partition or union?** Union, not partition (Fig 9 :54-58). "Same coordinate" bundles
three different questions that share the field "the two oracles":
(i) the **degree** relation (`O_H ≤_T O_W`? `O_W ≤_T O_H`? both?);
(ii) the **property-transfer** question (`GapLearn` easiness at one oracle → at the other?
with which parameters?);
(iii) the **consequence** for Cor 1.4 (does one oracle carry both `DistNP` hardness and
`GapLearn` easiness?).
The parent loop's reversal condition (iii) needs (iii), which needs (i) *and* (ii). This
loop unbundles them before searching (Fig 9 :54 "when the split lands on a union rather
than a partition, unbundle before you search again").

**Order by dependency (Fig 3).** degree relation → property transfer (parameters,
convention) → Cor 1.4 relativization verdict. Each link consumes what the one above
produces.

---

## TETHER

Searched `FIGURES_TEXT.md` for: `coordinate`, `frame`, `anchor`, `oracle`, `closure`,
`contact`, `union`, `surplus`, `convergence`, `import`. Quoted verbatim before concluding;
each is strain-tested. The governing figures are Fig 6 (closure / contact / import),
Fig 8 (union surplus; convergence vs import), Fig 2 (independence), Fig 14 (coordinates
and coordinate mismatch), and the Symbols table (what a frame is).

### Fig 6 - closure, contact, and what an import does

> Fig 6 :21-23 - "MINT composes inside the closure and can never add an atom. NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure. No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 6 :25-26 - "An import adds no atom to the world. The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."

> Fig 6 :41-43 - "AMENDMENT · the wall moves outward on import. It also moves inward, and this figure is silent on that. What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted. So the closure and the reach are two quantities: one monotone, one not."

**Application.** The two oracles are frames whose closures differ, and the question is
contact between them (Fig 6 :23). `:25-26` says what a shared coordinate would *mean*:
not that the two sets are equal, but that one frame gains access to what the other can
reach. `:41-43` is the shape of the whole question: the record (the oracle's content)
only grows when one is added to the other, while the reach (which properties hold) is
derived and can fall. "Same coordinate" is a question about access, not about equality of
sets.

### Fig 8 - union surplus; convergence is not shared evidence

> Fig 8 :12-15 - "high overlap / same atoms, different names / their union adds nothing / two names for one frame"

> Fig 8 :19-21 - "closures differ, so a surplus exists / but no residual is described / nothing was aimed; the union is mute"

> Fig 8 :50-51 - "But shared atoms are not the signature. Two frames can hold the same atom by convergence, reaching it separately, which is corroboration at maximum independence. Convergent derivation and adopted import look identical in the contents. Only the record of where each came from separates them, and the surplus lives only where the closures differ."

**Application.** This is the central figure for the coordinate question. Both oracles
hold the atom `NP^O ⊄ BPP^O` - Wee by average-case hardness against nonuniform polynomial
time, Hir22 by diagonalization. `:50-51` says that agreement is **convergence at maximum
independence**, not evidence that they are one frame: the contents are identical, the
provenance is not. `:12-15` is the test of overlap: if the overlap is high, the union adds
nothing and they are two names for one frame; `:19-21` is the test of surplus: a surplus
needs both differing closures *and* a described residual. Here the residual (what the
union of the two oracles would decide) is not described in any source. The union is mute
so far.

### Fig 2 - independence, and the anchor

> Fig 2 :31 - "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are."

> Fig 2 :29-30 - "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome. If it moves when you push on it, it is not an anchor."

**Application.** The two oracles draw on different evidence: one is a random
permutation/function plus PSPACE; the other is a MINLT encoding plus a sparse
diagonalization. Their agreement on `NP ⊄ BPP` is therefore corroboration from two
instruments, not one instrument read twice - which is *why* it is strong evidence, and
also why it says nothing about identity. The anchor is the oracle itself, not the reading.

### Fig 14 - the three coordinates, and the barrier as coordinate mismatch

> Fig 14 :110-113 - "THE THREE COORDINATES THE CROSSING DROPS / pretext = the lived history (the time axis) - the bill already paid by the source, which cannot travel; context = the situation now (the space axis) - the one part that travels; subtext = what the reading is for (the direction axis) - the tape shows the move, never the reason."

> Fig 14 :163-165 - "the anti-argument clause: you cannot argue with the image on the surface - corrections are re-coordinations, never counter-projections. And the barrier is a coordinate mismatch: the universal reader's design excludes the target's coordinates (its pretext, its subtext), not merely its information."

**Application.** Read the two oracles against the three coordinates:
*pretext* (construction history) - Wee: a random permutation/function, a trapdoor, plus a
PSPACE oracle; Hir22: an inductive MINLT encoding plus a staged diagonalization against
randomized machines. *context* (the set now) - `(V^π,V_f,T,PSPACE)` versus `A ∪ B`.
*subtext* (what it is for) - Pessiland and `NP^O ⊄ P^O` versus non-relativizing
`GapLearn` hardness and `NP^O ⊄ BPP^O`. They differ on all three. `:163-165` says that is
exactly what a barrier is: a coordinate mismatch, not an information shortage. So the
documented non-relativization at Hir22's `A` is not automatically a statement about
Wee's `O`.

### Symbols table - a frame is a signature, not a coordinate system

> Symbols :111-112 - "A frame is any bounded system with a library: an agent, a person, a discipline, a model. It is a theory with a signature rather than a coordinate system, so frames differ in what they can express and not in how they label it, and there is no known transform between two of them."

**Application.** This is the figure's direct answer to "same coordinate?": frames are
compared by **what they can express**, not by a label, and **no transform is known** in
general. So the honest default is not "same coordinate" but "no known transform"; a
shared coordinate must be earned by exhibiting a reduction, not assumed from a shared
atom. It also says the question is legitimate: two frames can be compared by signature.

### Fig 9 - the bundle, and filters versus verdicts

> Fig 9 :22 - "arity · symmetry · scale"

> Fig 9 :54-58 - "And when the split lands on a union rather than a partition, unbundle before you search again. A bundled problem is usually a union of overlapping conditions, not a list of separate ones. A single lever clears the region where only one condition holds and leaves the intersections standing, because the second condition still binds. What remains is smaller and it is also categorically different: a case in two conditions is not a harder case of either. It stops being a mixture and becomes a specific compound."

> Fig 9 :60 - "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

**Application.** "Same coordinate" is the bundled union of the degree question, the
parameter question and the convention question. Resolving one leaves the intersection
standing. `:60` is the discipline: the fact that both oracles satisfy `NP ⊄ BPP` is a
*filter* on candidate identity, never a verdict of identity.

### Fig 1 - per object

> Fig 1 :19 - "The residual is indexed by object slot, not aggregated."

> Fig 1 :28 - "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look."

**Application.** The `GapLearn` question is read per oracle and per parameter. Averaging
the two oracles ("both have `NP ⊄ BPP`") throws away exactly the difference that matters.

### Strain tests

1. **"Frame" language.** The figures' frame is a bounded system with a library; an
   oracle is a set, and a relativized class is not a library. The closure/import/contact
   distinction transfers; the word strains. Recorded as strain, not conflict.
2. **"Coordinate" language.** Fig 14's coordinates are the three things a reading
   projects out of one web (pretext / context / subtext), not the degree of an oracle.
   Reading an oracle's construction history as its pretext, its set as its context and
   its use as its subtext is the reader's projection. Strain.
3. **No figure line names `MINLT`, `GapLearn`, `BPP^A`, `HeurBPP`, or an oracle as an
   atom.** The bridge from closure/import to a relativized class is the reader's
   inference. GAP.
4. **Fig 8 :56-57.** Relativization barriers are named there as a *fitted* case, "not
   tested forward". The figures license the shape, never the answer for this pair.

---

## WORLD

Sources opened this run (two web searches plus direct downloads; the Tether figures
remain primary). Nothing is cited that was not read.

### 1. Hir22 - how `A` is built

Shuichi Hirahara, "NP-Hardness of Learning Programs and Partial MCSP", FOCS 2022,
pp. 968-979 (full version: ECCC TR22-119), Appendix B, pp. 36-38.

**Proposition B.1** (Appendix B):

> "Let t be any polynomial and ε ∈ (0, 1) be any constant. Then, there exists an oracle A such that Gap^{t,2ε}Learn^A ∈ BPP^A and NP^A [⊄] BPP^A."

(The PDF text extraction dropped the `⊄` glyph; it is restored in brackets from the
surrounding sentence and the parent room's reading. Everything else is verbatim.)

**Definition B.2** (Ko's `Gap_g MINLT^A`), the object the construction is really about:

> "For a function g : N → N and an oracle A, the problem Gap_gMINLT^A is defined as follows: The input consists of 1^t, 1^s, and the set S = {(x_1,b_1),...,(x_m,b_m)} of samples ... We say that an A-oracle program M^A is consistent with S if M^A(x) = b for every (x,b) ∈ S. The task is to distinguish the following cases: Yes: There exists an A-oracle t-time program of size s consistent with S. No: No A-oracle program of size s + g(t) is consistent with S."

**Fact B.3** (the reduction from learning to MINLT is relativizing):

> "Let t, ε be as in Proposition B.1. Let g be any function such that g(t) = t^{o(1)}. Then, Gap^{t,2ε}Learn is reducible to Gap_gMINLT under polynomial-time randomized reductions. Moreover, this statement can be relativized."

**Lemma B.4 and its proof** (this is the construction of `A`):

> "Lemma B.4. There exists an oracle O such that Gap_gMINLT^O ∈ P^O and NP^O [⊄] BPP^O, where g(t) := log^4 t."

> "Proof of Lemma B.4. For an oracle A ⊆ {0,1}* and a bit b ∈ {0,1}, let bA denote {bx | x ∈ A}. We construct two oracles A ⊆ {0,1}* and B ⊆ {0,1}*. The final oracle O is defined to be A + B := 0A ∪ 1B. The idea of the oracle construction is as follows: We construct an oracle A that encodes MINLT^A, which ensures MINLT^A ∈ P^A. Then we add a sparse oracle B so that NP^{A+B} [⊄] BPP^{A+B}. Finally, we argue that MINLT^A ∈ P^A implies GapMINLT^{A+B} ∈ P^{A+B}."

> "We construct A so that GapMINLT^O is easy. Let f : {0,1}* → {0,1}* be the function that maps x = (S,1^t,1^s) to f(x) := x01^t. We define A so that x ∈ MINLT^A ⇔ f(x) ∈ A."

> "This is well defined: Since any t-time A-oracle program cannot query a string of length > t, whether x ∈ MINLT^A or not is determined by {x ∈ A : |x| ≤ t}; in particular, it does not depend on f(x) because |f(x)| > t. Thus, such an oracle A can be inductively defined."

> "Now, we construct an oracle B so that no BPP^O algorithm can decide NP^O. For every oracle B, let L_B := {1^n | {0,1}^n ∩ B ≠ ∅}. Clearly, L_B ∈ NP^O."

The stage construction enumerates the randomized machines `M_0, M_1, ...` (with `M_e`
running in time `n^{log n}`), and at stage `e`, with `n = n_{e+1}` chosen so that
`n > (n_e)^{log n_e}` and `4n^{log n} < 2^n`, it either adds nothing or adds the
lexicographically first string `x` of length `n` that `M_e` queries with probability at
most `1/4`. Then:

> "This completes the construction of B. By the construction, we have L_B ∈ BPP^{A+B}." [the extraction dropped the `∉`; the construction's stated purpose is "so that no BPP^O algorithm can decide NP^O", so the sentence is read as `L_B ∉ BPP^{A+B}`.]

> "We also note that B is sparse: for every n ∈ N, the number of strings x such that x ∈ B and |x| ≤ n is at most O(log n). Moreover, any string x ∈ B of length n satisfies K_{O(n)}(x) ≤ log(4n^{log n} + 1) + O(1) ≤ O(log^2 n). In particular, {x ∈ B : |x| ≤ n} can be efficiently described by O(log n) · O(log^2 n) bits."

> "It remains to prove that GapMINLT^{A+B} ∈ P^{A+B}."

**What it realizes.** At `O_H = A + B`: `Gap^{t,2ε}Learn^{O_H} ∈ BPP^{O_H}` (through the
relativizing reduction to `Gap_g MINLT` with `g(t) = log^4 t = t^{o(1)}`) and
`NP^{O_H} ⊄ BPP^{O_H}`. It realizes **nothing about Pessiland**, no hard-on-average
language, and it contains no PSPACE oracle. Its parameters are a constant gap `2ε`, a
Yes case of exact consistency, and a No-case factor `g(t) = t^{o(1)}` (much smaller than
`σ1`). It does **not** assert `DistNP^{O_H} ⊄ HeurBPP^{O_H}` - that is not in the paper,
and `A` could consistently be a Heuristica-style world (`NP` hard worst case, easy on
average).

### 2. Wee 2006 - how `O` is built

Hoeteck Wee, "Finding Pessiland", TCC 2006, LNCS 3876, pp. 429-442.

**Theorem 1:**

> "There exists an oracle relative to which there exists a strongly hard-on-average language in NP ∩ coNP, but no one-way functions. Furthermore, there is a 2-round public-coin argument system with poly-logarithmic communication complexity for a language that lies within NP but outside BPTime(2^{o(n)})."

**Theorem 2:**

> "There exists an oracle relative to which there exists a strongly hard-on-average language in NP, but no auxiliary-input one-way functions."

**Constructions 1, 2 and 3** (the oracle inventory):

> Construction 1: "For each n ∈ N, we have an oracle V_π, for some permutation π ∈ Π_n ... In addition, we provide access to a PSPACE oracle."

> Construction 2: "For each n ∈ N, we have an oracle (V_π, V_f, T), for some appropriate choices of f ∈ F_{n,3n} and {π_y ∈ Π_{O(log^2 n)} | y ∈ {0,1}^{3n}}. In addition, we provide access to a PSPACE oracle."

> Construction 3: "For each n ∈ N, we have an oracle V_f, for some appropriate choice of f ∈ F_{n,n}. In addition, we provide access to a PSPACE oracle."

**Remark 2** (why the PSPACE component is load-bearing):

> "Since we also provide access to a PSPACE oracle, we should say that with overwhelming probability over π, M^{Z,PSPACE} agrees with M^{V,PSPACE} almost everywhere. This is true since the proof of Lemma 2 relativizes. With a PSPACE oracle, we may uniformly sample pre-images for M^{Z,PSPACE} in probabilistic polynomial time, which together with Lemma 3, is sufficient to rule out one-way functions."

**Lemma 5** (hardness against oracle circuits, the nonuniform content):

> "For all sufficiently large n, for every f ∈ F_{n,3n}, with probability 1 − 2^{−Ω(n log n)} over {π_y} ... for all y ∈ {0,1}^{3n} and for all oracle circuits A of size n^{log n}, Pr_{x∼U_ℓ}[A^{V_f,π_y,{(π_y′,π_y′^{-1})|y′≠y}}(π_y(x)) = x] < 2^{−n log n}"

**What it realizes.** At `O_W = (V^π, V_f, T, PSPACE)`: Pessiland (a strongly
hard-on-average language in `NP^O ∩ coNP^O`, and no one-way functions), a 2-round
argument system for an `NP` language outside `BPTime(2^{o(n)})`, and - the structural
facts the coordinate question needs - `PSPACE ⊆ P^{O_W}` (the PSPACE oracle is a
component) and `NP^{O_W} ⊄ P^{O_W}` (the hard-on-average language is hard against
nonuniform polynomial time; `P^{O_W} ⊆ P/poly^{O_W}`). Theorem 2's oracle is
`(V_f, PSPACE)`, realizing a hard-on-average language in `NP` and no auxiliary-input
one-way functions. Wee says nothing about `GapLearn` or `MINLT`.

### 3. HN26 rev.1 - the two oracles are cited for two different things

S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland", STOC 2026, ECCC
TR26-052 rev.1, Section 1.3 (line 389 of the local text):

> "The first barrier is the relativization barrier. Wee [Wee06] presented an oracle under which Pessiland exists, and thus non-relativizing proofs are necessary for ruling out Pessiland. In fact, Theorem 1.3 is non-relativizing (see [Ko91; Hir22])."

The sentence keeps the two citations apart: Wee is cited for the **Pessiland** oracle;
Ko and Hir22 are cited for the **non-relativizing learning hardness**. HN26 nowhere say
the two oracles are related.

---

## TRIANGULATE

**Figures' verdict (first).** The Tether governs. A frame is a signature, not a
coordinate system, and there is no known transform between two frames (Symbols :111-112).
Two frames that hold the same atom may hold it by convergence, at maximum independence,
and only the provenance separates them (Fig 8 :50-51). A union adds nothing where the
overlap is high, and its surplus is mute until the residual is described (Fig 8 :12-15,
:19-21). Contact between a frame and one whose closure differs is what moves the bound
(Fig 6 :23), and an import gives access, not a new world (Fig 6 :25-26). A barrier is a
coordinate mismatch in pretext / context / subtext (Fig 14 :110-113, :163-165). Relativization
barriers are a fitted case, not tested forward (Fig 8 :56-57).

**Corroborates.**

- *Convergence at maximum independence* (Fig 8 :50-51): both oracles realize
  `NP^O ⊄ BPP^O`, but by different evidence - Wee by average-case hardness against
  nonuniform polynomial time, Hir22 by diagonalization against randomized machines.
  Two instruments, one reading. This is corroboration, not identity.
- *Contact is real* (Fig 6 :23): `A` (the MINLT-encoding half of Hir22's oracle) is in
  `PSPACE` (this loop's derivation below), so `A ∈ P^{O_W}`. The frames do touch.
- *Barrier as coordinate mismatch* (Fig 14 :163-165): the constructions differ in
  pretext (random permutation + PSPACE vs MINLT encoding + sparse diagonalization),
  context (`(V^π,V_f,T,PSPACE)` vs `A ∪ B`) and subtext (Pessiland / `NP^O ⊄ P^O` vs
  learning non-relativization / `NP^O ⊄ BPP^O`).
- *The literature keeps them apart* (HN26 §1.3): separate citations for separate jobs.

**Silent.** No source compares Hir22's `A` with Wee's `O`. No source says whether
`DistNP^A ⊄ HeurBPP^A` at Hir22's `A`. No source places the diagonalization set `B` in a
class relative to `O_W`. No source relativizes HN26's Cor 1.4.

**Conflicts / strain (a conflict re-censuses).**

1. *"Same coordinate" vs "closures differ".* Re-census: not a conflict. "Same
   coordinate" is a union of degree identity and property transfer. Wee's closure
   contains PSPACE; Hir22's contains a MINLT encoding and a sparse diagonalization. The
   closures differ, so identity is not given for free - but one-way access may still
   hold. The two statements are about different quantities (Fig 6 :41-43).
2. *The parent's conditional: "if A could be taken as O, then Cor 1.4 would not
   relativize because GapLearn^O ∈ BPP^O".* Re-census: the conditional is too strong as
   stated. Easiness of `GapLearn` does not transfer along one-way access, because the
   No-case hypothesis class grows with the oracle; and the parameters differ (Hir22's
   `g = t^{o(1)}`, constant gap, exact Yes; HN26's `σ1 = ℓ^{1-o(1)}`, `γ = o(1)`,
   `1−ε` Yes). It needs **mutual** reducibility plus a parameter reduction. It is a
   narrowing, not an error.
3. *"Hir22's A refutes the learning reduction" vs "Wee's O is the Pessiland oracle".*
   Re-census: different statements at different oracles. Hir22 refutes worst-case
   NP-hardness of learning at `A`; Wee witnesses Pessiland at `O`. Neither is a
   statement about the other.

No surviving conflict with the figures.

### RECURSE - the narrowing tree

```
R0  same coordinate?
├─ R1  degree relation
│   ├─ (a) A ≤_T O_W        HELD (A ∈ PSPACE ⊆ P^{O_W})
│   ├─ (b) B ≤_T O_W        OWED (B ∈ P/poly; no source)
│   ├─ (c) O_H = A+B ≤_T O_W   OWED (needs (b))
│   └─ (d) O_W ≤_T O_H      OPEN (no source; plausible false, not proved)
├─ R2  property transfer (needs R1 mutual + parameters)
│   ├─ (e) GapLearn easiness: true at O_H (constant gap, g=t^{o(1)}); at O_W under h^O OWED
│   ├─ (f) DistNP hardness: true at O_W; at O_H UNKNOWN
│   └─ (g) parameter alignment Hir22 regime -> σ1 regime: OWED
└─ R3  consequence for Cor 1.4
    ├─ (h) one oracle with DistNP hard AND GapLearn easy (h^X): OWED
    └─ (i) relativized Cor 1.4 fails: holds at O_W under plain-h; open under h^O
```

The smallest live piece is not on the coordinate branch: it is (h)/(f), the average-case
hardness at an oracle where learning is already easy (see VERDICT 5).

---

## THE LEGO LIST

Narrowed to the smallest pieces, each tagged HELD / OWED (mint named) / UNREACHABLE
(reading named) / GAP.

### HELD

1. **Hir22's construction, verbatim.** `O_H = A + B`, `A` defined by
   `x ∈ MINLT^A ⇔ x01^t ∈ A`, `B` sparse diagonalization against `BPP^{A+B}`; hence
   `Gap_g MINLT^{O_H} ∈ P^{O_H}` and `NP^{O_H} ⊄ BPP^{O_H}`, and via the relativizing
   Fact B.3, `Gap^{t,2ε}Learn^{O_H} ∈ BPP^{O_H}`. (Hir22 FOCS 2022, Appendix B,
   Prop B.1, Def B.2, Fact B.3, Lemma B.4.)
2. **Wee's construction, verbatim.** `O_W = (V^π, V_f, T, PSPACE)` (Construction 2;
   also Construction 1 and 3). Relative to it: a strongly hard-on-average language in
   `NP^O ∩ coNP^O`, no one-way functions, a 2-round argument system for an `NP`
   language outside `BPTime(2^{o(n)})` (Theorem 1). (Wee TCC 2006.)
3. **`PSPACE ⊆ P^{O_W}`.** Immediate from the PSPACE component (`PSPACE^{PSPACE} =
   PSPACE`, HLR Remark 2, carried from the parent; the component itself is read in Wee).
4. **`NP^{O_W} ⊄ P^{O_W}`.** The hard-on-average language is hard against nonuniform
   polynomial time (Wee Definition 2 / Lemma 5) and `P^{O_W} ⊆ P/poly^{O_W}`. (Parent's
   reading; the hardness quote is Wee's.)
5. **`A ∈ PSPACE`** (this loop's derivation, marked as inference). To decide `x ∈ A`,
   parse `x = y01^t` and decide `y ∈ MINLT^A` by the `P^A` algorithm, answering its
   oracle queries by recursion. A `t`-time `A`-oracle program queries only strings of
   length `≤ t`, and `|y01^t| = |y| + 1 + t > t`, so every recursive query is strictly
   shorter. The `P^A` machine is polynomial time at each level, so its space is
   polynomial at each level, and the depth is `|x|`; the sum over levels is polynomial.
   Hence `A ∈ PSPACE`.
6. **`A ∈ P^{O_W}`.** From 3 and 5: `PSPACE ⊆ P^{O_W}`.
7. **`B` is sparse with a short description.** At most `O(log n)` strings of length
   `≤ n`, each of `K_{O(n)}(x) ≤ O(log^2 n)`, and `{x ∈ B : |x| ≤ n}` describable in
   `O(log n) · O(log^2 n)` bits. Hence `B ∈ P/poly` (with that description as advice).
   (Hir22 Lemma B.4 proof.)
8. **Both oracles realize `NP^X ⊄ BPP^X`.** Hir22 by construction; Wee from the
   hard-on-average language hard against `P/poly` and `BPP ⊆ P/poly` (in the relativized world,
   `BPP^X ⊆ P/poly^X`).
9. **The literature cites them for different jobs.** Wee for the Pessiland oracle;
   Ko/Hir22 for the non-relativizing learning hardness. (HN26 §1.3.)
10. **The parameter mismatch.** Hir22's easiness is at constant gap `2ε`, exact Yes, and
    No-case factor `g(t) = t^{o(1)}`; HN26's is at `σ1 = ℓ^{1-o(1)}`, `γ = o(1)`,
    Yes at `1−ε`. Easiness at the former does not formally give easiness at the latter,
    even at one oracle: the No case at `σ1` must rule out a much larger hypothesis class.
11. **The property `GapLearn^X ∈ BPP^X` is not monotone in `X`.** Growing the oracle
    enlarges both the Yes-case hypothesis class and the No-case hypothesis class.
12. **Tether.** Frames are signatures with no known transform; convergence is not shared
    evidence; the union surplus is mute undescribed; contact moves the bound; a barrier
    is a coordinate mismatch. (Symbols :111-112; Fig 8 :12-15, :19-21, :50-51;
    Fig 6 :21-26, :41-43; Fig 14 :110-113, :163-165.)

### OWED (the mint is named)

1. **`B ∈ P^{O_W}`?** Mint named: *a proof that Hir22's diagonalization oracle `B` is
   computable in polynomial time with Wee's oracle* (or a refutation). With HELD 6 this
   would give `A+B ≤_T O_W`.
2. **`O_W ≤_T A+B`?** Mint named: *a proof that Wee's random-permutation/Pessiland oracle
   is computable from Hir22's `A+B`* (or a refutation). No source addresses it.
3. **One oracle with both properties under `h^X`.** Mint named: *an oracle `X` with
   `DistNP^X ⊄ HeurBPP^X` and `(GapLearn^X_{σ1}, D^X) ∈ HeurBPP^X` for every samplable
   `D^X`* - the parent's reversal (iii). This is what would decide that Cor 1.4 does not
   relativize, and it does not require the coordinate question.
4. **`GapLearn^{O_W}_{σ1} ∈ HeurBPP^{O_W}`?** Mint named: *the No-case at `O_W` under
   `h^O`* (parent's OWED 2). At `O_W` the LHS of Cor 1.4 is already HELD, so this one
   statement would fire non-relativization at Wee's oracle directly.
5. **`DistNP^{O_H} ⊄ HeurBPP^{O_H}`?** Mint named: *a hard-on-average `NP^{O_H}` language
   at Hir22's oracle* (or a proof that `HeurBPP^{O_H}` contains all of `DistNP^{O_H}`).
   With `GapLearn^{O_H} ∈ BPP^{O_H}` this would make `O_H` itself a refuting oracle, with
   no coordinate question at all.
6. **The parameter reduction.** Mint named: *a reduction from HN26's `σ1` promise to
   Hir22's `g = t^{o(1)}` promise (or the reverse) at one oracle*, or a convention
   pinning the two regimes.

### UNREACHABLE (under which reading)

1. **A verdict on the unrelativized world from any oracle reading.** An oracle reading is
   a contact (Fig 9 :60). Named: route-ceiling.
2. **A lower bound against a circuit class.** Not attempted. Named: route-ceiling.
3. **Reading the two documented non-relativizations as one barrier.** They are at
   different oracles, different parameters and different sides of the `GapLearn` promise;
   no source unifies them, and the unification is exactly OWED 3-6, not a reading.

### GAP

1. **No figure line names oracles as atoms, or `GapLearn`, `MINLT`, `HeurBPP`.** The
   bridge from closure/import to a relativized class is the reader's inference.
2. **No source places Hir22's `A` and Wee's `O` in one coordinate.**
3. **`B`'s exact complexity.** Only `B ∈ P/poly` is read; whether `B` is in PSPACE (or in
   `P^{O_W}`) is not established here. The stage construction simulates quasi-polynomial-time
   machines, so a polynomial-space simulation is not immediate.
4. **Whether `DistNP^A ⊄ HeurBPP^A` at Hir22's `A`.** Not in Hir22; `A` could be a
   Heuristica world.
5. **The hypothesis convention.** `h^O` is the parent's standard reading (from `MCSP` with
   oracle gates and `K^O`), not a theorem in HN26.

---

## VERDICT

From the figures first, then the world. Each answer is scoped to the pair of oracles and
to a convention.

**1. How exactly is Hir22's `A` built, and what does it realize?**
`O_H = A + B`, where `A` is the least set satisfying `x ∈ MINLT^A ⇔ x01^t ∈ A` (a
self-referential encoding that makes `MINLT^A` decidable in `P^A`), and `B` is a sparse
oracle built in stages to diagonalize against every randomized polynomial-time machine
(with `M_e` given time `n^{log n}` and `n` chosen so `4n^{log n} < 2^n`). Then
`Gap_g MINLT^{A+B} ∈ P^{A+B}` and `NP^{A+B} ⊄ BPP^{A+B}` (Hir22 Lemma B.4), and via the
relativizing reduction `GapLearn → Gap MINLT`, `Gap^{t,2ε}Learn^{O_H} ∈ BPP^{O_H}`
(Prop B.1). It realizes: learning is easy at a constant gap and `NP` is not in `BPP`.
It does **not** realize Pessiland, a hard-on-average language, or a PSPACE oracle.

**2. How exactly is Wee's `O` built, and what does it realize?**
`O_W = (V^π, V_f, T, PSPACE)`: verification oracles for a random permutation collection
`{π_y}` and a random function `f`, a trapdoor oracle for `π_y^{±1}` given a witness, and a
PSPACE oracle (Construction 2; Constructions 1 and 3 are the IR-style and second
constructions, all with a PSPACE oracle). It realizes Pessiland: a strongly
hard-on-average language in `NP^O ∩ coNP^O` and no one-way functions, plus a 2-round
argument system for an `NP` language outside `BPTime(2^{o(n)})` (Theorem 1). Structurally
it gives `PSPACE ⊆ P^{O_W}` and `NP^{O_W} ⊄ P^{O_W}`. It says nothing about learning.

**3. Do they share a coordinate - could `A` be `O` or a relative of `O`? What would prove or refute it?**
**Not shared as far as any source shows; the strong (mutual) reading is open, and the
one-way relation is only partly held.**
- Held one way: `A ∈ PSPACE ⊆ P^{O_W}` (HELD 5-6), so Wee's frame can compute the
  MINLT-encoding half of Hir22's oracle.
- Not held: `B ∈ P^{O_W}` (OWED 1). Without it, `A+B ≤_T O_W` is not established.
- Not held: `O_W ≤_T A+B` (OWED 2). Wee's oracle contains a random permutation/function
  and PSPACE; nothing read shows `A+B` computes it. `A+B` is built from a PSPACE-encodable
  set and a sparse set; `O_W` carries a random permutation, which is not in the closure of
  that description.
- The figures: the two frames differ in signature (pretext/context/subtext), they hold
  `NP ⊄ BPP` by convergence, and no transform is known (Symbols :111-112; Fig 14
  :110-113, :163-165; Fig 8 :50-51). The union surplus is undescribed and mute
  (Fig 8 :19-21).
- What would prove sharing: `B ∈ P^{O_W}` **and** `O_W ≤_T A+B` (mutual reducibility).
  What would refute it: a proof that `O_W ∉ P^{O_H}` (for example, a proof that `A+B`
  cannot compute a random permutation oracle) or that `B ∉ P^{O_W}` together with a proof
  that `O_W ∉ P^{A}`.
- The honest one-sentence reading: **`O_H` is, at best, a subframe of `O_W`; `O_W` is a
  strictly different and stronger frame. Their agreement on `NP ⊄ BPP` is convergence,
  not identity.**

**4. What are the consequences of each answer?**
- *If mutual reducibility held* (and the parameter reduction existed): the two `GapLearn`
  problems would be poly-equivalent, so easiness at `O_H` would give
  `GapLearn^{O_W}_{σ1} ∈ HeurBPP^{O_W}`, and with `DistNP^{O_W} ⊄ HeurBPP^{O_W}` (HELD)
  Cor 1.4 would **not** relativize. That is the parent's reversal (iii).
- *As it stands (not shared)*: nothing transfers. The route **stays open**. This is not a
  confirmation of the route - it is the absence of a refutation.
- *Even one-way `A+B ≤_T O_W` would not be enough*: `GapLearn` easiness does not transfer
  upward because the No-case hypothesis class grows (HELD 11), and the parameters differ
  (HELD 10). The transfer needs mutual reducibility **and** a parameter reduction.
- *Under the plain-hypothesis convention*, `O_W` already has both properties
  (`GapLearn^{O_W}_{σ1} ∈ BPP^{O_W}` from `PSPACE ⊆ P^{O_W}` and `GapLearn ∈ PSPACE`;
  parent `loop_wee_oracle.md`), so relativized Cor 1.4 already fails at `O_W` there and
  the coordinate question is moot. Under the standard `h^O` convention it is live.
- *A sharper route than the coordinate question*: `O_H` itself already has
  `GapLearn^{O_H} ∈ BPP^{O_H}`. If `DistNP^{O_H} ⊄ HeurBPP^{O_H}` then `O_H` alone
  refutes relativized Cor 1.4, no coordinate comparison with Wee needed. That statement is
  OWED.

**5. What is the smallest live piece?**
For the coordinate question: **`B ∈ P^{O_W}`** (OWED 1) - one reducibility, with `A`'s
side already held. For what the parent actually wants: **the No-case at `O_W` under
`h^O`**, `(GapLearn^{O_W}_{σ1}, D^O) ∉ HeurBPP^{O_W}` for some `D^O` (OWED 4), because
`O_W` already carries the `DistNP` hardness and this one statement would fire
non-relativization there; equivalently **one oracle with both properties** (OWED 3). The
smallest piece that would use Hir22's `A` directly is `DistNP^{O_H} ⊄ HeurBPP^{O_H}`
(OWED 5).

**The coordinate question, answered.** Hir22's `A` and Wee's `O` are **not shown to be
the same coordinate, and the strong reading is not the one the record supports**. What
the record supports: they are two frames that converge on `NP ⊄ BPP`; the MINLT-encoding part of Hir22's oracle is inside Wee's polynomial-time reach; the diagonalization part is not placed; Wee's oracle carries a PSPACE component and a random permutation that Hir22's does not. The parent's conditional is therefore narrowed: even mutual coordinate identity would need the parameter reduction, and coordinate identity is not held.

**Cost if wrong.** Reading them as the same coordinate when they are not would spend
effort on a transfer that has no step (Fig 6 :21); reading them as different when they are
mutually reducible would abandon the one route that would fire (iii). Both are
recoverable: the record is additive (Fig 6 :42-43).

**Undoable.** Yes. Every row is oracle-scoped and parameter-scoped and re-readable
(Fig 1 :19).

**Reversed by.** (i) A proof that `B ∈ P^{O_W}` - one-way coordinate inclusion. (ii) A
proof that `O_W ≤_T A+B` - with (i) would make the coordinate mutual. (iii) A single
oracle `X` with `DistNP^X ⊄ HeurBPP^X` and `(GapLearn^X_{σ1}, D^X) ∈ HeurBPP^X` under
`h^X` - would show Cor 1.4 is not relativizing, without the coordinate question.
(iv) A proof that `GapLearn^{O_W}_{σ1} ∈ HeurBPP^{O_W}` - fires non-relativization at
Wee's oracle directly. (v) A proof that `DistNP^{O_H} ⊄ HeurBPP^{O_H}` - makes Hir22's
oracle the refuting one. (vi) A parameter reduction between Hir22's `g = t^{o(1)}` regime
and HN26's `σ1` regime - needed for any easiness transfer. It is *not* reversed by an
oracle separation read as a verdict, nor by any P vs NP claim (none is made).

**No-claim check.** No P=NP or P≠NP claim is made. No OWF-exists or OWF-does-not-exist
claim is made about the unrelativized world (`¬OWF^{O_W}` is reported as Wee states it,
about the relativized world). No Pessiland-holds or Pessiland-is-ruled-out claim is made
about the unrelativized world. No lower bound against any circuit class is attempted.
Relativized facts are reported as the sources state them, about oracle classes; the
unrelativized conditions are definitions and open implications. P VS NP: OPEN.
THE KERNEL IS THE ARBITER.

---

## SOURCES

**Tether / record (primary).**
- `watson/FIGURES_TEXT.md` - the figures as text (Fig 1, 2, 6, 8, 9, 14 and the Symbols
  table quoted at the governing lines; searched for coordinate, frame, anchor, oracle,
  closure, contact, union, surplus, convergence, import).
- `PvNP-Lean/papers/loop_rel_cor14.md` - the parent room (Run 1450): the relativized
  Cor 1.4, GAP 3 (the same-coordinate question), reversal (iii).
- `PvNP-Lean/papers/loop_sigma1_weeo.md` - the sigma1 room (Run 1448): Proposition P, the
  PSPACE-relativizing obstruction.
- `PvNP-Lean/papers/loop_wee_oracle.md` - Wee's oracle inventory, the plain-`h` easiness
  derivation, `PSPACE ⊆ P^O`.
- `PvNP-Lean/papers/hn26_convention_reading.md` - the `h^O` convention.

**World search (secondary; opened this run, two searches).**
- Shuichi Hirahara, "NP-Hardness of Learning Programs and Partial MCSP", FOCS 2022,
  pp. 968-979, DOI 10.1109/FOCS54457.2022.00095; full version ECCC TR22-119 - the FOCS
  proceedings PDF (pp. 1-12) and the ECCC full text (48 pp.), Appendix B read at
  pp. 36-38: Proposition B.1, Definition B.2, Fact B.3, Lemma B.4 and its proof.
- Hoeteck Wee, "Finding Pessiland", TCC 2006, LNCS 3876, pp. 429-442, DOI
  10.1007/11681878_22 - the author's PDF (14 pp.): Theorems 1-2, Constructions 1-3,
  Remark 2, Lemmas 2, 4, 5.
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland", STOC 2026, ECCC
  TR26-052 rev.1 - the local fetched text, Section 1.3 (line 389).

**Named within the sources but not opened this run (not cited for any claim).**
- Ker-I Ko, "On the Complexity of Learning Minimum Time-Bounded Turing Machines", SIAM
  J. Comput. 20(5), 1991 - carried through HN26's citation and the parent room.
- H. Goldberg, V. Kabanets, Z. Lu, I. C. Oliveira, "Probabilistic Kolmogorov Complexity
  with Applications to Average-Case Complexity", CCC 2022; S. Hirahara, Z. Lu, H. Ren,
  "Bounded Relativization", CCC 2023 - carried from the parent rooms; not re-opened.
- R. Impagliazzo, S. Rudich - the first relativized Pessiland construction, as reviewed
  in Wee 2006.
- T. Baker, A. Gill, R. Solovay, 1975 - the oracle template.
