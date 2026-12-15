# WATSON-Tether loop - the relativized Corollary 1.4: an O-relativizing average-case reduction at Wee's oracle

Read-only loop. Grade: read-grade. No builds, no record edits, no commits.
Subagent output. Sources: the Tether figures (`watson/FIGURES_TEXT.md`, read at the
governing lines), the parent rooms `loop_lemma_m.md` (Run 1449), `loop_sigma1_weeo.md`
(Run 1448), `loop_relativizing_branch.md`, `hn26_convention_reading.md`, the local HN26
rev.1 text (`banks/tr26052_fetched/TR26-052_rev1_FETCHED_2026-12-11.txt`), and the
published sources opened this run (listed in SOURCES; nothing is cited that was not read).

No claim about P vs NP is made anywhere in this note. No lower bound against any
circuit class is attempted. Where a source states a collapse or a separation of
relativized classes, it is reported as the source states it, never asserted about the
unrelativized world. An oracle reading is a CONTACT, never a verdict.

---

## QUESTION

The object is the **O-relativized Corollary 1.4**:

> **(RelCor1.4)_O.** At `O = Wee's oracle`, under the oracle-program convention `h^O`:
> `DistNP^O NOT SUBSET HeurBPP^O ⇒ (GapLearn^O_{sigma_1}, D^O) NOT IN HeurBPP^O`
> for some polynomial-time samplable `D^O` with advice `ell`.

**Why this question.** The Lemma M loop (`loop_lemma_m.md`, Run 1449) proved that the
`K^O` extraction is **O-monotone** - both the counting lower bound and the extraction upper
bound hold at every oracle, PSPACE included - and therefore is not the O-specific
ingredient. It located the O-specific fact as `DistNP^O NOT SUBSET HeurBPP^O` (true at
Wee's `O`, false at `PSPACE`) and named the smallest live piece as a relativized
Corollary 1.4: the O-relativizing **average-case** reduction that would transfer that
source hardness to `GapLearn^O` at `sigma_1`.

The sub-questions:

1. What exactly is HN26's Corollary 1.4, and what does its reduction use?
2. Which parts of that reduction relativize, and which do not? [GKLO says which
   reductions relativize under which class collapses.]
3. At Wee's `O`, does the reduction go through? What blocks it if not?
4. If it does relativize, what would that give - HARD at Wee's `O`, or a contradiction
   with Proposition P?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

**R (the residual) is** the gap between two readings of the same reduction: "at `O` the
reduction transfers the source hardness into `GapLearn^O`" and "at some oracle the same
reduction provably cannot transfer it". It is a claim of the form "property X holds at
`O`" against a background where X is not oracle-uniform.

**R's arity.** Six slots, read separately (Fig 9 :22 "arity · symmetry · scale"):

| slot | the object | status |
|---|---|---|
| a | the source: a distributional problem `(L, D_L)` with `L ∈ NP^O`, hard against `HeurBPP^O` | fixed by hypothesis at `O` (Wee) |
| b | the target: `(GapLearn^O_{sigma_1}, D^O)` | fixed by HN26's parameters |
| c | the oracle `O` | two readings: Wee's `O`, and a comparison oracle (PSPACE; Hir22's `A`) |
| d | the reduction `R^O`: correctness (yes/no), samplability, domination | the unread slot |
| e | the transfer lemma: average-case preservation along `R^O` | standard, oracle-uniform (derived below) |
| f | the reading: true / false at each oracle | per oracle |

**R's symmetry.** Asymmetric, and in a specific way. "The reduction is correct at `O`" and
"the reduction fails at some oracle" are two separate one-oracle statements. A single
oracle where it fails kills "correct at every oracle"; a single oracle where it holds does
not establish "correct at `O`". So the honest form is a *pair* of readings, and each is
per-oracle (Fig 1 :19 "The residual is indexed by object slot, not aggregated"; Fig 1 :42
"The gap is measured per object, not per step").

**R's scale.** Per oracle, per distribution, per string length, per parameter
(`sigma_1 = ell^{1-o(1)}`, `gamma = o(1)`, advice `ell`, size `s`). Class-scale for the
surrounding statement: all `HeurBPP^O` schemes, all samplable `D^O`.

**Domains, by actors / currency / anchor** (Fig 4 :20 "Only the actors, the currency and
the anchor change."; Fig 10 :68):

| | this question |
|---|---|
| **actors** | the `NP^O` verifier `V^O`; the PCP reduction and the Minzer CSP step; the `GapDMMSA^O` instance `z`; the sampler `D^O`; the extraction set `B`; the distinguisher `D_h` built from `h`; the hypothesis `h^O`; the `HeurBPP^O` scheme; the counting bound; `K^O` |
| **currency** | two (Fig 12 :125-130): *bits* (program length `s`, `sigma_1 s`, advice `ell`) and *actions* (queries to `O`, samples from `E`, calls to `V^O`) |
| **anchor** | `DistNP^O NOT SUBSET HeurBPP^O` at `O` (Wee's hard-on-average language) and the correctness of `R^O` - neither updates on what the loop hopes the reduction says (Fig 2 :33 "The anchor must not update.") |

**Partition or union?** Union, not partition (Fig 9 :54-58). "The reduction is correct at
`O`", "the average-case transfer holds", and "`GapLearn^O` is hard at `sigma_1`" share the
field `O` but are different questions. In particular **"Corollary 1.4 relativizes" is not
the same statement as "Theorem 1.3 relativizes"**: Theorem 1.3 is worst-case NP-hardness,
Cor 1.4 is an implication whose hypothesis is average-case hardness. They are bundled in
HN26's proof, and this loop keeps them apart.

---

## TETHER

Searched `FIGURES_TEXT.md` for: `reduction`, `transfer`, `reach`, `closure`, `witness`,
`settle`, `relativiz`, `import`, `record`. Quoted verbatim before concluding; each is
strain-tested. The governing figures are Fig 6 (closure / reach / import), Fig 9 (the
witness is imported; filters vs verdicts), Fig 8 (underivable vs unreachable; relativization
as a fitted case), Fig 12 (the bond is priced; two currencies), and Fig 10 (carry, never
author).

### Fig 6 - closure, reach, and what moves the wall

> Fig 6 :21-23 - "MINT composes inside the closure and can never add an atom. NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure. No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 6 :41-43 - "AMENDMENT · the wall moves outward on import. It also moves inward, and this figure is silent on that. What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted. So the closure and the reach are two quantities: one monotone, one not."

**Application.** The reduction is a composition: a PCP step, a learning step, a
distributional transfer. `:21-23` says a composition stays inside its closure and the
bound moves only on contact with a differing frame. Wee's `O` and the PSPACE oracle are
such frames, and so is Hir22's oracle `A`. But the *reduction* need not move with them -
the parent already found the extraction is monotone, i.e. lives in the intersection. `:41-43`
is the shape of the whole question: adding an oracle grows the record (`K^O <= K + O(1)`)
while the reach - which reductions are correct - is derived and can fall. The reach does
fall at Hir22's `A` (WORLD 3). The two quantities are read separately.

### Fig 9 - the witness is imported; filters vs verdicts

> Fig 9 :13-19 - "the witness / a frame whose / closure differs / the edge can only be named from beyond it / ... / the witness is always imported"

> Fig 9 :22 - "arity · symmetry · scale"

> Fig 9 :44 - "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."

> Fig 9 :60 - "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

**Application.** `(RelCor1.4)_O`'s witness, if it exists, must be an O-specific use of
`NP^O NOT SUBSET P^O` - an imported atom, since `O`'s closure differs from PSPACE's. A
failed search for that use at `O` is not a proof it is absent (`:44`). `:60` is the
discipline: "the reduction relativizes" is a *verdict* about oracles, not a filter to be
declared from the fact that each piece looks oracle-uniform.

### Fig 8 - underivable vs unreachable; relativization is a fitted case

> Fig 8 :32 - "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."

> Fig 8 :40-43 - "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

> Fig 8 :56-57 - "How to read the claims here. Rules 1 to 3 are proved theorems. The triangulation claim fits four cases already known and has not been tested forward: ... the relativization barriers in complexity theory."

**Application.** `:40-43` is the distinction this loop turns on. "The PCP theorem does
not relativize" is an *underivable-at-some-oracle* fact (a named oracle exists), not an
underivable-at-`O` fact. `:56-57` keeps relativization a *fitted* case, "not tested
forward" - so the figures license the shape of a barrier, never the answer at `O`.

### Fig 12 - the bond is priced; two currencies

> Fig 12 :99-102 - "A bond costs what it could have been, and nothing more. The price of an arrangement is the choice it records, so it is logarithmic in the number of bonds available. With one bond type the term is zero, and it rises as the vocabulary of bonds grows, and only then. A bond that costs nothing is a bond that carries nothing, which is the flat case."

> Fig 12 :125-130 - "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds."

**Application.** The reduction's output is a bond: a `GapLearn^O` instance whose price is
in bits (the hypothesis length) and actions (the samples and the `O`-queries). If the
learning step were oracle-uniform, the bond would carry no O-specific information and the
pair `(O, PSPACE)` would price it identically - the flat case. The two currencies are read
apart: the extraction is priced in bits and was found monotone; the `O`-queries are priced
in actions and are not yet bounded.

### Fig 10 - carry, never author

> Fig 10 :37-41 - "it carries only what it did not author, and as little as it can / every atom carried is a discovery the frame did not have to make / → carry, never author"

**Application.** A proof of `(RelCor1.4)_O` may *carry* the source hardness (Wee's, which
it did not author) and the extraction bound (which it did not author); it may not *author*
O-specificity by naming `NP^O NOT SUBSET P^O` without a step that uses it. That is the
exact gap this loop finds.

### Strain tests

1. **"Atom" language.** The figures' import is over atoms in a library; an oracle is not
   an atom and a reduction is not a term. The closure-internal vs imported distinction
   transfers; the word strains. Recorded as strain, not conflict.
2. **"Witness" language.** Fig 9's witness is a frame whose closure differs. A reduction
   is a witness only in the loose sense of "certificate for the implication". Strain.
3. **No figure line names `GapLearn`, `DistNP`, `HeurBPP`, `sigma_1`, `PCP`, `PSPACE`,
   or the hypothesis convention.** The bridge from closure/import to a reduction is the
   reader's inference. Recorded as GAP.

---

## WORLD

Sources opened this run (five web searches; Tether figures remain primary). HN26 rev.1
was read from the local fetched text.

### 1. HN26, "A Sharp Characterization of Pessiland" (STOC 2026; ECCC TR26-052 rev.1)

**Corollary 1.4, verbatim** (rev.1 lines 186-194):

> "Corollary 1.4. There exist functions `ε(ℓ),γ(ℓ) = o(1)`, and `σ(ℓ) = ℓ^{1−o(1)}` such that for every sufficiently large `ℓ ∈ N`, the following are equivalent. • `DistNP ⊄ HeurBPP` (i.e., there is a problem in `NP` that is hard on average with respect to some polynomial-time samplable distribution). • `(Gap^{ε(ℓ),γ(ℓ)}_{σ(ℓ)}Learn[ℓ],D) ∉ HeurBPP` for some polynomial-time samplable distribution `D`. (i.e., `Gap^{ε(ℓ),γ(ℓ)}_{σ(ℓ)}Learn[ℓ]` is hard on average with respect to `D`)."

**What its reduction uses** (rev.1 lines 179-186, immediately after Theorem 1.3):

> "Since this NP-hardness is proved by nonadaptive reductions, we obtain some polynomial-time samplable distribution `D` (naturally induced by the reduction) with respect to which the average-case analogue of `Gap^{ε,γ}_{σ}Learn[ℓ]` is `DistNP`-complete (i.e., complete for an average-case analogue of `NP`), where `D` is a distribution over instances of `Gap^{ε,γ}_{σ}Learn[ℓ]` (i.e., it chooses parameters `n,s` and the description of an example oracle `E`, which can be represented as a circuit.)"

So Cor 1.4's forward direction is **Theorem 1.3's many-one reduction plus a Levin
average-case transfer**. Theorem 1.3 is built from two reductions (rev.1 lines 429-432):

> "Our main theorems are established based on the following three reductions: 1. An improved reduction from NP to GapDMMSA; 2. Hirahara's reduction from GapDMMSA to GapLearn [Hir22]; 3. A reduction from GapLearn to the task of inverting an auxiliary-input one-way function."

Reduction 1 is Theorem 1.8:

> "Theorem 1.8. For every sufficiently large `ℓ ∈ N`, `Gap^{ε(ℓ),γ(ℓ)}_{σ(ℓ)}F[ℓ]-CMMSA` is NP-hard under randomized many-one reductions for some functions `γ(ℓ) = o(1)`, `ε(ℓ) = o(1)`, and `σ(ℓ) = ℓ^{1−o(1)}`."

Reduction 2 is Lemma 5.1:

> "Lemma 5.1. There exists a universal constant `c_U ≥ 0` such that the following holds. ... The problem `Gap^{ε,γ}_{σ}S_ℓ-DMMSA` is reducible to `Gap^{ε,5γ}_{0.49σ}Learn[ℓ+2⌈log(ℓ+1)⌉+c_U]` as follows: There exists a randomized polynomial-time algorithm `R` such that, for given `Gap^{ε,γ}_{σ}S_ℓ-DMMSA`-instance `z = (D,w,1^n,s)` and randomness `z′ ~ {0,1}^λ`, ... `R` produces a distribution `E_{z,z′}` over `{0,1}^{n′} × {0,1}` and a size parameter `s′ := ⌈2sλ⌉` such that • `{E_{z,z′}}` is samplable with advice complexity at most `ℓ+2⌈log(ℓ+1)⌉+c_U`. • (Completeness) ... • (Soundness) If `z` is a no instance, then with probability `1−negl(|z|)` over the choice of `z′`, there is no program `h` of size `0.49σ·s′` such that `Pr[h(x)=b] ≥ 1/2 + 5γ/2`."

The soundness proof is the `K`-extraction argument (Lemma 3.7 at rev.1 968-980, used at
1844-1884; the counting bound at 1857-1867).

**On non-relativization** (Section 1.3, rev.1 lines 389-395):

> "The first barrier is the relativization barrier. Wee [Wee06] presented an oracle under which Pessiland exists, and thus non-relativizing proofs are necessary for ruling out Pessiland. In fact, Theorem 1.3 is non-relativizing (see [Ko91; Hir22]). Thus, it may be possible that the inapproximability factor `σ(ℓ) = O(ℓ)` of Theorem 1.5 can be improved to `σ(ℓ) = ℓ^{1−o(1)}` by relativizing proofs, which is sufficient for ruling out Pessiland. Whether there is a relativizing barrier for improving Theorem 1.5 or not is left as an important open question."

And on the learner's access (rev.1 1952-1954): "the Theorem 1.3 states the result in a
setting where only access to samples is provided (as defined in Definition 1.2). The proof
above also works in the stronger setting where the learner is given the description of
the underlying distribution for learning."

### 2. Ko 1991 - the first relativization barrier for learning programs

Ker-I Ko, "On the Complexity of Learning Minimum Time-Bounded Turing Machines",
SIAM J. Comput. 20(5):962-986, 1991, DOI 10.1137/0220059 (also COLT 1990).
Opened: the SIAM abstract (websearch), and the passage of Allender's survey
"Ker-I Ko and the Study of Resource-Bounded Kolmogorov Complexity" (2020) that the
search returned.

> (Ko, abstract) "These problems are attacked by the approach of relativization. It is shown that for certain variations of the problems, they could be either polynomial-time computable or not polynomial-time computable, depending on different oracles. Furthermore, there are oracles relative to which they are not complete for `NP` under the polynomial-time Turing reductions, but are complete for `NP` under the strong `NP` reductions."

> (Allender, survey) "Given any oracle `A`, one can define a relativized measure `LT^A`, merely by giving the machine `U` access to `A`; for any `A`, the set `MinLT^A := {(Y,N,0^s,0^t) : LT^A(Y,N,t) ≤ s}` is in `NP^A`. Ko showed that there are oracles `A` relative to which `MinLT^A` is not `NP^A`-complete under polynomial time Turing reductions. In other words, the question of whether this version of the canonical learning theory problem is NP-complete cannot be answered via relativizing techniques."

**What it establishes.** In the relativized world the program `U` gets the oracle - the
`h^O` convention is the one Ko and the survey use. And the NP-completeness of the learning
problem is **not oracle-uniform**: there are oracles where it is not `NP^A`-complete.

### 3. Hirahara 2022 - the non-relativization is explicit and at named parameters

Shuichi Hirahara, "NP-Hardness of Learning Programs and Partial MCSP", FOCS 2022,
pp. 968-979, DOI 10.1109/FOCS54457.2022.00095 (ECCC TR22-119). Opened: the FOCS abstract
and Appendix B text as returned by the search.

> (abstract) "Ko (COLT'90, SICOMP'91) explicitly raised this open question and demonstrated its difficulty by proving that there exists no relativizing proof of NP-hardness of learning programs. In this paper, we overcome Ko's relativization barrier and prove NP-hardness of learning programs under randomized polynomial-time many-one reductions. Our result is provably non-relativizing ..."

> (Appendix B) "Proposition B.1. Let `t` be any polynomial and `ε ∈ (0,1)` be any constant. Then, there exists an oracle `A` such that `Gap^{t,2ε}Learn^A ∈ BPP^A` and `NP^A ⊄ BPP^A`."

> (Appendix B) "Definition B.2 ([Ko91]). For a function `g : N → N` and an oracle `A`, the problem `Gap_gMINLT^A` is defined as follows: ... an `A`-oracle program `M^A` is consistent with `S` if `M^A(x) = b` for every `(x,b) ∈ S`. ... Yes: There exists an `A`-oracle `t`-time program of size `s` consistent with `S`. No: No `A`-oracle program of size `s+g(t)` is consistent with `S`."

> (Appendix B) "Fact B.3. Let `t, ε` be as in Proposition B.1. Let `g` be any function such that `g(t) = t^{o(1)}`. Then, `Gap^{t,2ε}Learn` is reducible to `Gap_gMINLT` under polynomial-time randomized reductions. Moreover, this statement can be relativized."

**What it establishes.** At some oracle `A`, the learning problem is *easy* (`∈ BPP^A`)
while `NP^A ⊄ BPP^A`. That is a concrete oracle where the hypothesis class is weak but the
worst-case learning task is decided. It is the exact non-relativization HN26 cite. Note the
parameters: a constant gap `2ε` and a `σ`-regime tied to `s·n`, **not** HN26's
`σ_1 = ℓ^{1-o(1)}` with `γ = o(1)`.

### 4. GKLO 2022 - which average-case reductions relativize

Halley Goldberg, Valentine Kabanets, Zhenjian Lu, Igor C. Oliveira, "Probabilistic
Kolmogorov Complexity with Applications to Average-Case Complexity", CCC 2022,
LIPIcs 234, 16:1-16:??, DOI 10.4230/LIPIcs.CCC.2022.16. Opened: the Dagstuhl PDF text.

> "We finish this section with a technical remark about relativization. The fact that `pK^t` allows us to avoid the use of a PRG implies that our proofs relativize, i.e., the results stated above hold in the presence of any oracle. In particular, we can show that for any oracle `A`, `DistNP^A ⊆ AvgBPP^A ⇒ UP^A ⊆ RTIME^A[2^{O(n/log n)}]`."

> "It is not known whether the previous (deterministic) worst-case to average-case reduction for `UP`, which assumes `DistNP ⊆ AvgP`, holds with respect to an arbitrary oracle. More precisely, its proof depends on a PRG from [BFP05], whose proof relies on non-relativizing techniques. (In contrast, it was observed in [HN21] that one can obtain an alternate (relativized) PRG under the assumption that `DistP^{NP} ⊆ AvgP`, so the worst-case to average-case reduction for `NP`, which assumes `DistΣ_2^P ⊆ AvgP`, relativizes.)"

> "there is an oracle `O` such that `DistPH^O ⊆ AvgP^O` but `UP^O ∩ coUP^O ⊄ BPTIME^O[2^{n/ω(log n)}]`."

**What it establishes.** The general lesson, from a source that read it: average-case
reductions at `DistNP` are exactly where relativization is *not known*; they relativize
under a stronger distributional assumption (`DistΣ_2^P ⊆ AvgP`), and a PRG-based proof can
fail to relativize. This is the same shape as the PCP/learning steps below - and it is a
warning about any step that leans on a PRG. (GKLO's statement is about worst-case-to-
average-case reductions, a different shape from HN26's many-one distributional reduction;
it corroborates the zone, it does not decide HN26's step.)

### 5. HLR 2023 - bounded relativization

Shuichi Hirahara, Zhenjian Lu, Hanlin Ren, "Bounded Relativization", CCC 2023, LIPIcs 264,
6:1-6:45, DOI 10.4230/LIPIcs.CCC.2023.6. Opened: the Dagstuhl PDF text.

> "For a complexity class `C`, we say that a statement is `C`-relativizing if the statement holds relative to every oracle `O ∈ C`."

> "Proposition 1. For every oracle `O ∈ PSPACE`, `IP^O = PSPACE^O`."

> "Remark 2. ... under this definition, `PSPACE^{PSPACE} = PSPACE`."

**What it establishes.** The vocabulary in which Proposition P (parent) says the
*hardness* statement is not PSPACE-relativizing. But see the verdict: the *implication*
Cor 1.4 is a different statement, and `PSPACE` does not refute it.

### 6. PCP does not relativize

Lance Fortnow, "The Role of Relativization in Complexity Theory", and Charanjit S. Jutla,
Anindya C. Patthak, Atri Rudra, "On the Relativization of Probabilistically Checkable
Proofs". Opened: their text as returned by the search.

> (Fortnow, Theorem 5.2) "For some oracle `A`, `NP^A` is not contained in `∪_j PCP^A(n^j; n^k)` for any fixed `k`."

> (Fortnow, Theorem 11) "If `O` is any oracle that satisfies local checkability, • `IP^O = PSPACE^O`, • `MIP^O = NEXPTIME^O`, and • `PCP(log n,1)^O = NP^O`."

> (Jutla-Patthak-Rudra, abstract) "It is known that the PCP theorem `NP = PCP(log n, 1)` does not relativize. ... we show that the gap amplification part of the proof does relativize."

**What it establishes.** The PCP step inside HN26's reduction 1 is a second, independent
non-relativizing ingredient: there are oracles where `NP^A ⊄ PCP^A`, though the PCP
characterization does hold at oracles satisfying local checkability. Whether Wee's `O`
satisfies local checkability is not established in any source read.

---

## TRIANGULATE

**Figures' verdict (first).** The Tether governs the reading. The reduction is a
composition, and composition stays inside a closure; only contact with a differing frame
moves the bound (Fig 6 :21-23). Adding an oracle grows the record while the reach is
derived and can fall (Fig 6 :41-43). A witness is imported, never composed from inside
(Fig 9 :13-19); a failed search proves nothing (Fig 9 :44); an oracle reading is a filter
unless a witness hands the verdict (Fig 9 :60). Underivable-at-some-oracle and
unreachable-at-`O` are different facts (Fig 8 :40-43), and relativization is a *fitted*
case, not tested forward (Fig 8 :56-57). A bond that carries no O-specific choice carries
nothing (Fig 12 :99-102), and bits and actions are two currencies (Fig 12 :125-130). A
proof may carry what it did not author, never author it (Fig 10 :37-41).

**Corroborates.**

- *Two quantities, record vs reach* (Fig 6 :41-43): the reduction's oracle-independent
  pieces (extraction, transfer, converse) form the monotone record side; the reach
  (whether the reduction is correct) is exactly what falls at Hir22's `A`.
- *Relativization is a fitted case* (Fig 8 :56-57): the PCP and learning non-relativizations
  are two fitted instances, each at a named oracle, neither tested forward at `O`.
- *The bond is priced by arrangement* (Fig 12 :99-102): the extraction turned out flat
  (oracle-monotone) - it carries no O-specific choice - which is why the O-specific
  content has to be carried by the source hypothesis and by whatever the reduction does
  with `NP^O NOT SUBSET P^O`.

**Silent.** No figure or source read says whether `(RelCor1.4)_O` holds at Wee's `O`. Wee
does not mention `GapLearn`; HN26 do not relativize their characterization; Hir22 gives an
oracle where the learning problem is easy but does not evaluate `DistNP^A` there; Ko's
result is about completeness, not about Cor 1.4; none of the average-case sources treat
Wee's oracle.

**Conflicts / strain (a conflict re-censuses).**

1. *"Theorem 1.3 is non-relativizing" vs "the pieces of Lemma 5.1 look oracle-uniform".*
   Re-census: not a conflict. The documented non-relativization is about worst-case
   NP-hardness of the learning problem (Ko; Hir22 Prop B.1), which is stronger than what
   Cor 1.4 needs. It does not by itself say Cor 1.4 fails at any oracle where
   `DistNP^A NOT SUBSET HeurBPP^A`. It is a narrowing: Theorem 1.3 and Cor 1.4 are
   different statements and only the first is known non-relativizing.
2. *The parent's O-monotone extraction vs Hir22's PRG-based proof.* The parent's HELD 4
   rests on the extraction being counting (T1) plus monotonicity (T2). Hir22's abstract
   says "We utilize black-box pseudorandom generator constructions, such as the
   Nisan-Wigderson generator, as a one-time encryption scheme secure against a program
   which 'does not know' a random function." GKLO (WORLD 4) shows a PRG-based proof can
   fail to relativize. This loop did not re-open Hir22's extraction proof, so it records a
   **strain**, not a reversal: the extraction's oracle-uniformity is the parent's reading,
   and the place to test it is that PRG/encryption argument.
3. *"Cor 1.4 is not PSPACE-relativizing" vs the statement.* Re-census: Cor 1.4 at `PSPACE`
   has a false hypothesis (`DistNP^{PSPACE} ⊆ HeurBPP^{PSPACE}`), so the implication is
   vacuously true there. Proposition P kills the *hardness* statement at `PSPACE`, not the
   *implication*. So a relativizing proof of Cor 1.4 is not excluded by Proposition P - an
   important asymmetry with the σ1-hardness question.

No surviving conflict with the figures.

---

## THE LEGO LIST

Narrowed to the smallest pieces, each tagged HELD / OWED (mint named) / UNREACHABLE
(reading named) / GAP.

### HELD

1. **Cor 1.4, verbatim, and its anatomy.** HN26 rev.1 186-194: `DistNP ⊄ HeurBPP` iff
   `(GapLearn_{σ1}, D) ∉ HeurBPP` for some samplable `D`. Forward = Theorem 1.3's
   many-one reduction (NP → GapDMMSA → GapLearn) plus the average-case transfer along
   nonadaptive reductions; converse = `GapLearn ∈ NP` (HN26 rev.1 179-186).
2. **The converse direction relativizes.** Under `h^O`, `GapLearn^O ∈ NP^O`: the Yes case
   is "exists `h^O` of length `≤ σs` with agreement `≥ 1−ε`", verified in `P^O` from
   samples. Hence `(GapLearn^O, D^O) ∉ HeurBPP^O ⇒ DistNP^O ⊄ HeurBPP^O` at every oracle.
   (This loop's reading; it is the trivial direction.)
3. **The average-case transfer is oracle-uniform** (this loop's derivation, with the
   standard caveats). Suppose `R^O` is a polynomial-time many-one reduction from `L` to
   `GapLearn^O`, `R` is dominating (poly-bounded fibers) and `D^O` is samplable with
   advice. Then `R(D^O)` is samplable with advice, and any `HeurBPP^O` scheme `A^O` for
   the image composes to one for `(L, D^O)`: `A^O ∘ R^O`. Contrapositive: `(L,D^O)` hard ⇒
   image hard. The only oracle-dependent inputs are `R^O`'s correctness at `O` and its
   domination; neither is a K-complexity fact. (The randomized-reduction bookkeeping is a
   carried technical condition, HN26 assert it.)
4. **The `K`-extraction half of Lemma 5.1 is O-monotone.** Counting is oracle-robust
   (`K^O(f_T) ≥ w(T)λ − 3|z| − c_O`) and adding an oracle can only lower `K`
   (`K^O_D ≤ K_D + O(1)`) - the parent's T1 + T2 (Run 1449). Read as HELD at the parent's
   standard, with the PR-strain of TRIANGULATE 2.
5. **The completeness of Lemma 5.1 and the perfect-privacy step are oracle-independent.**
   The Yes-case `h` embeds `f_i`, `z`, and reconstructs via secret sharing; giving it `O`
   only helps. The No-case privacy argument is information-theoretic (perfect privacy of
   secret sharing), so no oracle can break it.
6. **`DistNP^O NOT SUBSET HeurBPP^O` at Wee's `O`; `DistNP^{PSPACE} ⊆ HeurBPP^{PSPACE}`.**
   Parent HELD 5 (Wee's hard-on-average `NP^O ∩ coNP^O` language, hardness against
   `P/poly^O`, and `HeurBPP^O ⊆ P/poly^O`; at PSPACE `NP^{PSPACE} = PSPACE = P^{PSPACE}`).
   Each a CONTACT.
7. **The PCP theorem is not oracle-uniform.** Fortnow Thm 5.2: for some `A`,
   `NP^A ⊄ PCP^A`; Jutla-Patthak-Rudra: "the PCP theorem `NP = PCP(log n,1)` does not
   relativize"; Fortnow Thm 11: it does hold at oracles satisfying local checkability.
8. **The worst-case learning reduction is not oracle-uniform.** Ko 1991: oracles where
   `MinLT^A` is not `NP^A`-complete (poly-time Turing). Hir22 Prop B.1: an oracle `A`
   with `Gap^{t,2ε}Learn^A ∈ BPP^A` and `NP^A ⊄ BPP^A`. HN26 sec.1.3: "Theorem 1.3 is
   non-relativizing (see [Ko91; Hir22])".
9. **Average-case reductions at `DistNP` are the delicate zone.** GKLO: their proofs
   relativize; the deterministic wc-to-ac reduction at `DistNP` is *not known* to
   relativize (PRG-based), while at `DistΣ_2^P ⊆ AvgP` it does.
10. **Bounded relativization.** HLR: `C`-relativizing = holds at every `O ∈ C`;
    `PSPACE^{PSPACE} = PSPACE` (Remark 2); `IP^O = PSPACE^O` for `O ∈ PSPACE`
    (Proposition 1).
11. **Tether.** Import moves the wall; record grows while reach is derived; witness
    imported; filter vs verdict; underivable vs unreachable; bond priced; carry never
    author. (Fig 6 :21-23, :41-43; Fig 8 :32, :40-43, :56-57; Fig 9 :13-19, :60;
    Fig 12 :99-102, :125-130; Fig 10 :37-41.)

### OWED (the mint is named)

1. **`(RelCor1.4)_O` itself.** The mint: *an `O`-relativizing average-case reduction from
   `DistNP^O` to `GapLearn^O` at `σ1`*, i.e., HN26's nonadaptive reduction carried out
   relative to `O` with a proof that its correctness holds at `O`. Not established; not
   refuted.
2. **The oracle-specific correctness of the reduction at `O` for HN26's parameters.**
   Mint: *a proof that, at `O` and under `h^O`, no `h^O` of length `≤ σ1·s` achieves
   agreement `> 1/2 + γ/2` on the induced `D^O`* - the No-case half at `σ1`, `γ = o(1)`.
   Equivalent to `(GapLearn^O_{σ1}, D^O) ∉ HeurBPP^O` once `D^O` is fixed. This is
   smaller than 1: one oracle-scoped No-case statement.
3. **The PCP step at `O`.** Mint: *a proof that the reduction `NP^O → GapDMMSA^O`
   (HN26 Theorem 1.8 / 4.2, PCP + Minzer + monotone formula transformations) is correct
   at `O`*, or a proof it fails. No source read addresses it; Fortnow Thm 11 gives a
   sufficient condition (local checkability) that is not checked for Wee's `O`.
4. **The parameter regime.** HN26 write `σ1 = ℓ^{1-o(1)}`; Hir22's refuting oracle is at
   constant gap `2ε` and a `σ` tied to `s·n`. Mint: *a convention pinning `σ1(ℓ)` and `γ(ℓ)`
   and a check whether Hir22's `A` refutes the reduction at those parameters*. (Carried
   from the parent.)

### UNREACHABLE (under which reading)

1. **A relativizing proof of `σ1`-HARDNESS at `O`.** Dies at the PSPACE oracle
   (Proposition P, parent). Named: the PSPACE reading (bounded-relativization, HLR).
   *Not* the same as unreachability of a relativizing proof of Cor 1.4 (see VERDICT 4).
2. **A relativizing proof of `Cor 1.4` if there is an oracle `A` with
   `DistNP^A NOT SUBSET HeurBPP^A` and `GapLearn^A ∈ BPP^A`.** No such oracle is known in
   the sources read, so this is UNREACHABLE as a *statement* (the reading is named: no
   oracle read separates the two) rather than killed. Named: the Hir22-`A` reading
   combined with Wee's-hardness - an oracle with both properties.
3. **Settling the unrelativized `σ1` question from any oracle reading.** An oracle
   reading is a contact (Fig 9 :60). Named: route-ceiling.
4. **A lower bound against a circuit class.** Not attempted (route-ceiling).

### GAP

1. **No figure line names `GapLearn`, `DistNP`, `HeurBPP`, `σ1`, `PCP`, `PSPACE`, or the
   hypothesis convention.** The bridge from closure/import to a reduction is the reader's
   inference.
2. **Does `R^O` actually dominate at `O`?** HN26 assert the distributional-completeness consequence; the fiber bound of the randomized reduction is not checked here.
3. **Is Hir22's `A` (or the PCP-refuting `A`) inside PSPACE, or equal to Wee's `O`?** No source says. This decides whether the documented non-relativizations are even in the same coordinate as `O`.
4. **Does the extraction's PRG/encryption argument relativize?** The parent's O-monotone verdict is a reading; Hir22's proof is PRG-based (GKLO's warning applies). GAP, recorded as strain.

---

## VERDICT

From the figures first, then the world. Each answer scoped to `O` and to `h^O`.

**1. What exactly is HN26's Corollary 1.4, and what does its reduction use?**
It is the average-case analogue of Theorem 1.3: the equivalence between
`DistNP ⊄ HeurBPP` and "`(GapLearn_{σ1}, D) ∉ HeurBPP` for some polynomial-time samplable
`D`", with `σ1 = ℓ^{1−o(1)}`, `γ, ε = o(1)` (HN26 rev.1 186-194). Its forward reduction is
Theorem 1.3's chain - `NP → GapDMMSA` (PCP + Minzer k-CSP + monotone formula
transformations, Theorem 1.8) - followed by `GapDMMSA → GapLearn` (Lemma 5.1: secret
sharing for the access structure, plus the algorithmic-information extraction Lemma 3.7
for the No case) - and then the Levin average-case transfer, which HN26 get because the
reduction is nonadaptive: "we obtain some polynomial-time samplable distribution `D`
(naturally induced by the reduction) with respect to which the average-case analogue of
`GapLearn` is `DistNP`-complete" (rev.1 179-186). The converse is that `GapLearn` is
itself a distributional `NP` problem.

**2. Which parts relativize, and which do not?**
Per piece, at `h^O`:

| piece | relativizes? | why |
|---|---|---|
| converse (`GapLearn` hard ⇒ `DistNP` hard) | **yes** | `GapLearn^O ∈ NP^O` under `h^O` (HELD 2) |
| average-case transfer along a nonadaptive many-one reduction | **yes, as a derivation** | composition of an oracle heuristic with `R^O`; samplability and advice are preserved (HELD 3) |
| `K`-extraction / No-case arithmetic of Lemma 5.1 | **yes at the parent's standard** (strain: PRG step) | T1 + T2 are oracle-uniform (HELD 4) |
| completeness and perfect-privacy step | **yes** | information-theoretic (HELD 5) |
| PCP step `NP → GapDMMSA` | **no in general; unknown at `O`** | `NP = PCP(log n,1)` does not relativize (Fortnow Thm 5.2; Jutla-Patthak-Rudra); it holds at locally-checkable oracles (Fortnow Thm 11) |
| worst-case learning reduction `GapDMMSA → GapLearn` (as NP-hardness) | **no in general** | Ko 1991; Hir22 Prop B.1: `∃A`, `GapLearn^A ∈ BPP^A`, `NP^A ⊄ BPP^A` |

GKLO's contribution is the middle row of the average-case picture: average-case
reductions at `DistNP` are not known to relativize (they do under `DistΣ_2^P ⊆ AvgP`), and
a proof whose content is a PRG can fail to relativize. The PCP and learning steps are two
*independent* documented non-relativizations inside HN26's chain, not one.

**3. At Wee's `O`, does the reduction go through? What blocks it if not?**
**Undetermined - OWED, neither established nor refuted.** What is established at `O`:
the hypothesis holds (HELD 6); the converse, the transfer, the extraction and the privacy
step all go through at `O` (HELD 2-5). What is not: the oracle-specific correctness of the
PCP step and of the learning step at `O` (OWED 2-3). Nothing in the sources *blocks* it at
`O`: the known failure oracles are Hir22's `A` (where `GapLearn^A ∈ BPP^A`, but whether
`DistNP^A NOT SUBSET HeurBPP^A` there is unknown) and the PCP-refuting oracles (whether
they are in the same coordinate as `O` is unknown). Equally, nothing establishes it.
What blocks a *non-vacuous* proof: the pieces known to relativize cannot supply
O-specificity, and no source exhibits a step that uses `NP^O NOT SUBSET P^O`. A proof that
the reduction is correct at every oracle would not contradict Proposition P (see 4), so
the blocking is not a barrier - it is an absent step.

**4. If it does relativize, what would that give - HARD at Wee's `O`, or a contradiction with Proposition P?**
**HARD at Wee's `O`**: `(GapLearn^O_{σ1}, D^O) ∉ HeurBPP^O`. There is **no contradiction
with Proposition P**. Proposition P says `NP^A ⊆ P^A ⇒ GapLearn^A ∈ HeurBPP^A`; Wee's `O`
has `NP^O NOT SUBSET P^O` (HELD 6), so it is outside P's hypothesis. At `PSPACE`
Proposition P holds but Cor 1.4's hypothesis is false, so the implication is vacuous
there - a proof of Cor 1.4 may be relativizing without touching P. There is also no
contradiction with Wee's Pessiland (Cor 1.6 at `O` would then hold, and it is true there)
and none with `¬OWF^O` (`σ1` vs `σ2 = O(ℓ)`, HN26 Theorem 1.5). If Cor 1.4 held at every
oracle it would, at Hir22's `A`, force `DistNP^A ⊆ HeurBPP^A` (since `GapLearn^A ∈ BPP^A`);
that is not known to be false.

**5. What is the smallest live piece?**
`(RelCor1.4)_O`, and beneath it the single oracle-scoped No-case statement:

> at `O`, under `h^O`, for HN26's `σ1` and `γ = o(1)`, no `h^O` of length `≤ σ1·s` achieves
> agreement `> 1/2 + γ/2` on the induced `D^O` - equivalently
> `(GapLearn^O_{σ1}, D^O) ∉ HeurBPP^O`.

It is one statement, not "prove Theorem 1.3 relativized". Its negation would be the EASY
horn (`GapLearn^O ∈ BPP^O` at those parameters), and Hir22's `A` shows the negation is
possible at *some* oracle and *some* parameters - which is exactly why the piece is live
and not closed.

**Cost if wrong.** Reading the reduction as relativizing when it is not would spend effort on an O-specific proof that has no O-specific step; reading it as failing when it holds would abandon the one route the parent located. Both are recoverable: the record is additive (Fig 6 :42-43).

**Undoable.** Yes. Every claim is oracle-scoped and re-readable; the reduction's pieces are per-oracle (Fig 1 :19).

**Reversed by.** (i) A relativized average-case reduction at `O` (or a proof that HN26's `R^O` is correct at `O` for `σ1`) - gives HARD at Wee's `O`. (ii) A proof that `GapLearn^O_{σ1} ∈ HeurBPP^O` at `O` (e.g. `GapLearn^O ∈ BPP^O` at those parameters) - completes EASY and refutes `(RelCor1.4)_O`. (iii) An oracle `A` with `DistNP^A NOT SUBSET HeurBPP^A` and `GapLearn^A ∈ BPP^A` - would show Cor 1.4 is not relativizing. (iv) A step in Hir22's extraction proof that is unrelativizable - would reverse the parent's O-monotone verdict. (v) A demonstration that `HeurBPP^O NOT SUBSET P/poly^O` at Wee's `O` - would remove the hypothesis of the piece. It is *not* reversed by an oracle separation read as a verdict, nor by any P vs NP claim (none is made).

**No-claim check.** No P=NP or P!=NP claim is made. No OWF-exists or OWF-does-not-exist claim is made about the unrelativized world (`¬OWF^O` is reported as Wee states it, about the relativized world). No Pessiland-holds or ruled-out claim is made about the unrelativized world. No lower bound against any circuit class is attempted. Relativized facts are reported as the sources state them, about oracle classes; the unrelativized conditions are definitions and open implications. P VS NP: OPEN. THE KERNEL IS THE ARBITER.

---

## SOURCES

**Tether / record (primary).**
- `watson/FIGURES_TEXT.md` - the figures as text (Fig 1, 2, 4, 6, 8, 9, 10, 12, 14
  quoted at the governing lines; searched for reduction, transfer, reach, closure,
  witness, settle, relativiz, import, record).
- `PvNP-Lean/papers/loop_lemma_m.md` - the parent room (Run 1449): the O-monotone
  extraction, HELD 5, OWED 1, the mint.
- `PvNP-Lean/papers/loop_sigma1_weeo.md` - the grandparent room (Run 1448):
  Proposition P, the PSPACE-relativization obstruction, the HLR vocabulary.
- `PvNP-Lean/papers/loop_relativizing_branch.md`, `PvNP-Lean/papers/hn26_convention_reading.md`
  - adjacent banked rooms (the `h^O` convention; the barrier reading; `MCSP^A` with
  oracle gates).

**World search (secondary; opened this run, five searches).**
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland", STOC 2026,
  DOI 10.1145/3798129.3800755; ECCC TR26-052 rev.1 - local fetched text (Definition 1.2;
  Theorem 1.3; Corollary 1.4; Theorem 1.5; Corollary 1.6; Theorem 1.8; Theorem 1.10;
  Section 1.3; Lemma 3.7; Lemma 5.1 and its proof; the proof of Theorem 1.3).
- Ker-I Ko, "On the Complexity of Learning Minimum Time-Bounded Turing Machines",
  SIAM J. Comput. 20(5):962-986, 1991, DOI 10.1137/0220059 - the SIAM abstract read via
  websearch; the detailed reading through Allender's 2020 survey passage returned by the
  same search (the survey itself not opened).
- Shuichi Hirahara, "NP-Hardness of Learning Programs and Partial MCSP", FOCS 2022,
  968-979, DOI 10.1109/FOCS54457.2022.00095 (ECCC TR22-119) - the abstract and Appendix B
  (Proposition B.1, Definition B.2, Fact B.3) as returned by the search.
- Halley Goldberg, Valentine Kabanets, Zhenjian Lu, Igor C. Oliveira, "Probabilistic
  Kolmogorov Complexity with Applications to Average-Case Complexity", CCC 2022,
  DOI 10.4230/LIPIcs.CCC.2022.16 - the Dagstuhl PDF text (the technical remark on
  relativization).
- Shuichi Hirahara, Zhenjian Lu, Hanlin Ren, "Bounded Relativization", CCC 2023,
  DOI 10.4230/LIPIcs.CCC.2023.6 - the Dagstuhl PDF text (Section 1.1; Proposition 1;
  Remark 2).
- Lance Fortnow, "The Role of Relativization in Complexity Theory" - PDF text
  (Theorem 5.2, Theorem 11); Charanjit S. Jutla, Anindya C. Patthak, Atri Rudra, "On the
  Relativization of Probabilistically Checkable Proofs" - abstract, both as returned by
  the search on PCP relativization.
- "Synergies Between Complexity Theory and Nondeterministic Kolmogorov Complexity",
  ECCC TR25-215 (2025) - a snippet only: "some reductions in meta-complexity employ
  non-relativizing techniques, such as [Hir22b]". Snippet-level; not used for a claim
  beyond corroborating the non-relativizing character of the learning reduction.

**Named within the sources but not opened this run (not cited for any claim).**
- H. Wee, "Finding Pessiland", TCC 2006 - the oracle inventory and hard-on-average
  language, carried from the parent rooms that read it.
- R. Impagliazzo, "A Personal View of Average-Case Complexity" 1995; L. Levin 1986;
  Bogdanov-Trevisan 2006 - named by HN26 as background for average-case complexity;
  the average-case transfer argument in this note is this loop's own derivation, not
  theirs.
- E. Allender, "Ker-I Ko and the Study of Resource-Bounded Kolmogorov Complexity" (2020)
  - the survey passage was read as returned by the search; the survey was not opened.
- T. Baker, A. Gill, R. Solovay 1975 - the oracle template (cited in the parent).
