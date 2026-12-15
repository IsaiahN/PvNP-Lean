# WATSON-Tether loop - sigma_1-hardness of GapLearn at Wee's oracle under h^O

Read-only loop. Grade: read-grade. No builds, no record edits, no commits.
Subagent output. Sources: the Tether figures (`watson/FIGURES_TEXT.md`, read at the
governing lines), the banked rooms (`loop_wee_oracle.md`, `hn26_convention_reading.md`,
`loop_relativizing_branch.md`), the local HN26 rev.1 text
(`banks/tr26052_fetched/TR26-052_rev1_FETCHED_2026-12-11.txt`), and the published
sources opened this run (Wee 2006, HLR 2023, Ren-Santhanam 2022; listed in SOURCES;
nothing is cited that was not read).

No claim about P vs NP is made anywhere in this note. No lower bound against any
circuit class is attempted. Where a source states a collapse or a separation of
relativized classes, it is reported as the source states it, never asserted about the
unrelativized world. An oracle reading is a CONTACT, never a verdict.

---

## QUESTION

Under the ORACLE-PROGRAM convention `h^O` (the hypothesis is an oracle machine with
access to `O`; fixed as the standard reading by `hn26_convention_reading.md`), attempt
to ESTABLISH - or precisely OBSTRUCT - the statement

> `GapLearn^O` at `sigma_1 = ell^{1-o(1)}` (representatively `ell/polylog ell`) is HARD,
> i.e. `(GapLearn^O_{sigma_1}, D^O) NOT IN HeurBPP^O` for some `D^O` samplable in
> polynomial time with advice `ell`,

for Wee's oracle `O = (V^pi, V_f, T, PSPACE)` (Wee, TCC 2006, "Finding Pessiland").

Why it matters (established by the parent rooms): HN26 reduce ruling out Pessiland to
closing the gap between `sigma_1` and `sigma_2 = O(ell)` in GapLearn (Corollary 1.6),
and leave open whether the `sigma_1` improvement of Theorem 1.5 can be had by
relativizing proofs (HN26 sec.1.3, quoted below). Wee's oracle witnesses Pessiland, so
it is the natural candidate for a `sigma_1` barrier. HARD at `sigma_1` relative to `O`
would confirm a relativizing barrier; EASY would say that oracle does not bar it.
Under `h^O`, the parent room found that the plain-`h` easiness proof fails because the
governing search is `NP^O` and `NP^O NOT SUBSET P^O` at `O`; so hardness is OWED, not
established. This loop narrows that OWED.

Sub-questions:

1. What exactly must be proved for `GapLearn^O` to be hard at `sigma_1` under `h^O`?
2. Is there a relativized version of Theorem 1.3 in the literature? What does bounded
   relativization (HLR) say here?
3. What is the smallest missing lemma - stated precisely?
4. Would its proof be relativizing?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

**R's arity.** Four slots, read separately (Fig 9 :22 "arity · symmetry · scale"):

| slot | the object | status |
|---|---|---|
| a | the target: `(GapLearn^O_{sigma_1}, D^O) NOT IN HeurBPP^O` | a sentence about one fixed oracle |
| b | the convention: does `h` get `O`? | **now fixed to `h^O`** (standard reading) |
| c | the oracle `O = (V^pi, V_f, T, PSPACE)` | fixed (Wee's construction) |
| d | the reading: hard / easy | two, asymmetric |

**R's symmetry.** Strongly asymmetric. HARD needs one distribution `D^O` and a lower
bound against every `HeurBPP^O` scheme; EASY needs one scheme for every `D^O`. One
scheme kills every hardness claim at that oracle; one hard distribution kills every
easiness claim (Fig 6 :41-43: what is reachable is derived and can fall; a single
refusal term removes the reach).

**R's scale.** Class-scale, per oracle, per convention: all schemes in `HeurBPP^O`,
all samplable `D^O`, `ell` polynomial in `n`.

**Domains, by actors / currency / anchor** (Fig 4 :20 "Only the actors, the currency
and the anchor change."; Fig 10 :68):

| | this question |
|---|---|
| **actors** | the four components of `O`; the `HeurBPP^O` scheme `A`; the oracle hypothesis `h^O`; the example oracle `E^O`; the distribution `D^O`; the reduction from a hard problem |
| **currency** | two (Fig 12 :125-130): *bits* (hypothesis length `s`, factor `sigma` that multiplies it) and *actions* (queries to `O`, samples from `E^O`) |
| **anchor** | `O`'s membership answers - they do not update on what the algorithm reports (Fig 2 :29-33) |

**A second domain: the technique class** (this is where the census of the parent room did
not look). Actors: proof readers uniform in the oracle; currency: oracle-invariance (does
the argument use only facts true for every `A`?); anchor: a fixed oracle that lives inside
a bounded class - here `A = PSPACE` (a PSPACE-complete set such as QBF is in PSPACE).

**Partition or union?** Union, not partition (Fig 9 :54-58). Two well-formed questions:
(i) the oracle-specific hardness at `O`; (ii) the technique class that could prove it.
They share the field `O` but not a reading. Split before searching (Fig 9 :4-5
"Disagreements that do not shrink with effort, where each rule keeps working well on a
different subset, are not one hard question but several well-formed ones. Split it
rather than search.").

**Order by dependency (Fig 3).** convention `b` -> definition of `GapLearn^O` ->
complexity of `GapLearn^A` for an oracle `A` -> hardness at Wee's `O` -> technique
class. Each link consumes what the one above produces.

---

## TETHER

Searched `FIGURES_TEXT.md` for: oracle, closure, import, witness, reach, settle,
barrier, frame, relativiz. Quoted verbatim before concluding; strain-tested. Fig 6,
Fig 8 and Fig 9 are the governing figures for this loop.

### Fig 6 - closure, import, and the two quantities (record vs reach)

> Fig 6 :21-22 - "MINT composes inside the closure and can never add an atom. NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."

> Fig 6 :23 - "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 6 :25-26 - "An import adds no atom to the world. The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."

> Fig 6 :41-43 - "AMENDMENT · the wall moves outward on import. It also moves inward, and this figure is silent on that. What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted. So the closure and the reach are two quantities: one monotone, one not."

**Application.** The oracle is the frame whose closure differs (Fig 6 :23). An imported
atom expands the closure so that a previously unreachable target becomes reachable
(:21-22). But the amendment (:41-43) is the exact shape of this loop's central finding:
adding a PSPACE atom to every machine makes the *record* grow (more is decidable) while
the *reach* for the `sigma_1`-hardness target can FALL - at the PSPACE oracle it does
fall (see VERDICT, Proposition P). Hardness and easiness are readings of different
quantities, so "Pessiland holds at O" and "GapLearn easy at sigma_1 at O" are not in
tension by themselves. `:25-26` keeps the reading honest: an oracle changes what a frame
can reach, it adds no primitive to the world - so no oracle reading is a verdict on the
unrelativized statement.

### Fig 8 - union surplus; underivable vs unreachable-at-budget

> Fig 8 :19-21 - "closures differ, so a surplus exists / but no residual is described / nothing was aimed; the union is mute"

> Fig 8 :27 - "1: describe R, then find the frame that already predicts its shape"

> Fig 8 :39 - "So a search that finds nothing is never a proof of absence."

> Fig 8 :40-43 - "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

> Fig 8 :53 - "Residual first, frame second."

> Fig 8 :56-57 - "How to read the claims here. Rules 1 to 3 are proved theorems. The triangulation claim fits four cases already known and has not been tested forward: Wiles and Frey, Montgomery and Dyson, Bekenstein and holography, the relativization barriers in complexity theory."

**Application.** `:40-43` is the discipline for the LEGO tags below: the PSPACE
obstruction is an *underivable-in-principle* statement about one technique class
(relativizing/PSPACE-relativizing), while the hardness at Wee's `O` is
*unreachable-at-this-budget* - the target may be in the closure, and the remedy is more
search, not a new oracle. `:56-57` names relativization barriers as a fitted case "not
tested forward", so the figure licenses the shape, never the answer for this statement.
`:19-21` warns that the surplus between `O`'s closure and the unrelativized closure is
mute until `R` (here, the exact relativized hardness statement) is described.

### Fig 9 - verdict / lookup / narrowing; filters vs witnesses

> Fig 9 :4-5 - "First: is there a fact here? Disagreements that do not shrink with effort, where each rule keeps working well on a different subset, are not one hard question but several well-formed ones. Split it rather than search."

> Fig 9 :43-44 - "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." / "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."

> Fig 9 :60 - "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

**Application.** An oracle reading is a contact, not a verdict (`:60`). A failed search
for a hardness proof at `O` is not a proof of easiness (`:44`). The convention split
(`b`) was a union; it has now been resolved to `h^O`, so this loop searches one branch.

### Strain tests

1. **"Atom" language.** The figures' import is over atoms in a library; an oracle is not
   an atom and `GapLearn` is not a term in a library. The closure-internal vs imported
   distinction transfers; the word strains. Recorded as strain, not conflict.
2. **Fig 8 :56-57 is retrospective.** It names relativization barriers as a fitted case
   "not tested forward". Reading it as a forward prediction would be what the figure
   forbids.
3. **No figure line names GapLearn, sigma_1, PSPACE, HeurBPP, or the hypothesis
   convention.** The bridge from closure/import to a proof-technique class is the
   reader's inference. Recorded as GAP.

---

## WORLD

Sources opened this run. Tether figures remain primary; these corroborate. (HN26 rev.1
was read from the local fetched text; Wee, HLR and Ren-Santhanam from the published
pages/PDF text returned by the searches.)

### 1. Wee 2006 - what the oracle is

H. Wee, "Finding Pessiland," TCC 2006, LNCS 3876, pp. 429-442, DOI
10.1007/11681878_22. Opened: the IACR/Springer PDF text (abstract, Theorems 1-2,
Definitions 1-3).

> "Theorem 1. There exists an oracle relative to which there exists a strongly hard-on-average language in NP ∩ coNP, but no one-way functions."

> "Theorem 2. There exists an oracle relative to which there exists a strongly hard-on-average language in NP, but no auxiliary-input one-way functions."

> Definition 2 (Wee). "a function f : {0,1}* → {0,1}* is α-hard if for every nonuniform polynomial-time algorithm A, for all sufficiently large n's, Pr_{x∼Un}[A(x) ≠ f(x)] > α(n)"

The PSPACE component of `O` (`O = (V^pi, V_f, T, PSPACE)`) is a construction detail
read in the parent room `loop_wee_oracle.md` from Wee's Construction 2 ("In addition, we
provide access to a PSPACE oracle."); it is carried here as an established premise of
this task, not re-derived. What I read this run: the hardness is against *nonuniform*
polynomial time (Definition 2), so it is directly a statement that a language in `NP^O`
is not in `P/poly^O`, hence `NP^O NOT SUBSET P^O` (the loop's reading, since
`P^O SUBSET P/poly^O`).

### 2. HN26 - the theorem, the characterization, the barrier

S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026, DOI
10.1145/3798129.3800755; ECCC TR26-052 rev.1. Opened: rev.1 text (Definition 1.2,
Theorems 1.3 and 1.5, Corollaries 1.4 and 1.6, sec.1.3, Lemma 3.7).

> Theorem 1.3 (rev.1). "There exist functions ε(ℓ),γ(ℓ) = o(1), and σ(ℓ) = ℓ1−o(1) such that the problem Gap^{ε(ℓ),γ(ℓ)}_{σ(ℓ)}Learn[ℓ] is NP-hard under randomized many-one reductions for every sufficiently large ℓ ∈ N."

> Corollary 1.4 (rev.1). "... the following are equivalent. • DistNP ⊄ HeurBPP (i.e. there is a problem in NP that is hard on average with respect to some polynomial-time samplable distribution). • (Gap^{ε(ℓ),γ(ℓ)}_{σ(ℓ)}Learn[ℓ],D) ∉ HeurBPP for some polynomial-time samplable distribution D."

> Theorem 1.5 (rev.1). "There exists a constant C such that ... the following are equivalent ... • There exists an infinitely-often one-way function. • (Gap^{ε(ℓ),γ(ℓ)}_{σ(ℓ)}Learn[ℓ],D) ∉ HeurBPP for σ(ℓ) := C·ℓ and for some polynomial-time samplable distribution D. • ... for some σ(n) satisfying C·ℓ ≤ σ(n) ≤ n^{O(1)} ..."

> Corollary 1.6 (rev.1). "There exist functions ε(ℓ),γ(ℓ) = o(1), σ1(ℓ) = ℓ^{1−o(1)} and σ2(ℓ) = O(ℓ) such that Pessiland exists if and only if ... • (Gap^{ε,γ}_{σ1(ℓ)}Learn[ℓ], D1) ∉ HeurBPP for some polynomial-time samplable distribution D1; and • (Gap^{ε,γ}_{σ2(ℓ)}Learn[ℓ], D2) ∈ HeurBPP for every polynomial-time samplable distribution D2."

> Section 1.3 (rev.1). "The first barrier is the relativization barrier. Wee [Wee06] presented an oracle under which Pessiland exists, and thus non-relativizing proofs are necessary for ruling out Pessiland. In fact, Theorem 1.3 is non-relativizing (see [Ko91; Hir22]). Thus, it may be possible that the inapproximability factor σ(ℓ) = O(ℓ) of Theorem 1.5 can be improved to σ(ℓ) = ℓ^{1−o(1)} by relativizing proofs, which is sufficient for ruling out Pessiland. Whether there is a relativizing barrier for improving Theorem 1.5 or not is left as an important open question."

> Lemma 3.7 (Algorithmic Information Extraction Lemma [Hir22]) (rev.1). "For any a,k,ε^{-1},λ,m ∈ N, any f_1,...,f_m ∈ {0,1}^λ, and any function D: {0,1}^a ×({0,1}^{λk+k})^m → {0,1}, there exists a set B ⊆ [m] such that K_D(f_B) ≤ |B|·(mk+a+O(log m λ a ε^{-1})), and for every α ∈ {0,1}^a, |Pr[D(α,X_1,...,X_m)=1] − Pr[D(α,X'_1,...,X'_m)=1]| ≤ ε."

**What this establishes here.** Theorem 1.3 is the NP-hardness that powers `sigma_1`;
HN26 state it is non-relativizing. Its proof (the learning step) uses Lemma 3.7, a
*plain* Kolmogorov-complexity `K` extraction - not `K^O`. That is the named
non-relativizing ingredient. Note also that HN26 define `sigma_1 = ℓ^{1-o(1)}`, of which
`ℓ/polylog ℓ` is a representative; the task's `ℓ/polylog ℓ` and the paper's
`ℓ^{1-o(1)}` are the same regime read at different precision.

### 3. HLR 2023 - bounded relativization

S. Hirahara, Z. Lu, H. Ren, "Bounded Relativization," CCC 2023, LIPIcs 264,
6:1-6:45, DOI 10.4230/LIPICS.CCC.2023.6. Opened: the LIPIcs PDF text.

> "For a complexity class C, we say that a statement is C-relativizing if the statement holds relative to every oracle O ∈ C."

> Proposition 1. "For every oracle O ∈ PSPACE, IP^O = PSPACE^O." (Proof: "Since O ∈ PSPACE, we have PSPACE^O = PSPACE = IP ⊆ IP^O.")

> Remark 2. "... under this definition, PSPACE^PSPACE = PSPACE."

**What this establishes here.** In HLR's vocabulary, my Proposition P (below) is a
statement that the `sigma_1` average-case hardness is **not PSPACE-relativizing**: it
fails at the PSPACE oracle, and that oracle *is* in PSPACE (HLR's Remark 2: a
PSPACE machine may query a PSPACE oracle on polynomially long inputs). This is stronger
than a plain BGS relativization barrier, which is allowed to pick any oracle. The
barrier lives *inside* PSPACE.

### 4. Ren-Santhanam 2022 - relativized meta-complexity is mixed

H. Ren, R. Santhanam, "A Relativization Perspective on Meta-Complexity," STACS 2022,
LIPIcs 219, 54:1-54:13, DOI 10.4230/LIPICS.STACS.2022.54. Opened: the LIPIcs PDF text.

> "We give relativized worlds where: 1. MCSP can be solved in deterministic polynomial time, but the search version of MCSP cannot be solved in deterministic polynomial time, even approximately. ... 3. Levin's time-bounded Kolmogorov complexity Kt(x) can be approximated to a factor (2+ε) in polynomial time ..."

> Theorem 14 (informal). "There is a relativized world where Levin's Kt complexity can be (2+ϵ)-approximated in polynomial time."

**What this establishes here.** Meta-complexity questions are *not robust* under
relativization: there are oracle worlds where the `Kt`/`MCSP` analogues of `GapLearn`
become easy. This corroborates the shape of Proposition P (an oracle making `GapLearn`
easy) and warns that an oracle reading is one world's answer, not the answer
(Fig 9 :60). It does not settle `GapLearn` at Wee's `O`.

---

## TRIANGULATE

**Figures' verdict (first).** The Tether governs the reading. The oracle is a frame
whose closure differs (Fig 6 :23); import expands the closure (:21-22) but the reach is
derived and can fall (:41-43); the surplus is mute until `R` is described (Fig 8
:19-21, :27); underivable-in-principle and unreachable-at-budget are different facts
(Fig 8 :40-43); relativization barriers are a fitted case "not tested forward" (Fig 8
:56-57); an oracle reading is a contact, not a verdict (Fig 9 :60). No figure decides
whether *this* statement is hard at `O`.

**Corroborates.**

- *Two quantities, record vs reach* (Fig 6 :41-43): Proposition P is literally a case
  where adding a PSPACE atom grows the record and makes the hardness reach fall.
- *Meta-complexity is not robust relativized* (Fig 8 :56-57, Fig 9 :60): Ren-Santhanam
  give oracle worlds where `Kt`/search-MCSP flip; this corroborates that `GapLearn` has
  an easy oracle and that `O`'s verdict is one world's.
- *Barriers are partial and coordinate-based* (parent room, Fig 14 :163-165, :216-217):
  HN26 leave the `sigma_1` barrier open rather than claiming one; HLR show bounded
  relativization is a finer coordinate.

**Silent.** No figure or source read says whether `GapLearn` is hard at `sigma_1`
relative to Wee's `O` under `h^O`. Wee does not mention `GapLearn`; HN26 do not
relativize their characterization; Ren-Santhanam do not treat `GapLearn`.

**Conflicts / strain (a conflict re-censuses).**

1. *"Pessiland at O" vs "easy at sigma_1 at some oracle".* Not a conflict: they are
   different oracles (Wee's `O` vs the PSPACE oracle) and, at one oracle, different
   quantities (record vs reach, Fig 6 :41-43). Pessiland at `O` is a fact about `O`;
   easiness at the PSPACE oracle is a fact about the PSPACE oracle. BGS is exactly this
   shape (a statement with oracles on both sides).
2. *"Theorem 1.3 is non-relativizing" vs "the NP-hardness might PSPACE-relativize".*
   Re-census: NP-hardness at the PSPACE oracle is *not* contradicted by easiness in
   `HeurBPP`, because at PSPACE `NP^{PSPACE} = PSPACE = BPP^{PSPACE}` - a PSPACE-complete
   problem can be both NP-hard and in HeurBPP there. What fails at PSPACE is the
   *average-case* hardness (`NOT IN HeurBPP`), not the worst-case NP-hardness. Kept apart.

No surviving conflict with the figures.

---

## THE LEGO LIST

Narrowed to the smallest pieces, each tagged HELD / OWED (mint named) / UNREACHABLE
(reading named) / GAP.

### HELD (established; each a solid piece)

1. **Convention fixed: `h^O`.** The standard reading of `GapLearn^O` gives the oracle
   to the hypothesis class (parent room `hn26_convention_reading.md`, from `MCSP^O` with
   `O`-gates and `K^O` with an oracle universal machine). HN26 Definition 1.2 names only
   `E`; the paper is silent. A convention, not a theorem.
2. **Definition 1.2, verbatim.** Yes: exists linear-time `h` of length `s`, agreement
   `≥ 1−ε`; No: all `h` of length `≤ σ·s`, agreement `≤ 1/2 + γ/2` (HN26 rev.1).
3. **Theorem 1.3** (NP-hard at `σ = ℓ^{1-o(1)}`) and **Theorem 1.5** (equivalence with
   IO-OWF at `σ = C·ℓ`) and **Corollary 1.6** (sharp Pessiland characterization)
   (HN26 rev.1).
4. **Theorem 1.3 is non-relativizing** (HN26 sec.1.3, citing Ko91, Hir22). Its learning
   step uses the plain-`K` extraction Lemma 3.7 (HN26 rev.1), not `K^O`.
5. **Wee's oracle facts** (Wee 2006, read this run): relative to `O`, a strongly
   hard-on-average language in `NP ∩ coNP`, and no (aux-input) one-way functions.
6. **`NP^O NOT SUBSET P^O`** (this loop's reading of Wee's Definition 2: hardness
   against nonuniform poly time, and `P^O SUBSET P/poly^O`).
7. **PSPACE ⊆ P^O** and **¬OWF^O** (parent room; Wee).
8. **Proposition P (this loop).** For every oracle `A` with `NP^A SUBSET P^A`,
   `GapLearn^A` at any `sigma` is in `HeurBPP^A` under `h^O`. In particular at
   `A = PSPACE` it is EASY at `sigma_1`. (Derivation: see VERDICT.)
9. **Every `A ∈ PSPACE` has `NP^A = P^A`** (since `NP^A ⊆ NP^{PSPACE} = PSPACE ⊆ P^A`).
   Hence Proposition P covers every oracle in PSPACE, including the PSPACE oracle.
10. **Consequence: no relativizing (indeed no PSPACE-relativizing) proof of
    `sigma_1`-hardness.** If a hardness proof worked for every oracle it would fail at
    `A = PSPACE ∈ PSPACE` (from 8, 9). This is a bounded-relativization obstruction
    (HLR, Proposition 1 / Remark 2), sharper than BGS.
11. **Necessary condition for hardness at `A`:** `NP^A NOT SUBSET P^A` (contrapositive
    of 8). Wee's `O` satisfies it (6) - so `O` is not excluded, but it is also not
    sufficient.
12. **Meta-complexity is mixed relativized** (Ren-Santhanam 2022): there is an oracle
    where `Kt` is `(2+ε)`-approximable; relativized `MCSP` and `search-MCSP` separate.
13. **Tether:** an oracle is a frame whose closure differs; import expands the closure;
    record grows while reach can fall; barriers are partial. (Fig 6 :21-23, :41-43;
    Fig 8 :19-21, :40-43, :56-57; Fig 9 :60.)

### OWED (the mint is named)

1. **The `sigma_1` average-case hardness at Wee's `O` under `h^O`.**
   `(GapLearn^O_{sigma_1}, D^O) NOT IN HeurBPP^O` for some `D^O`. Mint named: *an
   `O`-specific (non-PSPACE-relativizing) average-case reduction*, i.e. a relativized
   Corollary 1.4 at `O` that uses `NP^O NOT SUBSET P^O` (a property no PSPACE oracle
   has). Not established; not refuted.
2. **The smallest missing lemma (sub-question 3), stated precisely:**

   > **Lemma M (owed).** At Wee's `O`, the strongly hard-on-average language
   > `L ∈ NP^O ∩ coNP^O` reduces, by a polynomial-time, distribution-preserving,
   > oracle-relative reduction, to `GapLearn^O` at `sigma_1` under `h^O`; and the
   > reduction's No-case is correct, i.e. for the induced `D^O` and every linear-time
   > oracle machine `h^O` of length `≤ sigma_1·s`,
   > `Pr_{(x,b)~D^O}[h^O(x)=b] ≤ 1/2 + γ/2`,
   > while some `h^O_0` of length `s` achieves `≥ 1−ε`.

   The No-case half is exactly where the plain-`K` extraction (HN26 Lemma 3.7) is
   replaced by a `K^O` extraction. Mint named for that half: a *`K^O` extraction sensitive
   to `O`* - one that is true at Wee's `O` and does not relativize to PSPACE (where the
   whole hardness is false).
3. **The exact `sigma_1`.** HN26 write `ℓ^{1-o(1)}`; the task writes `ℓ/polylog ℓ`. They
   are the same regime at different precision, but Cor 1.6 is stated for the former.
   Mint named: a convention pinning `sigma_1(ℓ)`.

### UNREACHABLE (under which reading)

1. **Any relativizing proof of `sigma_1`-hardness.** Dies at the PSPACE oracle
   (Proposition P). Named: the PSPACE reading (bounded-relativization barrier, HLR).
2. **Settling the unrelativized `sigma_1` question from any oracle reading.** An oracle
   separation is a contact, not a verdict (Fig 9 :60). Named as route-ceiling.
3. **A lower bound against a circuit class.** Not attempted (route-ceiling).

### GAP

1. **No figure line names `GapLearn`, `sigma_1`, a PSPACE oracle, `HeurBPP`, or the
   hypothesis convention.** Fig 8 :56-57 names the barrier as a fitted surplus case, not
   tested forward; the bridge to a proof-technique class is the reader's inference.
2. **No source relativizes Corollary 1.6.** Whether it holds with `^O` everywhere is
   open; HN26 do not say.
3. **Proposition P is this loop's derivation**, not a source statement; it uses only
   `h^O` = oracle machines and `PSPACE^{PSPACE} = PSPACE` (HLR Remark 2).

---

## VERDICT

From the figures first, then the world. Each answer scoped to `O` and to `h^O`.

**Proposition P (this loop's derivation; marked as an inference).**
For any oracle `A` with `NP^A SUBSET P^A`:
1. Under `h^O`, a hypothesis is an oracle machine `h^A` of length `≤ σs`.
2. The promise is decided by the predicate `Q = "exists h^A, |h^A| ≤ σs, linear-time, with agreement ≥ θ"`, `θ` strictly between `1/2+γ/2` and `1−ε`. If the instance is Yes the Yes-`h` (length `s ≤ σs`) witnesses `Q`; if No, no `h` up to `σs` has agreement `≥ θ`. So `Q` decides the promise.
3. Estimating agreement from `E^A` samples is in `BPP^A` (poly samples, union bound over the `2^{σs+1}` candidate lengths as in the parent room).
4. `Q` is in `NP^A`: guess `h^A` (poly bits), verify agreement and linear-time-ness in `P^A`.
5. If `NP^A SUBSET P^A`, then `Q ∈ P^A`, so `GapLearn^A ∈ BPP^A SUBSET HeurBPP^A`: EASY at every `sigma`.
At `A = PSPACE`: `NP^{PSPACE} = PSPACE = P^{PSPACE}` (HLR Remark 2), so `GapLearn^{PSPACE}` is EASY at `sigma_1`. ∎

**1. What exactly must be proved for `GapLearn^O` hard at `sigma_1` under `h^O`?**
Exactly `exists D^O` (poly-time samplable with advice `ℓ`) with
`(GapLearn^O_{sigma_1}, D^O) NOT IN HeurBPP^O`: every `HeurBPP^O` scheme `A` fails on
`D^O`. Equivalently, via Cor 1.4 *if* its reduction relativized to `O` (it does not -
held 4), `DistNP^O NOT SUBSET HeurBPP^O`. The parameters to fix: convention (`h^O`,
done), `E^O`, `D^O`, advice `ℓ`, `s(ℓ)`, and whether `h` must be linear-time.

**2. Is there a relativized version of Theorem 1.3 in the literature? What does HLR say?**
I found no relativized Theorem 1.3 in the sources read. HN26 state Theorem 1.3 is
non-relativizing (sec.1.3). HLR's bounded relativization gives the sharper vocabulary:
the *average-case* consequence (Cor 1.4 / `sigma_1`-hardness) is **not PSPACE-relativizing**,
because it fails at the PSPACE oracle, which lies in PSPACE (Remark 2). So the obstruction
is a bounded-relativization barrier at `C = PSPACE`, not merely a BGS barrier. Note the
*worst-case* NP-hardness is a different statement: at PSPACE it may still hold
(`GapLearn^{PSPACE}` can be PSPACE-complete while in `HeurBPP^{PSPACE}`), so only the
average-case hardness is obstructed.

**3. Smallest missing lemma.** Lemma M (OWED 2), and its smallest half is the `K^O`
extraction that replaces HN26's plain-`K` Lemma 3.7 in the No-case, made true at Wee's
`O` and not at PSPACE.

**4. Would its proof be relativizing?** **No.** If it worked for every oracle, it would
hold at `A = PSPACE`, contradicting Proposition P (HELD 8-10). So any proof of
`sigma_1`-hardness at Wee's `O` must be non-relativizing (indeed non-PSPACE-relativizing),
and must use a property of `O` that no PSPACE oracle has - the natural one being
`NP^O NOT SUBSET P^O` (HELD 6, 11), which comes from `O`'s non-PSPACE components
`V^pi, V_f, T`. This is consistent with HARD: at PSPACE it is EASY, at Wee's `O` it may
be HARD - different oracles, no contradiction (the BGS shape).

**5. Smallest live piece.** The implication
`NP^O NOT SUBSET P^O ⇒ (GapLearn^O_{sigma_1}, D^O) NOT IN HeurBPP^O` for some `D^O` at
Wee's `O`. It is the exact transfer from the worst-case `NP^O` separation (which `O`
gives) to average-case hardness for `HeurBPP^O` (which is what `sigma_1` needs). It is
smaller than "prove Theorem 1.3 relativized": it is one implication, with the No-case
extraction as the only hard step.

**What the assigned question answers.** Under `h^O`, `sigma_1`-hardness of `GapLearn` at
Wee's `O` is **OWED** - neither established nor refuted. It is **not relativizing**:
Proposition P shows it is FALSE at the PSPACE oracle, so no oracle-uniform proof exists,
and any proof must be `O`-specific. Wee's `O` is not excluded (it has
`NP^O NOT SUBSET P^O`), but the necessary condition is not shown sufficient.

**Cost if wrong.** Reading the barrier as present when it is not would abandon a
relativizing route prematurely; reading it as absent when it is there would spend
effort minting inside a closure that cannot contain the answer (Fig 6 :21). Both are
recoverable: the record is additive (Fig 6 :42-43).

**Undoable.** Yes. Every row is oracle-scoped and convention-scoped, and re-readable.

**Reversed by.** (i) A relativized version of Theorem 1.3's average-case consequence at
some `O` with `NP^O NOT SUBSET P^O` - would confirm HARD at Wee's `O`. (ii) A proof that
`GapLearn^O_{sigma_1} ∈ HeurBPP^O` at Wee's `O` - would complete EASY. (iii) A
`K^O`-extraction lemma true at Wee's `O` - would supply Lemma M's hard half. (iv) A
non-relativizing proof of the `sigma_1` improvement in the unrelativized world - answers
HN26, leaves the barrier question moot. It is *not* reversed by an oracle separation read
as a verdict, nor by any P vs NP claim (none is made).

**No-claim check.** No P=NP or P!=NP claim is made. No OWF-exists or OWF-does-not-exist
claim is made about the unrelativized world (`¬OWF` at `O` is reported as Wee states it,
about the relativized world). No Pessiland-holds or ruled-out claim is made about the
unrelativized world. No lower bound against any circuit class is attempted. Relativized
facts are reported as the sources state them, about oracle classes; the unrelativized
conditions are definitions and open implications. P VS NP: OPEN.

---

## SOURCES

**Tether / record (primary).**
- `watson/FIGURES_TEXT.md` - the figures as text (Fig 1, 2, 4, 5, 6, 8, 9, 10, 12
  quoted at the governing lines; searched for oracle, closure, import, witness, reach,
  settle, barrier, frame, relativiz).
- `PvNP-Lean/papers/loop_wee_oracle.md` - the Wee-oracle room (convention split,
  plain-`h` easiness derivation, `O`'s inventory).
- `PvNP-Lean/papers/hn26_convention_reading.md` - the convention reading (`h^O`
  standard).
- `PvNP-Lean/papers/loop_relativizing_branch.md` - the parent loop.

**World search (secondary; opened this run).**
- H. Wee, "Finding Pessiland," TCC 2006, LNCS 3876, pp. 429-442, DOI
  10.1007/11681878_22 - IACR/Springer PDF text (abstract, Theorems 1-2, Definitions
  1-3).
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026, DOI
  10.1145/3798129.3800755; ECCC TR26-052 rev.1 - local rev.1 text (Definition 1.2,
  Theorems 1.3 and 1.5, Corollaries 1.4 and 1.6, sec.1.3, Lemma 3.7).
- S. Hirahara, Z. Lu, H. Ren, "Bounded Relativization," CCC 2023, LIPIcs 264, 6:1-6:45,
  DOI 10.4230/LIPICS.CCC.2023.6 - LIPIcs PDF text (definition of C-relativizing,
  Proposition 1, Remark 2).
- H. Ren, R. Santhanam, "A Relativization Perspective on Meta-Complexity," STACS 2022,
  LIPIcs 219, 54:1-54:13, DOI 10.4230/LIPICS.STACS.2022.54 - LIPIcs PDF text (abstract,
  Theorems 13-15).

**Named within the sources but not opened this run (not cited for any claim).**
- R. Impagliazzo, S. Rudich - the first relativized Pessiland construction (attributed
  by Wee 2006).
- A. Akavia, O. Goldreich, S. Goldwasser, D. Moshkovitz (AGGM06) - nonadaptive
  reduction barrier.
- K. Ko 1991; S. Hirahara FOCS 2022 - the non-relativizing `sigma_1` hardness, as cited
  by HN26.
- H. Lin, M. Zheng (MZ26) - the k-CSP hardness theorem behind the improved GapDMMSA
  reduction, as cited by HN26.
- T. Baker, J. Gill, R. Solovay 1975 - the oracle template (cited in the parent room).
