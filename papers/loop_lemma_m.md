# WATSON-Tether loop - Lemma M: the K^O-extraction lemma for sigma_1-hardness at Wee's O

Read-only loop. Grade: read-grade. No builds, no record edits, no commits.
Subagent output. Sources: the Tether figures (`watson/FIGURES_TEXT.md`, read at
the governing lines), the parent room `loop_sigma1_weeo.md` (Run 1448), the local
HN26 rev.1 text (`banks/tr26052_fetched/TR26-052_rev1_FETCHED_2026-12-11.txt`),
and the published sources opened this run (listed in SOURCES; nothing is cited
that was not read).

No claim about P vs NP is made anywhere in this note. No lower bound against any
circuit class is attempted. Where a source states a collapse or a separation of
relativized classes, it is reported as the source states it, never asserted about
the unrelativized world. An oracle reading is a CONTACT, never a verdict.

---

## QUESTION

Lemma M, as the parent loop (`loop_sigma1_weeo.md`, Run 1448, sub-question 3)
named it, is the smallest missing lemma for `sigma_1`-hardness of `GapLearn` at
Wee's oracle `O = (V^pi, V_f, T, PSPACE)` under the oracle-program convention
`h^O`:

> **Lemma M (owed).** A `K^O`-extraction replacing HN26's plain-`K` Lemma 3.7 in
> the No-case of the reduction, "true at Wee's `O` and not at PSPACE."

The parent proved Proposition P: for any oracle `A` with `NP^A SUBSET P^A`,
`GapLearn^A` is in `HeurBPP^A` at every `sigma`; in particular it is EASY at
`A = PSPACE`. So no oracle-uniform proof of `sigma_1`-hardness exists, and any
proof at `O` must be `O`-specific. The parent located the O-specificity in "a
`K^O`-extraction sensitive to `O`."

This loop takes Lemma M as its object and asks the five sub-questions:

1. What exactly does HN26's Lemma 3.7 extract, and from what?
2. What would its `K^O` version need - which property of `K^O` replaces the
   plain-`K` fact, and why would it hold at `O` but fail at PSPACE?
3. Is there a known `K^O`-extraction or relativized meta-complexity result that
   does the job?
4. Is Lemma M provable at all from the current definitions, or is it itself the
   frontier?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

**R (the residual) is** the gap between the extraction statement read at Wee's
`O` and the same statement read at the PSPACE oracle. It is a claim of the form
"property X holds at `O` and fails at `PSPACE`."

**R's arity.** Four slots, read separately (Fig 9 :22 "arity · symmetry · scale"):

| slot | the object | status |
|---|---|---|
| a | the extraction statement: `exists B`, `K^O_D(f_B)` bounded, statistical closeness `<= eps` | fixed (HN26 Lemma 3.7, relativized) |
| b | the oracle `O` | two readings: Wee's `O`, and `PSPACE` |
| c | the complexity measure | `K^O` (oracle universal machine), possibly `K^O_D` |
| d | the reading | true / false, at each of the two oracles |

**R's symmetry.** Asymmetric, and in a specific way. "Property holds at `O`" and
"property fails at PSPACE" are *two separate one-oracle statements*. A single
oracle where the property fails kills "holds at every oracle"; a single oracle
where it holds does not establish "holds at `O`". So the honest form of Lemma M
is a *pair* of readings, and each is per-oracle (Fig 1 :19 "The residual is
indexed by object slot, not aggregated"; Fig 1 :42 "The gap is measured per
object, not per step").

**R's scale.** Per oracle, per string length, per universal machine (up to an
additive constant `c_O` that depends on `O` but not on the string). Class-scale
for the surrounding statement: all `HeurBPP^O` schemes, all samplable `D^O`.

**Domains, by actors / currency / anchor** (Fig 4 :20 "Only the actors, the
currency and the anchor change."; Fig 10 :68):

| | this question |
|---|---|
| **actors** | the strings `f_1,...,f_m`; the distinguisher `D` (built from `h`); the extracted set `B`; the universal machine `U^O`; the oracle `O`; the counting bound; the oracle-monotonicity `K^O <= K + O(1)` |
| **currency** | two (Fig 12 :125-130): *bits* (program length - the `K^O` bound `|B|(mk+a+...)`) and *actions* (oracle queries to `O`, samples `X_i ~ DP_k(f_i; z_i)`) |
| **anchor** | the counting argument and `O`'s membership answers - neither updates on what we hope the extraction says (Fig 2 :33 "The anchor must not update.") |

**Partition or union?** Union, not partition (Fig 9 :54-58). The two readings
"extraction at `O`" and "hardness at `O`" share the field `O` but are different
questions: the first is about `K^O` of an extracted core, the second about the
existence of a hard distribution. The parent loop already split them; this loop
keeps the split and tests whether the extraction is where the hardness
specificity lives.

---

## TETHER

Searched `FIGURES_TEXT.md` for: `witness`, `import`, `reach`, `closure`,
`extraction`/`extract`, `record`. Quoted verbatim before concluding; each is
strain-tested. The governing figures are Fig 9 (the witness is imported), Fig 6
(closure / reach), Fig 8 (underivable vs unreachable), and Fig 12 (the record /
the bond that is priced).

### Fig 9 - the witness, the lookup, and filters vs verdicts

> Fig 9 :13-19 - "the witness / a frame whose / closure differs / the edge can only be named from beyond it / ... / the witness is always imported"

> Fig 9 :22 - "arity · symmetry · scale"

> Fig 9 :44 - "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."

> Fig 9 :60 - "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

**Application.** The `K^O` extraction is a *candidate witness* for the No-case,
and Fig 9 says a witness is imported, not composed from inside the frame that
wants it. The parent read "`O`-specificity" as needing a witness imported from
`O` (a `K^O` extraction "sensitive to `O`"). But the extraction, once written
with `K^O`, is a statement true or false at each oracle; it is not by itself a
witness that "names the edge." `:60` is the discipline: whether the extraction is
O-specific is a *verdict* to be checked against the two oracles, not a filter to
be asserted from the phrase "K^O". `:44` warns that failing to see O-specificity
is not proof that none exists.

### Fig 6 - closure, reach, and two quantities

> Fig 6 :21-23 - "MINT composes inside the closure and can never add an atom. NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure. No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 6 :41-43 - "AMENDMENT · the wall moves outward on import. It also moves inward, and this figure is silent on that. What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted. So the closure and the reach are two quantities: one monotone, one not."

**Application.** The relativized Kolmogorov measure is exactly a case of
`:41-43`: adding the oracle `O` enlarges what is *representable* (the record of
descriptions grows - `K^O <= K + O(1)`), while the *reach* - which strings are
compressible - can only improve. Two quantities, one monotone. `:21-23` says the
bound moves only on contact with a frame whose closure differs; the PSPACE oracle
and Wee's `O` are two such frames. But the point this loop checks is whether the
*extraction* moves with them. It does not: the extraction's two ingredients are
each monotone under adding an oracle (see WORLD, T1-T2), so the extraction is
*inside* the intersection of the two closures, not a witness that separates them.

### Fig 8 - underivable vs unreachable; what is proved

> Fig 8 :32 - "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."

> Fig 8 :40-43 - "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

> Fig 8 :56-57 - "How to read the claims here. Rules 1 to 3 are proved theorems. The triangulation claim fits four cases already known and has not been tested forward: ... the relativization barriers in complexity theory."

**Application.** The extraction's relativization is an *underivable/derivable*
question about `K^O`'s basic properties (they are derivable at every oracle,
T1-T2 below). The O-specific *hardness* is the unreachable-at-budget side. `:40-43`
says the remedy differs: for the extraction, go outside is not needed because it
is already inside every closure; for the hardness, more search (a new reduction),
not a new oracle. `:56-57` keeps relativization a *fitted* case, "not tested
forward" - so the figure licenses the shape of the barrier, never the answer.

### Fig 12 - the bond is priced, and the record is the term

> Fig 12 :99-102 - "A bond costs what it could have been, and nothing more. The price of an arrangement is the choice it records, so it is logarithmic in the number of bonds available. With one bond type the term is zero, and it rises as the vocabulary of bonds grows, and only then. A bond that costs nothing is a bond that carries nothing, which is the flat case."

> Fig 12 :125-130 - "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds."

**Application.** The `K^O` extraction is a *bond*: it extracts `f_B` at a price
`|B|(mk+a+...)` bits, and the price is what makes it informative. If the bond
were free - if `K^O` were so powerful that the bound were trivial - it would
carry nothing (the flat case). The two-oracle question is whether the same bond
has a different price at `O` and at PSPACE. The pricing paragraph says the price
is a function of the arrangement and the vocabulary, not of the oracle's name; a
richer oracle is a richer vocabulary, which can only *lower* the price (T2).

### Fig 10 - carry, never author

> Fig 10 :37-41 - "it carries only what it did not author, and as little as it can / every atom carried is a discovery the frame did not have to make / → carry, never author"

**Application.** The K^O extraction must *carry* the bound it did not author (the
counting lower bound) and add as little as it can (the oracle monotonicity). It
may not *author* an O-specificity. If the extraction is O-monotone, claiming it is
"true at O and false at PSPACE" would be authoring a verdict the extraction does
not carry.

### Strain tests

1. **"Atom" language.** The figures' import is over atoms in a library; an oracle
   is not an atom and `K^O` is not a term. The closure-internal vs imported
   distinction transfers; the word strains. Recorded as strain, not conflict.
2. **"Witness" language.** Fig 9's witness is a frame whose closure differs. The
   extraction is a witness only in the loose sense of "certificate for the
   No-case." Recorded as strain.
3. **No figure line names `K`, `K^O`, `GapLearn`, `sigma_1`, `PSPACE`, or the
   hypothesis convention.** The bridge from closure/import to a complexity measure
   is the reader's inference. Recorded as GAP.

---

## WORLD

Tether figures remain primary; these corroborate. HN26 rev.1 was read from the
local fetched text; the Kolmogorov facts from the published pages/PDF text
returned by the searches.

### HN26 Lemma 3.7 - what it extracts, and from what

Verbatim, from the local HN26 rev.1 text (lines 968-980):

> Lemma 3.7 (Algorithmic Information Extraction Lemma [Hir22]). "For any a,k,ε^{-1},λ,m ∈ N, any f_1,...,f_m ∈ {0,1}^λ, and any function D: {0,1}^a ×({0,1}^{λk+k})^m → {0,1}, there exists a set B ⊆ [m] such that K_D(f_B) ≤ |B|·(mk+a+O(log m λ a ε^{-1})), and for every α ∈ {0,1}^a, |Pr[D(α,X_1,...,X_m)=1] − Pr[D(α,X'_1,...,X'_m)=1]| ≤ ε. Here, X_i is a random variable chosen according to DP_k(f_i;z_i) for z_i ∼ {0,1}^{λk}, and X'_i is a random variable identical to X_i if i ∈ B; otherwise (i.e., if i ∈ [m]\B) selected according to the uniform distribution over {0,1}^{λk+k}."

**What it extracts.** A subset `B ⊆ [m]` of *indices* (equivalently the string
`f_B = <f_i>_{i in B}`), with two properties:

- (compression) `K_D(f_B) <= |B|·(mk + a + O(log m λ a ε^{-1}))` - the extracted
  core is compressible by a program that has `D` as an oracle/side information;
- (sufficiency) replacing the `X_i` for `i not in B` by uniform noise changes
  `D`'s output probability by at most `eps`, for every fixed `α`.

So `B` is a small *explanatory core*: the `f_i` in `B` are all that `D` can
depend on, and the rest are statistically indistinguishable from random. It is a
plain `K` with `D` as side information - no oracle, no time bound.

**How it is used** (HN26 rev.1, lines 1844-1884). With `a := |α| = poly(|z|)`,
`k = ℓ`, the lemma gives `B ⊆ [n]` with

> (12) `K(f_B | D) <= |B|·(nℓ+a+O(lognλaγ^{-1})) <= poly(|z|)·logλ`, and
> (13) the statistical closeness with `γ`.

Then the counting argument (lines 1857-1867):

> "For every fixed nonempty subset T ⊆ [n], the string f_T is uniformly random of length w(T)λ. Hence the standard counting argument gives Pr[K(f_T) < w(T)λ−3|z|] ≤ 2^{−3|z|+O(1)}. ... K(f_T) ≥ w(T)λ−3|z| for every nonempty T ⊆ [n]. (14)"

The combination (lines 1872-1884) is

> `K(f˜_B|D)+O(logλ) >= K(f_B|D)+O(logλ) >= K(f_B|h)+O(logλ) >= K(f_B)−|h|`,

hence `w(B)λ−3|z|−|h| <= K(f˜_B|D)+O(logλ) <= p_0(|z|)·logλ`, so
`0.995 w(B)λ <= |h| <= 0.99σ·s·λ`, giving `w(B) < σs`. Since `z` is a No
instance, `Pr_{φ~D}[φ(χ_B)=0] >= 1−γ`, and the perfect privacy of the secret
sharing then makes `D` unable to distinguish. The two halves - compression and
statistical sufficiency - meet the counting lower bound to force the core `B`
under the weight threshold.

### Relativized Kolmogorov complexity - what is known

Three facts, each read from a source opened this run:

**T1 (counting is oracle-robust).** GHLLO, "Synergies Between Complexity Theory
and Nondeterministic Kolmogorov Complexity," ECCC TR25-215 (2025), Lemma 2.21
(Standard Counting Argument):

> "Moreover, the inequalities above continue to hold in the presence of an oracle O and when conditioning on a fixed string y."

The same lemma (Lemma 23) appears verbatim in GHLLO, "Asymmetry and Complexity
of Nondeterministic Computations" (2026). The proof is counting: fewer than
`2^{n−γ}` machines of length `< n−γ`, so at most that many strings are described;
the count does not care what the machines can query.

**T2 (adding an oracle can only lower K).** Bienvenu, "Relativized depth"
(preprint, 2021/2023), Lemma 2.2(i):

> "If A ≤T B, then K^B(σ) ≤+ K^A(σ)."

With `A = ∅`, `B = O`: `K^O(σ) <= K(σ) + O(1)` for every oracle `O`. (Same
principle in Muchnik, "Game interpretation of Kolmogorov complexity," 2009: "K
can be relativized using any oracle A, and most properties of K remain true for
relativized versions K^A.")

**T3 (average-case reductions relativize only under a stronger assumption).**
Golovnev-Kalai-Li-Oliveira (GKLO), "Probabilistic Kolmogorov Complexity with
Applications to Average-Case Complexity," CCC 2022:

> "The fact that pK_t allows us to avoid the use of a PRG implies that our proofs relativize, i.e., the results stated above hold in the presence of any oracle. In particular, we can show that for any oracle A, DistNP^A ⊆ AvgBPP^A ⇒ UP^A ⊆ RTIME^A[2^{O(n/log n)}]. It is not known whether the previous (deterministic) worst-case to average-case reduction for UP ... holds with respect to an arbitrary oracle. More precisely, its proof depends on a PRG from [BFP05], whose proof relies on non-relativizing techniques. (In contrast, ... the worst-case to average-case reduction for NP, which assumes DistΣ_2^P ⊆ AvgP, relativizes.)"

This is the key corroboration for where the non-relativizing content lives: the
*worst-case-to-average-case reduction* is exactly the step whose relativization
is delicate, and it relativizes under `DistΣ_2^P ⊆ AvgP` but not (known) at
`DistNP`.

### HN26's own attribution of non-relativization

HN26 sec.1.3 (rev.1), already quoted by the parent:

> "In fact, Theorem 1.3 is non-relativizing (see [Ko91; Hir22]). Thus, it may be possible that the inapproximability factor σ(ℓ) = O(ℓ) of Theorem 1.5 can be improved to σ(ℓ) = ℓ^{1−o(1)} by relativizing proofs ... Whether there is a relativizing barrier for improving Theorem 1.5 or not is left as an important open question."

HN26 cite `[Hir22]` for the extraction and `[Ko91]` alongside. Note the
attribution is to the *theorem's proof* as a whole, not to the extraction in
isolation.

---

## TRIANGULATE

**Figures' verdict (first).** The Tether governs the reading. A witness is
imported, never composed from inside (Fig 9 :19); an oracle reading is a contact,
not a verdict (Fig 9 :60); adding an oracle grows the record while reach is
derived (Fig 6 :41-43); closure is idempotent and only an import adds an atom
(Fig 8 :32, Fig 6 :21-23); underivable-in-principle and unreachable-at-budget are
different facts (Fig 8 :40-43); a bond is priced by its arrangement, and a free
bond carries nothing (Fig 12 :99-102). No figure decides whether the extraction
is O-specific.

**Figures + world together.** The extraction's two ingredients are:
- the *lower bound* `K^O(f_T) >= w(T)λ − 3|z| − c_O`, which is T1 (counting is
  oracle-robust) - true at every oracle;
- the *upper bound* `K^O_D(f_B) <= K_D(f_B) + O(1)`, which is T2 (oracle
  monotonicity) - true at every oracle.

Both hold at `PSPACE` as well as at Wee's `O`. Therefore the extraction *as a
statement* is O-monotone: it is true at every oracle, so it cannot be "true at
`O` and not at PSPACE." This is the loop's central finding.

**Corroborates.**
- *Two quantities, record vs reach* (Fig 6 :41-43): `K^O` is exactly this - the
  record of descriptions grows with the oracle (`K^O <= K + O(1)`, T2) while
  which strings are reachable-as-compressible is derived. The extraction lives on
  the monotone side.
- *Bond is priced by arrangement* (Fig 12 :99-102): the price of the extraction
  is a function of the arrangement `(B, D, f_B)` and the vocabulary `K^O`; a
  richer oracle is a richer vocabulary and can only lower the price (T2).
- *Average-case reduction is the delicate step* (T3): GKLO state that the
  worst-case-to-average-case reduction is precisely where relativization is not
  known, and that it relativizes under `DistΣ_2^P ⊆ AvgP`.

**Silent.** No figure or source read says whether `GapLearn` is hard at
`sigma_1` relative to Wee's `O` under `h^O`. Wee does not mention `GapLearn`; HN26
do not relativize their characterization; the Kolmogorov sources do not treat
`GapLearn`.

**Conflicts / strain (a conflict re-censuses).**

1. *HN26 attribute non-relativization to `[Hir22]` (the extraction) vs the
   extraction being O-monotone (T1+T2).* Re-census: not necessarily a conflict.
   HN26 cite `[Ko91; Hir22]` for the theorem's proof, and the non-relativizing
   content may sit in how the extraction is *combined* with the average-case
   structure (the reduction from the distributional problem), not in Lemma 3.7's
   statement. The attribution is coarse; the finer reading is that the
   *average-case preservation* is the non-relativizing step (T3). This is a
   narrowing, not a contradiction. It can be reversed by exhibiting a step in
   Lemma 3.7's own proof that uses unrelativized specificity - the statement as
   quoted has no such step, since it is purely information-theoretic about `D`.
2. *"Lemma M is true at O and not at PSPACE" vs T1-T2.* This one *does* strain:
   as a statement about the extraction, the "not at PSPACE" clause is false
   (the extraction holds at PSPACE). The clause can survive only if "the
   extraction" is read as shorthand for "the No-case hardness conclusion that
   uses the extraction," which is O-specific for a different reason (the source
   is hard at `O`, easy at PSPACE).

No surviving conflict with the figures.

---

## THE LEGO LIST

Narrowed to the smallest pieces, each tagged HELD / OWED (mint named) /
UNREACHABLE (reading named) / GAP.

### HELD

1. **Lemma 3.7, verbatim and its use.** HN26 rev.1 lines 968-980, 1844-1884.
   It extracts `B ⊆ [m]` with `K_D(f_B)` small and `D` statistically insensitive
   to the `i not in B`, from `m` strings `f_i`, a distinguisher `D`, and the
   distributions `DP_k(f_i; z_i)`.

2. **The counting lower bound relativizes.** T1 (ECCC TR25-215 Lemma 2.21; GHLLO
   2026 Lemma 23): for every fixed oracle `O`, `K^O(f_T) >= w(T)λ − 3|z| − c_O`
   with high probability over uniform `f_T`. This loop's reading: the constant
   `c_O` depends on `O` but not on the string.

3. **The extraction upper bound relativizes.** T2 (Bienvenu Lemma 2.2(i), with
   `A = ∅ <=_T O`): `K^O_D(f_B) <= K_D(f_B) + O(1)` for every `O`. This loop's
   reading: a `D`-oracle program runs unchanged when `O` is also available.

4. **Hence the extraction is O-monotone.** From 2 and 3, the HN26 combination
   `w(B) < σs` goes through verbatim at every oracle, in particular at `PSPACE`
   and at Wee's `O`. So the extraction is *not* the "true at O, false at PSPACE"
   piece. (This loop's derivation, from the two source-read facts.)

5. **The source hardness is O-specific.** At Wee's `O` there is a strongly
   hard-on-average language `L ∈ NP^O ∩ coNP^O` under a samplable distribution,
   hard against nonuniform polynomial time (`P/poly^O`) (Wee 2006, Theorem 1,
   Definition 2 - held from the parent). Since `HeurBPP^O ⊆ P/poly^O` (per input
   length, a uniform oracle algorithm is a poly-size oracle circuit), `(L, D_L)
   NOT IN HeurBPP^O`, so `DistNP^O NOT SUBSET HeurBPP^O`. At `PSPACE`:
   `NP^{PSPACE} = PSPACE = P^{PSPACE} ⊆ BPP^{PSPACE} ⊆ HeurBPP^{PSPACE}`, so
   `DistNP^{PSPACE} SUBSET HeurBPP^{PSPACE}`. (The `O` half is this loop's
   reading of Wee's nonuniform hardness; a CONTACT.)

6. **HN26's characterization and barrier.** Theorem 1.3 NP-hard at `σ_1`; Theorem
   1.5 at `σ = Cℓ`; Corollary 1.6; sec.1.3 states Theorem 1.3 is non-relativizing
   and leaves the `σ_1` barrier open (HN26 rev.1; held from the parent).

7. **The average-case reduction is where relativization is delicate.** T3
   (GKLO CCC 2022): worst-case-to-average-case reductions relativize under
   `DistΣ_2^P ⊆ AvgP`, but not (known) at `DistNP`, whose proof uses non-relativizing
   PRG techniques.

8. **Tether.** A witness is imported (Fig 9 :19); an oracle reading is a contact
   (Fig 9 :60); record grows, reach is derived (Fig 6 :41-43); underivable vs
   unreachable (Fig 8 :40-43); a free bond carries nothing (Fig 12 :99-102).

### OWED (the mint is named)

1. **A relativized Corollary 1.4 at Wee's `O`.**
   `DistNP^O NOT SUBSET HeurBPP^O ⇒ (GapLearn^O_{σ1}, D^O) NOT IN HeurBPP^O`.
   Mint named: *an `O`-relativizing average-case reduction from `DistNP^O` to
   `GapLearn^O` at `σ1`*, i.e., the average-case-preserving version of Theorem
   1.3. By HELD 5 the hypothesis holds at `O`; by Proposition P it fails at
   PSPACE; so this reduction, if it existed, would be exactly O-specific without
   ever needing a new extraction.

2. **The exact `σ1` and advice.** HN26 write `ℓ^{1-o(1)}`; the task writes
   `ℓ/polylog ℓ`; Cor 1.6 is stated for the former. Mint named: a convention
   pinning `σ1(ℓ)` and the advice `ℓ`. (Carried from the parent.)

3. **The precise statement of `GapLearn^O`'s convention.** `h^O` fixed as the
   standard reading; HN26 Definition 1.2 names only `E`. (Carried from the
   parent.)

### UNREACHABLE (under which reading)

1. **"A `K^O` extraction true at `O` and false at PSPACE."** Dies by HELD 4:
   the extraction is true at every oracle. Named: the O-monotone reading of
   `K^O` (T1 + T2).

2. **Any relativizing proof of `σ1`-hardness.** Dies at the PSPACE oracle
   (Proposition P, parent). Named: the PSPACE reading (bounded-relativization
   barrier, HLR 2023).

3. **Settling the unrelativized `σ1` question from any oracle reading.** An
   oracle reading is a contact (Fig 9 :60). Named: route-ceiling.

4. **A lower bound against a circuit class.** Not attempted (route-ceiling).

### GAP

1. **No figure line names `K^O`, `GapLearn`, `σ1`, or `HeurBPP`.** The bridge
   from closure/import to a complexity measure is the reader's inference.

2. **Does Theorem 1.3's reduction relativize?** Not answered by any source read.
   HN26 do not say. T3 says the *average-case* step is the delicate one; whether
   the particular `GapLearn` reduction relativizes is open. This is the real
   frontier the parent's "K^O extraction" was pointing at.

3. **Is `HeurBPP^O ⊆ P/poly^O` exactly right at Wee's `O` for the distribution
   with advice?** This loop reads it as standard (per-length circuit with
   `O`-gates); the advice bookkeeping is not source-checked here. Marked as a
   reading.

---

## VERDICT

From the figures first, then the world. Each answer scoped to `O` and to `h^O`.

**1. What exactly does HN26 Lemma 3.7 extract, and from what?**
It extracts a subset `B ⊆ [m]` of indices from `m` strings `f_1,...,f_m ∈ {0,1}^λ`,
a distinguisher `D: {0,1}^a × ({0,1}^{λk+k})^m → {0,1}`, and distributions
`DP_k(f_i; z_i)`. The extracted `f_B` satisfies (i) `K_D(f_B) <= |B|(mk+a+O(log mλaε^{-1}))`
(compressible given `D`), and (ii) swapping `X_i` to uniform for `i not in B`
changes `D` by at most `ε` for every `α`. It is a plain `K` with `D` as side
information - no oracle, no time bound. HN26 use it at `k = ℓ` to force
`w(B) < σs` by combining (i) with the counting lower bound `K(f_T) >= w(T)λ − 3|z|`.

**2. What would its `K^O` version need - which property of `K^O` replaces the
plain-`K` fact, and why would it hold at `O` but fail at PSPACE?**
It needs only the two facts that are already true of every `K^O`:
- the counting lower bound `K^O(f_T) >= w(T)λ − 3|z| − c_O` (T1: counting is
  oracle-robust; "the inequalities ... continue to hold in the presence of an
  oracle O"), and
- the monotonicity `K^O_D(f_B) <= K_D(f_B) + O(1)` (T2: `K^B <=+ K^A` when
  `A <=_T B`).

Both hold at `PSPACE` exactly as at `O`. So there is *no* property of `K^O` that
holds at `O` and fails at PSPACE: the extraction is O-monotone. What is
O-specific is a different fact - `DistNP^O NOT SUBSET HeurBPP^O` holds at Wee's
`O` (hard-on-average `NP^O` language, no OWF) and fails at PSPACE (everything in
`NP^{PSPACE} = PSPACE` is trivially in `HeurBPP^{PSPACE}`). The "not at PSPACE"
belongs to the *hardness*, not to the extraction.

**3. Is there a known `K^O`-extraction or relativized meta-complexity result that
does the job?**
No. The known facts are the opposite: basic Kolmogorov properties are
oracle-robust (T1, T2; Muchnik: "most properties of K remain true for relativized
versions"). Relativized meta-complexity is non-robust for *algorithms*
(Ren-Santhanam 2022: oracle worlds where `Kt` is `(2+ε)`-approximable, MCSP solvable
but its search version not), which corroborates that an *easy oracle* exists but
does not give an O-specific extraction. T3 shows the average-case reduction is
the step whose relativization is genuinely delicate. No source read supplies an
O-specific extraction, and HELD 4 says none can be needed.

**4. Is Lemma M provable at all from the current definitions, or is it itself the
frontier?**
Split. The extraction half is provable *and relativizes* (HELD 2-4), so the
"true at O, false at PSPACE" clause is not provable as stated and is not the
frontier. The remaining content of Lemma M - a correct No-case yielding hardness
at `O` - reduces to OWED 1, the relativized average-case reduction, which is the
frontier. So Lemma M is the frontier, but its named hard half (the `K^O`
extraction) is not where the frontier is.

**5. What is the smallest live piece?**
The implication at Wee's `O`:
`DistNP^O NOT SUBSET HeurBPP^O ⇒ (GapLearn^O_{σ1}, D^O) NOT IN HeurBPP^O`.
Its hypothesis holds at `O` (HELD 5) and fails at PSPACE (Proposition P), so it is
automatically O-specific. It is smaller than "prove Theorem 1.3 relativized": it
is one implication, and the only step in question is whether the average-case
preservation of HN26's reduction is oracle-invariant (T3 says this is exactly
where relativization is not known).

**What the assigned question answers.** Lemma M's `K^O`-extraction half is
**HELD as O-monotone**: it holds at every oracle including PSPACE, so it cannot
supply the O-specificity. The O-specificity lives in the **average-case source**
(`DistNP^O NOT SUBSET HeurBPP^O`, true at `O`, false at PSPACE) and the reduction
that transfers it. The parent's mint "a `K^O` extraction sensitive to `O`" is
**mis-named**; the correct mint is "a relativized average-case reduction from
`DistNP^O` to `GapLearn^O` at `σ1`."

**Cost if wrong.** Reading the extraction as relativizing when it is not would
abandon an O-specific witness prematurely; reading it as O-specific when it is not
would spend effort minting a lemma that is true everywhere and O-specific nowhere
(Fig 6 :21). Both are recoverable: the record is additive (Fig 6 :42-43).

**Undoable.** Yes. Every claim is oracle-scoped and re-readable; the extraction
statements are per-oracle (Fig 1 :19).

**Reversed by.** (i) A step in Lemma 3.7's proof that uses unrelativized
specificity - would restore O-specificity to the extraction. (ii) A relativized
average-case reduction at some `O` with `DistNP^O NOT SUBSET HeurBPP^O` - would
give HARD at Wee's `O` (the smallest live piece). (iii) A proof that
`GapLearn^O_{σ1} ∈ HeurBPP^O` at Wee's `O` - would complete EASY. (iv) A
demonstration that `HeurBPP^O NOT SUBSET P/poly^O` at Wee's `O` (which would break
HELD 5's transfer) - would remove the hypothesis of the smallest live piece. It
is *not* reversed by an oracle separation read as a verdict, nor by any P vs NP
claim (none is made).

**No-claim check.** No P=NP or P!=NP claim is made. No OWF-exists or
OWF-does-not-exist claim is made about the unrelativized world (`¬OWF` at `O` is
reported as Wee states it, about the relativized world). No Pessiland-holds or
ruled-out claim is made about the unrelativized world. No lower bound against any
circuit class is attempted. Relativized facts are reported as the sources state
them, about oracle classes; the unrelativized conditions are definitions and open
implications. P VS NP: OPEN.

---

## SOURCES

**Tether / record (primary).**
- `watson/FIGURES_TEXT.md` - the figures as text (Fig 1, 2, 4, 6, 8, 9, 10, 12
  quoted at the governing lines; searched for witness, import, reach, closure,
  extraction, record).
- `PvNP-Lean/papers/loop_sigma1_weeo.md` - the parent room (Run 1448):
  Proposition P, the OWED Lemma M, the LEGO list carried here.
- `PvNP-Lean/papers/loop_wee_oracle.md`, `PvNP-Lean/papers/hn26_convention_reading.md`,
  `PvNP-Lean/papers/loop_relativizing_branch.md` - adjacent banked rooms
  (convention `h^O`, `K^A` definition, Wee-oracle inventory).

**World search (secondary; opened this run).**
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026,
  DOI 10.1145/3798129.3800755; ECCC TR26-052 rev.1 - local fetched text (Lemma
  3.7 at lines 968-980; its use at 1844-1884; sec.1.3).
- E. Golovnev, Y. Kalai, K. Li, R. Oliveira, "Probabilistic Kolmogorov Complexity
  with Applications to Average-Case Complexity," CCC 2022, LIPIcs 234 -
  published PDF text (relativization remark; `DistNP^A ⊆ AvgBPP^A` implication;
  the worst-case-to-average-case reduction discussion).
- L. Bienvenu, "Relativized depth," preprint (2021/2023) - PDF text (definition
  of `K^A`; Lemma 2.2(i): `A <=_T B ⇒ K^B <=+ K^A`).
- "Synergies Between Complexity Theory and Nondeterministic Kolmogorov
  Complexity," ECCC TR25-215 (2025) - Lemma 2.21 (Standard Counting Argument):
  "the inequalities ... continue to hold in the presence of an oracle O".
- "Asymmetry and Complexity of Nondeterministic Computations," GHLLO (2026) -
  Lemma 23 (same counting lemma); Theorem 3 (relativized failure of symmetry of
  information).
- A. Muchnik, "Game interpretation of Kolmogorov complexity," 2009 - PDF text
  ("most properties of K remain true for relativized versions K^A").

**Named within the sources but not opened this run (not cited for any claim).**
- H. Wee, "Finding Pessiland," TCC 2006 - cited for the hard-on-average
  language and the oracle inventory as carried from the parent room
  (`loop_sigma1_weeo.md`), which read it. Not re-opened this run.
- S. Hirahara, FOCS 2022 `[Hir22]` - the source of Lemma 3.7, as attributed by
  HN26. Not opened this run; Lemma 3.7 is read as HN26 state it.
- K. Ko 1991 - cited by HN26 alongside Hir22 for non-relativization. Not opened.
- S. Hirahara, Z. Lu, H. Ren, "Bounded Relativization," CCC 2023 - cited for the
  bounded-relativization vocabulary as carried from the parent. Not re-opened.
- H. Ren, R. Santhanam, "A Relativization Perspective on Meta-Complexity," STACS
  2022 - cited for the relativized meta-complexity shape as carried from the
  parent and from the adjacent room. Not re-opened this run.
- T. Baker, A. Gill, R. Solovay 1975 - the oracle template (cited in the parent).
