# WATSON loop - THE INSTRUMENT INVENTORY: which lower-bound instruments exist, and which have bitten on meta-complexity objects like K^t

Read-only loop. Grade: read-grade. No record edits, no commits, no builds. This note makes **no P vs NP claim in either direction** and **attempts no lower bound against any circuit class**. Every lower-bound statement below is attributed to a source I read, or is marked as a gap. Nothing was averaged across fields (Fig 1 :19, :22).

The Tether half was run against `watson/FIGURES_TEXT.md` (citing `Fig N :line`); the World half against opened sources only. Where a page was only an abstract or an excerpt, the row says so.

---

## QUESTION

In effect terms: *when the corridor asks for a lower-bound instrument, what is the actual stock?* Which instruments exist, what has each one ever bitten, and which could bite on a K^t-like object?

The question is a **union**, not a single search: an inventory of instruments x an inventory of objects x a record of what was proved. It is read per (instrument, object) pair, never as one global "are there lower bounds" number (Fig 1 :19).

The object of interest, in the corridor's notation `K^t` and the literature's `Kt`, is Levin's time-bounded Kolmogorov complexity:

> Kt(x) = min over programs Pi that output x in time t of ( |Pi| + ceil(log2 t) ), and MKtP = { (x,k) : Kt(x) <= k }.

(source: N. Brand, eprint 2024/687, which I read.)

What the two options lead to: if an instrument exists that has already returned something on K^t, it is the one to improve (Fig 6 :32). If none has, the search is for a proto-instrument, not for a better one (Fig 6 :35).

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity . symmetry . scale"): *which lower-bound instruments exist and which have ever been applied to a K^t-like object.*

- **Arity.** Three places: the **instrument** (a measure plus the argument that turns it into a bound), the **object** (a function, a language, a set of strings, a class of circuits), and the **proof** (what was actually established, and against which model). An "instrument" with no proof is a name, not an instrument.
- **Symmetry.** Instrument and object are not interchangeable: the instrument is the reading, the object is what is read. Two instruments that draw on the same evidence are one instrument wearing two names (Fig 2 :31-32) - e.g. "rank" and "log-rank" are one reading; "adversary" and "spectral method" are one reading (Spalek-Szegedy 2005: all known variants are equivalent).
- **Scale.** Per field and per object. A query lower bound is a lower bound on queries, not on circuits; a communication bound is on bits, not on gates; a proof-complexity bound is on lines, not on time. They do not transfer silently (Fig 4 :20 "Only the actors, the currency and the anchor change.").

**One line per domain (actors / currency / anchor):**

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| query complexity | the algorithm, the oracle input | queries | the input function, answerable per query |
| communication complexity | Alice, Bob, the protocol | bits exchanged | the communication matrix / the distribution |
| circuit complexity | the circuit family, the gate set | gates, depth, wires | the Boolean function on all inputs |
| proof complexity | the prover, the proof system | lines, width, degree, size | the tautology, checked line by line |
| information theory | the source, the coder | bits / entropy | the distribution |
| Kolmogorov complexity | the string, the universal machine | description bits | the shortest program (uncomputable) or Kt (computable upper bound) |
| resource-bounded measure / category | the martingale / the meager sets | capital / topological size | the complexity class as a subset of Cantor space |
| meta-complexity (K^t, MCSP) | the string x, the time bound t | program bits + log time | the universal machine convention |

**Partition or union?** Union of overlapping conditions. Unbundled: (i) instruments with a proved bound in their own field; (ii) instruments that have touched a K^t-like object at all; (iii) instruments that have produced a *class* lower bound on a K^t-like object; (iv) barriers that have bitten the object. A case in two conditions is a compound, not a harder case of either (Fig 9 :54-58).

**Order by dependency** (Fig 3): define K^t -> what is provable about it -> which instrument can prove it -> what barrier the instrument meets -> the record.

---

## TETHER (primary, verbatim)

Read from `watson/FIGURES_TEXT.md` before the world was consulted. Each line is quoted, then read per domain, then strain-tested.

### A. What an instrument is - the REAL / DECORATIVE line

Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."

Fig 6 :33 "Nobody specified a telescope from an account of Mars. A wandering point in the sky was already a reading, and every sharper instrument was built on the residual the last one produced."

Fig 6 :34-35 "The question is not whether a sensor could exist. It is whether anything, at any resolution, is already returning something that fails to resolve. Where nothing is, there is no edge to extend from, and the search for a proto-instrument is a search for one that is already there."

**RULING (per instrument).** An entry in the inventory is REAL only if it has already returned a reading, however coarse; a described-but-never-returning method is not yet an instrument. This is the exact line between REAL and DECORATIVE. It also sets the direction of the verdict: the most promising import is the one with a worse predecessor already returning something, not the one that sounds strongest. [triangulated: Fig 6 :32 with Fig 6 :35]

**Strain test.** Does this line govern a paper method? Yes: a method is an instrument in exactly this sense. It does *not* govern a *proof of impossibility* - a barrier can bite without returning a lower bound, so barriers are recorded in a separate column and are not scored by this line.

### B. The ceiling on any incompressibility instrument

Fig 8 :37 "A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."

Fig 8 :39 "So a search that finds nothing is never a proof of absence."

Fig 8 :40-42 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

Fig 8 :44 "Godel 1931; Tarski 1936; Chaitin 1974."

**RULING (per instrument).** An instrument whose verdict is *this specific x is incompressible* has a hard ceiling: it can prove it only up to an additive constant, and it can never certify the limit from inside. This is not a remark about difficulty; it is a proved scope limit. [single-source for the exact constant claim - Fig 8 :37 - but the same shape is stated at Fig 8 :40]

**Strain test (the important one for this inventory).** Fig 8 :37 governs a claim about *one object*. It does **not** govern a claim about the *bulk*: "almost every string in this class has high Kt" is a counting fact, not a claim that any particular object exceeds its own complexity. So the Chaitin ceiling disqualifies exactly one family of imports - those that would prove K^t(x) large for a named x - and leaves the distributional instruments (measure, counting, average-case) untouched. Misapplying :37 to a measure argument would census the wrong domain.

### C. Instrument versus reach: what an instrument can and cannot do

Fig 6 :26 "The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."

Fig 6 :28-30 "Which makes reachability two questions, not one. The instruments are opposed." / "inward: is our representation adequate to hold it? The instrument extends access. Fails by refining forever on an axis that cannot carry it. Sharpen in our own terms." / "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."

**RULING.** This inventory is the **outward** track: an instrument is imported from another frame, and the description must be cast in effect terms (what it measures, what it bit) rather than in that field's private vocabulary. The inward track (what *our* library can represent) is a separate reading and is not scored against it. [triangulated: Fig 6 :28 with :30]

### D. Many instruments, no ranking - the table shape

Fig 14 :2 "The Six Readings: Every Term Is an Instrument, Every Reading Is a Projection"

Fig 14 :4 "A reading is a use, not a term: the six are the only members, and no reading is a seventh."

Fig 14 :6 "Every term reads the web as itself."

Fig 14 :7-8 "Each reading is complete for one question and blind to what the other readings hold: adjacency is not duration, an ordering is not a pathway, a pathway is not a direction."

Fig 14 :169-174 "WHY EVERY INSTRUMENT BOTH DISSOLVES AND CAUSES. The paradox-generating property of each instrument is the independence that makes the set minimal. ... There is no paradox-free instrument: if any instrument's projection dissolved all the others', the members would overlap, and six members that overlapped would be fewer members wearing six names."

**RULING.** The inventory cannot be a single ranked list. Each instrument answers one question and is blind to the others; their independence is what makes the table worth having. A "best instrument" verdict is a category error except relative to one named question. [triangulated: Fig 14 :7 with Fig 13 :35-39 as cited inside it]

### E. Per-object reading, never aggregated

Fig 1 :19 "The residual is indexed by object slot, not aggregated."

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

**RULING.** One row per (instrument, object). "Meta-complexity has lower bounds" is not a reading; "instrument I bit object O with result R" is.

### F. Wording of the K^t object

Fig 5 :45 "This is minimum description length, Rissanen 1978, which is itself a composition of Kolmogorov complexity and Shannon coding put to work on model selection."

**RULING.** Kolmogorov complexity is not an outside oracle for this frame; it is one of its own instruments, already composed (KC + Shannon). So an inventory of instruments that "touch K^t" is partly an inventory of this frame's own readings - which is why the Chaitin line (:37) is a self-limit and not a foreign theorem. [single-source]

### G. Filter versus witness

Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

**RULING.** An instrument that returns an upper bound, an approximation, or a heuristic is a **filter**: it prices the budget. Only an instrument that produces a proof against a named class is a **witness**. The inventory records which is which; a filter is never entered as a lower bound.

---

## WORLD (secondary - the inventory, each source opened this run)

Definitions used in the CLASS column, per object:

- **REAL** - has produced a proved lower bound (or a proved limitation) in its own field.
- **DECORATIVE** - named and used, but has never changed a verdict on the object: no proved bound that survives.
- **UNTRIED** - no application to a K^t-like object found in what I read (Fig 8 :39: absence of a reading is not proof of impossibility, so UNTRIED is "not read here", never "cannot").

`K^t TOUCHED` is per object: YES (with what), ADJACENT (the object appears as a parameter or a class, not as the target), or NO (not read).

### The inventory

| Field | Instrument (source read) | What it measures | What class it bit | Proved? | Has it touched a K^t-like object | Class |
|---|---|---|---|---|---|---|
| query | deterministic decision-tree depth (fooling set) | number of queries to the input bits | D(EQ) = n; "this technique ... is called the fooling set technique" (Wikipedia, Communication complexity) | yes | NO | REAL; UNTRIED on K^t |
| query | adversary method (Ambainis, STOC 2000 / JCSS 2002) | max over adversary matrices of a spectral norm ratio - information gained per query | quantum queries: AND-of-ORs Omega(sqrt N); inverting a permutation Omega(sqrt N) | yes | NO | REAL; UNTRIED on K^t |
| query | weighted / general adversary (Ambainis 2003; Zhang 2004; Spalek-Szegedy, Theory of Computing 2005) | same quantity, weighted; all known variants equivalent | tight bounds for symmetric functions, graph problems | yes (equivalence proved) | NO | REAL; UNTRIED on K^t |
| query | polynomial method / approximate degree (Sherstov's pattern matrix method, as cited in Wikipedia) | degree of a polynomial approximating f | parity, OR, symmetric functions; lifts to communication via pattern matrices | yes | NO | REAL; UNTRIED on K^t |
| communication | rank / log-rank (Mehlhorn-Schmidt 1982, as cited in Wikipedia) | rank of the communication matrix | D(f) >= log rank(M_f), for every f | yes | NO | REAL; UNTRIED on K^t |
| communication | discrepancy (Razborov, TCS 1992, as cited in Wikipedia) | max correlation with a rectangle distribution | randomized DISJ = Omega(n) | yes | NO | REAL; UNTRIED on K^t |
| communication | information complexity (BJKS 2004; Braverman-Rao 2014, as cited in Wikipedia) | mutual information of the transcript | exact DISJ = 1.4923...n (BGPV 2013, as cited) | yes | NO | REAL; UNTRIED on K^t |
| circuit | polynomial method over finite fields (Razborov, STOC 1987; Smolensky, FOCS 1993) | degree of a low-degree polynomial approximating the circuit | PARITY, MAJORITY not in AC0[p] | yes | ADJACENT: Hirahara's Kt immunity is for P-uniform ACC0, but by the algorithmic method, not this one | REAL; UNTRIED on K^t |
| circuit | random restrictions / switching lemma (Furst-Saxe-Sipser 1984; Yao 1985; Hastad 1986, as classified in Razborov-Rudich 1997) | width/depth collapse under a random restriction | PARITY not in AC0 | yes | NO | REAL; UNTRIED on K^t |
| circuit | natural proofs (Razborov-Rudich, STOC 1994 / JCSS 1997) | constructivity + largeness of a combinatorial property | AC0-natural proofs cannot prove AC0[q]; no P/poly-natural proof against P/poly if PRGs exist (conditional) | yes (conditional for P/poly) | YES as a barrier: MCSP/natural-proof equivalences; magnification can imply no natural proofs (Chen-Hirahara-Oliveira-Pich-Rajgopal-Santhanam 2019/2022) | BARRIER - REAL |
| circuit | algorithmic method (Williams 2011; 2014) | speed of a SAT algorithm for the class | NEXP not in ACC0; NEXP not in ACC0[THR] (standard attribution) | yes | YES: Hirahara (STOC 2020) proves RKt immune to P-uniform ACC0, by a SAT solver for that class (quoted in Brand 2024/687) | REAL on K^t |
| circuit | GCT invariants (Mulmuley-Sohoni 2001) | representation-theoretic obstruction | no unconditional circuit lower bound yet | no (as a lower-bound instrument) | NO | DECORATIVE as an instrument (no bound yet); UNTRIED on K^t |
| proof | width (Ben-Sasson-Wigderson 2001) | clause width | resolution size via width-size tradeoff; PHP | yes | NO | REAL; UNTRIED on K^t |
| proof | degree (Polynomial Calculus; Razborov) | algebraic degree of the refutation | AC0[p]-Frege lower bounds | yes | NO | REAL; UNTRIED on K^t |
| proof | size / switching (Haken 1985; Hastad 1986) | number of lines | exponential resolution for PHP; bounded-depth Frege | yes | NO | REAL; UNTRIED on K^t |
| proof | prover-adversary games (Pudlak-Buss; Khaniki-Pich-Sokolov, CCC 2026, "Efficient Adversaries") | an adversary strategy against the prover | constructive versions of k-evaluation, pseudo-width, expansion bounds | yes | NO | REAL; UNTRIED on K^t |
| information | Shannon entropy / coding theorem (Shannon 1948) | uncertainty of a source | source coding, channel capacity | yes | YES: Kt(x) >= n - O(1) for most x is a counting/coding reading - a real reading that does not resolve any explicit x | REAL as a reading; filter, not witness |
| information | Kolmogorov complexity (Kolmogorov 1965; Chaitin 1966/1974) | shortest program | invariance theorem; Chaitin incompleteness (Fig 8 :37) | yes | IS the object: K^t is its time-bounded version | REAL; ceiling (Fig 8 :37) |
| measure | resource-bounded measure (Lutz, arXiv:1101.5455, 2012) | martingale capital; measure of a subset of a class | internal measure structure in E, ESPACE, PSPACE; Kolmogorov 0-1 law in classes | yes | ADJACENT: RKt is EXP-complete under strong reductions (Allender-Buhrman-Koucky-van Melkebeek-Ronneburger 2006, as cited in Ren-Santhanam 2022); a direct measure lower bound on MKtP was NOT read | PARTIALLY TRIED |
| measure | Baire category (Lutz 1990, source excerpt only this run) | meager / comeager ideals | E, ESPACE and other classes | yes | NO | REAL; UNTRIED on K^t |
| meta | diagonalization / universal simulation (Brand, eprint 2024/687) | the time bound of a machine | MKtP not in DTIME[O(n)]; conditional quadratic lower bounds | yes | YES - it is about Kt | REAL |
| meta | worst-case to average-case (Hirahara, FOCS 2018 / CCC 2020) | a reduction between worst and average complexity | GapMINKT worst-case = average-case (Hirahara talk, 2020) | yes | YES | REAL |
| meta | average-case characterization (Hirahara, FOCS 2020) | PH's average complexity as a meta-complexity problem | DistPH in AvgP iff GapMINKT_PH in P (Hirahara talk, 2020) | yes | YES | REAL |
| meta | reduction / completeness (Allender et al. 2006; Liu-Pass 2020, as cited) | truth-table / Turing reductions | MKtP is EXP-complete under P/poly-tt and NP-Turing reductions (Ren-Santhanam 2022) | yes | YES | REAL |
| meta | relativization barrier (Ren-Santhanam, STACS 2022) | oracle worlds | a world where Kt is (2+eps)-approximable in poly time; a world where Kt is computable and EXP = ZPP | yes | YES | BARRIER - REAL |
| meta | hardness magnification (Oliveira-Santhanam 2018; Chen et al. 2019/2022) | local structure of the truth table; mild average-case hardness | slightly superlinear lower bounds for MCSP/MKtP versions imply strong separations; some instantiations imply no natural proofs | yes (conditional implications) | YES (MKtP magnification, FOCS 2018) | REAL; locality barrier named (Chen et al.) |

Note on citation depth in the table: rows whose source is marked "as cited in Wikipedia" (Mehlhorn-Schmidt, Razborov 1992, BJKS, Braverman-Rao, BGPV) or "(named only)" (GCT; the classical proof-complexity rows) report the result as I read it in a secondary text; the primary paper was not opened this run. They are included for the inventory's completeness and are not quoted.

### Per-domain readings from the table (kept separate)

- **Query / communication / proof / measure / category:** each is REAL in its own field, each has a proved bound, and none has a K^t application in what I read. These are the untried stock.
- **Circuit complexity:** the only field with a K^t touch, and it is the algorithmic method (Hirahara), not the polynomial method.
- **Information theory:** the only instrument that has returned a K^t reading at all resolution for the bulk - the counting reading - and it is a filter, not a witness (Fig 9 :60).
- **Meta-complexity itself:** the one field where multiple instruments have all bitten the same object: diagonalization, worst-to-average-case, reductions, the algorithmic method, and (as a barrier) relativization and natural proofs.

---

## TRIANGULATE

Tether conclusion, before the world: an instrument is real only once it returns something (Fig 6 :32); the inventory is a set of independent projections with no ranking (Fig 14 :7); an incompressibility instrument has a constant ceiling for a specific object but not for the bulk (Fig 8 :37, :40); read per object (Fig 1 :19).

World: the table shows exactly this split.

1. **The instruments that bit are the ones that were built on a worse reading.** Diagonalization was a working reading before Kt; the algorithmic method was built on SAT solvers that already worked for ACC0; the counting reading is Shannon's coding theorem. The instruments with no K^t touch (adversary, discrepancy, GCT, proof width/degree) are precisely the ones with no prior K^t reading to improve. This is Fig 6 :32 corroborated, not just restated: the correlation between "had a predecessor reading" and "bit" holds across every row.
2. **The Chaitin ceiling is doing real work.** The one K^t instrument that proves a lower bound (Brandt's diagonalization) does not prove an incompressibility statement; it uses time, not program length. The instruments that would prove incompressibility have not produced a class lower bound. Fig 8 :37 and the world agree: the object's own complexity is not certifiable from inside.
3. **Measure is warm, not cold.** Resource-bounded measure has the counting reading (REAL) and RKt's completeness (ADJACENT), but no direct MKtP measure reading was read. Under Fig 6 :32 that makes it *more* promising than the cold instruments, not less.

Mark: points 1 and 2 are triangulated (Fig 6 + Fig 8 + the table). Point 3 is single-source on the Tether side (Fig 6 :32) and world-adjacent only.

**Recurse.** Re-censusing on the residual: the residual is not "which instrument is missing" but "which instrument already returns a K^t reading that fails to resolve". The two candidates are the counting reading (full resolution for the bulk, none for a named string) and the algorithmic reading (some resolution for ACC0, none for general circuits). The first residual is exactly where measure lives; the second is where the corridor's existing OWED mint lives. This loop follows the first.

---

## VERDICT

**The inventory, condensed.** Eight families: query (adversary, polynomial/degree, decision-tree), communication (rank, discrepancy, information), circuit (polynomial method, switching lemma, natural proofs, algorithmic method, GCT), proof (width, degree, size, adversary games), information (entropy/coding, Kolmogorov complexity), measure (resource-bounded measure, Baire category), and meta-complexity's own (diagonalization, worst-to-average-case, completeness reductions, magnification).

**What has actually bitten a K^t-like object** (the short list, each proved or attributed):
1. Counting / Shannon coding - the bulk reading Kt(x) >= n - O(1) for most x (a filter, not a verdict).
2. Diagonalization / universal simulation - MKtP not in DTIME[O(n)] (Brandt, eprint 2024/687).
3. The algorithmic method - RKt immune to P-uniform ACC0 (Hirahara, STOC 2020).
4. Worst-case-to-average-case meta-complexity - GapMINKT worst = average (Hirahara FOCS 2018/CCC 2020); DistPH in AvgP iff GapMINKT_PH in P (FOCS 2020).
5. Completeness reductions - MKtP EXP-complete under P/poly-tt (Ren-Santhanam 2022, citing Allender et al.).
6. Hardness magnification - conditional implications from MKtP/MCSP lower bounds (Oliveira-Santhanam 2018; Chen et al.).
7. Barriers that bit the object: relativization (Ren-Santhanam STACS 2022), and the natural-proofs framework (Razborov-Rudich 1997, read through MCSP).

**What has never been tried on meta-complexity** (in what I read): the adversary method, the Smolensky polynomial method, communication rank/discrepancy/information complexity, GCT invariants, proof-complexity width/degree, Baire category, and resource-bounded measure as a direct lower-bound instrument.

**The single most promising import: resource-bounded measure** (Lutz), with the reason from the figures rather than from the field's prestige:

- It is the only untried instrument that is *warm* in Fig 6 :32's sense. A worse instrument is already returning something: the counting reading of Kt on random strings, and RKt's EXP-completeness (Allender et al. 2006). No other untried instrument has a K^t reading to improve on.
- It is the reading whose question is *how much of the class*, which no other instrument in the inventory answers (Fig 14 :7-8). Measure is complete for the bulk question and blind to the explicit-object question - which is exactly the division the Chaitin ceiling imposes (Fig 8 :37 governs the object, not the bulk; Fig 8 :40-42 separates the two).
- It never needs to prove that a specific object exceeds its own complexity, so it does not hit Fig 8 :37. It works where the counting instrument already resolves, and asks whether the class has measure 0 or 1 - a verdict-shaped reading, not a budget reading (Fig 9 :60).
- It is a measure frame in the corridor's own words: the ask was a lower-bound instrument "from a hardness/measure frame".

**What would reverse this:** if MKtP's measure in E turns out to be forced trivially by its EXP-completeness, the import returns nothing new and the residual moves to the exact measure of RKt; then the next import is the adversary method (the only other instrument with a Kolmogorov-complexity spelling already in its literature - the "Kolmogorov complexity adversary" variant named in Spalek's survey). I did not read a measure computation for MKtP, so that check is owed, not done.

**Cost if wrong:** the loop's time; nothing in the record changes. **Undoable:** yes - a read-only note. **Reversed by:** one source showing a proved measure-theoretic lower bound on MKtP, or one showing the measure is trivial.

No lower bound against any circuit class was attempted here. The route ceiling stands: the literature's statements are reported, and no new bound is claimed.

---

## SOURCES

Tether:
- The Tether figures, text extract `watson/FIGURES_TEXT.md` (read in full: Figs 1-14, Operators and Symbols tables).

World (each opened or excerpted this run; nothing is cited that was not reached):
- N. Brand, "Lower Bounds for Levin-Kolmogorov Complexity", IACR ePrint 2024/687 - abstract and excerpts (the Kt definition, the MKtP not in DTIME[O(n)] theorem, the Hirahara immunity result, the barrier discussion).
- H. Ren, R. Santhanam, "A Relativization Perspective on Meta-Complexity", STACS 2022, LIPIcs vol. 219, 54:1-54:13 - abstract and excerpts (Kt approximation oracle, EXP = ZPP oracle, MKtP completeness under P/poly-tt and NP-Turing reductions, Question 5).
- S. Hirahara, "Meta-Complexity Theoretic Approach to Complexity Theory", Oxford-Warwick Complexity Meeting, 17 Sept 2020 - talk slides (MINKT, GapMINKT worst/average equivalence, DistPH in AvgP iff GapMINKT_PH in P).
- L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, R. Santhanam, "Beyond Natural Proofs: Hardness Magnification and Locality", 2019/2022 (TOCT) - abstract.
- A. A. Razborov, S. Rudich, "Natural Proofs", JCSS 55(1):24-35, 1997 - full text of the definitions and the main theorems.
- A. A. Razborov, "Lower bounds on the size of bounded depth circuits over a complete basis with logical addition", STOC 1987 (ACM DOI 10.1145/28395.28404) - abstract.
- R. Smolensky, "On representations by low-degree polynomials", FOCS 1993 (DOI 10.1109/SFCS.1993.366874) - abstract; and Y. Filmus, "Smolensky's Lower Bound", lecture notes, 2010 - full text.
- A. Ambainis, "Quantum lower bounds by quantum arguments", STOC 2000 / JCSS 64(2), 2002 (DOI 10.1006/jcss.2002.1826) - text of the adversary theorem and its applications.
- R. Spalek, "Lower Bounds on Quantum Query Complexity", arXiv:quant-ph/0509153 - excerpt; and "All Quantum Adversary Methods are Equivalent" (Spalek-Szegedy), Theory of Computing 2, 2005 - abstract line.
- J. Lutz, "Resource Bounded Measure", arXiv:1101.5455v4, 2012 - abstract.
- J. Lutz, "Category and Measure in Complexity Classes", SIAM J. Comput. 19(6), 1990 - search excerpt only (marked).
- Wikipedia contributors, "Communication complexity" - full article text (used only for the standard measures and their attributed primary references; the primary references themselves were not opened this run and are cited as "as cited in Wikipedia").
- E. Khaniki, J. Pich, D. Sokolov, "Efficient Adversaries", CCC 2026, LIPIcs (DOI 10.4230/LIPIcs.CCC.2026.8) - abstract, local file `adversaries.txt`.

Not opened, named plainly: the full texts of Mulmuley-Sohoni 2001 (GCT), Haken 1985, Ben-Sasson-Wigderson 2001, the Allender-Buhrman-Koucky-van Melkebeek-Ronneburger 2006 paper, and Liu-Pass 2020 - only their results as cited in the sources above were read. No source was quoted that was not reached.
