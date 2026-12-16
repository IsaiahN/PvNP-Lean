# LOOP: THE NO-CASE'S WITNESS STRUCTURE VS THE COMPRESSION INSTRUMENT

Read-only loop, one file written (this one). No record edits, no commits, no builds. This document makes **no P vs NP claim in either direction** and attempts **no lower bound against any circuit class**: every hardness statement below is either quoted from a source I read, derived from definitions, or marked owed. Every "cannot" is a figure line or a named reading. Per-object readings are kept apart and never averaged: the K^t measure (printing), the predictive complexity of a GapLearn hypothesis (predicting), the Yes-case (existential), the No-case (universal), and the compression bound (an upper bound) are read one at a time.

---

## QUESTION

Does the K^t compression bound (O2', Run 1470/1471) help the **No-case** of GapLearn at all, or only the **Yes-case**?

Context (established, not re-derived):
- **GapLearn** (HN26 Definition 1.2): Yes-cases - there exists a linear-time program `h` of length `s` with `Pr[h(x)=b] >= 1-eps`; No-cases - for **all** programs `h` of length at most `sigma*s`, `Pr[h(x)=b] <= 1/2 + gamma/2`. The No-case is a universal statement over short programs.
- **O2'** (`papers/loop_kt_compression.md`, Run 1470; checked `papers/loop_o2prime_check.md`, Run 1471): for strings of length `N` with `K` ones, at time bound `t`, `K^t(x) <= log2 C(N,K) + O(N^2 log N / t)` - an **upper bound** on K^t, a certificate of **LOW** complexity.

The question: **what witness does the No-case need, and can a compression instrument (which certifies LOW K^t) ever serve a case that needs the ABSENCE of short predictive structure?**

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity · symmetry · scale"; Fig 9 :27-28 "describe it before you go looking, or any frame you pick will seem to fit"):

**R = the direction of the inequality a witness must carry: what a compression bound certifies, versus what the No-case quantifier demands.**

- **Arity.** Five places, not two: the **measure** (K^t at a fixed t, which is about *printing* a string), the **predictive object** (a hypothesis `h` that *predicts* a label `b` from `x`), the **case** (Yes = existential over `h`, No = universal over `h`), the **distribution** (`E`, samplable with advice `ell`, never given as a string), and the **threshold** (`s`, `sigma*s`, `eps`, `gamma`). A statement about one is not a statement about the others (Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence.").

- **Symmetry.** **Asymmetric, and the asymmetry is the whole content.** K^t is a min over programs, so every statement about it is either an upper bound (exhibit a short program) or a lower bound (no short program) and the two run **opposite ways**: `K(x) <= K^t(x)`, `K^t` non-increasing in `t`. A compression is an upper bound; the No-case needs a lower bound. The Yes-case (`exists h`) is existential; the No-case (`forall h`) is universal. Both asymmetries point the same way: the compression instrument and the No-case sit on opposite sides of the inequality.

- **Scale.** The seat is the **witness** (what object discharges the case); the level is the **case** (Yes / No); the game is **one distribution `E`**; the lineage is the **instrument** (the subset-index block decoder vs a hardness lower bound).

**One line per domain (actors / currency / anchor):**

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| K^t compression (O2') | the string `x`, the block decoder `p` | bits `\|p\|` (an upper bound) | `OPT + overhead`, decodable in `t` |
| K^t hardness | the string `x`, **all** short programs | the **absence** of a short printer | no program `<= s` prints `x` in `t` |
| GapLearn Yes-case | one hypothesis `h`, the oracle `E` | agreement `>= 1-eps` | `exists h`, `\|h\| = s`, linear time |
| GapLearn No-case | **every** `h` of length `<= sigma*s`, `E` | agreement `<= 1/2 + gamma/2` | `forall h` - a universal absence |
| HN26's proof | `K(z)`, computational depth `cd^t`, the time-bounded universal distribution `Q^t` | description size of a seed/advice | the universal distribution dominates |

**Partition or union?** A **union** of overlapping conditions (Fig 9 :57 "a case in two conditions is not a harder case of either. It stops being a mixture and becomes a specific compound"): the *direction* of the bound, the *role* of the program (print vs predict), the *case* (existential vs universal), and the *threshold calibration* are read separately before anything is concluded.

**Order by dependency:** definitions → direction of the inequality → role of the program → the Yes-case → the No-case → the instrument. Upstream first.

---

## TETHER

Read from `watson/FIGURES_TEXT.md`, quoted verbatim, before the world was consulted.

### T1 - A filter may not hand a verdict

> Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

-> **Strain test.** O2' fixes *where* the gap becomes non-trivial (it yields a threshold `eps > Omega(sqrt(overhead/N))`). A threshold is a **filter** on the budget. The No-case is a **verdict** (all short `h` fail). The figure forbids exactly the move "the compression says the samples are below the threshold, therefore no short `h` predicts." Verdict: O2' may calibrate the No-case's budget and may never witness the No-case's verdict. Corroborated by T2.

### T2 - "It is not in here" cannot be proved from inside

> Fig 9 :17 "φ found: one composition that pays, proved inside"
> Fig 9 :18 "φ* out of reach: nothing inside can prove that"
> Fig 9 :19 "the witness is always imported"
> Fig 9 :20 "-> \"it is not in here\" cannot be proved from inside"

-> **Strain test.** The No-case *is* the sentence "it is not in here": no short `h` is in the hypothesis class that predicts. The figure line governs precisely that quantity - an absence - and it says the witness is **imported**, never produced from inside. A compression instrument is inside (it is a program, part of the frame). Verdict: the No-case's witness cannot be a compression; it must be imported. This is the decisive line.

### T3 - A search that finds nothing is not a proof of absence

> Fig 8 :39 "So a search that finds nothing is never a proof of absence."
> Fig 8 :40 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."

-> **Strain test.** A compressor that fails to compress `x` has run a search that found nothing. The No-case needs "no short `h` exists", which is an absence. The figure forbids reading the failure as the absence. Verdict: a compressor's *failure* is not the No-case witness; only a proved lower bound would be, and that is the other direction.

### T4 - A frame cannot certify its own limit

> Fig 8 :37 "A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."

-> **Strain test.** LOW K^t is certifiable (exhibit the program). HIGH K^t - the No-case's need - is a limit, and this line says the frame cannot certify it beyond a constant. Verdict: the compression instrument certifies the *certifiable* side; the No-case wants the *uncertifiable* side. Corroborated by the world (Chaitin, below).

### T5 - Two currencies, and they do not add

> Fig 12 :125 "A composition costs in two currencies, and they do not add."
> Fig 12 :126 "Bits price the description. Actions price finding out whether it holds."

-> **Strain test.** O2' prices the **description** (bits of a program). The No-case prices the **absence** of a description (a search over the hypothesis class that must fail for all `h`) - and finding that it holds costs actions over an unknown distribution `E`. The two are different currencies; a compression cannot pay the No-case's bill. Verdict: no addition, no transfer.

### T6 - Agreement between two projections is not a witness

> Fig 14 :160 "the readings never settle each other: agreement between two projections is one evidence pool, not a witness. (Fig 2 :40-41.) The ground is the only closer, and it is corrected against separately. The record keeps both readings, with the instrument named."

-> **Strain test.** Even if O2' and some other compression agreed that the samples are compressible, that agreement is one evidence pool, not a No-case witness. Verdict: the compression side cannot close the No-case no matter how many compressions agree.

### T7 - The drive seeks what is compressible, not what is incompressible

> Fig 5 :18 "seeks the gap that is large and compressible"
> Fig 1 :25 "coverage, and compression achieved"
> Fig 1 :27 "They are frame-internal. A frame cannot score itself with a quantity it also produces."

-> **Strain test.** Compression is a positive detector: it fires on structure present. The No-case is structure absent. The instrument that seeks "large and compressible" has no facing toward "large and incompressible". And compression is frame-internal, so it cannot score the frame's own limit. Verdict: the instrument is aimed at the Yes-side by construction.

### T8 - The closure does not move from inside

> Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

-> **Strain test.** A No-case witness is a statement about *all* short programs - the closure of the hypothesis class. Certifying that nothing in the closure predicts well is a claim about the closure's limit, and the figure says the bound moves only on contact with a differing closure. Verdict: the No-case witness is an import from a frame whose closure differs (a hardness/measure frame), not a composition inside the compression frame.

### Where the Tether is silent

No figure line names K^t, GapLearn, a predictor, an agnostic learner, or a time-bounded universal distribution. The figures govern the **shape** (direction of a bound, filter vs witness, absence cannot be certified from inside, two currencies) and the **route** (the witness is imported). Which particular theorem discharges the No-case is a gap for Isaiah; the world corroborates, never decides.

---

## WORLD

Secondary corroboration only. Five sources read this session (three web searches); local primary texts re-read where quoted.

### W1 - HN26: the No-case is universal, and the proof bounds K^t on the *other* side

Hirahara, S., Nanashima, M., "A Sharp Characterization of Pessiland", STOC 2026, ECCC TR26-052 rev.1. Local text `banks/tr26052_fetched/TR26-052_rev1_FETCHED_2026-12-11.txt`.

> Definition 1.2, lines 166-168: "(No Cases) For all programs h of length at most σ·s, Pr_{(x,b)~E}[h(x) = b] <= 1/2 + γ/2."

> Lines 677-685 (the completeness direction, which builds a small hypothesis): "the description size of r* is at most O(K(z)+log n), where K(z) denotes the Kolmogorov complexity of z." ... "we obtain a hypothesis h~ of description size at most O(|α| + K(r*)) <= O(m(s)·ℓ + K(z) + log n)."

Reads: the No-case is `forall h` - a universal absence. The K-based reasoning in the proof runs in the direction "a good short hypothesis exists ⇒ its description `K(z)` is small" - i.e. it uses **LOW** complexity where a short hypothesis is present. That is the Yes-direction, not the No-direction. The No-case's soundness direction is the converse ("tester accepts ⇒ a highly accurate `h` exists"), which is discharged by the structure of the reduction, not by compressing anything.

### W2 - The survey: random case high complexity, correlative case bounded K^t

Goldberg, H., Nanashima, M., Oliveira, I. C., "Learning, Compression, and Meta-Complexity", arXiv:2610.16535v1 (2026), §5.1.2, as recorded in `papers/loop_mktp_gaplearn_bridge.md`:

> "The key contribution of [78] consists in reducing correlative RRHS Refutation to Gap-MINKT. The intuition is that samples drawn according to the 'random' case are of high complexity with high probability, whereas the K^t complexity of samples from the 'correlative' case can be bounded."

Reads: HN's reduction splits the two sides exactly as the direction analysis predicts. The **random** (No-like) side is handled by **HIGH** complexity ("high complexity with high probability") - a lower-bound-shaped statement. The **correlative** (Yes-like) side is handled by **bounded K^t** - an upper bound. O2' is an upper bound, so it sharpens only the correlative/Yes side. It cannot touch the "high complexity" side.

### W3 - Chaitin: lower bounds on K are not certifiable

"Kolmogorov complexity", Wikipedia (citing Chaitin 1974), and "Revisiting Chaitin's Incompleteness Theorem", Notre Dame Journal of Formal Logic (Project Euclid):

> Wikipedia: "Due to Chaitin's incompleteness theorem (1974), the output of any program computing a lower bound of the Kolmogorov complexity cannot exceed some fixed limit."

> Project Euclid (Revisiting Chaitin's Incompleteness Theorem): "Chaitin's incompleteness theorem ... shows a previously undetected limitation of formal systems of arithmetic that involves statements expressing lower bounds on the Kolmogorov complexity."

Reads: this is the world's statement of Fig 8 :37. A compressor is a program; whatever lower bound it outputs is capped by a constant. So a compressor can never certify "`x` is incompressible" - exactly the No-case's need. Corroborates T3, T4.

### W4 - Hirahara: the hard direction for K^t is the lower bound / SoI

Hirahara, S., "Symmetry of Information from Meta-Complexity", CCC 2022 (as read in `loop_kt_compression.md` W2 / `loop_kt_hardness.md`):

> The state: "providing an exact characterization of SoI remains elusive." And the failure: "Ronneburger [66] proved that symmetry of information for Levin's Kt-complexity does not hold."

Reads: the lower-bound-shaped facts about K^t (SoI, hardness) are the ones that are conditional or fail; the upper-bound side (compression, coding) is what is available. Corroborates the asymmetry: O2' lives on the available side.

### W5 - "For all hypotheses" is a lower bound

Ebtekar, A., "Understanding Generalization Requires Universal Induction", arXiv:2609.34458 (2026):

> "we need to upper-bound L_Z - L_D for h*, or equivalently lower-bound L_Z, for all hypotheses."

Reads: a universal statement over hypotheses ("for all h") is, in the loss language, a **lower bound** on the best achievable loss. This is the general form of the No-case: `forall h`, agreement `<=` threshold means the best short hypothesis has loss **at least** a constant. A compression bound is the opposite inequality. Corroborates the direction analysis.

**Not found:** no source read turns a compression (upper bound on K^t) into a No-case witness (lower bound on predictive complexity), and no source read states a two-sided K^t bound. Three searches used; not found is not absent (Fig 8 :39-40).

---

## TRIANGULATE

**Figures' direction analysis (triangulated).** Several low-overlap figures agree on the shape:
- the compression is a **filter** on the budget, never a verdict (Fig 9 :60);
- the No-case is an **absence**, and an absence cannot be proved from inside - the witness is imported (Fig 9 :17-20);
- a search that finds nothing is not a proof of absence (Fig 8 :39-40);
- the frame cannot certify its own limit - high complexity beyond a constant (Fig 8 :37);
- compression is a positive, frame-internal detector (Fig 5 :18; Fig 1 :25-27);
- agreement among compressions is one evidence pool, not a witness (Fig 14 :160).

Triangulated: the compression instrument faces the Yes-case; the No-case faces away from it.

**World: corroborates.**

| figure claim | world source | match |
|---|---|---|
| No-case is `forall h`, an absence | W1 Def 1.2 | corroborates |
| the proof bounds K^t on the correlative side and uses high complexity on the random side | W2 survey; W1 | corroborates |
| high K is not certifiable | W3 Chaitin | corroborates |
| the lower-bound side of K^t is the hard/conditional one | W4 Hirahara | corroborates |
| `forall h` = a lower bound | W5 Ebtekar | corroborates |
| a compression bound as a No-case witness | none | **silent** |
| a two-sided K^t bound | none | **silent** |

**No conflict.** No source read contradicts the figures.

**Single-source.** The exact split of HN's proof into a high-complexity random side and a bounded-K^t correlative side rests on the survey's summary (W2) read against the primary definitions (W1); it is the survey's reading of the proof, corroborated by the definitional structure, not re-derived from the full proof text here.

---

## THE LEGO LIST

**HELD** = met as stated, with the source or derivation. **OWED** = the missing piece, named. **UNREACHABLE** = under a named reading, no route from inside. **GAP** = the evidence sits between two readings held apart.

### HELD

- **H1 - O2' is an upper bound on K^t.** `K^t(x) <= log2 C(N,K) + O(N^2 log N / t)` at fixed `t` (Run 1470; checked Run 1471). An upper bound = a certificate of LOW complexity = the existence of a short printing program.
- **H2 - The No-case is universal.** `forall h`, `|h| <= sigma*s`, agreement `<= 1/2 + gamma/2` (W1 Def 1.2). A universal absence over a program class.
- **H3 - A compression certifies only the existential side.** An upper bound on K^t exhibits a short program; it can never, by itself, establish "no short program". Derived from the definition of min and of upper/lower bound.
- **H4 - High K is not certifiable from inside.** Fig 8 :37; W3 (Chaitin). A compressor's lower-bound output is capped by a constant.
- **H5 - HN's proof bounds K^t on the correlative side and uses high complexity on the random side.** W2 survey, W1.
- **H6 - Printing vs predicting are different program roles.** `K^t`'s program prints `x`; the hypothesis `h` predicts `b` from `x`. Same syntactic type, different semantic role (Fig 12 :117 isomer; bridge G4 in `loop_mktp_gaplearn_bridge.md`).

### OWED (named, not proven in any source; no lower bound attempted)

- **W1 - A No-case witness.** A lower bound on the predictive complexity of `E`'s samples (equivalently a proof that every `h` of length `<= sigma*s` has agreement `<= 1/2 + gamma/2`). This is a hardness/absence certificate. Its natural shapes: a K^t lower bound on the samples, domination by the time-bounded universal distribution forcing high complexity, or a circuit lower bound on the labeling function. All are lower-bound-shaped; O2' supplies none.
- **W2 - A "compressible ⇒ Yes-case" bridge.** An implication from low K^t of `x` to the existence of a short linear-time predictor `h` of `b` from `x` at matched parameters. If this held, its contrapositive (`No-case ⇒ high K^t`) would be a *necessary condition* the No-case imposes - but still not the No-case witness, and still a lower bound O2' cannot supply. The bridge is the parameter matching B1/B5 of the MK^tP-GapLearn loop, unstated.
- **W3 - A two-sided K^t bound.** A matching lower bound to O2'. This would be a K^t lower bound - open (W4; `loop_kt_hardness.md` O2). Not attempted here.

### UNREACHABLE (named reading)

- **U1 - Deriving a No-case witness from a compression instrument inside the frame.** Under Fig 9 :17-20 ("it is not in here" cannot be proved from inside; the witness is imported), Fig 8 :39-40 (a search that finds nothing is not an absence), Fig 8 :37 (the frame cannot certify its own limit), Fig 6 :23 (the bound moves only on contact with a differing closure). The absence is the No-case's content, and it cannot be produced by an instrument aimed at presence.
- **U2 - A lower bound against any circuit class.** Route ceiling; never attempted. No source read here proves one for MK^tP or GapLearn, and this loop attempts none.

### GAP

- **G1 - Printing vs predicting.** O2' bounds K^t (printing `x`); the No-case quantifies over predictors `h` of `b`. The bond between the two program roles is not established (H6). A K^t bound is not yet a predictive bound.
- **G2 - Threshold vs verdict.** O2' yields the threshold `eps > Omega(sqrt(overhead/N))`. That calibrates the No-case's budget; it is a filter, not a witness (Fig 9 :60).
- **G3 - Literature status of a K^t lower bound for compressible strings.** Not found in the sources read (W1-W5); a search that found nothing (Fig 8 :39-40).

---

## VERDICT

**O2' serves the Yes-case only. It does not serve the No-case - not as a witness, not by contrapositive.**

**The direction analysis.**
- **Yes-case** (`exists h`, short, high agreement): an existential over short programs = a low-complexity certificate. O2' is an upper bound on K^t = a low-complexity certificate. Same direction. Where a short printer of `x` can be turned into a short predictor of `b` (the OWED bridge W2), O2' feeds the Yes-case directly.
- **No-case** (`forall h`, short, low agreement): a universal over short programs = **no** short program does well = an absence = a **lower** bound on the predictive complexity. O2' is an **upper** bound. Opposite direction. An upper bound can never imply a lower bound (H3).
- **Contrapositive?** If low K^t ⇒ Yes-case, then No-case ⇒ high K^t. This is a *necessary condition* on the No-case, derived from the Yes-direction implication. It does **not** hand the No-case a witness: it says the samples must be incompressible, which is exactly the lower bound O2' cannot give (H4: not certifiable from inside). So "both by contrapositive" is wrong - the contrapositive is a consequence of the Yes use and terminates in the No-case's *need* for a lower bound, not in its discharge.
- **Neither?** Not quite: O2' does touch the No-case twice, both without witnessing it - as a **threshold filter** (G2, Fig 9 :60) that fixes where the gap is non-trivial, and as the **premise** of the contrapositive above. A filter and a premise are not a verdict.

**Why the compression cannot witness the No-case.** The No-case's content is the *absence* of short predictive structure. A compression instrument detects *presence* of structure (Fig 5 :18; Fig 1 :25-27); its failure to compress is a search that found nothing, not an absence (Fig 8 :39-40); and the lower bound that would certify the absence is uncertifiable from inside any frame beyond a constant (Fig 8 :37; Chaitin). The witness for the No-case is therefore an **import** from a hardness/measure frame (Fig 6 :23; Fig 9 :17-20) - a lower bound on the predictive complexity of `E`'s samples, or an information-theoretic domination argument - never a compression. HN26's own proof follows this split: it bounds K^t on the correlative/Yes side and uses high complexity on the random/No side (W2).

**What the No-case actually needs (W1).** A hardness witness: a proof that every `h` of length `<= sigma*s` fails. Its currency is an absence, its anchor is a lower bound (on K^t, on predictive complexity, or a circuit lower bound on the labeling - each a separate object, none attempted here). A compression bound is the wrong sign of that witness.

**Cost if wrong:** if a compression could witness the No-case, the corridor would be discarding a cheap instrument for the expensive side of GapLearn, and O2' would be far more valuable than this loop says. **Undoable:** yes - this is a reading, not a record edit. **Reversed by** any one of:
- a source or proof turning a compression bound into a lower bound (a two-sided K^t estimate, or "failure to reach the O2' bound ⇒ incompressible") - which would contradict Chaitin's cap and must be read with care;
- a proved "compressible ⇒ No-case" implication (an anti-learning result: low K^t of the samples forces *no* short `h` to predict) - the opposite of W2;
- a reading of HN26's soundness direction showing the No-case is actually discharged there by an upper bound on K^t rather than by the measure/universal-distribution argument (W1, W2 re-read);
- a bridge W2 (`compressible ⇒ Yes-case`) proved at matched parameters, which would at least make the contrapositive a stated necessary condition rather than a gap.

None is in the sources. This loop makes no claim about P vs NP and attempts no lower bound against any circuit class. P vs NP: OPEN.

---

## SOURCES

Read this session:
- `watson/FIGURES_TEXT.md` - Figures 1, 5, 6, 8, 9, 12, 14. Primary.
- `PvNP-Lean/papers/loop_kt_compression.md` (Run 1470) - O2', H1-H7, W1-W5.
- `PvNP-Lean/papers/loop_o2prime_check.md` (Run 1471) - O2' checked: CONFIRMED with two small GAPs.
- `PvNP-Lean/papers/loop_kt_hardness.md` - K^t hardness: the lower-bound side is open; Liu-Pass equivalence; Kabanets-Kolokolova.
- `PvNP-Lean/papers/loop_mktp_gaplearn_bridge.md` - MK^tP vs GapLearn: two referents, one web; G4 (K^t vs predictive role); B1/B5.
- `PvNP-Lean/papers/hn26_convention_reading.md` - the GapLearn definition and oracle convention.
- `banks/tr26052_fetched/TR26-052_rev1_FETCHED_2026-12-11.txt` - HN26 local text: Definition 1.2 (lines 152-171), Definition 1.7 (CMMSA, lines 253-268), the proof's K-based completeness direction (lines 677-685).

World sources (secondary):
- Hirahara, S., Nanashima, M., "A Sharp Characterization of Pessiland", STOC 2026; ECCC TR26-052 rev.1 (W1).
- Goldberg, H., Nanashima, M., Oliveira, I. C., "Learning, Compression, and Meta-Complexity", arXiv:2610.16535v1 (2026), §5.1.2 (W2).
- "Kolmogorov complexity", Wikipedia, and "Revisiting Chaitin's Incompleteness Theorem", Notre Dame Journal of Formal Logic (Project Euclid) - Chaitin 1974 (W3).
- Hirahara, S., "Symmetry of Information from Meta-Complexity", CCC 2022 (LIPIcs 234) (W4).
- Ebtekar, A., "Understanding Generalization Requires Universal Induction", arXiv:2609.34458 (2026) (W5).

Named but NOT opened (cited only as a read source reports it):
- Ronneburger, D. - the failure of symmetry of information for Kt - quoted in W4.
- Limaye, Sreenivasaiah, Srinivasan, Tripathi, Venkitesh, arXiv:1809.04092 - cited inside the KT sources of `loop_kt_compression.md`.

Tether figures: `watson/FIGURES_TEXT.md` (Fig 1 :25-27; Fig 5 :18; Fig 6 :23; Fig 8 :37, :39-40; Fig 9 :17-22, :27-28, :57, :60; Fig 12 :125-126; Fig 14 :159-160).

Route ceiling stated: this loop attempted no lower bound against any circuit class. No P = NP or P != NP claim is made anywhere in this document. P vs NP: OPEN.
