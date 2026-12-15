# LOOP - ADAPTIVE REDUCTIONS PAST THE AGGM BARRIER

*Mode: grounded (Tether primary, world secondary). Lane: transfer only. Read-only
pass: no record edits, no commits, no builds, no lower bound attempted. One output
file, this one.*

---

## QUESTION

What is the AGGM barrier precisely, what class of reductions does it exclude, what
adaptive (and code-aware) reductions exist in meta-complexity, and could one
transfer hardness to MK^tP?

This is the OUTWARD move the audit of the MK^tP rooms asked for: import a
TECHNIQUE - an adaptive, code-aware reduction - from the frontier literature,
because the nonadaptive reductions are barred and the encoding must stay visible.
HN26 section 1.3 is the corridor's own pointer to the suggested class.

The five sub-questions, kept separate (Fig 6 :31 - run the two tracks, never read
one against the other):

1. What is the AGGM barrier precisely, and what class of reductions does it exclude?
2. What adaptive reductions exist in meta-complexity, and what do they prove?
3. What is "code-aware" (a reduction that uses the encoding), and which results use it?
4. Could an adaptive code-aware reduction transfer hardness to MK^tP - what would it prove?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

The residual `R` this loop is about, described first, frame second (Fig 8 :53):
**"the coAM cap on nonadaptive reductions to GapLearn / auxiliary-input inversion
does not cover adaptive or code-aware reductions."**

- **arity.** Binary at the top: the reduction `R` and the oracle `O` (the GapLearn
  approximator), plus the auxiliary parameter `z` (the instance index of the
  inverter). Each oracle query is one object slot; `R` may issue polynomially many.
  Indexed per slot, never aggregated (Fig 1 :19 - "The residual is indexed by object
  slot, not aggregated"; :22 - "Aggregating across slots is how a live signal
  disappears into an average").
- **symmetry.** ASYMMETRIC / ORDERED. An adaptive reduction is a *sequence*: later
  queries depend on earlier answers, so permuting the queries changes the object.
  This is the ordered-bond case, not the symmetric one (Fig 12 :72-74: under a
  symmetric bond k operands have k! spellings and one term; under an ordered bond
  different orders are different terms). The AGGM protocol enumerates the full query
  set up front, i.e. it reads the reduction as its query *set* - the order is exactly
  the coordinate it drops.
- **scale.** Two scales, not averaged: the instance/advice scale `(n, z)`, and the
  learner's parameter `ℓ` (leaf size of the monotone formulas). The factor `σ` is the
  ratio; the HN21 boosting blowup is cubic in hypothesis size and must be absorbed as
  `ℓ^{1-o(1)}`, never as `O(ℓ)`.
- **domains by actors.** The corridor (HN26); the barrier (AGGM06, ABX08); the
  nonadaptive worst-to-average-case line (FF93, BT06b); adaptive rounds (HMX10);
  boosting (Sch90, Fel10, KK09, FS12, HN21, GK23); PCP (MZ26, Hir22); non-black-box
  worst-to-average-case (Hirahara 2018; GSTS07).
- **currency.** Query rounds / adaptivity; advice size; approximation factor `σ`;
  the class coAM.
- **anchor.** The proved theorems (AGGM's coAM bound; HN26 Theorems 1.3, 1.5, 1.9,
  1.12), never the agreement of the frames (Fig 2 :31, :40).

---

## TETHER

Every line below is quoted verbatim from `watson/FIGURES_TEXT.md` (Fig N :line),
then strain-tested against this question.

### Fig 6 - Closure and Reachability (the import)

> Fig 6 :11 - "IMPORT"
> Fig 6 :12 - "source gate: provenance"
> Fig 6 :13 - "shadow test: explains a gap"
> Fig 6 :14 - "the only operator that moves the wall"

*Strain-test.* The import is the adaptive-reduction technique. Source gate: its
provenance is a live peer (learning theory via HN26 §1.3, and Hirahara's non-black-box
line). Shadow test: it explains an existing gap - every reduction in the corridor is
nonadaptive. The gate passes at the level of the *class*; it is not yet passed at the
level of a *term*, because no concrete adaptive reduction is held.

> Fig 6 :21 - "MINT composes inside the closure and can never add an atom."
> Fig 6 :22 - "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."

*Strain-test.* HELPS the import. An adaptive schedule is not a rearrangement of the
corridor's existing nonadaptive reductions; relative to the corridor's atom set it is
a new atom. So this is the import case, not a mint case. Note the second clause: the
atom is new to the frame, not to the world - importing adaptivity does not create a
new theorem in the world, it gives this frame access to an existing technique
(Fig 6 :25-26).

> Fig 6 :23 - "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
> Fig 6 :24 - "Import from a live peer is debited against that frame’s independence. A wrong atom costs more than starting from primitives."

*Strain-test.* Contact exists: HN26 §1.3 explicitly reaches into the boosting literature
(HN21, GK23). The debit is real: if the adaptive schedule does not actually break the
protocol's ability to enumerate queries, the import is a wrong atom and costs more than
starting from primitives. This is the priced risk, not a refutation.

> Fig 6 :27 - "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."
> Fig 6 :29 - "inward: is our representation adequate to hold it? The instrument extends access. Fails by refining forever on an axis that cannot carry it. Sharpen in our own terms."
> Fig 6 :30 - "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms."
> Fig 6 :31 - "Neither answer tells you much about the other. Run them as two tracks, and never read one against the other."

*Strain-test.* This loop is the OUTWARD track: does another frame (learning theory)
already hold the adaptive technique? Yes at class level. The description must travel in
effect terms - "a query schedule whose later queries depend on earlier answers" - not
in the corridor's private names. The inward track (is the corridor's representation
adequate to hold it) is a separate question and is not answered by this one.

> Fig 6 :32 - "An instrument is not built from a description. It is improved from a worse instrument already returning something."

*STRAIN - the sharpest one.* The adaptive reduction does not yet exist as an instrument
returning something. What exists is a boosting algorithm (a learning instrument) and a
*suggestion* that it could become an oracle-adaptive reduction. The proto-instrument is
in a different closure. Either the boosting loop is a worse instrument already returning
something that can be extended across the boundary, or there is no edge to extend from.
This is undecided by what I read, and it is why the verdict is OWED rather than HELD.

> Fig 6 :41 - "AMENDMENT · the wall moves outward on import. It also moves inward, and this figure is silent on that."
> Fig 6 :42 - "What is recorded only grows. What is reachable is derived, and it can fall."
> Fig 6 :43 - "So the closure and the reach are two quantities: one monotone, one not."

*Strain-test.* The record grows when the adaptive technique is imported; the reach for a
specific factor can still fall if the schedule re-triggers the barrier. Both must be
tracked - a failed adaptive attempt is still an addition to the record.

> Fig 6 :49 - "more search at the same reach: is it in here and unfound? The closure does not change."
> Fig 6 :51 - "Figure 8 separates underivable-in-principle from unreachable-at-this-budget."
> Fig 6 :52 - "importing against a budget limit adds an atom that was not needed"

*Strain-test.* Caution: if the adaptive technique is imported only because search inside
the nonadaptive closure is expensive, that is a budget remedy and the atom is wasted.
The import is justified only if the nonadaptive form is *barred*, not merely *hard* -
which is what Theorem 1.12 says.

### Fig 8 - The Union Surplus (where imports live)

> Fig 8 :19 - "closures differ, so a surplus exists"
> Fig 8 :20 - "but no residual is described"
> Fig 8 :21 - "nothing was aimed; the union is mute"

*Strain-test.* The surplus between the corridor's closure and learning theory's closure
exists. Unlike the mute case, the residual here IS described (the factor gap and the
coAM cap), so the union is aimable. This is the figure's good case, provided the
description is in effect terms.

> Fig 8 :30 - "underivable, and searchable"
> Fig 8 :32 - "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."
> Fig 8 :39 - "So a search that finds nothing is never a proof of absence."

*Strain-test.* The adaptive reduction is underivable from inside the corridor's nonadaptive atoms, and searchable from contact. The absence of a concrete one in the literature read so far is not a proof that none exists (Fig 8 :39; Fig 9 :44).

> Fig 8 :40 - "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."
> Fig 8 :41 - "Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

*Strain-test.* The AGGM barrier is not a proof that the adaptive route is far away; it is a statement about a *class* of reductions. The instruction it issues for the adaptive route is "go outside the nonadaptive class", which is exactly the import.

> Fig 8 :45 - "Two frames together reach what neither reaches alone."
> Fig 8 :46 - "Composition crosses the boundary between them, and that surplus is where imports live."
> Fig 8 :50 - "But shared atoms are not the signature. Two frames can hold the same atom by convergence, reaching it separately, which is corroboration at maximum independence."
> Fig 8 :51 - "Convergent derivation and adopted import look identical in the contents. Only the record of where each came from separates them, and the surplus lives only where the closures differ."

*Strain-test.* The boosting technique and the corridor's nonadaptive reductions are low-overlap - they do not draw on the same evidence - so this is an import with a real surplus, not a convergence. The record must keep the provenance: the adaptive schedule came from boosting, not from the corridor's own PCP chain.

> Fig 8 :53 - "Residual first, frame second."
> Fig 8 :54 - "The atom cannot be derived from inside A. But the union is searchable from contact, so underivable is not unknowable."

*Strain-test.* Matches the method: describe the residual (the coAM cap's uncovered class), then find the frame that predicts its shape (learning theory's adaptive reductions). The description is what makes the union searchable.

> Fig 8 :56 - "How to read the claims here. Rules 1 to 3 are proved theorems. The triangulation claim fits four cases already known and has not been tested forward: Wiles and Frey, Montgomery and Dyson, Bekenstein and holography, the relativization barriers in complexity theory."

*STRAIN - a naming conflict.* The figure lists "the relativization barriers" as a fitted case. The AGGM barrier is NOT the relativization barrier: Wee's oracle is the relativization object (HN26 :389-394), while AGGM is a black-box-reduction/coAM barrier (HN26 :395-399). Reading "AGGM" as "the relativization barrier" would average two different objects. Per-object reading: keep them separate.

### Fig 9 - Leave, Arrive, Search

> Fig 9 :16 - "the edge can only be named from beyond it"
> Fig 9 :19 - "the witness is always imported"
> Fig 9 :20 - "→ \"it is not in here\" cannot be proved from inside"

*Strain-test.* The adaptive witness, if it exists, can only come from beyond the nonadaptive closure. The corridor cannot prove from inside that adaptivity does not help - which is why the barrier's scope, not the corridor's search, decides.

> Fig 9 :21 - "R, described"
> Fig 9 :22 - "arity · symmetry · scale"

*Strain-test.* This is the census form used above. The symmetry slot is the load-bearing one: ordered schedule, not a query set.

> Fig 9 :26 - "R’s own predicates name the habitat that holds φ*"
> Fig 9 :27 - "describe it before you go looking, or"
> Fig 9 :28 - "any frame you pick will seem to fit"
> Fig 9 :29 - "matching is a one-pass check, not a search"
> Fig 9 :30 - "your words are borrowed too, so describe the effect"
> Fig 9 :31 - "rather than the cause"
> Fig 9 :32 - "→ you get a kind of thing, never the answer itself"

*Strain-test.* The residual's own predicates - adaptivity, code-awareness, factor `ℓ^{1-o(1)}` - name the habitat (reductions to GapLearn). The match must be one-pass against a description fixed *before* looking, or any paper will seem to fit. What arrives is a kind of reduction, never the reduction itself.

> Fig 9 :39 - "cheap because the new atom shrank the space"
> Fig 9 :40 - "a wrong cut removes the answer and speeds up"
> Fig 9 :41 - "so keep every cut ranked and reversible"

*Strain-test.* The cuts here (adaptive vs nonadaptive; black-box vs code-aware; O(1) rounds vs poly rounds) must stay ranked and reversible, because a wrong cut removes the answer and makes the search look cheaper.

> Fig 9 :43 - "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive."
> Fig 9 :44 - "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
> Fig 9 :60 - "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

*Strain-test.* The AGGM theorem is a filter on the budget (it prices the nonadaptive class); it is not a verdict on adaptive reductions. HN26 §1.3's suggestion is likewise a filter - a belief direction - not a verdict.

### Fig 4 - The Membrane

> Fig 4 :21 - "The membrane is the boundary between the sizes, and the rule about what may cross it. Not a wall: a filter with a direction."
> Fig 4 :22 - "Only methods cross up. Only head starts come down."
> Fig 4 :23 - "upward: a method that can be reapplied. Never the recording of a particular success."
> Fig 4 :24 - "downward: something that makes the next search cheaper. Never a replay of what worked once."

*Strain-test.* An adaptive reduction is a method (reapplicable), so it is the right kind of object to carry up. What must not cross is a recording of one paper's success; the import is the technique class, not HN26's particular PCP chain.

> Fig 4 :27 - "The transform between scales loses information, and that is the point."
> Fig 4 :30 - "So take the round trip and measure the gap."
> Fig 4 :31 - "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

*Strain-test.* Importing "adaptive reduction" as a coarse description and bringing it back down into the corridor's terms will not match what was sent. The gap is the measurement, and it must be reported, not averaged away.

### Fig 14 - The Six Readings

> Fig 14 :145 - "Partial complementarity theorems, in any domain's own language: named setups proven unable to hold the two readings at once. The complete statement is what is open; a collapse would be a composition holding both readings in one pass, and a completion its proven non-existence."
> Fig 14 :147 - "The reading-composition is legal and unbounded, and its cost is the open question."
> Fig 14 :152 - "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"
> Fig 14 :163 - "the anti-argument clause: you cannot argue with the image on the surface - corrections are re-coordinations, never counter-projections."
> Fig 14 :164 - "And the barrier is a coordinate mismatch: the universal reader's design excludes the target's coordinates (its pretext, its subtext), not merely its information."

*Strain-test.* This is the strongest corroboration in the figures. AGGM excludes a reduction class by *coordinate* - it fixes the query set up front (nonadaptive) and treats the oracle as a black box. Adaptivity and code-awareness are changes of coordinate, not additions of information. The barrier is a partial complementarity theorem: it excludes the nonadaptive black-box reading, not the adaptive reading.

> Fig 14 :216 - "DOMAIN-AGNOSTIC: the cast changes, the rules do not; no domain term appears in this figure."
> Fig 14 :217 - "SELF-CONSISTENT: every rule is governed by a figure line (the ledger above), and a strain sends the provision to re-census. BARRIER THEOREM: the no-translation theorems are its partial instances, and the reading-composition is named cost-open rather than assumed."

*Strain-test.* AGGM is a partial instance of the barrier pattern, and the composition cost of adaptive + code-aware is named cost-open rather than assumed closed. No claim that the composition exists, and none that it does not.

### Fig 5 - The Mint Pipeline (guards)

> Fig 5 :19 - "the three guards, all of which must pass"
> Fig 5 :33 - "The three guards are a product, not a checklist."
> Fig 5 :42 - "The acceptance test is a bargain, not a threshold."
> Fig 5 :43 - "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before."

*Strain-test.* The adaptive reduction as a candidate term: support (the boosting literature is real), reach (it composes from what the corridor has - reductions to GapLearn), novelty (not in the atom set). The bargain: stating the adaptive schedule plus what remains unexplained must cost less than the nonadaptive barrier leaves unexplained. That arithmetic is not done in anything I read; it is OWED.

---

## WORLD

Secondary, at most five searches, each source opened. I read:

**W1. S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026,
ECCC TR26-052 rev.1.** Read: §1.3 (lines 384-414), §2 (415-459), §2.1 (460-527),
lines 170-199 and 720-758 of the local fetched text.

> §1.3, on AGGM: "The second barrier is the nonadaptive (black-box) reduction barrier of Akavia, Goldreich, Goldwasser, and Moshkovitz [AGGM06]. They showed that any problem reducible to the task of inverting one-way functions via randomized nonadaptive reductions is in coAM, and in particular, no NP-complete problems can be reducible to the task of inverting one-way functions unless NP ⊆ coAM."

> Theorem 1.12 (rev.1): "Let γ, C, ℓ, and ε be as in Theorem 1.5. Suppose there is a randomized polynomial-time parametric-honest nonadaptive reduction from a paddable language L to Gap^{ε,γ}_{σ}Learn[ℓ] for σ(ℓ) := C·ℓ. Then L ∈ coAM."

> §1.3, after Theorem 1.12: "Almost all NP-hardness reductions in the literature of meta-complexity are parametric-honest and nonadaptive (see, e.g., [Hir23; Ila23] and references therein), and thus the barrier seems formidable. However, in the computational learning theory literature, adaptive reductions have been successfully employed in the context of boosting algorithms (e.g., [Sch90; Fel10; KK09; FS12]), and such techniques have been utilized in the literature of meta-complexity [HN21; GK23]. This suggests that adaptive reductions could offer a viable path toward overcoming this barrier."

> Line 179: "Since this NP-hardness is proved by nonadaptive reductions, we obtain some polynomial-time samplable distribution D (naturally induced by the reduction) with respect to which the average-case analogue of Gap^{ε,γ}_{σ}Learn[ℓ] is DistNP-complete."

> Lines 730-735: "It is known that any promise problem Π that can be reduced to inverting an auxiliary-input function via a fixed-auxiliary-input nonadaptive black-box reduction is contained in coAM [AGGM06; ABX08]. Our reduction above is nonadaptive but not black-box, since it embeds the description of the inverter for the auxiliary-input function into the learning algorithm. Nevertheless, it uses the inverter in an almost black-box manner, with the only non-black-box aspect being the bound on the description size. For this description-restricted setting, we adapt the technique of [AGGM06] to obtain the coAM upper bound."

> §2.1, the PCP-based step: "To obtain the sharp reduction, we use the near-optimal k-CSP hardness theorem of Minzer and Zheng [MZ26], together with a structural property of their final PCP. ... We use this form to compile each constraint into a monotone formula with at most (m+1)R leaves."

This is the corridor's own text, so it is both the pointer and the source of the barrier statement. Note: it is a *world* source in this loop (a paper), but it is also the parent frame - kept as W1, not as a figure.

**W2. S. Hirahara, "Non-black-box Worst-case to Average-case Reductions within NP,"
FOCS 2018, ECCC TR18-138.** Read: the ECCC report page abstract only (the PDF
could not be text-extracted in this session, so I do not quote its body).

> Abstract: "There are significant obstacles to establishing an equivalence between the worst-case and average-case hardness of NP: Several results suggest that black-box worst-case to average-case reductions are not likely to be used for reducing any worst-case problem outside coNP to a distributional NP problem. This paper overcomes the barrier. We present the first non-black-box worst-case to average-case reduction from a problem conjectured to be outside coNP to a distributional NP problem."

Read: the abstract's framing - a *non-black-box* reduction is what overcomes the black-box barrier. I did not read its mechanism, so I cite no mechanism.

**W3. T. Holenstein, R. Künzler, "A New View on Worst-Case to Average-Case
Reductions for NP Problems," arXiv:1312.2490v2 (2014).** Read: Introduction, §1.1,
§1.2 (HTML text). It *reports* earlier results; I attribute them to it as a report.

> On nonadaptivity: "We say a reduction is non-adaptive if the algorithm R fixes all its queries to O in the beginning."
> Main result of [BT06b] (informal): "If there exists a non-adaptive worst-case to average-case reduction from an NP-complete problem to a problem in distNP, then NP ⊆ coNP/poly."
> "It is an important open question if the same or a similar result can be proved for adaptive reductions."
> On adaptivity and cryptography: "Haitner et al. [HMX10] show that if constant-round statistically hiding commitment can be based on an NP-complete problem via O(1)-adaptive reductions (i.e. the reduction makes a constant number of query rounds), then coNP ⊆ AM, and the polynomial hierarchy collapses to the second level."
> On code access: "Unlike in [FF93], [BT06b], where the reductions under consideration get black-box access to the average-case oracle, the reduction given by [GSTS07] is not black-box, i.e. it requires access to the code of an efficient average-case algorithm. Such reductions (even non-adaptive ones) are not ruled out by the results of [FF93], [BT06b]."
> On adaptive lattice reductions: "We note that several of these reductions (such as the ones of [Ajt96], [Mic04], [MR07]) are adaptive."

**Named and NOT opened (no citation of their content beyond what a read source
reports):** Bogdanov–Trevisan SICOMP 2005 (the PDF was not text-extractable; its
result is quoted only through W3's report), AGGM06, ABX08, FF93, HMX10, GSTS07,
HN21, GK23, MZ26, Wee06, HLR23. I do not attribute anything to them beyond the
sentences W1/W3 contain.

### What the world says, sub-question by sub-question

**(1) AGGM precisely.** A barrier for *randomized nonadaptive black-box* reductions
to the task of inverting one-way functions (and, in the fixed-auxiliary-input form,
for any promise problem so reducible): such a reduction places the problem in coAM.
It excludes, exactly, the nonadaptive black-box class - not adaptive reductions, and
not reductions that use the code of the oracle. HN26's Theorem 1.12 is the same
barrier in GapLearn form, with parametric honesty as the second pinned condition.
HN26's own reduction is nonadaptive but *not* black-box, and still re-enters the
barrier after the AGGM technique is adapted to a "description-restricted" setting
(W1 :731-735): non-black-box alone does not evade it.

**(2) Adaptive reductions in meta-complexity.** HN26 §1.3 names the boosting-based
adaptive reductions as the viable path (HN21, GK23) and says the corridor's own are
all nonadaptive. HMX10 gives a barrier for *constant-round* adaptive reductions to
inverting OWFs (coNP ⊆ AM, reported in W3). The adaptive reductions that positively
exist are in learning theory / lattice worst-to-average-case (Ajtai, Micciancio,
Micciancio-Regev - adaptive, reported in W3), not, in what I read, as meta-complexity
gap reductions. What they prove is a hardness transfer under an adaptive schedule;
none is read here as closing the `ℓ/polylog ℓ` vs `O(ℓ)` gap.

**(3) Code-aware.** In the sources read, the notion appears as **non-black-box**: a
reduction that gets access to the *code* of the average-case algorithm/inverter, not
just oracle access to it (W2 abstract; W3's report of GSTS07: "it requires access to
the code of an efficient average-case algorithm"). Results using it: Hirahara's
non-black-box worst-case-to-average-case reduction (W2, mechanism not read here), and
GSTS07's reduction (reported in W3). HN26's PCP-to-monotone compilation is
encoding-aware in the same sense - it uses the star-projection structure of the final
PCP to compile constraints into formulas (W1 §2.1), and Hirahara's GapDMMSA→GapLearn
reduction is described as a secret-sharing/advice-complexity step (W1 §2). The exact
label "code-aware" is not a term of art in what I read; "non-black-box" is.

**(4) What it would prove.** A reduction from an NP-hard (or MK^tP-hard) problem to
GapLearn at the improved factor, under a load-bearing adaptive schedule, would prove
that the factor `O(ℓ)` of HN26 Theorem 1.5 can be improved past the coAM cap; combined
with HN26 Corollary 1.4 it would place GapLearn's average-case hardness in the DistNP
web, and through HN26's GapLearn→auxiliary-input inversion reduction it would give a
one-way function from that hardness. It would **not** prove a circuit lower bound, and
it would **not** settle P vs NP. For MK^tP specifically, it would transfer hardness only if MK^tP hardness is first connected to GapLearn hardness - a bridge that is not in what I read (see GAP G1).

**(5) Smallest live piece.** See the LEGO LIST: the ADAPTIVE-HONESTY DEFINITION
(O2), because HN26 define parametric honesty only inside the nonadaptive class, so
the evasion clause of any adaptive reduction cannot even be stated until it is
defined. It is a restatement, zero compute, and it precedes the schedule.

---

## TRIANGULATE

**Figures' verdict (first).** The Tether's shape is: an OUTWARD import is the right
operator (Fig 6 :14, :30); the residual is describable and the union is aimable
(Fig 8 :19-21, :53-54); a barrier is a coordinate mismatch (Fig 14 :163-164), so a
barrier that fixes the query set and the black-box access does not by itself exclude a
schedule that varies the order and reads the code; but the instrument must be improved
from one already returning something (Fig 6 :32), and no adaptive reduction is yet an
instrument returning something in the corridor. The figures also warn that a search
finding nothing proves nothing (Fig 9 :44) and that imports against a budget limit are
wasted (Fig 6 :52).

**Corroborates.**
- *Barrier = coordinate mismatch* (Fig 14 :163-164): W1 :395-399 states AGGM for
  nonadaptive black-box reductions; W1 :730-735 shows the interior fixes the full query
  set up front, and that changing only the black-box aspect still re-enters coAM via a
  description-restricted protocol. The coordinates AGGM drops are exactly the order of
  queries and the code of the oracle. This is a real corroboration, not an average.
- *Import moves the wall* (Fig 6 :14): W1 :410-414 says adaptive reductions "could
  offer a viable path toward overcoming this barrier" and points to real boosting
  techniques. The class exists; the corridor's pointer is live.
- *Only methods cross up* (Fig 4 :23): W1 :410-414 names methods (boosting algorithms),
  not recordings.
- *Union mute until R is described* (Fig 8 :20-21): the residual here is described in
  effect terms ("later queries depend on earlier answers"), so the union is not mute.

**Silent.** No figure names GapCMMSA, GapLearn, coAM, AGGM, PCP, adaptivity, MK^tP, or
parametric honesty. The Tether decides the shape of the move, never the mathematics.
W1 is silent on whether a concrete adaptive reduction exists; W2 is silent in the part
I read on adaptivity; W3 is silent on meta-complexity's specific gap.

**Conflicts / strain (a conflict re-censuses).**
1. *Fig 6 :32 vs the absence of a concrete adaptive reduction.* The figure says the
   instrument is improved from a worse one already returning something. The only
   returning instrument is a boosting learner; the reduction does not exist. Re-census:
   the figure does not require the *same* instrument, only contact with a frame whose
   closure differs (Fig 6 :23). The boosting learner is in a different closure and is
   returning something there. Whether it is the same instrument at a worse resolution
   is OWED, not decided.
2. *Fig 8 :56's "relativization barriers" vs the AGGM barrier.* The figure lists one
   fitted case; the corridor sometimes says "AGGM barrier" where the relativization
   barrier is meant. Re-census: they are distinct objects (W1 :389-394 for Wee's
   relativization; :395-399 for AGGM). Keep per-object readings; do not average.
3. *W1 :731-735 vs the simple story "non-black-box evades AGGM".* HN26's own reduction
   is non-black-box and still fits a coAM argument. Re-census: the evading coordinate
   is the *adaptive schedule*, not code-access per se - unless the code-access makes the
   description unbounded, which the description-restricted argument would not cover.
   That boundary is not read here; it is OWED.
4. *W3's report of HMX10 vs the hoped-for adaptive escape.* Constant-round adaptive
   reductions are also barred (coNP ⊆ AM). Re-census: adaptivity is not a single
   object - O(1) rounds, poly rounds, and fully adaptive schedules are different
   coordinates. The surviving one is poly-round / fully adaptive, not "adaptive"
   generically.

No surviving conflict with the figures' *shape*. The world corroborates the shape and
leaves the mathematics open.

---

## THE LEGO LIST

Smallest pieces, each separately tagged. No averaging.

### HELD
- **H1.** AGGM (with ABX08): a fixed-auxiliary-input nonadaptive black-box reduction to inverting an auxiliary-input function puts the problem in coAM (W1 :395-399, :730-731).
- **H2.** HN26 Theorem 1.12: a parametric-honest nonadaptive reduction from a paddable `L` to GapLearn at `σ = C·ℓ` gives `L ∈ coAM` (W1 :403-406).
- **H3.** HN26's own reductions are nonadaptive (W1 :179); their GapLearn→inversion reduction is nonadaptive but not black-box, and still coAM-capped after adapting AGGM to the description-restricted setting (W1 :731-735).
- **H4.** HN26 §1.3 explicitly suggests adaptive reductions as a viable path, citing boosting (W1 :410-414).
- **H5.** BT06 (as reported): nonadaptive w2a reductions from an NP-complete problem to distNP imply `NP ⊆ coNP/poly` (W3). The adaptive analogue is an important open question (W3).
- **H6.** HMX10 (as reported): O(1)-round adaptive reductions to inverting OWFs imply `coNP ⊆ AM` (W3).
- **H7.** Non-black-box reductions that access the code of the average-case algorithm are not ruled out by FF93/BT06b (W3, reporting GSTS07).
- **H8.** HN26's NP-hardness is PCP-based: MZ26's star-projection PCP compiled to monotone formulas (W1 §2.1), then Hirahara's GapDMMSA→GapLearn reduction (W1 :447-452).

### OWED (mint named)
- **O1.** One concrete adaptive reduction from an NP-hard (or MK^tP-hard) problem to GapLearn at `σ = ℓ/polylog ℓ` (or `ℓ^{1-o(1)}`), with a query schedule whose later queries depend on earlier answers, evading the coAM bound.
- **O2.** The ADAPTIVE-HONESTY DEFINITION: parametric honesty is defined only for nonadaptive reductions (W1 :407-408, :2842-2860). A restatement, zero compute. **This is the smallest live piece.**
- **O3.** The blowup absorption: HN21's cubic hypothesis-size blowup must be absorbed into the `ℓ` parameter, yielding `ℓ^{1-o(1)}`, never `O(ℓ)`.
- **O4.** Whether code-awareness without adaptivity re-triggers the description-restricted coAM argument (W1 :731-735), or whether only an unbounded/adaptive description escapes it.
- **O5.** The MK^tP-to-GapLearn bridge: a reduction (or the statement that none is known) connecting the corridor's target to HN26's GapLearn. Not in what I read.

### UNREACHABLE (reading named)
- **U1.** A lower bound against any circuit class - route ceiling, never attempted. The literature read here has none for MK^tP's worst case, and this loop attempts none.
- **U2.** Proving the adaptive reduction *impossible* from the AGGM theorem: AGGM ranges over nonadaptive black-box reductions (W1 :395-399). It is silent on adaptive ones (Fig 8 :40-41; Fig 9 :44).
- **U3.** A relativizing proof of the factor improvement: Wee's oracle has Pessiland, so non-relativizing proofs are necessary to rule it out (W1 :389-394); whether a relativizing barrier exists for *improving Theorem 1.5* is left open by HN26.
- **U4.** Settling whether an adaptive code-aware reduction exists from one oracle - the oracle question and the unrelativized question are separate (Fig 6 :31).

### GAP
- **G1.** No figure or source read connects MK^tP to GapLearn. The transfer to MK^tP is this loop's target, not a quoted claim.
- **G2.** HN26 name adaptive reductions but construct none; the boosting analogy is a suggestion (W1 :410-414).
- **G3.** "Code-aware" is not a standard label in what I read; the read notions are "non-black-box" (W2) and "access to the code" (W3). A definition is owed before the label is used as an atom.
- **G4.** The adaptive schedule's parameter regime (`ℓ` sufficiently large constant vs `ω(1)`) is not pinned in what I read.

---

## VERDICT

**OWED.** The import is live and correctly aimed: the AGGM barrier is precisely a
nonadaptive black-box barrier, the corridor's own reductions are all nonadaptive,
and HN26 themselves name adaptive reductions as the viable path. The figures fit the
move (import, outward, coordinate mismatch). But no concrete adaptive code-aware
reduction is held in what I read: the source gives a class and a suggestion, not a
term. The smallest live piece is **O2, the adaptive-honesty definition** - without it
the evasion clause cannot be stated, and it is a restatement costing zero compute.
The next piece is **O1**, one concrete schedule with a load-bearing adaptivity at
`σ = ℓ/polylog ℓ`.

**What a closing would prove.** An adaptive reduction transferring hardness to MK^tP
would show MK^tP hardness is not excluded by the nonadaptive barrier; with the
average-case web it can give a one-way function, but it gives no circuit lower bound
and settles nothing about P vs NP. **No P = NP or P ≠ NP claim is made anywhere in
this document. P vs NP: OPEN.**

**Reversal conditions.**
- **To HELD:** a concrete adaptive reduction is exhibited that evades Theorem 1.12 (or its proven adaptive analogue) and closes `ℓ/polylog ℓ` vs `O(ℓ)`.
- **To UNREACHABLE (reading named):** the AGGM/HMX10 technique is extended to poly-round fully adaptive reductions at GapLearn (HMX10 is reported only for O(1) rounds), or adaptive-honesty is shown to imply the same coAM bound - in which case the witness must come from a different coordinate (code-awareness at unbounded description, or a different target class).
- **To GAP (route stays open, unproven):** no bridge from MK^tP to GapLearn is found - the route is then not refuted, only unconnected.
- **To a strain re-census:** if "AGGM barrier" and "relativization barrier" continue to be used interchangeably in the corridor, the per-object reading above is the correction.

---

## SOURCES

Read in this loop:
- `watson/FIGURES_TEXT.md` - Figures 1, 2, 4, 5, 6, 8, 9, 12 (leg), 14, Symbols table. Primary.
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026, ECCC TR26-052 rev.1 - local fetched text (`banks/tr26052_fetched/`): lines 170-199, 384-414, 415-459, 460-527, 720-758, 2842-2860.
- S. Hirahara, "Non-black-box Worst-case to Average-case Reductions within NP," FOCS 2018, ECCC TR18-138 - the ECCC report page, abstract only.
- T. Holenstein, R. Künzler, "A New View on Worst-Case to Average-Case Reductions for NP Problems," arXiv:1312.2490v2 - Introduction, §1.1, §1.2 (HTML).

Named but NOT opened (content cited only as a read source reports it):
- A. Bogdanov, L. Trevisan, "On Worst-Case to Average-Case Reductions for NP Problems," SICOMP 2005 - PDF not text-extractable in this session.
- A. Akavia, O. Goldreich, S. Goldwasser, D. Moshkovitz (AGGM06); ABX08; Feigenbaum-Fortnow (FF93); Haitner-Mahmoody-Xiao (HMX10); Gutfreund-Ta-Shma-Sherstov (GSTS07); Hirahara-Nanashima (HN21); Goldberg-Kabanets (GK23); Minzer-Zheng (MZ26); Wee (Wee06); Hirahara-Lu-Ren (HLR23).

Route ceiling stated: this loop attempted no lower bound against any circuit class.
