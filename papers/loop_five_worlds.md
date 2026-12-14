# WATSON loop - Impagliazzo's Five Worlds, and what each implies

Read-only loop. Grade: read-grade. No builds, no record edits, no commits.
Sources: the Tether figures (`watson/FIGURES_TEXT.md`, read in full) and the
worlds record (`PvNP-Lean/papers/worlds/`), searched against the published
literature below. No claim about P vs NP appears in this note; where the map
touches that boundary it is reported as the map's definition, never asserted.

---

## QUESTION

Stated in effect terms. Impagliazzo (1995) proposed five "worlds" as a case
analysis of what could be true of worst-case and average-case hardness and of
cryptography: **Algorithmica, Heuristica, Pessiland, Minicrypt, Cryptomania**.
The question this loop runs:

- Which implications among the five are actually **proven**?
- Which pairs are **separated by oracles** (i.e., there is a relativized world
  in which one holds and another does not), and what does a separation prove?
- Where does a **one-way function (OWF)** sit in the ordering?

The residual `R` is the gap between *what the world is* and *what we can
prove about it*. It is not a gap inside any one world; it is the gap over the
map.

---

## DOMAIN CENSUS

**R's arity.** `R` is indexed by slot, not aggregated (Fig 1 :19, :33). The
slots here are the five worlds plus the boundary questions that cut between
them (average-case easy / hard; OWF / no OWF; PKC / no PKC). So `R` is
multi-slotted: one residual per boundary, each read against the same ground
(the actual complexity facts), none averaged into a single "which world" number.

**R's symmetry.** The tower is **ordered and asymmetric**, not symmetric.
Implication is directed: Cryptomania is the strongest assumption, Algorithmica
the weakest. The bond that joins two worlds is a `→` (sequence), not a `+`
(conjunction), so swapping the operands changes the term (Fig 12 :70-74). This
matters: "Minicrypt implies Pessiland-hardness" is a different claim from
"Pessiland-hardness implies Minicrypt", and only the first is proven.

**R's scale.** Two scales are in play and must not be blended. The worlds are
quantifiers over *unenumerated populations* - all problems, all samplable
distributions, all adversaries, all widths - i.e. class-scale. Any finite
record (including the local band record at n ≤ 25) is one-scale. A finite-band
measurement cannot decide an all-N question; that is the frame-ground
mismatch, and it is why every world-row is band-scoped.

**Domains, by actors / currency / anchor.**

| | this question |
|---|---|
| **actors** | the five worlds read as frames; the oracle as an external source with a *different closure*; the actual world as ground |
| **currency** | two, and they do not add (Fig 12 :125-129): *bits* (what a proof or description costs) and *actions* (what it costs to find out whether a claim holds). A world's definition is paid in bits; an oracle separation is paid in actions |
| **anchor** | the actual complexity facts. It does not update on what any frame thinks (Fig 2 :29-30, :33-34). Whether it is *reachable* is the open part |

---

## TETHER

The governing quantities were searched in `FIGURES_TEXT.md` (read in full).
Candidate figures: Fig 2 (ground / independence), Fig 6 (closure / import),
Fig 8 (surplus). Each is quoted verbatim **before** the conclusion, then
strain-tested against the question.

### Fig 2 - the ground and independence

> Fig 2 :31-32 - "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are. Independence is what makes agreement mean something."

> Fig 2 :39-41 - "Correlation has valence. / disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool / efficient for a convention: agreement about a shared meaning is the product, not a corruption of it"

> Fig 2 :46 - "Frames range against the ground. They do not negotiate with it."

**Application.** The five worlds are not independent frames: they share almost
all their evidence (the same known implications, the same oracle constructions).
Their *agreement* - "hardness is real" - is therefore close to worthless as a
verdict, exactly as Fig 2 says, because they draw on one pool. What is not
shared is the *discriminating* evidence: an OWF instrument, an all-distribution
average-case reduction, a trapdoor. Those are the independent instruments, and
the map has none of them yet.

**Strain test.** Does the five-world question map onto Fig 2's instrument? Partly.
Fig 2 is about correcting a *frame* against a fixed ground. Here the ground (which
world is actual) is itself not reachable by the frames doing the arguing - the
frames are the candidate worlds. So Fig 2 applies with one deformation: the anchor
is real but *unreachable*, and "agreement among worlds" is the shared-evidence
case Fig 2 warns about. Strain recorded; not a conflict.

### Fig 6 - closure, reachability, import

> Fig 6 :21 - "MINT composes inside the closure and can never add an atom."

> Fig 6 :23 - "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 6 :25 - "An import adds no atom to the world."

> Fig 6 :27 - "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."

**Application.** This is the exact structure of the oracle-separation game. A
relativizing argument is composition inside one closure: it can rearrange what a
technique already reaches, but it cannot add the atom that would cross to a
different world. An **oracle** is "a frame whose closure differs" (Fig 6 :23):
contact with it is what moves the wall *relative to that oracle*. That is why an
oracle separation is a real fact (the closures genuinely differ) and yet not a
verdict (the import "adds no atom to the world", Fig 6 :25). And Fig 6 :27 is
exactly the trapdoor situation: from inside the frame, a genuine absence (no
object) and an unfound object look identical.

**Strain test.** Maps cleanly. The one strain: the five worlds are *not* frames
with a fixed library; they are hypotheses about the ground itself. Fig 6 still
applies to the *techniques* (relativization, natural proofs, algebrization) that
argue about them, which is the use here.

### Fig 8 - the union surplus and the self-certification limit

> Fig 8 :32 - "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."

> Fig 8 :34-38 - "A frame cannot reach its own metaframe. Godel's second theorem: a consistent system cannot prove its own consistency. Tarski: truth for a language is not definable within that language. / ... / A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."

> Fig 8 :39 - "So a search that finds nothing is never a proof of absence."

> Fig 8 :40-43 - "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

> Fig 8 :47 - "Independence is one quantity read twice."

**Application.** The three rules are the formal face of the barrier theorems.
Rule 2 (a frame cannot certify its own limit) is relativization: no relativizing
proof settles P vs NP, because the oracle is a metaframe. Rule 3 (no system
proves an object exceeds its own complexity) is the natural-proofs / algebrization
family. And Fig 8 :39 is the rule that governs Pessiland: *not finding an OWF is
not a proof that none exists*. Fig 8 :40-43 is the instruction sheet for the whole
map: "which world" is *underivable from inside* (go outside, import an
instrument), whereas a specific unproven implication is often *unreachable at
budget* (more search, same atoms).

**Strain test.** Maps cleanly and is the strongest of the three. It also
predicts the record's own stance: every world-row is band-scoped and none is
selected.

**Tether verdict (from the figures alone).** The map is a set of frames sharing
evidence, corrected against an unreachable ground, argued by techniques that
cannot certify their own limits. The only thing the figures license is: *the
proven edges are the ones the frames can reach by composition; everything else is
either an import (an oracle or an instrument) or unreachable from inside.*

---

## WORLD

The actual state of the five worlds, from sources read (secondary search; the
Tether figures remain primary).

**The definitions** (Impagliazzo 1995; as restated in de Haan, UvA 2024 notes,
and Kabanets, SFU 2011 notes):

| world | condition |
|---|---|
| Algorithmica | `P = NP` (or `NP ⊆ BPP`) - every NP problem easy |
| Heuristica | `P ≠ NP` but `DistNP ⊆ AvgP` - hard worst-case instances exist but no samplable distribution finds them |
| Pessiland | `DistNP ⊄ AvgP` (NP hard on average) **and** no OWF |
| Minicrypt | OWF exist, but no public-key cryptography |
| Cryptomania | public-key cryptography exists (trapdoor structure) |

These are a **case analysis, not a proved partition**: de Haan's notes say
"Technically, these cases are not exhaustive - there are some 'weirdland'
scenarios", and the local record's worlds paper calls them "a case analysis of
possibilities, not a partition proved to be exhaustive in any usable sense." The
clean decision tree (given the standard definitions) is:

1. `P = NP`? -> Algorithmica.
2. else `P ≠ NP`: `DistNP ⊆ AvgP` (easy on average)? -> Heuristica.
3. else (hard on average): OWF exist? no -> Pessiland.
4. yes: public-key crypto exist? no -> Minicrypt.
5. yes -> Cryptomania.

**The proven implications** (Impagliazzo 1995; EATCS complexity column 2022;
Kabanets notes). The literature states four implications:

```
public-key crypto  =>  OWF  =>  DistNP ⊄ AvgP  =>  NP ≠ P  =>  True
```

Equivalently, the hardness tower is
`Cryptomania => Minicrypt => Pessiland-hardness => ¬Heuristica => ¬Algorithmica`.
Each converse is an open problem:
- the converse of `PKC => OWF` is **Minicrypt vs Cryptomania** (open);
- the converse of `OWF => avg-hard` is **Pessiland** (open);
- the converse of `avg-hard => NP ≠ P` is **Heuristica** (open);
- the converse of `NP ≠ P => True` is **Algorithmica** (the P vs NP question itself, open).

Also proven: `P = NP` implies every polynomial-time function is invertible, so
Algorithmica has no OWF (Kabanets notes).

**Where OWF sits.** OWF is the gate between Pessiland and Minicrypt: it is the
first assumption that *manufactures* hardness into something useful. Proven,
`OWF => DistNP ⊄ AvgP`, so OWF rules out Heuristica and Algorithmica. Not proven,
`DistNP ⊄ AvgP => OWF` - that is exactly Pessiland's existence. And `PKC => OWF`
is proven while `OWF => PKC` is not: the gap between Minicrypt and Cryptomania is
a black-box separation (Impagliazzo-Rudich, STOC 1989 - "no technique which
relativizes can prove that secret exchange can be based on any one-way
permutation").

**What is known today** (2024-2026 sources read):
- No world is unconditionally eliminated (the record's own line: "no world
  unconditionally eliminated").
- Pessiland: Hirahara-Nanashima, *A Sharp Characterization of Pessiland*
  (ECCC TR26-052 rev.1, 23 Jun 2026; STOC 2026) prove Pessiland is ruled out
  **iff** a small quantitative gap closes - approximation factors `ℓ/polylog ℓ`
  vs `O(ℓ)` for the minimum description length of agnostic learning, where `ℓ` is
  the advice complexity of sampling. The gap is open; `O(ℓ)` is in `coAM`, so
  closing it would need a non-relativizing proof unless `NP ⊆ coAM`.
- Heuristica / Pessiland through Kolmogorov complexity: Lu-Santhanam (ICALP 2024)
  characterize Algorithmica, Heuristica and Pessiland by the tractability of
  conditional time-bounded Kolmogorov complexity `pK^t`; showing NP-hardness of
  `pK^t` for polynomial `t` would eliminate Pessiland.
- Minicrypt vs Cryptomania: the black-box separation stands classically (IR89);
  quantum versions extended it (CRYPTO 2026, "Cryptomania v.s. Minicrypt in a
  Quantum World"), and quantum cryptography re-opens the boundary.
- Oracle separations exist for each region: Kabanets notes cite BGS (1975) for
  an Algorithmica oracle, Impagliazzo-Rudich for Minicrypt, and Brassard for
  Cryptomania; "Finding Errorless Pessiland in Error-Prone Heuristica" (CCC
  2022) and "Quantum Pessiland" (arXiv:2608.29493) give Pessiland/Heuristica-flavored
  relativized worlds.

---

## TRIANGULATE

Figures first, then the world search against them.

**Figures' verdict.** The five worlds are frames sharing evidence; the ground
is unreachable; techniques cannot certify their own limits; an oracle separation
is a contact between closures, not a verdict. Nothing in the figures selects or
eliminates a world.

**Corroborates.**
- Fig 2 :31-32 (independence) matches the fact that the only *proven* edges are
  those where the assumptions literally share content (`PKC ⇒ OWF ⇒ avg-hard`).
  Agreement among the worlds on "hardness is real" is shared-evidence, worthless
  as a verdict - exactly Fig 2 :40.
- Fig 6 :21, :23 (closure; import moves the wall) matches the relativization
  barrier and the Impagliazzo-Rudich black-box separation: an oracle is contact
  with a differing closure, and it "adds no atom to the world".
- Fig 8 :37-39 (self-certification limit; no proof of absence from a failed
  search) matches the barrier suite (BGS 1975; Razborov-Rudich 1997;
  algebrization) and the record's Pessiland finding that "non-discrimination is
  itself the finding".
- Fig 8 :40-43 (underivable vs unreachable-at-budget) matches the record's own
  split: the Heuristica quantifier is "underivable in principle from a
  one-distribution record" (its W-F7), while a specific unproven implication is
  merely unreachable at budget.

**Silent.** The figures say nothing about which world is actual, and nothing
about the truth value of any world-defining condition. They are silent on the
ground, by construction (the ground is not in the library).

**Conflicts / strain (a conflict re-censuses).**
1. The question's word **"partition"** strains against the sources: the five are
   a case analysis with "weirdland" left over (de Haan) and multiple inequivalent
   formalizations of "easy on average" (errorless vs error-prone; see CCC 2022).
   *Re-census:* treat them as a decision tree over the standard definitions, not
   a partition of all possibilities.
2. Fig 2 is a correction story against a *reachable* anchor; here the anchor is
   the actual world and is unreachable from the frames. *Re-census:* the figure
   still governs, but only in its weak form - agreement is not verdict, and the
   import (an instrument) is what would make the ground reachable.
   No conflict with the world search survived re-census: every source agrees no
   world is placed.

---

## THE LEGO LIST

Narrowed to the smallest pieces, each tagged HELD / OWED / UNREACHABLE.

### HELD (proven; each is a solid piece)
1. **PKC ⇒ OWF.** (Impagliazzo 1995; standard.)
2. **OWF ⇒ DistNP ⊄ AvgP** ⇒ ¬Heuristica ⇒ ¬Algorithmica. (Impagliazzo; Impagliazzo-Levin.)
3. **P = NP ⇒ no OWF** (invert any poly-time function). So Algorithmica carries no cryptography.
4. **Disjointness of the average-case split:** Heuristica (`DistNP ⊆ AvgP`, with `P ≠ NP`) vs Pessiland (`DistNP ⊄ AvgP`, no OWF) are mutually exclusive by the average-case condition (up to the choice of formalization).
5. **Cryptomania ⇒ Minicrypt** (PKC ⇒ OWF ⇒ avg-hard), so Cryptomania is the strongest assumption.
6. **Black-box separation Minicrypt vs Cryptomania:** no relativizing proof builds key agreement / PKE from OWF (Impagliazzo-Rudich 1989).
7. **Oracle worlds exist for each region:** Algorithmica (BGS'75), Minicrypt (IR89), Cryptomania (Brassard), Pessiland/Heuristica-flavored (CCC 2022; Quantum Pessiland). Each is a *contact*, not a verdict.

### OWED (the mint is named - what would settle each)
1. **Pessiland's existence - `DistNP ⊄ AvgP ⇒ OWF`.** The mint named: close the `ℓ/polylog ℓ` vs `O(ℓ)` gap (Hirahara-Nanashima TR26-052), or prove NP-hardness of `pK^t` at polynomial `t` (Lu-Santhanam). This is the smallest live piece.
2. **Minicrypt vs Cryptomania - `OWF ⇒ PKC`.** The mint named: a non-black-box construction of key agreement from OWF, or a stronger impossibility. The black-box face is closed; the non-black-box face is open.
3. **Heuristica's existence - worst-case ⇒ average-case transfer for NP.** The mint named: a non-relativizing distributional reduction, or a proof none exists (Bogdanov-Trevisan negative results block the adaptive/random-reduction route).
4. **An OWF instrument for the local record.** Fig 3 :27 - "A link with no instrument is not a link that works. It is a link nobody has looked at." The record's Pessiland/Minicrypt rows are exactly this link.

### UNREACHABLE (under which reading)
1. **Which world is actual**, under any relativizing reading (BGS 1975: oracles go both ways) and under any finite-band census reading (the local record at n ≤ 25 - a finite-band measurement cannot decide an all-N question).
2. **Proving the map's bottom boundary from inside**, under a self-certifying reading: Fig 8 :37 - a frame cannot certify its own limit. The Algorithmica/rest boundary is defined by a condition that is open; nothing here asserts it either way.
3. **The all-distributions quantifier from a one-distribution record**, under the local record's reading: underivable in principle, not merely unreachable at budget (Fig 6 :22-23; the record's W-F7).

---

## VERDICT

From the figures, not from the literature.

The five worlds are a **case analysis**, not a partition, and the only edges
that are actually proven are the hardness tower:
`PKC ⇒ OWF ⇒ avg-hard ⇒ ¬Heuristica ⇒ ¬Algorithmica`. A **one-way function
sits at the Pessiland/Minicrypt gate** - it is the first condition that turns
hardness into usable structure - and `PKC ⇒ OWF` is proven while
`OWF ⇒ PKC` is not. **Oracle separations are contacts between closures, not
verdicts** (Fig 6 :23-25): they show the closures differ relative to an oracle,
and they add no atom to the world. The smallest live piece is **average-case
hardness ⇒ OWF** (whether Pessiland exists), now reduced to a quantitative
approximation gap. The map does not place us.

**Cost if wrong.** The deductive tower is robust (its edges are proven
implications), so the cost of being wrong is concentrated in the world-specific
consequences, not in the structure: if Pessiland is later ruled out (the `ℓ`-gap
closed), the "non-discrimination is the finding" reading is superseded and the
whole crypto landscape shifts up; if `OWF ⇒ PKC` is proven, Minicrypt collapses
into Cryptomania and the black-box barrier must be circumvented. The record's
band rows would be re-graded, not destroyed.

**Undoable.** Yes. The record is additive: a refutation "adds a term that
refuses; it removes nothing, and the reach falls because something was added
rather than because anything was deleted" (Fig 6 :42-43). Every world-row is
band-scoped and can be re-read.

**Reversed by.** A non-relativizing proof of one of the open converses (an
implication discharged), or an OWF / trapdoor instrument that reads existence
rather than shape, or a closed approximation gap. It is *not* reversed by an
oracle separation read as a verdict - Fig 2 and Fig 6 refuse that reading, and
the record's falsifier W-F2 is armed against any loop that asserts a world is
selected, eliminated or ranked.

---

## SOURCES

Read during this loop (only these are cited; nothing is cited unread):

**Tether / record (primary).**
- `watson/FIGURES_TEXT.md` - the figures as text (Fig 1-14, Operators and Symbols tables), read in full.
- `PvNP-Lean/papers/worlds/sec_worlds.tex`, `sec_profile.tex`, `sec_amendment.tex`, `sec_falsifiers.tex`, `main.tex` - the local worlds record (read-grade; selects no world; makes no P vs NP claim).

**World search (secondary; text read).**
- R. Impagliazzo, "A Personal View of Average-Case Complexity," Proc. 10th IEEE Conf. on Structure in Complexity Theory, 1995, pp. 134-147. (Excerpts read.)
- R. de Haan, "Lecture 12: Average-case complexity and Impagliazzo's Five Worlds," UvA Computational Complexity course notes, 2024.
- V. Kabanets (scribe S. Andrews), "Impagliazzo's Five Worlds," SFU CMPT 881 lecture notes, 16 March 2011.
- MIT ST07 lecture 23 scribe notes, "Impagliazzo's five possible worlds" (hosted at people.csail.mit.edu/madhu), 2007.
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," ECCC TR26-052 (Revision #1, 23 June 2026); STOC 2026 (ACM Symposium on Theory of Computing).
- Z. Lu, R. Santhanam, "Impagliazzo's Worlds Through the Lens of Conditional Kolmogorov Complexity," ICALP 2024, LIPIcs vol. 297, 110.
- C. Brzuska, G. Couteau, "On Building Fine-Grained One-Way Functions from Strong Average-Case Hardness," Journal of Cryptology, online 4 Dec 2024 (Fig. 1: the five worlds with known separations).
- R. Impagliazzo, S. Rudich, "Limits on the provable consequences of one-way permutations," STOC 1989.
- "Finding Errorless Pessiland in Error-Prone Heuristica," CCC 2022 (LIPIcs).
- "Quantum Pessiland," arXiv:2608.29493.
- Quanta Magazine, "Which Computational Universe Do We Live In?", 18 April 2022.
- EATCS Bulletin, Computational Complexity Column, 2022.
