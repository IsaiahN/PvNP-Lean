# ROOM E — the proof-theoretic reflection / meta-proof frame

Document-only pass. No builds, no Lean, no record edits, no commits. One of the
rooms opened by Run 1499's OUTWARD audit on the one unfilled slot of the
answer-shape bound (Run 1494). This room writes only this file.

---

DECIDES: if a proof-theoretic reflection / meta-proof frame whose verifier cannot produce Q yields ONE universal proof object for all algorithms in the class, not a per-algorithm schema, at a non-relative grade -> register it as the slot-(ii) candidate and price its formalization; if it returns only a per-algorithm schema or re-enters one of the four barriers -> close as RE-ENTRY, keep OWED. A = B -> do not run it.
HOURS: one document pass; no builds; web reads marked NOT SEARCHED on failure.
PRIOR CASE: Run 1499 (Room A's OUTWARD: reflection frame named, contact vs re-entry undecided), Run 1494 (answer-shape slot (viii): verifier that cannot produce Q), Run 1475 (Flattening: the verifier cannot produce what it checks, kernel receipt in a finite model), Run 1429 (Pi-2 absolute - any unprovability claim must name its theory).
ANALOGUE: a reader that cannot author the text it reads (Fig 10 :42); actors / currency / anchor = verifier / proof object / the un-produced claim.
LIMIT: one universal object for ALL algorithms vs a per-algorithm schema is a scale distinction - state the denominator and its source; reflection over a theory T must name T.

---

## QUESTION

The residual in effect terms. The answer-shape bound (Run 1494) constrained
seven of eight slots and left exactly one unfilled: **(ii) the universal
proof** — for every `A` in the class, `Q(A)` is PROVED — with **(iii)** its
witness-side twin, and slot **(viii)** the requirement that the proof of (ii)
be checked by a verifier that cannot produce `Q`. Room A (Run 1499) closed as
RENAMED CLOSURE and named this frame OUTWARD, with a predicted shape and a
deciding test. This room runs that test:

- **Closure searched:** proof-theoretic reflection, meta-proofs, self-verification
  limits — the frame whose verifier cannot produce `Q`.
- **Atom hoped for:** a universal proof object for every algorithm in the class,
  checkable by a verifier that cannot produce `Q`.

The sought-for shape is written down as an ordinary term *before* searching
(Fig 5 :65-66). Call it `U`:

`U` holds iff there is ONE object `ρ`, inside a named theory `T`, such that
**(a)** `T ⊢ ∀A Q(A)` for every `A` in the class, proved and not assumed;
**(b)** the check of `ρ` is performed by a verifier `V` that cannot produce `Q`;
**(c)** the grade is non-relative (no oracle, no added atom, no unproved premise
carried by the object itself). The **shadow test** is the whole decision:
does the frame yield one `ρ` universal over `A`, or only a schema with one
instance per `A` (equivalently per formula, per level `n`, per theory `T′`)?

Sub-questions, answered in the VERDICT:

1. Is reflection over a theory `T` a single object or a schema? If a schema,
   what is its index (sentence, level, theory)?
2. Does the frame's verifier satisfy the non-production condition (slot (viii),
   Fig 10 :42), or does the check collapse into production?
3. Is the grade non-relative, or must the claim name `T` (LIMIT clause; Run 1429's
   Π2 absolute point)?
4. Apply the shadow test: universal object vs per-`A` schema — contact or re-entry?
5. **A = B check:** is any part of this frame merely a renaming of an already-banked
   room (Run 1426's ZK-shape = OWF, or Run 1498's hardness frame)? If the
   *deciding* question is a rename, do not run it (failure #5).

No P=NP or P≠NP claim is made anywhere. No circuit lower bound is attempted or
banked (route-ceiling clause). The two grades (formal / protocol) are never
merged. Every conditional premise stays formally open.

---

## DOMAIN CENSUS

**R's arity.** Four slots, read separately (Fig 1 :19), never averaged:
`(a)` the named theory `T`; `(b)` the reflection object `ρ`; `(c)` the verifier
`V` that may not produce `Q`; `(d)` the class quantification `∀A`. Slot `(d)`
is the whole object: `(a)`–`(c)` are the read-out that decides whether slot (ii)
is filled.

**R's symmetry.** Asymmetric and ordered. The reflection step
`Prov_T(⌜A⌝) → A` is a **production / sequence** bond, not an identity bond:
Fig 12 :73 "swap them. Does it become a different thing? Yes." and Fig 12 :79
"is there a B before A fires? No." Swapping prover and verifier is a type error
(established at Run 1426: knowledge sits on the seat, f is an object, not a
frame). A reflection instance runs one way; adding a verifier does not commute
with reaching `(ii)`.

**R's scale — the deciding axis.** The denominator is **the class over which
the object is universal**: "every `A` in the class." Two readings, kept apart:

- *one universal object*: a single `ρ` with `∀A Q(A)` PROVED — denominator = the
  whole class, source = answer-shape slot (ii), Run 1494;
- *per-algorithm schema*: one instance `Prov_T(⌜A⌝) → A` per `A` (and, at the
  uniform reading, one schema per level `n`, one per theory `T′`) — denominator
  = one algorithm/formula/level at a time, source = the reflection literature
  below (Raatikainen §4.3; Wikipedia "Reflection principle", §Soundness).

No finite-band "only N" census is used here; the class is not enumerated. Any
claim that scales a finite-model reflection check to all `A` would need its
denominator and source stated under the LIMIT clause.

**Domains, one line each (actors / currency / anchor)** (Fig 4 :20, "Only the
actors, the currency and the anchor change"):

| domain | actors | currency | anchor |
|---|---|---|---|
| D1 · the named theory `T` | `T`, its provability predicate `Prov_T`, its axioms | derivability `⊢_T`, proof steps | the named theory `T` — it does not update on what any frame thinks about it |
| D2 · the reflection object | local reflection `Rfn(T)`, uniform reflection `RFN(T)`, global reflection, the Löb/GL reflection axiom | the typed bond `Prov_T(⌜A⌝) → A` (a production, not an ingredient) | the sought universal object `U` (slots (ii)+(viii) bound at Run 1494) |
| D3 · the verifier | `V`, the checker denied `Q` (Fig 10 :42-44, :84) | verdicts; never productions or witnesses | non-access to `Q` — the un-produced claim |
| D4 · the class quantification | all `A` in the class | one object (bits) vs iterated instances (actions) | `Q(A)` for every `A` — it does not update on any single instance |
| D5 · the metaframe / truth predicate | partial truth predicates `Tr_n`, stronger theories `T′`, consistency strength | truth definitions, `Con(T)`, proof-theoretic strength | the frame's own limit — it moves up one level and changes identity each time |

**Partition or union.** D1, D3, D4 and D5 are partitions of distinct objects.
**D2 is a UNION**: local, uniform and global reflection overlap (local instances
are contained in uniform reflection; uniform reflection needs partial truth
predicates; global reflection needs a truth predicate for `T` itself). Per
Fig 9 :54-58 it must be unbundled before search: "And when the split lands on a
union rather than a partition, unbundle before you search again." A single lever
that clears the local reading leaves the uniform and global intersections
standing. Likewise the verifier seat and the universal object are separate
conditions: satisfying one does not fill the other.

**Order by dependency** (Fig 3 :20-21): D1 (name `T`) → D2 (fix and unbundle the
reflection object) → D3 (decide whether the verifier satisfies non-production)
→ D4 (decide one object vs per-`A` schema) → D5 (residue: if the object needs a
truth predicate, which frame holds it). Each link consumes what the one above
produces. Fig 3 :22-23: "A step whose input never arrives cannot be diagnosed,
only its predecessor can. Which is why a reading taken below the break is not a
weak reading. It is a reading of nothing." A shadow-test verdict at D4 before
`T` is named at D1 is a reading of nothing.

---

## TETHER (primary — verbatim `Fig N :line` BEFORE concluding, per domain; triangulation and strain test stated)

### D1 — the theory must be named

> Fig 8 :34-35 — "A frame cannot reach its own metaframe. Godel’s second theorem: a consistent system cannot prove its own consistency. Tarski: truth for a language is not definable within that language."

> Fig 8 :44 — "Godel 1931; Tarski 1936; Chaitin 1974."

> Fig 10 :49 — "Declaring a meaning does not ground it."

> Fig 10 :50-51 — "Looking inside the frame it grades is how the seat stops being outside. / A seat that reads that interior acquires the frame’s model, and thereafter grades reports against its own picture rather than against the ground."

**Application.** Reflection is always reflection *over a theory `T`*: the
provability predicate and the derivability relation are `T`'s, and the
consistency/truth claim is `T`-relative. The LIMIT clause and Run 1429's Π2
absolute point are the same rule: any unprovability claim must name its theory.
Declaring `U` does not ground `U`; a verifier that reads `T`'s interior to check
`T` stops being outside it.

**Status: triangulated** — Fig 8 :34-35 + Fig 8 :44 + Fig 10 :49-51. The theory
names themselves come from the World half, not from the figures.

**Strain test.** Fig 8's metaframe theorems govern formal systems and their own
truth/consistency — exactly D1's quantity. No strain. What does NOT transfer is
any claim about P vs NP's independence: the Π2 statement is absolute (World,
Aaronson), so the metaframe residue is about the certifying theory's own limit,
never about the Boolean question. Kept separate.

### D2 — the reflection object, unbundled (a union)

> Fig 5 :65-66 — "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."

> Fig 9 :54-58 — "And when the split lands on a union rather than a partition, unbundle before you search again. A bundled problem is usually a union of overlapping conditions, not a list of separate ones. A single lever clears the region where only one condition holds and leaves the intersections standing, because the second condition still binds."

> Fig 12 :5 — "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording."

> Fig 12 :94 — "The arrangement is the substance."

> Fig 12 :73 — "swap them. Does it become a different thing? Yes."

**Application.** `U` is bound before search exactly as Fig 5 :65-66 requires;
Run 1494 already bound SHAPE(Q, f) with slot (ii) unfilled, so this room inherits
a term that accrues residual. The reflection candidates are then unbundled:
local `Rfn(T)` (one instance per sentence), uniform `RFN(T)` (one schema per
level `n` with partial truth predicates), global reflection (one sentence with a
truth predicate for `T`), and the Löb/GL reflection axiom. The schema-vs-object
difference is an **arrangement** difference (Fig 12 :5, :94), not an ingredient
difference: both readings contain `Prov`, the Gödel code and the implication;
what changes is the bond to the class quantifier. The direction is the asymmetric
production/sequence bond (Fig 12 :73), not identity.

**Status: triangulated** — Fig 5 :65-66 + Fig 9 :54-58 + Fig 12 :5/:73/:94 + the
World's theorem statements (Raatikainen; Wikipedia), which supply the three
readings that the figure only licenses unbundling.

**Strain test.** Fig 5 :65-66 governs the *direction of the question* (a frame
cannot certify its own completeness) — here the reflection frame cannot certify
its own universal proof from inside; that is the quantity being decided. The
"binding" language is about terms in a library, not about axioms; marked as the
discipline it is, not as a claim that the figure names `RFN(T)`. Fig 12's bonds
are typed relations between operands; reflection instances are formulas. What
transfers is "the arrangement is the substance" (schema vs one object); the
chemistry vocabulary does not. No line is stretched across a different quantity.

### D3 — the non-producing verifier (the decisive domain)

> Fig 10 :42 — "A verifier that can reconstruct the claim cannot verify it."

> Fig 10 :43-44 — "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."

> Fig 10 :84 — "see also. Zero-knowledge proof systems, where the verifier’s non-access to the witness is what makes the verification sound rather than a limitation it tolerates."

> Fig 10 :86 — "Outside the slice being graded. Whoever is measured by a reading cannot own it."

> Fig 14 :152 — "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

**Application.** Slot (viii) is Fig 10 :42's condition stated about a universally
quantified claim. The reflection frame's own theorem, read in World item 2
(Löb), says a theory `T` proves the reflection instance `Prov_T(⌜A⌝) → A`
**exactly when** `T` proves `A` itself. So inside `T` the check collapses into
production: where the verifier can produce the claim, it is not a non-producing
verifier; where it cannot produce it, the reflection instance is not provable
in `T`. The non-producing seat is therefore not supplied by reflection over `T`.
The witness, if any, is imported (Fig 14 :152), which is how Run 1426's ZK shape
already behaved — and that is the A = B hazard handled in the VERDICT.

**STRAIN TEST ON Fig 10 :42 (explicit, as required).** Fig 10 :42 governs one
quantity: whether the checker can *produce* what it checks. This room decides
precisely whether the check of the universal object is separable from production
of `Q` by the frame's verifier. The line governs the exact quantity; **the domain
is right, no strain**. The tempting mis-reading fails the same test: reading
Fig 10 :42 as "`Q` is unprovable in `T`" substitutes a *theory-relative
unprovability claim* for the non-production condition. That is a different
quantity, so the strain test rejects it. We therefore make no unprovability
claim about P vs NP; any such claim would have to name its theory (Run 1429),
and the Π2 statement is absolute (World, Aaronson) — forcing cannot make it
independent.

**Status: triangulated across low-overlap lines** — Fig 10 :42 + Fig 10 :43-44 +
Fig 10 :84 + Fig 14 :152 + Fig 8 :34-35. The World's Löb theorem is a separate
evidence pool from the figures' ZK naming: the figures name the seat, Löb proves
the collapse. Their agreement is triangulation, not two readings of one report
(contrast Fig 2 :40-41).

### D4 — one object vs a per-algorithm schema

> Fig 1 :19 — "The residual is indexed by object slot, not aggregated."

> Fig 1 :22 — "Aggregating across slots is how a live signal disappears into an average."

> Fig 9 :60 — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

> Fig 8 :39 — "So a search that finds nothing is never a proof of absence."

> Fig 12 :125-126, :130 — "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." / "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."

**Application.** A schema that works for each `A` is an *iterator* — a filter
that can be applied instance by instance (Fig 9 :60). It is not the witness the
verdict needs. Aggregating the instances ("they cover all `A` in bulk") is
exactly how a live signal disappears into an average (Fig 1 :22); the residual
stays indexed by the slot that is unfilled. The two readings must be held apart:
one universal object is a description-bit object (one bit-string checked once);
iterating a schema over the class is an action-count object. They are not summed
(Fig 12 :125-126; kernel-checked at toy scale in Run 1493).

**Status: triangulated** — Fig 1 :19/:22 + Fig 9 :60 + Fig 8 :39 + Fig 12 :125-126/:130
+ Run 1494's ranging (seven slots constrained, slot (ii) unfilled).

**Strain test.** Fig 1's "slots" are object slots of an agent's residual; here
they are the census slots `(a)`–`(d)`. What transfers is "per slot, never
averaged"; the agent/ground vocabulary does not. Fig 8 :39 blocks calling a
schema's absence a proof that no universal object exists: the verdict is
EXCLUDED AT THIS ROUTE, never ABSENT.

### D5 — the metaframe residue

> Fig 8 :40-43 — "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom. Importing against a budget limit adds an atom that was not needed, and Figure 6 prices a wrong atom above starting from primitives."

> Fig 6 :23 — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 8 :37 — "A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."

> Fig 10 :67-69 — "The seat above is not a larger copy of this one. / Different actors, a different currency, a different ground, and a lossy transform between. That is why there is no top rung and no regress: a generator crosses, an instance does not, and the level it lands on remakes it."

> Fig 6 :49-50 — "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."

**Application.** When global reflection needs a truth predicate for `T`, the
frame cannot reach its own metaframe (Fig 8 :34-35): the move is to `T′`, a
different theory with a different predicate. The result is a *tower* — one more
instance per level — which is Fig 10 :67-69's "an instance does not [cross]" and
Fig 6 :49-50's more search at the same reach, not one universal object. The
stronger reflection principles in set theory are **new axioms** (World item 3),
i.e. open premises, not proved witnesses. Underivable (Tarski) issues "go
outside"; it does not prove any particular universal object is far away
(Fig 8 :40-43). Run 1429's three-level distinction is kept: L1 (unreachable by
this theory), L2 (unreachable by a recognized technique, relative to a named
theory), L3 (the metaframe residue — the wall moves up a level and changes
identity). L3 here is about the certifying theory's own limit, not about P vs NP.

**Status: triangulated** — Fig 8 :34-35/:37/:40-43 + Fig 6 :23/:49-50 + Fig 10 :67-69,
with the theory-relativity supplied by the World's Aaronson/Oliveira/Razborov/
Pich–Santhanam readings carried from Run 1429.

**Strain test.** Fig 8 :37 governs an object exceeding *the system's own
complexity* (Chaitin). It is cited here only for the L3 metaframe residue, never
for the one-wayness/hardness claim — that mis-citation was refused at Run 1429
(row III5), and the same refusal applies here. No line is stretched.

### Governing check for the A = B clause

> Fig 6 :49-50 — "Fails by spending budget on a region already swept. Distribute the search, and keep the searchers independent."

> Fig 2 :40-41 — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" / "efficient for a convention: agreement about a shared meaning is the product, not a corruption of it"

The non-production seat alone is an already-swept region (Run 1426). The
deciding universal-vs-schema question is not. A = B is checked explicitly in the
VERDICT.

---

## WORLD (secondary — only sources actually opened this pass, quoted verbatim with author, venue, year; unreachable pages NOT SEARCHED, never ABSENT)

### Opened first-hand this pass

1. **Panu Raatikainen, "Gödel's Incompleteness Theorems", *The Stanford
   Encyclopedia of Philosophy* (Spring 2026 Edition; ed. Edward N. Zalta &
   Uri Nodelman; first published 11 Nov 2013, last modified 10 Jan 2026).**
   Full entry opened at `plato.stanford.edu/entries/goedel-incompleteness/` and
   citation metadata at its `archinfo.cgi` page this pass. §4.3, verbatim:

   > "In order to understand Löb's theorem properly it is useful to first consider the so-called “reflection principles”. Above, the focus has been on expressing, inside a formal system, that the system is consistent, i.e., on Cons(F). But naturally the theory should not merely be consistent but also sound, i.e., prove only true sentences. How should the soundness of a system, i.e., the claim that everything derivable in the system is true, be expressed? If one wants to express this in the language of the system itself, it cannot be done by a single statement saying this, because there is, by the undefinability of truth, no suitable truth predicate available in the language. Various restricted and unrestricted soundness claims can, however, be expressed in the form of a scheme, the so-called Reflection Principles: (Ref) Prov_F(⌜A⌝) → A."

   > "By taking A to be ⊥, and noting that ⊥ is refutable in F, it is easy to see that Reflection Principle entails the consistency statement Cons(F), i.e., ¬Prov_F(⌜⊥⌝); hence it cannot be generally provable in the system."

   > "**Löb's Theorem** Let A be any sentence of the language of F. Then: F ⊢ Prov_F(⌜A⌝) → A if, and only if, F ⊢ A. Hence, the instances of soundness (reflection principle) provable in a system are exactly the ones which concern sentences which are themselves provable in the system."

   Also §3: "For any consistent system F within which a certain amount of elementary arithmetic can be carried out, the consistency of F cannot be proved in F itself." And §1.1's caveat: "the incompleteness theorem does not deal with provability in any absolute sense, but only concerns derivability in some particular formal system or another."

   → **Predicts the shadow-test outcome directly.** Reflection is a *scheme by
   theorem*; a single statement is impossible inside the language by undefinability
   of truth; and the only provable reflection instances are those whose target is
   already provable — the collapse of Fig 10 :42 into production. This is a
   first-hand, at-source statement of the room's deciding fact, not a carried quote.

2. **Rineke (L.C.) Verbrugge, "Provability Logic", *The Stanford Encyclopedia of
   Philosophy* (Winter 2026 Edition forthcoming; ed. Edward N. Zalta & Uri
   Nodelman; first published 2 Apr 2003, last modified 5 Nov 2026).** Entry opened
   at `plato.stanford.edu/entries/logic-provability/` and citation metadata at
   its `archinfo.cgi` page this pass. Verbatim:

   > "In 1952, L. Henkin posed a deceptively simple question inspired by Gödel's incompleteness theorems. ... On the other hand, from “outside” the formal theory, one can see that such a sentence is true in the standard model, pointing to an important distinction between truth and provability."

   > "Löb showed that the formalized version of this fact, Prov(⌜B⌝) → B, can be proved in Peano Arithmetic only in the trivial case that Peano Arithmetic already proves B itself. This result, now called Löb's theorem, immediately answers Henkin's question."

   > "However, provability logic does *not* prove reflection, as the instantiation □⊥ → ⊥ of reflection would lead to a contradiction with the axiom (GL)." (§3.4)

   > "Vardanyan (1986) has proved ... that the set of sentences of predicate provability logic all of whose realizations are provable in PA is not even recursively enumerable but Π⁰₂-complete, so it has no reasonable axiomatization." (§5.5)

   → **Corroborates** item 1 from a different evidence pool (modal provability
   logic, not the consistency proof) and adds the Π⁰₂-completeness fact, which is
   an internal fact about predicate provability logic, **not** the Π2 statement
   P ≠ NP — the two are not averaged (Fig 1 :19).

3. **Wikipedia, "Reflection principle" (article, oldid 1364497997; last edited
   16 July 2026; encyclopedic, secondary).** Opened at
   `en.wikipedia.org/wiki/Reflection_principle` this pass. §Soundness, verbatim:

   > "The local reflection principle Rfn(T) for a theory T is the schema that for each sentence φ of the language of T, Prov_T(φ) ⟹ φ."

   > "The uniform reflection principle RFN(T) for a theory T is the schema that for each natural number n, ∀(⌜φ⌝∈Σ₀ⁿ∪Π₀ⁿ)∀(y₀,…,y_m∈ℕ)(Pr_T(⌜φ(y₀,…,y_n)∗⌝⟹Tr_n(⌜φ(y₀,…,y_n)∗⌝)), where Σ₀ⁿ∪Π₀ⁿ is the union of the sets of Gödel-numbers of Σ₀ⁿ and Π₀ⁿ formulas ... and Tr_n is the partial truth predicate for Σ₀ⁿ∪Π₀ⁿ formulas."

   > "As each set PA_k is Σ_k-definable, this must be expressed as a theorem schema."

   §In ZFC: "unless inconsistent, ZFC is not finitely axiomatizable because if it were it would prove the existence of a model of itself, and hence prove its own consistency, contradicting Gödel's second incompleteness theorem." §As new axioms: "Reflection principles are connected to and can be used to motivate large cardinal axioms"; and Koellner (2009): a general class deemed "intrinsically justified" are "either inconsistent or weak."

   → **Corroborates** that even *uniform* reflection is a schema indexed by `n`
   with partial truth predicates — not one object universal over all levels; and
   that a global single reflection object, where it exists at all, is a **new
   axiom** (an open premise), which is the very slot-(ii) premise restated. The
   "inconsistent or weak" dichotomy prices the first horn negatively without
   asserting an absence theorem.

### Carried verbatim from previously opened sources (opened in earlier loops, not re-fetched this pass; not counted as new reach)

4. **Scott Aaronson, "P =? NP", survey, ECCC TR17-004 (2017)** — opened in
   `loop_outside_frame.md` (Run 1429). Carried: "P ≠ NP, which is a Π₂-sentence";
   "by arguments going back to Gödel, and generalized by the so-called Shoenfield
   absoluteness theorem, if an arithmetical statement, such as P ≠ NP, is provable
   in ZF using the Axiom of Choice or the Continuum Hypothesis, then it's also
   provable in ZF alone"; "if P ≠ NP ... were proven independent of ZF, it would
   be an unprecedented development." → The Π2 absolute point: no forcing-style
   independence argument, any unprovability claim names its theory, no inference
   to a side. Kept per object, never used as a slot-(ii) object.

5. **I. C. Oliveira, "Meta-Mathematics of Computational Complexity Theory",
   *SIGACT News* complexity column / ECCC TR25-041 (2025)** — opened in
   `loop_outside_frame.md`. Carried: "the unprovability of an inclusion such as
   NP ⊆ SIZE[n^k] is equivalent to the consistency of NP ⊄ SIZE[n^k] with the
   corresponding theory." → "unprovable in T" is relative to `T` and is not a
   proof of the statement.

6. **A. A. Razborov, "Unprovability of lower bounds on circuit size in certain
   fragments of bounded arithmetic", *Izvestiya: Mathematics* 59(1):205, 1995**,
   and **J. Pich & R. Santhanam, "Strong co-nondeterministic lower bounds for NP
   cannot be proved feasibly", *STOC 2021*, pp. 223–233** — opened in
   `loop_outside_frame.md`. Carried: unprovability in the named theories S²₂ and
   PV respectively. → L2 (technique-relative, theory-named), never L3.

7. **Yuval Ishai, "Zero-Knowledge Proofs from Information-Theoretic Proof Systems
   – Part I", ZKProof blog, 12 Aug 2020** — opened in `loop_full_knowledge.md`
   (Run 1426). Carried: "a (very mild) cryptographic assumption is necessary and
   sufficient for the existence of general zero-knowledge proofs." → The
   non-producing verifier is ZK-shaped and OWF-equivalent; this is the already-
   banked coordinate behind the A = B check, not new reach.

### Named but NOT SEARCHED (never ABSENT — no claim attributed to them)

- **SEP "Proof Theory" entry** (`plato.stanford.edu/entries/proof-theory/`) —
  surfaced in search with §5.2.1 "progressions of theories: Completing the
  incomplete" and "uniform reflection"; **NOT SEARCHED** (not opened) this pass.
  Not ABSENT.
- **SEP "proof-theoretic ordinals"** — a direct fetch of the guessed URL returned
  HTTP 404; **NOT SEARCHED** at a corrected URL. Not ABSENT.
- **W. N. Reinhardt, "Remarks on reflection principles, large cardinals, and
  elementary embeddings" (1974); M. Rathjen, "Proof Theory of Reflection",
  *APAL* 68(2), 1994; A. Tsuboi, "On reflection principles", *Tsukuba J. Math*
  6(2), 1982; S. Feferman (1960/1962); Philip Welch, "Proving Theorems from
  Reflection" (Synthese Library 407, Springer, 2019)** — named in the bibliographies
  of items 1–3 or surfaced in search; **NOT SEARCHED** (no page opened) this pass.
  Not ABSENT.
- A direct fetch of `plato.stanford.edu/entries/provability-logic/` returned 404;
  the correct URL (`.../entries/logic-provability/`) was found and opened (item 2).
  The failed URL is recorded, not treated as an absence.

**One pool, not two.** Items 1–3 are three genuinely different bodies of source
(entry on incompleteness, entry on provability logic, encyclopedia article on
reflection); their agreement on "reflection = schema; global object needs a truth
predicate" is corroboration across low overlap. Items 4–7 are carried from prior
loops and are the corridor's evidence, not independently re-opened this pass.
No conflict between figure and world was found; a conflict would send the census
back for re-census, never flip a figure's verdict (Common rule 3).

---

## VERDICT

Per object, never averaged (Fig 1 :19). Each object is one reflection reading,
with its schema/object status, its verifier status, its grade, and its reverser.

### Per-object table

| object | reading | one universal object? | verifier non-producing? | grade | status |
|---|---|---|---|---|---|
| O1 | local reflection `Rfn(T)`: `Prov_T(⌜A⌝) → A` per sentence | no — one instance per `A`/sentence (Raatikainen §4.3; Wikipedia) | no — provable instances are exactly those with `A` already provable (Löb) | `T`-relative | **EXCLUDED** as slot (ii); MUST-REMAIN-TRUE as a schema |
| O2 | uniform reflection `RFN(T)`: schema over `n` with partial `Tr_n` | no — "the schema that for each natural number n ..." (Wikipedia); "must be expressed as a theorem schema" | no — same Löb collapse at each level | `T`-relative, level-indexed | **EXCLUDED** as slot (ii); MUST-REMAIN-TRUE as a schema |
| O3 | global reflection: one truth predicate for `T` | no inside `T` — Tarski undefinability (Raatikainen §4.3; Fig 8 :34-35); outside `T` it is a **new axiom** ("either inconsistent or weak") | a `T′` verifier is outside the slice it grades (Fig 10 :86) | relative to the stronger theory `T′`; an open premise | **EXCLUDED** at this grade; POSSIBLY TRUE as an imported axiom, unregistered and unpriced |
| O4 | Löb / GL reflection axiom `□(□A → A) → □A` | no — reflection is not provable in PA (Verbrugge §3.4); its provability would contradict GL | this is Fig 10 :42 internalized: the checker cannot produce the reflection claim | `T`-relative | **MUST-REMAIN-TRUE** as the wall; **EXCLUDED** as the atom |
| O5 | the non-producing verifier seat (Fig 10 :42/:84; ZK) | not an object at all — it is a *condition* on the checker | yes by definition of the seat, but ZK-shaped and OWF-equivalent (Run 1426) | protocol/formal boundary kept apart | **HELD as structure** (slot viii); **EXCLUDED as new reach** — A = B at this coordinate |
| O6 | theory-relative unprovability (Gödel/PV/S²₂/ZFC readings) | no — a claim about `T`'s limits, not a `∀A` object | a text in `T`, not a verifier of `Q` | explicitly theory-named | **MUST-REMAIN-TRUE** that any unprovability claim names its theory (Run 1429); **EXCLUDED** as a P vs NP unprovability claim — Π2 is absolute |
| O7 | `U`: one `ρ` with `∀A Q(A)` PROVED, checked by a non-producing `V`, non-relative | **not produced** — the frame returns per-`A` schemas (O1/O2), an axiom (O3), or a tower (O5/O6) | not supplied inside `T` | not established | **POSSIBLY TRUE but EXCLUDED AT THIS ROUTE** (Fig 8 :39; Fig 9 :44 — not found is not absent); slot (ii) stays UNFILLED, OWED kept |

### The shadow test (the deciding test)

**Result: the frame returns a per-algorithm schema; it does not yield one
universal proof object.** Local reflection is one instance per sentence; uniform
reflection is one schema per level `n`; global reflection is an axiom in a
stronger theory, not a proved object in `T`; and the Löb theorem makes the
internal reflection check collapse into production, so the non-producing
verifier is not obtained inside the theory. The predicted shape from Run 1499 —
"one universal proof object for all `A`" — is **not confirmed**. Under the
DECIDES' second horn, the room **closes as RE-ENTRY and keeps OWED**.

The four-barrier horn is **not established**: this pass does not show reflection
to be relativizing, natural-proof-shaped, algebrizing or bounded-relativizing,
and no such claim is made. Closure rests on the schema horn alone. This is stated
to avoid overclaiming a barrier re-entry the sources do not support.

### The A = B check

- The **non-production seat alone** is A = B: "verifier cannot produce what it
  checks" was audited at Run 1426 (`loop_full_knowledge.md`, L3) as the ZK shape,
  OWF-equivalent, a restatement not a separator. It is **not counted as new
  reach** here (Fig 6 :49-50, "more search at the same reach"; failure #5).
- The **deciding question** — *universal object vs per-algorithm schema* — is
  **not** banked by any prior room: Room A closed on technique coordinates; Room B
  on strict strength; Room C/D/F on the Kt measure, the NO-case witness and the
  dimension frame. So `A ≠ B` for the question this room decides and the room was
  legitimate to run. The guard does not fire on the deciding question; it fires
  on one sub-coordinate, which is disclosed above.

### Per-question status (must-remain-true / possibly-true / excluded; each with a reverser)

| # | question | status | what would reverse it |
|---|---|---|---|
| 1 | Does reflection over `T` yield one universal proof object for all `A`? | **EXCLUDED AT THIS ROUTE** — it yields schemata (O1/O2) or an axiom (O3) | exhibit one `ρ` with `∀A Q(A)` PROVED in a named `T` |
| 2 | Is the frame's verifier non-producing (slot viii)? | **MUST-REMAIN-TRUE** that the seat is the right shape; **EXCLUDED INSIDE `T`** because Löb collapses check into production; **POSSIBLY TRUE** in a differing frame, already banked (O5) | a `T`-internal verifier that checks `∀A Q(A)` without being able to produce `Q` |
| 3 | Is the grade non-relative? | **EXCLUDED** — every claim names `T` or `T′`; LIMIT clause and Run 1429 | a `T`-independent universal object with no added atom or premise |
| 4 | Does the frame re-enter one of the four barriers? | **POSSIBLY TRUE / NOT ESTABLISHED** — not needed; the schema horn already closes | an opened source proving reflection is relativizing/natural/algebrizing/bounded-relativizing (adds a reason, does not change the verdict) |
| 5 | A = B check | **MUST-REMAIN-TRUE** at the non-production coordinate; **MUST-REMAIN-TRUE** that the deciding question is not a rename | a banked room already deciding universal-vs-schema for reflection (none found) |
| 6 | Formalization price of the slot-(ii) candidate | **UNPRICED** — the first horn did not fire, so no price is banked | a kernel receipt for `U` would price it; factors named below |

**Why the price is UNPRICED, not descriptive.** The first horn did not fire, so
there is no candidate whose formalization can be priced. Naming what would price
it, in the two currencies held apart (Fig 12 :125-126): (i) *bits* — name `T`,
state `Q` without the class, construct one `ρ` carrying `∀A Q(A)`, exhibit `V`
denied production of `Q`; (ii) *actions* — the check of `ρ` and the derivation of
`∀A Q(A)` in `T`; (iii) non-relativity — prove no oracle/atom/premise enters.
Unit, count and source for each factor require the receipt; until then the price
is unpriced and the slot is OWED. The reflection axioms sold as "new axioms"
(item 3) are premises, not prices paid.

### What would reverse the overall verdict

1. An exhibited `ρ`, inside a named theory `T`, with `∀A Q(A)` PROVED and checked
   by a verifier that cannot produce `Q`, at a non-relative grade — the one
   reversal that reopens the room and would register the slot-(ii) candidate.
2. A source proving that Löb's collapse does not apply to the relevant predicate
   (a non-normal provability predicate whose reflection instances are provable
   for unprovable `A`) — would break the Fig 10 :42 identification.
3. An at-source definition of a `T`-internal global truth predicate satisfying
   the T-schema — would reverse Tarski and make O3 an object rather than an axiom.
4. A first-hand opening of the NOT SEARCHED sources (SEP Proof Theory's uniform-
   reflection progressions, Rathjen, Tsuboi, Reinhardt, Welch) exhibiting a single
   universal object rather than a schema.

**No-claim check.** No P=NP or P≠NP claim. No OWF-exists / OWF-does-not-exist claim.
No circuit lower bound attempted or banked (the PV/S²₂/ZFC unprovability readings
are reported as theory-relative source statements, never asserted). No
independence claim about the Π2 Boolean question: forcing cannot make it
independent, and any unprovability claim names its theory (Run 1429). The formal
grade (provability in a named `T`) and the protocol grade (manufactured candidates
with per-instance certificates) are not merged. Every conditional premise stays
formally open.

---

## THE SIX-QUESTION BETWEEN-LOOP AUDIT

1. **Where did you start, and how far have you come?** Started with Room A's
   open OUTWARD test: does the reflection frame yield a universal proof object or
   only a per-`A` schema? Now: the test has run and returned a definite answer —
   **schema**. The residual is *narrowed by exclusion*: three reading levels of
   reflection (local/uniform/global) are schema-, axiom-, or tower-valued; the
   Löb theorem internalizes the non-production wall; the universal-object slot
   remains unfilled. Essential residual unchanged (slot (ii) still unfilled); the
   required object type is sharper: a non-producing universal object, not an
   instance generator and not a new axiom.

2. **What traction has been found?** Held under check: reflection is a schema by
   theorem and a single statement is impossible by undefinability of truth
   (Raatikainen, opened this pass); a reflection instance is provable exactly
   when its target is (Löb, two sources); uniform reflection is indexed by `n`
   with partial truth predicates (Wikipedia); reflection is not provable in PA
   (Verbrugge); the Π2 absolute point and theory-relativity (carried from
   Run 1429). Refused terms, with what refused them: the global-reflection axiom
   as a slot-(ii) object (it is a premise, "inconsistent or weak"); the
   non-production seat as new reach (A = B, Run 1426); any P vs NP unprovability
   or independence inference (Π2 absolute); the four-barrier re-entry claim
   (not established).

3. **What is still open, and what would close it?** Slot (ii) — one universal
   proof object checked by a non-producing verifier. Closing test: exhibit `ρ`
   inside a named `T` with `∀A Q(A)` PROVED and a `V` that cannot produce `Q`, at
   a non-relative grade. Also open: the NOT SEARCHED proof-theoretic sources
   (SEP Proof Theory's uniform-reflection progressions, Rathjen, Tsuboi,
   Reinhardt, Welch), each with an at-source closing read; and the GCT coordinate
   census named at Run 1499 (two coordinates NOT SEARCHED).

4. **What did the aggregate surface?** Unbundled, one per line, never merged:
   (a) local reflection `Rfn(T)`; (b) uniform reflection `RFN(T)`; (c) global
   reflection / truth predicate for `T`; (d) the Löb/GL reflection axiom;
   (e) the non-producing verifier seat; (f) theory-relative unprovability;
   (g) the metaframe tower of theories; (h) the universal-vs-schema denominator
   (class vs instance vs level vs theory); (i) the two currencies (one object vs
   iterated instances); (j) the Π2 absoluteness of the Boolean question; (k) the
   A = B overlap with Run 1426; (l) the four-barrier horn, unestablished.

5. **What is each one's status?** *Must remain true:* (a)/(b) are schemata;
   (d) reflection is not internally provable; (e) a producer cannot occupy a
   non-producing verifier's seat; (f) unprovability claims name their theory;
   (j) Π2 absoluteness; (k) the A = B overlap at (e). *Possibly true:* (c) as an
   imported axiom (not a proved object); (g) as a differing frame; (l) barrier
   re-entry; slot (ii) itself (not found, not absent). *Excluded:* (a)/(b)/(c)/(d)
   as the universal object; (e) as new reach; any independence/lower-bound
   inference from (f)/(j); a formalization price banked at this pass.

6. **Which of them is a room?** Every question neither forced nor excluded:
   **(a)** the INWARD finite-model universal-quantifier check (below) — a room;
   **(b)** the at-source proof-theoretic source hunt (NOT SEARCHED items) — a
   room only if a new object appears; **(c)** the GCT coordinate census — a
   separately named follow-up at Run 1499, still NOT SEARCHED. Forced ones are
   done; excluded ones are closed. **No new OUTWARD room opens on this closure** —
   it is spent; Room F (effective/resource-bounded dimension) is separately
   registered from Run 1500 and is not opened, run or written here.

---

## THE FIVE NAMED FAILURES — CHECK

1. **Rooms that rename a closure.** Closure searched named: proof-theoretic
   reflection, meta-proofs, self-verification limits — the verifier that cannot
   produce `Q`. Atom hoped for named: one universal proof object for every `A`,
   checkable by a non-producing verifier. The closure's deciding question is new
   (universal vs schema was not banked), so the room legitimately ran; but the
   non-production seat is a rename of Run 1426's ZK shape and is not counted as
   reach. The closure is **spent on this pass**: schema/axiom/tower, no object.
   Re-opening it would be repetition; the next move is a different instrument.

2. **Anchor read too narrowly.** Currency matched to claim: *at-source citation*
   for the logical theorems (Raatikainen, Verbrugge, Aaronson, Oliveira, Razborov,
   Pich–Santhanam — each with author, venue, year); *encyclopedic citation*,
   labeled secondary, for Wikipedia's reflection article; *kernel* only where a
   kernel receipt exists (Run 1495's flattening toy, cited as a carried receipt,
   not re-derived); *figure line* for the Tether. No formal receipt demanded of
   a citation; no citation accepted as a formal receipt. The 404 URLs are marked
   NOT SEARCHED, never ABSENT.

3. **Inert vocabulary.** Every framework term used is tied to a figure and a
   step it decides: *bind the sought shape* (Fig 5 :65-66, QUESTION), *unbundle the
   union* (Fig 9 :54-58, D2), *the arrangement is the substance* (Fig 12 :5/:94,
   D2), *sequence/production bond* (Fig 12 :73/:79, D2), *non-producing verifier*
   (Fig 10 :42/:43-44/:84, D3), *per slot never averaged* (Fig 1 :19/:22, D4),
   *filter vs witness* (Fig 9 :60, D4), *two currencies* (Fig 12 :125-126, D4),
   *underivable vs unreachable* (Fig 8 :40-43, D5), *no top rung* (Fig 10 :67-69,
   D5), *more search at the same reach* (Fig 6 :49-50, D5/A=B), *metaframe*
   (Fig 8 :34-35, D1/D5). "Slot (ii)" and "slot (viii)" are bound terms from
   Run 1494, accruing residual. No term survives deletion without changing a
   verdict.

4. **Pricing that is descriptive.** No price is banked, because the first horn
   did not fire; this is recorded as UNPRICED with the five named factors and
   what would price them (a kernel receipt for `U`), in two currencies never
   summed (Fig 12 :125-126; Run 1493's kernel theorem). The one number quoted from
   the World — Vardanyan's Π⁰₂-completeness — is an internal classification, not
   a cost, and is not converted into one. No "only N" finite-band denominator is
   used; the class denominator and its source are stated at the census.

5. **Repetition as traction.** One loop per distinct question. This pass does
   **not** re-run Room A's technique/barrier loop (Run 1499), Room B's strict-
   strength loop (Run 1497), the ZK-shape loop (Run 1426) or the meta-mathematics
   closure (Automation Run 1); each is cited as a carried reference, not as new
   reach. The first-hand fetches (Raatikainen, Verbrugge, Wikipedia's reflection
   article, and the two SEP citation pages) are new provenance checks on the one
   deciding question. The A = B overlap is recorded, not "resolved" by choosing
   a side.

---

## THE NEXT PIECE

**INWARD (primary next piece — different content, not a frame name).** A
molecule over atoms we hold: extend the kernel-checked Flattening toy of
Run 1495 (`Q = Fin 3`, `A = Bool`, 8 oracles, 7 paths, the envelope list,
`toy_all_oracles`, the non-production condition) by a universal quantifier over
all oracles in the toy. Ask the exact shadow-test question at finite scale:
can ONE proof object certify `Q` for all eight oracles under a verifier that
cannot produce `Q`, or does the toy return one instance per oracle? This is an
instrument extension over held parts (Run 1499's INWARD suggestion), not an
import; its output is a finite-model definition and a measurement, not a frame
name. Denominator and source stated: 8 oracles, Run 1495's toy; a scale claim
beyond that denominator is not made. Reverser: a single toy object replacing
all eight instances under the non-production condition — which would be a
toy-scale witness for the universal-vs-schema distinction, not a P vs NP claim.

**No new OUTWARD room on this closure.** The shadow test failed and the closure
is spent; booking another pass at the same reach would be failure #5. The
two named follow-ups remain **named, not run here**: (i) the GCT coordinate
census (algebrization and bounded-relativization coordinates, NOT SEARCHED,
from Run 1499); (ii) Room F's effective/resource-bounded dimension frame,
separately registered at Run 1500 — its artifact is not touched by this room.
The two tracks return different content, as required.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
