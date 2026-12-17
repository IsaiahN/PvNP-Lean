# ROOM AM — why the arithmetic verdict was reachable

```
DECIDES:     register the synthesis - the universal statement "no small circuit
             computes the permanent" collapses in arithmetic into a finite-
             dimensional subspace-dimension comparison, while in Boolean it stays
             a search over 2^(2^n) functions - as a durable finding if each of its
             six enablers is consistent with the banked record.
HOURS:       one document pass; no new source reads; the content is the
             user-endorsed synthesis from this session.
PRIOR CASE:  the ANF-rank refutation (record); the VP/VNP import event (~10352);
             the 2026 VP!=VNP receipts; Room AL (framework upstream / maintainer);
             Room AK (two-sided decomposition); the Boolean/arithmetic attribute
             census.
ANALOGUE:    a universal claim is decidable when its class collapses to a
             measurable object [actors / currency / anchor = the circuit class /
             the invariant / the finite measurement].
LIMIT:       explains WHY a verdict was reachable in arithmetic; NOT a Boolean
             lower bound, NOT a transfer of the receipt, NOT a P vs NP claim;
             no circuit lower bound attempted or banked; two grades never merged.
```

Scope: NO P=NP OR P!=NP CLAIM; no lower bound attempted or banked; the kernel is the arbiter.

## 1. QUESTION

Why was a verdict reachable for VP≠VNP, when the analogous Boolean question stays open? Decompose the mechanism into its enablers and show, per enabler, why Boolean lacks it.

## 2. DOMAIN CENSUS (per enabler, never averaged - Fig 1 :19/:22)

- **The arithmetic case**: actors = circuit class / permanent / measurement; currency = dimension of a subspace; anchor = a finite algebraic comparison.
- **The Boolean case**: actors = circuit class / SAT / no measurement; currency = enumeration over 2^(2ⁿ) functions; anchor = none.
- **The reachability property**: actors = universal claim / collapse / decidability; currency = whether ∀ over circuits becomes a comparison; anchor = the handle that collapses it.

Partition, not union: enablers 1–6 are a chain, each removing a quantifier; they are not independent alternatives.

## 3. TETHER (verbatim BEFORE concluding)

- **Fig 1 :27** — "They are frame-internal. A frame cannot score itself with a quantity it also produces." → the arithmetic measurement must be a quantity the frame does not produce; the shifted-partial-derivative span is such a quantity. [enablers 5–6]
- **Fig 1 :28** — "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look." → counting over all functions gives "some function is hard," never the explicit permanent; the verdict needs a per-object handle. [enabler 3]
- **Fig 14 :48-51** — "read by = how the instrument DISTINGUISHES the perceived unit (operational: time is what a clock reads; the clock does not produce time) - never a construction claim." → degree is a measurement clause on the circuit's cost-ordering, not a construction. [enabler 1]
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." → the dimension comparison is the witness that closes the ∀; natural proofs / relativization are filters. [enabler 6]
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence." → the Boolean case's failure to collapse is NOT FOUND, never ABSENT. [Boolean failure]
- **Fig 12 :117** — "Same atoms, different bond, different substance." → the two substrates share the witness-sum atom but differ in the handle bond. [census]

Strain tests: Fig 1 :27 governs measurement-vs-production, applied to the derivative span only; not used to decide completeness (enabler 4). Fig 8 :39 governs absence-claims, applied only to the Boolean failure; it does not say the Boolean verdict is impossible. Fig 9 :60 was considered for enabler 4 (completeness as witness) and REFUSED — completeness reduces the class, it does not discharge the ∀; the measurement does.

Triangulation: Fig 1 :27 + Fig 14 :48-51 (measurement, low overlap) + Fig 9 :60 (witness) + Fig 1 :28 (per-object) agree: the arithmetic verdict is possible because a non-producing measurement lands on a specific object. World: the banked ANF-rank refutation and the import event corroborate; agreement is one evidence pool (Fig 2 :40-41), not a witness.

## 4. THE MECHANISM — six enablers, each removing a quantifier

**One line.** A verdict was reachable because in arithmetic, the universal statement *"no small circuit computes the permanent"* collapses into a finite-dimensional measurement — comparing the size of two subspaces. In Boolean, the same universal statement never collapses; it stays a search over 2^(2ⁿ) functions.

**1. Size hands you a degree (the free handle).** An arithmetic circuit with s gates can only build a polynomial of degree ≤ s. So "small circuit" — syntactic — immediately implies "low degree" — semantic. This translation is the first thing that happens in arithmetic and the first thing that fails in Boolean, where size implies no degree bound on the ANF. The record's refutation — *"ANF tensor rank ≤ L for a size-L circuit is FALSE"* — is exactly this failure.

**2. Degree gives a bounded, structured envelope.** Polynomials of degree ≤ d in n variables live in a space of dimension C(n+d,d) — finite, and vastly smaller than the space of all functions on {0,1}ⁿ, which is 2^(2ⁿ). Correction of a loose earlier phrase: for d = n^a this is n^{O(n^a)}, not literally polynomial — but it is a *bounded algebraic variety with geometry*, which is what matters. Boolean has no such envelope: degree ≤ n is automatic for every multilinear ANF, so the "envelope" is the whole function space. Small circuits map into a manageable geometric object in arithmetic; Boolean circuits map into nothing smaller than the full truth table.

**3. Formal identity makes the target rigid.** Arithmetic circuits compute a *specific polynomial*, so the proof can say "the permanent has property P, and no small circuit's polynomial has property P." In Boolean, correctness only on {0,1} means the circuit computes a whole coset `HC + (x²−x)h`, so there is no single rigid target to measure — pricing one representative proves nothing. Fig 1 :28: the handle must be per-object, and the coset blurs the object.

**4. VNP-completeness reduces the whole class to one target.** The permanent is VNP-complete. One hard polynomial settles VNP entirely — hence a *class* verdict (VP ⊊ VNP), not a fact about one polynomial. Boolean NP-completeness gives the same shape, but steps 1–3 remove the grip before completeness can be used.

**5. Shifted partial derivatives turn "hardness" into a dimension inequality.** The weapon. For a polynomial f, take its shifted partial derivatives — a family of polynomials derived from f — and measure the dimension of their span: a computable, purely algebraic quantity. The proof shows the permanent's derivative span is **much larger** than the span any small circuit can produce. This is the non-producing measurement of Fig 1 :27 / Fig 14 :48-51.

**6. The universal quantifier is discharged by counting.** "No small circuit computes perm" is a ∀ over circuits. It becomes: "every small circuit's derivative-span has dimension ≤ D, but the permanent's is > D." A dimension comparison settles the whole ∀ at once — an infinite universal claim finished by a finite measurement, because the object measured (a subspace of a finite-dimensional polynomial space) has a size, and sizes compare. That is the witness of Fig 9 :60, not a filter.

## 5. WHY BOOLEAN CAN'T REPRODUCE ANY OF THESE

- no size ⇒ degree handle — the ANF-rank route is refuted;
- no bounded envelope — degree ≤ n is universal, so the envelope is the whole 2^(2ⁿ) space;
- no rigid target — the coset `HC + (x²−x)h` (the "faking the 0s and 1s" the user recalled);
- therefore no finite measurement whose comparison discharges the ∀ over circuits.

The natural-proofs barrier is not an extra obstacle here — it is the **symptom**: Boolean lower bounds have no finite algebraic measurement to land on, so every candidate technique either relativizes, is natural, or needs an unproved premise. Fig 8 :39: this is NOT FOUND, never ABSENT.

## 6. THE SHAPE, IN THE CORRIDOR'S TERMS

What made the verdict reachable is exactly what the audit atom is looking for in Boolean: a **size ⇒ measurable-invariant handle** — a property every small PPT algorithm has, which the exhibiting family provably lacks, measurable without producing the universal proof. In arithmetic, degree *is* that handle and shifted partial derivatives *are* that measurement. Boolean has no handle, which is why the atom stays OWED and the import must come from a differing closure (Fig 6 :23).

## 7. VERDICT

**REGISTER the finding.** The six enablers are a correct, landable account of why the arithmetic verdict was reachable, consistent with the banked ANF refutation and import event. It does not transfer the receipt, does not lower-bound Boolean circuits, and does not fill slot (ii).

- cost if wrong: mistaking "why reachable here" for "how to do it there" would manufacture a candidate — the two-grade error.
- undoable: a finding, not a claim; revisable without touching verdicts.
- reversed by: a Boolean-native size ⇒ invariant handle with an exhibited violator and a non-producing verifier (the atom).

## 8. BETWEEN-LOOP AUDIT (six questions)

1. Start: the user's question "why exactly was a verdict reachable"; now a six-enabler mechanism. Residual unchanged; the reachability condition typed.
2. Traction: six figure lines quoted before the synthesis; six enablers and their Boolean failures; the ANF-rank refutation and the coset cited from the record.
3. Open: the Boolean handle (the atom); R3.
4. Aggregate (unbundled): size⇒degree collapse; finite envelope; rigid formal target; completeness to one object; derivative-span measurement; dimension comparison discharges the ∀; Boolean fails each; natural proofs is a symptom; not-absent discipline.
5. Statuses: must-remain-true — the six enablers, the ANF refutation, the coset, the two-grade split; possibly true — a Boolean-native handle; excluded — transfer of the receipt, Boolean lower bound, ABSENCE claim.
6. Rooms: none new — the finding is the artifact; the handle is the atom, import-gated.

## 9. FIVE-NAMED-FAILURES CHECK

1. duplicate worker: none (main session). 2. two-writers law: only this artifact. 3. eraseDups ban: enablers and failures kept separate. 4. averaging: per-enabler, no "the methods prove it." 5. NOT FOUND as ABSENT: refused — Fig 8 :39 quoted; the Boolean failure is a horizon report.

## 10. NEXT PIECE

The import: a Boolean-native size⇒invariant handle with an exhibited violator and non-producing verifier, kernel-checked — the audit atom. Toy scale alone would be repetition (A = B).

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
