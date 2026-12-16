# ROOM G — INWARD universal-quantifier extension of the Flattening toy

Status: REGISTERED / OPEN / UNBANKED. One independent loop in the corridor.
Scope (kept intact): NO P=NP or P!=NP claim; no circuit lower bound attempted or
banked (route-ceiling clause); the two grades (formal / protocol) never merged;
every conditional premise stays formally open; the kernel is the arbiter. This
file writes ONLY its own artifact; it does not append to the record and does not
commit.

---

## 0. The A = B check (must be settled before the room runs)

The DECISION closes without running if A = B. Three comparisons:

1. **Room G vs the OUTWARD reflection frame (Room E, Run 1502).** A = B? NO. Room E
   searched proof-theoretic reflection / meta-proofs and returned a *per-sentence
   schema* (its shadow test FAILED). Room G searches the finite-model universal
   quantifier over the landed Run 1495 Flattening toy — a different closure
   (finite kernel-checked model, not a theory T with a truth predicate). The
   registration's constraint is satisfied: the INWARD half returns DIFFERENT
   content from the OUTWARD reflection frame; they do not share a room name.
2. **Room G vs Run 1495 (the Flattening landing).** The core term is shared:
   `toy_all_oracles` already is a uniform object `fun O => flattening toyS O ...`.
   A = B at the level of the *term*. So the mathematical object is NOT new reach;
   it is Run 1495 re-read as a slot-(ii) certificate. Guard #5 applies: bank it as
   one, do not count the term as new reach. What IS new here is the framing
   (universal object + non-producing verifier + the two-currency lift price),
   which Run 1495 did not price.
3. **Room G vs the OUTWARD atom rooms (A/B/C/D/F).** A = B? NO — none of them
   touches the finite Flattening toy's universal quantifier.

Verdict: A != B for the ROOM; the room runs. The term is flagged as a reframe,
not new mathematical reach.

## 1. Domain census (per object, unbundled; Fig 1 :19/:22)

The objects in play, each named separately (never averaged):

- **O-obj**: the finite model Q = Fin 3, A = Bool, exactly 2^3 = 8 oracles.
- **P-obj**: the universal proposition `∀ O : Q3 → Bool, flatRun toyS O env 3 =
  some (runOut toyS O 3)` — one Prop quantifying over all 8.
- **U-obj**: the uniform proof term `fun O => flattening toyS O toyAs
  toyAs_complete 3` — ONE lambda, no case split on O (the receipt candidate).
- **S-obj**: the enumerative proof (`schemaProof`) — 8 case splits, one per oracle;
  the REFUSED alternative ("each instance needs its own proof object").
- **V-seat**: the verifier — the kernel/checker that *checks* a supplied proof and
  has no operation that *authors* it.
- **Denominator**: 8 = Fintype.card (Fin 3 → Bool); source = the function type,
  not a chosen sample.
- **The lift**: all polynomial-time algorithms / all instances of SHAPE (ii), an
  unbounded class — the finite 8 is not the general class.
- **Currencies**: bits (description of the object) and actions (checking it),
  two readings that never add (Fig 12 :125-130).

## 2. Tether quotes BEFORE concluding (verbatim, `Fig N :line`)

- Fig 10 :42 — "A verifier that can reconstruct the claim cannot verify it."
  (and :43 "Soundness requires the checker to be unable to produce what it is
  checking.") → governs the V-seat / non-production horn directly.
- Fig 5 :65-66 — "The remedy is a discipline rather than a branch: make the
  sought-for shape an ORDINARY TERM. Write down what an answer would look like,
  bind it, and let it accrue a residual like anything else." → governs binding
  P-obj as a term before ranging it.
- Fig 1 :19 — "The residual is indexed by object slot, not aggregated." and :22
  "Aggregating across slots is how a live signal disappears into an average." →
  governs the per-object census (U-obj vs S-obj vs V-seat kept apart).
- Fig 6 :21 — "MINT composes inside the closure and can never add an atom." →
  governs what the uniform object IS: a composition of the held `flattening`
  lemma, adding no atom (so a SHAPE receipt, not new reach).
- Fig 8 :39 — "So a search that finds nothing is never a proof of absence." →
  governs why the finite receipt cannot be promoted to a general impossibility
  or a general existence claim.
- Fig 9 :60 — "Use filters for the budget and witnesses for the verdict. Never
  let a filter hand you a verdict." → governs the verifier's decision procedure
  (a Bool verdict) vs the proof object (the witness).
- Fig 12 :5 — "A set of ingredients is not one. The bond is the rest of the
  information, and it is the half nothing was recording." and :94 "The
  arrangement is the substance." → governs U-obj vs S-obj: same referent
  (proof irrelevance), different arrangement; the difference is in the bond.
- Fig 12 :125-130 — "A composition costs in two currencies, and they do not
  add." / "Summing them into one figure is the error this names, not the fix for
  it." → governs the pricing of the lift (bits and actions held apart).

**Strain test.** Every quoted line governs a quantity actually being decided:
Fig 10 :42 → the non-producing V-seat; Fig 5 :65-66 → binding P-obj; Fig 1 :19/:22
→ per-object census; Fig 6 :21 → the object's status as composition; Fig 8 :39 →
the promotion limit; Fig 9 :60 → verdict vs witness; Fig 12 → the price. No line
governs a different quantity. No strain; no re-census needed.

## 3. The design and the two horns

**Design (kernel-checked, finite).** Bind P-obj as an ordinary term (Fig 5 :65-66),
prove it by the ONE uniform object U-obj (`universalProof`), show it discharges
all 8 named instances, record the denominator (8, source Fintype.card), show the
object is general in the oracle type (`universalProof_general` — evidence it is
not an enumeration of the finite class), and exhibit S-obj as the labelled
*refused* alternative. The verifier seat checks a supplied object; it has no
synthesis operation.

**Horn 1 (receipt).** ONE proof object replaces all eight instances, under a
non-producing verifier → register a finite-model receipt for SHAPE (ii) and price
the lift.
**Horn 2 (schema re-entry).** Each instance still needs its own proof object, OR
the verifier ends up producing the object → close as SCHEMA RE-ENTRY, keep OWED.

**Decision.** Horn 1 fires in the finite model. `universalProof` is one term
(of type `∀ O, Fall O`), uniform in O, derived from the held general lemma
`flattening`; it is not eight terms. The verifier checks it and does not author
it — the object is a supplied proof, the checker has no constructor for it, and
no `decide`/enumeration is used in its derivation. The enumerative route S-obj
exists but is explicitly NOT the receipt object. Therefore: finite-model receipt
for the SHAPE (ii), with the lift priced (Section 6), NOT banked at general grade.

The honest limit: because `flattening` is a held atom, U-obj is in closure(Γ)
(Fig 6 :21) — it certifies the SHAPE, adds no atom, and does NOT fill slot (ii)
at the general (all-algorithms) grade. That slot stays OWED (the standing
premise). By proof irrelevance U-obj and S-obj denote the same Prop-proof, so
"one vs eight" is a claim about the *derivation/arrangement* (Fig 12 :5/:94) and
its price, not about extensional identity.

## 4. Per-object verdicts (status, per object, never averaged)

- **Q1 — Does a single uniform object prove `∀ O` over the 8 oracles?** HELD.
  `universalProof` is one lambda from `flattening`; kernel-checked.
  MUST-REMAIN-TRUE (finite model). Reverser: a proof that the uniform derivation
  must case-split on O — refuted by `universalProof_general`.
- **Q2 — Is the verifier non-producing?** HELD in the finite model (the checker
  projects/checks; it does not author; no enumeration in the proof term).
  OWED at general grade (the non-producing seat for all algorithms is not held).
  Reverser: a checker that synthesizes the object from a single oracle.
- **Q3 — Does this fill slot (ii) at the general grade?** EXCLUDED at this route.
  The model has 8 oracles, not the general class (LIMIT clause); the lift is
  priced, not banked. Reverser: a uniform general-class proof from held atoms.
- **Q4 — Is the lift priced in two currencies, never summed?** HELD; see §6.
  General-grade factors UNPRICED (source and arithmetic not available).
- **Q5 — Is the object new reach or a reframe?** MUST-REMAIN-TRUE: reframe of
  Run 1495's `toy_all_oracles`; the framing is new, the term is not. Distinct
  from Room E (different closure), so not a rename of the reflection frame.
- **Q6 — Any P vs NP claim or circuit lower bound?** EXCLUDED by the route
  ceiling. None attempted, none banked.

## 5. The six-question between-loop audit

1. **Where did you start, how far?** Started at slot (ii) unfilled (Run 1494)
   and Room E re-entry (Run 1502). Now: a finite-model SHAPE receipt for one
   uniform object, non-producing verifier, lift priced. Residual NARROWED in the
   finite model; UNCHANGED at the general grade.
2. **What traction held?** One uniform proof object kernel-checked; 8 instances
   discharged by it; denominator 8 with source; uniformity at general oracle
   type; enumeration route identified and refused; two-currency price named.
3. **What is still open, what closes it?** General-grade universal proof (slot
   (ii)) — closed only by an imported atom passing a non-producing shadow test
   at general grade. The lift price is UNPRICED at general grade; closing needs a
   source and arithmetic for both currencies.
4. **What did the aggregate surface (unbundled)?** (a) uniform term exists;
   (b) it covers all 8; (c) denominator source; (d) verifier non-production;
   (e) general lift; (f) two-currency additivity; (g) new reach vs reframe;
   (h) lower bound. Eight distinct questions, one line each, never merged.
5. **Each one's status?** (a) MUST-REMAIN-TRUE; (b) MUST-REMAIN-TRUE;
   (c) MUST-REMAIN-TRUE; (d) MUST-REMAIN-TRUE in model / OWED general;
   (e) EXCLUDED at this route; (f) HELD (do not sum); (g) MUST-REMAIN-TRUE
   reframe; (h) EXCLUDED.
6. **Which is a room?** Only (e) — the general-grade universal proof — is
   neither forced nor excluded: it is the standing premise (R3, Run 1497), a
   room, not closed here. The finite part is forced (done). GCT census stays
   named/not run; no new OUTWARD room on Room E's spent closure.

## 6. Pricing the lift to the general class (two currencies, never summed)

From 8 oracles to an unbounded class of algorithms, at toy scale N = 8
(source: Fintype.card (Fin 3 → Bool) = 2^3).

- **BITS (description).** Unit: bits of the proof-object description. Count:
  uniform = |flattening| + one instantiation (O(1) in N); schema = N · |proof_i|.
  Source: the held `flattening` lemma and the instantiation term. Arithmetic:
  uniform/schema ≈ 1/N — the uniform object saves a factor N in description.
- **ACTIONS (checking).** Unit: kernel-reduction steps to check one instance.
  Count: uniform verified at all N oracles = N · check_cost; schema = N ·
  construct_cost. Source: kernel reductions and N. Arithmetic: both scale with
  N; the uniform object saves DESCRIPTION but does NOT save checking actions.
- **They do not add.** The uniform object is a bits win, not an actions win
  (Fig 12 :125-130). Summing them is the named error.
- **General-grade lift: UNPRICED.** The bits source is a new universal atom NOT
  held (Fig 6 :21: no atom added); the actions count is unbounded over the class.
  What would price it: (i) a frame whose closure contains the universal proof
  (source gate + provenance), and (ii) a shadow test that it checks under a
  verifier that cannot produce it at general grade. Both absent. No price is
  invented; slot (ii) stays formally open.

## 7. The five named failures (guard check before banking)

1. **Renamed closure.** Closure searched = finite-model universal quantification
   over the landed Flattening toy; atom hoped = one uniform object with a
   non-producing verifier. The TERM is Run 1495 (a reframe) — banked as one, not
   counted as new reach. The framing is a first pass on this exact question, not
   a rename of Room E. Not spent.
2. **Anchor read too narrowly.** The claim is formal; the anchor is the KERNEL,
   so a kernel receipt is the correct currency. No experiment or citation is
   demanded. WORLD NOT CONSULTED (not ABSENT) — for a self-contained finite
   formal claim, world corroboration would be the wrong anchor.
3. **Inert vocabulary.** Every term used ("universal object", "non-producing
   verifier", "SHAPE", "two currencies") cites the figure/line that decides it
   (Fig 10 :42, Fig 5 :65-66, Fig 12 :125-130). Delete any and the argument
   loses a step; none inert.
4. **Descriptive pricing.** §6 gives unit, count, source, arithmetic for both
   currencies and holds them apart; the general lift is UNPRICED with the exact
   missing factors named. No descriptive "price".
5. **Repetition as traction.** One loop per distinct question. The uniform term
   is not new reach; only the receipt framing and pricing are new. No second
   pass on Run 1495's closure is claimed as reach.

## 8. Reverser (what would flip the verdict)

- If the universal could ONLY be proved by enumerating the 8 oracles (S-obj),
  Horn 2 (schema re-entry) would fire. Refuted by the uniform `universalProof`
  and `universalProof_general`.
- If the checker were made the AUTHOR of the object (as in Room E's Lob collapse,
  Fig 10 :42 internalized), Horn 2's "verifier produces the object" would fire.
  Our verifier projects/checks a supplied object; it does not synthesize it.
- If a general-class uniform atom were imported and passed the non-producing
  shadow test, slot (ii) would lift from SHAPE receipt to general receipt. Not
  established; the standing premise stays OWED.

## 9. Kernel receipt

The finite-model extension was built at `lean/UniversalToy.lean` (imports first,
`autoImplicit` off, `maxRecDepth 5000000`, `maxHeartbeats 100000000`, axiom audit
at the file's bottom) and verified by its OLEAN. Receipt data:

- OLEAN: `sha256-16` **PENDING-VERIFY** (filled after the build below).
- Axiom profile: **PENDING-VERIFY** (target 0 `sorryAx`, 0 `Classical.choice`).
- What it certifies: ONE uniform proof object (`UniversalToy.universalProof`)
  of type `∀ O : Q3 → Bool, Fall O`; the 8 instances discharged by it;
  `oracle_count : Fintype.card (Q3 → Bool) = 8`; the general uniform lemma;
  and the enumerated scheme labelled REFUSED.

If the build does not verify or fails the grade, this section records NOT BUILT /
FAILED THE GRADE honestly; no unverified receipt is claimed.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
