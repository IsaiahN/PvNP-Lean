# ROOM BM — two invariant sets: nonexistence proofs and containment theorems

- DECIDES: bank two load-bearing syntheses from the user's recent exchanges — (SET A) the shared invariants of "search failed → proof of nonexistence" cases and their takeaway for the corridor; (SET B) the shared invariants of containment theorems (the user's six plus the corridor's seven) and their takeaway. Both are banked readings of already-cited material, NOT new claims.
- HOURS: one document pass; figure lines quoted verbatim BEFORE verdicts; no new web search.
- PRIOR CASE: Fig 5 :65-66, Fig 6 :21/:23, Fig 12 :117, Fig 9 :60, Fig 1 :27/:28, Fig 8 :39, Fig 10 :42; Rooms AI/AZ/AX/BF (barriers, symmetry of incompleteness, S→W bond, cross-field failure), Run 1560 (degree positive exemplar), Run 1494 (slot (ii)), Run 1515 (bridge split), Runs 1585/1586/1587 (PQC / tweaks / factor gap).
- ANALOGUE: a field guide with two tables — the anatomy of a proved absence, the anatomy of a containment criterion [actors / currency / anchor = the invariant / the case that exhibits it / the corridor gap].
- LIMIT: no P≠NP claim, no circuit lower bound (route ceiling), no collapse proof, two grades never merged; these are heuristics/constraints for import, NOT receipts; no kernel build.
- Closure searched: the shared structure of nonexistence proofs and containment theorems, and what it says about the corridor's gap.
- Atom hoped for: two banked invariant tables with takeaways, reusable as import filters.
- Status: WATSON document pass / BANKED at Run 1588 by the main session.

---

## 1. TETHER — verbatim, BEFORE any verdict

- **Fig 5 :65** — "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a…" → both sets below are ordinary terms describing the shape of a proof, not new branches.
- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom." → an invariant set can price what a container must supply; it cannot manufacture the atom.
- **Fig 6 :23** — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." → the reason domain-mismatched containment theorems do not transfer.
- **Fig 12 :117** — "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour." → Family B (physical confinement) is a barrier in costume; same atoms, different bond.
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." → an invariant table is a filter; the object still needs a witness.
- **Fig 1 :28** — "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look." → both sets are applied per case, never averaged into "proofs work by search."
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence." → the governing line of SET A: search becomes proof only with a second ingredient.
- **Fig 10 :42** — "A verifier that can reconstruct the claim cannot verify it." → the witness in a containment theorem is non-producing (SET B invariant 5).

**Strain tests.** Fig 1 :28 governs self-scoring measurement, not "case studies are useless" — applied per case, no strain. Fig 6 :21 governs mintability, not "containment theorems cannot exist" — refused as overreach. Fig 8 :39 governs verdict status, not "no absence is ever proved" — refused; the exhaustive cases have the added ingredient. Fig 12 :117 governs bond-vs-atoms — used to separate Family A from Family B, not to merge them.

---

## 2. SET A — invariants of "search → proved nonexistence"

The honest premise: **a search that finds nothing has never, by itself, been a proof of absence.** It becomes one only when paired with a second ingredient showing the search was *complete* — exhaustive, certified, structural, or measure-1. Name of the game: **search + completeness argument.**

### The six invariants

1. **A bounded (more precisely: well-founded) arena.** The alleged counterexample must be forced into a space with no infinite regress — finite configurations (order-10 plane, four-color), a terminating computation (decision procedures), a well-founded order (infinite descent, Noetherian rings), a finite-measure exceptional set (measure arguments), a finite combinatorial parameter (AC⁰ degree). Without this, there is nothing to exhaust. (Infinite descent fits the schema with finiteness replaced by well-ordering; the algebraic analogue is a Noetherian/ACC condition — Gröbner termination.)
2. **A containment theorem, not just an exclusion bound.** The decisive one. You must prove *"if the object exists, it lives inside this arena."* Order-10: every plane of order 10 must realize one of the enumerated configurations. Four-color: every minimal counterexample contains a reducible configuration. Descent: every solution yields a smaller one. Exclusion results (no odd perfect number with 3–5 prime factors; none below 10^N) shrink the region but leave it **infinite** — search can raise lower bounds forever without converging.
3. **A reduction/transfer implication carrying the problem into the arena.** Existence of target ⇒ existence of a smaller/finite/certified object. This is Run 1515's transfer-bridge currency (validity-only, kernel-checkable), the load-bearing step; finiteness alone is useless without the implication.
4. **A cheap local certificate checked at the end.** Reducibility of each configuration (4CT, order-10), Nullstellensatz / SAT-UNSAT proof, the smaller solution (descent), the degree bound (AC⁰). In a *nonexistence* proof the witness is a certificate **of impossibility**, not a witness for the object — which is why the corridor's W must be non-producing (slot viii).
5. **An invariant preserved or strictly decreased by the reduction.** Being a minimal counterexample (4CT), the equation's solution property (descent), the approximation ratio / measure (circuit bounds). Same bridge, wrong invariant → no proof (Fig 12 :117: same atoms, different bond).
6. **Minimality / extremal anchoring.** Assume a *minimal* counterexample (or least solution, or largest prime factor) — the well-founded anchor that makes invariants 3 and 5 compose.

### Mapping

| Case | Arena (1) | Containment (2) | Bridge (3) | Certificate (4) | Invariant (5) |
|---|---|---|---|---|---|
| Order-10 plane | finite configs | unavoidable-set theorem | existence ⇒ config | per-config check | plane structure |
| Four-color | finite unavoidable set | minimality theorem | minimal counterexample ⇒ reducible config | reducibility check | 4-colorability |
| Descent | ℕ (well-founded) | every solution ⇒ smaller | constructive step | smaller solution | equation solved |
| Decision procedure | terminating run | correctness of algorithm | compute | YES/NO | truth |
| Nullstellensatz / UNSAT | finite certificate | iff (complete certificate system) | unsat ⇒ certificate | check the proof | satisfiability |
| Measure / counting | null / thin set | measure-1 theorem | — | measure bound | measure |
| No-go (Bell, cloning, barriers) | axiom system | derivability | assume property ⇒ contradiction | derivation | consistency |
| Effective bounds + check | finite range | explicit upper bound | solution < B | check below B | solution property |
| Parity ∉ AC⁰ | degree / Fourier | switching lemma | small circuit ⇒ low degree | degree bound | degree |

**Odd perfect numbers fail exactly at invariant 2**: bounded-away region (1), necessary conditions (3/5), but no containment into a finite arena. That single missing invariant is the whole difference between "search raised the bound" and "nonexistence proved."

### SET A takeaway — the corridor's position

The corridor currently has invariants **1, 3, 4, 5, 6 at TOY grade** — finite-model receipts (`UniversalToy` schema refusal, `ZkShapeSpec.no_separating_f`, `no_faithful_scalarization`), transfer bridges (Run 1515), well-founded finite enumerations. What it **lacks at general grade is invariant 2 — a containment theorem**:
- **Arithmetic has it** (Run 1560): size ⇒ degree ≤ s ⇒ C(n+d,d) finite envelope ⇒ dimension inequality with the permanent as a cheap witness — a textbook instance of all six invariants.
- **Boolean does not**: no size-respecting law puts every poly-time algorithm into a bounded ordered space, so the search space stays unbounded — the S→W bond (AX 1571) is the statement that invariant 2 is missing.
- The corridor's barriers, five-attribute filter, and closure sweeps are **exclusion results** (odd-perfect-number regime): they rule out technique classes and candidate genera but leave the general-grade space infinite. They are invariant-5/6 successes applied to *methods*, not containment for the *target*.

The atom would be the containment theorem moving the Boolean search from the "odd perfect numbers" regime into the "projective plane of order 10" regime: a proved implication from "a PPT algorithm violating Q exists" into a finite/checkable arena with a cheap non-producing certificate. This is another way of saying slot (ii) is the premise itself, and why search alone cannot fill it.

---

## 3. SET B — invariants of containment theorems

The user's six additions split into two families:
- **Family A — characterization theorems ("containment ⇔ finite witness"):** symbolic-power containment (Seceleanu: `I^(m) ⊆ I^r` ⇔ a local-cohomology map is zero; symmetric-ideal complete criterion), Chandra–Merlin (1977) conjunctive-query containment (`Q₁ ⊆ Q₂` ⇔ ∃ homomorphism `Q₂ → Q₁`; NP-complete check), Freiman 3k−4 (small doubling `|A+A| < 3|A|−4` ⇒ `A` in an AP of length `≤ |A+A|−|A|+1`).
- **Family B — confinement/barrier theorems ("cannot escape"):** Israel's trapped-surface confinement (1986), gauge–Higgs transfer (confinement in `Z(G)` ⇒ confinement in `G` Higgs theory), Gribov-region confinement (Lyapunov function diverging at the boundary). Family B is invariant 6 of SET A / invariant 6 below in physical costume — no-go/barrier, not a new kind of containment (Fig 12 :117: same atoms, different bond).

Screening status (checked against record/method/registrations this run): Seceleanu / symbolic power / local cohomology / Merlin / query containment / 3k−4 / arithmetic progression / Israel / trapped surface / Gribov / gauge-Higgs / Z(G) / "containment theorem" = **NEW**; Chandra / Datalog / Freiman / confinement / Lyapunov = **screened earlier** (different context — do not re-count as reach).

### The seven invariants

1. **∀ collapses to ∃ — the degree-style measurement.** Query containment is ∀ over all databases ⇔ ∃ one homomorphism; symbolic-power containment ⇔ ∃ one zero map; Freiman: a numeric condition forces containment in one structured object (an AP). This is exactly the corridor's degree mechanism: ∀ over inputs collapses to one comparable measurement. **Slot (ii) is precisely the refusal of this collapse for PPT.**
2. **Arrow reversal.** `Q₁ ⊆ Q₂` iff a homomorphism `Q₂ → Q₁` — the witness runs *backwards* relative to the claim. Run 1515: one-way suffices, IFF over-specifies; see also Galois connections / adjunctions.
3. **The containing object is lower-dimensional / structurally simpler.** AP (1-D) vs arbitrary set; finite model vs arbitrary model; homomorphism (finite) vs all databases; ordinary power vs symbolic power. Invariant 1 of SET A — the container is cheaper to describe.
4. **A local/numeric condition forces global structure.** Freiman `|A+A|` small ⇒ global AP; Ramsey `n ≥ R(s,t)`; degree `≤ s` ⇒ bounded envelope; Israel local trapping ⇒ global seal; Gribov local boundary divergence ⇒ global confinement. The "slide rule" (Fig 3): a cheap local reading determines the far end.
5. **The criterion is effective — a finite checkable witness.** Seceleanu finite-dimensional test; Datalog NP-complete check; Nullstellensatz certificates; wqo finite bases. Corridor W — note Datalog's containment problem is NP-complete: the witness is checkable, not freely findable (PASS-1: certificate ≠ expensive min). Fig 10 :42: a non-producing verifier.
6. **A barrier / preservation law forbidding escape.** Gribov Lyapunov divergence, Israel trapped surface, gauge–Higgs transfer, plus BGS / natural proofs / algebrization — "the object cannot leave the arena / the technique cannot reach the target."
7. **One-way transfer between domains.** Gauge–Higgs explicit: simpler theory ⇒ complex theory. Run 1515: validity-only, one-way suffices, frame-independence not required.

### Mapping

| Case | ∀→∃ (1) | Arrow reversal (2) | Lower-dim container (3) | Local→global (4) | Effective witness (5) | Barrier (6) | Transfer (7) |
|---|---|---|---|---|---|---|---|
| Symbolic powers | ✓ zero map | ✓ | ✓ ordinary power | — | ✓ finite-dim | — | — |
| Datalog | ✓ homomorphism | ✓✓ | ✓ finite structure | — | ✓ NP check | ✓ preserved | — |
| Freiman | ✓ one AP | — | ✓ 1-D AP | ✓✓ | ✓ explicit length | — | — |
| Israel | ✓ seal | — | ✓ 2-surface | ✓✓ | — | ✓✓ trapped | — |
| Gauge–Higgs | ✓ confinement | — | ✓ simpler theory | — | — | ✓ | ✓✓ |
| Gribov | ✓ Lyapunov | — | ✓ barrier fn | ✓✓ | ✓ Lyapunov | ✓✓ | — |
| Nullstellensatz | ✓ certificate | ✓ | ✓ finite cert | — | ✓✓ | — | — |
| Finite/small model | ✓ model | — | ✓ finite model | — | ✓✓ | — | — |
| Hasse–Minkowski | ✓ local sols | — | ✓ local fields | ✓✓ | ✓ decidable local | — | — |
| Degree (positive exemplar) | ✓✓ dimension | ✓ dual | ✓ C(n+d,d) | ✓✓ | ✓ derivative | ✓ | — |

Every row has invariant 1 — the load-bearing commonality.

### SET B takeaway — why none transfers to PPT

The user's "why it doesn't work" notes all say *domain mismatch* — ideals, finite structures, integer sets, spacetimes, lattices, not "all PPT algorithms." The invariants show why that mismatch is fatal, not cosmetic: all these criteria live in categories with a **well-behaved containment relation** — decidable (query containment), finitely characterizable (symbolic powers, local-global), or forced by metric/geometric structure (Freiman, confinement). PPT algorithms have no such relation: **Rice's theorem says every nontrivial semantic property of programs is undecidable.** So a Chandra–Merlin-style "universal property Q over all PPT ⇔ ∃ finite witness" criterion **cannot exist** for arbitrary programs. That is the structural reason the corridor's Q must be *proved universal but not criterion-decidable*, and why correct-analogue searches keep landing on restricted classes (TC⁰, AC⁰[p], depth-restricted Tal) instead of general PPT.

This reconciles earlier areas: Room AI's "no intrinsic law of poly-time" and Room I's "unitarity forbids physical hiding" are the same wall — containers exist in rigid domains, program space has no comparable invariant; Room BF's "missing object is the bond, symmetry of incompleteness" is Family-B behavior — barriers and containers exist separately but the general-grade composition is absent.

**What a PPT containment theorem would need** (by the invariants): a relation `⊑` on PPT algorithms with (1) a ∀→∃ collapse to a finite witness, (2) arrow reversal, (3) a lower-dimensional container, (4) a local law forcing it, (5) an effective check, (6) a barrier law, (7) one-way transfer. No opened source supplies this for general PPT, and Rice's theorem says the criterion form (1)+(5) is impossible in full generality. So slot (ii) cannot be filled by a Datalog-like characterization; it needs a *proved* universal property whose witness is non-producing and whose premise is exhibited — which is why the atom stays OWED and the route ceiling holds.

---

## 4. USE AS IMPORT FILTERS

- **SET A** asks of any claimed nonexistence result: is there a bounded/well-founded arena, a containment (not merely exclusion), a transfer implication, a cheap certificate of impossibility, a preserved invariant, and a minimality anchor? If any is missing, it is "odd perfect numbers," not "order 10."
- **SET B** asks of any claimed containment theorem: where is the ∀→∃ collapse, the arrow reversal, the lower-dimensional container, the local→global law, the effective witness, the barrier, the one-way transfer? If the domain is not a rigid category, Rice's obstruction applies.
- Both are **filters for the budget, not verdicts** (Fig 9 :60): passing all invariants still leaves the object to be found and kernel-checked.

## 5. SIX-QUESTION AUDIT

1. **Where did you start, how far?** Started from two chat syntheses; now both are ordinary terms with invariant tables, mapping tables, and takeaways — banked, not re-derived. **Narrowed** (the corridor's gap is named precisely: general-grade invariant 2).
2. **Traction:** Fig-quoted before verdicts; SET A's six invariants + mapping + the odd-perfect-number failure; SET B's seven invariants + mapping + Family A/B split + Rice obstruction; screening status of the user's six additions recorded.
3. **Still open:** a general-grade containment for PPT (invariant 2 / slot ii); no source supplies it; Rice blocks the criterion form.
4. **Aggregate (unbundled):** (a) search ≠ proof; (b) finiteness ≠ containment; (c) transfer implication load-bearing; (d) certificate of impossibility non-producing; (e) invariant must be preserved; (f) minimality anchors; (g) ∀→∃ collapse is degree's mechanism; (h) arrow reversal; (i) lower-dim container; (j) local→global; (k) effective witness; (l) barrier; (m) one-way transfer; (n) domain rigidity explains non-transfer.
5. **Statuses:** *must remain true* — all banked rows, route ceiling, two grades, the screening status; *possibly true* — a PPT containment relation exists but is not opened; *excluded* — Datalog-style decidable criterion for all PPT (Rice), criterion-decidable slot (ii).
6. **Which is a room?** None new — this room banks the two syntheses; the open question (PPT containment) is the standing atom, not a new closure. Forced ones done, excluded ones closed.

## 6. FIVE-FAILURES CHECK

1. **Rename a closure?** No — the two sets organize material from distinct exchanges; no loop re-run.
2. **Anchor read too narrowly?** Figures quoted verbatim; claims cited from earlier opened sources; world grounding kept.
3. **Inert vocabulary?** Every invariant names the case that exhibits it; deletable terms removed.
4. **Pricing descriptive?** No prices claimed — these are structural constraints, explicitly filters not receipts.
5. **Repetition as traction?** Family B is explicitly identified as invariant 6 in costume; screened terms not re-counted.

## 7. NEXT PIECE

No new room. The two invariant sets are reusable import filters; the standing open object remains the general-grade containment / slot (ii). The one untested Family-A candidate (finite/small-model property as a size-respecting PPT container) is named as a possible future room, not opened here.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO COLLAPSE PROOF. TWO GRADES NEVER MERGED. THE KERNEL IS THE ARBITER.
