# ROOM BB — pricing the two currencies for a general-grade universal Q

```
DECIDES: WATSON pass on the audit atom's standing requirement that BOTH CURRENCIES BE PRICED (Run 1494 slot grammar; Room AZ 1573 found both branches of P/poly vs NC fail here; Room BA 1574's verifier-seat landing priced neither). The two-currencies theorem (Run 1493, TwoCurrencies) proves NO faithful scalarization of the product order exists - so "priced" means naming, for EACH coordinate, a unit, count, source of every factor, and arithmetic, NEVER a sum. (a) BITS: where does the description of the exhibited family f come from, in what unit (Kt/K description complexity of the family, length of the distinguishing fingerprint, seed/key length), and can it be bounded independent of the universal Q? (b) ACTIONS: what is the verifier's check-cost, in what unit, over the UNBOUNDED class of PPT algorithms - can it be finite/bounded while Q is universal? Test against the banked landings [ComposedInstrumentToy, Q over 8 oracles; FacsimileBank; VerifierSeatToy - fingerprint length 8 bits, check = one equality; the class it ranges over]. If a coordinate is named for BOTH currencies with unit/count/source/arithmetic and no sum -> PRICED with the honest grade; if none -> CURRENCIES-UNPRICED-IN-OPENED-SOURCES with the precise obstruction per coordinate, atom OWED, NOT FOUND never ABSENT. A = B -> do not run it.
HOURS: one document pass; banked rows + opened sources; web reads marked NOT SEARCHED on failure.
PRIOR CASE: Room AZ 1573 [both currencies fail in both branches]; TwoCurrencies Run 1493 [no faithful scalarization]; Room BA 1574 [VerifierSeatToy priced neither]; Room AM 1560 [degree gave a BIT-style size bound, Boolean actions unpriced]; Fig 12 :125-130, Fig 1 :27/:28, Fig 9 :60.
ANALOGUE: a price tag with unit and count on two incommensurable axes, never one total (Fig 12).
LIMIT: no P!=NP claim, no circuit lower bound, no route-ceiling breach; a price is descriptive-until-measured (five-failures guard #4); two grades never merged; no kernel build in this room.
```

Status: WATSON pass / REGISTERED / OPEN / UNBANKED. This file writes only its own artifact; it appends nothing to the record, builds nothing, commits nothing. Scope: NO P=NP or P≠NP claim; NO circuit lower bound attempted or banked (route ceiling); the two grades (finite-model receipt / general-grade slot) are never merged; NOT FOUND is never ABSENT; the kernel is the arbiter.

---

## 0. Runs recorded (carried, not re-derived)

- **Run 1493 — `lean/TwoCurrencies.lean`.** `Cost := Nat × Nat` [bits, actions], `costAdd` per coordinate, Pareto order a provable partial order and provably **not total** (`not_total`, witnesses `(2,0)`/`(0,1)`), and `no_faithful_scalarization`: no function whatsoever is strictly faithful to both coordinate orders (sum, max, lex all instances of `IsScalarization`). Crucially, the file's own NAMED GAP (a) records: *"the bit counts are STIPULATED description lengths … the scan's ACTION count is computed by a real recursion; its bit count is not"* — the only kernel-checked two-currency receipt stipulates the bits coordinate and computes the actions coordinate.
- **Run 1494 — `papers/the_answer_shape_bound.md`.** `SHAPE(Q,f)` eight slots; seven constrained, exactly one unfilled — (ii) the universal, PROVED Q, with (iii) its witness-side twin. Slot (vi) ACTION CURRENCY is HELD as a reading, supported in part by 1493.
- **Run 1573 — `papers/room_az_counterfactual_nc.md`.** Both branches of P/poly vs NC fail the both-currencies requirement: TRUE prices description bits p(s) but leaves the violating action unpriced; FALSE prices the proof action but leaves the all-PPT handle's bits unpriced. The Atserias–Müller distinguisher is banked as an **isomer** for the bridge-side non-producing-verifier slot only.
- **Run 1574 — `lean/VerifierSeatToy.lean` (OLEAN 7F21EF1D373BCCB7).** Finite-grade non-producing verifier landed: candidate = 8-bit string, fingerprint = 4 retained bits, check = one equality; soundness + collision + far-apart-differ + capstone clean, 0 sorryAx. **TOY grade stamped; seat only, not the atom; it priced neither currency** (no unit/count/source/arithmetic was assigned to the 4 bits or to the one equality). This room assigns those prices and tests their lift.

---

## 1. QUESTION

Two coordinates, priced per object, never averaged (Fig 1 :28). The object is a *general-grade universal Q* — a proved `∀ A ∈ PPT, Q(A)` violated by a fixed exhibited `f`, checked by a verifier that cannot produce Q. The standing requirement is that BOTH coordinates of the cost pair `(bits, actions)` be priced for **that** object.

- **(a) BITS.** Where does the description of the exhibited family `f` come from, in what unit, with what count, source and arithmetic? Candidates: (i) Kt/K description complexity of `f`; (ii) the Atserias–Müller distinguishing fingerprint length (the VerifierSeatToy retained print); (iii) seed/key length; (iv) circuit description length; (v) the Flattening description-bit debt. Can any bit-cost be bounded *independent of* the universal Q, or is it entangled with Q?
- **(b) ACTIONS.** What is the verifier's check-cost, in what unit, over the **unbounded** class of PPT algorithms? Can it be finite/bounded while Q is universal, or does universality force unbounded check-cost?

**STUCK AT: the grade of the quantifier domain.** Every banked landing prices both coordinates only where the quantified class is FINITE (8 oracles / 256 candidates / 11 capstones). The audit atom's Q is over ALL PPT. A reading taken before the two domains are distinguished is a reading of nothing (Fig 3 :20-23, carried from the parent rooms). The decision is whether a finite-grade price *lifts*, not whether the toy price is correct.

**A = B check.** This room prices coordinates; Room AZ mapped counterfactual branches, Room BA built a seat, Run 1493 proved no faithful scalarization, Run 1494 bounded the answer shape. None assigned a unit/count/source/arithmetic to a coordinate and tested its general-grade lift. A ≠ B; repetition watched in §9.5.

---

## 2. DOMAIN CENSUS (per coordinate; actors / currency / anchor; never averaged)

### 2.1 Coordinate (a) — BITS

| object | actors | currency | anchor |
|---|---|---|---|
| B1 Kt/K description complexity of `f` | the exhibited family `f` / its text / the compressor | bits of description K(f) or Kt(f) | subadditivity K(x,y) ≤ K(x)+K(y)+O(1) |
| B2 distinguishing fingerprint (Atserias–Müller / VerifierSeatToy) | far-apart strings / distinguisher matrix D / retained positions | bits of print: 4 (toy) or ≤ 10·r(n)·log m(n) (source) | counting compression 2⁸→2⁴ (toy); far-apart-differ (source) |
| B3 seed / key length | key generation / a keyed family | bits of seed | PRG/PRF security parameter |
| B4 circuit description length | circuit C computing `f` / gate list | bits of \|C\| | additive gate count |
| B5 Flattening description-bit debt | adaptive schedule / envelope / flattened run | description bits σ ≥ C′·ℓ | Run 1495, whatever the schedule |

**R's arity** for this coordinate: five named candidates; each must state unit, count, source of every factor, arithmetic, and grade. **R's symmetry:** a description is produced by someone (the search exhibits `f`); a fingerprint is checked (not authored); these are different bonds (Fig 12 :117). **R's scale:** finite print vs general-grade `f` never merged.

### 2.2 Coordinate (b) — ACTIONS

| object | actors | currency | anchor |
|---|---|---|---|
| A1 verifier equality check (VerifierSeatToy) | verifier / claimed (candidate, print) pair | 1 equality of 4-bit strings = O(1) actions | `verify x fp := decide (fingerprint x = fp)` |
| A2 verifier application (ComposedInstrumentToy) | verifier / supplied universal object / class member | 1 application `p i` = O(1) actions | `verifierCheckUniversal p i := p i` |
| A3 verifier type-check (FacsimileBank) | kernel / 11 stored capstones | 1 type-check of a stored `True` | `facsimileBank : True` |
| A4 adaptive check-cost (Run 1475/1495) | adaptive path count / flattening envelope | actions spent, debt in bits | adaptivity spends ACTIONS; flattening pays in BITS |
| A5 general-grade uniform bound | verifier / arbitrary A ∈ PPT | claimed uniform bound B on check-cost | soundness + non-production (Fig 10 :42) |

**Order by dependency (Fig 3 :20-23):** fix the cost-pair grammar (Run 1493) and the two grades before pricing B1–B5 and A1–A5; only then ask whether a price lifts. A lift verdict read at the toy grade is a reading of nothing for the atom.

---

## 3. TETHER (verbatim BEFORE any verdict — quoted here, applied in §5/§6)

### 3.1 Required lines, verbatim

- **Fig 12 :125-130**, verbatim:
  - :125 — "A composition costs in two currencies, and they do not add."
  - :126 — "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them"
  - :127 — "and will not notice the shortfall. It proposes arrangements it cannot afford to test, and the budget is what decides how much of the space is reached at all."
  - :128 — "The two readings come apart in both directions. A long chain of cheap parts is expensive to describe and may cost one action to refute. A short arrangement"
  - :129 — "over a costly operand is cheap to state and may take a whole budget to settle. Neither figure predicts the other, so both are read or the choice is made blind."
  - :130 — "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."
- **Fig 1 :27** — "They are frame-internal. A frame cannot score itself with a quantity it also produces." → Kt/K complexity of `f`, circuit min, and "minimum depth" are quantities the exhibiting frame also produces: self-scoring.
- **Fig 1 :28** — "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look." → price the exhibit `f` and the verifier's check per object, not the class average.
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." → the toy bit-count and the O(1) equality are descriptive prices (filters on the toy); they cannot hand the general-grade verdict.
- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom." → composing the banked toy receipts cannot mint the general-grade priced coordinate; the lift is a new grade, not a longer composition.
- **Fig 6 :23** — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." → the general-grade priced coordinate must be imported from a frame whose ∀ is already all-PPT; the finite-model closure does not contain it.
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence." → no priced coordinate found in opened sources is NOT FOUND, never ABSENT.

### 3.2 Supporting lines (verbatim)

- **Fig 10 :42** — "A verifier that can reconstruct the claim cannot verify it." → the general-grade verifier cannot author `f` or `Q(A)`; this is the load-bearing constraint on ACTIONS A5.
- **Fig 12 :117** — "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour." → the 4-bit print and the ≤10·r·log m print share atoms but differ in bond (finite ∀ vs sparse-NP ∀ vs all-PPT ∀).
- **Fig 12 :42-43** — "(k+1)·log₂(|atoms|+1) + (k−1)·log₂(|bonds|)" / "one bond type costs nothing; seven cost 2.8 bits each" → a worked bit-price with unit/count/source/arithmetic at a finite grade; an existence proof for "a bit can be priced," not the atom.

### 3.3 Strain tests (a line governing a different quantity forces re-census; none did)

- Fig 12 :125-130 governs the two incommensurable axes; applied to every B*/A* price. Refused as "one number suffices" — the whole point of Run 1493 is that no faithful sum exists. No strain.
- Fig 1 :27 governs measurement-vs-production; applied only to B1/B4 (self-scoring descriptions) and to A5 (a bounded view that would author the distinction it checks). Refused as "all description complexity is useless" — it kills *self-produced* descriptions, not a sourced fingerprint. No strain.
- Fig 1 :28 governs per-object vs average; applied to the exhibit and the verifier check, not to class-level p(s). Refused as "toy prices are invalid" — they are valid at their grade; the question is lift. No strain.
- Fig 9 :60 governs witness-vs-filter; applied to the descriptive toy prices. Refused as "descriptive prices are worthless" — they are honest descriptors at toy grade (guard #4), just not receipts. No strain.
- Fig 6 :21/:23 govern mint-vs-import; applied to the lift question. Refused as "the lift is impossible" — the lines say this pass cannot compose it; an import remains available. No strain.
- Fig 8 :39 governs absence-claims; applied only to verdict epistemic status. Refused as "no price exists anywhere." No strain.

**Triangulation:** Fig 12 (two currencies, bond price) + Fig 1 (non-self-scoring, per-object) + Fig 9 (witness/filter) + Fig 6 (mint/import) + Fig 8 (search≠absence) + Fig 10 (non-production) — six lines, low overlap, all governing quantities actually decided here. World only corroborates (Fig 2 :40-41); a source quote never flips a figure verdict.

---

## 4. WORLD (secondary — opened sources with author / venue / year + verbatim quotes)

### 4.0 Honesty clause — fetch status

- **Web read succeeded this pass.** Atserias–Müller full text opened at `https://ar5iv.labs.arxiv.org/html/2503.24061`, lines 1–968 of 1854 (the Definition 7, Theorem 8, Theorem 17, Definition 18, Lemma 19, §1.1, §1.4 passages needed here all fall in the opened portion). **The remainder (lines 969–1854) is NOT SEARCHED at body grade, never ABSENT.** The opened source resolves to an **arXiv preprint (cs.CC)**; publication venue NOT SEARCHED, never ABSENT.
- **Aaronson survey**: quoted here only through the banked opening of Room AZ 1573 (its direct PDF fetch failed there — `Unsupported fetched file content type: application/pdf` → NOT SEARCHED at direct-body grade, never ABSENT). No new fetch attempted this pass; no new failure to mark.
- **Kernel receipts** (`TwoCurrencies.lean`, `VerifierSeatToy.lean`, `ComposedInstrumentToy.lean`, `FacsimileBank.lean`) were opened directly this pass from the local `PvNP-Lean/lean/` tree — primary objects, quoted verbatim in §0 and §6.

### 4.1 The fingerprint bit-cost — Albert Atserias & Moritz Müller

**Albert Atserias (Universitat Politècnica de Catalunya; Centre de Recerca Matemàtica) and Moritz Müller (Universität Passau), "Simple general magnification of circuit lower bounds," arXiv:2503.24061 [cs.CC], v1 31 March 2025, v2 21 June 2025 (DOI 10.48550/arXiv.2503.24061).** Verbatim from the full text opened this pass:

- §1.4: "Thus, the core of magnification is compression."
- "The crucial step is an efficient hash of YES instances of Q to very short fingerprints, a set in 𝖭𝖯."
- **Definition 18 (the kernel):** "k(x,u) := ⟨n,u,b₁,…,b_{r(n)}⟩ where b_j = (xD)_{u_j}" and "k(x,u) is a binary string of length independent of x and at most **10 r(n) log m(n)**."
- **Theorem 8:** "There is an algorithm that given n∈ℕ computes in time polynomial in n for some m≤n⁷ an (n,m,n^{−ε},1/8)-distinguisher of weight ≤⌈2n^ε⌉."
- **Theorem 17 (strongly explicit):** "m ≤ n¹¹" and "weight ≤ 8 log(2n)/ε."
- "each bit of the fingerprint is the XOR of ⌈2n^ε⌉ many input bits, so computed by a formula of size O(n^{2ε})."
- **Lemma 19:** "(a) if x∈Q, then Pr[k(x,𝒖)∈K]=1; (b) if x is a NO instance of ε-Q, then Pr[k(x,𝒖)∈K] ≤ 2^q(1−δ)^r."
- **Lemma 20:** "If Q∈𝖭𝖯, then K∈𝖭𝖯" — by "guess x∈{0,1}^n and verify x∈Q in nondeterministic time."

**Priced reading (corroboration only).** Here at last is a bit-cost with all four required parts: **unit** = bits; **count** = ≤ 10·r(n)·log m(n); **source of every factor** = matrix D (computed in poly time, Thm 8), r sampled positions, m columns (≤ n⁷); **arithmetic** = the length bound and the XOR-of-⌈2n^ε⌉-input-bits formula size. But it is priced for a ∀ over *instances of a sparse NP language Q*, and K∈NP **guesses x** (Lemma 20 proof) — partial production, not a deterministic non-producing verifier. Its terminus is a circuit lower bound (route ceiling). This is exactly the Room AZ isomer: priced at its own grade, not liftable to the all-PPT audit atom. Quoted, priced, NOT banked.

### 4.2 The finite-grade landings (kernel receipts, opened this pass)

- **`VerifierSeatToy.lean` (Run 1574):** "A candidate: a bit string of length 8" (`abbrev Cand := Fin 8 → Bool`); "A fingerprint: a bit string of length 4" (`abbrev Fp := Fin 4 → Bool`); "The fingerprint keeps the first 4 positions … compressing 256 candidates into 16 prints." Check: `decide (fingerprint x = fp)` — one equality. Grade stamped: "TOY / finite model … NOT the general-grade audit atom, NOT slot (ii)."
- **`ComposedInstrumentToy.lean` (Run 1553):** `qUniversal : ∀ i : Fin 8, Q (honestMask i)` discharged by ONE `decide`; verifier `verifierCheckUniversal p i := p i` (one application); class reused from "the 8 oracles of the Flattening toy." Grade: "TOY / finite model only … NOT the general-grade slot (ii)."
- **`FacsimileBank.lean` (Room AV):** eleven capstones gathered, capstone `facsimileBank : True` by `exact facsimilePackageCarried`; "This file does NOT build new mathematics … Each capstone is referenced unchanged." Grade: "TOY / finite model, stamped."
- **`TwoCurrencies.lean` (Run 1493):** NAMED GAP (a), verbatim: "the description lengths `scanBits` and `tableBits` are STIPULATED bookkeeping … the scan's ACTION count is computed by a real recursion; its bit count is not." This is the decisive local fact for coordinate BITS: in the only two-currency kernel receipt, the bit coordinate is *declared*, not sourced.

### 4.3 The grade/status control — Scott Aaronson

**Scott Aaronson, "P =? NP," Open Problems in Mathematics (Springer, 2016), pp. 1–122, DOI 10.1007/978-3-319-32162-2_1; extended version ECCC TR17-004, 8 January 2017.** Verbatim (via the banked Room AZ opening, not re-fetched this pass): "It's conjectured that P ⊄ NC1 (that is, not all efficient algorithms can be parallelized), but alas, even showing NEXP ⊄ NC1 remains open at present."

**Priced reading.** The universal class the atom quantifies over is open at every relevant grade; no price is banked from this status row. Both grades stay separate; no circuit lower bound is implied or banked.

---

## 5. VERDICT per coordinate (with reversers)

### 5.1 Coordinate (a) BITS — UNPRICED at the general grade

**What is priced at finite grade.** One candidate survives the four-part test at its own grade: **B2, the fingerprint**. VerifierSeatToy: unit = bits; count = 4 retained bits (candidate 8 bits); source = the coordinate-projection `fun i => x (Fin.castLE … i)`, retained positions 0–3; arithmetic = counting compression 2⁸→2⁴ with 16 < 256, giving a many-to-one collision (kernel theorem `fingerprint_collision`) and far-apart-differ (`far_apart_differ`). Atserias–Müller: unit = bits; count = ≤ 10·r(n)·log m(n); source = D (Thm 8), r (sampled positions), m ≤ n⁷; arithmetic = the length bound plus XOR-of-⌈2n^ε⌉ formula size. Fig 12 :42-43's worked bond price proves a bit *can* be priced with all four parts. This is an honest **descriptor**, not a receipt (guard #4).

**Why it does not lift.** The priced fingerprint's ∀ ranges over instances of a sparse NP language (Lemma 19), not over all PPT algorithms; K∈NP **guesses x** (Lemma 20), so it is partially producing; its terminus is a circuit lower bound (route ceiling); sparse premises are not NP-hard unless PH collapses (Atserias–Müller §1.1). Promoting it to the atom's all-PPT ∀ merges two grades (Fig 6 :23, Fig 12 :117). VerifierSeatToy's 4 bits are priced only because the candidate space is the finite `Fin 8 → Bool`.

**Kill-map for BITS (the deliverable value):**

| candidate | unit / count / source / arithmetic | kill property (what blocks it) |
|---|---|---|
| B1 Kt/K complexity of f | bits / K(f), Kt(f) / the family's text / subadditivity | **uncomputable** (Chaitin; Fig 8 :37 a frame cannot certify its own limit) + **self-scoring** if f is authored by the search (Fig 1 :27) + **stipulated** in the only kernel receipt (TwoCurrencies named-gap (a)) |
| B2 distinguishing fingerprint | bits / 4 (toy), ≤10·r·log m (source) / projection or matrix D / counting + XOR formula size | **wrong ∀ domain** (sparse-NP / 256 candidates, not all PPT) + **wrong terminus** (circuit lower bound, route ceiling) + **partial production** (K∈NP guesses x). Priced at finite grade; breaks at general grade |
| B3 seed / key length | bits / key length / key generation / PRF parameter | **premise-dependent**: a keyed family's existence is conditional on OWF (R3, OWED); a seed is the producer's authored randomness, not a non-producing check (Fig 10 :42) |
| B4 circuit description length | bits / \|C\| / gate list / additive | **self-scoring** (min read off the algorithm's own representation — Room AW C8, Fig 1 :27) + **route ceiling** (a size bound is a circuit lower bound) + **no size-respecting handle** (Rooms AW/AX/AY: no Boolean degree, no other collapse measure, no concentration interface) |
| B5 Flattening bit debt | bits / σ ≥ C′·ℓ / schedule+envelope / Run 1495 | **entangled with Q's instance parameter ℓ** and paid whatever the schedule; it is a **debt, not a receipt**, and does not add to actions (Fig 12 :125-130) |

**Reversers (all imports, none banked):**
- **R-b1:** a frame whose closure contains an all-PPT universal Q with a fixed `f` whose description bit-length (fingerprint / K / seed) is bounded by a source-derived count **independent of Q**, with arithmetic stated and no sum (Fig 6 :23; source gate + shadow test).
- **R-b2:** a non-self-scoring description measure that is **derived, not stipulated** — defeating Fig 1 :27 and TwoCurrencies named-gap (a).
- **R-b3:** opening Atserias–Müller body lines 969–1854 (currently **NOT SEARCHED**) if they price a PPT-wide fingerprint; a negative opening would confirm, not change, this verdict.

### 5.2 Coordinate (b) ACTIONS — UNPRICED at the general grade

**What is priced at finite grade.** The verifier check-cost has all four parts at toy grade. VerifierSeatToy: unit = verifier actions; count = **1 equality of 4-bit strings** (`decide (fingerprint x = fp)`; fingerprint computation is 4 coordinate projections); source = the verifier's code; arithmetic = per-coordinate addition in `costAdd` (TwoCurrencies `costAdd_actions`: `(costAdd a b).2 = a.2 + b.2`), with action counts *computed by real recursion* in Run 1493 (`scanSteps target = 8`, `tableSteps = 1`). ComposedInstrumentToy: count = 1 application `p i`. FacsimileBank: count = 1 kernel type-check of a stored `True`. These are honest descriptors, not receipts.

**Why it does not lift — the precise obstruction.** The O(1) bound is a consequence of the **finiteness of the quantifier domain** (256 candidates / 8 oracles / 11 capstones). For Q universal over ALL PPT, the verifier must check a claim about an arbitrary algorithm A whose description length and running time are unbounded across the class. Soundness with a non-producing verifier (Fig 10 :42) requires that the verifier's view of A discriminate A from every A′ with Q(A) ≠ Q(A′); a check-cost bounded by a constant independent of A gives a bounded view, so such A and A′ exist and soundness fails. Hence **universality over an unbounded PPT class forces either unbounded check-cost or a restricted ∀** — and a restricted ∀ merged into "all PPT" is the two-grade error (Fig 12 :117). Run 1475 compounds this: adaptivity spends ACTIONS while the debt is in BITS; Run 1495's flattening collapses adaptive→nonadaptive and pays in description bits (σ ≥ C′·ℓ). Action-cost therefore cannot be converted into bit-cost to rescue the coordinate — the two do not add (Fig 12 :125-130).

**Kill-map for ACTIONS (the deliverable value):**

| candidate | unit / count / source / arithmetic | kill property (what blocks it) |
|---|---|---|
| A1 equality check (VerifierSeatToy) | verifier actions / 1 equality / verifier code / `costAdd` | **finiteness of domain** (256 candidates) — O(1) is uniform only over a finite enumerated class |
| A2 application (ComposedInstrumentToy) | verifier actions / 1 application `p i` / verifier code / `costAdd` | **finiteness of domain** (8 oracles); the supplied object is authored by the prover, not produced by the verifier |
| A3 type-check (FacsimileBank) | verifier actions / 1 stored-`True` check / kernel / trivial | **fixed 11-capstone list**; no universal Q, no violated f, no general grade |
| A4 adaptive check-cost (Runs 1475/1495) | actions spent / path count / adaptive schedule / flattening debt in bits | **currency separation**: adaptivity spends actions, flattening pays bits; they do not add, so action-cost cannot be bought down with bits |
| A5 general-grade uniform bound B | claimed uniform bound / B / — / — | **soundness + non-production** (Fig 10 :42): a bounded view cannot separate A from A′ on an unbounded class while Q must; unbounded check-cost or grade merge |

**Reversers (all imports, none banked):**
- **R-a1:** a verifier for a *universal* Q over all PPT with a **proved uniform finite check-cost bound** — equivalently a non-producing bounded-view verifier that still separates Q on the shared view. None opened.
- **R-a2:** a theorem that a non-producing verifier's check-cost need not grow with the quantified algorithm (would contradict the soundness/non-production argument above).
- **R-a3:** an all-PPT frame in which the verifier's check-cost is sourced and counted without enumerating the class (Fig 6 :23, source gate).

### 5.3 Overall decision

**CLOSE AS CURRENCIES-UNPRICED-IN-OPENED-SOURCES at the general grade.** Both coordinates are priced at finite grade (unit/count/source/arithmetic named above, no sum), but **neither price survives the lift** to the audit atom's general-grade universal Q. Per the DECIDE rule, no coordinate is named for both currencies at the grade that matters; the atom's standing requirement is unmet.

- **Honest grade of what WAS priced:** TOY/finite descriptor for both coordinates. These are descriptors, **not receipts** (five-failures guard #4); they must not hand the verdict (Fig 9 :60).
- **cost if wrong:** lifting the sparse-NP fingerprint to an all-PPT ∀ merges grades (Fig 12 :117); lifting the 256-candidate equality bound to all PPT either gives unbounded check-cost or a restricted ∀ smuggled in as universal; summing the two prices would repeat the error Fig 12 :130 names and Run 1493 proves.
- **undoable:** yes — a WATSON verdict, revisable on new evidence without touching the record.
- **epistemic status:** OWED, NOT FOUND never ABSENT (Fig 8 :39). Owed: a general-grade price for both coordinates with no sum; atom unchanged from Run 1494.

---

## 6. Per-landing price table (exact prices; the kill-map carried onto each landing)

| landing (run) | class ranged over | BITS: unit / count / source / arithmetic | ACTIONS: unit / count / source / arithmetic | priced at general grade? |
|---|---|---|---|---|
| **VerifierSeatToy** (1574) | 256 candidates (`Fin 8 → Bool`), finite | bits / **4** retained print bits (candidate 8) / `fun i => x (Fin.castLE … i)`, positions 0–3 / 2⁸→2⁴ counting, collision + far-apart-differ | verifier actions / **1 equality** of 4-bit strings / `decide (fingerprint x = fp)` / `costAdd` per coordinate | **NO** — finite ∀; seat only; priced neither currency at atom grade |
| **ComposedInstrumentToy** (1553) | 8 oracles (`Fin 8`), finite | bits / Q stated as `trueErr ≤ 2`, witness `witnessS` = x=6-only subsample / ExtrapolationToy gap / one `decide` on the ∀ | verifier actions / **1 application** `p i` (and violation check = 1 `decide`) / `verifierCheckUniversal`, `verifierCheckViolation` / `costAdd` | **NO** — finite class; universal object is a finite-model shape |
| **FacsimileBank** (AV) | 11 fixed capstones, finite | bits / the 11 capstone names / stored constants / none (bundle) | verifier actions / **1 type-check** of stored `True` / `exact facsimilePackageCarried` / kernel | **NO** — fixed list; no Q, no f |
| **TwoCurrencies** (1493) | scan vs table (toy world) | bits / scan 2, table 10 / **STIPULATED** (file's named gap (a)) / declared, not computed | verifier actions / scan 8 (real recursion), table 1 / computed by `scanSteps`, `tableSteps` / `costAdd` per coordinate | **NO** — toy; bit coordinate not sourced; no faithful scalarization proved |
| **Atserias–Müller fingerprint** (2503.24061) | instances of a sparse NP language Q | bits / ≤ **10·r(n)·log m(n)** / matrix D (Thm 8), r positions, m≤n⁷ / length bound, XOR-of-⌈2n^ε⌉ formula size | verifier actions / nondeterministic **guess x** (Lemma 20) / K∈NP / — | **NO** — sparse-NP ∀, partial production, circuit-lower-bound terminus |

Reading of the table: every row prices both coordinates *at its own grade*; the rightmost column is uniformly NO. That uniformity is the finding — not a failure to look, but a structural grade mismatch at the quantifier domain.

---

## 7. SIX-QUESTION BETWEEN-LOOP AUDIT

1. **Where did you start, how far?** Started at "price both currencies for the atom." Now: five-line header verbatim; two per-coordinate censuses (§2); seven figure lines verbatim with strain tests (§3); four opened kernel receipts + one full-text web source + one banked status source with author/venue/year and quotes (§4); per-coordinate verdicts with kill-maps and reversers (§5); an exact five-row price table (§6). Residual NARROWED: each coordinate's obstruction is now named (BITS: wrong ∀ + route ceiling + stipulated/self-scoring alternatives; ACTIONS: finiteness of domain + soundness/non-production). Atom unchanged (OWED).
2. **What traction held?** Tether before verdict; both grades fixed before pricing; the four-part price test applied uniformly; no sum anywhere (Run 1493 respected). Refused terms with what refused them: Kt/K (uncomputable + self-scoring + stipulated), seed/key (premise-dependent), circuit min (self-scoring + route ceiling), Flattening debt (entangled, a debt), fingerprint lift (wrong ∀), O(1) equality lift (finite domain).
3. **What is still open, what closes it?** One thing: a general-grade universal Q with the exhibited f's description bits AND the verifier's check-cost both sourced/counted/arithmetic'd, no sum, six-gate clean, terminating at OWF/P≠NP (Run 1494 slots (ii)/(iii)). Closing it requires an import from a frame whose ∀ is already all-PPT (R-b1/R-a1; Fig 6 :23; Fig 8 :26-28). No proof of P≠NP, no collapse proof, no circuit lower bound — banned by route ceiling.
4. **What did the aggregate surface (unbundled)?** (a) no faithful scalarization exists (1493); (b) bit coordinate stipulated in the only two-currency receipt (1493); (c) action coordinate computed by recursion (1493); (d) only slot (ii) unfilled (1494); (e) both branches of P/poly vs NC fail both currencies (1573); (f) fingerprint priced at finite grade only (1574); (g) Atserias–Müller print ≤10·r·log m bits, weight ≤⌈2n^ε⌉, m≤n⁷; (h) K∈NP guesses x; (i) sparse premises not NP-hard unless PH collapses; (j) adaptivity spends actions, flattening pays bits (1475/1495); (k) degree gave a BIT-style size bound, Boolean actions unpriced (1560). Eleven readings, one line each, never merged.
5. **Each one's status?** MUST-REMAIN-TRUE: (a)–(k) as readings under the cited receipts/sources/figures. OWED: the general-grade price for both coordinates (R-b*/R-a*) and the audit atom. EXCLUDED: any sum, any banked circuit lower bound, any lifted toy price called a receipt, any ABSENCE claim, any P=NP/P≠NP claim, any merged grade.
6. **Which is a room?** None new from this pass. Re-opening Room AZ, BA, AM, AW, AX or AY would be repetition (failure #5); their rows are references. A future OUTWARD must name a frame with an all-PPT ∀ **and** a sourced bit-count **and** a bounded non-producing check (all four price parts + six gates stated before it runs). No kernel build is handed (this room's LIMIT).

---

## 8. FIVE-NAMED-FAILURES CHECK

1. **Renamed closure.** Closure searched = currency-pricing coordinates across the banked landings and the one opened fingerprint source; atom hoped = a general-grade price for both coordinates. Not a rename of AZ (which branch), BA (seat build), 1493 (no sum), 1494 (shape bound), or AM (why arithmetic reached). Genuine new content is the four-part price applied per coordinate, the two kill-maps, the exact price table, and the general-grade lift obstruction. Not spent.
2. **Anchor read too narrowly.** BITS anchored to unit/count/source/arithmetic (not just "a description length"); ACTIONS anchored to the verifier's check over the quantified class (not prover work); grade fixed (finite ∀ ≠ all-PPT ∀); route ceiling kept (a circuit lower bound is never a price); unopened Atserias–Müller body lines marked NOT SEARCHED, never ABSENT.
3. **Inert vocabulary.** Every operative term cites its decider: *cost pair / no scalarization* (1493, Fig 12 :125-130), *four-part price* (§1), *fingerprint* (Def 18 / VerifierSeatToy), *kill property* (§5), *finiteness of domain* (§5.2), *non-producing verifier* (Fig 10 :42), *filter vs receipt* (Fig 9 :60, guard #4), *mint/import* (Fig 6 :21/:23), *isomer/bond* (Fig 12 :117), *NOT FOUND* (Fig 8 :39). Delete any and a step collapses.
4. **Descriptive pricing (the named hazard).** No numeric "currency score" is invented. The finite-grade prices ARE descriptive — the file says so explicitly and stamps them TOY descriptors, not receipts. The toy bit-count and the O(1) equality are not allowed to hand the verdict (Fig 9 :60). No sum is performed (Fig 12 :130; Run 1493 `no_faithful_scalarization`). The general-grade verdict is UNPRICED, not "priced at 4 bits + 1 equality." Guard #4 satisfied by refusing the promotion, not by ignoring the prices.
5. **Repetition as traction.** One loop per distinct question. No second pass on AZ/BA/AM/AW/AX/AY is claimed as reach. Atserias–Müller is read for the bit-cost formula, not re-screened as a handle (Room AZ D3 already priced the magnification premise). Aaronson is read for status only. No kernel build.

---

## 9. NEXT PIECE

**No kernel build is handed, and no kernel-build spec is written.** This is a WATSON pricing pass; the room's LIMIT forbids a build. The atom stays **OWED**, now with a sharper shape: a general-grade universal Q over all PPT whose exhibited f's description bits and whose non-producing verifier's check-cost are each priced with unit/count/source/arithmetic and **never summed**.

- **INWARD (instrument extension):** prove or refute R-a2 — a bounded-view non-producing verifier lemma (does a check-cost uniform in A exist that still separates Q on the unbounded class?). An INWARD molecule over the held Flattening/UniversalToy receipts, not a replay.
- **OUTWARD (source gate + shadow test):** a frame whose closure already contains an all-PPT ∀ **and** a sourced fingerprint bit-count (R-b1) — not the sparse-NP fingerprint of Atserias–Müller (isomer, wrong ∀, Fig 12 :117), but a frame importing the all-PPT quantifier. Name the frame type, the predicted shape of the priced cost pair, and the non-producing shadow test before any loop runs.
- **Not searched:** Atserias–Müller body lines 969–1854; Aaronson direct PDF (Room AZ). Both **NOT SEARCHED, never ABSENT** (Fig 8 :39).

No circuit lower banked (route ceiling); no collapse proof; two grades never merged; no sum.

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO COLLAPSE PROOF ATTEMPTED OR BANKED. TWO GRADES NEVER MERGED. VERDICT: CURRENCIES-UNPRICED-IN-OPENED-SOURCES AT THE GENERAL GRADE — BOTH COORDINATES PRICED ONLY AS TOY DESCRIPTORS, NEITHER LIFTING TO THE UNIVERSAL Q; ATOM OWED, NOT FOUND NEVER ABSENT. VALIDATION SEAT = THE KERNEL PLUS THE MATH/SCIENCE COMMUNITY. THE KERNEL IS THE ARBITER.
