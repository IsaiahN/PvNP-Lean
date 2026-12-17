# ROOM BD — tweak the two near-misses: PCP positive inclusion + Impagliazzo unique property

```
DECIDES: WATSON pass on the user's 'can these be tweaked?' for Room BC's two strongest near-misses. (a) COMPLEXITYLIB V1 PCP THEOREM [NP = PCP(O(log n),O(1)), kernel-checked, no sorry]: genuine general-grade action currency + non-producing verifier, but a POSITIVE INCLUSION with no exhibited f and no OWF/P!=NP terminus. Hunt the tweak: does PCP/completeness machinery supply an EXHIBITED f (a fixed family via reductions from a complete language) whose verifier is non-producing? Does randomness/query complexity give a size-respecting action-cost with a cheap witness at an explicit family? Can the positive inclusion be converted to a conditional existence claim (NP not in P/poly => OWF) WITHOUT a circuit lower bound (route ceiling)? (b) IMPAGLIAZZO 'UNIQUE PROPERTY' [ECCC TR19-167, excerpt-grade, PDF NOT SEARCHED]: non-large, P-constructive, per-object, but uniqueness != universality and terminus is a circuit lower bound. Open the full PDF (fetch failure NOT SEARCHED never ABSENT); hunt the tweak: does the unique property actually quantify over ALL solvers for a given f (universality in disguise)? Does its P-constructiveness give a non-producing verifier at general grade? Is there a variant with OWF/cryptomania terminus rather than a circuit bound? Test each tweak against the eight slots + six gates + five-attribute filter + route ceiling + the Run 1515 bridge test. All slots pass -> NAME as a lead with the tweak and kernel-build gap; fail -> close with the precise failing slot AND state whether the tweak is STRUCTURALLY IMPOSSIBLE (a positive inclusion has no negative witness by definition) or merely UNSEARCHED. A = B -> do not run it.
HOURS: one document/source pass; full texts opened with author/venue/year + verbatim quotes; fetch failures NOT SEARCHED never ABSENT.
PRIOR CASE: Room BC 1576 [the two near-misses and their single killing coordinate]; Run 1515 [transfer vs corroboration]; Run 1494 [eight slots]; Run 1566 [five attributes]; Room AY 1572 [tweaks that fail at the grade crossing - the discipline template]; route ceiling.
ANALOGUE: an adapter on a near-miss - the plug fits but one pin is wrong, name the pin [actors / currency / anchor = the tweak / the surviving slot / the grade].
LIMIT: a LEAD is a named import with a kernel-build gap, NOT a receipt; no kernel build; no P!=NP claim, no circuit lower bound attempted or banked (route ceiling); two grades never merged; a depth/formula-restricted lift staying restricted is NOT general-grade.
```

Status: WATSON pass / REGISTERED / OPEN / UNBANKED. This file writes only its own artifact; it appends nothing to the record, builds nothing, commits nothing. Scope: NO P=NP or P≠NP claim made, asserted or banked anywhere (claims quoted from sources are quoted, fenced, priced and NOT banked); NO circuit lower bound attempted or banked (route ceiling — every lower bound quoted is quoted and priced, never promoted to a corridor receipt); two grades never merged; NOT FOUND is never ABSENT and a failed fetch is NOT SEARCHED, never ABSENT; a LEAD is a named import with a kernel-build gap, NOT a receipt; the kernel is the arbiter.

---

## 0. Runs recorded (carried, not re-derived — the registration's named rows)

- **Run 1494 — `papers/the_answer_shape_bound.md`** (record :24295). `SHAPE(Q,f)`: (i) STATABLE without naming the class; (ii) UNIVERSAL — for every `A` in the class `Q(A)`, PROVED; (iii) VIOLATED by exhibited `f`; (iv) NON-NATURAL; (v) NON-RELATIVIZING; (vi) ACTION CURRENCY; (vii) RECORD-BOUNDARY; (viii) the proof of (ii) checked by a verifier that cannot produce `Q`. Ranged against every banked OWF verdict: seven slots constrained, exactly **one unfilled — (ii) the universal proof, with (iii) its witness-side twin**. "The only slot with nothing in it is the premise itself."
- **Run 1515 — the seat/bridge re-audit** (record :24335). A **CORROBORATION seat** is two readings agreeing about a claim (independence required); a **TRANSFER bridge** is a proved iff/implication moving an **EXISTENCE claim**, with **validity the only currency**, kernel-checkable, independence NOT required. A bridge whose premise-side is unproved is a **premise-equivalent restatement** — it moves the work, it does not discharge slot (ii)/(iii). This is the load-bearing gate for this room.
- **Run 1566 — `papers/five_attribute_filter.md`** (record :24416). PASS-1 not a min/expensive object; PASS-2 per-object not bulk; PASS-3 proved premise not unfilled reduction; PASS-4 general-grade by construction not a toy merge; PASS-5 terminates at OWF/P≠NP not derandomization. Five costumes of ONE wall (Kabanets–Cai; Chen–Jin–Williams sharp threshold: at polynomial size witness = separation).
- **Run 1572 — Room AY** (`room_ay_concentration_interface.md`, record :24422). **NO-CONCENTRATION-INTERFACE-IN-OPENED-SOURCES** — the discipline template for a *tweak* pass: every interface failed the same bond at the grade crossing; best partial trade Golovnev–Kulikov–Williams ITCS 2021 (exponentially priced); constant-depth reduction refuted (HRST); general-grade VSBR analogue believed false, open, NOT FOUND never ABSENT. A restricted lift staying restricted is NOT general-grade.
- **Run 1576 — Room BC** (`room_bc_external_source_hunt.md`, record :24426). **NO-ATOM-IN-OPENED-EXTERNAL-SOURCES.** Of the two strongest near-misses: Complexitylib V1 PCP theorem — genuine general-grade action currency + non-producing verifier, but a **positive inclusion** with no exhibited `f` and no OWF/P≠NP terminus (fails (i)/(iii)/(vii), PASS-2/5); Impagliazzo unique property — non-large, P-constructive, per-object, but **uniqueness ≠ universality** and circuit-LB terminus (route ceiling, PASS-5), PDF NOT SEARCHED.
- **The route-ceiling row.** No circuit lower bound against any class attempted or banked; no P=NP/P≠NP claim; no collapse proof. Lower bounds quoted from sources are quoted, priced and NOT banked ("T7 priced never attempted", record :23582/:23648). Every source below is read under this row.

---

## 1. QUESTION (in effect terms)

Can either of Room BC's two strongest near-misses be **tweaked** — by one named coordinate change — into a lead: an object clearing all eight SHAPE slots, six gates, five PASS filters, the route ceiling and the Run 1515 transfer test, so that it would be named with its source quote and kernel-build gap?

- **(a) PCP positive inclusion.** (a1) Does completeness machinery supply an **exhibited `f`** — a fixed family via reductions from a complete language — whose verifier is non-producing? (a2) Does randomness/query complexity give a size-respecting action-cost with a cheap witness at an explicit family? (a3) Can the positive inclusion be converted to a **conditional existence claim (NP ⊄ P/poly ⇒ OWF)** without a circuit lower bound?
- **(b) Unique property.** (b1) Does it actually quantify over ALL solvers for a given `f` (**universality in disguise**)? (b2) Does P-constructiveness give a non-producing verifier at general grade? (b3) Is there a variant with OWF/cryptomania terminus instead of a circuit bound?

**STUCK AT: the witness-side slot (iii), with (ii) its twin.** Both near-misses already hold the verifier half — PCP's O(1)-query non-producing checker and the unique property's non-large per-object constructivity. Neither holds an exhibited `f` violating a proved universal Q at general grade with an OWF terminus. A reading taken at "the theorem is proved" or "the property is P-constructive" is a reading of nothing for slot (ii)/(iii) (Fig 3 :20–23). The decision is **which coordinate is missing and whether it can be changed without importing the ban** (route ceiling).

**A = B check.** This room does not re-run BC's source hunt, AW/AX/AY's measure kill-maps, Run 1494's ranging, or Run 1566's filter derivation. It tests **one named tweak per coordinate** on **two already-opened objects**. A failed tweak is closed with its failing slot and is **not re-screened as reach** under a different name. A ≠ B; repetition is watched in §10.

---

## 2. DOMAIN CENSUS (per near-miss, actors / currency / anchor — never averaged)

| near-miss | actors | currency | anchor |
|---|---|---|---|
| **(a) Complexitylib V1 PCP theorem** | the randomized verifier `V`, the prover's proof `π`, the NP-complete language (SAT), the completeness/soundness gap, the gap-reduction `f` of the approximation equivalent | **actions**: `O(1)` proof queries / `O(log n)` random bits; the proof `π` is **bits** (description) | the inclusion `NP = PCP(O(log n),O(1))` — a proved acceptance statement over **NP languages**, kernel-checked, `sorry`-free |
| **(b) Impagliazzo–Dhayal unique property** | the P-constructive property `P`, the unique function `f` per length, the circuit class `C`, the lower bound `UEXP∩CoUEXP ⊄ C`, the easy-witness certificate | **bits**: P-constructibility is a polynomial-time computation on descriptions; the EWL witness is a `C`-circuit truth-table | the iff "lower bound ⇔ P-constructive unique property" — a proved transfer equivalence whose two sides are both **unproved existence claims** |

**Partition, not union.** (a)'s query action and (b)'s constructivity are different currencies; their shared "verifier"/"witness"/"property" surface is convergence at one vocabulary (Fig 8 :50–51), not identity. Averaging them into "both have verifiers" would be the Fig 1 :22 error. Each is scored on its own slots, gates and passes (§7/§8).

**R's arity:** eight slots + six gates + five passes + bridge/seat, **per tweak**. **R's symmetry:** `positive inclusion ⇒ exhibited f` and `uniqueness ⇒ universality` are *productions* that do not reverse — a gap-reduction is a filter (Fig 9 :60), and the complement of a non-large property is large by construction (Fig 12 :74–79). **R's scale:** general grade (all PPT / P/poly-grade terminus) is the target; a property against a restricted circuit class is never promoted to a Q over all PPT (Fig 12 :117; two grades never merged).

**Order by dependency (Fig 3 :20–23):** fix the slot battery + gates + filter + bridge test (§4) → fix the Tether (§3) → open the full texts (§5) → only then adjudicate each tweak (§6). A verdict taken at "the theorem exists" before the grades and slots are fixed is a reading of nothing.

---

## 3. TETHER (verbatim BEFORE any verdict — quoted here in §3, applied in §6/§7)

### 3.1 Required lines, verbatim

- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom."
  → no pile of completeness reductions or P-constructive properties composes into the atom. A tweak that only rearranges the proved inclusion or the property's shape cannot manufacture slot (ii)/(iii).
- **Fig 6 :23** — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
  → both near-misses sit **inside** the receipt closure (a proved inclusion; a proved equivalence). A lead would have to be an import from a frame whose ∀ is already all-PPT and whose witness is cheap and non-producing; neither tweak opens such a frame.
- **Fig 12 :117** — "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour."
  → "verifier", "witness", "property", "constructive", "unique", "universal" recur in both objects; sharing the vocabulary does not transfer the bond `size ⇒ bounded handle ⇒ cheap violation at all-PPT grade with OWF terminus`. This is the decisive line for tweak (b1): ¬P *looks* universal but the bond is a circuit lower bound.
- **Fig 1 :27** — "They are frame-internal. A frame cannot score itself with a quantity it also produces."
  → P-constructivity is a quantity the property's own frame produces (a P-time computation on descriptions); the gap-reduction `f` is a quantity the PCP frame produces. Neither may be the invariant Q.
- **Fig 1 :28** — "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look."
  → a class inclusion (a), a one-per-length property against a circuit class (b) and a bulk "large/complement-large" reading are class-level: how much, never where. No exhibited `f` follows from averaging over the class.
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
  → the PCP gap-reduction, the completeness witness `π`, the lower-bound half of the iff and the P-constructive check are **filters** on the region; only a cheap per-object violation at an explicit family may hand the verdict.
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence."
  → every negative here is **NOT FOUND**, never ABSENT; the failed PDF fetches and unopened bodies are **NOT SEARCHED**, never ABSENT. A structural impossibility is a different verdict from an unsearched closure and is stated as such.
- **Fig 10 :42** — "A verifier that can reconstruct the claim cannot verify it."
  → PCP's verifier genuinely passes (it queries O(1) bits and cannot reconstruct `π`); the unique property's P-constructive check **fails** — it computes the property, and the EWL hands the witness as a produced truth-table. This is the pin that fits on (a) and does not fit on (b).

### 3.2 Supporting lines (verbatim)

- **Fig 12 :125** — "A composition costs in two currencies, and they do not add." / **:126** — "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them" / **:130** — "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart." → PCP's query actions and `π`'s bits are both real but not summable into a cheap witness; the unique property's constructivity prices bits only.
- **Fig 9 :19** — "the witness is always imported" → a lead, if one existed, would be a named import with a kernel-build gap, not a locally minted receipt.
- **Fig 2 :40** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" → the three ECCC revisions of TR19-167 are one evidence pool; the Complexitylib theorem and the lecture-note PCP statements are one evidence pool.
- **Fig 3 :20–23** — "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." → in (a) the violator step's input never arrives (a positive inclusion has no violated `f`); in (b) the proved-universal step's input never arrives (the ∀ is the unproved lower bound).
- **Fig 13 :112** — no frame manufactures it from inside → the filter cannot supply the atom.

### 3.3 Strain tests (a line governing a different quantity forces re-census; none did)

- Fig 6 :21/:23 govern mint-vs-import; applied to whether a tweak can manufacture a grade. Refused as "no tweak can exist" — the lines say this pass cannot mint the atom, not that no import carries it. No strain.
- Fig 12 :117 governs bond-vs-atoms; applied to "universal"/"verifier"/"property" transfer between the two near-misses. Refused as "vocabulary is irrelevant" — only shared vocabulary fails to transfer the bond. No strain.
- Fig 1 :27 governs measurement-vs-production; applied to P-constructivity and completeness reductions. Refused as "constructivity is useless" — it is a real filter, just not the invariant. No strain.
- Fig 1 :28 governs per-object-vs-bulk; applied to class inclusions and one-per-length properties. Refused as "class results are worthless" — valid at their grade, they exhibit no `f`. No strain.
- Fig 9 :60 governs witness-vs-filter; applied to gap-reductions, completeness witnesses and EWL certificates. Refused as "reductions are worthless" — they price the region. No strain.
- Fig 10 :42 governs non-production; applied **asymmetrically**: PASS for PCP's O(1)-query verifier, FAIL for the P-constructive check. Refused as "one verdict for both verifiers" — that would be the forbidden average (Fig 1 :28). No strain.
- Fig 8 :39 governs only the verdict's epistemic status; applied to fetch failures. Refused as "a handle exists." No strain.

**Triangulation:** Fig 6 (mint/import) + Fig 12 (bond/isomer, two currencies) + Fig 1 (non-self-scoring, per-object) + Fig 9 (witness/filter) + Fig 8 (search≠absence) + Fig 10 (non-producing verifier) + Fig 3 (dependency) — seven lines, low overlap, all governing quantities actually decided here. TRIANGULATED. World only corroborates (Fig 2 :40); no source quote flips a figure verdict.

---

## 4. THE TWEAK TEMPLATE (fixed before testing — Fig 3 discipline)

**Slot battery (i)–(viii):** as quoted in §0; (ii)+(iii) are the standing empty pair, (viii) its verifier twin.

**Six gates:** non-relativizing · non-algebrizing · non-natural **or** a crypto premise named · per-object not bulk (Fig 1 :28) · general-grade by construction (not a restricted circuit-class ∀ promoted) · right terminus OWF/P≠NP (not derandomization, not a circuit lower bound banked).

**Five passes:** PASS-1 not a min/expensive object · PASS-2 per-object not bulk · PASS-3 proved premise not unfilled reduction · PASS-4 general-grade by construction · PASS-5 right terminus.

**Bridge/seat split (Run 1515):** a lead must be a **proved implication moving an EXISTENCE claim**, validity-only, kernel-checkable. A proved equivalence whose both sides are unproved existence claims is a **premise-equivalent restatement**: valid as a bridge, but it relocates the work and leaves (ii)/(iii) empty. A class inclusion, a reduction/filter, a kernel receipt and a self-declared barrier evasion are not leads.

**VERDICT RULE (typed before testing).** A tweak clears all eight slots + six gates + five passes + the bridge test ⇒ **NAME as lead** with: the exact tweak, the slot coverage, the source quote (author/venue/year), the read grade, and the **kernel-build gap** (a lead is NOT a receipt; no kernel build here). Any failing row ⇒ **CLOSE** with the precise failing slot AND a statement of **STRUCTURAL IMPOSSIBILITY** (the object's defining content forbids the missing coordinate) versus **UNSEARCHED** (the coordinate was not opened). No averaging (Fig 1 :22). A closed tweak is not re-screened as reach under a new name (guard #5).

---

## 5. WORLD (secondary — full texts / full report pages opened with author, venue, year + verbatim quotes)

### 5.0 Honesty clause — fetch status and read grades

- **(b) ECCC detail page opened in full** (`https://eccc.weizmann.ac.il/report/2019/167/`, markdown): the complete revision history, all three abstracts verbatim, author fields, keywords and download counts returned. **The PDF itself failed**: `https://eccc.weizmann.ac.il/report/2019/167/download` → `{"error":{"type":"unknown","message":"Unsupported fetched file content type: application/pdf"}}`. **PDF body grade: NOT SEARCHED, never ABSENT (Fig 8 :39).** An author-hosted mirror (`https://cseweb.ucsd.edu/~adhayal/publications/main-draft.pdf`) was surfaced by the search integration's rendering, with several verbatim body passages visible there; it was **not opened at body grade** → NOT SEARCHED, never ABSENT. The kill below rests on the **theorem statements in the full abstracts**, so no unopened body portion would change it; that is a grading statement, not an absence claim.
- **(a) Complexitylib V1** was opened at body grade in Room BC through the Lean Reservoir README (carried quotes below). A retry here at `https://raw.githubusercontent.com/SamuelSchlesinger/complexitylib-v1/main/README.md` returned `StatusCode: non 2xx status code (404 GET ...)` — **that URL/branch is NOT SEARCHED, never ABSENT**; the reservoir README row is carried, not re-derived. The PCP theorem's textbook equivalence statements below are from course-note / survey **search renderings** (excerpt grade); the full PDFs were not fetched → NOT SEARCHED at body grade, never ABSENT.
- Version/venue drift kept side by side, never merged: TR19-167 original (21 Nov 2019) / Revision 1 (23 May 2020, retitled "Unique Properties, Lower Bounds & Derandomization") / Revision 2 (23 Dec 2020, retitled "On Limiting & Limited Non-determinism in NEXP Lower Bounds"); Complexitylib commit `1d31cd7` on Lean v4.35.0-rc3 (BC) vs the 404 branch; PCP theorem statements from Wisconsin CS 710 (2010), O'Donnell CMU, and the Numdam survey `$SB_2001-2002__44__19_0` — one evidence pool (Fig 2 :40).

### 5.1 Object (a) — Samuel Schlesinger, `complexitylib-v1` (Lean Reservoir, Apache 2.0, updated 2 Dec 2026, commit `1d31cd7` on Lean v4.35.0-rc3; README body grade, carried from Room BC §5.1 A5)

Verbatim:
> "All proved over a concrete multi-tape Turing-machine model; no declaration depends on `sorry` or a custom axiom:"
> "The PCP theorem: `NP = PCP(O(log n), O(1))`."
> "Universal simulation: one fixed machine simulates every machine through the computable compiler `p ↦ ⟨α, p⟩`, reflecting halting and output, with polynomial overhead."

**Textbook statement** — University of Wisconsin–Madison, CS 710 Complexity Theory, scribe lecture notes (Lecture 27 draft / Lecture 28, 29 Apr 2010; formal venue NOT SEARCHED; excerpt grade):
> "A PCP(r(n),q(n)) for the language L is a probabilistic oracle TM V (the verifier) ... where the quantification is over proofs and the probability is over random coins flipped by the verifier. The verifier uses r(n) random coins and makes q(n) queries to the proof Π."
>
> "Theorem 1 (The PCP Theorem). NP = PCP(O(log n),O(1))"
>
> "Theorem 2. There exists α < 1 and a poly-time computable f from 3-SAT to 3-SAT s.t. ... if a 3-CNF x is not in 3-SAT then the fraction of clauses of the 3-CNF f(x) that can be simultaneously satisfied is less than α, and if x is in 3-SAT, then so is f(x)." / "Theorem 3. The PCP Theorem is equivalent to Theorem 2."

**Statement and completeness clause** — Ryan O'Donnell (Carnegie Mellon University), "Conditional Hardness for Satisfiable 3-CSPs" (course paper, year NOT SEARCHED on the rendering; excerpt grade):
> "The PCP Theorem [1, 2] states: Theorem 1.1. NP ⊆ naPCP_{1,1/2}[O(log n), O(1)]."
> "In the PCP Theorem, the completeness c is 1; i.e., when the input x is in the language, there exists a proof that passes with probability 1."

**Terminus control** — Wikipedia, "One-way function" (accessed 17 Dec 2026; excerpt grade; quoted as corroboration, fenced, NOT banked):
> "Their existence would prove that the complexity classes P and NP are not equal, thus resolving the foremost unsolved question of theoretical computer science. The converse is not known to be true, i.e. the existence of a proof that P ≠ NP would not directly imply the existence of one-way functions."
> "There is an explicit function f that has been proved to be one-way, if and only if one-way functions exist. ... known as the 'universal one-way function'."

The last row is the only *conditional existence* form opened for (a3): an `if any f is one-way then the universal f is` statement. It is premise-conditional (PASS-3 fail), is **not PCP-derived**, and is banked nowhere here.

### 5.2 Object (b) — Anant Dhayal and Russell Impagliazzo (University of California San Diego), "UTIME Easy-witness Lemma & Some Consequences," ECCC TR19-167, 21 Nov 2019; revisions 23 May 2020 and 23 Dec 2020 (full ECCC report page opened; PDF NOT SEARCHED at body grade)

Original abstract, verbatim:
> "We prove an easy-witness lemma (EWL) for unambiguous non-deterministic verifiers. We show that if UTIME(t)⊂C, then for every L∈UTIME(t), for every UTIME(t) verifier V for L, and for every x∈L, there is a certificate y satisfying V(x,y)=1, that can be encoded as a truth-table of a C circuit."
>
> "Natural properties satisfy three conditions: usefulness, constructiveness, and largeness. Usefulness is unavoidable in any lower-bound technique."
>
> "In this paper we consider properties that avoid largeness. We introduce a new notion called unique properties, which is opposite to natural properties in the sense of largeness. A unique property contains exactly one element of each input length (that is a power of 2)."
>
> "We show that $P-constructivity and uniqueness (opposite of largeness) both are unavoidable for certain lower bounds. We prove, UEXP∩CoUEXP ⊄ C if and only if there is a $P-constructive unique property against C."

Keywords on the report page: "derandomization, easy-witness lemma, lower bounds, unique-properties."

Revision 1 ("Unique Properties, Lower Bounds & Derandomization"), verbatim:
> "In this paper we introduce a new notion called unique properties: properties that contain exactly one element and thus avoid largeness. We show that P-constructivity and uniqueness are implicit in any UEXP or UEXP ∩ Co-UEXP lower bound technique. For the case of NP-constructivity, for different lower bound settings, we establish equivalences between: properties with arbitrary largeness and unique properties."
> "... translation results that generalize the lower bound frameworks for unrestricted Boolean circuits, to all typical circuit classes, in a black box fashion (i.e. generalization only depends on the assumption set of the framework and not its working)."

Revision 2 ("On Limiting & Limited Non-determinism in NEXP Lower Bounds"), verbatim:
> "We make Williams connections more rigorous, and show that UEXP lower bounds entail Proofs, that in addition to the first two conditions of Natural Proofs, satisfy a third condition that is exactly the opposite of largeness condition. We call this condition, the uniqueness condition, and these Proofs, the Unique Proofs."

Carried excerpt from Room BC §5.1 B7 (excerpt grade, kept with its provenance; not re-confirmed at the rendered abstract grade above):
> "Useful, unique properties are implicitly proving a circuit lower bound for a specific function: the one function that has the property, but might not explicitly spell out which function the lower bound holds for."

The author-hosted mirror's rendered body (excerpt grade) adds: "We prove that, for L ∈UTIME(t), and UTIME(t) verifier V for L, L_ewl(V) ∈UTIME(t). Thus, L_ewl(V) also has circuits from any class C that L has, and we get the desired EWL, which in turn gives the desired KLT: UEXP ⊂ P/poly ⇒ UEXP = MA." This is quoted, priced and **NOT banked** (route ceiling: the premise is a circuit class statement).

---

## 6. VERDICT per near-miss (never averaged — every tweak tested, reversers named)

### 6.1 Object (a), tweak (a1): completeness machinery supplies an exhibited `f`

- **The nearest real object is the approximation-equivalent gap reduction** (Lecture 28, Theorem 2): a poly-time `f : 3-SAT → 3-SAT` that preserves YES and maps NO to a `< α` satisfiable-clause fraction, with Theorem 3 stating PCP ⇔ Theorem 2. **This is exactly a filter, not an exhibit (Fig 9 :60).** Its hardness is an NP-hardness-of-approximation gap — a restatement of worst-case hardness, not a function with **proved average-case hardness of inversion**. Slot (iii) requires the latter (Run 1494: (iii) is the witness-side twin of the universal proof); the reduction supplies the former. No completeness step converts a worst-case gap into an exhibited one-way `f`; the conversion would need the average-case premise that the corridor does not hold (Room AF/Pessiland rows). **FAIL (iii), PASS-3 fail.**
- The verifier half remains genuine: Theorem 3's gap `f` is poly-time computable and the PCP verifier queries O(1) bits — (vi)/(viii) hold as they did in BC. But a PASS on two slots never rescues a candidate failing the empty pair (ii)/(iii). **Verdict: FAIL.**
- **Reversers (imports, none banked):** (R-a1) a fixed family with **proved** average-case inversion hardness obtained *through* a PCP-style reduction, with a non-producing checker and OWF terminus — none opened; (R-a2) a completeness construction whose witness-map is itself an exhibited one-way function — none opened; (R-a3) an import from a frame whose closure contains that family (source gate + non-producing shadow test, Fig 6 :23).

### 6.2 Object (a), tweak (a2): randomness/query complexity gives size-respecting action-cost + cheap witness

- The `O(1)` queries / `O(log n)` coins are a genuine **action-cost**; `π` is **bits**. Fig 12 :125–130 keeps them apart: a cheap query into a long proof is a cheap *check*, not a cheap *violation* of an invariant over PPT algorithms. The witness that exists (completeness: YES ⇒ ∃π accepted w.p. 1) is the prover's membership witness; it is **produced by the prover** and priced in description bits. It is not a fixed `f` whose inversion violates Q. No P-family violates a PCP inclusion at general grade — every NP language is in PCP(log, O(1)) by the theorem itself. **FAIL (i) [quantifies over NP languages, not PPT algorithms], (iii), (vii); PASS-2 (class-level), PASS-5.**
- This is the BC kill, not a new reach: the shape echo is now **explained** by Fig 1 :28 + Fig 9 :60 + Fig 12 :125–130 rather than merely recorded. **Verdict: FAIL.**
- **Reversers:** (R-a4) a PCP-style cheap check whose ∀ ranges over **all PPT algorithms** with an explicit `f` violating it (the registered "PCP over all PPT" horn); (R-a5) both currencies priced at an explicit family with OWF terminus. None opened.

### 6.3 Object (a), tweak (a3): positive inclusion ⇒ conditional existence claim (NP ⊄ P/poly ⇒ OWF) without a circuit lower bound

- **Blocked twice, and the first block is definitional.** (i) The premise `NP ⊄ P/poly` **is a circuit lower bound** — route ceiling: attempting or banking it is forbidden, so the "conversion" cannot be executed in this corridor at all. (ii) Even set aside, the implication is not a theorem: worst-case hardness does not give OWF (the opened OWF control says "the converse is not known to be true ... P ≠ NP would not directly imply the existence of one-way functions"; the corridor's Pessiland rows say closing the average-case gap gives a OWF **conditional on average-case hardness**, not unconditionally). A positive inclusion about acceptance supplies no average-case hardness. The only conditional-existence object opened is Levin's universal OWF — "if any function is one-way, then so is f" — which is **premise-conditional**, not PCP-derived, and PASS-3 fails. **FAIL (i)/(ii)/(iii), PASS-3, PASS-5, route ceiling.**
- **Verdict: FAIL — STRUCTURAL IMPOSSIBILITY.** A positive inclusion `NP = PCP(O(log n),O(1))` has **no negative witness by definition**: its soundness clause is a ∀ over all proofs built into the inclusion, not a cheap violation by a fixed family. There is no pin on the adapter: no completeness reduction, query accounting or conditional rewriting can manufacture the absent negative witness. This is **not UNSEARCHED** — the theorem statement, its approximation equivalent and the OWF terminus control are all opened; the failing coordinate is the object's defining content, not an unread body. PDF/README retry gaps are marked NOT SEARCHED (§5.0) but are not the kill.
- **Reversers:** (R-a6) a proved implication from a PCP-style inclusion to a **fixed family with proven average-case inversion hardness** and an OWF terminus, whose premise is **not** a circuit lower bound — a new frame, not a rewrite of this one; (R-a7) an import carrying all-PPT ∀ + cheap exhibition + non-producing verifier (Fig 6 :23; Fig 8 :26–28), with source gate and shadow test stated before any loop.

### 6.4 Object (b), tweak (b1): uniqueness as universality in disguise (define Q(A) := ¬P(A))

- The tempting tweak is real and must be taken seriously: if `P` is a P-constructive property "against `C`" (some `f` has `P`, no `C`-circuit has `P`), define `Q(A) := "A does not have P"`. Then `Q` holds for every `A` computed in `C` and `f` violates it — a shape isomer of slots (ii)/(iii). **It fails at four coordinates, each decisive:**
  1. **(ii) FAIL — the ∀ is the unproved lower bound.** "For all `C`-circuits `A`, ¬P(A)" is exactly the first half of the paper's iff `UEXP∩CoUEXP ⊄ C ⇔ ∃ P-constructive unique property against C`. It is a **proved equivalence between two unproved existence claims**: a genuine Run 1515 transfer bridge, but a **premise-equivalent restatement** that relocates the work. Slot (ii) requires a **proved** universal property over the class; this one is the banned circuit lower bound in disguise (route ceiling). Fig 3 :20–23: the universal step's input never arrives.
  2. **(iii) FAIL — no exhibited `f`.** The paper's own words (BC excerpt): the property may "not explicitly spell out which function the lower bound holds for." The iff is non-constructive about the unique function; it proves existence, not an exhibit.
  3. **(iv) FAIL — the complement is natural.** `P` is P-constructive and non-large (exactly one per length); therefore `Q = ¬P` is P-constructive **and large** (its complement is one-per-length). That is precisely a Razborov–Rudich **natural property** — the object the unique property was invented to avoid. The tweak restores the barrier it was designed to dodge; it also fails PASS-2 (bulk) (Fig 1 :28).
  4. **(v)/(viii)/(vi)/(vii) — NOT SEARCHED / FAIL.** The paper's translation framework is explicitly "black box fashion" (Rev 1), so the non-relativizing gate is at best NOT SEARCHED at PDF body grade (body NOT SEARCHED, never ABSENT). P-constructivity is a **P-time computation on descriptions** (bits), not an action-cost, not a record boundary, and not a non-producing verifier: the EWL's easy witness is a **produced** `C`-circuit truth-table — Fig 10 :42 fails.
- **Terminus:** rev 1's own title is "Unique Properties, Lower Bounds & Derandomization"; keywords "derandomization, lower bounds"; every abstract ends at circuit lower bounds / derandomization. PASS-5 fail; route ceiling.
- **Verdict: FAIL — STRUCTURAL IMPOSSIBILITY.** Uniqueness is defined as the **opposite of largeness** ("exactly one element of each input length"). A universal Q over the solvers is `¬P`, which is large by construction; proving it for all `C` is the circuit lower bound itself. So the tweak cannot be made without simultaneously re-importing naturalness and the banned lower bound. This is a structural result from the full abstracts, **not UNSEARCHED**; the PDF body and author-hosted mirror remain NOT SEARCHED, never ABSENT, and no body read would change the complement arithmetic or the iff's premise status.
- **Reversers:** (R-b1) the registered reversal — a P-constructive property that is **universal over all PPT with an exhibited violating `f`**, a non-producing checker and an OWF terminus; (R-b2) a property simultaneously non-large **and** universal whose ∀ is **proved without** a circuit lower bound (no complement move); (R-b3) a variant whose terminus is OWF/cryptomania rather than a circuit bound — **NOT FOUND** in any of the three abstracts/keywords, body NOT SEARCHED, never ABSENT.

### 6.5 Object (b), tweak (b2): P-constructiveness gives a non-producing verifier at general grade

- **FAIL (viii), (vi), (vii), (ii), (iii).** "P-constructive" means a polynomial-time machine **computes** the property on a description; the check reconstructs the very thing it verifies (Fig 10 :42). The EWL witness is a certificate "encoded as a truth-table of a C circuit" — a **produced** object, priced in bits. General grade is also missed: the property is "against `C`" for a circuit class `C`, and the ∀ ranges over `C`-circuits, not all PPT (Fig 12 :117; two grades never merged). This is the asymmetric pin: the plug that fits PCP's verifier does not fit constructivity.
- **Verdict: FAIL — STRUCTURAL IMPOSSIBILITY.** Constructivity is production by definition; a P-constructive property cannot be a non-producing checker without contradiction. (Not UNSEARCHED: the EWL statement and the definition of P-constructivity are in the full abstract.)
- **Reversers:** (R-b4) a non-producing check over all-PPT solvers whose witness is **not** authorable by the checker, derived from the easy-witness lemma without paying a circuit-LB premise — none opened; (R-b5) import from a frame whose closure contains such a check (Fig 6 :23).

### 6.6 Object (b), tweak (b3): OWF/cryptomania terminus variant

- **FAIL PASS-5 / NOT FOUND.** All three opened abstracts and the keyword list terminate at circuit lower bounds (`UEXP∩CoUEXP ⊄ C`, `UEXP ⊂ P/poly ⇒ UEXP = MA`, `NEXP ⊄ P/poly`) and derandomization. No OWF, cryptomania or Minicrypt terminus appears in any opened surface; the search rendering's "universal one-way function" row belongs to the OWF frame, not this paper (no source conflation). An OWF-terminated variant would be a **new theorem**, not a tweak — and under Run 1515 it would still be a premise-equivalent bridge unless it also exhibits `f`. PDF/author-mirror bodies NOT SEARCHED, never ABSENT.
- **Verdict: FAIL — NOT FOUND at every opened surface (and structurally blocked at (ii)/(iii) even if such a variant existed).**
- **Reversers:** (R-b6) an opened paper proving a unique/easy-witness property **iff** an OWF/cryptomania primitive with an exhibited violator and non-producing check; (R-b7) the PDF/author-mirror body opened at grade, if a variant is named there (one retry, then NOT SEARCHED).

### 6.7 Overall decision

**CLOSE — NEITHER NEAR-MISS TWEAKS INTO A LEAD.** Per object, never averaged: (a) fails at **(iii)** with the terminus/route-ceiling also failing; (b) fails at **(ii)** with (iii), (iv), (viii) and PASS-5 also failing. Each failure is stated as **STRUCTURAL IMPOSSIBILITY** (a positive inclusion has no negative witness; uniqueness is the opposite of largeness and its universal complement is natural + the banned lower bound; constructivity is production) except (b3), which is **NOT FOUND** at opened surfaces with bodies NOT SEARCHED, never ABSENT. No kernel-build gap is written because no lead exists. The atom stays **OWED**; no grade was merged; no bound was banked.

---

## 7. EIGHT-SLOT COVERAGE TABLE (per tweak, ✓ / ✗ / n-a; PASS = does not fail the gate; never averaged)

| # | object / tweak | (i) statable | (ii) universal PROVED | (iii) exhibited violator | (iv) non-natural | (v) non-relativizing | (vi) action currency | (vii) record boundary | (viii) non-producing check | 6 gates | PASS-1..5 | bridge / seat | dominant kill |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| A0 | Complexitylib PCP theorem (BC-carried reference — **not re-screened as reach**) | ✓ (language-level) | ✓ (proved inclusion) | ✗ | n-a | n-a | ✓ (O(1) queries) | ✗ | ✓ | fail per-object / terminus | fail 2, 5 | seat | positive inclusion; no violated `f` |
| A1 | completeness ⇒ exhibited `f` (gap reduction) | ✓ | ✓ | ✗ (worst-case gap, no avg-case inversion hardness) | n-a | n-a | ✓ | ✗ | ✓ | fail per-object / terminus | fail 3, 5 | seat (filter) | **(iii)** + PASS-3/5 |
| A2 | query complexity ⇒ size-respecting action-cost + cheap witness | ✓ | ✓ | ✗ (prover-produced membership witness) | n-a | n-a | ✓ | ✗ | ✓ | fail per-object / terminus | fail 2, 5 | seat | **(i)/(iii)** + PASS-2/5 |
| A3 | inclusion ⇒ NP⊄P/poly⇒OWF without circuit LB | ✗ (names the class) | ✗ (premise unproved + banned) | ✗ | n-a | n-a | ✗ | ✗ | ✗ | fail route ceiling / terminus | fail 3, 5 | not a bridge (banned premise) | **(ii)** + route ceiling; implication not a theorem |
| B0 | unique property (BC-carried reference — **not re-screened as reach**) | ✓ | ✗ (one per length) | ✗ (implicit) | ✓ (non-large) | n-a | ✗ | ✗ | ✗ | fail universality / terminus | fail 3, 5 | seat + route ceiling | uniqueness ≠ universality |
| B1 | uniqueness ⇒ universality via Q=¬P | ✓ | ✗ (the ∀ *is* the unproved lower bound) | ✗ (not spelled out) | ✗ (Q large + constructive = natural) | NOT SEARCHED at body ("black box" framework) | ✗ | ✗ | ✗ (computes P; EWL witness produced) | fail universality / natural / terminus | fail 2, 3, 5 | bridge, premise-equivalent restatement | **(ii)** + (iii) + (iv) + PASS-5 |
| B2 | P-constructiveness ⇒ non-producing verifier | ✓ | ✗ | ✗ | ✓ | NOT SEARCHED | ✗ (bits) | ✗ | ✗ (production) | fail universality / currency / terminus | fail 3, 4, 5 | seat | **(viii)** + (ii)/(iii) |
| B3 | OWF/cryptomania terminus variant | n-a | ✗ | ✗ | n-a | n-a | ✗ | ✗ | ✗ | fail terminus | fail 5 | no source | **NOT FOUND** (bodies NOT SEARCHED) |

**Reading of the table.** The two columns never filled by any tweak are **(ii) at general grade** and **(iii) with (viii) simultaneously** — exactly the Run 1494 empty pair plus its verifier twin. No row is "almost filled if we just build it": a lead is a named import with a kernel-build gap, not a receipt to compose (Fig 6 :21). A0/B0 are carried reference rows from BC, recorded here for continuity and explicitly **not** re-opened or re-screened as reach.

---

## 8. FIVE-ATTRIBUTE FILTER (PASS-1..5, Run 1566 — applied per tweak, not averaged)

| tweak | PASS-1 not min | PASS-2 per-object | PASS-3 proved premise | PASS-4 general-grade | PASS-5 right terminus | killing attribute |
|---|---|---|---|---|---|---|
| A1 gap reduction as `f` | PASS | **FAIL** (worst-case class gap) | **FAIL** (NP-hardness premise) | PASS | **FAIL** | A3/A5: unfilled premise + wrong terminus |
| A2 query cost as cheap witness | PASS | **FAIL** (inclusion over NP languages) | PASS | PASS-in-form | **FAIL** | A2/A5: bulk + no OWF terminus |
| A3 NP⊄P/poly⇒OWF | n-a | **FAIL** (class-level) | **FAIL** (banned/unproved premise) | n-a | **FAIL** | A3/A5: route ceiling |
| B1 Q=¬P | PASS | **FAIL** (large complement = bulk) | **FAIL** (iff ≡ unproved lower bound) | PASS-in-form (the ∀ is over `C`, unproved) | **FAIL** | A2/A3/A5: bulk + premise + derandomization/circuit terminus |
| B2 constructivity as verifier | PASS | n-a | **FAIL** | **FAIL** (∀ over circuit class `C`, not all PPT) | **FAIL** | A3/A4/A5: premise + grade + terminus |
| B3 OWF variant | n-a | n-a | n-a | n-a | **FAIL by construction** | A5: no such variant opened |

The filter predicts every failure before a slot loop is spent, exactly as in Room AT (Run 1567): A2, A3 and A5 recur; no tweak passes all five. The filter is a constraint, NOT a witness, and does not fill slot (ii) (Run 1566 §7).

---

## 9. SIX-QUESTION BETWEEN-LOOP AUDIT

1. **Where did you start, how far?** Started at "can these two near-misses be tweaked." Now: five-line header verbatim (above); six runs recorded (§0); two per-object censuses (§2); eight verbatim figure lines with supporting lines and seven strain tests before any verdict (§3); a typed verdict rule (§4); full ECCC report page with three abstracts + author-hosted mirror rendering + Complexitylib/quotes (§5); six tweak verdicts with reversers (§6); an eight-slot table (§7); a five-filter table (§8). Residual **UNCHANGED and SHARPENED**: the atom is still OWED, and the empty pair's location is now explained structurally in each object, not merely recorded.
2. **What traction held?** Tether before verdict; per-object scoring (no "both have verifiers"); three ECCC revisions kept side by side; failed fetches and 404 marked NOT SEARCHED, never ABSENT; the OWF-terminus control and universal-OWF row fenced, quoted, priced, not banked; premise-equivalent bridges (Run 1515) refused as discharges; no circuit lower bound banked. Refused terms with what refused them: gap reduction as exhibit (Fig 9 :60), completeness witness as violation (Fig 1 :28), conditional circuit-LB premise (route ceiling), `¬P` as universal proof (the iff's unproved side + RR naturalness), P-constructivity as verifier (Fig 10 :42).
3. **What is still open, what closes it?** One thing, unchanged: a general-grade size-respecting bounded handle whose violation at a fixed explicit family is a cheap non-producing check, six-gate clean, both currencies priced (never summed), terminating at OWF/P≠NP — or its import from a frame whose closure differs (Fig 6 :23; Fig 8 :26–28) with source gate + non-producing shadow test stated before any loop. Nothing opened closes it; proving the missing lower bound here is banned.
4. **What did the aggregate surface (unbundled, one line each)?** (a) PCP inclusion is a positive acceptance statement with no negative witness; (b) the approximation-equivalent gap `f` is a worst-case filter; (c) PCP queries are actions, `π` is bits, not summable; (d) P≠NP does not give OWF (Pessiland); (e) Levin's universal OWF is premise-conditional and not PCP-derived; (f) unique property = non-large + P-constructive, exactly one per length; (g) the lower bound ⇔ unique property is a proved iff between unproved existences; (h) `Q=¬P` is natural (large + constructive); (i) EWL's easy witness is a produced truth-table; (j) the framework is "black box fashion"; (k) all three abstracts terminate at circuit bounds/derandomization; (l) `f` may not be explicitly spelled out; (m) a failed fetch is NOT SEARCHED, never ABSENT; (n) two grades never merged. Fourteen distinct readings, never merged.
5. **Each one's status?** MUST-REMAIN-TRUE: (a)–(n) as readings under the cited figures/sources. OWED: the audit atom and the S→W bond (Room AX 1571); all R-a*/R-b* reversers are imports. EXCLUDED: any promoted positive inclusion as exhibit; `¬P` as a discharge; P-constructivity as non-producing verifier; any banked circuit lower bound or P=NP/P≠NP claim; any ABSENCE claim. POSSIBLY TRUE, NOT SEARCHED: body-grade portions of TR19-167 and the author mirror; the NC1/barrier coordinates of the unique-property framework.
6. **Which is a room?** None new. Re-opening BC (1576), AW/AX/AY (1570–72), Run 1494 or Run 1566 on this pass would be repetition (failure #5). A future OUTWARD must name a frame whose closure contains a **negative witness at an explicit family with a proved universal Q and non-producing check and OWF terminus** — source gate + shadow test + all four tests stated before it runs. No kernel build is handed here.

---

## 10. FIVE-NAMED-FAILURES CHECK

1. **Renamed closure.** Closure searched = one named tweak per coordinate on two already-opened near-misses; atom hoped = a lead with slot coverage and build gap. Not a rename of BC (which sources), AY (which transport), Run 1494 (which slot) or Run 1566 (which filter). Genuine new content: the structural explanation of *why* PCP has no negative witness and *why* the universality tweak re-imports naturalness + the banned lower bound; the six-tweak kill-map; the asymmetry of Fig 10 :42 between the two verifiers. Most tweaks resolve to banked closures, so no new reach is claimed. Not spent — but any second pass on these two objects with the same coordinates would be.
2. **Anchor read too narrowly.** Slots anchored to Run 1494's eight; gates to §4/five attributes to Run 1566; bridge/seat to Run 1515; "universal" to a **proved** ∀ over all PPT, not a one-per-length property or an unproved ∀ over a circuit class; "witness" to a cheap non-producing violation at an explicit family, not a gap reduction or a completeness `π`; grade to general (all PPT / OWF terminus), not a restricted circuit-class property; fetch failures to NOT SEARCHED, never ABSENT. All constraints named; none over-claimed.
3. **Inert vocabulary.** Every operative term cites its decider: *near-miss/tweak* (§1, §6); *positive inclusion / negative witness* (§6.3, Fig 9 :60); *gap reduction as filter* (§5.1, Fig 9 :60); *universality in disguise* (§6.4, the iff); *naturalness of ¬P* (§6.4, RR three conditions in §5.2); *non-producing verifier* (Fig 10 :42, asymmetric); *action vs bits* (Fig 12 :125–130); *premise-equivalent bridge* (Run 1515); *isomer/bond* (Fig 12 :117); *route ceiling* (§0); *NOT FOUND / NOT SEARCHED* (Fig 8 :39). Delete any and a step collapses; none inert.
4. **Descriptive pricing.** No numeric "tweak score" invented. Each object typed in its own currency: O(1) queries / O(log n) coins (PCP), poly-time gap reduction (PCP equivalent), P-constructivity and one-per-length cardinality (unique property), EWL truth-table witness (bits, produced), iff premise (a lower bound, quoted and NOT banked), universal-OWF conditional form (quoted, fenced). Two currencies never summed (Fig 12 :125–130); no circuit lower banked (route ceiling); no collapse proof.
5. **Repetition as traction.** One loop per distinct tweak; A0/B0 are carried BC reference rows, explicitly not re-screened as reach. No second pass on BC's sources, AY's transports, Run 1494's ranging or Run 1566's filter derivation is claimed as reach; all are references. Failed tweaks are closed, not renamed into leads. The ECCC revisions are one evidence pool (Fig 2 :40), not three independent confirmations.

---

## 11. NEXT PIECE (no kernel-build spec — no lead survived)

**No kernel build is handed, and no kernel-build spec is written.** This is a WATSON tweak pass; a lead would have to clear all eight slots + six gates + five passes + the bridge test first, and none did. The room closes with two per-object verdicts:

- **(a) PCP positive inclusion — CLOSE: STRUCTURAL IMPOSSIBILITY at slot (iii)** (no negative witness in a positive inclusion; the "exhibited f" is a worst-case gap filter; terminus/route ceiling also fail; the conditional existence form is premise-conditional and not PCP-derived). The closing code is **NOT UNSEARCHED**: the theorem, its approximation equivalent and the terminus control are opened; the README-branch 404 and unopened lecture PDFs are NOT SEARCHED, never ABSENT, but are not the kill.
- **(b) Unique property — CLOSE: STRUCTURAL IMPOSSIBILITY at slot (ii)** (the "universal" Q is the unproved lower bound; `f` not exhibited; `¬P` is natural; constructivity is production; terminus is circuit-LB/derandomization). Exception: the OWF-variant horn (b3) is **NOT FOUND** at opened surfaces, with PDF/author-mirror bodies **NOT SEARCHED**, never ABSENT.

The atom stays **OWED**, with the same shape Run 1494 named and Room AX 1571 priced: a general-grade size-respecting bounded handle whose violation at a fixed explicit family is a cheap non-producing check, six-gate clean, both currencies priced (never summed), terminating at OWF/P≠NP — or its import from a differing closure (Fig 6 :23; Fig 8 :26–28). Every reverser above (R-a1…R-a7, R-b1…R-b7) is an **import, not a mint, and none is banked**. Body-grade portions not opened (TR19-167 PDF; author mirror; lecture-note PDFs) are NOT SEARCHED, never ABSENT (Fig 8 :39). No circuit lower bound attempted or banked (route ceiling); no collapse proof; two grades never merged; no P=NP/P≠NP claim.

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO COLLAPSE PROOF. TWO GRADES NEVER MERGED. VERDICT: NEITHER NEAR-MISS TWEAKS INTO A LEAD — (a) CLOSED AT SLOT (iii) AS STRUCTURAL IMPOSSIBILITY; (b) CLOSED AT SLOT (ii) AS STRUCTURAL IMPOSSIBILITY, WITH THE OWF-VARIANT HORN NOT FOUND AND BODIES NOT SEARCHED, NEVER ABSENT. ATOM STILL OWED. VALIDATION SEAT = THE KERNEL PLUS THE MATH/SCIENCE COMMUNITY. THE KERNEL IS THE ARBITER.
