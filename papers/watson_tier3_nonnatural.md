# WATSON-10 — Tier-3 NON-NATURAL T: the known non-natural objects that evade Razborov–Rudich, whether any is a candidate T (a poly-size exchangeability-restoring / `χ>0`-handling state), and whether a frame holds it or "import unavailable here"

Date: 2026-12-23. HEAD at start **`e5a30b6c`** (`loop_settlement_dial_split_01: split SettlementDialShadow into module chain A/B/main …`). This room commits **only its own record** (`papers/watson_tier3_nonnatural.md`). Working tree uncommitted throughout (sister session's `lean/SettlementDialShadow.lean` edit; untracked `lean/FrontierB3bShadow.olean`, `lean/SettlementDialA.lean`, `lean/SettlementDialB.lean`, `lean/buildlog.txt`) — **untouched by this record**. `lean/*.lean` NOT edited; no Lean build; no slot.

Scope: **CARRIED-BLOCKER side-investigation** into the depth-3 TC0 object. Per user ruling 2026-12-23, **TIER B** (depth-2 THR∘THR CAPP) GOVERNS the frontier-link done-when; **depth-3 TC0 is a MILESTONE toward Tier C, UNABANDONED but carried open, NOT the settlement gate** (the milestone's full done-when governs). NOT frontier-link work; carries **NO kernel evidence**. **Records + websearch/webfetch only**; python scratch in `Temp\opencode\watson_nonnatural\` **uncommitted, illustrative, NOT evidence**. **No Lean build, no Lean edit, no slot.** No P=NP/P!=NP claim, no TC0 claim. Mode: **specified** (the object is the non-natural T; the exact data dial_48–61 is the ground).

Predecessors read FIRST, in order: `papers/tier3_loop_cycle17.md` (dial_61: PARTIAL cover on a NEW boundary), `papers/watson_tier3_symmetrization.md` (WATSON-9: no function-preserving symmetrization for `χ>0`; the poly-size route = de Finetti partial exchangeability, `|T|=D_res`; residual IS C8), `papers/tier3_loop_cycle14.md` (dial_60: the order parameter `χ`), `papers/loop_settlement_dial_61.md` (the exact `χ`/cover/state data), `papers/watson_tier3_recursive.md` (WATSON-8: the recursion's shape F1–F5; the recursion must be NEW).

```
DECIDES:     is the residual "a cover for chi>0" (C8) a NATURAL object (blocked by Razborov-Rudich)
             or a NON-NATURAL one?  We find: the known non-natural objects (Williams algorithmic
             method, easy witness, meta-complexity, uniformity/advice, almost-natural/small-set,
             non-constructive, derandomization) are all LOWER-BOUND PROOF METHODS (verdicts/filters),
             NOT the poly-size STATE T.  The right FRAME exists (a closure that differs, Fig 6 :23:
             the algorithmic/derandomization/meta-complexity frame) and T would be an INSTANCE of it,
             but the instance is not exhibited: the algorithmic method reaches ACC0, not TC0, and the
             missing piece is exactly T (= the TC0 CAPP algorithm / the poly-size decorrelation state).
             So: FRAME NAMED (a request); OBJECT "import unavailable here"; the non-natural T is the
             unbounded open problem (the wall), not a bounded next stratum.
HOURS:       literature/frame leg only (websearch/webfetch; ~16 sources read). No kernel build.
PRIOR CASE:  dial_61 (cover exact on {chi=0} U {phi count-measurable}; general asymmetric = C8;
             D_res=2^Theta(n)); WATSON-9 (no function-preserving symmetrization for chi>0; route (b)=
             de Finetti partial exchangeability |T|=D_res; residual IS C8); dial_60 (order parameter
             chi; crossing chi*=0); WATSON-8 (F1-F5; the recursion must be NEW; Fig 2 :40 one pool);
             dial_48-58 (flat route exhausted at 7/2).
ANALOGUE:    the Razborov-Rudich constructivity/largeness split; Chow's almost-natural weakening;
             Williams' algorithmic method (algorithms-to-lower-bounds); the easy-witness lemma (IKW);
             meta-complexity/MCSP (Hirahara); uniformity/advice (Santhanam-Williams); the locality
             barrier (Chen-Hirahara-Oliveira-Pich-Rajgopal-Santhanam); the Naor-Reingold TC0 PRF.
LIMIT:       the world's non-natural techniques are proof methods, not states; none yields the
             poly-size T.  The only poly-size threshold-relevant objects are the PRF/PRG (Naor-Reingold;
             HHTT) -- the DUAL of T.  A poly-size T would be a TC0 CAPP algorithm, hence (via Williams)
             a TC0 lower bound; it is fenced by all three barriers plus the locality barrier.
```

---

## HONEST FRAMING (stated up front)

`dial_60`/`dial_61`/`WATSON-9` fixed the residual exactly: the depth-3 recursion EXCH (the count-state cover) is **exact on `{χ=0} ∪ {φ count-measurable}`**, and for the **general asymmetric read map** (the random wiring `A`, `#W_2/slice = 4–10 > 1`) it **fails**, with the exact state being the joint `D_res = 2^{Θ(n)}`; the residual **IS C8** (`MissingLemma_MiddleDecorrelationHyp`). `tier3_loop_cycle17.md` calls this the **TERMINUS** of the depth stratum and names the one missing component: **an exchangeability-restoring / symmetrizing transform `T` for asymmetric read maps = C8 = the depth-3 wall (fenced by natural proofs)**.

The user's 2026-12-23 steer: find a **NON-NATURAL `T`** — the import C8 already names. `T` **must be non-natural** because (world, secondary) **Naor-Reingold give a TC0 PRF** (assuming factoring/discrete-log hardness) and **Razborov-Rudich block any NATURAL (constructive + large) property from proving TC0 lower bounds**. This room answers the three questions: **(1)** what known non-natural objects/techniques evade RR; **(2)** could any serve as `T` (a poly-size exchangeability-restoring / `χ>0`-handling state); **(3)** is there a FRAME (a field whose closure differs) that holds a non-natural `T`, or is it "import unavailable here"?

**Result, clean.** The Tether decides the **shape** and the **frame**; the world supplies the **objects**. The verdict:
- **RR is a FILTER, not a verdict (Fig 9 :60).** It removes the **natural** `T` from the budget (constructive + large); it does **not** return a verdict that `T` is absent (Fig 8 :39: a search that finds nothing is never a proof of absence).
- **The non-natural `T` is a genuine import** (Fig 6 :22–:23): it adds an atom and must come from a frame whose closure differs.
- **Every known non-natural object is a PROOF METHOD (a verdict/filter), not a STATE.** The algorithmic method, easy witness, meta-complexity, uniformity/advice, almost-natural/small-set, non-constructive and derandomization frames all hold **lower-bound techniques**, not the poly-size state `T`. Per Fig 6 :24 an imported lower-bound method that is not the state `T` is a **wrong atom**, priced above starting from primitives.
- **The right FRAME is named** (the non-natural lower-bound frame: Williams' algorithmic method / derandomization / meta-complexity; a closure that differs, Fig 6 :23) and **`T` would be an INSTANCE of it** (a poly-size TC0 CAPP algorithm / the poly-size decorrelation state). But the instance is **not exhibited**: the algorithmic method reaches **ACC0** (and ACC0∘THR), **not TC0**, and the missing piece is exactly `T`. So **FRAME NAMED (a request); OBJECT "import unavailable here"**.
- **The non-natural `T` is the UNBOUNDED OPEN PROBLEM** (the wall = C8), not a bounded next stratum. The bounded dial on the **natural** side is the count-measurable stratum (`{χ=0} ∪ {φ count-measurable}`, dial_61) — already banked.

---

## QUESTION (effect terms)

- **Q.** The residual `T` ("a cover for `χ>0`", C8) is fenced by the natural-proofs barrier. **(1)** What are the known **non-natural** objects/techniques in complexity that evade Razborov–Rudich? **(2)** Could **any** of them serve as `T` — a poly-size exchangeability-restoring / `χ>0`-handling state that makes the depth-3 recursion EXCH exact? **(3)** Is there a **FRAME** (a field whose closure differs) that holds a non-natural `T`, or is it **"import unavailable here"**?

Options and where each leads:
- **A NON-NATURAL OBJECT IS A CANDIDATE `T`:** then `T` is exhibited, the depth-3 recursion is exact, and (via Williams' method) a TC0 lower bound follows.
- **NO KNOWN OBJECT IS `T` (the non-natural techniques are proof methods, not states):** then the right frame is named but the object is not exhibited; `T` is the wall, and the question is the unbounded open problem.

---

## DOMAIN CENSUS (R = arity / symmetry / scale)

- **R (the object).** Two readings of the same missing object:
  - **STATE reading (the object `T`).** A poly-size state / transform of the **read layer** that restores exchangeability (`χ→0`) **without changing the function**, or a poly-size sufficient statistic `T` (`|T|` poly) for a non-exchangeable read layer, such that the depth-3 recursion EXCH is exact. The exact data (dial_61) denies the poly-size state for the general read layer (`res=0 ⟺ |T| = D_res = 2^{Θ(n)}`).
  - **PROOF reading (the barrier object).** A **non-natural property / technique** — a lower-bound method that evades RR. This is what the world's "non-natural objects" are.
- **arity** = the read map's fan-in structure (the next layer's subsets `S_g`): the count (one symmetric functional) vs the `m` random subsets (the asymmetric wiring `A`).
- **symmetry** = the group under which the read map `φ` is invariant: `S_m` (φ count-measurable) vs the trivial subgroup (asymmetric wiring). **This is the dial the residual turns on** (dial_61).
- **scale** = `n→∞`, depth `d` fixed. The cover is a per-level state; the question is its **size** (`|T|`), not the depth. At the proof zoom, the scale is the truth-table length `N = 2^n`.

- **Domains, actors / currency / anchor (dependency order, upstream first):**
  1. **the exact data (the ground):** actors = the depth-3 circuits, the read layer `Y`, the read map `φ`, the statistic `T`; currency = the exact `χ`, `tv`, `D_res`, `#W_2/slice`; anchor = the brute-force `2^n` enumeration (dial_48–61).
  2. **`T` (the object):** actors = the read layer `Y`, the read map `φ`, the uniformization `P^unif`, the statistic/state `T`; currency = `|T|`, the symmetrization gap `R_T = TV(law φ|P, law φ|P^unif)`; anchor = the read map's symmetry group `Aut(φ)`.
  3. **the natural-proofs frame (the barrier):** actors = the property `P`, the truth table, the distinguisher; currency = **constructivity** (poly(2^n) test) and **largeness** (density `≥ 2^{-O(n)}`); anchor = the RR theorem (conditional on a PRF in the class).
  4. **the non-natural frames (the world's objects):** actors = the algorithm, the easy witness, the derandomization seed, the meta-complexity problem (MCSP); currency = the SAT-algorithm speedup / the seed length / the lower-bound frontier; anchor = the algorithm's correctness / the ground.
  5. **the Tether's own recursion (the framework):** actors = the closure, the atom, the import, the level; currency = the reach `R_T`; anchor = the ground.

- **Partition or union.** A **UNION of two pieces**: **(A)** the **object `T`** (a poly-size state/transform; denied for the general read layer by dial_61) and **(B)** the **frame** (a differing closure; the non-natural lower-bound frame). Keep them separate: the frame is **available**, the object is **not exhibited**.

- **Interchangeable? (the sharp reading).** The **flat restriction route** and the **known depth-reduction recursions** are **one evidence pool** (restriction + concentration/switching; Fig 2 :40, WATSON-8). The **natural-proofs frame** and the **flat route** are **one evidence pool** (both are "efficient tests on truth tables"). The **non-natural frame** (algorithmic method / meta-complexity) is a **differing closure** (Fig 6 :23) — the only place an import can come from. But a **lower-bound method** and the **state `T`** are **not** the same object: importing the method does not yield the state.

---

## TETHER (primary — the figures decide)

Verbatim from `watson/FIGURES_TEXT.md`. Strain-tested line by line: each quoted line must govern the **import / closure-differs / filter-not-verdict / record-separates / frame-limit / level** quantity, not a different one, or the domain is re-censused.

- **Fig 9 :60** "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
  -> **The charter of this room.** The **natural-proofs barrier is a FILTER** (a budget statement: a *natural* property is not in the budget for a TC0 lower bound). It is **not** a verdict that `T` is absent. Reading RR as a verdict on `T` is letting a filter hand you a verdict. *Governs the filter/witness quantity -> RR removes the natural T from the budget; it does not decide T.* **TRIANGULATED with Fig 8 :39.**

- **Fig 6 :21** "MINT composes inside the closure and can never add an atom."
  **Fig 6 :22** "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."
  **Fig 6 :23** "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
  **Fig 6 :24** "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives."
  -> **The import charter.** A `T` that only **re-arranges inside the flat closure** (a re-parameterization, a projection within the symmetric subspace) is a **re-mint** (Fig 6 :21) — the flat routes are exhausted at `7/2`. `T` must be an **import** (Fig 6 :22) from a frame whose **closure differs** (Fig 6 :23): the **non-natural** frame. And an imported object that is **not the state `T`** (a lower-bound method) is a **wrong atom**, priced above starting from primitives (Fig 6 :24). *Governs the import/closure-differs quantity -> T is an import from a differing closure, and a wrong atom is expensive.* **TRIANGULATED with Fig 6 :27 and Fig 13 :115-118.**

- **Fig 6 :27** "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."
  -> From **inside** the flat/natural frame, `T`'s unreachability looks the **same** whether it is **depth** (more search) or **genuine absence** (needs an atom). The figures forbid reading the flat exhaustion as proof of absence. *Governs the depth-vs-absence quantity -> the flat exhaustion does not distinguish the two.*

- **Fig 8 :34** "A frame cannot reach its own metaframe. Godel's second theorem: a consistent system cannot prove its own consistency. Tarski: truth for a language is not definable"
  **Fig 8 :37** "A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."
  **Fig 8 :39** "So a search that finds nothing is never a proof of absence."
  -> **The natural-proofs frame is a FRAME, and a frame cannot certify its own limit.** RR is a **limit statement about the natural frame** (a natural property cannot prove the TC0 lower bound), **not** a statement about `T`. The flat search for a natural `T` finding nothing is **never a proof of absence** (Fig 8 :39). *Governs the frame-limit quantity -> RR bounds the natural frame; it does not bound T.* **TRIANGULATED with Fig 9 :60.**

- **Fig 8 :45** "Two frames together reach what neither reaches alone."
  **Fig 8 :46** "Composition crosses the boundary between them, and that surplus is where imports live."
  **Fig 8 :49** "Two frames that overlap almost completely are one frame wearing two names."
  **Fig 8 :51** "Convergent derivation and adopted import look identical in the contents. Only the record of where each came from separates them, and the surplus lives only where the closures"
  -> **The union-surplus charter, and the RR structure.** The **flat route and the natural-proofs frame overlap almost completely** (one frame wearing two names, Fig 8 :49; Fig 2 :40 one pool). The **surplus is where the closures differ** (Fig 8 :45-46) — the **non-natural** frame. And the decisive structural line: **a natural `T` and a non-natural `T` are identical in CONTENTS; only the RECORD separates them** (Fig 8 :51). **RR is exactly a record-separation**: the property is the same; what fails is the **record** (constructive + large). *Governs the contents-vs-record quantity -> the non-natural T has the same contents as a natural T, with a different record.* **TRIANGULATED with Fig 6 :23.**

- **Fig 9 :19** "the witness is always imported"
  **Fig 9 :22** "arity · symmetry · scale"
  **Fig 9 :27** "describe it before you go looking, or"
  **Fig 9 :28** "any frame you pick will seem to fit"
  -> The decorrelation witness (C8) is **imported**; `T` is described in **arity · symmetry · scale** before any frame is matched; the frame must be picked **after** the residual is described, or "any frame will seem to fit". *Governs the describe-before-match quantity -> describe T's residual first, then match the non-natural frame.*

- **Fig 2 :40** "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
  -> The **natural-proofs frame** and the **flat restriction route** share **one evidence pool** (efficient tests on truth tables). Their agreement is **ONE witness**. The **non-natural frame** (algorithmic method / meta-complexity) is a **differing closure** (Fig 6 :23) — the surplus is real, not a rename. *Governs the independence-of-evidence quantity -> the natural frame and the flat route are one pool; the non-natural frame differs.*

- **Fig 12 :5** "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording."
  **Fig 12 :94** "The arrangement is the substance."
  **Fig 12 :103** "Composition is recursive, and the level decides what is irreducible."
  -> `T` must carry the **arrangement** (the decorrelation the count cannot hold); `T` is a **level** object. *Governs the arrangement/level quantity -> T carries the bond, not the ingredients.* **TRIANGULATED with Fig 12 :104.**

- **Fig 13 :115** "The set is closed. The arrangements are not. That gap is why import exists."
  **Fig 13 :118** "So a frame can search without end and still not arrive: infinite effort inside a finite reach."
  **Fig 13 :134** "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence, It cannot say which primitive is missing, because naming it would mean already holding it."
  -> The **natural frame's arrangements do not run out but add no kind** (Fig 13 :115, :118): infinite search inside the flat closure never yields `T`. `T`'s absence is a **verdict** only when the ground says so, and the frame **cannot name the missing primitive** (Fig 13 :134-135). *Governs the closure/reach quantity -> T must be an import; the frame cannot name it.*

- **Fig 5 :65** "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a"
  **Fig 5 :66** "residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."
  -> `T` is written as an **ordinary term** (the SHAPE block below) so it accrues a residual and is refusable by the same test. *Governs the shape-as-term quantity -> corroborates.*

- **Fig 10 :42** "A verifier that can reconstruct the claim cannot verify it."
  **Fig 10 :43** "Soundness requires the checker to be unable to produce what it is checking."
  -> The natural-proofs verifier (a poly-time distinguisher) **cannot** be the ground for `T`; it is a **gate** that ranks and refuses, not the ground that pays (Local Practice rule 6). *Governs the verifier/ground quantity -> the naturality audit is a gate, not the ground.*

- **Fig 1 :19** "The residual is indexed by object slot, not aggregated."
  **Fig 1 :22** "Aggregating across slots is how a live signal disappears into an average."
  -> The residual is the **read layer's** `χ>0` defect, measured **per level** (per slot), never averaged. *Governs the per-slot quantity -> corroborates.*

- **Fig 11 :39** "the answerable question is not what intelligence is, but what makes a system capable. And capability is a property of agent-and-habitat, never of the agent alone."
  -> `T` is a property of the **recursion-and-habitat** (the circuit class), not of the algorithm alone; the algorithmic method's reach depends on the class it is aimed at (ACC0 vs TC0). *Governs the agent-and-habitat quantity -> the frame's reach is class-relative.*

**Triangulation.** Fig 9 (:60 filter-not-verdict; :19 witness imported; :22 arity-symmetry-scale; :27-28 describe-before-match), Fig 6 (:21 re-mint; :22 import adds an atom; :23 closure differs; :24 wrong atom; :27 depth-vs-absence), Fig 8 (:34/:37 frame limit; :39 not-a-proof-of-absence; :45-46 union surplus; :49 one frame wearing two names; :51 contents-vs-record), Fig 2 :40 (one pool), Fig 13 (:115/:118 arrangements unbounded, reach finite; :134-135 cannot name the missing primitive), Fig 12 (:5/:94/:103-104 arrangement/level), Fig 5 (:65-66 shape as ordinary term), Fig 10 (:42-43 verifier non-access), Fig 1 (:19/:22 per slot), Fig 11 :39 (agent-and-habitat) concur with **LOW mutual overlap** on four independent points: **RR is a filter, not a verdict (9, 8)**; **T must be an import from a differing closure (6, 13)**; **natural and non-natural T have identical contents, separated only by the record (8)**; **a frame cannot certify its own limit (8, 10)**. **TRIANGULATED.** The single-pool warning (Fig 2 :40) applies to the WORLD sources and to the natural-proofs frame vs the flat route.

**Gap named.** No figure fixes the **size** of `T` (poly vs exponential) or the **runtime** of the frame; the figures name the **SHAPE** (import / closure-differs / filter-not-verdict / record-separates / frame-limit / level) and are **SILENT** on the numbers. The exact data (dial_61) supplies `D_res = 2^{Θ(n)}` for the asymmetric read map. That silence is information, not a licence for the world to decide.

**Strain test.** Fig 8 :51 ("convergent derivation and adopted import look identical in the contents; only the record … separates them") is about **two frames' atoms**, not directly about the **constructivity/largeness record** of a proof technique. Tension: is RR's constructivity/largeness the same object as the "record"? Resolution: the "record of where each came from" **is** the provenance that separates a convergent derivation from an adopted import; RR's constructivity+largeness **is** the provenance that separates a natural from a non-natural property — the **contents** (the property that rejects easy functions) are identical, only the **record** (poly-time + large) differs. So the line governs the **contents-vs-record** quantity at the proof zoom. Flagged, not strained.

**All-figures compliance (each figure, governing line or silence).**

| Fig | Governing line (verbatim, abbreviated) | Applies here |
|---|---|---|
| 1 | :19 "The residual is indexed by object slot, not aggregated."; :22 "Aggregating across slots is how a live signal disappears into an average." | The residual is the read layer's `χ>0`, per level (per slot). |
| 2 | :40 "agreement about the world is worthless when the agreeing frames share an evidence pool" | The natural frame and the flat route share one pool; the non-natural frame differs. |
| 3 | :20-21 "The chain is ordered by dependency … each link consumes what the one above produces." | The frame consumes the residual (describe T, then match the frame). |
| 4 | :28-32 the round-trip gap; :20-21 "Only the actors, the currency and the anchor change." | `T`'s error signal is the symmetrization/round-trip gap `R_T`; same machine, different frame. |
| 5 | :65-66 shape as ordinary term; :42-43 bargain | `T` written as an ordinary term; admitted iff it pays. |
| 6 | :21 re-mint; :22 import adds an atom; :23 closure differs; :24 wrong atom; :27 depth vs absence | `T` must be an import from a differing (non-natural) closure; a wrong atom (a method) is expensive. |
| 7 | :35-36 "The next room must differ from the last, and match the residual it surfaced." | The non-natural frame differs from the flat/natural frame. |
| 8 | :34/:37 frame limit; :39 not-a-proof-of-absence; :45-46 union surplus; :49 one frame two names; :51 contents vs record | RR is a frame limit (a filter); the surplus is the non-natural frame; contents identical, record separates. |
| 9 | :19 witness imported; :22 arity-symmetry-scale; :60 filter not verdict | The decorrelation witness is imported; RR is a filter, not a verdict. |
| 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it." | The naturality audit is a gate, not the ground. |
| 11 | :39 capability is agent-and-habitat | The frame's reach is class-relative (ACC0 vs TC0). |
| 12 | :5/:94 arrangement; :103-104 the level decides what is irreducible | `T` carries the arrangement; `T` is a level object. |
| 13 | :115/:118 arrangements unbounded, reach finite; :134-135 cannot name the missing primitive | The natural frame adds no kind; `T` must be an import; the frame cannot name it. |
| 14 | :147 cost open; R14-2 reading-transform | The frame's cost is open; `T` is a reading-transform. |
| Operators | :83-86 "Negation is the refusal of a claim." | The natural frame's refusal is not a verdict (a refusal of a claim, not a proof of absence). |
| Symbols | `R_T` "the gap between what was sent up and what came back down"; `closure(Γ)`, `atoms(Γ)` | `T`'s error signal is `R_T`; `T` is an atom the closure lacks. |

No figure is strained; Fig 8 :51's "record" is flagged (contents vs provenance at the proof zoom).

---

## WORLD (secondary — the non-natural objects; corroboration only)

Per the brief, the world leg covers the **known non-natural objects/techniques** and any object that restores exchangeability/decorrelates in poly size. For each source: **PREDICTS** here, then **corroborates | conflicts**. **Fig 2 :40 governs the tally** where sources share a pool.

### (a) The barrier itself, and why it is a filter

| # | Source (read) | What it says (quote) | Predicts here | Verdict |
|---|---|---|---|---|
| 1 | **Razborov & Rudich, "Natural Proofs", JCSS 55(1):24–35, 1997** | "Largeness requires that `|C_n|/|F_n| ≥ 1/N^k` for some fixed `k>0` … Constructivity. The predicate `f_n ∈ C` is in P." (via the JCSS paper and the Simons meta-complexity notes: "Usefulness … Constructivity … Largeness"). | A property that is **constructive (poly(2^n)) and large (density `≥2^{-O(n)}`)** cannot prove a TC0 lower bound (given a TC0 PRF). | **corroborates** (RR filters the NATURAL route; it is a budget statement, not a verdict on `T`). |
| 2 | **Naor & Reingold, "Number-Theoretic Constructions of Efficient Pseudo-Random Functions", JACM 46(1), 1999 (FOCS 1997)** | "these functions have the advantage of being in TC0 (the class of functions computable by constant depth circuits consisting of a polynomial number of threshold gates) … has applications to computational complexity (i.e., Natural Proofs [Razborov and Rudich 1997])". | A **TC0 PRF** exists (assuming factoring/discrete-log hardness) → RR bites at TC0 → **`T` cannot be natural**. | **corroborates** (the reason `T` must be non-natural). |
| 3 | **Werby, "Pseudorandom functions in depth-3 majority circuits and a natural-proofs barrier at threshold depth 3 from ring-LWE", Hexagon preprint `hexagon:2612.02968v1`, Dec 2026** (AI-generated text, contributor-credited, not peer-reviewed) | "Under sub-exponential ring-LWE with sub-exponentially many samples, this gives a natural-proofs barrier for polynomial-size depth-3 threshold circuits with polynomial weights, where Vardi and Shamir note none was known." | **Even at depth 3** a PRF (the Banerjee–Peikert–Rosen PRF has a poly-size `MAJ∘MAJ∘MAJ` circuit) gives a natural-proofs barrier → the **depth-3 wall is exactly at the RR frontier**. | **corroborates** (and sharpens: the barrier bites at threshold depth 3). Provenance caveat noted. |

### (b) The known NON-NATURAL objects/techniques (each: does it PREDICT a non-natural `T`?)

| # | Source (read) | What it says (quote) | Predicts here | Verdict |
|---|---|---|---|---|
| 4 | **Williams, "Non-uniform ACC circuit lower bounds", JACM 61(1), 2014** (and the algorithmic method) | "Williams showed that, for circuit classes with mild closure properties, a satisfiability algorithm beating exhaustive search by a superpolynomial factor would place NEXP outside the class … The method mixes diagonalization with algorithm design and is not known to be blocked by the natural-proofs barrier. Whether NEXP has polynomial-size TC⁰ circuits remains open." | The **algorithmic method** is a **frame whose closure differs** (an algorithm, not a property of functions) and is **not known blocked by RR**. `T` (a poly-size CAPP algorithm) **would be an instance of it**. But it reaches **ACC0**, not TC0 — the missing piece is exactly `T`. | **corroborates** (the FRAME is right; the OBJECT is missing). |
| 5 | **Murray & Williams, "Circuit lower bounds for nondeterministic quasi-polytime: an easy witness lemma for NP and NQP", STOC 2018** | "Murray and Williams strengthened the easy-witness lemma to obtain NQP ⊄ ACC⁰ … not known to be blocked by the natural-proofs barrier." | The **easy-witness / algorithmic frame** is a genuine non-natural frame (differing closure). | **corroborates** (a frame, not a state). |
| 6 | **Impagliazzo, Kabanets & Wigderson, "In search of an easy witness: exponential time vs. probabilistic polynomial time", JCSS 65(4), 2002** (the easy-witness lemma) | The easy-witness lemma: a nondeterministic machine with an accepting path has an accepting path whose witness is the truth table of a small circuit (an "easy witness"). | The **witness is imported** (Fig 9 :19); the easy-witness frame is a differing closure. | **corroborates** (a frame, not a state). |
| 7 | **Impagliazzo & Wigderson, "P = BPP if E requires exponential circuits: derandomizing the XOR lemma", STOC 1997** | The hardness→randomness tradeoff: a hard function yields a PRG that derandomizes BPP. | **Derandomization is the CONVERSE** of the lower-bound route: it consumes hardness (a PRG) and does not itself produce a lower bound or the state `T`. | **silent / same pool** (it is the other direction of the hardness–randomness tradeoff). |
| 8 | **Santhanam & Williams, "On uniformity and circuit lower bounds", computational complexity 23, 2014** | "For all k, P is not contained in P-uniform SIZE(n^k). … We prove several new unconditional lower bounds against medium-uniform circuit classes." | **Uniformity/advice** is a non-natural route (a distinguisher would need to construct the circuit). It gives **lower bounds**, not a state `T`. | **corroborates** (a frame, not a state). |
| 9 | **Chow, "Almost-natural proofs", JCSS 77(2), 2011 (arXiv:0805.1385, 2009)** | "if the largeness condition is weakened slightly, then not only does the Razborov–Rudich proof break down, but such 'almost-natural' (and useful) properties provably exist … density `2^{-q(n)}` where `q` grows slightly faster than a quasi-polynomial function." | **Violating largeness (a special / small-set property) escapes RR** — a genuine non-natural escape. But it yields a **property** (a lower-bound route), not a state `T`. | **corroborates** the escape; **conflicts** with `T` being a *state*. |
| 10 | **Hirahara (meta-complexity); Kabanets–Cai; via the ITCS'22 meta-complexity slides** | "[Razborov–Rudich'00]: MCSP ∈ P ⇒ natural property against P/poly ⇒ no PRG. … [Hirahara'18]: an approximate version of MCSP being NP-hard ⇒ average-case and worst-case hardness in NP are the same." | **Meta-complexity / MCSP** is a **differing closure** (non-black-box, non-naturalizing). It gives **lower bounds**, not the state `T`. | **corroborates** (a frame, not a state). |
| 11 | **Chen, Hirahara, Oliveira, Pich, Rajgopal & Santhanam, "Beyond natural proofs: hardness magnification and locality", ITCS 2020** (the locality barrier) | "Chen, Hirahara, Oliveira, Pich, Rajgopal and Santhanam identified the locality barrier: magnification theorems hold relative to small-fan-in oracles, while known lower-bound techniques extend to such oracle circuits." | The **locality barrier limits the meta-complexity/magnification frame**: the natural problems' lower bounds do not magnify to the target. | **conflicts** with a naive meta-complexity escape; **corroborates** that the frame is bounded. |
| 12 | **Chen, Williams & Yang, "Black-Box Constructive Proofs Are Unavoidable", ITCS 2023 (LIPIcs 287)** | "Following Razborov and Rudich, a 'natural property' … satisfies three axioms: constructivity, largeness, and usefulness. … In this paper, we reconsider the question of how to 'avoid' natural proofs." | The **non-constructive escape** is limited in the **black-box** setting: constructive proofs are unavoidable there. | **conflicts** with a naive "non-constructive `T`" escape; the escape must be **non-black-box**. |
| 13 | **Aaronson & Wigderson, "Algebrization: a new barrier in complexity theory", TOCT 1(1), 2009** | "Any proof of P≠NP will have to overcome two barriers: relativization and natural proofs … we present such a barrier, which we call algebraic relativization or algebrization." | Any viable proof (hence any `T`'s lower-bound consequence) must be **non-relativizing, non-natural, AND non-algebrizing**. | **corroborates** (adds a third constraint on `T`). |
| 14 | **Baker, Gill & Solovay, "Relativization and the P =? NP question", SICOMP 4(4), 1975** | Diagonalization relativizes; there are oracles for both `P=NP` and `P≠NP`. | `T`'s lower-bound consequence must be **non-relativizing**. | **corroborates** (a barrier `T` must evade). |
| 15 | **Hatami, Hoza, Tal & Tell, "Fooling constant-depth threshold circuits", FOCS 2021 (ECCC TR21-002)** | "a construction of the first non-trivial PRG for linear threshold (LTF) circuits of arbitrary constant depth and super-linear size … all the known hardness for LTF circuits has now effectively been translated into pseudorandomness." | A **poly-size object DOES fool threshold circuits** (the PRG), and the hardness is **tightly matched** by pseudorandomness. But this is the **DUAL** of `T` (fooling), not a CAPP state. | **corroborates** the pseudorandomness side; **conflicts** with `T` being a PRG (the PRG certifies the wall, it does not cross it). |
| 16 | **Fan, Li & Yang, "The exact complexity of pseudorandom functions and tight barriers to lower bound proofs", STOC 2022** | Tight upper/lower bounds for PRFs in `B2`/`NC1`/`TC0`; "any PRF in TC0 requires wire complexity at least `n^{1+Ω(c^{-d})}`." | The PRF/TC0 frontier is **tightly pinned**; a poly-size TC0 object is at the boundary. | **corroborates** (the object is at the frontier). |

**World tally.** The world supplies **many non-natural frames** — the **algorithmic method** (Williams; Murray–Williams; easy witness), **meta-complexity/MCSP** (Hirahara; Kabanets–Cai), **uniformity/advice** (Santhanam–Williams), **almost-natural/small-set** (Chow), **non-constructive** (Chen–Williams–Yang; limited), **derandomization** (IW), plus the **relativization** and **algebrization** barriers (BGS; Aaronson–Wigderson). **Every one of them is a LOWER-BOUND PROOF METHOD (a verdict / filter), not the poly-size STATE `T`.** The only world objects that are **poly-size and threshold-relevant** are the **PRF/PRG** (Naor–Reingold; HHTT; Fan–Li–Yang; Werby) — and those are the **DUAL** of `T`: a TC0 PRF is what **makes `T` non-natural** (RR), and a TC0 PRG is what **certifies the wall**, not what crosses it. **Fig 2 :40**: the flat route and the natural-proofs frame are **one evidence pool**; the non-natural frame is a **differing closure**, but it holds **methods**, not the **state**. **No source supplies a poly-size exchangeability-restoring state `T`.** The world **corroborates** that the frame exists and is the right shape; it **conflicts** with any claim that a known object **is** `T`.

---

## VERDICT (from the figures)

The figures decide; the world corroborates. The **exact data (dial_48–61) is the ground**.

**(1) The known non-natural objects/techniques that evade RR.** The world leg lists them, each with its escape mechanism:
- **The algorithmic method** (Williams 2014; Murray–Williams 2018; easy witness IKW 2002) — escapes RR because it is an **algorithm**, not a property of functions; "not known to be blocked by the natural-proofs barrier". **Reaches ACC0 (and ACC0∘THR), not TC0.**
- **Meta-complexity / MCSP** (Hirahara; Kabanets–Cai) — a **non-black-box** route (MCSP ∈ P ⇒ a natural property ⇒ no PRG); gives lower bounds; **bounded by the locality barrier** (CHOPRS ITCS 2020).
- **Uniformity / advice** (Santhanam–Williams 2014) — a distinguisher would need to **construct** the circuit; gives unconditional lower bounds against medium-uniform classes.
- **Almost-natural / small-set** (Chow 2009/2011) — **weakens largeness** to density `2^{-q(n)}`; the RR proof breaks down and almost-large properties provably exist.
- **Non-constructive lower bounds** — **limited in the black-box setting** (Chen–Williams–Yang ITCS 2023: black-box constructive proofs are unavoidable); the escape must be non-black-box.
- **Derandomization** (IW 1997) — the **converse** (hardness → PRG); same pool as the hardness side.
- **Relativization and algebrization** (BGS 1975; Aaronson–Wigderson 2009) — the other two barriers any `T` must evade.

By **Fig 9 :60** these are **filters and witnesses**, not verdicts; by **Fig 8 :51** a natural `T` and a non-natural `T` have **identical contents**, separated only by the **record** (constructive + large). **RR is a record-separation, not an existence statement.**

**(2) Could any of them serve as `T`? — NO known non-natural OBJECT is a candidate `T`.** Every non-natural object above is a **lower-bound proof method** (a verdict / a filter), **not the poly-size exchangeability-restoring / `χ>0`-handling STATE `T`**. By **Fig 6 :24** importing such a method **instead of the state** is a **wrong atom**, priced above starting from primitives; by **Fig 13 :115-118** the natural frame's arrangements **add no kind**. The **right FRAME exists** (the algorithmic / derandomization / meta-complexity frame — a closure that differs, **Fig 6 :23**) and **`T` would be an INSTANCE of it** (a poly-size TC0 CAPP algorithm / the poly-size decorrelation state); but the **instance is not exhibited** — the algorithmic method reaches **ACC0**, not TC0, and the **missing piece is exactly `T`**. So: **FRAME NAMED (a request); OBJECT "import unavailable here".**

**(3) A frame that holds a non-natural `T`, or "import unavailable here"?** **Both, and the distinction is the finding.** The **FRAME is named** (a request, not a refusal): the **non-natural lower-bound frame** (Williams' algorithmic method / easy witness; meta-complexity/MCSP; uniformity/advice; almost-natural/small-set; derandomization), a **closure that differs** from the flat/natural frame (**Fig 6 :23**), improved from the flat instrument that already returns `E = 7/2` and from the algorithmic method that already returns `NEXP ⊄ ACC0` (**Fig 6 :32**). The **OBJECT `T` is "import unavailable here"**: no frame **exhibits** a poly-size state/transform `T` for the asymmetric read map. By **Fig 9 :27-28** the frame was picked **after** the residual was described (in arity · symmetry · scale), so it does not merely "seem to fit".

**The non-natural `T` is the UNBOUNDED OPEN PROBLEM (the wall = C8), not a bounded next stratum.** A poly-size `T` is a **TC0 CAPP algorithm**; via Williams' method it would give a **TC0 lower bound** (a major breakthrough); it is fenced by **all three barriers** (relativization, natural proofs, algebrization) and by the **locality barrier**. The **bounded** dial on the **natural** side is the **count-measurable stratum** (`{χ=0} ∪ {φ count-measurable}`, dial_61) — an exact, cheap `(n+1)` cover that survives `χ>0`, already banked.

**Cost if wrong:** loops spent treating a **non-natural lower-bound method** as if it were the **state `T`** (a **wrong atom**, Fig 6 :24), or treating **RR as a verdict that `T` is absent** (**Fig 9 :60**, a filter read as a verdict), or reading the flat exhaustion as an absence proof (**Fig 8 :39**). **Undoable:** yes — record-only, no kernel claim, no Lean, no slot. **Reversed by:** (i) an **exhibited poly-size state/transform `T`** for the asymmetric read map that makes the depth-3 recursion EXCH exact (a genuine non-natural object); or (ii) a **proof that no poly-size `T` exists** (making the wall a theorem); or (iii) a **frame that exhibits `T`** (a named non-natural object that is a state, not a method).

---

## THE SHAPE OF THE NON-NATURAL `T` (slots / bonds / falsifiers / prices), and the frame

Written as an ordinary term (Fig 5 :65-66), with every slot/bond/falsifier traced to an exact fact or a figure line.

```
OBJECT (a non-natural T).  A poly-size state / transform of the read layer that
RESTORES EXCHANGEABILITY (chi -> 0) WITHOUT changing the function, OR a poly-size
sufficient statistic T (|T| poly) for a non-exchangeable read layer, such that the
depth-3 recursion EXCH is exact.  FINDING: no known non-natural object is this
state; the known non-natural objects are LOWER-BOUND PROOF METHODS (verdicts /
filters), not states.  The right FRAME (a closure that differs) is the non-natural
lower-bound frame; the OBJECT is not exhibited.

  SLOTS (the parts):
   - the read layer Y (law P on {0,1}^m) and its weight W = popcount(Y);
   - the READ MAP phi (the next layer's gate map / wiring A: the m subsets S_g);
   - the exchangeable uniformization P^unif (same count law; uniform on each weight slice);
   - the state / statistic T (T = W is the count cover; |T| = D_res = 2^Theta(n) for
     the general read layer);
   - the FRAME (the non-natural lower-bound frame: algorithmic method / easy witness /
     meta-complexity / uniformity / almost-natural / derandomization).

  BONDS (the relations that carry the meaning):
   - the IMPORT bond (Fig 6 :22-:23): T is an atom added from a frame whose closure
     differs -- the ONLY operator that moves the wall;
   - the RECORD bond (Fig 8 :51): the natural/non-natural split is a RECORD
     (constructivity + largeness), not a CONTENTS difference;
   - the REYNOLDS / PARTIAL-EXCHANGEABILITY bond (WATSON-9): P -> P^unif; T sufficient
     (T(x)=T(x') => P(x)=P(x')); the count is T=W;
   - the ROUND-TRIP bond (Fig 4 :28-32): R_T = TV(law phi | P, law phi | P^unif), the
     discarded arrangement re-entering; must be NON-NULL (F2);
   - the LEVEL bond (Fig 12 :103-104): T is a level object; the level decides what is
     irreducible.

  FALSIFIERS (what would break it):
   - T is poly-time computable AND large (density >= 2^{-O(n)}) -> T is NATURAL, blocked
     by RR (given a TC0 PRF) -> it is not the object;
   - T only re-arranges inside the flat closure (a projection within the symmetric
     subspace) -> a Fig 6 :21 re-mint, not the object;
   - T's round trip is null (measure-preserving) -> it measures nothing (F2, dial_49);
   - T is a variance / weight histogram -> inert (F4/F5, dial_57/58);
   - T is an instance of the algorithmic method but the method reaches only ACC0 ->
     the instance is not exhibited;
   - a non-natural T whose only escape is non-constructivity in the BLACK-BOX setting
     -> blocked by Chen-Williams-Yang (constructive proofs are unavoidable).

  PRICES (two currencies, NOT summed -- Fig 12 :125-126, :130):
   - BITS (description): |T| (poly for the object sought; D_res = 2^Theta(n) for the
     general read layer); the frame's description;
   - ACTIONS (finding out whether it holds): the per-level read law / the CAPP pass;
     the algorithmic method's SAT-algorithm speedup.

  FRAME: NAMED -- the non-natural lower-bound frame (Williams' algorithmic method /
  easy witness; meta-complexity / MCSP; uniformity / advice; almost-natural / small-set;
  derandomization), a closure that differs (Fig 6 :23), improved from the flat instrument
  that already returns E = 7/2 and from the method that already returns NEXP not in ACC0
  (Fig 6 :32).  IMPORT UNAVAILABLE for the OBJECT: no frame exhibits a poly-size state /
  transform T for the asymmetric read map; the algorithmic method reaches ACC0, not TC0,
  and the missing piece IS T.  The frame names the object and says why it is the wall;
  the object (the poly-size T) is not exhibited.
```

---

## DISTANCE (iterative question: the non-natural-T track)

- **N_before -> N_after.** Before: one named open term ("a cover for `χ>0` — a symmetrization or a poly-size sufficient statistic", re-identified as C8; "fenced by natural proofs"). After: **one decision made, one term relocated, one frame named**: the decision is that **RR is a filter, not a verdict** (Fig 9 :60) and the **non-natural `T` is a genuine import** (Fig 6 :22-:23); the relocated term is **`T` = the non-natural object = a poly-size TC0 CAPP algorithm / the poly-size decorrelation state**; the named frame is the **non-natural lower-bound frame** (algorithmic method / meta-complexity / uniformity / almost-natural / derandomization), with the **OBJECT not exhibited**. Net shift: **positive** (a decision made; the frame named; the object typed as unavailable).
- **Depth.** Zoom = the **proof/closure level** (the frame that holds `T`), a different arrangement from the flat **wire-exponent** route and from the depth-3 **state** level. The wall (C8) is **the residual**, now typed as **non-natural**.
- **error_named.** Specific: **the record** (constructivity + largeness, Fig 8 :51) and **the frame's class-reach** (ACC0 vs TC0). Not a vague obstruction.
- **ETA / triangulation.** Term count (one decision, one relocation, one frame), closure rate (one loop), and error specificity agree. **Cross-pool caution:** the flat route and the natural-proofs frame are **one evidence pool** (Fig 2 :40); the triangulation is on the **figures** (9, 6, 8, 2, 13, 12, 5, 10, 1, 11) and on the **exact data** (dial_48–61), not on the world.

---

## STOP — the three closing answers

**(i) The known non-natural objects and whether any is a candidate `T`.** The known non-natural objects/techniques are: the **algorithmic method** (Williams 2014; Murray–Williams 2018; easy witness IKW 2002), **meta-complexity / MCSP** (Hirahara; Kabanets–Cai; bounded by the locality barrier CHOPRS ITCS 2020), **uniformity / advice** (Santhanam–Williams 2014), **almost-natural / small-set** (Chow 2009/2011), **non-constructive lower bounds** (limited by Chen–Williams–Yang ITCS 2023), **derandomization** (IW 1997), and the **relativization** (BGS 1975) and **algebrization** (Aaronson–Wigderson 2009) barriers. **Every one is a LOWER-BOUND PROOF METHOD (a verdict / filter), NOT the poly-size STATE `T`.** **No known non-natural object is a candidate `T`.** The right **FRAME** exists (a closure that differs, Fig 6 :23) and `T` would be an **instance** of it; but the instance is **not exhibited** (the method reaches ACC0, not TC0). The only poly-size threshold-relevant world objects are the **PRF/PRG** (Naor–Reingold; HHTT), the **dual** of `T`.

**(ii) Does a non-natural `T` exist / which frame holds it; exact shape (slots/bonds/falsifiers/prices) + frame, or "import unavailable here"?** The **FRAME is NAMED** (the non-natural lower-bound frame: Williams' algorithmic method / easy witness; meta-complexity / MCSP; uniformity / advice; almost-natural / small-set; derandomization — a closure that differs, **Fig 6 :23**). The **SHAPE is the block above**: **slots** (read layer `Y`, read map `φ`, uniformization `P^unif`, state/statistic `T`, the frame); **bonds** (the import bond; the record bond `constructivity + largeness`; the Reynolds / partial-exchangeability bond; the round-trip gap `R_T`; the level bond); **falsifiers** (poly-time AND large ⇒ natural, blocked by RR; a re-mint inside the flat closure; a null round trip; a variance/histogram; a black-box non-constructive escape); **prices** (bits: `|T|`, the frame's description; actions: the per-level read law / the CAPP pass / the SAT speedup). **"Import unavailable here" applies to the OBJECT**: no frame **exhibits** a poly-size state/transform `T` for the asymmetric read map. The figures do **not** exclude `T` (Fig 9 :60 filter-not-verdict; Fig 8 :39 not-a-proof-of-absence); the existence of a non-natural `T` is **left open** and is the wall.

**(iii) A genuine next stratum, or the unbounded open problem?** **The non-natural `T` is the UNBOUNDED OPEN PROBLEM** (the wall = C8). A poly-size `T` is a **TC0 CAPP algorithm**; via Williams' method it would give a **TC0 lower bound** (a major breakthrough); it is fenced by **all three barriers** (relativization, natural proofs, algebrization) and by the **locality barrier**. It is **not** a bounded next stratum. The **bounded** next stratum is on the **natural** side: the **count-measurable dial** (`{χ=0} ∪ {φ count-measurable}`, dial_61) — an exact, cheap `(n+1)` cover that survives `χ>0`. **No new room on the non-natural closure**: the residual is C8; a further search on the same closure would **rename** (strict WATSON five-failure rule). Reopen only on a genuinely new object (an exhibited poly-size `T`, or a proof of its impossibility).

**No termination change, no frontier jump. No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.

---

## §Receipts

- **Build: NONE** (records + websearch/webfetch only, per brief; no slot use; no Lean; `lean/*.lean` untouched — sister session's uncommitted `SettlementDialShadow.lean` edit + untracked `FrontierB3bShadow.olean` / `SettlementDialA.lean` / `SettlementDialB.lean` / `buildlog.txt` present throughout, untouched).
- **Scratch (python-only, uncommitted, NOT cited as evidence):** `Temp\opencode\watson_nonnatural\wnn.py` — an **illustrative** print of the RR constructivity/largeness arithmetic (largeness floor `2^{-O(n)}`, constructivity `poly(2^n)`) and Chow's almost-natural density `2^{-q(n)}` (q just past quasi-polynomial), showing the gap between a NATURAL property and an almost-natural one. **Not evidence**; no number here is used in the verdict.
- **Exact data read:** dial_61 (`χ` table; cover exact on `{χ=0} ∪ {φ count-measurable}`; `D_res=2^{Θ(n)}`; `#W_2/slice=4–10`), WATSON-9 (no function-preserving symmetrization for `χ>0`; route (b)=de Finetti partial exchangeability, `|T|=D_res`; residual IS C8), dial_60 (order parameter `χ`; crossing `χ*=0`), dial_48–58 (flat route exhausted at `7/2`; F1–F5), via the cycle records and `lean/FrontierTC0Shadow.lean` (:123 C2, :148 C8).
- **HEAD:** start **`e5a30b6c`**. This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.

---

## SOURCES

Tether figures (PRIMARY): `watson/FIGURES_TEXT.md` — Fig 9 :19,:22,:27,:28,:60; Fig 6 :21,:22,:23,:24,:27,:28,:32; Fig 8 :34,:37,:39,:45,:46,:49,:51,:53; Fig 2 :40; Fig 13 :115,:118,:134-135; Fig 12 :5,:94,:103-104,:125-126,:130; Fig 5 :42-43,:65-66; Fig 10 :42-43; Fig 1 :19,:22; Fig 11 :39; Fig 4 :28-32; Fig 3 :20-21; Fig 7 :35-36; Fig 14 :147,:154-155 (R14-2); Operators :83-86; Symbols `R_T`,`closure(Γ)`,`atoms(Γ)`.

In-repo rows read: `papers/tier3_loop_cycle17.md` (dial_61 TERMINUS; the missing `T`); `papers/watson_tier3_symmetrization.md` (WATSON-9); `papers/tier3_loop_cycle14.md` (dial_60); `papers/loop_settlement_dial_61.md` (the exact cover data); `papers/watson_tier3_recursive.md` (WATSON-8, F1–F5); `lean/FrontierTC0Shadow.lean` (:123 C2 `MissingLemma_MidWireRestrictionHyp`; :148 C8 `MissingLemma_MiddleDecorrelationHyp`).

World (SECONDARY; each read, quoted above):
1. Razborov & Rudich, *Natural Proofs*, JCSS 55(1):24–35, 1997, https://www.cs.toronto.edu/tss/files/papers/1-s2.0-S002200009791494X-main.pdf ; Simons meta-complexity notes, https://simons.berkeley.edu/sites/default/files/2023-05/meta-complexity-23.pdf
2. Naor & Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random Functions*, JACM 46(1), 1999, https://static.aminer.org/pdf/PDF/000/951/256/number_theoretic_constructions_of_efficient_pseudo_random_functions.pdf ; Allender, *Complexity of…*, https://www.cs.rutgers.edu/~allender/papers/csr.pdf
3. Werby, *Pseudorandom functions in depth-3 majority circuits and a natural-proofs barrier at threshold depth 3 from ring-LWE*, Hexagon preprint `hexagon:2612.02968v1`, Dec 2026, https://hexagonmath.org/2612.02968v1 (AI-generated text, not peer-reviewed)
4. Williams, *Non-uniform ACC circuit lower bounds*, JACM 61(1), 2014; Knowen summary, https://knowen.org/nodes/36720 ; Santhanam, *Ironic Complicity: Satisfiability Algorithms and Circuit Lower Bounds*, https://www.imsc.res.in/~arvind/columns/column106.pdf
5. Murray & Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an easy witness lemma for NP and NQP*, STOC 2018, https://portal.acm.org/doi/10.1145/3188745.3188910 ; Chou, *The Easy Witness Lemma*, https://cnchou.github.io/notes/easywitness.html
6. Impagliazzo, Kabanets & Wigderson, *In search of an easy witness: exponential time vs. probabilistic polynomial time*, JCSS 65(4), 2002
7. Impagliazzo & Wigderson, *P = BPP if E requires exponential circuits: derandomizing the XOR lemma*, STOC 1997
8. Santhanam & Williams, *On uniformity and circuit lower bounds*, computational complexity 23, 2014, https://www.pure.ed.ac.uk/ws/files/19475310/Santhanam_Williams_2014_On_Uniformity_and_Circuit_Lower_Bounds.pdf
9. Chow, *Almost-natural proofs*, JCSS 77(2), 2011 (arXiv:0805.1385, 2009), https://arxiv.org/abs/0805.1385v3
10. Meta-complexity slides (ITCS 2022), https://cnchou.github.io/docs/research/slides/slides-itcs22.pdf ; Hirahara, *Symmetry of Information from Meta-Complexity*, CCC 2022, https://drops.dagstuhl.de/storage/00lipics/lipics-vol234-ccc2022/LIPIcs.CCC.2022.26/LIPIcs.CCC.2022.26.pdf
11. Chen, Hirahara, Oliveira, Pich, Rajgopal & Santhanam, *Beyond natural proofs: hardness magnification and locality*, ITCS 2020 (the locality barrier), https://ora.ox.ac.uk/objects/uuid:f2fe5da6-1b6d-4147-88b5-85e9d818a559/files/df1881m308
12. Chen, Williams & Yang, *Black-Box Constructive Proofs Are Unavoidable*, ITCS 2023 (LIPIcs 287), http://dagstuhl.sunsite.rwth-aachen.de/volltexte/2023/17538/pdf/LIPIcs-ITCS-2023-35.pdf
13. Aaronson & Wigderson, *Algebrization: a new barrier in complexity theory*, TOCT 1(1), 2009, https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/SCOTT/alg.pdf
14. Baker, Gill & Solovay, *Relativization and the P =? NP question*, SICOMP 4(4), 1975
15. Hatami, Hoza, Tal & Tell, *Fooling constant-depth threshold circuits*, FOCS 2021 (ECCC TR21-002), https://eccc.weizmann.ac.il/report/2021/002/download
16. Fan, Li & Yang, *The exact complexity of pseudorandom functions and tight barriers to lower bound proofs*, STOC 2022, https://eprint.iacr.org/2021/1079.pdf
