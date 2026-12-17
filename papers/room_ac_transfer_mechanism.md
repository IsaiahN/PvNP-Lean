# ROOM AC — the O-relativizing average-case reduction's technique class (Cor 1.4 Stage 2)

*Document-only WATSON loop. No builds, no record edits, no commits, no kernel work,
no lower bound attempted or banked. Tether first, world second. Every reading is per
object; nothing is averaged. Two grades kept apart; every conditional premise stays
formally open. This room writes ONLY this artifact (registration: `papers/room_ac_transfer_mechanism.md`).*

---

## FIVE-LINE HEADER (verbatim from `room_registrations.md`, ROOM AC)

- DECIDES: if a named transfer mechanism for the O-relativizing average-case reduction at Wee's O exists [the encoding-aware/PCP-based reductions and the adaptive reductions HN26's own section 1.3 names past the AGGM cap] -> register it and price the Stage 2 firing; if the technique class's own coordinates close [AGGM/HMX10-style caps reaching the adaptive/code-aware class] -> close as CAP-COORDINATE-NAMED, keep Stage 2 OWED. A = B -> do not run it.
- HOURS: one document pass; web reads marked NOT SEARCHED on failure.
- PRIOR CASE: Run 1545 (Stage 1: the wall confirmed at Wee's O), Run 1544 (the two-stage scoping), Runs 1448-1451 (Proposition P; the O-monotone extraction), Runs 1472-1476 (the adaptive-reduction import and its cap).
- ANALOGUE: a transfer mechanism is a coordinate mismatch between the reduction class and the oracle's structure [actors / currency / anchor = the reduction class / the mechanism / Wee's O].
- LIMIT: an O-specific proof is required; a relativizing cap closes the class but never the route; state which coordinate each candidate technique touches.

A ≠ B: the searched class is the *transfer technique at a fixed oracle* (Wee's `O`, under
`h^O`); the banked `A`-side objects are the unconditional `σ1`-hardness statement (killed
relativizingly by Proposition P, Run 1448) and the unrelativized AGGM inversion cap
(Runs 1472–1476). The Stage 2 object is the *implication* `(RelCor1.4)_O`. The loop runs.

---

## QUESTION

Is there a **named** O-specific transfer / encoding-aware / PCP-adaptive reduction
mechanism that could discharge Stage 2 — the relativized Corollary 1.4 at Wee's `O` —
or do the candidates fail at named barrier coordinates?

Stage 2's target, fixed by Runs 1444/1449/1450/1544/1545 and not re-derived here:

> `(RelCor1.4)_O`: at `O = (V^π, V_f, T, PSPACE)` (Wee, TCC 2006), under `h^O`,
> `DistNP^O ⊄ HeurBPP^O ⇒ (GapLearn^O_{σ1}, D^O) ∉ HeurBPP^O`
> for some poly-time samplable `D^O` with advice `ℓ`, `σ1 = ℓ^{1−o(1)}`, `γ = o(1)`.

Stage 1 (Run 1545) assembled only banked pieces — Wee's hard-on-average
`L ∈ NP^O ∩ coNP^O`, the O-monotone `K^O` extraction, the unrelativized
GapDMMSA→GapLearn transfer — and confirmed the wall: the core step (HN26 Theorem 1.8,
the PCP/Minzer step) has no O-specific substitute among banked pieces. Stage 2 fires
only on a *named* transfer mechanism (Run 1544, F-1). This room searches for that name.

**Named vs vague, fixed before the search.** A *named mechanism* must state, in effect
terms: (i) the carrier step/theorem, (ii) its input and output, (iii) which coordinate of
`O` (or of the reduction class) it touches, (iv) its parameters (`σ1, γ, ℓ, s`, advice),
and (v) a correctness condition checkable at `O`. A *vague route* is a class label
("adaptive", "encoding-aware", "PCP-based", "code-aware") with no such step. Class labels
alone do not fire Stage 2.

Sub-questions, each answered separately in the VERDICT:

- **Q1.** The Minzer–Zheng star-projection PCP → monotone compilation (HN26 Thm 1.8), relativized at `O`?
- **Q2.** The local-checkability route (AIV LCT / Fortnow Thm 11) at `O`?
- **Q3.** Jutla–Patthak–Rudra: does the relativizing part of the PCP proof (gap amplification) supply the step?
- **Q4.** Chiesa–Liu random-oracle PCP impossibility: does its coordinate reach Wee's `O` and kill the PCP route there (F-2)?
- **Q5.** GKLO's PRG-avoiding (`pK^t`) relativization?
- **Q6.** Hirahara 2018's non-black-box (code-access) worst-to-average-case reduction?
- **Q7.** Adaptive reductions past AGGM (HN21/GK23 boosting; CAND-1/CAND-2, Runs 1475–1476) as an O-transfer?
- **Q8.** An HMX10-style cap reaching the adaptive/code-aware class at GapLearn (the DECIDES second horn)?
- **Q9.** The Ko/Hir22 self-referential encoding oracle, repurposed as a hardness transfer at `O`?
- **Q10.** Wee's own components (`PSPACE`, trapdoor `T`, `V^π/V_f`) as O-specific transfer atoms?
- **Q11.** Overall: DECIDES horn, and falsifiers F-1/F-2/F-3?

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity · symmetry · scale"; Fig 9 :27-28
"describe it before you go looking, or any frame you pick will seem to fit"):

**R = the missing named step that carries `DistNP^O ⊄ HeurBPP^O` at Wee's `O` into
`(GapLearn^O_{σ1}, D^O) ∉ HeurBPP^O`** — not the source hardness (banked), not the
extraction (O-monotone, banked), not the AGGM cap (a different barrier, Run 1472).

### Arity (eight slots, read separately)

| slot | object | not to be confused with |
|---|---|---|
| 1 | the **source**: `(L, D_L)`, `L ∈ NP^O` hard vs `HeurBPP^O` | Wee's `L` is banked; it is the hardness source, not the mechanism (Run 1545) |
| 2 | the **core step**: `NP^O → GapDMMSA^O` (PCP/Minzer + monotone compilation) | the GapDMMSA→GapLearn step (secret sharing + extraction, O-monotone at the parent's standard) |
| 3 | the **transfer**: Levin average-case transfer along the reduction | oracle-uniform *as a derivation* (Run 1450); it transfers whatever correctness the core has, and no more |
| 4 | the **oracle**: `O = (V^π, V_f, T, PSPACE)` | the PSPACE oracle (Proposition P), Hir22's `O_H = A+B` (Run 1451), Fortnow's/Chiesa–Liu's refuting oracles — four different coordinates, never averaged |
| 5 | the **access model**: `h^O` (standard oracle TM) | the PCP pointer model (JPR); the Sam/HMX10 oracle class |
| 6 | the **statement form**: the implication `RelCor1.4` | unconditional `σ1`-hardness at an oracle (Proposition P kills only the second, relativizingly) |
| 7 | the **reduction class**: nonadaptive black-box / nonadaptive / adaptive (`T` rounds, `P` paths) / code-access | rounds ≠ paths (Run 1476); code-access ≠ adaptivity (Run 1475) |
| 8 | the **parameters**: `σ1 = ℓ^{1−o(1)}`, `γ = o(1)`, advice `ℓ`, `s`, `m·ℓ` witness bits | `σ = C·ℓ` (Thm 1.12 cap), `σ = ℓ/polylog ℓ` (CAND-2 window) |

### Symmetry

**Asymmetric, and the asymmetry is the whole Stage 1/Stage 2 split.** "Correct at `O`"
and "fails at some oracle" are separate one-oracle statements (Run 1450): one refuting
oracle kills "correct at every oracle"; no refuting oracle read is *at* `O`. Likewise
Proposition P kills a relativizing proof of *hardness* (false at PSPACE) but not a
relativizing proof of the *implication* (vacuous at PSPACE, hypothesis false) — and a
proof *at `O`* may use facts true at `O`. All three readings are kept apart.

### Scale

Per oracle (Wee `O` / PSPACE / `O_H` / random `R` / Fortnow's `A`); per parameter regime
(`σ1` vs `C·ℓ` vs `ℓ/polylog ℓ`); per schedule (`P` poly vs superpoly, `T = O(1)` vs
`ω(1)`); per access model. Four scales, never averaged (Fig 1 :19 "The residual is
indexed by object slot, not aggregated.").

### Actors / currency / anchor, per domain (registration ANALOGUE)

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| reduction class (searched) | the reduction `R^O`, its schedule, its code access | bits (`σ1·s`, `ℓ`, `m·ℓ`) + actions (queries, rounds, paths) — never summed (Fig 12 :125-126) | correctness of the core step at `O` |
| Wee's `O` (anchor frame) | `V^π`, `V_f`, trapdoor `T`, PSPACE oracle; Wee's `L` | `O`-queries (actions); hardness vs `P/poly^O` | `DistNP^O ⊄ HeurBPP^O` — true at `O`, false at PSPACE (Run 1449) |
| PCP step | MZ26 final PCP, star-projection constraints, monotone compiler | alphabet `R`, leaf size `ℓ`, soundness `ζ` | NP-hardness of star-projection `(m+1)`-CSP — at `O`: unread |
| adaptive class | boosting/MWU schedule, `GapLearn` oracle | rounds `T`, paths `P` (actions); witness `m·ℓ` bits | Thm 1.12's absorption (`σ ≥ C'·ℓ`, schedule-invariant, Run 1475 OBS-1) |

### Partition or union?

A **union** of overlapping conditions, read separately (Fig 9 :54-58): "the PCP theorem
fails at some oracle", "the adaptive class is capped", "the extraction is O-monotone" and
"`RelCor1.4` holds at `O`" share fields but are different questions. In particular
**"Theorem 1.3 is non-relativizing" is not "`RelCor1.4` is false at `O`"** (Run 1450),
and **AGGM/HMX10 caps are not relativization caps** (Run 1472: distinct objects).

### Dependency order (Fig 3)

Conventions (`h^O`) → implication form (`RelCor1.4` vs hardness) → core step at `O`
(PCP) → remaining steps (transfer, extraction) → adaptive/code-access class → caps →
verdict. Upstream first: a step whose input never arrives cannot be diagnosed.

---

## TETHER

Quoted verbatim from `watson/FIGURES_TEXT.md` as `Fig N :line` **before** the world was
consulted. Each line is strain-tested against the quantity it governs. No figure line
names `GapLearn`, `PCP`, `σ1`, an oracle, or a reduction; the bridge from shape to these
terms is the reader's inference and is recorded as GAP.

### T1 — import moves the wall; a mechanism must be imported, not renamed

> Fig 6 :12 "source gate: provenance"
> Fig 6 :13 "shadow test: explains a gap"
> Fig 6 :21 "MINT composes inside the closure and can never add an atom."
> Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."
> Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
> Fig 6 :24 "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives."

*Strain test.* The core step is outside the banked closure (Stage 1). A candidate counts
only if its provenance is a differing frame *and* it passes the shadow test at `O`:
correctness of the No-case at `σ1`. A class label with no step is a renaming, priced at
:24. **Applies** — this is the DECIDES shadow test in figure form.

### T2 — record grows, reach falls (Proposition P's shape)

> Fig 6 :41 "AMENDMENT · the wall moves outward on import. It also moves inward, and this figure is silent on that."
> Fig 6 :42 "What is recorded only grows. What is reachable is derived, and it can fall."
> Fig 6 :43 "something was added rather than because anything was deleted. So the closure and the reach are two quantities: one monotone, one not."

*Strain test.* Adding oracle access grows the record (`K^O` extraction, PSPACE ⊆ `P^O`)
while the reach — which reductions are correct — falls at PSPACE (Proposition P) and at
Fortnow's/Chiesa–Liu's oracles. The two quantities are read separately; neither verdict
transfers to `O`. **Applies.**

### T3 — search finding nothing is not absence; underivable ≠ unreachable

> Fig 8 :39 "So a search that finds nothing is never a proof of absence."
> Fig 8 :40 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are"
> Fig 8 :41 "different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is"
> Fig 8 :42 "already in the closure and was not found, so the remedy is more search, not another atom. Importing against a budget limit adds an atom"

*Strain test.* "No O-mechanism found" is unreachable-at-this-budget until a refuting
oracle *at* `O` is exhibited; "PCP fails somewhere" is underivable-at-that-oracle, not
at `O`. The distinction decides Q4 and the F-2 status. **Applies.**

### T4 — the witness/mechanism is imported; filters are not verdicts

> Fig 9 :19 "the witness is always imported"
> Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
> Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

*Strain test.* Barrier theorems (AGGM, HMX10, Fortnow, Chiesa–Liu) are filters on the
budget; the Stage 2 mechanism would be the verdict-witness. Reading a filter at another
oracle/coordinate as a verdict at `O` is exactly the forbidden move. **Applies.**

### T5 — two currencies do not add (the adaptive class's obstruction shape)

> Fig 12 :125 "A composition costs in two currencies, and they do not add."
> Fig 12 :126 "Bits price the description. Actions price finding out whether it holds."

*Strain test.* Adaptivity spends actions (rounds/paths); the AM absorption debt is bits
(`m·ℓ` per query). No schedule retires a description debt by spending actions — Run 1475
OBS-1 is this line at work. **Applies** to Q7/Q8.

### T6 — a barrier is a coordinate mismatch; its cost is open

> Fig 14 :145 "Partial complementarity theorems, in any domain's own language: named setups proven unable to hold the two readings at once. The complete"
> Fig 14 :146 "statement is what is open; a collapse would be a composition holding both readings in one pass, and a completion its proven non-existence."
> Fig 14 :147 "The reading-composition is legal and unbounded, and its cost is the open question."
> Fig 14 :163 "the anti-argument clause: you cannot argue with the image on the surface - corrections are re-coordinations, never counter-"
> Fig 14 :164 "projections. And the barrier is a coordinate mismatch: the universal reader's design excludes the target's coordinates (its"

*Strain test.* Every cap in this room excludes by coordinate (nonadaptive; `Sam_{O(1)}`;
random oracle; pointer model). Naming the coordinate is the registration LIMIT; whether
the cap's coordinate *is* `O`'s is the open completion. **Applies** — decisive for Q8.

### T7 — carry, never author; the verifier cannot produce what it checks

> Fig 10 :37 "it carries only what it did not author, and as little as it can"
> Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it."

*Strain test.* A Stage 2 proof may *carry* Wee's hardness and the O-monotone extraction;
it may not *author* O-specificity by naming `NP^O ⊄ P^O` without a step that consumes it
(Run 1450). Code-access on the verifier's side collapses into production (Run 1475).
**Applies.**

### T8 — shared evidence is one witness

> Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

*Strain test.* AGGM, HMX10 and the HN26 absorption are all AM/interactive-proof evidence;
their agreement that "adaptive is not excluded/capped" is one pool, not independent
confirmation either way (Run 1476). **Applies** to Q7/Q8 crediting.

### Triangulation / strain summary

- **Triangulated:** T1+T4 (mechanism must be an imported step passing the `O` shadow
  test), T2+T3 (per-oracle reach, search ≠ absence), T5+T6 (currency/coordinate caps),
  T7 (carry-not-author). All agree: no class label fires Stage 2.
- **Single-source:** that the MZ star-projection step is *the* core step is W1 (HN26) read
  against T1. No figure names it.
- **Strain recorded:** "atom/import/witness" strain when applied to oracles and reductions
  (carried from Runs 1448–1450); "encoding-aware" is a corridor coinage (Run 1442's
  relativizing-branch room), not a figure term and — see W11 — not found as a standard
  complexity term this session.
- **Where the Tether is silent:** whether any mechanism is correct *at `O`* is a GAP for
  the world to corroborate, never for the figures to decide.

---

## WORLD

Each source was opened this session, or is explicitly marked carried from a prior loop
that opened it, or NOT SEARCHED. Search-returned PDF text is quoted as returned.
World only corroborates.

### W1 — Hirahara & Nanashima, "A Sharp Characterization of Pessiland" (HN26)

Shuichi Hirahara and Mikito Nanashima, ECCC TR26-052 rev.1 (STOC 2026). Local rev.1 text
read this session at lines 380–539 and 1522–1620 (grep + read).

> §1.3 (lines 389–394): "The first barrier is the relativization barrier. Wee [Wee06] presented an oracle under which Pessiland exists, and thus non-relativizing proofs are necessary for ruling out Pessiland. In fact, Theorem 1.3 is non-relativizing (see [Ko91; Hir22]). Thus, it may be possible that the inapproximability factor σ(ℓ) = O(ℓ) of Theorem 1.5 can be improved to σ(ℓ) = ℓ1−o(1) by relativizing proofs, which is sufficient for ruling out Pessiland. Whether there is a relativizing barrier for improving Theorem 1.5 or not is left as an important open question."

> §1.3 (lines 395–414): AGGM — "any problem reducible to the task of inverting one-way functions via randomized nonadaptive reductions is in coAM"; Theorem 1.12 caps parametric-honest *nonadaptive* reductions to GapLearn at `σ = C·ℓ`; "adaptive reductions could offer a viable path toward overcoming this barrier" (boosting; HN21, GK23).

> §2 (lines 441–452): the chain is (1) NP → GapDMMSA, (2) Hir22's GapDMMSA → GapLearn, (3) GapLearn → inversion; "The first reduction maps each 3-SAT instance to a GapDMMSA instance … The key input is the near-optimal k-CSP hardness theorem of Minzer and Zheng [MZ26], together with a monotone compilation of the star-projection constraints produced by their PCP."

> §2.1 (lines 500–526): MZ26 gives NP-hardness of `(m+1)`-CSP distinguishing value `≥1−δ` from `≤ R^{−(1−ξ)m}`; HN26 observe the final PCP's constraints have star-projection form (one center `y`, leaves `x1..xm`, projections `π_{e,i}(a_i)=b`) and compile each into a monotone formula with at most `(m+1)R` leaves, avoiding the DNF bottleneck.

> §4.3 (lines 1522–1538): "We observe that the Minzer–Zheng theorem … has a star-projection structure … Lemma 4.9. … The final composed PCP of Minzer–Zheng for arity `q` has a value-preserving representation as a star-projection `(m+1)`-CSP."

**Reads.** The corridor's "encoding-aware" step *is* this star-projection compilation:
a named, structural use of the final PCP's encoding — at the unrelativized oracle only.
HN26 name no relativized version, no `O`-check, and no encoding-aware label for it.
MZ26's own full text (its internal PCP steps) is **NOT SEARCHED** this session; only
HN26's description of its final PCP is read.

### W2 — Wee, "Finding Pessiland" (TCC 2006)

Hoeteck Wee, TCC 2006, LNCS 3876, pp. 429–442. Search-returned PDF text read this
session (GWU author PDF); full text not re-opened page-by-page this session — the oracle
inventory below is carried from Runs 1448/1451, which opened it.

> "For each `n`, we have an oracle `V_π`, for some permutation `π ∈ Π_n`. In addition, we provide access to a PSPACE oracle." … "`V_f(x,y) = 1 if f(x)=y, 0 otherwise`" … "we define a 3-tuple `(V_π, V_f, T)` where … `T` is a trapdoor permutation oracle for computing `π_y` and `π_y^{−1}` if given `(w,y)` such that `f(w)=y`. The trapdoor permutation oracle yields an efficient prover for the YES instances."

**Reads.** `O`'s components are: random-permutation verification, random-function
verification, a trapdoor (YES-side prover), and PSPACE. No component is a PCP verifier,
a local-checkability certificate, or a GapLearn statement. The trapdoor faces the
completeness side; Stage 2 needs the No-case soundness side.

### W3 — Fortnow, "The Role of Relativization in Complexity Theory" (1994), and AIV local checkability

Lance Fortnow, 1994; Arora–Impagliazzo–Vazirani, "Relativizing versus Nonrelativizing
Techniques: The Role of Local Checkability" (manuscript 1992). Search-returned PDF text
read this session; both were opened by Run 1450.

> Fortnow Thm 5.2 (as returned): "For some oracle `A`, `NP^A` is not contained in `∪_j PCP^A(n^j; n^k)` for any fixed `k`."
> Fortnow Thm 11 (as returned): "If `O` is any oracle that satisfies local checkability, • `IP^O = PSPACE^O`, • `MIP^O = NEXPTIME^O`, and • `PCP(log n,1)^O = NP^O`."
> AIV Thm 7 (as returned): "If `O` is an oracle that is consistent with LCT, then (i) `NP^O = NP` (ii) `O ∈ NP ∩ co-NP`." … "Adding the 'local-checkability' axiom … enables us to model all relativized worlds in which computations are locally checkable. In such worlds the power of the oracle turns out to be very restricted."

**Reads.** Local checkability is a *named sufficient condition* for `PCP^O = NP^O`, but
its model oracles are exactly the weak ones (`O ∈ NP∩coNP`, classes collapse to the
unrelativized ones). Wee's `O` is not such a model on the banked record (`PSPACE ⊆ P^O`,
`NP^O ⊄ P^O`); no source read checks LCT at `O`, and the AIV proof shape says the check
cannot pass in the strong form. This excludes the *sufficient route*, not `PCP^O = NP^O`.

### W4 — Jutla, Patthak, Rudra, "On the Relativization of Probabilistically Checkable Proofs" (2005)

Opened this session via the authors' page (abstract, full text).

> "It is known that the PCP theorem `NP = PCP(log n, 1)` does not relativize. … we show that the gap amplification part of the proof *does* relativize. On closer scrutiny, this surprising result turns out to be due to the way oracles are accessed by the relativized PCP machine. … We revisit our results by looking at a stronger oracle access mechanism proposed by Fortnow which we call the *pointer model*. We refine the pointer model … and show that in this oracle access model the gap amplification step of the PCP theorem *does not* relativize."

**Reads.** Even the relativizing *part* of the PCP proof is access-model-relative: true
under the traditional oracle-TM reading, false under Fortnow's pointer model (which the
authors argue is the right one for PCPs). Gap amplification is in any case a sub-step,
not the MZ star-projection hardness HN26 consumes.

### W5 — Chiesa & Liu, "On the Impossibility of Probabilistic Proofs in Relativized Worlds" (ITCS 2020)

Alessandro Chiesa and Siqi Liu, ITCS 2020, LIPIcs 151, 57:1–57:30. DROPS page opened
this session; search-returned PDF text read for the theorem statements.

> Abstract (DROPS entry): "We prove several impossibility results for probabilistic proofs relative to natural oracles."
> Thm 2 (informal, as returned): "Let `R` be the random oracle. For any `t`, `DTIME(t)^R ⊄ PCP(o(t), o(t))^R` and `NTIME(t)^R ⊄ PCP(poly(t), o(t))^R`."
> Thm 5 (informal, as returned): the separation holds with probability 1 over `R` ("`R` is particularly 'hard' for PCPs").

**Reads.** A named barrier at the *random-function* coordinate — the coordinate Wee's
`V^π/V_f` components neighbour, but not `O` itself: `O` also carries the fixed PSPACE
oracle and the trapdoor `T`, and Chiesa–Liu's proof (functions agreeing on few points
are indistinguishable to a low-query verifier) is stated for the random oracle, not
transferred to `(V^π, V_f, T, PSPACE)`. No source read performs that transfer.

### W6 — Goldberg, Kabanets, Lu, Oliveira (GKLO 2022) — carried, with this session's search text

Halley Goldberg, Valentine Kabanets, Zhenjian Lu, Igor Oliveira, "Probabilistic
Kolmogorov Complexity with Applications to Average-Case Complexity," CCC 2022. Opened
by Run 1450 (Dagstuhl PDF); this session's search returned the Warwick PDF text incl. the
PRG remark. Not re-opened in full this session.

> Carried (Run 1450): GKLO's proofs relativize because `pK^t` avoids the PRG; the deterministic worst-to-average-case reduction at `DistNP` (PRG-based, [BFP05]) is *not known* to relativize, while at `DistΣ_2^P ⊆ AvgP` it does; there is an oracle with `DistPH^O ⊆ AvgP^O` but `UP^O ∩ coUP^O ⊄ BPTIME^O[2^{n/ω(log n)}]`.

**Reads.** The relativizing mechanism (avoid the PRG via `pK^t`) attaches to GKLO's
worst-case upper-bound theorem, a different shape from HN26's many-one distributional
completeness `RelCor1.4`. At `O` the hypothesis is error-prone `DistNP^O ⊄ HeurBPP^O`,
not `DistΣ_2^O ⊆ AvgP^O`.

### W7 — Hirahara, "Non-black-box Worst-case to Average-case Reductions within NP" (FOCS 2018)

Shuichi Hirahara, FOCS 2018 / ECCC TR18-138. ECCC report page opened this session
(abstract); body **NOT SEARCHED** this session (carried abstract-only status from Run 1472).

> "We present the first non-black-box worst-case to average-case reduction from a problem conjectured to be outside coNP to a distributional NP problem. Specifically, we consider the minimum time-bounded Kolmogorov complexity problem (MINKT)…"

**Reads.** A named code-access mechanism — for MINKT approximation, from a
conjectured-outside-coNP source. No `O`-relativized GapLearn statement is in the abstract;
the body was not opened here, so no mechanism step is attributed beyond the abstract.

### W8 — Adaptive class and its caps (carried: Runs 1472–1476)

Opened by those loops in full text (HN26 §1.3/§6.4; HMX10 CCC 2010; Holenstein–Kunzler
survey); not re-opened this session. Carried verdicts, per object:

- AGGM/HN26 Thm 1.12 cap *nonadaptive* (black-box, parametric-honest) reductions at `σ = C·ℓ`.
- Run 1475: adaptive honesty defined per path (AH-1/2/3); CAND-1 (poly paths) **refused** by the flattening lemma (kernel-checked, Run 1495); CAND-2 (MWU, `ω(1)` rounds, `2^{O(s)}` paths) **not excluded, not evaded**; OBS-1: `σ ≥ C'·ℓ` whatever the schedule; OBS-2 (HN26-protocol-scoped): superpoly paths lose the AM certificate.
- Run 1476: HMX10 caps `k`-adaptive reductions to **`Sam_{O(1)}`** (`BPP^{Sam_{O(1)}}[k] ⊆ AM[k] ∩ coAM[k]`; `k` = rounds), *not* CAND-2 (oracle GapLearn) — "the blocking coordinate is the oracle class"; AM-Inv is open by HMX10's own words (the "not in image" coNP obstacle; `Sam` always answers well-formed queries).

**Reads.** The adaptive class has named members (boosting; HN25/26's adaptive chain-rule
queries, named in Run 1472's world) but no member read is an `O`-specific
`DistNP^O → GapLearn^O` transfer, and the two caps that exist bite at other coordinates
(nonadaptive; `Sam_{O(1)}`).

### W9 — Ko/Hir22 encoding oracle (carried: Run 1451)

Hirahara FOCS 2022, App. B, as read and quoted in `loop_coordinate_question.md`
(local read this session, lines 226–256):

> "We construct an oracle `A` that encodes `MINLT^A`, which ensures `MINLT^A ∈ P^A`." … "Let `f(x) := x01^t`. We define `A` so that `x ∈ MINLT^A ⇔ f(x) ∈ A`." … "This is well defined: … `|f(x)| > t`." … Final oracle `O_H = 0A ∪ 1B`, `B` sparse staged diagonalization; `GapMINLT^{O_H} ∈ P^{O_H}`, `NP^{O_H} ⊄ BPP^{O_H}`.

Run 1451's derivation (carried): `A ∈ PSPACE ⊆ P^{O_W}`; `B` has an `O(log²n)`-bit
description, hence `B ∈ P/poly`; no parameter reduction from HN26's `σ1` regime to
Hir22's `g(t)` regime is held; `O_H` is at best a subframe of `O_W`.

**Reads.** This is the literature's literal "encoding" mechanism — and it runs in the
*easiness* direction at its *own* oracle. It is a different object from an
encoding-*reading reduction* at Wee's `O` (conflating them is failure #1 below).

### W10 — Bennett–Gill random permutation (search text, this session)

Bennett & Gill 1981, SIAM J. Comput. 10(1), as returned this session: with probability 1,
`P^A ≠ NP^A ≠ coNP^A` for random `A`, and "relativization with respect to a random
length-preserving permutation `π` … yields … the proper containment of `P^π` in
`NP^π ∩ coNP^π`." Hitchcock–Sekoni–Shafei (2025, search text) restate the same w.p.1
facts and note the converse random-permutation-from-random-oracle direction is open.

**Reads.** The random-permutation coordinate (`V^π`) is a hard-for-`P` coordinate, but
no statement read puts a *PCP* or a *GapLearn* verdict at `(V^π, +PSPACE, +T)`.

### W11 — term search: "encoding-aware" (this session)

Exact-phrase web searches this session (`"encoding-aware" reduction complexity theory
PCP`; with `GapLearn`/Hirahara/Nanashima) returned **no standard complexity-theory term**:
hits were the corridor's own papers, the GNO survey (no such label), and unrelated
ML-security uses. **NOT FOUND** in the searched literature this session, never ABSENT:
the corridor's local uses are `loop_relativizing_branch.md` (Run 1442: "reductions that
use the *encoding* of the example oracle or the circuit representation rather than only
black-box access") and `loop_adaptive_reductions.md` (Run 1472: HN26's compilation is
"encoding-aware in the same sense" — i.e. the star-projection step, W1).

**Reads.** "Encoding-aware" names no external mechanism; its only concrete referent in
the corridor is the W1 star-projection compilation. That referent is assessed at Q1.

---

## VERDICT

Per object, never averaged. Statuses: **must-remain-true** / **possibly-true** /
**excluded**; every reverser named. No `P` vs `NP` claim is made anywhere; no circuit
lower bound is attempted or banked. Oracle readings are CONTACTs, never verdicts on the
unrelativized world.

### Q1 — MZ26 star-projection PCP → monotone compilation, relativized at `O`?

**Named unrelativized; at `O`: POSSIBLY TRUE, no named O-mechanism.** This is the one
concrete "encoding-aware/PCP-based" step in the corridor's sense (W1): HN26 consume the
*structure* of MZ26's final PCP (star-projection predicates, Lemma 4.9), not a black-box
PCP. Relativized at `O` it would require: NP-hardness at `O` of star-projection
`(m+1)`-CSP with MZ parameters for `NP^O` instances (verifiers with `O`-access, `h^O`
convention), i.e. a `PCP^O`-type theorem at `O` with the star-projection form and the
`R^{1−o(1)}` leaf/gap tradeoff intact. No source read states it; HN26 do not relativize
Thm 1.8; MZ26's body is NOT SEARCHED this session.

- **Must remain true:** the step is named and real unrelativized (W1); the transfer and
  extraction steps around it are oracle-uniform (Run 1450), so the PCP step is the
  *only* unread slot — Stage 1's wall, correctly located.
- **Possibly true:** correctness at `O` — no refuting oracle read is at `O` (T3; Run 1451).
- **Excluded:** citing the unrelativized step, or the label "encoding-aware" (W11), as
  the `O`-mechanism. That is a renaming, priced by Fig 6 :24.
- **Reverser (→ F-1):** a proof of the star-projection hardness at `O` under `h^O` at
  `σ1` parameters. **Reverser (→ F-2):** a proof it fails at `O` (see Q4).

### Q2 — Local-checkability route at `O`?

**EXCLUDED as a named sufficient route; the target (`PCP^O = NP^O`) stays POSSIBLY TRUE.**
Fortnow Thm 11 / AIV give a named sufficient condition (W3), but AIV Thm 7 shows its
models collapse (`O ∈ NP∩coNP`, `NP^O = NP`) — a coordinate Wee's `O` does not occupy on
the banked record (`PSPACE ⊆ P^O`, `NP^O ⊄ P^O`). No source checks LCT at `O`, and the
sufficient condition's proof shape (reduce `NP^O` to SAT, then unrelativized PCP)
requires exactly the collapse `O` lacks.

- **Must remain true:** LCT at `O` is unchecked in every source read; the gap is
  "no source", not "false at `O`" (T3).
- **Excluded:** registering LCT as the Stage 2 mechanism.
- **Reverser:** a proof that `O` (or its relevant components, jointly with `T`/PSPACE
  access in the reduction) satisfies weak LCT for `NP^O` instances — would fire Q1.

### Q3 — JPR gap amplification (the relativizing part)?

**Named sub-step; EXCLUDED as a complete mechanism.** Under traditional oracle access
the amplification step relativizes; under the pointer model it does not, and JPR argue
the pointer model is the right reading for PCPs (W4). Either way amplification ≠ the MZ
star-projection hardness, and the access model for a PCP verifier inside an `h^O`
reduction is itself an unread slot (census slot 5).

- **Possibly true:** amplification relativizes at `O` under the `h^O` access reading.
- **Excluded:** amplification alone discharges Thm 1.8 at `O`.
- **Reverser:** a pointer-model analysis at `O` for the specific MZ construction
  (MZ26 body NOT SEARCHED here — named, not run).

### Q4 — Chiesa–Liu random-oracle impossibility reaching `O`?

**Barrier named at the random coordinate; transfer to `O`: POSSIBLY TRUE, NOT HELD.**
CL20 separate `NTIME` from `PCP` at the random oracle `R` w.p.1 (W5). Wee's `O` shares
the random-permutation neighbourhood but is not `R`: it adds a fixed PSPACE oracle and
a trapdoor, either of which could break CL20's indistinguishability argument (queries
to `R` vs a close `R'`), and no source read performs the transfer. Even a successful
transfer would kill only the *PCP* route to `RelCor1.4`, not every reduction — F-2
requires a proved *non-transfer of Cor 1.4* at `O` with the mechanism named (Run 1544),
which PCP failure alone does not supply.

- **Must remain true:** at `R`, nontrivial PCPs do not exist (W5) — a fitted barrier
  case, in Fig 8 :56-57's sense "not tested forward" at `O`.
- **Excluded:** reading CL20/Fortnow as a verdict at `O` (T4: filter ≠ verdict).
- **Reverser (→ F-2, PCP horn):** CL20's argument carried to `(V^π, V_f, T, PSPACE)` with
  `DistNP^O ⊄ HeurBPP^O` in force. **Reverser (→ open):** a proof the PSPACE/`T`
  components restore low-query verifiability at `O`.

### Q5 — GKLO `pK^t` PRG-avoidance?

**EXCLUDED as the Stage 2 discharge (wrong theorem shape); HELD in its own frame.**
GKLO's relativizing proofs concern worst-case upper bounds from average-case easiness
(`DistNP^A ⊆ AvgBPP^A ⇒ UP^A ⊆ RTIME^A[2^{O(n/log n)}]`), and GKLO themselves flag the
deterministic `DistNP` reduction as not known to relativize (PRG-based) (W6). HN26's
chain is a many-one distributional reduction whose delicate step is the PCP step, not a
PRG; and at `O` the hypothesis is the error-prone converse side, not `DistΣ_2^O ⊆ AvgP^O`.

- **Reverser:** a `pK`-style replacement for the PCP step itself (none read) — that
  would be a new mechanism, named at Q1's address.

### Q6 — Hirahara 2018 non-black-box code-access reduction?

**Named mechanism, wrong target/oracle: POSSIBLY TRUE as a technique class, EXCLUDED as
a discharge.** Hir18 reads the average-case algorithm's code to move worst-case hardness
to average-case for MINKT (W7, abstract only; body NOT SEARCHED this session). Stage 2
needs a transfer at a *fixed oracle* `O` from Wee's `L`; Hir18's source is a
conjectured-outside-coNP problem, its target is MINKT approximation, and no
`O`-relativized GapLearn statement is in the read text. "Code-access helps at `O`" without
a step is a vague route by this room's definition.

- **Reverser:** Hir18's body opened and shown to relativize to `O` with target
  `GapLearn^O_{σ1}` — named, not run (body NOT SEARCHED).

### Q7 — Adaptive reductions past AGGM, as an O-transfer?

**Vague route at `O`; named class elsewhere. POSSIBLY TRUE past AGGM, EXCLUDED as O-specific.**
HN26 §1.3 names adaptive reductions past the *AGGM* barrier (W1) — a different barrier
from Stage 1's relativization/PCP wall (census slot 7; Runs 1472–1476 carried, W8).
Transported to Stage 2, the adaptive class fails the named-mechanism test on every slot:
CAND-1 flattens (not load-bearing); CAND-2 has no correctness proof and no AM certificate
superpoly-path; OBS-1 (`σ ≥ C'·ℓ`, schedule-invariant, Fig 12 :125-126) blocks the
certification route at `σ1`; and no adaptive argument read touches `O`'s components —
its correctness, if any, is oracle-uniform, so it cannot supply the O-specific content
Proposition P demands of a hardness proof (Proposition P kills oracle-uniform *hardness*, and
an oracle-uniform *implication* proof still needs its PCP core correct at every oracle,
which Q3/Q4 refuse).

- **Must remain true:** adaptivity is a genuine coordinate change past AGGM (Run 1472);
  CAND-2 is outside Thm 1.12/BT06/HMX10-O(1) *statements* — "not excluded", not "evades".
- **Excluded:** CAND-2 (or "adaptive" as a label) as the Stage 2 mechanism.
- **Reverser:** a correctness proof for a load-bearing adaptive schedule *at `O`* whose
  steps consume `O`'s structure (not merely oracle-uniform boosting arithmetic). That
  would be a new named mechanism; none is read.

### Q8 — Does an AGGM/HMX10-style cap reach the adaptive/code-aware class (DECIDES 2nd horn)?

**Caps named per coordinate; the class does NOT close at `O`.** The caps that exist bite
exactly where their models say: AGGM/HN26-Thm-1.12 at nonadaptive reductions (`σ=C·ℓ`
absorption); flattening at poly-path schedules (Run 1475/1495); OBS-1 at any schedule's
*witness size* for the HN26 absorption protocol; HMX10 at `Sam_{O(1)}` oracle class with
round parameter `k` (Run 1476 — and HMX10's own AM-Inv caveat shows the technique is
oracle-specific). No cap read reaches: superpoly-path adaptive schedules (Q7), code-access
at unbounded description (Run 1475: bounded code re-enters, unbounded is unconstructed),
or the PCP step at `O` (Q4 untransferred). Under the registration LIMIT ("a relativizing
cap closes the class but never the route"), the honest reading is: **the adaptive/code-aware
class's cap coordinates are named; the route at `O` is not closed.**

- **Must remain true:** per-coordinate caps above (carried HELD, W8).
- **Excluded:** "AGGM/HMX10 close Stage 2" as a blanket statement (T6).
- **Reverser (→ capped):** an HMX10-type AM-Sam analogue *for GapLearn at `O-handled queries`*
  (Run 1476 O1), or an extension of the flattening/OBS-1 arguments to all schedules at `σ1`.

### Q9 — Ko/Hir22 encoding oracle as a hardness transfer at `O`?

**EXCLUDED — wrong direction, wrong oracle.** The self-referential encoding
(`x ∈ MINLT^A ⇔ x01^t ∈ A`, W9) is a named mechanism that makes the learning problem
*easy* at its own oracle `O_H`. At Wee's `O` the oracle is already fixed — a reduction
cannot redefine it — and Run 1451 places only the `A`-half inside Wee's reach
(`A ∈ PSPACE`), with no parameter reduction to the `σ1` regime. Reusing the *word*
"encoding" for the W1 compilation must not merge the two objects (T8).

- **Must remain true:** `O_H` is a subframe/one-way coordinate of `O_W` (Run 1451).
- **Reverser:** a parameter reduction Hir22-regime → `σ1`-regime *plus* mutual
  reducibility `O_H ↔ O_W` — and even then the direction is easiness, so it would
  refute, not discharge, Q1. (Recorded for completeness; not the Stage 2 need.)

### Q10 — Wee's components as O-specific transfer atoms?

**Atoms named; mechanism vague. POSSIBLY TRUE that some step consumes them; EXCLUDED
that the PSPACE component alone suffices.**

- The PSPACE component: any mechanism using only PSPACE ⊆ `P^O` plus oracle-uniform
  steps would prove `σ1`-hardness at the PSPACE oracle too — impossible by Proposition P
  (Run 1448). So a Stage 2 step *must* consume the non-PSPACE components essentially.
- The trapdoor `T`: on the read text it yields an efficient prover for YES instances
  (W2) — the completeness side. Stage 2's unread slot is No-case soundness at `σ1`; no
  source read turns `T` into a No-case mechanism.
- `V^π/V_f`: random-oracle-like hardness sources (W10). No source read uses them as a
  PCP verifier oracle, a local-checkability certificate, or a GapLearn reduction step.

- **Reverser:** a named step consuming `V^π/V_f/T` essentially (fails at PSPACE, correct
  at `O`) — that is precisely Q1's reverser, restated at the component level.

### Q11 — Overall DECIDES horn and falsifiers

**No named mechanism at `O` is held; the technique class's cap coordinates are named.
Close as CAP-COORDINATE-NAMED (scoped as in Q8), keep Stage 2 OWED.** This is the
DECIDES second horn reached by its letter — no mechanism registers to price — with the
registration LIMIT honoured: the caps close *coordinates*, never the route at `O`.

- **F-1 (route opens): NOT fired.** No proved relativized average-case reduction at `O`.
- **F-2 (route closes at `O`): NOT fired.** No proved non-transfer at `O` with mechanism
  named. Q4's transfer is the live candidate and is unproved.
- **F-3 (closes at every oracle): NOT fired.** No proof the transfer cannot be O-specific;
  Q1/Q2/Q10 all remain possibly true at exactly the `O` coordinate.

Stage 2 therefore stays **idea-gated** (Run 1545), now with the idea-space priced:
the only concrete named step whose `O`-instance would fire it is Q1's; the only concrete
named barrier whose `O`-transfer would close it is Q4's.

### Summary table (per candidate, never averaged)

| candidate | named? | touches `O`? | status at `O` |
|---|---|---|---|
| MZ star-projection compilation (Q1) | yes, unrelativized | no instance read | possibly true; mechanism OWED |
| LCT sufficient condition (Q2) | yes (sufficient) | model excludes `O` | excluded as route |
| JPR gap amplification (Q3) | yes (sub-step) | access-model disputed | excluded as complete mechanism |
| CL20 random-oracle PCP barrier (Q4) | yes (barrier) | coordinate ≠ `O` | possibly true transfer; not held |
| GKLO `pK^t` (Q5) | yes (own frame) | wrong shape/hypothesis | excluded as discharge |
| Hir18 code-access (Q6) | yes (abstract) | wrong target; body unread | excluded as discharge |
| Adaptive past AGGM (Q7) | class + CAND-2 sketch | no (oracle-uniform) | vague route at `O`; possibly true past AGGM |
| HMX10/AGGM caps (Q8) | yes (caps) | other coordinates | cap coordinates named; class open at `O` |
| Ko/Hir encoding oracle (Q9) | yes (own oracle) | wrong direction/oracle | excluded |
| Wee components (Q10) | atoms named | must consume non-PSPACE part | vague route; PSPACE-only excluded (Prop. P) |

---

## BETWEEN-LOOP AUDIT (six questions, in order)

1. **Where did you start, and how far have you come?** Start: Stage 1 (Run 1545) banked
   the wall at Wee's `O` with banked pieces only; Stage 2 idea-gated on "a named transfer
   mechanism" (Runs 1544/1545), candidates unnamed beyond "encoding-aware/PCP-based and
   adaptive" (Run 1442's list). Now: every candidate is dispositioned per coordinate
   (Q1–Q10 table); "encoding-aware" is resolved to its sole concrete referent (W1/W11);
   the barrier side is priced (Q4/Q8). **Narrowed**: the live question is one step at one
   oracle (MZ hardness at `O`, or its CL20 refutation at `O`); the mechanism itself still
   OWED, unchanged in status.

2. **What traction has been found?** Held under check: Stage 1 wall + Prop. P scoping
   (Runs 1448/1450/1545, carried); "encoding-aware" term search outcome (W11, this
   session); MZ star-projection as the named core step (W1, this session); LCT model
   collapse (W3); JPR pointer-model refusal (W4, opened this session); CL20 random-coordinate
   separation (W5); GKLO/Hir18/HMX10/adaptive carried verdicts (W6–W8); O_H encoding
   direction (W9, Run 1451). Refused with what refused them: LCT-as-route (AIV Thm 7 model),
   amplification-as-mechanism (pointer model + sub-step), GKLO/Hir18 as discharges (wrong
   shape/target), CAND-2 as `O`-mechanism (no O-step; OBS-1), encoding oracle as transfer
   (direction), PSPACE-only steps (Prop. P).

3. **What is still open, and what would close it?** (a) MZ star-projection hardness at
   `O` under `h^O` at `σ1` — closed by proof (F-1) or by CL20-transfer/refutation at `O`
   (F-2). (b) Access model for a PCP verifier inside an `h^O` reduction (traditional vs
   pointer) — closed by a modelling lemma. (c) An HMX10-type AM analogue for GapLearn —
   closed by protocol or impossibility (Run 1476 O1). (d) Hir18 body / MZ26 body —
   NOT SEARCHED this session; closed by opening.

4. **What did the aggregate surface?** One per line, never merged: (i) term status of
   "encoding-aware"; (ii) MZ step's parameter tradeoff (`R^{1−o(1)}` leaf-vs-gap);
   (iii) LCT model collapse; (iv) pointer-model sensitivity; (v) CL20 random coordinate
   vs `O`'s mixed components; (vi) GKLO shape mismatch; (vii) Hir18 target mismatch;
   (viii) adaptive class: flattening, OBS-1, OBS-2 scoping; (ix) HMX10 oracle-class
   blocking coordinate; (x) encoding-oracle direction; (xi) PSPACE-only exclusion
   (Prop. P); (xii) trapdoor YES-side direction.

5. **What is each one's status?** Must remain true: (ii) as unrelativized statement,
   (iii), (vi), (vii) as mismatch facts, (viii) carried caps, (ix), (x), (xi), (xii)
   direction. Possibly true: (i)-side referent at `O` (Q1), (iv) under `h^O` reading,
   (v) transfer to `O`, adaptive evasion past AGGM unrelativized. Excluded: LCT-as-route,
   amplification-as-mechanism, GKLO/Hir18 discharges, CAND-2-at-`O`, encoding-oracle
   transfer, PSPACE-only mechanism, blanket "caps close Stage 2".

6. **Which of them is a room?** The possibly-true ones at the `O` coordinate: Q1/Q4 are
   one room (the PCP-step coordinate check at `O`). (iv) is its modelling sub-piece.
   (c) above is Run 1476's already-named O1 — not re-opened here. Must-remain-true rows
   are done; excluded rows are closed.

---

## FIVE-NAMED-FAILURES CHECK

1. **Rooms that rename a closure.** Closure searched named: the encoding/PCP-based and
   adaptive reduction literature past the AGGM cap (registration). Atom hoped for: a named
   `O`-transfer step. Two rename-traps were live and are refused explicitly: "encoding-aware"
   as a label with no referent (W11 → resolved to W1, then dispositioned at Q1), and the
   Ko/Hir encoding oracle merged with encoding-reading reductions (Q9). The adaptive class
   was searched at Runs 1472–1476 (three passes incl. schedule construction); this room
   carries those verdicts and adds only the `O`-coordinate disposition (Q7/Q8) — a
   different question, not a re-run. **Pass, with the concession recorded.**
2. **Anchor read too narrowly.** Currency split kept: bits (`σ1·s`, `m·ℓ`, `ℓ`) vs actions
   (queries, rounds, paths) never summed (T5). Oracle anchor read per-component (Q10);
   no formal kernel term demanded of a document pass, and no citation accepted as a formal
   receipt. Q3's access-model slot is named rather than silently fixed. **Pass.**
3. **Inert vocabulary.** Each term earns its place: import/shadow test → Fig 6 :12-13/:21-24
   (T1); record/reach → Fig 6 :41-43 (T2); search≠absence → Fig 8 :39-42 (T3);
   filter/verdict → Fig 9 :60 (T4); two currencies → Fig 12 :125-126 (T5); coordinate
   mismatch → Fig 14 :163-164 (T6); carry-never-author → Fig 10 :37/:42 (T7); one pool →
   Fig 2 :40 (T8). "Encoding-aware" is flagged as corridor coinage with no figure line
   (W11). **Pass.**
4. **Pricing that is descriptive.** Prices carry unit, count, source: `σ1 = ℓ^{1−o(1)}` vs
   `C·ℓ` absorption (`m·ℓ` bits/query, Run 1475 OBS-1/W8); MZ tradeoff `R^{−(1−ξ)m}` →
   `R^{(1−ξ)m/(m+1)}` gap at `(m+1)R` leaves (W1); CAND-2 `P = 2^{O(s)}` paths, `T = ω(1)`
   rounds (W8); QK10 `k` = rounds (W8). "Vague route" is priced by the missing slots
   (census i–v), not asserted. **Pass.**
5. **Repetition as traction.** One loop per distinct question: Stage 1 asked "banked pieces
   only?" (Run 1545); Runs 1472–1476 asked "past AGGM, unrelativized?"; this room asks
   "named step *at `O`*?" Carried verdicts are cited, not re-derived. Where this room
   re-reads HN26 §1.3/§2.1 it is to fix the referent of the registration's own words
   (W1/W11), a census act, not new reach claimed. **Pass.**

---

## NEXT PIECE

Named, not run: **the PCP-step coordinate check at Wee's `O`** — one question, both horns:

> Under `h^O` at `O = (V^π, V_f, T, PSPACE)`, with HN26's `σ1, γ = o(1)` parameters:
> is the Minzer–Zheng star-projection `(m+1)`-CSP hardness correct relative to `O`
> (→ F-1, Stage 2 fires), or does the Chiesa–Liu/Fortnow low-query indistinguishability
> argument transfer to `(V^π, V_f, T, PSPACE)` and refute it there (→ F-2, PCP horn)?

Sub-piece first (zero compute): fix the access model — traditional oracle-TM vs pointer
model — for a PCP verifier inside an `h^O` reduction, since Q3/Q4 both turn on it.
MZ26's body and Hir18's body remain NOT SEARCHED and are prerequisites to any positive
claim at Q1/Q6. Until this check lands, Stage 2 stays idea-gated and OWED; the standing
work remains R3 itself.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
