# ROOM AD — the instance-local verifiability mechanism (the w-remake's Option B)

*Document-only WATSON loop. No builds, no record edits, no commits, no kernel work,
no lower bound attempted or banked. Tether first, world second. Every reading is per
object; nothing is averaged. Two grades kept apart; every conditional premise stays
formally open.*

---

## FIVE-LINE HEADER (verbatim from `room_registrations.md`, ROOM AD)

- DECIDES: if an instance-local verifiability mechanism exists for the certification instance's NO side [instance-local NP verification, avoidance [RSW22], the demi-bits result] -> register the mechanism and price the w-remake's Option B firing; if no such mechanism is named -> close as MECHANISM-UNNAMED, keep Option B priced. A = B -> do not run it.
- HOURS: one document pass; web reads marked NOT SEARCHED on failure.
- PRIOR CASE: Run 1543 (the w-remake scoped: Option B needs an unnamed mechanism), Run 861 (the half-Levin unbundling: mechanism (b)'s LOW prior), Run 1496 (the trap census).
- ANALOGUE: an instance-local verifier checks the instance's NO side without the forall over circuits [actors / currency / anchor = the instance / the verifier / the certificate].
- LIMIT: an instance-local proof is not a global NO-side witness; state which instance class each opened mechanism verifies.

A ≠ B: Run 1496 searched the corridor's own three routes (extraction, oblivious
carrier, banked hybrid) and Run 1543 scoped Option A (extraction) against Option B
(avoidance). This room's closure is external: named mechanisms in the avoidance /
proof-complexity / local-certificate literature whose verifier structure might make
the NO side checkable at the instance. A different closure from both corridor routes.
The loop runs.

---

## QUESTION

Does a **named instance-local NP-verification / avoidance mechanism** exist that the
w-remake's Option B can fire — a mechanism under which `w` alone (with the emitted
instance) verifies the certification instance's NO side, without re-expanding the
`forall` over certifiers — and if so, which mechanism, on which instance class, at
what price in each currency?

Established, not re-derived. The certification instance is keyed by an accepted
anchor `z`, `f(z) = 1`, on the domain `D_z = {z} ∪ {y : f(y) ≠ f(z)}`; its NO side is
`forall` over certifiers `C` of size `≤ s(n)`: no such `C` outputs `1` at `z` and `0`
at every reject (Run 1496, `papers/halflin_attempt.md`). `w` is one ON point of
weight 1 and supplies no OFF point; the banked packing `gamma` discharges the
`forall` by the mass lemma but is not `w`-computable (Route 1, Trap A at the
OFF-point label). Run 1543 prices Option B: "the avoidance route's prior was LOW
[Run 861(b)] and the demi-bits result does not gate it; the design needs the
instance-local verifiability mechanism NAMED — which the record does not hold"
(`papers/w_remake_scoping_pass.md`).

Sub-questions, each answered separately in the VERDICT:

- **Q1.** Is RSW22's proof-system equivalence an instance-local mechanism Option B can fire?
- **Q2.** Is the demi-bits result a mechanism, or a barrier?
- **Q3.** Are the restricted-class `C-Avoid` search algorithms (RSW22 framework, GLW22, satisfying-pairs, HLZ25) instance-local verifiers driven by `w`?
- **Q4.** Is the AM / search-AMA protocol for upper-bounding `|Range(C)|` (GLSD25) such a verifier?
- **Q5.** Do locally checkable proofs / local certificates supply one?
- **Q6.** Is the banked packing / antichecker cover, or the single countermodel pair, a genuinely new instance-local mechanism for Option B — or a repackaging?
- **Q7.** Does the absence of a named mechanism prove no mechanism exists at any grade (Run 1543's F-3)?

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity · symmetry · scale"; Fig 9 :27-28
"describe it before you go looking, or any frame you pick will seem to fit"):

**R = the quantifier structure of the verifier that discharges the NO side — who
produces the certificate, from what, checked how, on which instance class.**

### The Option B contract (six slots, read separately)

A mechanism fires Option B only if all six hold (Run 1496 clause (ii); Run 861 §7
S2–S4, read this session in `watson_halvin_unbundle.md`):

| slot | requirement | source |
|---|---|---|
| 1 producer | certificate `gamma`/`pi` derivable from `w` alone plus the instance, in poly time; no extra advice, no search from `phi` beyond what `w` determines | Run 861 S2 |
| 2 verifier | deterministic poly-time `P(z, x, gamma, w)` quantifying only over objects represented in `(z, x, gamma, w)`; no re-expansion of the `forall` over circuits; no NP oracle; no unbounded prover; no randomised interaction | Run 861 S2; halflin Trap A |
| 3 completeness | `P = 1` iff the NO side holds, on the emitted family | Run 861 S2 |
| 4 input-dependence | emitted carrier `z` is `w`-dependent with diversity; not a function of `n` or `phi` alone | Run 861 S3; Trap B |
| 5 load-bearing | the emitted instance is the actual certification-task problem, bridge stated; not a bespoke weakening | Run 861 S4; Trap C |
| 6 provenance | not already banked under another name (packing extraction = Option A, refused at Route 1) | Run 1496 census |

### Symmetry

**Asymmetric.** YES-side verification (`exists` a satisfying assignment, `exists` a
preimage, `exists` a short proof) and NO-side verification (`forall` certifiers fail,
`forall` preimages miss `y`) run in opposite directions. A mechanism that cheaply
verifies an existential object does not, by sign alone, verify the universal dual.
Every candidate below is read on its own direction.

### Scale

Per instance (one generator `G`, one pair `(G, y)`, one emitted `(z, x, w)`); per
family (one proof system against all generators; one algorithm against a circuit
class `C`); per sub-family (the `w`-indexed family the remake would emit). Three
scales, never averaged (Fig 1 :19). The registration LIMIT is exactly a scale
warning: an instance-local proof is not a global NO-side witness.

### Actors / currency / anchor, per domain

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| corridor certification instance | `(phi, w)`, emitter `E`, verifier `P`, certifiers | `w` bits (producer); poly actions (verifier) | the `forall` over size-`≤s` certifiers on `D_z` |
| range avoidance (RSW22 line) | generator circuit `G:{0,1}^n->{0,1}^m`, `m>n`, avoided string `y`, proof system `P` | proof bits `|pi|`; search actions | `y ∉ Range(G)`, i.e. `forall x, G(x) ≠ y` |
| restricted `C-Avoid` algorithms | instance circuit in class `C`, search algorithm (possibly `FP^NP`) | actions (oracle queries, enumeration), not `w` bits | class `C` + its circuit-analysis data structure |
| AM protocols | unbounded Merlin, randomised Arthur | prover messages (unbounded); Arthur's coins/actions | set-size bound on `Range(C)` |
| locally checkable proofs | graph nodes, per-node certificates | bits per node | neighbourhood views in a graph |
| banked packing | points `gamma`, mass lemma | `s+1` labelled points | labels `f(y_j)=0` — the OFF supply |

### Partition or union?

A **union** of overlapping conditions, read separately (Fig 9 :54-58). Producer,
verifier grade, completeness scope, input-dependence and provenance are five
conditions; a mechanism clearing one (e.g. a poly-time checker for a proof object)
leaves the others standing. In particular **"a certificate for this `(G, y)` is
checkable" and "`w` alone produces it on the `w`-indexed family" are different
questions** — split before searching.

### Dependency order (Fig 3)

Direction of the claim → producer of the certificate → verifier grade → instance
class covered → input-dependence → provenance vs banked closures → verdict.
Upstream first: "A step whose input never arrives cannot be diagnosed, only its
predecessor can" (Fig 3 :22-23).

---

## TETHER

Quoted verbatim from `watson/FIGURES_TEXT.md` as `Fig N :line` **before** the world was
consulted. Each line is strain-tested against the quantity it governs. No figure line
names `Avoid`, `Range(G)`, a proof system, or `w`; the bridge from shape to these
terms is the reader's inference and is recorded as GAP where it strains.

### T1 — the witness is imported; the absence cannot be proved from inside

> Fig 9 :19 "the witness is always imported"
> Fig 9 :20 "-> \"it is not in here\" cannot be proved from inside"

*Strain test.* The NO side *is* the sentence "it is not in here": no small certifier
is in the emitted family. The line governs exactly that quantity and assigns its
witness an imported provenance. **Applies** to the producer slot: a certificate
minted inside the emitter's own closure (by enumerating `z`'s rejects, Route 3) is
the inside proof the line refuses — which is why Option B must import its
verifiability structure from a frame whose closure differs, or not fire.

### T2 — a verifier cannot produce what it checks

> Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it."
> Fig 10 :43 "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."

*Strain test.* A poly-time proof checker satisfies this: it checks `pi` without
producing it. An `FP^NP` search algorithm, an unbounded Merlin, or an emitter that
extracts `gamma` from `w` does not: the producer and the checker collapse into one
actor. **Applies** — decisive for Q3/Q4, where the "verifier" is a search procedure
or a prover that reconstructs the range.

### T3 — filters never hand verdicts

> Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
> Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."

*Strain test.* Hitting-set enumeration, `FP^NP` search and exhaustive toy censuses
are budget instruments: they find a candidate `y`/`gamma`. The verdict — `w` alone
verifies the NO side — must come from the witness object. Finding no certifier by
search is evidence, never the NO-side proof. **Applies** to Q3 and Q6.

### T4 — import moves the wall; closure does not

> Fig 6 :21 "MINT composes inside the closure and can never add an atom."
> Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."
> Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

*Strain test.* A `w`-indexed proof system that breaks exactly the emitted generators
would be an imported atom: it is not composable from `w`'s bits inside the SAT
closure (Run 861 F1: the half-Levin clause binds only on the exists-side). The line
also defines the two tests any candidate must pass: provenance (differing closure?)
and shadow test (explains R? — Fig 6 :12-13, quoted in Room D). **Applies** — this is
the OUTWARD clause of the room.

### T5 — found-nothing is not absence; underivable is not unreachable

> Fig 8 :39 "So a search that finds nothing is never a proof of absence."
> Fig 8 :40-42 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."

*Strain test.* Two distinct claims must not be merged: (a) no named mechanism was
found in this search (a budget fact), and (b) no mechanism exists at any grade
(Run 1543 F-3, a principle fact). The demi-bits / iO / LWE-LPN hardness results are
*conditional* on unproved conjectures; they do not promote (a) to (b). **Applies** —
decisive for Q7.

### T6 — shared evidence pool is one witness

> Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

*Strain test.* ILW23 (iO-based), CL24 (LWE/LPN-based) and RWZ (demi-bits-based)
avoidance-hardness results all transform a cryptographic hardness premise into
`Avoid ∉ SearchNP` through the same proof-complexity-generator construction (W2 §1
reports all three). Their agreement that general avoidance resists nondeterministic
search is one evidence pool, one witness — not three independent confirmations.
**Applies**: in the WORLD they are counted once, per object never averaged.

### T7 — two currencies, never summed

> Fig 12 :125 "A composition costs in two currencies, and they do not add."
> Fig 12 :126 "Bits price the description. Actions price finding out whether it holds."
> Fig 12 :130 "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."

*Strain test.* A proof `pi` is priced in bits; an `FP^NP` search is priced in
actions (oracle queries + enumeration); an AM transcript is priced in unbounded
prover actions + verifier coins. Clause (ii) of Run 1496 is a *bits* requirement
(`w` alone, `|w|` bits, poly check) with a bounded-actions verifier. An algorithm
that spends unbounded actions to *find* `y` does not pay the bits bill. **Applies**
— this is why Q3 candidates fail on currency even where their search succeeds.

### T8 — a generator crosses, an instance does not

> Fig 10 :68-69 "Different actors, a different currency, a different ground, and a lossy transform between. That is why there is no top rung and no regress: a generator crosses, an instance does not, and the level it lands on remakes it."

*Strain test.* `w` at the SAT level is a generator-side object; `gamma`/`pi` at the
certification level is an instance-side object. The level transform is lossy:
carrying `w` across unchanged is the carry Trap A pre-classifies (Run 861 (d)).
**Applies** to Q6: the packing verifier works at the certification level, but nothing
crosses `w` itself down to it — the crossing is the unpaid extraction.

### Triangulation / single-source / strain summary

- **Triangulated** (low overlap): T1, T2, T3, T7, T8 all agree the mechanism must be
  an imported, non-producing, witness-side object priced in bits — and that search
  procedures, provers and carried certificates fail at least one slot.
- **Single-source**: that RSW22's equivalence is the right general frame is T4 read
  against the world (W1). No figure names avoidance.
- **Strain recorded, not conflict**: "local" in the figures governs levels/slots, not
  neighbourhoods in a graph (Q5) or per-instance protocols (Q4); "instance-local" is
  a corridor term (Run 861) with no opened world source using it for the `w`-indexed
  family. The strain is recorded and the term is used only in the corridor's sense.
- **Where the Tether is silent**: whether any proof system breaks the (still
  undesigned) emitted family is a GAP. World corroborates; it never flips the shape.

---

## WORLD

Each source below was actually opened this session or is explicitly marked carried /
reported-by-an-opened-source. Unreachable or unopened material is marked **NOT
SEARCHED**, never ABSENT. World only corroborates.

### W1 — Ren, Santhanam, Wang, "On the Range Avoidance Problem for Circuits" (RSW22)

Hanlin Ren, Rahul Santhanam, Zhikun Wang, ECCC TR22-048 (4 April 2022), FOCS 2022.
Opened this session: the ECCC report page (abstract; full PDF body **NOT SEARCHED**
beyond the abstract and search-indexed snippets, which are not quoted as opened).

> Abstract: "We consider the range avoidance problem (called Avoid): given the description of a circuit C:{0, 1}^n -> {0, 1}^l (where l > n), find a string y in {0, 1}^l that is not in the range of C."
> "1. Generalising Williams's connections between circuit-analysis algorithms and circuit lower bounds (J. ACM 2014), we present a framework for solving C-Avoid in FP^NP using circuit-analysis data structures for C, for "typical" multi-output circuit classes C. As an application, we present a non-trivial FP^NP range avoidance algorithm for De Morgan formulas. An important technical ingredient is a construction of rectangular PCPs of proximity, building on the rectangular PCPs by Bhangale, Harsha, Paradise, and Tal (FOCS 2020)."
> "3. Complementing the above results, we show that in some settings, solving C-Avoid would imply breakthrough lower bounds, even for very weak circuit classes C. In particular, an algorithm for AC^0-Avoid with polynomial stretch (i.e., l = poly(n)) implies lower bounds against NC^1, and an algorithm for NC^0_4-Avoid with very small stretch (i.e., l = n + n^{o(1)}) implies lower bounds against NC^1 and branching programs." [Recorded as the source's stated implication; no lower bound is banked here — route ceiling.]
> "4. We show that Avoid is in FNP if and only if there is a propositional proof system that breaks every non-uniform proof complexity generator."

**Reads.** The general mechanism is an *equivalence*, not an exhibit: a proof system
that works for *every* non-uniform generator. A proof `pi` for the statement
`y ∉ Range(G)` is indeed a per-instance object checked without enumerating
preimages — but its existence across all `G` is exactly the open right-hand side.
The restricted-class results are `FP^NP` *search* algorithms (actions + NP oracle),
for typical multi-output classes with circuit-analysis data structures.

### W2 — Ren, Wang, Zhong, "Hardness of Range Avoidance and Proof Complexity Generators from Demi-Bits"

Hanlin Ren, Yichuan Wang, Yan Zhong, arXiv:2511.14061v2 (13 March 2026), ITCS 2026.
Opened this session: arXiv abstract page and full HTML (abstract, §1–§2).

> Abstract: "Given a circuit G: {0, 1}^n -> {0, 1}^m with m > n, the *range avoidance* problem (Avoid) asks to output a string y in {0, 1}^m that is not in the range of G. Besides its profound connection to circuit complexity and explicit construction problems, this problem is also related to the existence of *proof complexity generators* — circuits G: {0, 1}^n -> {0, 1}^m where m > n but for every y in {0, 1}^m, it is infeasible to prove the statement "y notin Range(G)" in a given propositional proof system."
> §1.2: "We say that G is a (secure) *proof complexity generator* against P if, for every string y in {0,1}^m, the (properly encoded) statement "y notin Range(G)" does not admit short proofs in P."
> Theorem 1.1 (Main): "If there exists a demi-bits generator G:{0,1}^n->{0,1}^{10n}, then Avoid notin SearchNP."
> Theorem 1.2: a nondeterministic poly-time `A` fails on `h∘G` for some pairwise-independent hash `h` when `N > 10m` and `m > n` — the hard instance is a composition, chosen adversarially.
> §1.1 (reporting ILW23/CL24, not independently opened): "Ilango, Li, and Williams [ILW23] showed that Avoid is hard for deterministic algorithms assuming the existence of subexponentially secure indistinguishability obfuscation (iO) and that NP ≠ coNP. Chen and Li [CL24] extended this result and showed that Avoid is hard even for *nondeterministic* algorithms, under certain assumptions regarding the nondeterministic hardness of LWE or LPN."
> Theorem 1.5 (bounded arithmetic face): assuming a demi-bits generator secure against AM/O(1), `dwPHP(PV)` is not provable in `PV_1` — the proof-theoretic dual of the same wall.

**Reads.** Demi-bits is a *barrier* result: a named cryptographic primitive
(Rudich, RANDOM '97; definition in §2.1: no NP/poly adversary accepts a random
`y` with probability `≥ eps` while accepting every `G(x)` with probability 0) whose
*existence* would put a secure proof-complexity generator against every proof
system. Direction is the opposite of a mechanism: it says, conditionally, that for
general `G` no short `pi` exists for some (indeed every, best-case) `y`. The
hypothesis (demi-bits generator with the stated stretch) is itself unproved —
candidate constructions are listed in the paper's Appendix B (LPN-style, Goldreich),
none opened beyond the abstract's report.

### W3 — Guruswami, Lyu, Wang, "Range Avoidance for Low-Depth Circuits and Connections to Pseudorandomness" (GLW22)

Venkatesan Guruswami, Xin Lyu, Xiuhan Wang, APPROX/RANDOM 2022, LIPIcs vol. 245.
Opened this session: the DROPS abstract page.

> Abstract: "In the range avoidance problem, the input is a multi-output Boolean circuit with more outputs than inputs, and the goal is to find a string outside its range (which is guaranteed to exist). We show that well-known explicit construction questions such as finding binary linear codes achieving the Gilbert-Varshamov bound or list-decoding capacity, and constructing rigid matrices, reduce to the range avoidance problem of log-depth circuits, and by a further recent reduction [Ren, Santhanam, and Wang, FOCS 2022] to NC^0_4 circuits where each output depends on at most 4 input bits. On the algorithmic side, we show that range avoidance for NC^0_2 circuits can be solved in polynomial time. We identify a general condition relating to correlation with low-degree parities that implies that any almost pairwise independent set has some string that avoids the range of every circuit in the class. We apply this to NC^0 circuits, and to small width CNF/DNF and general De Morgan formulae (via a connection to approximate-degree), yielding non-trivial small hitting sets for range avoidance in these cases."

**Reads.** A poly-time *search* exists for `NC^0_2`-generators specifically, and
small hitting sets (enumerated candidate sets) for several restricted classes under
a parity-correlation condition on the class. The output is found by the algorithm;
nothing in the abstract gives a `w`-derived certificate, and the condition is a
property of the circuit class, not of a satisfying assignment.

### W4 — Huang, Li, Zhong, "Range Avoidance and Remote Point: New Algorithms and Hardness" (HLZ25)

Shengtang Huang, Xin Li, Yan Zhong, ECCC TR25-049 rev. 5 (21 Nov 2025), ITCS 2026.
Opened this session: the ECCC report page (abstract of rev. 5).

> Abstract: "(1) For any constant depth unbounded fan-in circuit class C ⊇ AC^0, there is an FP^NP algorithm for C-Avoid[n,n^{1+epsilon}] (for any constant epsilon>0) if and only if E^NP cannot be computed by C circuits of size 2^{o(n)}." [Recorded as the source's stated equivalence; no lower bound is asserted or banked here — route ceiling.]
> "(2) If E^NP cannot be computed by o(2^n/n) size formulas, then there is an FP^NP algorithm for NC^0-Avoid[n,2n]."
> "Finally, we also present two improved algorithms for NC^0-Avoid: (1) A family of 2^{n^{1-epsilon/(k-1)+o(1)}} time algorithms for NC^0_k-Avoid[n,n^{1+epsilon}]... (2) Faster local algorithms for NC^0_k-Avoid[n,n+1] running in time O(n2^{(k-2)/(k-1)n}), improving the naive 2^n·poly(n) bound."

**Reads.** The modern restricted-class landscape is equivalences between
`FP^NP` search algorithms and (unproved, route-ceiling) hardness premises, plus
subexponential-time *local* search algorithms for `NC^0_k` at stretch `n+1`. "Local"
here is locality of the generator's outputs (each output depends on `k` inputs),
not locality of a certificate, and the time is still exponential in `n` — actions,
not a `w`-verification.

### W5 — Ghentiyala, Li, Stephens-Davidowitz, "Range avoidance, Arthur-Merlin, and TFNP" (GLSD25)

Surendra Ghentiyala, Zeyong Li, Noah Stephens-Davidowitz, ECCC TR25-210 rev. 1
(20 Sept 2026). Opened this session: the ECCC report page (abstract).

> Abstract: "1) We show that any decision problem that efficiently reduces to Avoid is in AM ∩ coAM (even for promise problems, and even if the reduction is randomized and makes many adaptive queries). This in particular shows that NP-hardness of Avoid would collapse the polynomial hierarchy..."
> "2) We show an efficient randomized reduction from Avoid to a problem in TFNP that succeeds with probability 1-epsilon for any epsilon ≥ 1/poly(n) (under complexity-theoretic assumptions). ... though Avoid itself is almost certainly not in TFNP, it is in some sense extremely close to lying in TFNP. The randomness in our reduction seems necessary, since Chen and Li [STOC 2024] showed (under cryptographic assumptions) that Avoid notin SearchNP, while a deterministic reduction from Avoid to a TFNP problem would place Avoid in SearchNP. The high-level idea behind these two results is a rather simple ``search Arthur-Merlin-Arthur protocol for Avoid.'' And, a key technical tool that we use in all of our results is a novel AM protocol for upper bounding the size of the image of a circuit. This latter protocol can be viewed as a sort of dual of the celebrated set-size lower bound protocol due to Goldwasser and Sipser [STOC 1986]."

**Reads.** The AM protocol upper-bounds `|Range(C)|` — a *size* statement about the
image, proved interactively with an unbounded prover and a randomised verifier.
It certifies that most strings avoid the range; it does not certify a *specific*
`y`. The TFNP reduction is randomised and assumption-loaded, and its moral runs
against a deterministic mechanism: NP-hardness of Avoid would collapse PH.

### W6 — Göös & Suomela, "Locally Checkable Proofs in Distributed Computing"

Mika Göös, Jukka Suomela, Theory of Computing 12(19) (2016), pp. 1–33. Opened this
session: the journal article page (abstract only; body **NOT SEARCHED**).

> Abstract: "We study *decision problems* related to *graph properties* from the perspective of *nondeterministic distributed algorithms*. For a *yes*-instance there must exist a *proof* that can be verified with a distributed algorithm: all nodes must accept a valid proof, and at least one node must reject an invalid proof. We focus on *locally checkable proofs* that can be verified with a constant-time distributed algorithm. ... Among the most difficult graph properties are proving that a graph is symmetric (has a non-trivial automorphism), which requires Omega(n^2) bits per node, and proving that a graph is *not* 3-colorable, which requires Omega(n^2/log n) bits per node."

**Reads.** "Local" here is neighbourhood locality in a *graph*, with per-node
certificates. The certification instance's `forall` ranges over *circuits*, not
over graph neighbourhoods; no opened line maps hypercube neighbourhoods of `w`
onto certifier space. Strain test T2/T3: domain wrong for Q5 at the abstract's own
scope (body not opened).

### Carried / reported, not re-opened

- **GK25 half-Levin NO-side certification** (Goldberg–Kabanets, ECCC TR25-070):
  carried from `watson_halvin_unbundle.md` (read this session), §0 F2: GK25's own
  construction certifies NO-ness "only by the security reduction (an adversary
  circuit C would distinguish Enc(z,0) from Enc(z,1)) — never by a polynomial
  object derived from a witness." Primary **NOT SEARCHED** this session.
- **ILW23 / CL24 avoidance hardness**: reported inside W2 §1 (quoted above);
  primaries **NOT SEARCHED** this session. Counted once with W2 (T6).
- **Satisfying-pairs / rectangular-PCP search framework** (CHLR23, STOC 2023):
  reported inside W1's abstract (rectangular PCPs of proximity as the ingredient)
  and W3's abstract (RSW22 reduction); primary **NOT SEARCHED** this session.
  Dispositioned under Q3 by its reported shape: `FP^NP` search via PCP-assisted
  circuit analysis — actions, not a `w` certificate.

**Not found / not absent.** No opened source uses the corridor's phrase
"instance-local verifiability" for a `w`-indexed family, states a proof system
breaking exactly the generators a `w`-remake would emit, or gives a poly-time
predicate `P(z,x,gamma,w)` with `gamma` derived from `w` alone. This is a search
that found nothing at the named routes (Fig 8 :39), not a proof of absence.

---

## VERDICT

Per object, never averaged. Status labels are **must-remain-true** / **possibly-true**
/ **excluded**; every reverser is named.

### Q1 — RSW22's proof-system equivalence as Option B's mechanism?

**EXCLUDED as a supplied mechanism; the shape is named, the instance is not.**
RSW22 (W1) proves `Avoid ∈ FNP` **iff** a propositional proof system breaks every
non-uniform proof-complexity generator. A proof `pi` for `y ∉ Range(G)` is a
genuine per-instance certificate crossing `forall x, G(x) ≠ y` without enumeration
— the only opened object with that exact quantifier-crossing shape. But:

- the equivalence is *universal* (`every` generator), not `w`-indexed: the
  registration LIMIT ("state which instance class each opened mechanism verifies")
  is triggered — the class verified is all of `Avoid`, and the premise is open;
- `pi` is produced by a prover searching for a proof, not derived from `w` by a
  poly-time procedure: slot 1 (producer) fails. `w ⊨ phi` gives no method to find
  `pi` for `tau(G)_y`;
- the equivalence itself is the unnamed mint generalised: adopting it as Option B's
  mechanism renames the open statement as its own solution (failure #1).

**Must remain true:** the equivalence as stated (W1, abstract).
**Reverser:** a named proof system `P*` plus a poly-time map `w |-> pi` breaking
exactly the emitted family, with `P*`'s checker quantifying only over
`(z, x, pi, w)` — Run 1543's F-2. None is in the sources.

### Q2 — The demi-bits result: mechanism or barrier?

**EXCLUDED as a mechanism — it is a barrier, direction reversed.** RWZ (W2)
Theorem 1.1: existence of a demi-bits generator implies `Avoid ∉ SearchNP`;
equivalently (§1.2, Thm 1.4) demi-bits generators yield secure proof-complexity
generators against `P` — generators for which *no* short `pi` proves
`y ∉ Range(G)`, even for the best `y`. Reporting ILW23/CL24 inside the same opened
source (T6: one pool) agrees conditionally: general avoidance resists deterministic
(W2-reported ILW23) and nondeterministic (W2-reported CL24) search under crypto
premises. A result whose conclusion is "no nondeterministic algorithm" cannot be
the nondeterministic verifier Option B needs.

**Must remain true (conditional):** *if* a demi-bits generator with the stated
stretch exists, *then* the general proof-system route of Q1 is blocked — the
condition is recorded, the premise is not banked (it is unproved; Appendix B
candidates are constructions-from-assumptions, not existence proofs).
**Reverser:** a proof that demi-bits generators with polynomial stretch do not
exist (would unblock Q1's general form, still not supply the `w`-indexed instance).

### Q3 — Restricted `C-Avoid` search algorithms as `w`-verifiers?

**EXCLUDED — named search mechanisms in the wrong currency and provenance.**
Three opened families, read per object:

- **RSW22 framework (W1):** `C-Avoid` in `FP^NP` for typical multi-output classes
  with circuit-analysis data structures; non-trivial `FP^NP` algorithm for De
  Morgan formulas; ingredient rectangular PCPs of proximity. Currency: NP-oracle
  actions. Producer: the search algorithm. `w` never appears.
- **GLW22 (W3):** `NC^0_2`-Avoid in P; small hitting sets for `NC^0`, small CNF/DNF
  and De Morgan under a parity-correlation condition. The hitting set is enumerated
  candidates — Route 3's shape (search over rejects), `w`-invariant unless the
  class condition is made `w`-dependent, which no opened line does.
- **HLZ25 (W4):** `FP^NP` algorithms *iff* unproved hardness premises (recorded,
  not banked); `NC^0_k` local algorithms still exponential-time. "Local" =
  output locality of the generator, a strain against slot 2's determinism.

Each produces `y` by spending actions; none outputs a bits-certificate derivable
from `w`, and none verifies a *given* `y` in poly time without the oracle/search
(T2, T3, T7). Adapting any of them so that `w` selects the instance and the output
`y`'s certificate is `w` itself would be a new mechanism — precisely the unnamed
mint, not a citation.

**Reverser:** a restricted-class result whose algorithm takes `(phi, w)` and emits
a poly-checkable `pi` from `w` on a `w`-dependent carrier family (slots 1–4).
None is in the sources.

### Q4 — The AM / search-AMA protocol as instance-local verifier?

**EXCLUDED — wrong grade, wrong object.** GLSD25 (W5) proves upper bounds on
`|Range(C)|` with an unbounded Merlin and randomised Arthur, and reduces Avoid
(randomised, 1−`epsilon`, under assumptions) to a TFNP problem. Three slot
failures: (i) the object certified is a *size bound*, not a specific avoided
`y` — completeness for the NO side (slot 3) is not even stated per-instance;
(ii) the prover reconstructs the range count — T2's producer/checker collapse,
and the transcript is not `w` (slot 1); (iii) randomised interaction is a
different grade from Run 1496's deterministic poly predicate, and the corridor
never merges the grades. Its headline corollary runs the other way: a decision
problem reducing to Avoid lies in `AM ∩ coAM`, so NP-hardness of Avoid collapses
PH — evidence *against* a general NP mechanism, in the same pool as Q2 (T6).

**Reverser:** a deterministic, non-interactive analogue whose accepting transcript
is poly-derivable from `w`. None is in the sources.

### Q5 — Locally checkable proofs / local certificates?

**EXCLUDED — domain strain fails at the abstract's own scope.** Göös–Suomela (W6)
certify *graph properties* with per-node certificates checked in a constant-time
distributed algorithm; the hardest cases (`not 3-colorable`, `Omega(n^2/log n)`
bits per node) show even graph-NO sides resist small local proofs. The corridor's
`forall` ranges over circuits on `D_z`; hypercube neighbourhoods of `w` are the
ON/OFF supply problem of Route 1, not a locality structure on certifier space
(T8: the level transform is lossy and unbuilt). Body **NOT SEARCHED**; the
exclusion rests on the opened abstract's stated scope plus the strain test, and is
recorded at that grade — not as a body-level proof of absence.

**Reverser:** a locality structure on certifier space, exhibited in an opened
source, under which `w`'s fragments are the per-node certificates. None found.

### Q6 — Packing / antichecker cover / countermodel pair as a new instance-local mechanism?

**EXCLUDED as a new mechanism — genuine repackaging risk, refused.** Read per
object, as instructed:

- **Packing `gamma` (banked certificate half).** Given `gamma`, its check *is*
  instance-local: labels + pairwise-disjoint `diff` sets + strict mass
  `s·b < wtSum` are poly-time over objects represented in `(z, x, gamma)`, and the
  mass lemma discharges the `forall` without re-expansion (halflin_attempt,
  SETTING). This is a named, held *verifier given `gamma`*. It is not Option B's
  mechanism, because Option B needs the producer slot: `gamma` derived from `w`
  alone. Route 1 already refused exactly that (Trap A at the OFF-point label
  `satOfBits o = false`, an UNSAT `forall` at real scale; one ON point of weight 1
  cannot exceed `s·b`). Presenting the packing verifier as "the instance-local
  mechanism" renames the banked certificate half and hides the refused extraction
  — failure #1, and Option A under Option B's name.
- **Countermodel pair `(x, f(x))`.** Refutes one proposed certifier at one point —
  the per-circuit refutation currency, not the certification NO side. Trap C,
  pre-registered at Run 861 (c1): category error, prior zero standalone.
- **Self-reduction restriction tree (mechanism (a) / Option A family).** `w`'s
  restriction tree is an extraction proposal; Route 1 refused the extraction, and
  Run 1543 prices Option A as re-confirmation unless a new extraction idea is
  named. Re-presenting it as avoidance is renames all the way down.

**Must remain true:** the packing verifier, *given* labelled `gamma`, is
instance-local and held (Run 1496 banked positives ride alongside unchanged).
**Reverser:** F-1/F-2 — a named extraction (Option A) or a named avoidance
structure making `gamma` `w`-derivable (Option B). Neither is supplied by citing
the verifier.

### Q7 — Does "no mechanism found" prove F-3 (none exists at any grade)?

**EXCLUDED — F-3 does not fire.** The barriers are conditional: RWZ's wall needs a
demi-bits generator (unproved, W2); ILW23/CL24 need iO/LWE/LPN premises (reported,
not opened, W2 §1). Against the *general* problem they are evidence; against the
`w`-indexed sub-family they exclude nothing — Run 861 (b) already recorded this
correctly: "Promise-structured instance-local verifiability is not excluded by any
anchor found." By T5 (Fig 8 :39-42) a search finding nothing is a budget fact; the
underivable-in-principle horn would need a proof naming its theory and its
sub-family coordinate. None is in the sources, and none is claimed here.

### Overall

**Close as MECHANISM-UNNAMED.** The second horn of DECIDES fires: no opened source
names an instance-local verifiability mechanism whose producer is `w`, whose
verifier is a deterministic poly predicate over `(z, x, gamma, w)`, and whose
completeness covers the emitted certification family. What the literature names
instead is (i) a *general equivalence* whose existence is the open premise (Q1),
(ii) *conditional barriers* to that general form (Q2, Q4), (iii) *search
algorithms* in the actions currency for restricted generator classes (Q3), and
(iv) *local-certificate* theories for a different domain (Q5). The corridor's own
packing verifier is instance-local given `gamma` but its `w`-producer is the
refused extraction (Q6). **Option B stays priced, REGISTERED-NOT-RUN; Run 1543's
trigger F-2 is not fired, and F-3 is not fired either.** The mechanism remains the
unnamed mint.

---

## BETWEEN-LOOP AUDIT (six questions, in order)

1. **Where did you start, and how far have you come?** Start: Run 1543 left Option B
   needing "the instance-local verifiability mechanism NAMED — which the record
   does not hold", prior LOW, demi-bits not gating. Now: the named literature is
   dispositioned per object — equivalence (RSW22), barrier (demi-bits/CL/ILW pool),
   restricted search (RSW/GLW/HLZ), interactive size protocols (GLSD), graph-local
   certificates (Göös–Suomela) — and the corridor's own packing/countermodel are
   fenced off as repackagings. **Narrowed**: the unnamed mint is now located
   precisely (producer slot on the `w`-indexed family), not merely unfilled.
2. **What traction has been found?** Held under check: RSW22 equivalence (W1
   abstract); RWZ Thm 1.1/1.4 conditional barrier (W2 body); GLW22 `NC^0_2` poly
   search + hitting sets (W3); HLZ25 `FP^NP` equivalences as stated (W4, recorded
   not banked); GLSD25 `AM ∩ coAM` collapse corollary (W5); packing verifier given
   `gamma` (Run 1496). Refused with what refused them: proof-system route as
   supplied mechanism (universal scope + producer slot, T8); demi-bits as mechanism
   (direction, Q2); restricted search as verifier (currency/provenance, T2/T7);
   AM protocol (grade + object, T2); LCP (domain strain); packing-as-mechanism
   (renamed closure, Route 1 refusal).
3. **What is still open, and what would close it?** (a) F-2: a named mechanism —
   a proof system breaking exactly the emitted family with `pi` poly-derived from
   `w`, or an avoidance structure making `gamma` `w`-derivable under S2/S3/S4.
   (b) F-3: a proof that no mechanism exists on the `w`-indexed family at any
   grade, naming its theory/coordinate. (c) The demi-bits premise itself —
   existence or non-existence of polynomial-stretch demi-bits generators (W2
   Appendix B candidates, not opened beyond report). None is claimed here.
4. **What did the aggregate surface?** One per line, never merged: (i) quantifier
   direction (exists-side producer vs forall-side verifier); (ii) producer
   provenance (`w`-derived vs searched vs prover-found); (iii) verifier grade
   (deterministic poly / `FP^NP` / interactive randomised); (iv) instance class
   (all generators / restricted `C` / graph properties / `w`-indexed family);
   (v) currency split (proof bits vs search actions vs prover messages);
   (vi) conditional barrier pool (demi-bits/iO/LWE-LPN, one witness);
   (vii) banked packing verifier vs refused `w`-extraction.
5. **What is each one's status?** Must remain true: (i)–(v) structure, (vii) split.
   Possibly true: a sub-family mechanism exists (not excluded, Q7); demi-bits
   generators exist (premise of W2, unproved). Excluded: every opened candidate
   *as* Option B's firing mechanism; F-3 as a proved statement.
6. **Which of them is a room?** (a) is the F-2 trigger — already registered as this
   room's closure; it stays priced until a mechanism is named, and no new room
   opens on it without one. (b) is the obstruction-theorem formalisation at this
   face (Run 1496/1543 F-3), named-not-run. (c) belongs to the demi-bits literature,
   not to this corridor's buildable work. The excluded rows are closed.

---

## FIVE-NAMED-FAILURES CHECK

1. **Rooms that rename a closure.** Closure searched named: instance-local
   NP-verification / avoidance mechanisms external to the corridor. The tempting
   renames — packing verifier as "instance-local check" (Q6), RSW22's universal
   equivalence as "the mechanism" (Q1), `FP^NP` search as "verification" (Q3) —
   are each refused with their slot failure named. **Pass.**
2. **Anchor read too narrowly.** Currency anchored to the `forall` over certifiers
   on `D_z` and to clause (ii)'s producer slot, not to `gamma`'s syntax alone; no
   world citation accepted as a formal receipt, and HLZ25/RSW22 stated implications
   recorded as source statements, never banked (route ceiling). **Pass.**
3. **Inert vocabulary.** Each term earns its place: witness/import → Fig 9 :19;
   filter/verdict → Fig 9 :60; non-producing checker → Fig 10 :42; found-nothing →
   Fig 8 :39; two currencies → Fig 12 :125-130; generator-crosses → Fig 10 :68-69;
   one evidence pool → Fig 2 :40. "Instance-local" strains against every world
   source (none uses the phrase) — recorded as corridor vocabulary, used only in
   Run 861's sense. **Pass.**
4. **Pricing that is descriptive.** Prices carry unit and source: proof `pi` in bits
   (W1/W2 definitions); `FP^NP` search in oracle actions (W1 item 1, W4);
   `NC^0_k` local search at `O(n2^{(k-2)/(k-1)n})` actions (W4 verbatim);
   AM transcripts in unbounded prover messages + verifier coins (W5); `w` in `|w|`
   bits with a poly check (Run 861 S2). No sum across currencies (T7). **Pass.**
5. **Repetition as traction.** Distinct from Run 861 (which classified mechanism
   (b) by prior and named RSW22/RWZ as anchors, leaving the instance-local escape
   "manufacture structure first") and from Run 1496/1543 (corridor routes + pricing):
   this pass opens the primaries, adds the post-861 families (HLZ25 equivalences,
   GLSD25 AM protocol), and tests each candidate against the six-slot contract.
   Run 861's classification is carried, not re-derived. **Pass.**

---

## NEXT PIECE

Named, not run: **the F-2 trigger, in either of its two named shapes** —

1. a proof system `P*` breaking exactly the `w`-indexed generator family the
   remake would emit, with the proof `pi` poly-time derivable from `w` (producer
   slot), checked by a deterministic poly predicate over `(z, x, pi, w)` (verifier
   slot), on a carrier-diverse family (S3) of the actual certification-task problem
   (S4); or
2. an avoidance structure on the emitted instance making the banked packing's
   `gamma` `w`-derivable — which is Option B collapsing into a new extraction idea,
   recorded as such, not as a citation of the packing verifier.

Until one shape is named in an opened source, Option B stays priced and the remake
stays REGISTERED-NOT-RUN (Run 1543). The F-3 horn — a formalised proof that no
mechanism exists on this family at any grade — likewise stays open; the
conditional general barriers (W2, one pool) do not discharge it (Q7).

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
