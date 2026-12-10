# WATSON UNBUNDLING — the half-Levin experiment (REMAINING_TARGET_WORK step 1)

Written 2026-12-07. Subagent pass, per the record's discipline: Tether figures
primary, world sources read in full and cited, no builds, no P vs NP claim.
The falsifier is written IN FULL here, pre-registered before any run (§7).
This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md; the main session stamps.

```
DECIDES:     if mechanism (a) or (c-composed) passes checks S1-S4 at toy scale -> stage
             the experiment (design pass, then toy run). If the attempt census shows only
             Trap A / B / C landings -> bank the obstruction theorem ("half-Levin cannot
             carry the lift"), formalizable. If ONLY mechanism (b) survives -> do not
             stage; the piece is named-open in the field and gates.
HOURS:       this decomposition pass: done (one session). Toy-scale falsifier protocol:
             hours each at the demonstrated cadence. No builds in this pass.
PRIOR CASE:  the record runs 807-859 (Q7: cover(A_s)=s+1 TIGHT; Campaign B: F-free s<=8
             kernel-certified anticheckers; run 859 growth law) — same residual shape:
             toy-certified pieces under a named residue. Literature prior case: GK25
             (ECCC TR25-070 / CCC 2025) defines the half-Levin reduction itself; GJK
             (ECCC TR26-091) separates half-Levin NP-hardness from Levin impossibility.
ANALOGUE:    zero-knowledge proof systems (Fig 10 :292): "the verifier's non-access to
             the witness is what makes the verification sound rather than a limitation
             it tolerates." Maps here: the certification instance's NO-side verifier is
             designed to NOT need the forall — the witness's non-transparency across the
             seam is the design resource, not the defect.
LIMIT:       at toy scale (n <= 16, s <= 8, Campaign B's certified window) every check in
             the falsifier is EXHAUSTIVE — all size-s circuits are enumerable, so the
             declared predicate P vs brute-force NO-side equivalence is directly
             checkable. At scale the checks reduce to the pre-declared predicate; the
             verifier's budget is poly and declared before the run. Every "only N" in
             S3's census comes from the enumerated toy input census; denominator stated
             per check.
```

## 0. QUESTION and the reduction's exact contract

QUESTION: can the half-Levin reduction from SAT be given a NO-side witness
extraction — the input-dependent lift of the O2P construction into NP — and if
not, which mechanism of the extraction fails, nameably, at every route tried?

The record's target (REMAINING_TARGET_WORK.md, unchanged): construct, for a
decision problem in NP, an explicit NO-instance of a black-box meta-complexity
problem whose operational certification task is hard, via a half-Levin
reduction — sufficient to rule out Algorithmica. Concrete form: lift the O2P
construction (arXiv 2510.15268) into an NP decision class (NP fixed-polynomial
lower bounds). The §1 obstruction: an NO instance of MCSP says "no small
circuit produces this table" — a forall over circuits, coNP-shaped; O2P/S2P
express it via the input-oblivious witness (P/poly); NP cannot without a
collapse. "Removing obliviousness while keeping the witness NP-verifiable is
the whole gap."

THE LITERATURE'S EXACT CONTRACT. GK25 (Goldberg–Kabanets, ECCC TR25-070 / CCC
2025, "Witness Encryption and NP-Hardness of Learning"), Definition 27:

> "A half-Levin reduction (R, R_wit) from L1 to L2 consists of polynomial-time
> machines R and R_wit with the following properties. For any L1-instance x,
> x in L1 <=> R(x) in L2; for any (x, w) in V_L1, it holds that (R(x),
> R_wit(x, w)) in V_L2. In contrast to a standard Levin reduction, we do not
> require a third algorithm transforming L2-witnesses into L1-witnesses."

Read clause by clause, this pins three facts that the whole unbundling hangs on:

(F1) The half-Levin clause binds ONLY on the EXISTS-side. R_wit takes a witness
     AS INPUT; it has nothing to consume on the forall-side. The "half" is not
     an engineering shortfall — it is the omitted third map of a Levin
     reduction, by definition.

(F2) The decision clause x in L1 <=> R(x) in L2 preserves POLARITY: SAT-YES
     maps to L2-YES. The experiment as specified (REMAINING_TARGET_WORK §5.1)
     wants the opposite: (phi, w) with w SATISFYING — a YES pair of SAT — must
     emit (z, x) that is a NO instance of the certification problem, with w
     verifying the NO side. That is a YES-to-NO reduction: R reduces SAT to
     the COMPLEMENT side of the meta-complexity problem. No definition in the
     surveyed literature names a witness-forward-to-NO-side reduction. GK25's
     own construction is the mirror image: there, z in L gives E = R(z) a YES
     instance of CGL (witnessed by Dec(., z, w)), and z not in L gives a NO
     instance whose NO-ness is certified only by the security reduction (an
     adversary circuit C would distinguish Enc(z,0) from Enc(z,1)) — never by
     a polynomial object derived from a witness.

(F3) The withholding is therefore STRUCTURAL at the definition level and
     THEOREM-SHAPED at the consequence level. GJK (ECCC TR26-091, 2026:
     "Non-Levin NP-Hardness of Implicit MCSP and PAC Learning under Few
     Assumptions"): several meta-complexity problems are NP-hard under
     randomized half-Levin reductions and PROVABLY CANNOT be NP-hard under
     randomized Levin reductions (under iO + no i.o.-subexp-optimal proof
     systems). Mazor–Pass (CCC 2024, "Gap MCSP Is Not (Levin) NP-Complete in
     Obfustopia") exclude witness-PRESERVING reductions to GapMCSP/MKTP under
     plausible assumptions. So the field has already separated the two
     directions: the missing witness-backward map is not merely unknown, its
     unconditional existence is excluded in the randomized setting under
     named assumptions. NOTE the direction discipline: those exclusions rule
     the L2-witness -> L1-witness map, not the experiment's L1-witness ->
     L2-NO-side map — the experiment's polarity inversion is exactly the
     direction no named result covers. That is the experiment's genuine
     novelty, and the reason its falsifier must be its own, not borrowed.

Ilango (FOCS 2021, "The Minimum Formula Size Problem is (ETH) Hard") states the
field's own version of the asymmetry: "any proof of hardness for MCSP
implicitly shows how to 'efficiently generate' intractable NO instances for
MCSP, but intractable NO instances of MCSP correspond to functions that require
large circuits, and we do not know how to produce explicit hard functions."
Folklore-named, theorem-shaped where it counts.

## 1. Unbundling piece 1 — WHAT IS "THE WITNESS"? Two roles, one object

The word "witness" appears in the experiment with two roles that must be kept
apart before anything else (Fig 9 :1141: "when the split lands on a union
rather than a partition, unbundle before you search again"; :1146 "the residue
is finally describable" — this split is exactly what makes the residue
describable).

ROLE-RED (the reduction role): w is the SAT-side YES witness, the input to
R_wit, the thing that exists because phi is satisfiable. In GK25's machinery
it is consumed to BUILD the L2-YES witness (the decoder circuit). In the
experiment it is consumed to BUILD the instance (z, x) and its certificate.
Its epistemic status: imported. Fig 9 :1106-1107: "the witness is always
imported -> 'it is not in here' cannot be proved from inside." The NO-side
certificate cannot be minted from inside the certification instance's own
closure; it must arrive from SAT. That is not a defect of the design — it is
the design's only working channel.

ROLE-BLUE (the certification role): the NO-side witness of the certification
instance — what the verifier checks. The certification task (accept iff
x = z; reject iff f(x) != f(z)) has a domain D = {z} u {y : f(y) != f(z)}.
Its NO side: NO circuit C of size <= s meets the spec on D — a forall over
circuits. A witness for THAT claim is not a point; a single point (x, f(x))
only refutes one proposed C (the inner existential). The witness Role-Blue
needs is an object from which the forall follows by local checks — the
record's antichecker, whose cover number cover(A_s) = s+1 is TIGHT at toy
scale (Q7).

ARE THEY THE SAME OBJECT? In the target formulation: the experiment's entire
content is the IDENTITY claim — the same w plays both roles. Role-Red w (the
satisfying assignment) must BE Role-Blue w (the NO-side certificate). The
unbundling verdict: they are not the same object by nature; the experiment is
the construction that makes them coincide on the emitted instances. Concretely,
the reduction must absorb the forall into structure that w's assignment
pattern controls — the antichecker collection derived from w's literal
assignments must cover the certifier space A_s (s+1 points, Q7-tight), so that
"every small certifier fails" decomposes into s+1 locally checkable refutations
each anchored in a fragment of w. Where that absorption fails, TRAP A fires
(the forall returns). Where the absorption succeeds but w's fingerprint
vanishes from the carrier (the instance becomes a function of |phi| alone),
TRAP B fires (oblivious; the P/poly return — exactly the O2P situation, where
Gajulapalli–Li–Volkovich's algorithm "is oblivious to x, since for any x of
length n, f_{n,s} is the same").

One more precisely-stated piece, because it is the likeliest design error: the
NO side being "f(x) != f(z), a single evaluation refutes" is a claim about
refuting a PROPOSED certifier, not about the instance's NO side. The
certification instance's NO side quantifies over certifiers. The single
evaluation is the per-circuit refutation currency; the antichecker cover is the
composition that turns s+1 of them into the forall-certificate. Both halves
exist at toy scale; their composition through w is the untested piece.

## 2. Unbundling piece 2 — WHAT HALF-LEVIN WITHHOLDS, PRECISELY

Precisely: the third map. A Levin reduction (GJK's promise-problem form) is a
triplet (f, g, h): many-one; witness mapping YES->YES; witness recovery from
"not no"-witnesses of the second back to the first. Half-Levin = (f, g) — the
h map deleted. The experiment does not ask for h (that direction is
Mazor–Pass-excluded and GJK-excluded under assumptions); it asks for a map the
taxonomy does not contain: g' : L1-YES-witness -> L2-NO-side-certificate, with
polarity inverted in the decision clause.

Why YES witnesses come "for free" and NO witnesses do not: R_wit's correctness
clause is conditioned on (x, w) in V_L1 — the existential side, where an object
is handed over to be transformed. The forall side has no object to hand over;
an NP relation over NO instances would be a coNP relation over the language.
The asymmetry is the EXISTS/FORALL asymmetry of NP vs coNP, restated one level
up at the reduction's interface. At that level it is definitional folklore
(GK25 named and formalized the half in 2025; Karp–Levin vs Levin distinctions
go back to GGSW13's witness encryption, which is precisely a device for using
the forward map while the backward direction stays hard).

But the consequence level is theorem-shaped, and the record should not treat
the withholding as merely folkloric: GJK TR26-091 and Mazor–Pass CCC 2024 both
show the field can EXCLUDE the repaired direction under plausible assumptions.
The honest classification: the asymmetry itself = literature-anchored (ii);
"extract NO witnesses for free anyway, by instance-specific structure" = the
named-open region the experiment probes, with the field's exclusion results
set as the tripwires (any extraction mechanism that composes into a general
Levin-type reduction to GapMCSP/CGL contradicts GJK's conditional exclusion —
a checkable consistency constraint on any proposed mechanism).

## 3. Unbundling piece 3 — THE FOUR CANDIDATE MECHANISMS, with priors

### (a) The self-reduction route — prior: MODERATE-LOW, highest toy-leverage

Mechanism: SAT is self-reducible; the satisfying assignment w induces, along
its restriction tree, a laminar family of sub-instances each still satisfiable.
The proposal: build the certification instance so that the antichecker
collection (the s+1 covering points) is derived from w's restriction tree, and
the per-point refutations are w-local. The reduction's structure then carries
the NO-side certificate as a byproduct of the tree w induces — the witness is
not extracted from the reduction, it is inherited from SAT's own structure and
re-aimed.

Priors and anchors:
- For: Q7's cover(A_s) = s+1 TIGHT (the exact minimum consistent-DNF sizes
  computed) says the covering object EXISTS and is small at toy scale;
  Campaign B certified the F-free s<=8 kernel-certified antichecker collection.
  The pieces the composition needs are toy-certified.
- Against: what w certifies about SAT is an EXISTS-statement ("these literals
  satisfy these clauses"); transferring it into a FORALL-certificate requires
  the instance construction to absorb the quantifier flip. No literature
  machinery does this transfer for meta-complexity NO instances; the field's
  nearest named object is Pich–Santhanam's open problem "Witnessing of
  NP not in P/poly" (Simons 2023 open problems, Problem 3) — the witnessing
  question for exactly this kind of lower bound is the field's own named open.
- Trap risk: TRAP A (the flip re-opens) primarily; TRAP B secondary (if the
  tree structure is a function of phi's shape alone, w's fingerprint must be
  forced into the carrier deliberately).

Classification: (i) bounded-checkable at toy scale — the composition step is
directly testable at s <= 8 with exhaustive circuit enumeration; (ii)
partially anchored (self-reducibility folklore; the antichecker cover numbers
banked); the transfer step itself: (iii) adjacent (Pich–Santhanam's named
open), untested at any scale.

### (b) The range-avoidance route — prior: LOW; barrier-adjacent; instance-local escape untested

Mechanism: O2P's machinery made input-dependent — the avoidance problem's
witnesses ARE the NO instances; let w index the avoidance step, choosing WHICH
Avoid instance to solve per input, so the avoided output's NO-ness becomes
w-verifiable.

Priors and anchors:
- The general form is named-open with sharp anchors. RSW22 (Ren–Santhanam–Wang,
  ECCC TR22-048, "On the Range Avoidance Problem for Circuits"): "Avoid is in
  FNP if and only if there is a propositional proof system that breaks every
  non-uniform proof complexity generator." NP-verifiability of avoidance
  outputs is EQUIVALENT to an open proof-complexity statement. The
  demi-bits line (Ren–Wang–Zhong, ITCS 2026 / ECCC TR25-191) strengthens the
  wall: "If there exists a demi-bits generator G, then Avoid is not in
  SearchNP" — under plausible assumptions even the search version resists
  nondeterministic solving in general.
- The O2P mechanism itself (2510.15268, Gajulapalli–Li–Volkovich): solve
  Avoid on the prefix truth-table generator PTT_{n,s} (|E_{n,s}| = 5 s log s
  bits in, |E_{n,s}|+1 out); the S2P algorithm (CHR24/Li24) is single-valued
  and "oblivious to x, since for any x of length n, f_{n,s} is the same."
  Input-dependence would have to break exactly that obliviousness — the
  avoidance instance or the avoided point must depend on (phi, w).
- The escape the experiment is entitled to: the field's equivalences bind the
  GENERAL problem; the experiment needs NP-verifiability only on the
  w-indexed, structured sub-family the reduction emits. Promise-structured
  instance-local verifiability is not excluded by any anchor found. But the
  burden is correspondingly high: the structure must do the work the proof
  system cannot.

Classification: (iii) named-open in its general form, with the two sharpest
anchors in the field (RSW22's FNP equivalence; demi-bits' Avoid not in
SearchNP); the instance-local escape: (i)-testable in principle, but it rides
on a live open problem — this mechanism does not gate the experiment, it is
gated BY the field's open problem unless the instance-local structure is
manufactured first (which is mechanism (a)'s job).

### (c) The certification-task route — prior: the composition is the strongest; the naive form is a category error

Mechanism: the task's NO side is f(x) != f(z); a SINGLE evaluation refutes any
proposed certifier at that point; so the witness is just the pair (x, f(x)) —
why is that not an NP witness for the hardness claim?

Answer, precisely: because it witnesses the wrong quantifier layer. The
certification instance's NO side is "no circuit of size <= s meets the spec on
D" — the pair (x, f(x)) refutes ONE circuit. It is the per-circuit refutation
currency. What makes it not an NP witness for the hardness claim is the second
layer, and no reorientation of the pair fixes that; only composition does.
The composition the record already owns: the antichecker cover. cover(A_s) =
s+1 (Q7, TIGHT): a collection of s+1 consistent points such that any circuit
consistent with all of them is forced out of A_s's refuted class — s+1
locally-checkable refutations compose into the forall-certificate. Campaign B
certified the collection for s <= 8.

So mechanism (c) decomposes:
  (c1) naive single-evaluation witness — classified: category error,
       bounded-checkable at toy scale but vacuous for the hardness claim;
       prior ZERO as a standalone. Pre-registering its failure mode as
       TRAP C (below): the bespoke-problem cheat, where the spec is weakened
       until the NO side becomes single-point checkable.
  (c2) composed form (pair witnesses + antichecker cover through w) — prior:
       MODERATE, the strongest of the four for staging; classification: (i)
       toy-certified pieces (Q7, Campaign B, run 859's growth law), (iii)
       residue named (alpha(n,s) open at s >= 6; the n-uniform lift exists
       for s <= 5), (iv) partially parked (the record's line "half-Levin
       withholds witness extraction, antichecker supplies it" — this
       composition IS that line, now with named mechanisms).

### (d) The metacircular route — prior: it dictates design, it does not compete

Mechanism: the corpus's own lesson applied to the question "what would the
framework say the witness IS?"

The framework's answer, from the figures:
- Fig 10 :276: "a generator crosses, an instance does not, and the level it
  lands on remakes it." The witness does not cross the seam AS the new
  instance's witness; the instance it lands on is remade at the new level.
  Read operationally: extraction-as-carry is the wrong picture; the design
  must remake the instance so w's structure plays the certifying role in it.
- Fig 9 :1100-1107: the witness sits at the reachability break; "the witness
  is always imported"; "'it is not in here' cannot be proved from inside."
  The NO-side certificate must be imported from SAT — the experiment's
  premise, not its obstacle.
- Fig 10 :290: "Three panels, one move: arrange for refusal. Nothing on the
  list is judgment, which is why the seat survives being held by someone who
  cannot see inside." The verifier's non-access (Fig 10 :292, zero-knowledge
  see-also) is the soundness resource: the certification instance's NO-side
  verifier should be checkable WITHOUT re-expanding the forall — which is
  exactly SUCCESS clause (ii).
- Fig 12 :529 (the refusal currency): "A vocabulary that cannot refuse can
  only accumulate." The record's derived line (automation runs 121/160): a
  refusal removes standing to be composed over, not the item; the instrument
  of refusal at the seam is the missing piece — the metacircular reading says
  the NO-side witness IS the refusal instrument: the object that removes a
  candidate certifier's standing. The antichecker is that object made
  explicit.

Classification: (iv) the record's parked plausibility — the record already
holds this composition ("half-Levin withholds witness extraction, so the
antichecker must supply it", TETHER_VPVNP_TRANSFER_RECORD line 1231; "the
half-Levin route withholds witness extraction, so the antichecker must supply
it", line 1004-1005). It gates nothing by itself; it sets one binding design
constraint: the extraction must be a REMAKE (instance rebuilt so w certifies),
not a CARRY (w reused as a certificate for an unchanged instance). Any attempt
that carries w across unmodified is pre-classified as heading for Trap A.

## 4. THE CLASSIFICATION TABLE (every piece)

| # | piece | classification | anchor |
|---|---|---|---|
| 1 | The witness's dual role (Red/Blue) and the identity claim | (i) toy-testable — construct (phi, w) pairs, use w both as R_wit input and as NO-side verifier, check both uses at s <= 8 | this report §1; Fig 9 :1141 |
| 2 | Half-Levin's withholding = the deleted third map | (ii) literature-anchored — GK25 Def 27 is the named concept | ECCC TR25-070 |
| 3 | The withholding's consequence-level separation (Levin excluded under assumptions) | (ii) anchored, conditional — theorem-shaped | GJK TR26-091; Mazor–Pass CCC 2024 |
| 4 | The experiment's polarity inversion (YES->NO, witness-forward-to-NO-side) | (iii)-adjacent — NO named reduction concept covers it; the field's nearest objects certify NO-ness only via security reductions | GK25 §1.3; this §0 (F2) |
| 5 | Mechanism (a) self-reduction transfer | (i) toy-testable now; (iii) adjacent (Pich–Santhanam "Witnessing of NP not in P/poly") | Q7; Campaign B; Simons 2023 open problems |
| 6 | Mechanism (b) input-dependent avoidance, general form | (iii) named-open, barrier-adjacent | RSW22 TR22-048 (Avoid in FNP <=> proof system breaks every non-uniform generator); RWZ ITCS 2026 (Avoid not in SearchNP under demi-bits) |
| 7 | Mechanism (b) instance-local escape (w-indexed sub-family) | (i)-testable, rides on #6; does not gate | O2P 2510.15268 mechanism |
| 8 | Mechanism (c1) naive single-evaluation witness | category error; vacuous; pre-registered as Trap C's bait | this §3c |
| 9 | Mechanism (c2) composed: pair witnesses + antichecker cover | (i) toy-certified pieces; (iii) residue (alpha(n,s), s >= 6); (iv) parked line now mechanized | Q7 cover s+1 TIGHT; Campaign B s <= 8; record line 1231 |
| 10 | Mechanism (d) metacircular reading | (iv) the record's parked plausibility — binding design constraint only | Fig 10 :276, :290, :292; Fig 9 :1106; Fig 12 :529 |
| 11 | The O2P obliviousness that Trap B guards | (ii) anchored — the published algorithm's obliviousness is explicit | 2510.15268: "oblivious to x, since for any x of length n, f_{n,s} is the same" |
| 12 | The NO-instance/coNP obstruction itself | (ii) anchored at the equivalence level (Santhanam: "Every NO instance (F,s) of MCSP corresponds to a circuit lower bound... and conversely all circuit lower bounds are encoded into the problem") | Santhanam CCR 2025 / UvA lecture |

## 5. TETHER DERIVATION (primary, verbatim)

DOMAIN CENSUS (R by arity, symmetry, scale): the rooms touched are the
reduction room (R: instances and witnesses, arity 2, asymmetric — the witness
flows one way), the certification room (R: certifiers and refuting points,
arity 2, asymmetric — the refutation flows up a quantifier), the record room
(R: attempts and their trap classification, arity 1, reflexive), and the
field room (R: named concepts and their coverage, arity 2). Order by
dependency: field room anchors what is named; reduction room fixes the
contract; certification room holds the witness's Blue role; record room banks
outcomes. One line each: reduction room actors = (R, R_wit), currency =
witness-flow, anchor = GK25's clause set; certification room actors =
certifiers vs the spec, currency = per-point refutations composed into
forall-certificates, anchor = the domain D; record room actors = attempts,
currency = trap classifications, anchor = the pre-registered falsifier; field
room actors = named results, currency = coverage, anchor = the surveyed
papers.

TETHER (primary, verbatim):
- Fig 9 :1106-1107 "the witness is always imported -> 'it is not in here'
  cannot be proved from inside" -> the NO-side certificate cannot be minted
  inside the certification instance's closure; importing it from SAT is the
  only channel. This is why the experiment is shaped as a reduction FROM SAT
  at all. [single-source for the import claim; triangulated for the
  cannot-prove-inside claim with Fig 6 :23 "No frame escapes its own
  closure" — already banked in the record's barrier derivation]
- Fig 10 :276 "a generator crosses, an instance does not, and the level it
  lands on remakes it" -> extraction-as-carry is category-wrong; the design
  must REMAKE the instance at the certification level so w's structure
  certifies in it. Directly selects mechanism (a)/(c2) over any carry-shaped
  route, and pre-classifies carry-shaped attempts as Trap A-bound.
- Fig 10 :290-292 "arrange for refusal... the seat survives being held by
  someone who cannot see inside... the verifier's non-access to the witness
  is what makes the verification sound" -> SUCCESS clause (ii) (no forall
  re-expansion) is not a convenience; it is the soundness condition. A
  verifier that needs the forall is a verifier with access it must not have.
- Fig 9 :1147 "Use filters for the budget and witnesses for the verdict.
  Never let a filter hand you a verdict." -> the toy census (exhaustive
  enumeration) is the BUDGET instrument; the verdict (extraction works or a
  named trap fired) must come from the witness object itself (the declared
  predicate P), never from the census alone. Operational consequence: a
  failed equivalence between P and brute-force NO-side at toy scale is
  Trap A evidence about P, and the classification is recorded per attempt.
- Fig 12 :529 "A vocabulary that cannot refuse can only accumulate" ->
  the falsifier's trap taxonomy is the refusal vocabulary; without Trap A/B/C
  named in advance, failed attempts would accumulate as moods. The record's
  norm ("a null result lands as data, not as a mood") is this line executed.

triangulation: the remake-over-carry verdict rests on two figures with low
overlap (Fig 10's level-remaking; Fig 9's import-at-the-break) — triangulated.
The world corroborates all of it (below) and nowhere conflicts; the closest
world object (GK25's WE) certifies NO-ness only via security reductions —
consistent with "cannot prove it from inside," which is why the experiment
imports.

## 6. WORLD (secondary; each source read, quoted, mapped)

- Goldberg–Kabanets, ECCC TR25-070 / CCC 2025 (LIPIcs vol 339, #34):
  "witness encryption for a language L in NP is equivalent to a half-Levin
  reduction from L to the Computational Gap Learning problem... where a
  half-Levin reduction is the same as a Levin reduction but only required to
  preserve witnesses in one direction." -> Predicts: the experiment's contract
  is exactly GK25's (R, R_wit) plus an inverted-polarity clause no paper
  states. Corroborates the unbundling's F1/F2; corroborates Fig 10 :276 (their
  NO-side certification is a security-reduction remake, not a carried
  witness).
- Goldberg–Juvekar–Kabanets, ECCC TR26-091 (2026): meta-complexity problems
  "NP-hard under randomized polynomial-time (half-Levin) reductions, and
  provably cannot be NP-hard under randomized Levin reductions" under iO +
  no-i.o.-subexp-optimal-proof-systems. -> Predicts: the witness-backward
  direction is separable and excluded conditionally; the experiment's
  YES->NO direction is uncovered by it. Corroborates F3's theorem-shaped
  consequence level; sets the consistency tripwire for any proposed
  extraction mechanism.
- Mazor–Pass, CCC 2024 (LIPIcs, "Gap MCSP Is Not (Levin) NP-Complete in
  Obfustopia"): Gap MCSP/MKTP not NP-complete w.r.t. Levin reductions under
  believable assumptions. -> Same reading, independent group. Corroborates.
- Gajulapalli–Li–Volkovich, arXiv 2510.15268 ("Oblivious Complexity Classes
  Revisited"): the O2P lower bound via "Avoid(TT_{n,s}) will output a
  truth-table not in the range of TT_{n,s} and hence not decided by any
  s-sized circuit"; the algorithm "is oblivious to x, since for any x of
  length n, f_{n,s} is the same." -> Predicts Trap B's exact shape: any
  construction whose hardness carrier is a per-length function lands in
  P/poly-shaped obliviousness. Corroborates the S3 census design.
- Ren–Santhanam–Wang, ECCC TR22-048: "Avoid is in FNP if and only if there is
  a propositional proof system that breaks every non-uniform proof complexity
  generator." -> Predicts mechanism (b)'s general form is equivalent to an
  open proof-complexity statement: named-open, not folklore. Corroborates
  the classification; the instance-local escape remains the experiment's
  entitled probe.
- Ren–Wang–Zhong, ITCS 2026 / ECCC TR25-191 ("...from Demi-Bits"): "If there
  exists a demi-bits generator G, then Avoid is not in SearchNP." ->
  Predicts: even nondeterministic search for avoidance outputs is
  assumption-gated in general. Corroborates (b)'s LOW prior.
- Santhanam, CCR 2025 survey + UvA lecture: "Showing that DTIME(2^O(n)) does
  not have Boolean circuits of size s(n) is equivalent to efficiently
  constructing NO instances of MCSP[s(log(N))]"; "Every NO instance (F,s) of
  MCSP corresponds to a circuit lower bound... conversely all circuit lower
  bounds are encoded into the problem." -> Anchors the target's equivalence
  (record §1). Corroborates.
- Pich–Santhanam, Simons meta-complexity open problems (2023), Problem 3
  "Witnessing of NP not in P/poly": the witnessing question for the search
  version is the field's own named open. -> Predicts mechanism (a)'s transfer
  step sits on a named open, not on unexplored territory. Corroborates.
- Ilango, FOCS 2021: "any proof of hardness for MCSP implicitly shows how to
  'efficiently generate' intractable NO instances for MCSP... we do not know
  how to produce explicit hard functions." -> The field's folklore-named
  version of exactly the experiment's crux. Corroborates.

No world source conflicts with the figures' verdicts. One precision note
recorded per the authority order: GK25's deterministic half-Levin clause
preserves polarity YES->YES; the experiment's YES->NO inversion is NOT a
half-Levin reduction in GK25's sense. The record's shorthand "via a
half-Levin reduction" should be read as "via the GK25 machinery with an
inverted-polarity clause" — the experiment is a new reduction type built on
the half-Levin skeleton. If the main session prefers, rename it in the target
text to "witness-forward reduction (half-Levin skeleton, inverted polarity)"
to keep the contract unambiguous at the falsifier's S4 check.

## 7. THE PRE-REGISTERED FALSIFIER (in full; binds before any run)

CONTRACT. A candidate is a deterministic poly-time procedure E taking
(phi, w) with V_SAT(phi, w) = 1 (else E aborts — out of contract, no result
recorded) and emitting (z, x, gamma) where gamma is the NO-side certificate
derived from w, together with TWO objects declared BEFORE the run:
  - P: the fixed poly-time predicate P(z, x, gamma, w) claimed equivalent to
    the NO side on the emitted family;
  - s(n): the size bound and the concrete certification task spec (the
    carrier f, computable in poly time from the instance description; the
    domain D = {z} u {y : f(y) != f(z)}; the spec: accept iff input = z,
    reject iff f(input) != f(z)).
Anything declared after seeing a failing census is void; the run restarts
with a new registration. (This is the record's norm: the refuter is
pre-registered before the attempt, per REMAINING_TARGET_WORK §5.1, here made
operational.)

SUCCESS — "the extraction works" — iff ALL of S1-S4 hold on the declared
family, checked at toy scale with EXHAUSTIVE enumeration (all size-s circuits
enumerable at the toy window; this enumeration is the budget instrument, Fig
9 :1147 — it never issues the verdict, it only tests P):

  S1 (well-formedness): (z, x, gamma) is a well-formed certification
      instance: f is poly-time computable from the instance description;
      |z|, |x|, |gamma| <= poly(|phi|); D is well-defined (x in D, and if
      x != z then f(x) != f(z) holds by construction — checked, not assumed);
      E is deterministic (same input, same output; hash recorded).

  S2 (NO-side NP-verifiability — the no-forall-re-expansion clause): the
      declared predicate P is equivalent, ON THE EMITTED FAMILY, to the NO
      side "no circuit C with |C| <= s(n) meets the spec on D", verified by
      exhaustive toy census: for every emitted instance in the toy census,
      P(z, x, gamma, w) = 1 iff the enumerated circuit set contains no
      certifier. P's runtime is bounded by poly(|phi|, |z|, |x|) independent
      of the number of size-s circuits, and P quantifies only over objects
      with representations inside (z, x, gamma, w). The certificate gamma
      must be derivable from w alone plus the instance (no additional
      advice; no re-derivation from phi beyond what w determines).

  S3 (input-dependence — the anti-Trap-B clause): over the toy input census
      (>= 2 distinct (phi, w) pairs per tested length n; the census is the
      denominator and is enumerated in the registration), the emitted family
      contains >= 2 distinct hardness carriers per length, AND there is no
      poly-length advice a(n) generating the length-n instances alone
      (checked by: two same-length inputs with different w emit instances
      differing in the carrier z, not merely in padding; and the carrier is
      not a function of n alone).

  S4 (load-bearing — the bridge clause): the emitted NO instance is an
      instance of the ACTUAL certification-task meta-complexity problem
      carried by the target (not a bespoke problem manufactured for
      checkability): the YES side of the emitted instance is "there exists a
      certifier of size <= s(n) for the spec", and the record's direction
      M^cert(f) <= M(f) is respected — i.e., a size-s certifier for the
      emitted instance would yield, by the construction's own stated bridge,
      a circuit of size <= s' = poly(s) violating the fixed-polynomial lower
      bound the target names, via a bridge whose statement is written in the
      registration (which encode/decode steps it assumes, per the record's
      H-ENC/H-TRANS/H-UNIF/H-CONSTR discipline).

  On success: the experiment stages upward — the NO construction has landed
  in NP (witness-checkable, input-dependent) on the toy window, and the next
  step is the toy-to-real bridge spec (record §5.6), not a celebration.

STRUCTURAL FAILURE — every attempt is classified into exactly one named trap;
the classification names the step where the trap fired:

  TRAP A (the forall returns): P's claimed equivalence fails the exhaustive
      census (some enumerated circuit certifies while P = 1, or vice versa),
      OR P's correctness argument requires quantification over circuits not
      represented in (z, x, gamma, w). Banked as: Trap A at step <named>;
      the census cell and the offending circuit recorded (the antichecker
      kill-data discipline: what killed it is data).

  TRAP B (oblivious degeneracy): S3's census shows <= 1 distinct carrier per
      length, or the length-n instances are all functions of n alone — the
      construction is an O2P-object in disguise (the P/poly return; the
      published 2510.15268 obliviousness is the named precedent). Banked as:
      Trap B, with the step where w's fingerprint was lost named.

  TRAP C (the polarity cheat — pre-registered HERE, before any attempt,
  because mechanism (c1) is its most plausible bait): S4 fails — the emitted
  "NO instance" is of a bespoke problem whose spec was weakened until its NO
  side became single-point checkable, and no bridge to the target's
  certification-task problem is stated or survives scrutiny. A run that
  passes S1-S3 but fails only S4 is a Trap C landing, NOT a partial success;
  it is banked as the category error it is (the single-evaluation witness
  mistake, §3c1).

  The census discipline: N independent construction attempts (each a
  different composition route through mechanisms (a), (b-escape), (c2) —
  (d) is a constraint, not a route), each classified A, B, or C with the
  firing step named. A census in which EVERY route lands in a trap is the
  banked negative — the obstruction theorem "half-Levin cannot carry the
  lift (in its inverted-polarity witness-forward form)," with the census as
  its evidence base and a formalizable statement (any such E falls to A or
  B or C), per the record's stated outcome ("a census showing every route
  lands in a trap is a banked negative — the obstruction theorem ...
  formalizable").

OUT OF SCOPE — the obstruction banked without a run: the attempt shows at
the design stage that every composition route available collapses into a
named trap for a structural reason already banked in the record (e.g., the
route's carrier is w-independent by construction, hence Trap B by inspection;
or the route's certificate requires the forall by inspection, hence Trap A).
Banked as: out of scope, obstruction cited, no run spent. The named-open
pieces (Pich–Santhanam witnessing; RSW22's FNP equivalence) are NOT
banked-negative by this — they are banked as gates, and the gates' closing
conditions are the reversal conditions below.

REVERSAL CONDITIONS (what would reopen a banked negative): a checker receipt
for a composition route that passes S1-S4 at toy scale (the record's standard
reverser); OR a field result removing one of the gating anchors (a proof
system breaking every non-uniform generator — which would flip RSW22's
equivalence and make mechanism (b)'s general form viable; or a resolution of
alpha(n,s) extending the certified window past s = 5's n-uniform lift).

NO P VS NP CLAIM. The falsifier tests a construction's checkability
properties at toy scale. Success would stage the toy-to-real bridge work
(record §5.6); it would not itself be a lower bound, and the four Target
premises (§3e) remain separately standing. The filters remain filters.

## 8. VERDICT and RECOMMENDATION

VERDICT (from the figures): the experiment STAGES, at toy scale, under the
falsifier as written. The unbundling found one genuinely new object (the
YES->NO polarity inversion — no named reduction concept covers it; the
falsifier's S4 is what keeps it honest), one category error to fence off
(the single-evaluation witness — now Trap C, pre-registered), and one
constraint that selects the design (Fig 10 :276 — remake, don't carry).

Piece-by-piece: nothing classified in §4 BLOCKS staging. The two named-open
anchors (Pich–Santhanam witnessing; RSW22's FNP equivalence) gate the FIELD-
scale claim, not the toy-scale experiment — the experiment's toy layer runs
entirely inside pieces that are (i) toy-certified (Q7, Campaign B, run 859)
or (i)-testable now (§4 rows 1, 5, 7, 9). Mechanism (b)'s general form does
not gate: the experiment does not need Avoid in FNP; it needs instance-local
verifiability on the w-indexed family, which is exactly what S2 tests and
what no field anchor excludes on structured sub-families.

RECOMMENDATION: STAGE NOW. Order of work at staging:
  1. Registration (before any attempt): declare P, s(n), the carrier f, the
     toy census (the (phi, w) pairs), and the S4 bridge statement. Fixed
     first — the falsifier binds to the registration, not to the attempt.
  2. First attempt: mechanism (c2) composed with (a) — the antichecker cover
     (Q7-tight, s <= 8 certified) fed by w's restriction tree. It is the
     route whose pieces are all toy-certified and whose failure, if it
     comes, lands as Trap A or B with a named step — either is a landing.
  3. Second attempt, only if needed: mechanism (b)'s instance-local escape
     (w-indexed avoidance), S2-tested on the structured sub-family.
  4. Mechanism (d) never runs as an attempt; it is enforced as the design
     constraint on 1-3 (remake, not carry) and checked per attempt at S2/S4.
  5. Census discipline: each attempt's trap classification and firing step
     banked to the record (main session stamps). Three trap-landing routes
     minimum before any "every route lands" claim; the census size is
     declared with the registration.

Cost if wrong (staging when it should not): one session's toy work, fully
reversible, banked as census data either way — the trap taxonomy makes even
failure a landing. Cost if not staged: the rate-limiter named in the record
(§4: "the NP-lift itself") stays unprobed while substrates close around an
untested center. The value-of-information asymmetry (seat move 1) is
one-sided: run it.

REVERSED BY: a registration-passing composition (staging was wrong to
doubt), or a banked census with every route trapped AND the lifted
formalization of the obstruction theorem (staging was right, and the
experiment's residue is now a theorem-shaped object).

Sources:
- [GK25: Witness Encryption and NP-Hardness of Learning (ECCC TR25-070)](https://eccc.weizmann.ac.il/report/2025/070/)
- [GK25 at CCC 2025 (LIPIcs vol 339)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol339-ccc2025/html/LIPIcs.CCC.2025.34/LIPIcs.CCC.2025.34.html)
- [GJK: Non-Levin NP-Hardness of Implicit MCSP and PAC Learning (ECCC TR26-091)](https://eccc.weizmann.ac.il/report/2026/091/download)
- [Gajulapalli–Li–Volkovich: Oblivious Complexity Classes Revisited (arXiv 2510.15268)](https://arxiv.org/abs/2510.15268)
- [Ren–Santhanam–Wang: On the Range Avoidance Problem for Circuits (ECCC TR22-048)](https://eccc.weizmann.ac.il/report/2022/048/download/)
- [Ren–Wang–Zhong: Hardness of Range Avoidance ... from Demi-Bits (ITCS 2026 / ECCC TR25-191)](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.111/LIPIcs.ITCS.2026.111.html)
- [Mazor–Pass: Gap MCSP Is Not (Levin) NP-Complete in Obfustopia (CCC 2024)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2024.36)
- [Santhanam: Meta-Complexity intro survey (CCR 2025)](https://ccr2025.sciencesconf.org/data/pages/Santhanam_CCR_2026.pdf)
- [Pich–Santhanam et al.: Meta-Complexity Open Problems (Simons 2023)](https://brunopc.github.io/files/meta-complexity_open-problems.pdf)
- [Ilango: The Minimum Formula Size Problem is (ETH) Hard (FOCS 2021)](https://ieeexplore.ieee.org/document/9705439) — PDF read via FOCS proceedings copy
- Tether figures: figures_text.txt (Fig 9 :1100-1147; Fig 10 :276, :290-292; Fig 12 :529; Fig 6 :23 — all read this session)
- Record: TETHER_VPVNP_TRANSFER_RECORD.md lines 985-1006, 1210-1242 (read this session); REMAINING_TARGET_WORK.md (read in full)
