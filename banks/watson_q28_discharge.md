# Q28 — THE REAL-SCALE DIFFERENCE STRUCTURE AND THE INDEPENDENCE DISCHARGE

Written 2026-12-08. Subagent pass, the new-room stack's first item, feeding Q23.
The sharpening/analysis pass in the covering lemma's own vocabulary: NO BUILDS
beyond the landed modules; `CoveringLemma.lean` (Run 874b, LANDED) consumed
verbatim; the LeanReceipts oleans cited per quantity, never rebuilt. This file
does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps).

NO P=NP OR P!=NP CLAIM ANYWHERE. Every definition here is a FILTER on the
landed verification structure — the filters remain filters. The verdicts are
about the REAL-SCALE MAPPING'S STATEMENT, not about the truth of any
separation. Circle.

---

## The header

```
DECIDES:     if the negation-shape forces the structures and the independence
             discharges uniformly over all circuits -> Q23's gap (finite-family
             vs all-circuit avoidance) RE-LOCATES from the discharge to the
             packing supply + the budget measure keying (this file's output);
             if instead the independence needs per-instance circuit data ->
             the gap stays in the discharge and the next experiment is a
             different one (does not fire; see §3's two-line proof).
HOURS:       this pass ~2 (read + arithmetic + bank; no builds). The follow-on
             it prices (the packing-supply instrument at the doubled demand)
             is a separate registration, not run here.
PRIOR CASE:  Run 874b (Q22 LANDED: the family-agnostic covering lemma, the
             classification BARRIER-LEGAL constructive-planting); Run 873b
             (Attempt 3: the packing form k = 9 = s+1 EXACTLY, the boundary
             verdict TRAP B at the relocated singleton); Q7 (the antichecker
             IS the cover-number certificate); the registration R.0.2 (the
             declared-measure norm: term-count misprices the singleton cube).
ANALOGUE:    the antichecker lineage (Lipton–Young 1994 -> Krajicek 2017 ->
             OPS 2019/2021) — the cover-number certificate; the LP-dual
             fallback already landed as frac_covering. n/a beyond that: this
             is a definition-and-arithmetic pass, not a design.
LIMIT:       the sharpening's statements are scale-free (definitions + the
             read-count arithmetic); their cost is flat. The per-instance
             packing cost is the EXPERIMENT's burden (§5.1 of
             REMAINING_TARGET_WORK), not this pass's — stated, not paid.
```

---

## QUESTION (in effect terms)

The toy's difference structures separated the carrier from an ENUMERATED family
(39,203 cubes). At scale, the structures must separate the certification task
from EVERY circuit of size ≤ s(n) — and the covering lemma reduces the entire
NO side to one hypothesis: no budgeted certifier is correct on the cover. Three
sub-questions: (a) the exact negation-shape of a difference structure against
the full circuit family; (b) whether s+1 of them dominate all circuits
simultaneously, and whether that domination is CONSTRUCTIBLE by the
input-dependent half-Levin structure or requires the ∀-argument the
construction was invented to avoid; (c) whether the discharge is proof-shaped
or witness-shaped — Door 2 re-derived in the covering lemma's vocabulary.

## DOMAIN CENSUS (order: dependency)

- **Landed-lemma domain** (`CoveringLemma.lean`): actors = Cert/Cover objects,
  k rejecting points, difference structures; currency = the budget count
  (wit.card vs k); anchor = the kernel-checked toy instance (the (0,0) carrier,
  the 9 landed gammas, min-hit 9 TIGHT). GOVERNS: the vocabulary.
- **Target domain** (REMAINING_TARGET_WORK §1, §5.1): actors = the constructor
  E, the verifier, the circuits ≤ s(n); currency = poly cost / size s(n);
  anchor = the named coNP-shaped obstruction (the ∀ over circuits) and the
  pre-registered traps A (the ∀ returns) / B (z oblivious). GOVERNS: the wall.
- **Toy-instrument domain** (Runs 873b, 874b toy instance, Q7/Q25): actors =
  the packing search, the budget instrument; currency = emitted carriers /
  killed cubes; anchor = wf_attempt3_out.json. GOVERNS: the measured boundary.

Order: the lemma's vocabulary consumes the target's wall and the toy's
boundary; the toy's boundary calibrates the target's arithmetic.

## TETHER (primary)

No figure SVGs or FIGURES_TEXT.md are present in this working directory; the
figure map is cited from the seat-skill map only, and every verdict below rests
on the BANKED RECORD (the landed Lean file + the run entries), which is this
corpus's governing layer for technical rulings:

- Fig 13 (Minimum Viable Set — the six, lockstep, unreachable as a verdict) is
  the packing's figure: the min-hit bound k ≤ |wit| IS a minimum-viable-set
  count — the toy's min-hit 9 TIGHT is its landed instance.
- Fig 9 (filters vs witnesses) is the discharge-form figure: sub-question (c)
  asks exactly which currency the discharge is paid in.
- Fig 5 (mint pipeline: gap kinds, guards, the bargain) is the
  constructor/verifier split the constructibility question turns on.
Marked: gap (no verbatim figure lines available locally); the record decides.

## WORLD (secondary, each source read)

- Alon Krymgand, "Introduction to Circuit Complexity" (alon.kr/posts): "there
  must be a path from every variable x_i that f depends on to the output
  vertex ... Since ... the in-degree of each gate is ≤ 2, just connecting all
  input vertices to arbitrary gates will require at least ⌈n/2⌉ gates" →
  predicts: a fan-in-2 circuit of size s depends on at most 2s input variables.
  CORROBORATES the budget-line arithmetic of §3 below.
- Savage, "Models of Computation", Ch. 9 (Theorem 9.3.1 and the measure
  discussion): circuit size = gate count over a fan-in basis; connectivity of
  the essential variables yields linear lower bounds → same arithmetic,
  independently. CORROBORATES.
- Hrubeš–Rao, CCC 2015 / ECCC TR14-020 (read via the abstract + ECCC page):
  the fan-in-2 DAG model as standard → the gate measure is the target's
  measure (SIZE[s(n)] is stated over fan-in-2 families). CORROBORATES the
  keying claim of §3.

---

# §1 THE MAPPING (toy → real-scale, keyed to the landed names)

| CoveringLemma.lean | toy | real scale |
|---|---|---|
| `Cover.z` | the (0,0) carrier `toyZf` | the accepted point z (f(z) = 1, the accept anchor) |
| `Cover.rej j` | the 9 landed gammas | the k rejecting points y_j (f(y_j) = 0) |
| `Cover.diff j` | `toyD j` = `diffZ (rej j)` | the j-th difference structure D_j ⊆ [n] |
| `Cert.wit` | the cube's fixed-position set S | the circuit's essential-variable (read) set wit(C) |
| `Cert.verdict` | `termSat (toyCube S)` | the circuit's evaluation |
| `CorrectOn` | fire on z, refuse all gammas | meet the spec at the k+1 cover points |
| `IndepAll` / `IndepF` | `toyCert_L0` (the cube-class L0) | the independence over ALL circuits ≤ s(n) |
| `no_correct_all` / `no_correct_s` | `toy_instance` | the NO side over the circuit family |
| `plantedCheck` | `toy_plantedCheck` | the k + k² structural checks, family-size-independent |
| budget s = 8 | wit.card ≤ 8 | size(C) ≤ s(n), keyed per measure (§3) |

The correspondence `gamma_diff : diffZ (rej j) = toyD j` is the load-bearing
line: at the toy, the abstract `diff` field was REALIZED as the canonical
difference set `diffZ y = {i : y i ≠ z i}` (CoveringLemma.lean:553, defined for
ANY point against ANY carrier — already at real-scale generality). §2 shows
this realization is not a choice at the full circuit family; it is FORCED.

# §2 (a) THE FORMAL DEFINITION — the negation-shape over the circuit family

**The real-scale cover.** A carrier f : {0,1}^n → {0,1} (poly-time), an
accepted point z with f(z) = 1, k rejecting points y_1..y_k with f(y_j) = 0,
and labels fixed by the spec (accept iff input = z; reject iff f ≠ f(z)).
The cover's data is the k+1 points + their labels — exactly `Cover α β k` with
β = {0,1}^n, α = [n], and the verdict_locality currency (correctness on the
cover reads the certifier ONLY at the k+1 points).

**DEFINITION (real-scale difference structure, the negation-shape).** Let
ℱ_s = {C : size(C) ≤ s(n)} be the full circuit family and wit(C) ⊆ [n] the
circuit's essential-variable set (the positions C's output depends on). The
j-th difference structure of the cover is a position set D_j ⊆ [n] satisfying

  (NEG)  ∀ C ∈ ℱ_s :  ( C(z) = 1 ∧ C(y_j) = 0 )  →  D_j ∩ wit(C) ≠ ∅.

The negation-shape, stated exactly: "circuit C agrees with the instance on the
structure's point" = C's verdict at y_j matches the cover's label (C(y_j) = 0,
the refusal side; the accept side needs no structure — a circuit failing at z
is already incorrect). The DISAGREEMENT is the event C(z) = 1 ∧ C(y_j) = 0 —
C separates itself from the cover at the j-th structure — and the structure's
entire content is that no budgeted circuit can disagree while remaining BLIND
to D_j. This is `IndepAll cv` (CoveringLemma.lean:147) instantiated at the
circuit class, one j at a time — the negation of nothing else: the hypothesis
the covering lemma consumes IS this sentence, per structure.

**THE FORCEDNESS RESULT (the sharpening's first finding).** Against the FULL
circuit family, D_j is determined up to superset, and the minimal choice is
forced:

1. **D_j ⊇ diffZ(y_j) is FORCED.** For each position i, the single-variable
   circuits x_i and ¬x_i are in ℱ_s for every s(n) ≥ 2. If z(i) = 1 ≠ y_j(i)
   then x_i fires on z and refuses y_j; (NEG) then forces i ∈ D_j. If
   z(i) = 0 ≠ y_j(i), ¬x_i does the same. Union: every i ∈ diffZ(y_j) lies in
   D_j. (The toy's cube class is the same forcing with literal-cubes.)
2. **D_j = diffZ(y_j) discharges (NEG) over ALL circuits — uniformly.** If
   wit(C) ∩ diffZ(y_j) = ∅ then wit(C) ⊆ [n] \ diffZ(y_j), where y_j and z
   AGREE bit-for-bit; C's output is a function of the wit(C)-projection alone,
   so C(y_j) = C(z), contradicting C(z) = 1 ≠ 0 = C(y_j). Two lines, NO size
   hypothesis — the discharge holds for every Boolean circuit of every size.
3. **Pairwise disjointness then lives on the diffZ's themselves.** With
   D_j ⊇ diffZ(y_j) and `PairDisj` (D_i ∩ D_j = ∅), the diffZ's are pairwise
   disjoint as a consequence — the packing condition is on the REJECT
   POINTS (find y_1..y_k whose difference sets from z are pairwise disjoint),
   not on independently designed structures.

So the answer to (a): **the real-scale difference structure against the full
circuit family IS the toy's own `diffZ(y_j)`** — the negation-shape determines
it (up to harmless superset, which disjointness then excludes) — and the
real-scale independence discharge is a UNIFORM THEOREM, the toy's L0
(`toyCert_L0`) with `wit` re-keyed from the cube's fixed-position set to the
circuit's read set; for cubes the two coincide, which is why the toy's landed
discharge already has the real form's shape.

# §3 (b) THE DOMINATION — the arithmetic, the constructibility, the ∀-audit

**The exact domination.** The landed engine (`minhit` + `no_correct_all` +
`no_correct_s`): a certifier correct on the cover refuses EVERY y_j, so by
(NEG) it hits ALL k pairwise-disjoint structures — k distinct read positions —
so k ≤ wit(C).card. A budgeted certifier has wit(C).card < k, contradiction.
Equivalently, in event language: every budgeted circuit MISSES ≥ 1 structure,
and missing D_j while firing on z forces C(y_j) = C(z) = 1 — the circuit
ACCEPTS a labeled reject, the failure localized at one point
(`verdict_locality`'s currency). THE PROMPT'S "HITS TWO OF THE s+1" PHRASING
IS UNDER-DETERMINED and is re-keyed here to the exact arithmetic: the landed
hypothesis is the hit-ALL-k demand (miss ≥ 1), and the "two" reading (fail ≥ 2
label checks) is NOT forced by the packing — a budgeted circuit is caught at
exactly one guaranteed point. Any future claim of domination stated in "two"
units must be re-keyed to minhit's count or it is vacuous. (Refuter
pre-registered.)

**The budget line is MEASURE-RELATIVE (the sharpening's second finding).** The
covering lemma's contradiction needs wit(C).card < k for every budgeted C, and
the transfer from the gate measure to the read count is where the arithmetic
lives:

- **Literal/read measure (the toy's declared keying, R.0.2):** a t-term DNF
  with L total literals reads ≤ L positions and has gate-size ≤ L; cubes read
  exactly their fixed-position count. Budget size ≤ s(n) ⇒ wit.card ≤ s(n) <
  s(n)+1 = k. **k = s+1 suffices.** This is the toy's regime: k = 9 = s+1 at
  s = 8, min-hit 9 TIGHT both directions (`toy_minhit_tight`).
- **Gate measure, fan-in 2 (the target's keying — SIZE[s(n)] is stated over
  fan-in-2 families):** each essential variable needs an input-to-output
  connection; each gate absorbs ≤ 2 variables' connections; so
  wit(C).card ≤ 2·size(C) (corroborated: the ⌈n/2⌉-gate connectivity
  argument). Budget size ≤ s(n) ⇒ wit.card ≤ 2s(n), and the budget line
  wit.card < k needs **k ≥ 2s(n)+1**. **The packing demand DOUBLES.** The
  toy's k = s+1 tightness is a property of the cube/DNF measure, NOT of the
  lemma: `minhit` is measure-blind; the measure enters only through the
  budget predicate (`plantedCheck`'s budget argument, `hbud` in
  `classification_main`).
- **Unbounded fan-in misprices the gate measure entirely:** the singleton cube
  (n literals) is ONE unbounded-fan-in gate — gate-size ~1, reads n positions.
  This is exactly the mispricing the registration's declared-measure norm was
  invented for (R.0.2: "term-count misprices the singleton cube at 1"). Under
  the gate measure at unbounded fan-in, NO finite k discharges the budget
  line; the read/literal measure is the honest keying for the spec's
  certifier class, and the gate-measure route must carry the 2s+1 arithmetic
  explicitly.

**Is the domination constructible by the half-Levin structure, or does it need
the ∀-argument?** Split the question the covering lemma's way:

1. **The per-instance NO-side verification needs NO ∀ over circuits.** The
   verifier (`plantedCheck` + the k+1 label evaluations) costs k + k²
   position tests + k+1 carrier evaluations — INDEPENDENT of the number of
   circuits; it never sees a circuit. The ∀ is paid ONCE, at the lemma layer,
   in two landed theorems: the independence (§2's two-line uniform discharge)
   and the budget line (the read-count arithmetic above). This is the
   registration's own design realized: P "invokes [the mass lemma] as a
   theorem, never re-expands" (R.0.1); `classification_main`'s fourth
   consumption form (∀ c, c.wit.card < k → ¬ CorrectOn c cv) is FAMILY-FREE.
2. **The structures are the OUTPUT's verifiable shadow, not the construction's
   input and not a separately embedded certificate.** The constructor emits
   the k+1 POINTS (z, y_1..y_k) with labels anchored via w (the remake,
   R.0.1/R.3); the verifier DERIVES diffZ(y_j) from the emitted points in
   O(kn) and CHECKS nonemptiness + pairwise disjointness. Nothing is
   embedded: the diff field of `Cover` is a function of z and rej at the
   canonical keying — exactly Attempt 3's form (the gamma family emitted, the
   diff sets read off; Run 873b). The certificate-embedded-not-produced
   reading would apply only if the structures were underivable from the
   output — they are not.
3. **The construction's search is witness-shaped, not ∀-shaped — but its
   SUPPLY is the binding constraint.** Finding the rejects is an existential
   search over candidate points (flips landing f = 0, with pairwise-disjoint
   diff sets); no quantifier over circuits enters it. The honest wall: the
   toy's OWN boundary already showed the supply binding at the SMALLER count
   — Run 873b's verdict TRAP B at the newly named step (the bound dual-keying
   K2 fired: length 15 emitted exactly 1 carrier; the stability singleton
   RELOCATED 14→15 by the lift). At real scale the demand doubles at the
   gate measure (2s+1) — the supply line sharpens, it does not soften.
4. **What is NOT claimed:** that the packing search succeeds at real scale,
   input-dependently, in poly time. That is REMAINING_TARGET_WORK §5.1's
   named obstacle (witness extraction for the NO side is exactly what
   half-Levin withholds), unchanged — but its TARGET is now numeric
   (k = 2s+1 structures at the gate measure; k = s+1 at the declared literal
   measure) and its failure mode is censusable trap-by-trap per the
   pre-registered falsifier (TRAP A: the ∀ returns — i.e., the construction
   can only certify the packing by quantifying circuits; TRAP B: z
   oblivious).

**The sub-linearity audit (Q22b's classification, carried to real scale).**
The domination's USE reads: k nonemptiness checks + k² disjointness tests
(`plantedCheck`), k+1 per-point label evaluations (`verdict_locality`), and
the two landed theorems. NO truth-table reads, NO enumeration over circuits,
NO per-circuit work — the BARRIER-BOUND route is taken by none; the
classification's verdict BARRIER-LEGAL / CONSTRUCTIVE-PLANTING carries to the
circuit family PROVIDED the budget predicate is keyed to a measure under
which wit.card < k is a theorem (the declared-measure norm). The barrier-
legal/bound line is exactly where the measure keying becomes load-bearing.

# §4 (c) THE DISCHARGE FORM — Door 2 re-derived

**The discharge SPLITS across the two layers, one leaf each:**

- **PROOF-SHAPED (the independence + the budget line).** The per-structure
  separating content — that no budgeted circuit disagrees at (z, y_j) while
  blind to D_j — is a ∀-THEOREM over all circuits, discharged uniformly in
  the instance (§2's two lines), landed once and family-agnostic
  (`no_correct_all`, `classification_main`). There is no per-instance
  certificate to hand the verifier about the circuits: the verifier never
  sees one. This leaf is CLOSED at the lemma layer.
- **WITNESS-SHAPED (the packed cover).** The per-instance NO-side certificate
  is the packed cover itself — the antichecker-analog verbatim (Q7: the
  antichecker IS the cover-number certificate; here the cover-number
  certificate is the k pairwise-disjoint difference structures, k exceeding
  the measure-keyed budget). Its verification is `plantedCheck` + the label
  evaluations — poly, ∀-free. Its CONSTRUCTION is the packing search —
  the witness-forward route's attempt-3 form — and it is the open leaf.

**Door 2's re-derivation:** the door's question ("is the discharge a theorem
over all circuits, or a compact certificate?") does not have a single answer
in the covering lemma's vocabulary — the door has TWO leaves and the lemma
splits them: the ∀-leaf is the lemma (made once, landed), the certificate-leaf
is the antichecker (made per instance, searched). The wall is not at the door;
it is at the certificate-leaf's SUPPLY LINE.

# §5 THE ONE-SENTENCE FORMAL STATEMENT (the deliverable)

**THE DISCHARGE, FORMAL, ONE SENTENCE:** For any poly-time carrier f, any
accepted point z with f(z) = 1, and any k rejecting points y_1..y_k with
f(y_j) = 0 whose difference sets diffZ(y_j) = {i : y_j(i) ≠ z(i)} are pairwise
disjoint, no circuit C is correct on the cover whenever its essential-read
count is < k — the independence holding over ALL circuits by the uniform
two-line theorem (opposite verdicts at z and y_j force a read on diffZ(y_j),
which forces D_j = diffZ(y_j) against the full family), the read count
bounding the budget by the declared measure (≤ s(n) literals ⇒ < s(n)+1
structures suffice at the literal measure; ≤ 2s(n) reads at the fan-in-2 gate
measure ⇒ k ≥ 2s(n)+1 required) — so the entire NO side of the certification
task reduces to emitting such a packed cover input-dependently, and **THE
WALL'S NEW ADDRESS is the packing-supply line under the measure keying: the
constructor must emit 2s(n)+1 pairwise-disjoint difference structures from
(phi, w) at the gate measure (s(n)+1 at the declared literal measure) — a
count the toy's own packing search already found binding at the smaller
value (Run 873b: TRAP B at the relocated singleton, k = s+1) — while the
independence discharge itself is CLOSED (landed, uniform, ∀-free per
instance) and the verification stays BARRIER-LEGAL at k + k² + (k+1) cost.**

This re-locates Q23's gap: finite-family avoidance and all-circuit avoidance
are the SAME theorem (`no_correct_all` is family-free); the gap between the
toy's landed case and the real target is not in avoidance at all — it is in
the SUPPLY of packed structures at the target's measure.

---

## The refuters (pre-registered, per the corpus norm)

1. **The "hits two" refuter.** Any subsequent claim that the domination is
   "every circuit hits ≥ 2 structures" must be re-keyed to the landed
   arithmetic (hit-ALL-k / miss-≥-1; the guaranteed catch is ONE point,
   `verdict_locality`'s currency) or it is vacuous. Fired here first, on the
   prompt's own phrasing.
2. **The measure refuter.** Any claim "s+1 structures kill all size-s
   circuits" must name the budget measure; at the fan-in-2 gate measure it is
   FALSE (2s+1 needed — the connectivity arithmetic, corroborated above); at
   unbounded fan-in under the gate measure NO finite k works (the singleton
   gate reads n positions). Only the literal/read keying carries s+1.
3. **The constructibility refuter.** Any claim that the packed cover is
   "constructible" must state the form: the emitted points + the verifier-
   derived diffZ (attempt-3's form), with the packing search's cost and
   trap classification (A/B) reported per the §5.1 falsifier; a claim of
   constructibility that re-expands a ∀ over circuits per instance is TRAP A
   and dies; one that fixes z obliviously is TRAP B and dies.
4. **The forcedness refuter.** Any claimed difference structure other than a
   superset of diffZ(y_j) fails (NEG) against the single-variable circuits
   (for every s(n) ≥ 2); any claim of designed structures at the full
   circuit family is dead on arrival — the structures are read off the
   rejects, not designed.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on the
landed verification structure; the filters remain filters. The sharpening
states the real-scale mapping's form and arithmetic; it does not construct the
packed cover at any real scale, does not discharge REMAINING_TARGET_WORK
§5.1's obstacle, and does not stamp the record. The prior case for the
discharge's closed leaf is Run 874b (landed, zero sorry); the open leaf's
prior case is Run 873b (the toy packing landed; the boundary verdict banked).
Circle.
