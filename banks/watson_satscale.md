# WATSON — THE VERIFICATION-SCALING SUB-PROJECT, SCOPED
# (C4's SAT route: the certifier-cube search as SAT, the solver interface and its
# DRAT receipt, the discipline boundary, the RLA demonstration tier, and the
# horizon the representation change buys)

Scoping pass, Dec 8, 2026. Subagent execution of C4's named unqueued sub-project
(the fourth WATSON pass's industrial-SAT-solving import, watson_unbundled_gaps.md
C4). Document pass over banked machinery ONLY: zero enumeration, zero solver
runs, zero Lean builds (the crash guard; the scope is the DESIGN, not the
execution). This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main
session stamps). NO P=NP OR P!=NP CLAIM ANYWHERE — the scoping is about the
VERIFICATION MACHINERY; the filters remain filters; the kernel is the arbiter.
The sub-project is QUEUED behind the certification cascade — the staged plan
(§6) is named and priced, NOT fired.

---

## THE FIVE-LINE HEADER

```
DECIDES:     THE SAT ROUTE IS SCOPED AND IT IS SMALLER THAN C4'S RHETORIC AND
             LARGER THAN ITS PROCEDURAL STEP — BOTH STATED EXACTLY. (1) THE
             ENCODING: the certifier-cube search ("∃ cube S, |S| ≤ b, with the
             carrier's certificate NOT killing S") is a CNF whose size is
             POLY(n, k, b): n membership variables, k hit clauses (the kill
             predicate's disjunction form), O(n·b) clauses for the cardinality
             counter — ~10²-10³ variables and ~10³-10⁴ clauses at n = 30-40,
             against the brute family's 2^(n·H(b/n)) enumeration at large
             budgets and the 2^n census that bites at 31-32 (Run 929's measured
             memory curve). (2) THE HONEST CENTER: at the BANKED certificate
             family (disjoint masks) the UNSAT already has a closed-form
             refutation the KERNEL carries — CoveringLemma is family-agnostic
             and window-invariant, so per-window kernel cost is O(k² + k·n)
             decide cases + omega, polynomial, no 2^n, NO SOLVER NEEDED. The
             SAT route's real value: the MECHANICAL THIRD INSTRUMENT for
             certificate families WITHOUT a closed form (value-carrying cubes,
             the gate instrument's DNF-shaped certifiers, future variants) plus
             the independent cross-check the record's DP==DFS==split discipline
             wants. (3) THE RECEIPT FORM: DIMACS CNF + solver UNSAT claim +
             DRAT/LRAT proof log + checker ACCEPT + the certificate's own data;
             the solver is TRUSTED SOFTWARE, the proof log under a checker is
             the CHECKABLE part, and THE RECEIPT'S GRADE = THE CHECKER'S GRADE:
             DRAT-trim (an unverified C tool) = demonstration-grade; the field's
             verified checkers (cake_lpr, GRAT, VeriPB — SAT Competition
             2024/2025 field data) = machine-verified OUTSIDE the Lean kernel =
             STILL demonstration-column under Q51's R-K test; kernel promotion
             = a named obligation (a Lean-side checker port), NOT staged here.
             (4) THE BOUNDARY: RLA-style statistical certificates bank
             DEMONSTRATION-ONLY, never the kernel column (the record's
             witnesses-not-filters discipline; C6's rule carries — the RLA
             fallback fires only if the exact check is priced out, which it is
             not at the banked tier). (5) THE HORIZON: the killing-evidence
             VERIFICATION edge relocates from n = 27 (Run 929's (27,27) — the
             2^n census's bite) to the verification horizon at these shapes,
             the named estimate n = 40+ — BASIS STATED (§4), an estimate with
             named basis, not a guarantee; the attainer-DISCOVERY half of the
             edge STAYS AT 27 in this scoping (the census is untouched) — the
             constructor's horizon = the verification horizon ALONG THE LIFT
             LANE only. The same representation-change move Run 926 just proved
             (decide → theorem), here as brute → solver/lemma.
HOURS:       ~2 h document pass (the context read: watson_unbundled_gaps.md
             C4, watson_pose2_edge.md Run 929, watson_dualform.md Run 926,
             watson_q71_scaled.md + watson_q71b_ladder.md the killing receipts,
             watson_q51_twocolumn.md the two columns, the staged Lean instances
             Temp\opencode\q71_stage\Q71ScaledN20.lean; one web grounding pass
             over the SAT Competition 2024/2025 field data; no builds, no
             solver runs, no compute beyond reading).
PRIOR CASE:  Run 929/Q-Pose2 (the method's true edge, the exact pair
             (layer-A edge, k-closure edge) = (27, 27), the biting resource
             MEMORY — the ftab list 8·2^n bytes plus the tier storage cross the
             declared envelope at n ~ 31 (39.4 GB AT the line), over at 32
             (98.9 GB); time joins one width later; the DEMONSTRATED limit
             (24, 8) banked Run 917, the METHOD'S limit (27, 8) measured);
             Run 926/watson_dualform.md (THE REPRESENTATION-CHANGE PRECEDENT:
             the tau-forms' decide → theorem flip — ~1.3×10³ cheap decides,
             receipt statements byte-identical, zero kernel decides in the
             dual form — the flip is receipt-preserving; this scoping is the
             same move at the verification edge: brute → solver/lemma);
             Runs 912/917 + 882/877 (the killing receipt shape: min_hit ≥ s+1,
             brute None over the FULL enumerated cube family, 0
             gate-certifying cubes within 8 gates — banked at
             263,950/401,930/600,370/880,970/1,271,626 cubes, n = 20-24);
             Run 880 (the encoding layer — bitFun/bitSet/maskOf with the
             faithfulness lemma, the transcription discipline this scoping's
             Stage 0 inherits); Q51 (the two-column discipline: R-K kernel
             receipts = a Lean theorem/olean landing at the certified axiom
             norm [propext, Classical.choice, Quot.sound] or leaner, zero
             sorryAx, axiom-audited — everything else is PRICED);
             Run 922 (the falsifier registration: the four-column table, the
             re-opener duality); C6/watson_unbundled_gaps.md (the exact-sweep
             rule: the RLA mathematics is the fallback ONLY if the exact sweep
             is priced out of reach — it is not, so the RLA route is
             demonstration-tier BY DESIGN, not necessity).
ANALOGUE:    the receipt form is the SAT field's NATIVE CURRENCY, quoted as
             field data (the 2025 competition rules, verbatim content): "all
             unsat results must have proof logs and be checkable", "an instance
             is considered not solved if proof checking fails or times out",
             the checker timeout budgeted at 45000 s against the solver's 5000
             s; the verified-checker menu named by the organizers (cake_lpr for
             LRAT/LPR, GRAT the Isabelle-verified checker, VeriPB/CakePB for
             pseudo-boolean); kissat took 1st in ALL THREE main-track
             categories 2024, CaDiCaL took 1st UNSAT main track 2025; the
             organizers' own observation: "proof logging & checking matured
             over the last decade; checking time is roughly similar to solving
             time; LRAT checking is much faster". THE MIRROR IS EXACT: the
             competition separates the TRUSTED SOLVER from the CHECKED PROOF —
             the record's two-column discipline, landed in another field
             fifteen years before Q51 wrote it. The competition even runs an
             Isabelle-VERIFIED solver (IsaSAT) in the main track — the
             fully-verified end of the same spectrum the kernel column occupies.
LIMIT:       scoping only — the staged plan is NAMED AND PRICED, NOT FIRED
             (queued behind the certification cascade); no solver binary was
             downloaded or executed this pass; no Lean build (the crash guard);
             the pigeonhole-core hardness risk is STATED as the encoding's
             named risk (§1.5) with the banked mask shape as the measured
             mitigation, not assumed away; the horizon estimate carries its
             basis and its failure mode (§4, the registered falsifier F4); the
             census edge (attainer DISCOVERY at n > 27) is OUT OF SCOPE and
             stays at Run 929's measured 27 — the SAT route moves the
             KILLING-EVIDENCE VERIFICATION, not the census; the kernel-column
             promotion of SAT receipts is a named obligation, not a staged
             build; NO P=NP OR P!=NP CLAIM — the solvers and the lemma are
             both instruments on a CONSTANT s = 8 toy tier, the demand side
             stays Run 884's keying + Run 886/901's accelerating-under-
             projection classification, the filters remain filters.
```

---

## §0 THE ANCHORS (the banked receipts consumed verbatim)

**The killing receipt shape** (Run 882/877, banked at the scaled cells by
Run 912/917; `watson_q71_scaled.md` §5, `watson_q71b_ladder.md` §5, verbatim
content):

| carrier | n | k masks | min_hit | brute | gates: min (wit) / within 8 |
|---|---|---|---|---|---|
| `11010011101011100010` | 20 | 17 | 9 | None / 263,950 | 23 (17) / **0** |
| `110111111001001100010` | 21 | 19 | 9 | None / 401,930 | 26 (19) / **0** |
| `1011110111111000110000` | 22 | 18 | 9 | None / 600,370 | 26 (18) / **0** |
| `1101011101101111100010` | 22 | 19 | 9 | None / 600,370 | 25 (19) / **0** |
| `1101111110010011000100` | 22 | 19 | 9 | None / 600,370 | 26 (19) / **0** |
| `10111011101110011100010` | 23 | 19-20 | 9 | None / 880,970 | 27-28 (19-20) / **0** |
| `101110111011100111000100` | 24 | 20 | 9 | None / 1,271,626 | 28 (20) / **0** |
| `110101110111100111000010` | 24 | 21 | 9 | None / 1,271,626 | 29 (21) / **0** |

min_hit = 9 ≥ s+1 at every candidate; **brute None over the FULL enumerated
cube family** (the counts are sum C(n,k), k ≤ 8 — the carrier-independent
family sizes of the Run 882 gate instrument's budget-b = s = 8 family); the
gate instrument 0 gate-certifying cubes within 8 gates. **brute None IS
literally a UNSAT verdict** — the family was enumerated and no member
certifies. C4's import: hand the same question to a solver instead of an
enumerator.

**The certificate's structure** (the staged Lean instance
`Temp\opencode\q71_stage\Q71ScaledN20.lean`, verbatim content): the window
carries `instCover : Cover (Fin 20) (Fin 20 → Bool) 17` — the carrier `zf`
(the accept anchor, `carrier_label`), k = 17 rejecting points `gammas`
(each `satOfBits (gammas j) = false`, kernel-checked), and k = 17 packing
masks `masks : Fin 17 → Finset (Fin 20)` with three kernel-checked structural
facts: `masks_nonempty`, `masks_disjoint` (pairwise), `masks_diff` (the j-th
rejecting point differs from the carrier EXACTLY on the j-th mask). The
mask shape is MEASURED singleton-dominated: at n = 20, 15 singleton masks +
2 two-position masks (`{9,10}`, `{0,1}`).

**The covering claim already in Lean** (the same instance, verbatim content):
`inst_no_member (S : Finset (Fin 20)) (hS : S.card ≤ 16) : ¬ CorrectOn (pcert
zf S) instCover` — discharged by the window-invariant `no_cube_correct` from
the family-agnostic `CoveringLemma` (budget 16 = k − 1), plus
`inst_family` (the SAME instance quantified over ANY finite family of
budget cubes) and `inst_minhit_tight` (a 17-element witness meets all 17
masks — both directions). The kernel route's per-window inputs are exactly:
masks_diff, masks_disjoint, masks_nonempty, and the arithmetic k > budget
(one `omega`).

**The edge being relocated** (Run 929, verbatim content): the method's true
edge (27, 27); the biting resource MEMORY (the ftab list + the tier storage);
the priced bite at n ~ 31-32; the DEMONSTRATED limit (24, 8) banked Run 917;
the corpus-reach projection k(31) ~ 27.8, k(32) ~ 28.8 (fit adjudication
only).

**The precedent** (Run 926, `watson_dualform.md`, verbatim content): the
τ-forms' decide → theorem flip — the theorem route's ~1.3×10³ cheap decides
against the decide route's measured panic at `-M 32768`, receipt statements
byte-identical. The move this scoping imports: **the verification scales by
representation change**, there decide → theorem, here brute → SAT/lemma.

---

## §1 THE ENCODING DESIGN

### §1.1 The question stated exactly

The certifier-cube search, in the record's own typed form:

> Does there exist a cube (a witness set S ⊆ [n], |S| ≤ b) with
> `CorrectOn (pcert zf S) instCover`?

The certificate kills the cube iff S **misses** at least one difference
structure D_j (masks j ∩ S = ∅). So the cube survives iff it hits ALL k
masks:

- cube exists ∧ not-killed ⟺ S hits every D_j ∧ |S| ≤ b.

**The UNSAT target, stated exactly:**

```
F(b)  =  ( ∧_{j<k}  ∨_{i ∈ D_j} x_i )  ∧  ( Σ_{i<n} x_i ≤ b )

F(b) UNSAT  ⟺  the certificate kills every budget-b cube.
```

The killing receipt's "brute None" column is F(8) UNSAT established by
enumeration; the SAT route establishes F(b) UNSAT by a solver's proof log;
the covering lemma establishes F(k−1) UNSAT by closed-form arithmetic. Same
question, three instruments, three cost classes.

### §1.2 The CNF form

- **Variables.** `x_i` for i ∈ [n]: "position i is in S". The banked cube
  semantics (`pcert zf S`) is value-free membership — no value variables at
  the banked tier. The value-carrying generalization (the cube as a partial
  ASSIGNMENT: x_i plus v_i, the value the cube fixes at i) is the extension
  scoped in §1.4, not the banked baseline.
- **The kill predicate as clauses.** "Cube killed" = ∃ j : D_j ∩ S = ∅.
  Negated into the not-killed conjunct: one **hit clause per structure**,
  `(∨_{i ∈ D_j} x_i)` — k clauses, each of length |D_j|. The masks'
  nonemptiness (the certificate's own `plantedCheck` datum) guarantees every
  clause is non-tautological.
- **The budget as a cardinality constraint.** `Σ x_i ≤ b`. Encoder options,
  in the order to be tried: (i) the **sequential counter** (auxiliary
  s_{i,t} = "after reading i, t positions selected"): O(n·b) clauses and
  variables, arc-consistent, propagation-friendly at the small b the banked
  instruments use; (ii) the **sorting-network / totalizer** encoding, O(n·b)
  clauses, when b grows toward k−1 and the counter's arithmetic gets heavy;
  (iii) a **pseudo-Boolean** front end with a VeriPB proof log (the
  competition's verified PB checkers) when the budget constraint's proof
  content matters more than CNF purity.
- **The Tseitin generalization (the design's actual point).** The encoder
  consumes the kill predicate per structure as a BLACK BOX predicate P_j(S)
  (the banked P_j is "misses D_j"; the gate instrument's P_j is the DNF/
  gate-shaped predicate of Run 875b's budget; a value-carrying P_j reads
  v_i against the j-th rejecting point). Any P_j Tseitin-outs to clauses of
  size proportional to its description; the UNSAT target keeps the same
  shape: (∧_j ¬P_j(S)) ∧ (budget). THIS is the form no closed-form lemma
  currently covers — the SAT route's reason to exist.

### §1.3 The size analysis (measured against the banked numbers)

The certificate supplies k masks; the scaled-curve refit (Run 929's 22-point
fit, k ≈ 0.9503n − 1.63) prices k at the target widths; the mask mass is
measured singleton-dominated (15/17 singletons at n = 20, 18/20 at n = 24):

| n | k (fit) | encoding vars (b = k−1, counter) | encoding clauses | brute family sum C(n,k), k ≤ b | the census (ftab) |
|---|---|---|---|---|---|
| 20 | 17 | ~40 | ~700 | 2^(20·H(0.85)) ≈ 2^18.8* | 0.12 GB |
| 24 | 20 | ~48 | ~980 | ≈ 2^21.6* | 0.50 GB |
| 27 | 24 | ~56 | ~1250 | ≈ 2^24.3* | **1.00 GB (measured)** |
| 32 | 29 | ~66 | ~1600 | ≈ 2^29.5* | 98.9 GB (priced) |
| 40 | 36 | ~80 | ~2100 | ≈ 2^37.9* | out of the declared envelope |

*the large-budget brute family is the FULL binomial tail — the 2^n-class
enumeration; the banked brute instrument only ever enumerated the b = 8
sub-family (263,950 … 1,271,626 cubes, poly growth ~n^8).*

Three readings, all carried:

1. **Against the brute family AT THE BANKED BUDGET (b = 8):** the brute
   family is poly (~n^8) and was fully enumerated — the SAT route is not
   needed there and the banked receipts stand. C4's "600,370 cubes" is the
   b = 8 family; the SAT encoding of F(8) is ~10³ clauses.
2. **Against the LARGE-BUDGET target (b = k−1 ≈ 0.95n):** the corresponding
   enumeration is 2^n-class — exactly where a closed form (the covering
   lemma) or a solver must carry the UNSAT. At the banked carriers the
   LEMMA carries it (already in Lean, polynomial per-window cost); the
   solver is the mechanical counterpart when no lemma exists.
3. **Against the census (the actual 27-edge):** the ftab's 8·2^n bytes and
   the tier storage cross the memory envelope at n ~ 31-32 (Run 929,
   measured then priced). The encoding's ~2·10³ clauses at n = 40 is FOUR
   TO SIX ORDERS below the competition's routine main-track scale (field
   data, §2): instance SIZE is nowhere near the binding constraint.

### §1.4 The value-carrying extension (the semantics the SAT route adds)

The cube as a partial assignment (positions AND values): variables x_i, v_i
with v_i meaningful only when x_i. The kill predicate per structure becomes
"the cube's forced values contradict the j-th rejecting point on some fixed
position", encoded as (∃ i ∈ D_j : x_i ∧ v_i ≠ γ_j(i)) — per i a clause over
(x_i, v_i), or one fresh selector literal per (j, i) pair for the clean
Tseitin. Budget unchanged. This semantics has NO closed-form lemma banked
(the covering lemma's argument is mask-intersection-shaped); it is the
extension lane the gate instrument's certifiers and future variants ride.
Scoped, not fired.

### §1.5 The hardness risk, named and quantified where measurable

The UNSAT core of F(b) under disjoint masks is **pigeonhole-shaped**
(k disjoint nonempty structures must each contribute ≥ 1 element; Σ ≥ k > b).
Pigeonhole formulas are the field's classic exponentially-hard family for
resolution-based solving — this is a real risk, stated, not assumed away.
The measured mitigation: the banked masks are SINGLETON-DOMINATED
(88% singletons at n = 20, 90% at n = 24), and each singleton mask's hit
clause is a UNIT — unit propagation forces ~0.9k positions immediately,
after which the residual is a handful of small disjoint structures: the
banked-tier instances are propagation-trivial, expected seconds. The risk
grows with non-singleton mask mass; the knobs, in order: CaDiCaL 2025's
ported inprocessing (bounded variable addition, clausal congruence — field
data), symmetry-aware cardinality encodings, and the standing fallback —
the lemma route, which needs no solver at all wherever a closed form exists.

---

## §2 THE SOLVER INTERFACE

### §2.1 The off-the-shelf solvers (field data, not guarantees)

Quoted from the SAT Competition 2024/2025 materials (fetched this pass):

- **kissat-sc2024**: 1st main track, 1st SAT, 1st UNSAT, 1st ALL (2024).
- **CaDiCaL-SC2025**: 1st UNSAT main track 2025; supports incremental
  solving and emits **LRAT** proofs with antecedents; its code base grew
  46 → 64 KLOC porting Kissat's inprocessing (congruence closure, BVA,
  sweeping); the authors' measured note: "the combined time of proof
  production and checking for CaDiCaL is much smaller than for Kissat".
- **Kissat** emits compact but slower-to-check DRUP/DRAT proofs; trim
  DRAT → LRAT with DRAT-trim when the checker chain wants LRAT.
- **The competition's certification rule (2025, verbatim content)**: "all
  unsat results must have proof logs and be checkable"; "an instance is
  considered not solved if proof checking fails or times out"; checker
  budget 45000 s against the solver's 5000 s; the verified-checker menu:
  **cake_lpr** (verified LRAT/LPR checking, CakeML), **GRAT** (a formally
  verified (UN)SAT proof checker, Isabelle), **VeriPB/CakePB** (verified
  pseudo-boolean proofs). 2024's own incident data: "No wrong certificates
  → found no buggy solvers; some could not be checked in time."
- **Reproducibility pin**: the SAT Heritage project publishes the exact
  competition binaries as pinned Docker images (kissat-sc2024,
  cadical-sc2025, verified rebuilt 2026-09-16) — the receipt can name the
  pinned binary, the record's frozen-registration shape applied to
  trusted software.

### §2.2 The receipt form (five components, checkable end-to-end)

1. **The DIMACS CNF** (the encoding of §1.2 at the named carrier, budget b).
2. **The solver's UNSAT claim** (the exit-20 result line, the pinned binary).
3. **The proof log** — DRAT as emitted, trimmed to **LRAT** (the field's
   checked-fast standard; "LRAT checking is much faster", the organizers'
   observation).
4. **The checker's ACCEPT** — DRAT-trim/LRAT-check as the demonstration-tier
   baseline; cake_lpr or GRAT as the verified-checker upgrade.
5. **The certificate's own data** — the masks, the gammas, the disjointness,
   and the min-hit witness (the `inst_minhit_tight` shape): the record's own
   currency, so the receipt sits IN the banked instance rather than beside it.

The receipt's two halves mirror the record's existing discipline: the
solver half is the NEW checkable instrument; the certificate-data half is
the SAME data the Lean instances already carry (`masks_disjoint`,
`masks_diff`, `masks_nonempty`) — one source, two consumers.

### §2.3 The grade statement (the receipt's grade = the checker's grade)

Stated exactly, per Q51's assignment rule:

- The **solver is trusted software**: its internal correctness is no one's
  claim here; the receipt never asserts "the solver is correct".
- The **checkable part is the proof log under a checker**. The receipt's
  grade is the checker's grade:
  - DRAT-trim (an unverified C tool): the check is reproducible but the
    checker itself is trusted — **demonstration-grade**.
  - cake_lpr / GRAT (machine-verified checkers): the check runs under a
    verified kernel — machine-verified, but NOT the Lean kernel — **still
    demonstration-column** by the R-K test (a Lean theorem/olean landing at
    [propext, Classical.choice, Quot.sound] is the kernel-paid test; a
    CakeML or Isabelle kernel is a different kernel).
  - **Kernel promotion** = the proof check itself lands in Lean: a Lean-side
    LRAT checker (the port of the verified-checker literature; the
    Isabelle→Lean porting lane the record's unbundled gap 3a already names).
    A NAMED OBLIGATION in this scoping, not a staged build. The alternative
    kernel route needs no promotion at all: where a closed form exists (the
    banked disjoint-mask family), the covering lemma already lands the SAME
    claim as an R-K receipt with zero solver involvement.

---

## §3 THE DISCIPLINE BOUNDARY (the two columns)

**The kernel column accepts exactly two things from this sub-project:**

1. **The lemma route** (already banked for the disjoint-mask family): the
   per-window Lean instance consuming the family-agnostic `CoveringLemma` —
   an R-K receipt at the certified axiom norm. The Run 926 lesson applies
   verbatim: consume the LEMMA, decide only the numeric bindings
   (masks_diff/masks_disjoint's ~k·n + k² cases, one `omega`), never a
   whole-space decide. Per-window cost O(k² + k·n) — polynomial, no 2^n,
   feasible well past n = 40 by the same arithmetic.
2. **A SAT receipt promoted through a Lean-side checker** (§2.3's third
   bullet) — named, not staged.

**The demonstration column receives:**

- The SAT receipts as-fired (§2.2's five components; the grade stated per
  receipt, never upgraded in prose).
- The value-carrying extension's runs (§1.4) — new semantics, no closed
  form, solver-carried: demonstration column until a lemma exists.
- **The RLA route, entirely.** The second field of C4: the sublinear
  statistical certificate — treat the cube family as the audited
  population, sample cubes, let the audit mathematics (the risk-limit
  arithmetic; the RLA field's own stopping rules) decide the sample size
  for a stated risk α. The boundary is absolute and inherited from the
  record's discipline: **a statistical certificate NEVER enters the kernel
  column** — the kernel is the arbiter and the record banks witnesses, not
  filters. And C6's rule carries with full force: the RLA route is the
  fallback ONLY if the exact check is priced out — at the banked tier it is
  NOT (the exact instruments ran in minutes), so the RLA route is scoped
  for the DEMONSTRATION tier's scale claims (n = 40+ demonstrations with a
  stated α), by design rather than necessity.

**The transcription-faithfulness obligation (Stage 0's content, Run 880's
shape):** before any solver receipt is consumed, the encoding's soundness —
"CNF satisfiable at budget b ⟺ ∃ budget-b cube CorrectOn on the cover" —
must be stated and Lean-checked as a lemma (the bitFun/bitSet/maskOf
faithfulness family; two-line proofs at the banked semantics). Without it,
a solver receipt verifies the ENCODING, not the claim — the T2-Q3
transcription refuter's exact shape, pre-registered and honored.

---

## §4 THE HORIZON STATED (the estimate, its basis, its failure mode)

**The relocation:** the killing-evidence VERIFICATION edge moves from
n = 27 to **n = 40+ (the named estimate)**.

**The basis, each item named:**

1. **Encoding size (measured arithmetic, §1.3):** poly(n, k, b) — ~10³-10⁴
   clauses, ~10²-10³ variables at n = 30-40, versus the census's 2^n-class
   memory that bites at 31-32 (Run 929's measured curve: 1.00 GB at 27
   exact; 39.4 GB at 31, 98.9 GB at 32 priced). The competition's main
   track solves 400-benchmark fields at 5000 s each with mandatory proof
   logging (field data) — the encoding is four-plus orders below routine
   instance scale.
2. **The kernel lemma route's own reach (banked arithmetic):** per-window
   O(k² + k·n) decide cases + one omega — at k ≈ 0.95n that is O(n²),
   ~2,600 decide cases at n = 40 inside the Run 926 theorem route's
   measured budget (its ~1.3×10³ cheap decides landed clean). The lemma
   route ALONE reaches past 40 wherever the mask semantics is
   mask-intersection-shaped — the SAT route is the second, independent
   instrument, and the cross-check the record's DP==DFS==split discipline
   wants.
3. **The construction lane (the coupling):** the verification horizon
   becomes the constructor's horizon ALONG THE LIFT LANE — the banked
   merged w-diverse cells (pad lifts accepted at 21/22/24 with receipts,
   min_hit 9, no census run) show carriers at new widths are CONSTRUCTIBLE
   from banked ones. Verification at 40 is cheap; the binding question is
   whether a certificate EXISTS at 40, which the lift lane supplies without
   the census.

**The failure mode (registered, §5 F4):** instance SIZE is not the binding
constraint — the pigeonhole-core PROOF LENGTH is (§1.5), and it is
size-independent in the encoding: a mask family with large non-singleton
mass could time out at n = 30 where singleton-dominated masks at n = 40 are
seconds. The estimate's honest form: *at the banked mask shape, 40+ easily;
at adversarial mask shapes, unpriced* — the staged runs' wall-clock table
(§6 Stage 2/3) is the instrument that turns the estimate into a measured
curve, the Run 929 move (guess → measured edge) replayed.

**The boundary carried exactly:** the SAT route moves the KILLING-EVIDENCE
VERIFICATION (the certificate-kills-all-cubes half of the receipt). The
attainer-DISCOVERY half (Run 929's layer-A |I| census, the k-closure's
early stop) stays at n = 27 in this scoping — that is a SEPARATE
representation-change question (a separate named sub-project if ever
posed). "The constructor's horizon = the verification horizon" holds along
the lift lane, not in general.

---

## §5 THE FALSIFIER REGISTRATION (Run 922's four-column shape; the re-opener duality carries)

| # | claim | falsifier | instrument | re-opener |
|---|---|---|---|---|
| F1 | the CNF is faithful (SAT model at budget b ⟺ a budget-b cube CorrectOn on the cover) | a SAT answer whose extracted cube FAILS the Lean `CorrectOn` check (or a Lean-proved cube the CNF calls satisfiable) | the Stage 0 faithfulness lemma + the anchor cross-check at the banked carriers (n = 20-24: SAT UNSAT must match the banked brute None) | the encoding knobs (the counter encoding, the Tseitin form); the claim dies, the encoding is rewritten before ANY receipt is consumed |
| F2 | the certificate kills every budget-b cube (UNSAT at b = k−1) | a solver model of F(k−1): a budget-(k−1) cube surviving the kill | SAT at the staged carriers; a SAT answer REFUTES the killing claim at that carrier — and, given the banked covering lemma, indicts the TRANSCRIPTION first (F1's instrument re-fires) | the re-opener duality: a live falsifier reopens BOTH the certificate's structural facts and the encoding's faithfulness |
| F3 | the proof log is sound (the checker's ACCEPT means UNSAT) | a bogus proof log accepted (the field's own "no wrong certificates" 2024 datum cuts the other way: the risk is timeouts, not wrong accepts) | the verified checkers (cake_lpr/GRAT) as the upgrade; the 2024 incident data (17 DPR / 25 VeriPB checker timeouts) as the named operational risk | checker upgrade; the receipt's grade re-stated with the new checker |
| F4 | the horizon estimate: verification at n = 30-40 is solver-scale, seconds-minutes at the banked mask shape | a measured TIMEOUT (or proof-check timeout) at shape within the declared envelope | the staged runs' wall-clock table (Stage 2/3), the Run 929 instrument replayed (guess → measured edge) | the encoding's symmetry-breaking knobs; the lemma route as the standing fallback; the estimate restated as a measured curve |
| META | coverage gap | any new certificate family (value-carrying, gate-shaped) whose kill predicate resists both the lemma and the encoder | the Stage 2 run at that family's smallest carrier | DATED AMENDMENT (the Run 922 META1 rule) |

---

## §6 THE STAGED PLAN (QUEUED behind the certification cascade — NOT fired)

| stage | content | deliverable | cost estimate |
|---|---|---|---|
| **0** | the faithfulness lemma: "CNF sat at budget b ⟺ ∃ budget-b cube CorrectOn on the cover" — Run 880's encoding-layer shape, the two-line-proof family; consumed BEFORE any solver receipt | a Lean lemma at the certified axiom norm (R-K) | ~0.5-1 session (the lemma + the anchor cross-check against the banked instances) |
| **1** | the emitter `scripts/satscale_emit.py`: DIMACS CNF + the proof-log scaffolding + the receipt's certificate-data half, FROM THE SAME banked instrument output (`q71_scaled_out.json` / `q71b_ladder_out.json`) the Lean emitter consumed — one source, two consumers | the emitter + the anchor CNFs at n = 20-24 | ~0.5 session (the Q54/Q71 emitter pattern extended) |
| **2** | the solver runs at the anchors first (expected UNSAT, seconds; the cross-check vs brute None), then the demonstration tier at the lift-constructed carriers (n = 25-40, the pad-lift lane; NO census) | the wall-clock table (the F4 instrument) | solver runs: seconds-minutes each; the table one pass |
| **3** | the checker chain: DRAT-trim → LRAT (demonstration-grade), then cake_lpr or GRAT (machine-verified, still demonstration-column) — every receipt's grade stated per receipt | the receipts (five components, §2.2) | checker runs: minutes; the chain one script |
| **4** | (optional, named) kernel promotion: a Lean-side LRAT checker port (the Isabelle→Lean lane, unbundled gap 3a) — OR the cheaper promotion: extend the covering lemma to the value-carrying semantics (the Run 926 move replayed at the new semantics) | either an R-K SAT receipt path or an R-K lemma for the extension semantics | a named obligation; priced when fired |
| **5** | the RLA spec (demonstration ONLY): the audited population = the cube family; the risk-limit α stated; the sample-size arithmetic named from the audit mathematics; the C6 rule restated in the spec's own header (fallback-only) | the spec document + (if ever fired) the demonstration-tier receipts | a document pass; the audit arithmetic small at any named α |

**Sequencing discipline:** all stages queue behind the certification cascade
(the staged Q71/Q71b builds fire first, per the crash guard — the
tau-pilot's lean.exe owns the lane); no Lean build in any stage before the
cascade clears; the staged builds follow the Q71 pattern (the timed logs,
then the #print axioms audit, zero manual staging on fire).

---

## SOURCES (the field data fetched this pass)

- [The Results of SAT Competition 2025 (the rules: mandatory proof logging, checker timeouts count as unsolved, the verified-checker menu, the main-track numbers)](https://satcompetition.github.io/2025/satcomp25slides.pdf)
- [SAT Competition 2025 results](https://satcompetition.github.io/2025/results.html)
- [The Results of SAT Competition 2024 (kissat's main-track sweep; "No wrong certificates"; the checker-timeout incident data)](https://satcompetition.github.io/2024/downloads/satcomp24slides.pdf)
- [SAT Competition 2024 results](https://satcompetition.github.io/2024/results.html)
- [Biere, Faller, Fleury, Froleyks, Pollitt — CaDiCaL, Gimsatul, IsaSAT and Kissat entering the SAT Competition 2025 (CaDiCaL's LRAT proofs, the ported inprocessing, the proof-production/checking-time note)](https://cca.informatik.uni-freiburg.de/papers/BiereFallerFleuryFroleyksPollitt-SAT-Competition-2025-solvers.pdf)
- [SAT Heritage — kissat-sc2024 (the pinned competition binary, rebuilt and verified 2026-09-16)](https://sat-heritage.github.io/docker-images/2024/kissat-sc2024.html)
- [SAT Heritage — cadical-sc2025 (the pinned 1st-UNSAT-2025 binary)](https://sat-heritage.github.io/docker-images/2025/cadical-sc2025.html)
- Banked (consumed verbatim, this session's reads): `watson_unbundled_gaps.md` (C4, C6); `watson_pose2_edge.md` (Run 929); `watson_dualform.md` (Run 926); `watson_q71_scaled.md` + `watson_q71b_ladder.md` (the killing receipts, Run 912/917/882/877); `watson_q51_twocolumn.md` (Q51, the R-K test); `watson_poseC_criterion.md` (Run 922's registration discipline, consumed); `Temp\opencode\q71_stage\Q71ScaledN20.lean` (the staged instance the encoding anchors to).
