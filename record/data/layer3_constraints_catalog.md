# THE CIRCUIT INSTRUMENT'S CONSTRAINTS-CATALOG
## the Layer-3 substrate's formal ability-sheet, per the Instrument-Constraints Frame

**Status:** rule-sheet draft, Layer-3 substrate work (CPU-light track, opened per run 243).
**Frame provenance:** TETHER_VPVNP_TRANSFER_RECORD.md runs 240-254 (the Substrate-Invariance
Conjecture, run 241; the Instrument-Constraints Frame, run 242; the corral-and-triangulate
architecture, run 251; the tier-ladder, run 252; the census curation scan, run 253; the
depth-wrapping law, run 254).
**Census provenance:** THEOREM_CLASS_CENSUS.md, cited by line number as `[census :NNNN]`.
**Discipline:** every proven claim carries provenance and status; every open question is marked
OPEN; **no P vs NP claim is made or implied anywhere in this document**. Census-tagged status
(`PROVEN (census-tagged)`) means the program's census tags the entry PROVEN — it is a
curation-pointer, not a kernel check (the run-253 filter: research-grade claims stay out until
verified; entries here are the pointers, not the receipts).

---

## 0. THE FRAME IN ONE BREATH

The recursion-pattern is the SONG. Each substrate is an INSTRUMENT with its own constraint-set;
what the record observes is the song AS THAT INSTRUMENT CAN PLAY IT. The invariant belongs to
the composition; the transcription belongs to the instrument [run 242].

Three instruments are cataloged here, in the frame's own register:

| instrument | the frame's metaphor | its catalog section |
|---|---|---|
| the toy's parse-tree encoding | the score's own page (prefix-decoded, depth-bounded) | this file's constraint-table rows |
| the DNF instrument | flat, two-layer, no reuse — the kazoo for parity: forced enumeration | rows + the PARITY example |
| the circuit instrument | unrestricted fan-out and nesting — the piano: polyphonic, reuse-everything | **this entire file is its ability-sheet** |
| the certificate instrument | its constraint is the cover-geometry of star-patterns | touched only where it binds the transcription questions |

The explanatory win the frame already bought: the island is a CONSTRAINT-HIT, not an anomaly —
the n=12 window played the track-song with forced half-notes at s=10-12 and recovered; the
deeper wrapper is the phrase the bigger instrument cannot play until later, and run 254 gave
the constraint-hit a NUMERICAL form (the island sits exactly at the wrapper-depth transition
zone). This file's job: write down, formally, what the circuit instrument can do, what it is
proven it cannot do, and where the song's phrases must be re-transcribed for it.

---

## 1. (a) THE MODEL DEFINITION

### 1.1 The object

A **Boolean circuit** on n inputs is a finite directed acyclic graph (DAG):

- **Source nodes** (in-degree 0): the n input variables x₁..x_n, plus optionally constants
  0/1 (basis-dependent).
- **Internal nodes (gates)**: each labeled by a Boolean function of small arity —
  - **B₂ basis**: any of the 16 binary Boolean functions (AND, OR, NAND, NOR, ..., fan-in 2);
  - **U₂ basis**: {AND, OR, NOT} with fan-in 2 for AND/OR and NOT as a unary gate
    (equivalently fan-in-2 AND/OR with free negation on wires);
  - **AC⁰ convention**: AND and OR with **unbounded fan-in**, NOT allowed only at the inputs
    (negations pushed to the leaves), organized into **layers**: an AND-layer, an OR-layer,
    alternating, depth = number of layers.
- **One sink** is the output gate.

The **DAG condition** is the model's engine: a gate's output may be consumed by many gates
downstream (fan-out unbounded), but no cycles — every wire points "toward the output."
Cycles are what sequential (time-dependent) computation needs; the circuit is the
combinational, stateless substrate.

### 1.2 The two resources

- **Size** = the gate count (number of internal nodes). Written SIZE(s) for the class of
  functions computable by circuits of size ≤ s.
- **Depth** = the length (edge count) of the longest source-to-sink path. In the AC⁰
  convention depth counts gate-layers, so AC⁰ = poly-size, **constant depth**, unbounded
  fan-in families.

The two resources pull against each other: unrestricted depth lets a circuit be small by
reusing narrow computations down a long chain; bounded depth forces fan-in (wide gates) to
compensate. The switching lemma (§3, bound #2) is exactly this trade made quantitative — and
it is the circuit-side phenomenon closest in shape to the toy ladder's rung-law (see TQ-2).

### 1.3 Circuit families: the nonuniform setting

A **circuit family** is a sequence {C_n}, one circuit per input length n, computing a single
predicate f: {0,1}* → {0,1} via f(x) = C_{|x|}(x). Crucially:

- **No computability requirement** is placed on the map n ↦ C_n. This is **nonuniformity**:
  a family can carry advice "wired into the gates."
- **P/poly** = the functions with polynomial-size families. Nonuniformity is why
  P/poly ⊇ P but is believed strictly larger, and why circuit lower bounds are harder than
  uniform separations: the adversary's circuit need not come from any algorithm.
- **Uniformity conditions** (e.g., the map n ↦ C_n poly-time computable) recover the
  uniform world; the program's census tracks the distinction [census :702, :1769].

The toy's SAT_n, stated as a circuit-computed function (run 243's item (a)): the predicate
"x encodes a satisfiable CNF/formula under the toy's encoding" is the Layer-3 target function —
the same recursively-defined object the formulas and the antichecker certificates represent
[run 241]. The song is fixed; the circuit instrument renders it.

### 1.4 The sub-instruments (the model-cut the census already made)

The census partitions the CIRCUIT_LOWER_BOUND class (404 records) by model before any row is
treated as an exclusion [census :13, :37-58]:

| sub-instrument | census hits | transfer status |
|---|---:|---|
| general circuits | 151 | the live sub-country — hard bounds here are the relevant capability |
| quantum / other | 73 | no Boolean crossing; TOOL only |
| AC⁰ / constant depth | 57 | model-specific; does not transfer to general circuits |
| monotone | 55 | model-specific; does not transfer |
| formula / branching program | 39 | model-specific; partial transfer only |
| depth hierarchy | 17 | model-specific |

**Catalog note:** the model-cut is itself a constraints-statement — each sub-instrument is a
constraint-set, and its bounds are the song as THAT instrument can play it. A monotone lower
bound is the song played on the monotone instrument; it does not transfer, exactly as the
frame predicts [census :50-51].

---

## 2. (b) THE EXPRESSIVE ABILITIES: what the circuit instrument can do that the DNF cannot

### 2.1 The three structural abilities

**(i) Intermediate reuse (unbounded fan-out).** A circuit computes an intermediate result
once and wires it to every consumer that needs it. A DNF has no internal nodes to reuse:
each term restates its literals from the inputs. The DNF's fan-out is 1 everywhere above the
leaves — the kazoo plays one note at a time and must re-blow every note.

**(ii) Arbitrary nesting (unbounded depth).** Circuits nest AND/OR/NOT to any depth. A DNF
is two layers, period: OR of ANDs. Everything a DNF computes is a union of subcubes —
the expressible-shape class is exactly that (§5, row 2). Threshold-of-thresholds,
parity-by-divide-and-conquer, majority-by-sorting-network structure: none of it fits in two
layers; all of it fits in a circuit.

**(iii) Shared sub-computations (the polyphonic chord).** The same internal gate serves many
branches simultaneously. This is not an optimization trick — it is a different
**expressible-shape class**. Circuits compute all 2^(2^n) Boolean functions; DNFs express
only unions of subcubes, of which vastly fewer exist. The counting versions of this gap are
bound #1 in §3.

### 2.2 The PARITY example — the frame's own case, made exact

PARITY_n(x) = x₁ ⊕ x₂ ⊕ ... ⊕ x_n.

**The DNF side (forced enumeration, provable in one line).** A DNF term is a conjunction of
literals — it covers a **subcube** (the points agreeing with the term's fixed literals). Any
subcube with at least one free coordinate contains points of both parities (flip the free
bit). So every PARITY-covering term covers **exactly one point**: the only subcubes on which
parity is constant are single points. A DNF computing PARITY_n therefore needs at least one
term per accepting point — exactly **2^(n-1) terms**, and that many suffices. The DNF
instrument renders parity by complete enumeration. **Status: PROVEN** (elementary, standard;
the backbone of the frame's "kazoo for parity" line [run 242]).

**The circuit side (reuse, nesting).** Build parity by the recurrence
PARITY_n = PARITY_{n-1} ⊕ x_n: one XOR per input bit, each XOR a constant number of
AND/OR/NOT gates (basis-dependent: ~4 gates per XOR over NAND; ~5 over {AND,OR,NOT}; 1 if
XOR itself is in the basis). Total: **linear size, ~3n-4n gates depending on basis
convention** — the record's shorthand "~3n-gate circuit" [run 242, run 241's parity lesson].
**Status: PROVEN** (elementary construction; the exact constant is a convention, and this
file states it as a range, not a fixed number).

**The lesson, per the Substrate-Invariance Conjecture [run 241]:** the recursive definition
of parity ("xor the next bit into the running value") is ONE composition — the song. The DNF
plays it as 2^(n-1) forced single notes; the circuit plays it as ~3n reused ones. **The
recursion STRUCTURE is substrate-invariant; the SIZE rendering is substrate-dependent, and
the ratio here is exponential (2^(n-1) vs ~3n).** That ratio is the sharpest known
demonstration that the transcription (not the song) carries the cost — and it is exactly the
honest distinction the conjecture draws: structure transfers, size scales.

### 2.3 What this costs the Layer-3 program (framed honestly)

The same reuse that makes circuits expressive makes their NO-certificates expensive. A single
wrong point kills a DNF term (a term covers a whole subcube — one point inside it breaks
coverage); a circuit can be wrong on a handful of points and still compute the function
correctly on the rest. The toy's antichecker — finitely many points, every s-term DNF errs on
one [run 227's TrackInv] — has no naive lift to circuits. This is the first transcription
question (§4, TQ-1) and it is the deep one.

---

## 3. (c) THE LIMITS: the proven-bound inventory

The inventory in two tables: proven bounds first, then the open/conditional frontier. Status
codes: **PROVEN** (standard literature, elementary or classic); **PROVEN (census-tagged)**
(the program's census tags it proven; a curation pointer, not a kernel check, per run 253's
discipline); **CONDITIONAL**; **OPEN**.

### 3.1 The proven bounds

| # | the bound | sub-instrument | provenance | status |
|---|---|---|---|---|
| 1 | (1−o(1))·2^n/n gates for almost all n-input functions; matched by Lupanov's (1+o(1))·2^n/n upper bound | general circuits (counting) | Shannon 1949; Lupanov 1958 [census :425-426] | PROVEN (non-explicit) |
| 2 | PARITY needs AC⁰ depth-d size exp(Ω(n^{1/(d-1)})); PARITY, MAJORITY ∉ AC⁰ | AC⁰ | Furst-Saxe-Sipser 1984; Ajtai 1983; Håstad 1986 (switching lemma) [census :50, :425-427] | PROVEN |
| 3 | AC⁰ depth hierarchy: poly-size depth-d families cannot compute some depth-(d+1)-computable functions | AC⁰ depth hierarchy | Sipser 1983; Håstad 1986 [census :53] | PROVEN |
| 4 | MOD_p ∉ AC⁰[p] (degree lower bounds; q ≠ p moduli separate) | AC⁰[p] | Smolensky 1987 [census :427] | PROVEN |
| 5 | Monotone circuits for CLIQUE need n^{Ω(log n)} | monotone | Razborov 1985; constants sharpened by Tardos 1988 [census :51] | PROVEN (monotone only) |
| 6 | Monotone circuits for MOD_p (and majority-family functions) need n^{Ω(log n)} | monotone | Razborov 1987; Smolensky 1987 [census :51] | PROVEN (monotone only) |
| 7 | PARITY needs B₂-formula size ≥ n² (formulas = fan-out 1) | formulas | Krapchenko 1971 | PROVEN |
| 8 | Explicit general-circuit size record: 4n − O(log n) over B₂; 5n stands only for U₂ | general circuits | Mishra-Santhanam 2026, per the census's E-hardness frontier line [census :4904] | PROVEN (census-tagged) |
| 9 | NEXP ⊄ ACC⁰ | ACC⁰ (non-natural method) | Williams 2010-2011; the census's upward-separation pattern line [census :4869] | PROVEN (census-tagged) |
| 10 | Exact minimum-circuit catalogs complete only at n = 4 (Knuth; Seidler-Zeilberger; Krinkin 2026 SAT-certified), verified at n = 5 | general circuits, toy scale | census's toy-scale wall line [census :4893-4894] | PROVEN (census-tagged, measurement) |
| 11 | Natural Proofs: under the existence of cryptographically strong PRGs, no "natural property" (large + constructive + useful) proves superlinear circuit lower bounds | constraint ON techniques | Razborov-Rudich 1994 [census :101, :428] | PROVEN-CONDITIONAL (a theorem about techniques, conditional on PRG existence) |
| 12 | Karchmer-Wigderson games: circuit/formula DEPTH lower bounds reduce exactly to communication-complexity problems | general circuits / formulas (technique) | Karchmer-Wigderson 1988 | PROVEN (reduction framework) |

### 3.2 The open / conditional frontier (where the inventory stops)

| # | the question | provenance | status |
|---|---|---|---|
| O1 | SAT (or any NP predicate) vs superlinear general-circuit size: no explicit superlinear bound for ANY function in NP beyond ~linear | the census's crossing-criterion line: only crossing criterion is (SAT ∉ P/poly), conditional [census :429] | OPEN; conditional only |
| O2 | E ⊄ SIZE(2^{n^ε}) — **the program's own fourth premise (O4)**: sits above every known technique; no conditional route reaches it (Tell's ceiling) | census's E-hardness frontier line [census :4905-4906] | OPEN |
| O3 | An explicit (even EXP-computable) function achieving Shannon's 2^n/n size | census: "Shannon's 2^n/n existence unknown even for EXP" [census :4905] | OPEN |
| O4 | Proof-to-circuit bridge: no implication from proof-system lower bounds to unrestricted Boolean-circuit lower bounds is known; known bridges point the other way (circuit → proof via feasible interpolation), landing at algebraic circuits | census's proof-complexity bridge lines [census :197-201] | OPEN (structural negative, measured) |

### 3.3 The inventory's shape — read as constraints

**(a) The widest unbridged gap in the whole inventory** is between the counting ceiling
(2^n/n, bound #1, non-explicit) and the explicit frontier (~4n, bound #8): an **exponential**
gap on the explicit side. This is the circuit instrument's signature constraint — the song
provably has phrases (almost every function) that the instrument renders at 2^n/n, and no
known technique can exhibit even ONE of them at scale. Every known lower-bound technique
stops within a hair of linear.

**(b) The proven bounds cluster by sub-instrument, and the frame's model-cut explains the
clustering** [census :37-58]: the strong bounds (#2-#6) live on restricted sub-instruments
(AC⁰, AC⁰[p], monotone) whose constraints make the song playable-but-pinnable; on the
general instrument, everything beyond #8 is open. The constraint-set is what makes the
lower bound provable — the island, writ as a method.

**(c) The program's own premise sits above the frontier.** The toy ladder runs inside E
(single-exponential time, polynomial space — the run-249 class table), and the program's
fourth premise (E hard for subexponential circuits, O2 above) is census-priced ABOVE every
technique [census :4905-4906]. The Layer-3 work does not begin from a proven base — it
begins one wall past the last proven rung (#8). This file records that honestly.

**(d) The toy-scale wall is visible inside the program's own ground** [census :4893-4894]:
exact minimum-circuit catalogs are complete only at n = 4. The toy's banked ground (n < 14,
the calibration tier [run 252]) is GROUND for the DNF instrument and only n ≤ 5 ground for
the circuit instrument. The circuit instrument's calibration base is tiny — this bounds what
TQ-tests can run at toy scale (§4).

---

## 4. (d) THE TRANSCRIPTION QUESTIONS

For the program's recursion-pattern — the track law ν* = s+1 [run 223], the family-arc (the
invariant entry-order across four windows [runs 239, 244, 254]), the staggered staircase
(fractional rungs at s+1−0.5, integral catch-ups, pairs netting +1 [run 223]) — the four
mapping questions. **Each is OPEN.** Each carries a candidate form, an honest obstacle, and a
toy-scale test where one exists.

### TQ-1. What is the circuit-side analogue of the certificate-set A?

**The toy-side object.** A = a mutually OFF-separated set of ON points such that every s-term
DNF errs on some A-point; at rung s, |A| reaches s+1 — this IS the track law (the TrackInv
formal statement [run 227]; the track law ν* ≤ s+1 with the staggered half-lags [run 223]).
The certificate is poly-checkable (a point-set against a DNF — the coNP-form verification
shape [run 249]).

**The naive lift, and why it fails.** For circuits, a point-set antichecker cannot work as
is: a size-s circuit can err on a few points and still be correct everywhere else, and
worse, the circuit REUSES its structure across the whole input space, so a "wrong here"
certificate must carry weight, not just presence.

**Candidate form.** The circuit-side certificate is a **dual object, not a point-set**: a
hard distribution μ (or an LP-dual packing measure / Farkas multiplier system — the census's
own dual-object list for non-existence verdicts [census :4987-4989]) together with a
restriction family, such that "every size-s circuit errs on a μ-heavy set" is poly-checkable
in the object's description. The candidate concisely: **A_circuit(s) = the minimal-weight
hard distribution defeating all size-s circuits.**

**The honest obstacle.** A p-bounded NO-certificate for circuits would embed a partial
p-bounded proof system inside its own point set — the census's NO-label asymmetry
[census :4933-4934] — and certificate-easiness forces circuit-easiness ONLY for constructive
certificates, with proof-hardness and circuit-hardness ANTI-correlated in known families
(Tseitin: resolution-exponential, NC¹-easy) [census :4943-4947]. The certificate instrument's
own wall reappears one layer up. The transcription may not be a lift at all — it may be a
duality (point-sets → weights), which is precisely what the candidate form proposes.

**Toy-scale test.** At n = 4-5, where exact minimum-circuit catalogs exist [census
:4893-4894]: enumerate all circuits below the recorded minimum for a chosen predicate, and
compute the smallest dual certificate separating them from the predicate. Compare its size
to the catalog gap. **Status: OPEN** — the test is specified, not run.

### TQ-2. What is the circuit-side analogue of the rung-s cover?

**The toy-side object.** The rung-s cover = the s-term DNF attempting classification of SAT_n;
the per-rung verdict = cover-existence (NP-hard, the set-cover analogue, McLoughlin-corroborated
[run 249]); the ladder = the sequence of verdicts as s advances.

**Candidate form 1 (the attempt-object reading).** The analogue is the size-s circuit family:
rung s asks "does a size-s circuit classify the point-space?" The honest obstacle: this makes
each rung the minimum-circuit problem itself, complete in earnest only at n = 4 [census
:4893] — the ladder would not advance past toy scale. The naive reading transcribes the rung
but not the COMPUTABILITY of the rung.

**Candidate form 2 (the restriction reading — the structural one).** A rung is not an
attempt-object but a **restriction stage**: the ladder advances by applying a partial
restriction, and the "cover" analogue is the set of restrictions surviving after stage s.
This is not invented for the analogy — it is literally how the strongest proven technique
works: the switching lemma shows a randomized restriction collapses a depth-d AC⁰ circuit
toward a width-w DNF with small failure probability [bound #2]. The switching lemma IS a
rung-law on the circuit instrument: each restriction-round plays the song one layer flatter,
exactly as each toy rung adds one DNF term's worth of rendering.

**The transcription question, stated.** Is the circuit-side ladder's rung a restriction
round, with the cover-analogue = the surviving-restriction multiset, and with the rung's
WITNESS/COLLAPSE verdict = "restrictions survive / none survive"?

**Toy-scale test.** At n ≤ 5: compute the survival curve of restrictions against size-s
circuits for s = 1..(the catalog's recorded minimum), and check whether the curve exhibits
the s+1-type step the track law predicts. **Status: OPEN** — specified, not run.

### TQ-3. What is the circuit-side analogue of the track law ν* = s+1?

**The toy-side object.** ν*(s) ≤ s+1 at every measured rung, fractional rungs at exactly
s+1−0.5, integral rungs on-track, pairs netting +1 — the staggered staircase [run 223],
reproduced at four windows [runs 224, 239, 244] with zero violations.

**Candidate form.** ν*_circ(s) = the minimum weight of a dual certificate defeating every
size-s circuit (well-defined only if TQ-1's candidate object exists). Conjectured form: **ν*_circ
obeys a +1-per-rung law in the right parameterization.** And the known math already exhibits
a law of exactly this shape: the switching lemma's exponent staircase — depth-d AC⁰ size
bounds exp(Ω(n^{1/(d-1)})) give, per depth-layer descended, a +1 step in the reciprocal
exponent 1/(d-1) (d-1 = 1, 2, 3, ... → 1, 1/2, 1/3, ...). That is a staggered staircase IN
THE DEPTH PARAMETER: the law holds, but the step size halves as the instrument's depth
resource grows — half-lags built into the proven technique.

**The transcription question, stated.** Does ν*_circ(s) = s+1 hold (a) in the size
parameterization at fixed depth, (b) only in the reciprocal-depth parameterization, or (c)
in neither — with the track law being a DNF-instrument rendering that the circuit instrument
transcribes into a different quantity altogether? Candidate (c) is live and would be a
Substrate-Invariance datum AGAINST naive size-scaling — consistent with run 241's honest
distinction (structure invariant, size substrate-dependent).

**Toy-scale test.** Same ground as TQ-1/TQ-2 (n ≤ 5 catalogs): measure ν*_circ per rung from
the computed dual certificates and fit against s+1, s+1−0.5 staggering. **Status: OPEN.**

### TQ-4. What is the circuit-side analogue of the island?

**The toy-side object.** The island = the staggered-staircase zone — a CONSTRAINT-HIT where
the instrument cannot render the phrase cleanly: forced half-lags at s+1−0.5, repaired by
the next rung's catch-up [runs 223, 242]. Its position scales with n (island start s=10 at
n=12, s=14 at n=14 — near-linear in n [run 244]); run 254's depth-wrapping law puts it
EXACTLY at the wrapper-depth transition zone (the n=14 island s=14-19 sits at the
depth-2→depth-1 descent). The constraint-hit has a numerical form.

**Candidate form.** The circuit-side island is a **technique-plateau**: a parameter range
where a proven lower-bound law continues, but at a degraded (half-step) rate. Three observed
echoes, one per register:

- **(a) The AC⁰ exponent-staircase.** Håstad's bounds degrade gracefully with depth:
  exp(Ω(n^{1/(d-1)})) — as d grows, the law holds but the attainable exponent halves
  stepwise. The half-lag is IN the proven law. This is the cleanest circuit-side island, and
  it is fully proven — the natural calibration ground for the island-law transcription.
- **(b) The monotone-to-general wall.** The monotone instrument's n^{Ω(log n)} bounds do not
  transfer [census :51] — a constraint-hit of the monotone instrument: the phrase the song
  has, that this instrument cannot render outside its constraint-set at all.
- **(c) The natural-proofs barrier as the widest island.** The technique cannot render the
  phrase AT ALL for general circuits: no natural property (large + constructive + useful)
  under PRG existence [census :101] — "shape necessary, not sufficient" [census :4836]. The
  island whose width covers the whole general-circuit stratum.

**The transcription question, stated.** Does the island's position-scaling law (island start
~ n [run 244]) have a circuit-side reading — for each circuit technique T, an explicit
computable island-function i(T, n) predicting where T half-lags? The frame predicts YES with
the same mechanism run 254 gave the toy: the island sits at the transition between
"rendering depths" — for T = the switching lemma, between AC⁰ depth layers; for the toy,
between wrapper-depths.

**Toy-scale test.** Calibrate on AC⁰, where the full law is proven: derive the predicted
half-lag positions from the switching lemma's constants and check against known sharpness
results for parity/majority at small n. This test needs no new lower bounds — it checks a
TRANSCRIPTION against already-proven quantities. **Status: OPEN** — specified, not run.

---

## 5. (e) THE CONSTRAINT-TABLE

The three instruments row by row. The toy's parse-tree encoding: prefix-decoded, depth-bounded
(the frame's own description [run 242], plus the run-227 formal layer: the shapeOf wrapper
structure, the double-negation wrap, the w-vector shape-clusters). DNF: flat, two-layer, no
reuse. Circuits: unrestricted DAGs.

| row | the toy's parse-tree encoding | the DNF instrument | the circuit instrument |
|---|---|---|---|
| **object shape** | bounded-depth parse tree; shapes = wrapper-structures over the base families (N(F), N(A(..)), N(N(O(..)))...); the depth-wrapping law d(f,n) ~ (n-10)/2 governs entry [run 254] | two layers: OR of AND-terms; each term = a subcube; nothing else expressible | arbitrary DAG; any Boolean function; depth and size independent resources |
| **expressible-shape granularity** | the finest at its own scale: per-instance shapes, the w-vectors, the shape-families — the E-table reads directly off the persisted A-sets [runs 239, 244] | coarse: whole subcubes; no internal structure inside a term; a term cannot "see" its own points | the finest of all: internal nodes, shared structure, any nesting; granularity limited only by the size budget |
| **forced coarseness** | the depth-bound quantizes rendering into wrapper-depths — the constraint-hit has a numerical form (the island = the wrapper-depth transition [run 254]) | the two-layer bound forces point-enumeration: PARITY → exactly 2^(n-1) terms (§2.2, PROVEN) | none structural; the coarseness moves into the SIZE BUDGET — the gate-count ceiling does the forcing (and no proven technique can exhibit the forced cost: §3.3(a)) |
| **reuse-ability** | none per rung — the greedy re-derives from empty each rung (the verdict is self-contained, run 232's monotone bisection relies on it) | none — every term restates its literals; the kazoo: one note at a time, re-blown | total — unbounded fan-out and shared sub-computations; the piano: polyphonic, reuse-everything |
| **size measure & volume ceiling** | pattern space 3^n; A-set description poly(s·n) bits [run 249] | term count s; at most ~3^n distinct terms (subcubes) — the DNF volume ceiling is the subcube count | gates; Shannon-Lupanov volume bound (1±o(1))·2^n/n for almost all functions [census :425-426] — the circuit volume ceiling, non-explicit |
| **known lower-bound techniques** | LP/MILP cover-duals; the sphere-covering volume ratio [run 245's world-lines]; Lean receipts for the NO-verdicts [runs 183-185] | the covering-radius NP-hardness [run 249, McLoughlin-corroborated]; the volume-ratio bound; the A-set packing (mutual OFF-separation) — the certificate instrument's geometry [run 242] | switching lemma (AC⁰); Razborov's method + degree bounds (monotone, AC⁰[p]); Krapchenko (formulas); counting (all instruments); Williams' algorithmic method (ACC⁰); KW-games (depth) — and for GENERAL circuits: **nothing beyond ~4n** [census :4904]: the honest near-empty cell |
| **known technique-wall** | the enumeration wall (EXPTIME by enumeration; NP-hard per-rung [run 249]) — compute-bounded, not structure-bounded | the monotone/non-monotone gap is invisible here (DNF is already "non-monotone" trivially); the wall is the ladder's own collapse-location hunt (the tau-budget policy [run 231]) | the technique-trinity: natural proofs (no useful natural property under PRGs) [census :101], relativization, algebrization [census :227] — plus the explicit-frontier wall: everything proven stops within a hair of linear [census :4904] |
| **what a NO-verdict costs** | an A-set: mutually OFF-separated points, poly-checkable — the coNP-form verification shape [run 249]; Lean-certified at toy scale [runs 183-185] | a point-set antichecker: finitely many points, every s-term DNF errs on one; poly-checkable | **no known poly-checkable NO-verdict** for general circuits [census :4933-4934, :4990] — the deepest asymmetry row; a p-bounded one would embed a partial p-bounded proof system (the census's NO-label asymmetry) |

**Reading the table as the frame's claim.** Each row is a constraint-set, and the row-wise
pattern is what the Substrate-Invariance Conjecture predicts [run 241]: the SONG (the
recursion pattern, the track law, the arc) is row-independent — it lives in the composition —
while each COLUMN is an instrument's rendering, with the cost differences concentrated
exactly where the frame says (reuse: none/none/total; NO-verdict: cheap/cheap/unknown). The
table's empty cell (general-circuit techniques beyond ~4n) is the Layer-3 program's actual
frontier, and this file's transcription questions are aimed at it.

---

## 6. THE HONESTY LEDGER

**What is proven here and needs no census trust:** the DNF side of the PARITY example (§2.2 —
elementary), the model definitions (§1), the toy-side objects as the record states them
(runs 223, 227, 239, 244, 249, 251-254).

**What is PROVEN in the literature and standard:** bounds #1-#7, #12 (§3.1) — classic results,
cited with their sources; #7 (Krapchenko) carries external provenance because the census does
not line-tag it.

**What is PROVEN (census-tagged) — a curation pointer, NOT a kernel check:** bounds #8-#11.
Per run 253's filter, these enter the web-satellite pool only when their proven status is
extracted with exact provenance in the curation pass; this file cites the census line, not a
verified source body. The country-gate discipline [census :55-58] stands: the class is
measured, the bodies are not opened.

**What is OPEN:** everything in §3.2 (O1-O4), everything in §4 (TQ-1 through TQ-4), and the
table's near-empty general-circuits cell. The toy-scale tests specified in §4 are designed
but not run; running them is the natural next work-item on this track, gated on the n ≤ 5
circuit-catalog ground [census :4893-4894].

**What is deliberately absent:** any P vs NP claim, any claim that the transcription
questions resolve, any claim that the circuit instrument's island-structure confirms the
frame (the frame PREDICTS the structure; the tests above are how it would be checked). The
termination condition is unchanged: a ground-certified receipt through this lineage, in
whichever branch the truth-table resolves [run 240].

**Circle unchanged. No P vs NP claim.**
