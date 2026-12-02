# LAYER-3 RESTRICTION-ARGUMENT SURVEY
## The restriction/recursion-based circuit-complexity toolkit, as the Layer-3 pattern-hunting's data-source inventory

Status: DATA-SOURCE SURVEY (the run-243 work-item (b)). Every technique below is a
textbook-known result; every mapping-to-signature line is tagged HYPOTHESIS and is a
Layer-3 test of the Substrate-Invariance Conjecture (run 241) — NOT a result, NOT an
observation, and NOT a claim. No P vs NP claim. Circle unchanged.

Provenance: runs 240-243 of TETHER_VPVNP_TRANSFER_RECORD.md —
  - run 240: the recursion-pattern method is the only known SHAPE of attack on the
    circuit layer; the data-source changes character (enumerable catalogs -> restrictions
    and function structure).
  - run 241: the Substrate-Invariance Conjecture — the recursion STRUCTURE is conjectured
    substrate-invariant; the SIZE scaling is substrate-dependent ("the parity lesson").
    The Layer-3 test: look for the same recursion signature (the family-ordering arc, the
    staggered growth, the track law's analog) inside restriction arguments and function
    composition.
  - run 242: the Instrument-Constraints frame — each substrate is an instrument with its
    own constraint-set; the song vs the transcription. The DNF is the flat, two-layer,
    no-reuse instrument; the circuit is the unrestricted fan-out/nesting instrument.
  - run 243: this survey's charter, CPU-light, alongside the sweeps.
  - run 249/253: the class context (the ladder runs in E / PSPACE) and the census's
    circuit-lower-bound-by-model cut (AC0 / monotone / depth / formula / general).

---

## 0. THE SIGNATURE BEING HUNTED (the target pattern, from the record)

The layer-1/layer-2 observed pattern, stated substrate-free, has five components. These
are what the Layer-3 tests look for:

- S1. THE FAMILY-ORDERING ARC: shape-families enter in a fixed recursive order,
  window-independent (confirmed at three windows, run 240 instance (2)).
- S2. THE STAGGERED TRACK LAW: fractional rungs at s+1-0.5, integral rungs at s+1,
  pairs netting exactly +1 (the Track Invariant; zero violations across four windows).
- S3. THE +1-PER-RUNG GROWTH: each rung adds a quantized increment; the pair structure
  nets +1 per two rungs, and the A-set growth rate scales with n (~3.5/rung at n=12,
  ~8-11/rung at n=14).
- S4. THE ISLAND: an alternating-interior zone whose start and width scale with n
  (run 244/247: start s=10 at n=12, s=14 at n=14 — near-linear in n).
- S5. SUBSTRATE-INVARIANCE: the STRUCTURE above is conjectured invariant across
  substrates; the SIZE scaling is substrate-dependent (run 241).

EPISTEMIC LAYERS USED IN THIS FILE (the honesty discipline):
  - [FACT] — a property of the cited proof's structure, checkable in the cited source.
  - [HYPOTHESIS] — the conjecture that this property is the same pattern as S1-S5.
    All signature-mapping lines are [HYPOTHESIS] by charter.
  - [UNTESTED] — no layer-3 window exists to check it against yet.

---

## 1. THE TECHNIQUES (the survey proper)

Each entry: the technique, the model it applies to, the proven bound, the standard
reference, the argument's recursion-structure, and the signature-question.

---------------------------------------------------------------------
### 1(a). HASTAD'S SWITCHING LEMMA — the restriction method's crown jewel
---------------------------------------------------------------------
- TECHNIQUE: random restriction + switching lemma.
- MODEL: AC0 — constant-depth, polynomial-size (unbounded fan-in) AND/OR/NOT circuits.
- PROVEN BOUND: any depth-d AC0 circuit computing the parity function on n bits has
  size exp(Omega(n^{1/(d-1)})); this is tight up to constants
  (Håstad 1986: "Computational Limitations for Small-Depth Circuits", MIT Press 1987,
  the 1986 STOC/thesis work; building on Ajtai 1983 and Furst-Saxe-Sipser 1984;
  the matching upper bound also Håstad). Consequences include the AC0 hierarchy
  (depth d does not simulate depth d+1) and the parity/DNF exponential gap.
- WHAT IT RESTRICTS: a random partial assignment rho (each variable independently kept
  free with probability p, the rest fixed) — the random partial assignments are the
  method's currency.
- WHAT IT PROVES: a width-w DNF, after a random restriction, becomes (with high
  probability) a DECISION TREE of depth t; failure probability at most (5·p·w·t)^t.
  So: DNF -> decision tree, i.e. the flat two-layer instrument collapses to pure
  enumeration under restriction.
- ARGUMENT'S RECURSION-STRUCTURE [FACT]: the shrinkage-per-restriction recursion.
  (i) The OUTER loop: restrict the circuit's BOTTOM layer with the lemma; the bottom
      ANDs/ORs merge into single gates; depth drops by exactly 1; circuit size shrinks
      by a factor controlled by the parameters (p, t); then RECURSE on the depth-(d-1)
      circuit. After d-1 rounds: a decision tree; a depth-t decision tree has at most
      2^t leaves; the size bound falls out. The per-round increment is literal:
      depth -1 per restriction round [FACT].
  (ii) The INNER induction: the lemma itself is proved by induction on the DNF's term
      count (canonical-form/decision-tree composition; see Beame 1991, "A Switching
      Lemma Primer", USC tech report / CCCS-91-13).
  (iii) The parameter structure is TWO-TRACK [FACT]: the bottom layer is treated with
      a fine-grained width parameter and a small keep-probability, the upper layers
      with a coarser shrinkage parameter; the proof genuinely runs two regimes, the
      bottom-layer argument being the delicate one.
- THE SIGNATURE-QUESTION [HYPOTHESIS][UNTESTED]:
  - S3-match (strongest candidate match): depth -1 per restriction round is a literal
    quantized per-round increment — the +1-per-rung growth read in reverse. HYPOTHESIS:
    the same quantization pattern, not coincidence.
  - S2-match (structural, loose): the two-parameter treatment (bottom vs upper layers)
    resembles the two-track rule (form-track vs mechanism-track, run 245). HYPOTHESIS;
    the analogy is at the level of "two regimes, one delicate" — nothing in the proof
    alternates fractional/integral, so this is the weakest of the matches and must not
    be oversold.
  - S4-match (speculative): the parameter band where a restriction neither kills the
    function nor simplifies it (between "restriction zeroes out the DNF" and
    "restriction fails to shrink") behaves like an island — a mid-simplification zone
    whose position depends on n and width. HYPOTHESIS; no formalization attempted.
  - S1 (family-ordering): NO analog identified — the lemma acts on width/depth/size
    scalars, not on an ordered family arc. HONEST GAP.
  - SIZE-vs-STRUCTURE: consistent with S5 [FACT-side note]: the structure (depth-1
    per round, two regimes) is substrate-independent-looking; the size shrinkage
    factors are substrate- and parameter-dependent.

---------------------------------------------------------------------
### 1(b). RAZBOROV'S MONOTONE BOUNDS — the approximation method
---------------------------------------------------------------------
- TECHNIQUE: the approximation (lattice) method.
- MODEL: MONOTONE circuits (AND/OR gates only, no negation, no constants); the target
  functions are monotone (CLIQUE, the logical permanent).
- PROVEN BOUND: the monotone circuit size of the k-clique function on n vertices is
  n^{Omega(k)} (Razborov 1985: "Lower Bounds on the Monotone Complexity of some
  Boolean Functions", Dokl. Akad. Nauk SSSR 281(4), 1985; English: Sov. Math. Dokl.
  32, 1985); strengthened to n^{Omega(k^{1/4})} by Alon-Boppana 1987 (STOC 1987,
  "The Monotone Circuit Complexity of Functions"). The companion result: the logical
  permanent requires monotone circuits of super-polynomial size (Razborov 1985:
  "Lower Bounds for the Monotone Network Complexity of the Logical Permanent",
  Mat. Zametki 37(6), 1985). Combined with Razborov-Rudich 1994 (see section 4),
  these bounds transferred clique in monotone terms to NP-side consequences that were
  later understood as barrier-limited.
- ARGUMENT'S RECURSION-STRUCTURE [FACT]: NOT a restriction recursion — a bottom-up
  substitution/accumulation recursion over the circuit's data-flow (topological) order.
  (i) Define a lattice of approximators (for clique: the {intersection}-cliques and
      {union}-cliques lattice), and two error measures (the error introduced at each
      gate, bounded per-gate).
  (ii) Walk the circuit BOTTOM-UP: replace each gate's output by its approximator in
      the lattice; each step adds at most a bounded error increment [FACT — the
      per-gate error is the quantized accumulation unit].
  (iii) At the top: the final approximation differs from the true function on a
      designed TEST FAMILY of graphs (the random graphs with planted cliques and the
      random graph without) by a FIXED amount; the total error budget is bounded,
      so the number of steps — the gate count — must be bounded below by
      (total budget) / (per-gate error).
- THE SIGNATURE-QUESTION [HYPOTHESIS][UNTESTED]:
  - S3-match (partial): per-gate bounded error is a quantized per-step increment —
    the accumulation shape of +1-per-rung, but LINEAR accumulation, not the staggered
    pair-netting. MISMATCH FLAGGED: linear vs staggered is exactly the kind of
    difference S2 exists to catch.
  - S1-match (weak): the lattice is an ORDERED family of approximators; the walk
    order is forced by data-flow, not by a window-independent family arc.
    HYPOTHESIS, thin.
  - S4-match (naming-coincidence WARNING): Razborov's proof's "test graphs"/"windows"
    is a design device, not the record's observation windows. Do not conflate.
  - S5 note [FACT-side]: the method is the SECOND substrate's transcription of a
    monotone-only instrument — the constraint-set (no negation) is the instrument's
    limitation (per run 242's frame), which is why the bound is about monotone size.

---------------------------------------------------------------------
### 1(c). NECIPORUK'S METHOD — subfunction counting on restricted sub-functions
---------------------------------------------------------------------
- TECHNIQUE: the subfunction-counting method (restrictions used for COUNTING, not for
  shrinking).
- MODEL: DeMorgan FORMULAS (fan-out-1 circuits) and, in its direct form, contact
  schemes / branching programs (Nechiporuk 1966: "A Boolean Function", Sov. Phys.
  Doklady 10, 1966; Problems of Cybernetics 21; the standard textbook treatment is
  Wegener 1987, "The Complexity of Boolean Functions", and Jukna 2012, "Boolean
  Function Complexity", Springer).
- PROVEN BOUND: an explicit Boolean function requiring formula size Omega(n^2 / log n)
  (Nechiporuk 1966; the classical record for formulas before the Andreev-type
  n^{3-o(1)} bounds, section 1(d)); in branching-program form the same counting gives
  quadratic-in-n-type separations for width-restricted/nondeterministic models
  (standard; see Jukna 2012, Ch. on Nechiporuk).
- ARGUMENT'S RECURSION-STRUCTURE [FACT]: NOT iterative — a ONE-SHOT partition-and-count:
  (i) Partition the input variables into groups S_1..S_k.
  (ii) For each group: fix the variables OUTSIDE the group in all possible ways; the
      restricted sub-functions of f that depend only on S_i form a family P_i —
      the restricted sub-functions are the census objects.
  (iii) Because formula sub-circuits are disjoint (no sharing), each member of P_i
      needs its own sub-circuit resource; summing a function of |P_i| over the groups
      yields the lower bound (log-type term for formulas, direct-count-type for
      branching programs).
- THE SIGNATURE-QUESTION [HYPOTHESIS][UNTESTED]:
  - S1-match (the interesting one): P_i is literally a FAMILY of restricted
    sub-functions, and the bound is a family-CENSUS — the closest textual analog of
    the shape-family census (the run-253 extraction discipline) inside a circuit
    proof. HYPOTHESIS: whether the P_i's have an observable ENTRY-ORDER (an arc)
    under a natural group-ordering is UNTESTED and is a concrete layer-3 test.
  - S2/S3: no staggering, no per-rung increment — the argument is not iterative.
    HONEST MISMATCH, stated plainly: Nechiporuk is the LEAST recursive of the
    methods; its structure is census-and-sum, and the track law has no slot in it.
  - S5 note: the method's census-object (restricted sub-function) is
    substrate-neutral — it reappears verbatim in branching-program bounds, a
    candidate datum for substrate-invariance of the census shape [FACT-side note].

---------------------------------------------------------------------
### 1(d). GATE-ELIMINATION — the direct method
---------------------------------------------------------------------
- TECHNIQUE: gate elimination (the direct induction on n).
- MODEL: general fan-in-2 circuits over the standard basis, and DeMorgan formulas.
- PROVEN BOUNDS:
  - Linear general-circuit bounds: 2.5n - o(n) (Paul 1977: "A 2.5n-lower bound on the
    combinational complexity of boolean functions", JCSS/STOC-era work; the standard
    citation is W. Paul, SIAM J. Comput. 6(2), 1977) and 3n - o(n) (Blum 1984: "A
    3n Lower Bound on the Number of Gates...", the fan-in-2 record shape).
  - Superlinear formula bounds: the Andreev function (Andreev 1987) with refined
    elimination/approximation hybrids gives n^{3-o(1)} for DeMorgan formula size —
    the current record shape for explicit formulas (Andreev 1987; sharpened in the
    follow-up literature; see Jukna 2012 for the consolidated treatment).
  - Earlier classics in the same family: the parity's Theta(n^2) formula size is
    Khrapchenko 1971 ("Method of determining lower bounds for the complexity of
    equivalent scheme forms") — a combinatorial (matrix/rank-type) method, cited
    here as the sibling method rather than gate elimination proper.
- ARGUMENT'S RECURSION-STRUCTURE [FACT]: a LITERAL recursion on n, the cleanest in
  this survey:
  (i) Pick a variable x (or a small set of variables) with favorable structural
      properties (e.g. high fan-out neighborhood).
  (ii) Restrict x (set it 0/1); count the gates that DIE (satisfied/fused/forced)
      — the per-rung yield.
  (iii) RECURSE on the remaining circuit over n-1 variables; the bound is
      T(n) >= T(n-1) + yield(n). The yield term is where the structural work lives:
      the TWO-DROP variant [FACT] splits into exactly two cases per variable —
      either one high-fan-out gate dies, or (if no such gate exists) the local
      structure forces TWO gates to die — a two-case, per-variable bookkeeping.
- THE SIGNATURE-QUESTION [HYPOTHESIS][UNTESTED]:
  - S3-match (strongest structural match in the survey): T(n) >= T(n-1) + yield(n)
    IS a +quantum-per-rung ladder; the rungs are variables, the growth is per-rung
    quantized [FACT of the proof's shape]. HYPOTHESIS: the same pattern as S3.
  - S2-match (the two-case structure): the two-drop dichotomy (one-gate-dies vs
    two-gates-die) is a per-rung two-track structure. HYPOTHESIS; note the honest
    difference — the two cases are exhaustive-alternative (exactly one holds per
    rung), whereas the record's two-track rule is form+mechanism running together.
  - S4-match (untested, concrete): whether the yield(n) sequence exhibits a
    low-yield interior zone (the island analog) as the fan-out structure thins with
    depth of the elimination is UNTESTED and computable on small n — a candidate
    first experiment for the circuit instrument.
  - S1: no family-arc analog. HONEST GAP.
  - THE CEILING GAP [FACT]: the method's yield is bounded by local structure
    (fan-out bookkeeping), which is exactly why it caps at ~n^{3-o(1)} — a
    polynomial quantum per rung, never a super-polynomial one. The method has the
    right SHAPE and too small a coin.

---------------------------------------------------------------------
### 1(e). FUNCTION COMPOSITION / DIRECT-SUM ARGUMENTS — how bounds compose
---------------------------------------------------------------------
- TECHNIQUE: composition bounds and the direct-sum program.
- MODEL: circuit/formula DEPTH (Karchmer-Wigderson games) and formula size under
  composition; the general question size(f * g) vs size(f)·size(g) (the direct-sum
  question, open in general for formulas — see Wegener 1987 for the upper-side
  composition identities; the LOWER-side direct-sum conjecture is the KRW program).
- PROVEN BOUND (the program's core is a CONJECTURE — stated honestly):
  - Karchmer-Raz-Wigderson 1995 ("Super-Logarithmic Depth Lower Bounds via Direct Sum
    in Communication Complexity", Computational Complexity 5(3), 1995): the KRW
    conjecture — depth(f composed with g) = depth(f) + depth(g) up to lower-order
    terms (equivalently, formula-size composition is multiplicative-to-additive in
    the exponent) — which, if proven, would yield super-logarithmic formula-depth
    lower bounds and separate NC1 from NC2-type classes.
  - PROVEN in special cases: composition with AND/OR inner functions (the "easy
    compositions"), and partial results for specific inner functions in the
    communication-complexity literature (see the KRW paper and its successors;
    e.g. Gavinsky-Pudlak-type inner-function partial results, 2010s). The general
    conjecture is OPEN — this survey's one item whose central claim is unproven.
- ARGUMENT'S RECURSION-STRUCTURE [FACT of the program's shape; the PROOFS of the
  special cases are per-composition-round inductions]:
  (i) Build a LADDER of functions by iterated composition: g_{i+1} = g_i (composed
      with) h.
  (ii) Each composition round is supposed to add exactly ONE depth-level (one round
      of the KW communication game) — the per-rung increment is +1 in the DEPTH
      coordinate [this is the conjecture's content, not a theorem in general].
  (iii) The lower-bound strategy reads the ladder BOTTOM-UP: a formula for the
      composed function decomposes into per-rung formulas, and the KW game's
      communication cost accrues per rung.
- THE SIGNATURE-QUESTION [HYPOTHESIS][UNTESTED]:
  - S3-match (the shape itself): the KRW ladder is a +1-per-rung construction in the
    depth coordinate — the same ladder shape the program's certificate-ladder runs
    [HYPOTHESIS: same pattern]. The alignment is at the level of the OBJECT's
    definition (an iterated composition ladder), the strongest shape-coincidence in
    this survey, and simultaneously the least trustworthy: the per-rung accrual is
    exactly what is UNPROVEN (the conjecture's whole content).
  - S2: no fractional/integral staggering anywhere in the known special-case proofs.
    HONEST GAP.
  - S5 note: the KW-game substrate (communication protocols) is a THIRD-adjacent
    substrate — the ladder is visible in it as game rounds; this is the closest
    existing "third substrate" in the literature and the natural first place to
    hunt the track law's analog [HYPOTHESIS][UNTESTED].

---------------------------------------------------------------------
### 1(f). THE RANDOM-RESTRICTION PARADIGM GENERALLY — the umbrella
---------------------------------------------------------------------
- TECHNIQUE: the restriction/shrinkage paradigm as a family, not a single lemma.
- MODEL: DNFs, CNFs, AC0 at all depths, DeMorgan formulas under random restriction.
- THE RELATIONSHIP TABLE [FACT, standard]:
  - DNF (depth 2) vs parity: size 2^{Omega(n)} — the flat two-layer instrument's
    forced enumeration (the toy's DNF is exactly this instrument, per run 242).
  - Depth-d AC0 vs parity: 2^{Omega(n^{1/(d-1)})} (Håstad 1986), matching upper
    bounds — the depth-graded shrinkage: each extra depth layer buys an n-root in
    the exponent.
  - DeMorgan formulas under random restriction: shrinkage exponent 2 — a formula of
    size s restricted by keep-probability p shrinks to ~p^2·s (Håstad 1998: "The
    Shrinkage Exponent of De Morgan Formulas is 2", SIAM J. Comput. 27(2), 1998) —
    restriction shrinks formulas with a POWER LAW whose exponent is a substrate
    constant.
  - The counting/volume complement: almost all Boolean functions require
    2^n / n · (1 - o(1)) gates (Shannon 1949: "The Synthesis of Two-Terminal
    Switching Circuits"; Lupanov 1958) — the volume bound that says explicit-function
    lower bounds are the hard direction.
  - COMPANION (approximation-side, for completeness): AC0[p] (parity gate allowed in
    the basis) vs parity — Razborov 1987 (Math. Notes 41(4): "Lower bounds for the
    size of circuits of bounded depth in a basis containing {and, xor}") and
    Smolensky 1987 (STOC: "Algebraic Methods in the Theory of Lower Bounds for
    Boolean Circuit Complexity") — the approximation method transplanted to
    polynomial rings; included here as the paradigm's second instrument, its
    recursion being gate-by-gate algebraic approximation (same accumulation shape
    as 1(b), different lattice).
- ARGUMENT'S RECURSION-STRUCTURE [FACT, the paradigm's common skeleton]:
  (i) Choose the restriction distribution (the per-round instrument-setting).
  (ii) Prove the shrinkage lemma (the per-round transcription: how the instrument
      simplifies under restriction).
  (iii) Iterate round-by-round (depth-graded: -1 layer per round; formula-graded:
      p^delta per round), accumulating the shrinkage factor multiplicatively.
  (iv) Land on a trivial-enough object (decision tree, small formula) whose size is
      bounded by enumeration — the enumeration endgame is the SAME brute force the
      program's toy ladder does, one model up [FACT of the proofs' final steps].
- THE SIGNATURE-QUESTION [HYPOTHESIS][UNTESTED]:
  - S2-match (the graded structure): the depth-graded exponents (1/(d-1) per layer)
    form a staggered sequence across layers — layers at different depths shrink at
    different rates. HYPOTHESIS: whether this is the track law's analog or merely
    the geometry of exponent-roots is UNTESTED.
  - S4-match (speculative): the parameter window between over-restriction (the
    function is killed) and under-restriction (no simplification) — the usable
    band — behaves like an island whose position scales with n, depth and width.
    HYPOTHESIS; there is no formal object called this in the literature; this
    survey's coinage.
  - S1: no family-arc. HONEST GAP (shared with all entries except 1(c)'s census
    shape).

---------------------------------------------------------------------
### 1(g). THE SUBSTRATE-COMPRESSION CONTROL — Barrington's theorem
---------------------------------------------------------------------
Included as the survey's CONTROL ITEM — the mandatory caution for S5:
- TECHNIQUE: width-bounded branching programs.
- MODEL: polynomial-length, width-5 branching programs (permutation branch programs).
- PROVEN BOUND: NC1 = width-5 polynomial-length branching programs (Barrington 1989:
  "Bounded-Width Polynomial-Size Branching Programs Recognize Exactly Those Languages
  in NC1", STOC 1989 / Inf. Comp. 87, 1990). In particular PARITY — which needs
  2^{Omega(n)} DNF size — has width-5 branching programs of polynomial length.
- STRUCTURE [FACT]: a group-theoretic commutator recursion; the substrate change
  (DNF -> width-5 program) collapses an exponential-size object to a polynomial one.
- THE SIGNATURE-QUESTION [HYPOTHESIS][UNTESTED]: this is the RECORD'S OWN "parity
  lesson" (run 241: "the circuits compress representations - the parity lesson")
  realized in the literature. S5 predicts STRUCTURE survives (the recursion pattern
  should be findable inside Barrington's commutator recursion — the alternation
  there is a per-round two-element-group commutator structure, a candidate two-track
  analog) while SIZE does not (2^{Omega(n)} -> poly). BOTH parts are UNTESTED on the
  pattern level; the SIZE part is a proven theorem, the STRUCTURE part is this
  survey's hypothesis.

---

## 2. THE THREE CLOSEST RECURSION-STRUCTURES (the survey's ranked verdict)

Ranked by structural proximity to S1-S5, with the honest price of each:

1. GATE-ELIMINATION (1(d)) — the literal T(n) >= T(n-1) + yield(n) ladder: per-rung
   quantized growth [FACT of the proof's shape], the two-case per-rung bookkeeping
   (two-drop) as a candidate two-track analog, and a computable per-rung yield
   sequence with a candidate island-experiment (fan-out thinning) on small n.
   PRICE: the quantum is polynomial-small; the method caps at n^{3-o(1)}; no
   family-arc. Proximity: S3 strong, S2 partial, S1 absent.

2. HASTAD'S SWITCHING LEMMA (1(a)) — depth -1 per restriction round with two-regime
   parameters: the quantized per-round increment and the two-parameter bookkeeping.
   PRICE: the staggering is geometric (exponent-roots), not alternating; no
   family-arc; the analogy rides on the increment-quantization only.
   Proximity: S3 strong, S2 weak, S1 absent.

3. THE KRW COMPOSITION LADDER (1(e)) — the object itself is a +1-per-rung ladder in
   the depth coordinate, and the KW-game substrate is the closest existing
   third-substrate. PRICE: the per-rung accrual is a CONJECTURE (open in general);
   nothing is observed, only shaped. Proximity: S3 as shape, everything else
   untested/unproven.

Honorable mention: NECIPORUK (1(c)) — not recursive, but its restricted-sub-function
census is the only family-census-shaped object in the toolkit, and a group-ordering
entry-point experiment (does P_i's census have a stable arc under a natural
ordering?) is the one test that directly probes S1.

---

## 3. THE HONEST GAPS (the survey's negative space, stated plainly)

- G1. NO LAYER-3 WINDOWS: every S1-S5 datum in the record comes from enumerable
  catalogs at n=8..14; no circuit-side analog has ever been observed. All mapping
  lines above are structural readings of PROOFS, not observations of DATA. This is
  the run-240 caveat restated per technique.
- G2. THE NATURAL-PROOFS BOUNDARY: Razborov-Rudich 1994 ("Natural Proofs", JCSS
  49(4), 1994) shows that any efficiently-computable "natural property" (a
  property satisfiable by a random function and computable from a small circuit's
  truth table) cannot separate standard circuit classes unless factoring-type
  assumptions fail. The program's signature-hunting is, on the circuit substrate,
  a hunt for exactly such a property. HONEST STATEMENT: the layer-3 pattern-hunt
  must either (i) target non-natural use (properties read off RESTRICTED models,
  as the surveyed methods all do), or (ii) live on the explicit-function side
  (where the toy ladder already sits). This survey flags the boundary; no
  conclusion is drawn from it.
- G3. THE FAMILY-ARC HAS NO TOOLKIT ANALOG: across all six techniques, only
  Nechiporuk's census (1(c)) touches family-shape, and it has no ordering
  dynamics. The record's family-entry arc (S1) is the signature element with the
  LEAST support in the known toolkit — the survey's own falsifier-warning against
  over-committing S5.
- G4. THE STAGGERING IS MOSTLY GEOMETRY: the graded exponents of 1(a)/(f) produce
  sequences that look staggered but are powers of the same root; the record's
  fractional/integral alternation is a DIFFERENT kind of sequence. The survey
  records this as a discriminating question, not a match.
- G5. THE ONE CONJECTURE IN THE TOOLKIT: the closest shape-match (KRW, 1(e)) is
  open. Any claim that the program's ladder "matches" composition must carry the
  open status of KRW with it.

---

## 4. THE LAYER-3 TEST CHECKLIST (what an observation would look like)

Per run 241's test-charter, each item is a concrete, small, falsifiable probe —
all tagged HYPOTHESIS, none claiming a result:

- T1 (gate-elimination island-hunt): compute the per-variable yield sequence on
  small-n elimination instances (n <= 14, brute force); test for a low-yield
  interior zone whose start scales with n (S4's circuit-side analog). Falsifier:
  yield sequences flat or start-scaling absent across two n.
- T2 (Neciporuk arc-hunt): order the restricted-sub-function families P_i under a
  canonical group-ordering on several explicit functions; test whether the
  family-census has a stable entry-order across instance sizes (S1's first-ever
  circuit-side probe). Falsifier: order unstable across sizes.
- T3 (switching-lemma two-track read): re-derive the bottom-vs-upper parameter
  split as a two-track transcription and test whether the bottom-layer parameter
  band shows fractional/integral alternation in term-width after restriction
  (S2's probe). Falsifier: the width distribution is continuous/ungrouped.
- T4 (Barrington structure-hunt): read the commutator recursion for the
  record's two-track/track-law analogs — the one place where S5's
  structure-survives/size-does-not split is separately checkable on both sides.
- T5 (KRW-ladder audit): for the proven special-case compositions, verify whether
  the per-round accrual is exactly-1 (quantized) or lower-order-approximate —
  the discriminating fact between "same pattern as the toy's +1 track" and
  "merely additive-to-first-order".

---

## 5. STAMP

This file is the run-243 work-item (b), completed as a survey of known, cited
techniques with their argument-structures read honestly. Every technique is
standard (references given inline: Ajtai 1983; Furst-Saxe-Sipser 1984; Håstad 1986,
1998; Razborov 1985, 1987; Smolensky 1987; Alon-Boppana 1987; Nechiporuk 1966;
Paul 1977; Blum 1984; Andreev 1987; Khrapchenko 1971; Karchmer-Raz-Wigderson 1995;
Shannon 1949; Lupanov 1958; Barrington 1989; Razborov-Rudich 1994; Wegener 1987;
Jukna 2012; Beame 1991). Every signature-mapping is HYPOTHESIS. No P vs NP claim.
Circle unchanged.
