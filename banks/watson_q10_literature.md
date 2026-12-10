# WATSON Q10 — THE LITERATURE SWEEP (the SEARCHED-before-INWARD gate, step 7)

(Question-corpus pass, 2026-12-07, per the agent instruction set §3 CATEGORY 4 Q10.
One pass, cite everything. THE QUESTION: DNF-size lower bounds for explicit functions —
the state of the art; prior art on "DNF size of SAT"; the toy's SAT_n-on-encodings
function vs the standard SAT function; and — the decisive gate — DOES THE GENERAL-s STEP
(THE UNIFORM-IN-(n,s) ANTICHECKER GENERATOR FOR THE PADDED-SAT FUNCTION) EXIST IN THE
LITERATURE UNDER ANOTHER NAME? NO P=NP or P!=NP claim anywhere — this is the literature's
map, not the theory's verdict. Every claim carries its paper, result, and year.)

---

## PASS 1 — DNF-size lower bounds for explicit functions: the state of the art

- **The general scales.** Every n-variable Boolean function has a DNF of size ≤ 2^n (one
  minterm per ON row) and width ≤ n (O'Donnell, *Analysis of Boolean Functions*, ch. 4,
  2014; Jukna, *Boolean Function Complexity*, 2012 — the minterm-DNF recurrence 1.1).
  For RANDOM functions the optimal DNF size is (K + o(1))·2^n/(n·log log n), 1 ≤ K ≤
  1.54169 — the Korshunov–Kuznetsov theorem (Korshunov 1983; Kuznetsov 1983, as cited in
  Blais–Tan, ECCC TR13-051, 2013). Trivial exactness datum: PARITY requires 2^(n−1) terms
  of width n (Jukna 2012 §1.1; O'Donnell 2014 — the width argument is the textbook one).
- **Explicit exact-size lower bounds beyond parity.** The studied list: DNF-of-parities
  (Jukna, CPC 2006: 2^Ω(n) for explicit functions in OR∘AND∘XOR; Cohen–Shinkar, ECCC
  TR14-099, 2014: affine dispersers give DNF_⊕ ≥ 2^{n−2k} — 2^{n−n^{o(1)}} explicit via
  Shaltiel's dispersers; inner product: DNF_⊕(IP) = 2^{n/2} − 1, exact); the top-down
  technique beyond DNF∘Xor for middle slice, inner product, affine dispersers
  (Riazanov–Sofronova–Sokolov, ITCS 2026 / ECCC TR25-024). The field's standing barrier:
  for depth-3 AC0, explicit lower bounds are stuck at 2^Ω(√n) and "breaking through the
  √n barrier in the exponent for any explicit function is a major open question"
  (Riazanov–Sofronova–Sokolov 2026, introduction).
- **Approximating DNFs.** O'Donnell–Wimmer (2011): majority needs DNF size 2^{Θ_ε(√n)}
  for ε-approximation, with an explicit monotone function whose ε-approximating DNFs
  need 2^Ω(n/log n); Blais–Håstad–Servedio–Tan (ICALP 2014): every monotone f is
  ε-approximated (one-sided) by a DNF of size 2^{n−Ω_ε(√n)}; Blais–Tan (ECCC TR13-051,
  2013): every Boolean function is ε-approximated by a DNF of size O_ε(2^n/log n).
- **Representation-blowup.** Wegener (BRICS RS-03-45, 2003): dnfsize(m, n) for functions
  with CNF size ≤ m is 2^{n−Θ(n/log(m/n))} — the CNF↔DNF blowup scale.
- **Shrinkage.** Rossman (ITCS 2021): the expected shrinkage of DNF size under p-random
  restrictions, all p.
- **The exact-minimum-DNF computation literature.** The minimum-DNF problem is the
  classical logic-minimization problem — computationally hard, with multiple minimal DNFs
  per function (Crama–Hammer, *Boolean Functions: Theory, Algorithms and Applications*,
  Cambridge 2011, ch. 3: "minimizing the DNF form ... is considered a computational
  difficult problem and there can be multiple such minimum DNF representations"; the
  complexity depends on the input representation — truth table vs expression, §156).
  **The toy's tau(n)-as-a-value question (the DNF size of the toy's own function family)
  is not a named problem here** — the literature measures the minimization PROBLEM's
  hardness, not specific families' exact size values.

## PASS 2 — "DNF size of the SAT function": the toy's function vs the standard object

- The standard SAT_n-as-a-Boolean-function object does NOT appear in the DNF-size
  literature: the searches surface the SAT language's complexity (the standard lecture
  material: SAT ∈ NP via the NTM definition; the truth-table method is exponential) and
  the general DNF machinery above — no named result on the DNF complexity of the
  "satisfiability" Boolean function on n variables (whose ON set would be the satisfying
  assignments of an encoded formula).
- **The toy's function is a DIFFERENT object**: SAT_n-on-encodings over the dense padded
  decoding — the input is an n-bit row of the padded binary formula encoding; the output
  is whether the decoded formula is satisfiable; failed decodes are false
  (Statement.lean's satOfBits chain). Its DNF budget s asks whether THAT function is
  an s-term DNF; the antichecker A_s is a set of rows killing every s-term DNF.
- **The honest finding**: the toy's SAT_n-on-encodings family's exact DNF-size values
  (the landed tau: 3 at n=7, 6 at n=8, 13 at n=10, with the strata structure between)
  are NOT a named literature object. The nearest named neighbors: the exact-minimum-DNF
  computation literature (above) and the CNF↔DNF blowup literature (Wegener 2003). The
  toy's function family is its own measurement window; the record's tau data is
  ground-truth-derived, not literature-derivable.

## PASS 3 — certificate complexity and fooling sets (the Q7 thread's grounding)

- The certificate-complexity literature studies the FUNCTION's OWN certificates
  (Ambainis–Prūsis, ECCC TR14-027, 2014: the tight C_1(f) ≥ (3/2)·bs_0(f)/s_0(f) − 1/2
  in terms of block sensitivity and sensitivity, resolving the Kenyon–Kutin bound's
  optimality; the Nisan–Szegedy sensitivity-vs-block-sensitivity program). This is the
  input-wise certificate measure — NOT the antichecker object (the antichecker is a set
  of inputs witnessing CLASS-wide failure, not a per-input certificate).
- **The teaching/unrealizable-sample literature is the conceptual neighbor**: a set of
  labeled examples realized by NO concept in the class is the negative of a teaching set
  (Samei–Semukhin–Yang–Zilles, TCS 2013: Sauer's bound for recursive teaching
  dimension — "A set S of labeled examples is a teaching set for a concept c in a class
  C if c is the only concept from C which is consistent with S"). The toy's A_s IS an
  unrealizable labeled sample for the s-term-DNF concept class. **The pricing anchor**:
  the consistency problem for k-term DNF is NP-hard — Pitt–Valiant (1988, "computational
  limitations on learning from examples": 2-term DNF consistency hardness) and
  Kearns–Schapire–Sellie (1994), as restated in Alekhnovich–Braverman–Feldman–Klivans–
  Pitassi (FOCS 2007, "The complexity of properly learning simple concept classes":
  proper PAC learning of DNF hardness; also the standard text, Shalev-Shwartz–Ben-David
  2014 §8.2.4: 3-term-DNF ERM is NP-hard even in the realizable case). **The toy's A_s
  is therefore an explicit small NO-instance of a known-NP-hard problem** — a bridge
  the Q7 cover-number framing can use.
- **A methodological sibling (cited for the practice)**: the TSmin census paper
  (ideosphere.ai preprint, 2026: "Best-case teaching dimension against VC dimension on
  at most five points") kernel-verifies its witness classes **in Lean 4 against Mathlib
  by kernel reduction** — the toy's certification practice has an external precedent.
- The fooling-set/biclique-cover thread (communication complexity) is the incidence
  structure's cover-number home — the exact formal bridge is Q7's open task; the sweep
  found the technique families but no direct antichecker-for-DNF result.

## PASS 4 — the Håstad switching lemma (the Q8 thread: is the general-s step an instance?)

- The switching lemma (Ajtai 1983; Furst–Saxe–Sipser 1984; Yao 1985; Håstad 1986, with
  the Razborov canonical-decision-tree proof standard in the courses: a width-w DNF
  under a p-random restriction collapses to a decision tree of depth d except with
  probability (5pw)^d) yields the AC0 depth lower bounds: PARITY needs size
  2^Ω(n^{1/(d−1)}) in depth d (Håstad 1986, optimal).
- **The shape comparison**: the switching lemma is a PROBABILISTIC-EXISTENCE statement
  about RESTRICTIONS (some restriction simplifies all small-width DNFs) — the standard
  route to lower bounds via restriction-then-decision-tree. The toy's antichecker is a
  FIXED EXPLICIT SMALL SET killing ALL s-term DNFs via a mass argument (the union bound
  over the ON/OFF incidence structure) — a different shape: no restriction, no
  probability, one certificate. The known corollaries do not name the toy's object.
- **The Q8 assessment (the sweep's verdict for this thread)**: the general-s step is
  NOT an instance of the switching machinery under its known corollaries; the import
  probe (one bounded pass, Q8's own discipline) remains unexecuted — the sweep found no
  result that would make the antichecker generator a corollary of the lemma.

## PASS 5 — the Sipser functions (the Q9 thread: the highest-prior import candidate)

- The Sipser functions (Sipser 1983's construction, named in the field; Håstad 1986's
  near-optimal separation; the survey Rossman–Servedio–Tan, STOC 2015, §2): depth-(k+1)
  read-once monotone formulas with alternating AND/OR layers of fan-in n^{1/(k+1)},
  requiring depth-k circuits of size exp(n^{Ω(1/k)}) (Håstad 1986, Theorem 2's form as
  surveyed). Recent structural work: Li–Mossel (arXiv 2502.05073, 2025–26: noise
  sensitivity and learning lower bounds for hierarchical functions — "recursive
  constructions, i.e., Sipser functions, provide the best results in circuit lower
  bounds for circuits with AND, OR and NOT gates").
- **For the toy's DNF-size question**: the depth-3 Sipser function's depth-2 (DNF) size
  inherits the k=2 layer of Håstad's separation — an explicit-function DNF-size lower
  bound of exp(Ω(√n)) form — a DIFFERENT function family than the toy's (the padded
  encoding's SAT_n) and a DIFFERENT proof shape (the depth hierarchy vs the toy's
  cover-number mass argument). The import probe (does the Sipser layered construction
  PORT to the padded encoding as an antichecker generator?) remains Q9's open task —
  the sweep confirms the candidate's standing (the field's own explicit hard functions
  for weak formula classes) but finds no antichecker-generator result.

## PASS 6 — "antichecker": THE TERM AND TECHNIQUE EXIST IN THE LITERATURE

This is the sweep's decisive finding, with four anchors:

1. **Lipton–Young 1994** (as cited throughout the magnification literature: "On the
   complexity of ..." — the origin of the technique): whenever f : {0,1}^n → {0,1} is
   hard for circuits of size poly(s(n)), there is a set S_n of poly(s(n)) n-bit strings
   such that each s(n)-size circuit fails to compute f on some input from the
   "anti-checking" set S_n — the existence theorem via min-max theory (Oliveira–Pich–
   Santhanam, Theory of Computing 17(11), 2021, §1.2 and its [LY94] references).
2. **Krajíček 2017** (ECCC TR17-144, "Feasibly constructive proofs of succinct weak
   circuit lower bounds", Definition 4.11): "An antichecker is a sequence A = (A_n) of
   subsets A_n ⊆ [0, 2^n). It is polynomially bounded if |A_n| ≤ n^{O(1)}" — used to
   define SUCCINCT tautologies expressing circuit lower bounds (the lower-bound
   disjunction restricted to a small subdisjunction — the antichecker as the witness
   that makes the lower-bound formula short).
3. **McKenzie–Pich** (proof-complexity hardness magnification, [MP17] in OPS's
   references — "anti-checkers were first employed for hardness magnification in the
   context of proof complexity", OPS 2021 §1.2).
4. **Oliveira–Pich–Santhanam** (CCC 2019; ECCC TR18-158 rev. 1; Theory of Computing
   17(11):1–38, 2021): the Anti-Checker Lemma (Lemma 4.1: under NP ⊆ Circuit[poly],
   anti-checkers of bounded size for functions requiring circuits of size 2^{o(n)} can
   be produced by circuits of size 2^{n+O(βn)} — almost-linear in the truth table) and
   the Anti-Checker Hypothesis (§4.3: a small collection Y of sets Y_i ⊆ {0,1}^n, each
   of size 2^{n^{1−ε}}, such that every hard-enough f has some Y_i as an antichecker
   against size-2^{n^λ}/10n circuits — whose truth would imply unconditional lower
   bounds via Succinct MCSP; proved unconditionally for average-case-hard f).

**The record already knows this corridor**: the instruction set's own premise section
prices the OPS pair (the E-hardness premise = Condition I; the EF corridor = Condition
II), and the record's Q7 framing names "the antichecker is a cover-number certificate
for that incidence structure". The sweep's contribution: the TERM's full genealogy
(Lipton–Young 1994 → McKenzie–Pich → Krajíček 2017's definition → OPS 2019/2021) and
the precise location of the toy's object within it.

## PASS 7 — the technique under other names: unrealizable samples and hitting sets

- **The learning-theory name**: the toy's A_s is an explicit small UNREALIZABLE LABELED
  SAMPLE for the s-term-DNF concept class — the consistency problem's NO-instance. The
  consistency problem for k-term DNF is NP-hard (Pitt–Valiant 1988; Kearns–Schapire–
  Sellie 1994; Alekhnovich–Braverman–Feldman–Klivans–Pitassi 2007 — which also develops
  the automatizability↔learnability connection and the 2^{Õ(√(n log s))}-time
  proper-learning algorithm for size-s DNF). No named GENERATOR of small unrealizable
  samples for DNF classes was found — the sample-complexity literature bounds the SIZE
  of samples needed statistically (the standard ERM sample bounds), not the explicit
  small-sample constructions.
- **The hitting-set framing**: the antichecker A_s is a hitting set for the family
  {(D, y) : D an s-term DNF, y an input where D errs} — the same incidence-structure
  cover-number shape as the derandomization literature's hitting sets for AC0. The
  sweep found the framing natural but no result constructing small explicit hitting
  sets for DNF-classes of the toy's kind.
- **The subcube-structure literature** (the toy's ON/OFF geometry's home): Filmus–
  Hirsch–Ihringer–Kurz–Riazanov–Smal–Vinyals (arXiv 2212.14685, 2023: irreducible
  subcube partitions — Tarsi's lemma for subcube covers: every tight minimal subcube
  cover of {0,1}^n has size ≥ n+1; the (q−1)n+1 lower bound for q-ary tight minimal
  subcube covers). The neighbor confirms the subcube-cover lower-bound tradition but
  does not name the antichecker object.

## PASS 8 — the covering-LP thread (the Q3–Q4 grounding)

- **The LP-duality technique exists as the field's own lower-bound device**:
  Chistikov–Iván–Lubiw–Papatheodorou (STACS 2017, LIPIcs 66.23: "Fractional coverings,
  greedy coverings, and rectifier networks") — fractional coverings as the LP
  relaxation of set cover; the paper's lower bound on rectifier-network cost via
  feasible dual solutions ("we are not aware of any other lower bounds for rectifier
  networks that come from feasible solutions to the LP dual" — the dual-fitting
  tradition, with the standard reference to the method, Vazirani's approximation-
  algorithms text §9.4). The OR2/disjointness-matrix bounds (Jukna–Sergeev's open
  problem 7.3 improved to O(n^{1.17})).
- **The toy's dual certificates ARE this technique**: the record's mass arguments are
  feasible dual solutions (the weight-1/2 assignments with the load bound — the weak
  duality giving total > s·maxload), i.e., dual fitting on the (ON, OFF) incidence
  structure. The sweep confirms the technique's standing and its literature home;
  the strata's QUANTITATIVE structure (the integral→fractional transition at s=12,
  nu* = 12.5, the staggered pairs) is a datum the literature does not carry.
- The standard LP-duality teaching material (the covering/packing dual pair, e.g.
  the Cornell ORIE 6300 lecture 5, 2014; the Bonn online-cover notes 2018) confirms
  the primal-dual names (fractional covering ↔ fractional packing) under which the
  toy's framework maps onto the standard theory.

---

## THE VERDICT (the SEARCHED stamp for step 7)

**YES — the general-s step's OBJECT exists in the literature under another name.** The
object (a small set of inputs killing an entire small-computation class on a target
function) is the literature's **antichecker / anti-checking set**:

- **Lipton–Young 1994**: the existence theorem (min-max; poly(s)-size sets killing all
  s-size circuits, for s-hard f).
- **McKenzie–Pich** (proof-complexity magnification): the first magnification use.
- **Krajíček 2017** (ECCC TR17-144, Def 4.11): the antichecker's formal definition as a
  polynomially bounded sequence of input subsets, powering succinct lower-bound
  tautologies.
- **Oliveira–Pich–Santhanam 2019/2021** (ECCC TR18-158; Theory of Computing 17(11)):
  the Anti-Checker Lemma and the Anti-Checker Hypothesis — the field's own statement
  that a small collection of antichecker sets witnessing ALL hard functions is a
  hypothesis whose truth implies unconditional lower bounds.

**THE DELTA STATEMENT (the anchored-delta discipline) — what the toy's version adds:**

1. **The instrument**: the literature's anticheckers are for GENERAL CIRCUITS of a size
   budget; the toy's are for the DNF (term-count) instrument on the PADDED-SAT function
   (SAT_n-on-encodings) — a different instrument and a different target function.
2. **The construction status**: the literature's are EXISTENCE theorems (Lipton–Young's
   min-max; OPS's averaging/combinatorial-under-assumption); the toy's are EXPLICIT
   constructions with kernel-certified mass arguments (the dual-fitting certificates
   landed per instance — A5/A6/A7/Cert5 at n=8, A12w at n=10, the canonical 3-point set
   uniform in n).
3. **The quantified structure**: the toy carries the LP-dual strata data (the
   integral weights s=1..11, the fractional transition at s=12 with nu* = 12.5, the
   staggered pairs across four windows) — a measured datum absent from the literature.
4. **The uniform-in-(n,s) generator**: OPEN in both. The literature's nearest object is
   OPS's Anti-Checker Hypothesis — the EXISTENCE of a small collection of antichecker
   sets — not a closed-form generator; the toy's general-s question (the uniform
   antichecker generator for the padded-SAT function) is therefore NOT answered by the
   literature, but it is now SEARCHED: the mint proceeds with the antichecker name
   pre-existing, the genealogy cited (Lipton–Young → McKenzie–Pich → Krajíček → OPS),
   and the four deltas named.

**The secondary findings** (each with its own delta): (i) the toy's A_s is an explicit
small NO-instance of the NP-hard s-term-DNF consistency problem (Pitt–Valiant 1988;
ABFKP 2007) — the learning-theory bridge for Q7; (ii) the toy's tau(n)-as-a-value
question for the padded-SAT family is not a named literature problem (the nearest:
the exact-minimum-DNF computation literature, Crama–Hammer 2011 ch. 3, and the
CNF↔DNF blowup literature, Wegener 2003); (iii) the switching lemma (Håstad 1986) and
the Sipser functions (Sipser 1983; Håstad 1986; the RST 2015 survey) are the field's
depth/DNF machinery in a DIFFERENT shape — probabilistic-existence restrictions vs the
toy's explicit fixed certificates — and neither names the antichecker generator (the
Q8/Q9 import probes remain open under their own disciplines); (iv) the LP-dual/
dual-fitting technique (Chistikov et al. STACS 2017) is the literature home of the
toy's mass arguments, and the subcube-cover lower-bound tradition (Filmus et al.
2023; Tarsi's lemma) is the toy's ON/OFF geometry's neighborhood.

**The gate's outcome**: SEARCHED. The mint may proceed (step 7 satisfied) — with the
citation discipline above carried into the record, and with the honest note that the
toy's term "antichecker" is the LITERATURE's term, not a novel minting: the record's
novelty claim must be scoped to the deltas (the explicit kernel-certified constructions
at the DNF instrument, the quantified strata structure, the uniform-generator question),
never to the object's existence or the term.

NO P=NP OR P!=NP CLAIM. The literature's map, not the theory's verdict. Circle.
