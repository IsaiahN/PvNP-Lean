# Q36a — THE DESIGN-TIME PACKING SEARCH COST (the asymmetry to classify)

Written 2026-12-08. Subagent pass executing Q36a (folded into Q36). Python
ground truth FIRST: `scripts/q36a_search.py` -> `q36a_search_out.json` (log
`q36a_search_py.log`, 182.6 s compute; every search run on the banked
instruments verbatim — `wf_v3_attempt.py` imported, `watson_n4_planted.py`
imported; every banked receipt reproduced as an anchor before any new
number). Banked artifacts consumed: `watson_q45_genaudit.md` (Run 876, the
barrier audit: the emission rule's scale efficiency scoped OUT of
naturalness and INTO the supply line), `watson_q28_discharge.md` (Run 875b:
the wall re-located to the packing-supply line, 2s+1 at the gate measure vs
s+1 at the literal), `watson_v3_attempt3.md` (Run 873b: the stage-1/stage-2
packing searches, the emission/verify data, the verifier's check POLY),
`watson_n4_planted.md` (Run 872e: the (s+1)-separated planting, the
mass-lemma hardness floor, 18/18 no shortfall), `watson_q34_supply.md` (the
gate-measure supply test: m = 9 exact, deficit d = 8 declared / 1 sharp, the
sharp re-pricing wit <= size+1 banked as a datum). This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO BUILDS (beyond
this one Python instrument). NO P=NP OR P!=NP CLAIM — the classification is
about the TOY's construction route; the filters remain filters.

---

## THE FIVE-LINE HEADER

```
DECIDES:     the cost class of the constructor's DESIGN-TIME SEARCH —
             choosing a packing configuration that dominates ALL circuits
             <= s(n) — against the verifier's already-banked POLY check
             (k + k^2 + (k+1), Run 874b). THE FINDING (per the sub-
             questions): (a) the design-time search is NOT the avoidance-
             shaped class — the domination check against the all-circuit
             family is NEVER performed at design time; it is discharged
             ONCE by landed theorems (forcedness + the size-free discharge
             + the mass lemma keyed to the demand), and the design loop
             contains NO quantifier over circuits; the design-time object
             is a SET-PACKING FEASIBILITY search (k >= demand pairwise-
             disjoint nonempty realized diffZ sets), NP-type (a claimed
             packing is poly-checkable). (b) the planted structure (Run
             872e) carries the domination BY CONSTRUCTION — the design
             never needs the packing to be maximal or checked against
             circuits, only well-formed (gD, poly) — the SOUNDNESS cost of
             design is ZERO (theorem-carried, measured 33 microseconds vs
             51 ms for the naive family check at toy); the SEARCH cost
             (finding the structure) is the open residue, measured tiny at
             toy (0.003 s planter / 0.010 s stage-1) and OPEN at scale.
             (c) THE CLASSIFICATION: the design-time search is the
             PACKING-FEASIBILITY CLASS — NP-type membership, exact-
             exponential at the declared exactness standard (the measured
             2^m growth curve), poly-status at scale OPEN — and NOT the
             avoidance-shaped class (the coNP question is retired from the
             design side by the landed theorems). Q36's ledger completes:
             supply line = design search (open, NP-type, measured tiny at
             toy) + soundness (free, theorem) + verification (poly, k +
             k^2 + (k+1)).
HOURS:       one session: the instrument (the banked searches timed on the
             toy carrier) + the analysis; 182.6 s compute, no builds.
PRIOR CASE:  Run 874b (the verifier's check k + k^2 + (k+1), family-size-
             independent, BARRIER-LEGAL); Run 875b/Q28 (the wall at the
             packing-supply line; the demand 2s+1; the discharge split —
             the independence leaf PROOF-SHAPED, the packed-cover leaf
             WITNESS-SHAPED); Run 873b (the stage-1/stage-2 searches as
             registered, node budget 10^7 declared); Run 872e (the
             structure-first plant, 18/18 no shortfall, the floor by the
             mass lemma); Q34 (the supply test: m = 9, the demand table,
             the sharp re-pricing wit <= size+1); the mass lemma L2-pack
             (run 809/873b) and the forcedness/discharge theorems (Q28 §2).
ANALOGUE:    the finding-hard/checking-easy/embedding-free asymmetry (VC-W3)
             completed at the DESIGN layer: the verifier's check is the
             banked poly leaf; the constructor's design search is the
             witness-shaped leaf (existential, poly-checkable candidates) —
             the same NP-type shape as every search inside E — while the
             AVOIDANCE shape (the coNP-flavored forall over circuits) sits
             at NEITHER layer per instance: it was paid once, at the lemma
             layer, as landed theorems (Q28 §3's "the forall is paid ONCE").
LIMIT:       toy scale (n = 16, one carrier, the (0,0) instance Attempt 3
             certified; one planter cell, the banked n10-s8 ladder row).
             The growth curve is the SAME exact DP at reduced universes
             m = 10..16 — a measured shape datum, not a scale
             generalization. The poly/exponential status of the design
             search at real scale is NAMED OPEN, not priced (the supply
             line is Q23's relocated gap; this pass classifies its shape,
             it does not discharge it). The planter's cost is measured at
             one cell with the banked greedy (its growth law unmeasured).
             No P vs NP claim in either direction — the classification is
             about the TOY's construction route; the filters remain
             filters.
```

---

## §0 THE KEYING (declared first — the frozen refuter honored)

The pre-registered refuter: **a search-cost claim without the keying
declared is UNPRICED.** Declared:

| item | value | source |
|---|---|---|
| budget measure | the fan-in-2 GATE count, size(C) <= s = 8 | the target's own keying (Run 875b) |
| demand, DECLARED | 2s+1 = 17 | wit(C) <= 2·size(C) (Run 875b) |
| demand, SHARP (datum, not a re-keying) | s+2 = 10 | wit(C) <= size(C)+1, exact (Q34 §4) |
| demand, LITERAL | s+1 = 9 | the cube literal measure (R.0.2, the toy's declared keying) |
| the structure object | diffZ(y) = {i : y(i) != z(i)}, y a D-reject | KEYING-INVARIANT (Q34 §1: forcedness by gate-cheap single-variable circuits + the size-free discharge — derived there, not relabeled) |
| the domination clause | k pairwise-disjoint nonempty diffZ sets force wit >= k for EVERY certifier; the budget line wit < k follows iff k >= demand(measure) | the mass lemma L2-pack (run 809/873b), INVOKED AS A THEOREM |

Two consequences the classification rests on, both already landed:

1. **The keying moves the DEMAND, not the search's object.** The design-time
   search hunts the same hypergraph {diffZ(y) : f(y) = 0, y != z} at every
   keying (Q34's keying-invariance finding); only the feasibility threshold
   k moves (17 / 10 / 9). So the search-cost class is keying-independent;
   the keying enters the COST QUESTION only through WHICH demands are even
   feasible on a given carrier (§4).
2. **The domination clause is a THEOREM over the packing's shape, not a
   check over the circuit family.** This is the load-bearing fact for
   sub-question (a): the design does not need to KNOW that its packing
   dominates all circuits by checking; it needs the packing to HAVE the
   shape (k disjoint nonempty diffZ sets at k >= demand), and the shape
   carries the domination by counting.

---

## §1 (a) IS THE DESIGN-TIME SEARCH POLY-TIME? — the avoidance question is
## not in the design loop

**The naive reading is wrong, and the corpus already proved it so.** The
prompt's worry: "the design must know the packing dominates ALL circuits —
the domination check against the all-circuit family is the coNP-shaped
question at design time." The banked record dissolves the worry in three
steps, each landed:

1. **FORCEDNESS (Q28 §2, receipts re-derived at the gate keying in Q34 §1):
   D_j ⊇ diffZ(y_j) is forced** by gate-cheap single-variable circuits
   (0-1 gates, always inside any budget). The designer has no choice to
   make about the structures — they are READ OFF the rejects, not designed.
   (Q34's refuter 4: any claimed designed structure other than a diffZ
   superset is dead on arrival.)
2. **THE DISCHARGE (Q28 §2, size-free): D_j = diffZ(y_j) separates ALL
   circuits of EVERY size** — a circuit blind to diffZ(y_j) reads identical
   projections at z and y_j and cannot disagree with the cover's labels.
   Two lines, no size hypothesis, no enumeration.
3. **THE BUDGET LINE (the mass lemma, measure-keyed): k disjoint nonempty
   diffZ sets force wit >= k** for every certifier — counting, three lines,
   invoked and never re-expanded (R.0.1's law). With k >= demand(measure),
   every budgeted circuit misses the budget line, so no budgeted circuit is
   correct on the cover. DOMINATION COMPLETE, over ALL circuits, with NO
   circuit quantified over at design time.

So the answer to "does the design need to solve the avoidance problem during
design?": **NO — by construction of the landed theorems, not by fiat.** The
design-time knowledge requirement is not "this packing dominates all
circuits" (a forall); it is "this packing has k disjoint nonempty diffZ sets
and k >= the declared demand" (a shape condition, poly-checkable). The
avoidance-shaped question was already answered ONCE, at the lemma layer
(Run 874b + Q28 §3: "the forall is paid ONCE at the lemma layer, in two
landed theorems"). A future construction route that re-expands the forall
per design (a per-design domination check against the circuit family) is
TRAP A — the falsifier's pre-registered letter, and Q45's audit already
classified such a move as the thing the route must never contain.

**What the design-time search actually is (the measured object).** With
domination theorem-carried, the design-time requirement reduces to:

> FIND k >= demand(measure) pairwise-disjoint NONEMPTY difference sets, each
> realized by a D-reject of the carrier — the SET-PACKING FEASIBILITY
> problem in the D-reject hypergraph.

That is an EXISTENTIAL search whose candidates are poly-checkable (the k +
k^2 structural checks: measured **0.000033 s** at k = 9 on the toy carrier —
9 nonemptiness + 36 disjointness mask comparisons, then the lemma invoked).
It contains NO quantifier over circuits, NO truth-table property test of an
externally-given function, and no step whose input is anything but the
constructor's own carrier table. Its membership is the NP-type (witness-
shaped), not the coNP-type — which is exactly the asymmetry the prompt
asked to classify: **the asymmetry is REAL but it is not avoidance-shaped;
it is the finding-hard/checking-easy asymmetry (VC-W3's), with the
avoidance shape retired from BOTH sides.**

**Is the feasibility search poly? The measured answer at the toy: the cost
is FORM-DEPENDENT and small; at the exactness standard it is exponential in
n; poly-status at scale is OPEN.** The timed ledger (this pass, the toy
carrier `1011100111010011`, n = 16, S = 8):

| the design-time search form | measured cost | notes |
|---|---|---|
| **STAGE 1** — the structured exact subset-DP over the R-restricted universe (the route that FIRED: 85/85 Attempt-3 emissions) | **0.010 s** | 1,024 states (2^(n−\|I\|) = 2^10, \|I\| = 6), 167 realized R-restricted masks, gR = 3, k = 9 exact |
| **STAGE 2** — the declared generic fallback: the lex-first 9-packing over ALL D-rejects, exact DFS, node budget 10^7 | **179.6 s** (359,047 nodes, NOT exhausted, found k = 9) | the SAME carrier, the SAME answer, ~18,000× stage-1's cost — the cost is the SEARCH FORM's, not the problem's |
| the exact MAXIMALITY DP (all 2^16 states over the 11 minimal masks) | 0.019 s | the POSITIVE branch: nu = 9 (Q34's receipt reproduced) |
| the pruned DFS exhaustion (the NEGATIVE branch) | 0.000 s | proves NO 10th structure exists — complete, on the toy's 11-mask collapsed hypergraph |
| the carrier-table build (2^16 f_n evaluations) | 0.25 s | the constructor's step 4, the design's substrate |
| the naive family domination check (2^16 subsets × 11 masks) | 0.051 s | what a design that CHECKED domination would pay at the toy's cube class — **family-size-dependent** (at scale: every circuit <= s(n), an unbounded family — this is the row that has no scale bound, which is why it is not in the design) |
| the mass-lemma discharge on the landed packing | 0.000033 s | **family-free** — the design's ACTUAL domination cost |

The growth curve (the same exact DP at reduced universes, the toy's own
hypergraph projected to the m lowest positions):

| m | states | projected minimal masks | nu | seconds |
|---|---|---|---|---|
| 10 | 1,024 | 7 | 5 | 0.000 |
| 12 | 4,096 | 9 | 7 | 0.001 |
| 14 | 16,384 | 9 | 7 | 0.005 |
| 16 | 65,536 | 11 | 9 | 0.020 |

The DP's cost tracks 2^m × \|masks\|: **the exact search's exponential face
in n is real and measured** — at scale, the exact-DP form is 2^n-scale and
is NOT poly. Two honest qualifiers keep the classification from being
"exponential, full stop": (i) the constructor needs only FEASIBILITY at the
demand, not maximality — the toy's actual route (stage 1) never computed nu,
it computed g(R) on a restricted universe and stopped at the first k >= 9;
(ii) the toy's hypergraph COLLAPSES to 11 minimal masks (Q34's finding) —
the flatness is the toy's own structure, not a theorem about scale. The
honest name for the class is therefore neither "poly" nor "exponential":
it is the packing-feasibility class, exact-exponential at the declared
exactness standard, with its poly-status at scale the named open (the
supply line).

---

## §2 (b) DOES THE PLANTED STRUCTURE REDUCE IT TO POLY? — the soundness cost
## goes to zero; the search cost stays the open residue

**What planting removes: the soundness cost, entirely.** Run 872e's
structure-first plant selects the (s+1)-separated packing FIRST and
generates the family at matched density; the hardness floor (min-DNF >=
s+1; the packing form's L2-pack: k disjoint diffZ sets force wit >= k)
follows BY THEOREM. The planted packing's domination of all circuits is
therefore carried BY CONSTRUCTION — **the packing's difference structures
separate all circuits because the mass lemma says any certifier must hit
all k disjoint sets; there is nothing to check.** The only poly check the
plant needs is the structure's WELL-FORMEDNESS (gD: every pair's minimal
co-cube contains a planted OFF point — the packing claim verified, not
asserted): measured **0.000041 s** (36 pairs) at the banked n10-s8 cell.
Compare the naive alternative — a design that verifies its packing by
checking the NO side against the family — whose toy cost was 0.051 s on a
2^16 cube family and whose scale cost is UNBOUNDED (the family is every
circuit <= s(n)). The ratio at the toy is ~1,500× and grows with the
family; the mass-lemma route is family-free at every scale. **The
avoidance-shaped cost is not reduced by planting; it is ABSENT from
planting** — there was never a check to make cheaper.

**What planting does NOT remove: the search cost, which is now a
FEASIBILITY search whose scale law is open.** The planter's measured
design-time cost at the banked n10-s8 cell (bar s+1 = 9, blocker budget
k_off = 21):

| the planter's step | measured cost | notes |
|---|---|---|
| `best_structure` (lex seeds, greedy cheapest-fit growth, first-success stop) | **0.003 s** | reached \|P\| = 9 = the bar, 6 blockers; the structure-first search never needed backtracking search at this cell |
| the gD poly re-verification | 0.000041 s | the packing claim, verified pairwise |
| the exact blocker-cover MILP (normalization) | 0.035 s | the frozen recipe's exact cover; scipy milp |

Run 872e's verdict stands as the existence half of the answer: **no
shortfall at 18/18 matched cells** — the (s+1)-packing plants at every
measured density, so at toy scale the planted route's design-time cost is
measured POLY-SMALL and its soundness is theorem-carried. But the 18/18 is
a measurement at n ∈ {8, 10}, not a theorem about n; the planter's growth
law (greedy first-success over the ON census, with the blocker-budget
coupling) is unmeasured at scale, and the structure must remain THE TOY'S
OWN (Run 872e's own scope note (i)).

**The precise form of (b)'s answer.** The planted structure reduces the
design-time problem from "design a packing that DOMINATES ALL CIRCUITS"
(which, read naively, names the avoidance problem) to "plant a k-separated
structure at matched density, with k >= the declared demand" (whose
domination is a theorem and whose well-formedness is poly-checkable). That
is the reduction the question asked for, and it is real. What it does not
do is prove the SEARCH poly at scale: the search for the structure is the
packing-feasibility class of §1, and its poly status there is the same open
object. The honest ledger line: **planting converts the design-time
SOUNDNESS cost from avoidance-shaped (unbounded) to ZERO (theorem-carried),
and leaves the design-time SEARCH cost as the supply line's open residue —
NP-type, measured poly-small at every toy cell tried.**

---

## §3 (c) THE CLASSIFICATION — named, with the keying carried

**THE DESIGN-TIME SEARCH'S COST CLASS: THE PACKING-FEASIBILITY CLASS —
NP-type membership (a claimed packing is poly-checkable: k nonemptiness +
k^2 disjointness, then the mass lemma invoked), exact-exponential at the
declared exactness standard (the 2^m growth curve, measured), poly-status
at scale OPEN — and NOT the avoidance-shaped class.** Per the prompt's
menu (poly / exponential / the avoidance-shaped class / open), the
classification is the honest split the menu anticipates:

- **NOT the avoidance-shaped class** — this is the FINDING, and it is not a
  hedge: the coNP-shaped question (does the packing dominate ALL circuits?)
  is discharged ONCE by landed theorems (forcedness + the size-free
  discharge + the measure-keyed mass lemma) and never enters the design
  loop. The measured face: the naive family check is family-size-dependent
  (0.051 s on a 2^16 family at toy; unbounded at scale); the mass-lemma
  discharge is family-free (0.000033 s, and O(k^2) at every scale). Any
  future route that puts a per-design forall over circuits back into the
  loop is TRAP A and dies — the falsifier's letter, now with the design-
  time face named.
- **NOT named poly at scale** — the exact forms are 2^n-scale (the growth
  curve); the toy's poly-small costs (0.010 s stage-1, 0.003 s planter)
  ride on the toy's own structure (the collapsed 11-mask hypergraph; the
  R-restricted universe 2^(n−\|I\|); the greedy's first-success), none of
  which is a theorem about scale. The scale efficiency of the emission
  rule was already scoped OUT of naturalness and INTO the supply line
  (Run 876); this pass is that scoping's first classification, and it
  names the open.
- **NOT named exponential-unavoidable** — the constructor needs feasibility
  at the demand, not maximality (measured: the toy's route never computed
  nu; the negative branch's cost is the maximality proof's, not the
  emission's); and the planted route's structure-first greedy is a
  different form from the exact DP, with a different (open) law. The
  179.6 s stage-2 datum is the warning: the GENERIC exact harvest at the
  same carrier cost ~18,000× the structured form for the same answer —
  the design search's cost is dominated by the SEARCH FORM, so a cost
  claim must name the form (refuter 4 below).

**The one-sentence classification:** *the constructor's design-time search
is a set-packing FEASIBILITY search over the keying-invariant D-reject
hypergraph at the measure-keyed demand k >= demand(measure) — NP-type,
exact-exponential at the declared exactness standard, poly-status at scale
OPEN (the supply line) — whose domination burden is carried by the landed
theorems at ZERO design-time cost, so the avoidance-shaped class is empty
on the design side, and the asymmetry to classify is the finding-hard /
checking-easy asymmetry completed at the design layer, not a coNP
residue.*

---

## §4 WHAT IT MEANS FOR Q36 — the cost ledger's completion

Q36's supply problem now has its three cost rows priced at their classes:

| row | cost | class | source |
|---|---|---|---|
| the design-time SOUNDNESS (the domination) | **FREE** — the mass lemma + forcedness + the size-free discharge, invoked as theorems | the lemma layer, paid once (Run 874b/Q28) | this pass §1, measured 0.000033 s vs the family check's 0.051 s |
| the design-time SEARCH (the packing supply) | measured poly-small at every toy cell (0.010 s stage-1; 0.003 s planter); **OPEN at scale** | the packing-feasibility class (NP-type, exact-exponential at the exactness standard) | this pass §1-§2 |
| the verification | **POLY, family-free**: k + k^2 + (k+1) | banked (Run 874b), reproduced | Q34's anchors |

**The ledger's completion has one substantive consequence: the supply
line's difficulty is ENTIRELY in the second row — the existence and the
search cost of the packing at the declared demand — and NOT in any
avoidance-shaped residue.** The toy's own demand table (reproduced and
extended this pass):

| measure | demand | exists on the toy's (0,0) carrier? |
|---|---|---|
| literal/read (R.0.2) | s+1 = 9 | YES — the landed packing meets it exactly (Q7-tight, nu = 9) |
| gate, sharp re-pricing (Q34 datum, wit <= size+1) | s+2 = 10 | **NO — proven absent** (the negative branch, complete); deficit 1 |
| gate, declared (Run 875b, wit <= 2·size) | 2s+1 = 17 | NO — impossible a fortiori (nu = 9; the universe bound 16 < 17 at n = 16) |

So the design-time search at the DECLARED gate demand on the toy's carrier
is not merely expensive — it is INFEASIBLE (Q34's deficit d = 8, the first
measured supply deficit at the target's keying). The cost class of §3 is
therefore the class of the search WHERE THE PACKING EXISTS; where the
demand exceeds the carrier's supply ceiling, the search's cost class is
moot and the DESIGN's real problem moves one level up — to selecting a
carrier (the co-design layer, E2's lever) or a window (Q35's curve) where
the demand is feasible. That is Q36's full shape: **the supply problem is
feasibility-at-the-declared-demand under the measure keying; its cost
class is the packing-feasibility class; its soundness is free; its
verification is poly; its open part is the search's scale law and the
deficit's remedy, both named (Q35 inherits d = 8 and the decomposition
1 + 7).**

---

## The refuters (pre-registered; the first honored)

1. **The keying refuter (frozen by the prompt — HONORED).** The keying is
   declared FIRST (§0): the demand under all three measures (17 declared /
   10 sharp / 9 literal), the structure object's keying-invariance (Q34's
   derivation), and the domination clause's measure-keyed form. Every cost
   number in this file is priced against a named demand.
2. **The avoidance refuter.** Any claim that the design-time search must
   check domination against the all-circuit family (Trap A's design-time
   face) is met by the landed theorems: forcedness (gate-cheap circuits),
   the size-free discharge, the measure-keyed mass lemma. A route that
   re-expands the forall per design is TRAP A and dies. (The measured
   contrast is banked: the family check scales with the family; the mass
   discharge does not.)
3. **The maximality refuter.** Any claim that the design must compute the
   maximum packing nu is mispriced: the constructor needs FEASIBILITY at
   the demand, not maximality (the toy's route never computed nu; the
   85/85 emissions ran at stage 1 on a restricted universe). A cost claim
   priced against nu-computation prices the wrong problem.
4. **The form refuter.** Any search-cost claim must name the SEARCH FORM:
   at the same carrier and the same answer, the generic exact harvest
   (stage 2) measured 179.6 s / 359,047 nodes while the structured
   restricted DP (stage 1) measured 0.010 s — an ~18,000× form gap on the
   same problem. An unqualified "the packing search costs X" is unpriced
   twice over (once by the keying refuter, once by this).

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters. This pass
does not construct any real-scale packed cover, does not discharge
REMAINING_TARGET_WORK §5.1's obstacle, does not re-key the frozen stack
(the declared 2s+1 demand stands; the sharp s+2 arithmetic remains a
banked datum), and does not prove the design search poly or exponential at
scale — the class is NAMED (the packing-feasibility class, NP-type), the
toy costs are MEASURED, and the scale law is the supply line's open
object, now with its shape classified and its avoidance residue retired.
The 39,203-candidate walk's cost is measured as the toy-scale datum
(0.766 s) with its side named: it is the VERIFICATION-side exhaustive
budget instrument's receipt, not a design-time cost — the design-time
walk's analog (stage 2's generic harvest) is the 179.6 s row, and the
design-time route that fired (stage 1) is the 0.010 s row. Prior cases:
the closed verification leaf Run 874b; the open supply leaf Run 873b +
Run 872e + Q34; this file adds the design-time search's cost class.
TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).
Circle.

---

## THE SUMMARY

- **THE KEYING (declared first)**: the fan-in-2 gate measure at s = 8;
  demand 2s+1 = 17 declared, s+2 = 10 sharp (banked datum), s+1 = 9
  literal; the structure object (the D-reject diffZ hypergraph) is
  keying-invariant; the domination clause is the mass lemma at k >=
  demand(measure).
- **(a) NOT POLY-PROVEN, NOT AVOIDANCE-SHAPED**: the design-time search
  contains no quantifier over circuits — the domination is discharged once
  by landed theorems; the design-time object is a set-packing feasibility
  search (NP-type, poly-checkable witnesses). Measured at the toy: the
  route that fired 0.010 s; the generic fallback 179.6 s (359,047 nodes);
  the exact maximality proof's two branches 0.019 s / 0.000 s; the naive
  family domination check 0.051 s (family-size-dependent — the row with no
  scale bound); the mass-lemma discharge 0.000033 s (family-free). The
  growth curve measures the exact DP's 2^m face (0.000 → 0.020 s over
  m = 10..16).
- **(b) THE PLANT REDUCES THE SOUNDNESS COST TO ZERO, NOT THE SEARCH TO
  POLY**: the planted structure's domination is carried BY CONSTRUCTION
  (the mass lemma); the only poly check is well-formedness (gD, 0.000041
  s); the planter's search cost at the banked cell is 0.003 s (+0.035 s
  MILP normalization), 18/18 no shortfall at toy — but the planter's
  growth law is unmeasured at scale, and that residue IS the supply line.
- **(c) THE CLASSIFICATION**: the packing-feasibility class — NP-type,
  exact-exponential at the declared exactness standard, poly-status at
  scale OPEN; NOT the avoidance-shaped class (retired from the design side
  by the theorems; Trap A at the design-time face pre-registered).
- **Q36's LEDGER**: soundness FREE (theorems) + search OPEN (packing-
  feasibility, measured poly-small at toy, infeasible on the toy carrier
  at the declared gate demand per Q34's d = 8) + verification POLY (k +
  k^2 + (k+1)). The supply problem's entire difficulty sits in the search
  row's existence and scale law; Q35 inherits the deficit and the
  decomposition.

Run artifacts: `scripts/q36a_search.py` -> `q36a_search_out.json`,
`q36a_search_py.log`. NO BUILDS beyond this one Python instrument (the
banked instruments consumed verbatim, imported not reimplemented). NO
P=NP OR P!=NP CLAIM — the classification is about the TOY's construction
route; the filters remain filters. This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). Circle.
