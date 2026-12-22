# Loop tether_structure_01 — Tether dial/zoom applied recursively to the slot-(ii) remainder

DECIDES:     for each remaining blocker (A1 squared frontier-solving,
             A2 product telescope/BudOk, A3 clock-free Sharp<->Psi-v5,
             B1 lazy-general codings): is the next move a DIAL within
             the current stratum (name the exact parameter) or a ZOOM
             to a named stratum — and if a proposed test's DECIDES
             line is empty, it is rejected here, not run.
             If X -> we do A; if Y -> we do B; A = B -> don't run it.
HOURS:       one analysis room, records only; no Lean edit, no build
             (lean/lake processes of sister rooms were running at
             write time; nothing in this record needs a kernel pass).
PRIOR CASE:  REMAINING_TASKS.md A1/A2/A3/B1 (read first, per its own
             rules) as updated by loop_sqbound_26/27/28/29,
             loop_collapse_29/30/31, loop_clockfreephi_11-16,
             loop_bridgecoding_14-17, loop_bridgeequiv_02/03,
             loop_frontierport_01, loop_boundedquery_01 — all read
             in this room before any figure line was chosen.
ANALOGUE:    abstract interpretation (Cousot & Cousot, POPL 1977) for
             the envelope strata; amortised potential (Tarjan, SIAM
             J. Algebraic Discrete Methods 1985, via NIST DADS) for
             BudOk; structure-mapping (Gentner, Cognitive Science
             1983) for the living-system test. Opened this loop;
             quoted in WORLD below. Corroboration only.
LIMIT:       at 10^6 codes/inputs the structural constructions below
             (progAll, BudOk admissibility via stopSumB, essDepB2
             existence, depB2 determination) are forall-objects
             arguments whose cost tracks codeSize, not enumeration;
             the refuted dials (constant C in either Sharp<->Psi-v5
             direction, frozen betas, global prog surjectivity) stay
             refuted at every scale because they were refuted
             forall-C / at a fixed code. The one non-scaling item on
             file is the native sq1K64_table chunk (A5, untouched).

Scope labels, plain, used throughout: CLASSIFICATION VERDICT =
slot satisfiability by clock, minimum set, synthesis addendum 3,
full test. P VS NP VERDICT = kernel theorem settling the bridge-chain
terminal goal. No claim below is labelled with the other verdict's
scope, and no P=NP or P!=NP claim is made anywhere in this record.

## RESIDUAL (effect terms, stated before any frame — Fig 9)

In effect terms, not cause terms: the programme can execute every
constructor it has named (evalB/OEvalnQ on prec/rfind'/pair/comp, the
progAll coding, the BudOk budget, the depB2 determination) and can
price every named family it has tested (straight, cf4, pathpair
L<=3, nestedRfind, precqq, straightNest, precTower4, satCode), yet
it cannot yet produce, for arbitrary codes, the single explicit
bound that the CLASSIFICATION VERDICT's done-when lines demand —
Phi below gadget for all k>=k0 (squared), Phi^sharp(K) < altQ for
all codes (product) — nor, downstream, instantiate the bridge
betas for arbitrary Circ at non-existential fuel. The residual is
not "a proof is missing"; it is that three different accountings
of the same executions (coordinate prescription, visited-trajectory
charging, closed-envelope majorants) each work on the families
they were built for and do not yet compose into one bound for
arbitrary codes, while a fourth accounting (lazy coding) has just
closed universally. Where that residual lives, stratum by stratum,
is the question of this room.

## DOMAIN CENSUS (written before any figure line is chosen)

R (the residual relation): arity — it relates three things at once:
an arbitrary code, an arbitrary input pair (a,m) (or visited
trajectory), and a clock/bound form; no two of the three settle it
alone (a bound proved for named families does not transfer to
arbitrary codes; a coding proved exact does not price itself).
Symmetry — the two readings of one execution (what it computes vs
what it charges) are NOT interchangeable: Psi-v5 charges the
visited trajectory, Sharp charges a closed envelope, and both
directions of constant comparison between them are refuted
(loop_clockfreephi_15/16, kernel). Scale — step (one OEvalnQ
unfolding), cycle (one prec round / rfind search), level
(constructor nesting depth D), game (the whole clock verdict),
seat/lineage (the loop programme itself). The census below is at
level scale; dial/zoom recursion inside each domain goes one level
down again where the records demand it.

One line per domain (actors / currency / anchor), then partition-
or-union, then dependency order:

- D1 evaluator recursion stratum: actors = OCode constructors
  (prec/rfind'/pair/comp/succ/query/const) evaluated by OEvalnQ
  at fuel F, size s = codeSize, input pair (a,m,#) /
  currency = (output, query-count) pairs and fuel descent /
  anchor = kernel computation of OEvalnQ itself (tmCost actuals
  are banked by decide/eval, e.g. nestedRfind actual (K,3),
  loop_collapse_30/31).
- D2 clock-assignment stratum: actors = clock formulas (squared
  sq1/sq0 gadget clocks, product K=3d+4 vs altQ(d), TM2-table and
  run-measured step betas) / currency = fuel budgets k^2, K and
  the gadget/altQ thresholds they are compared against /
  anchor = the named attainment/crossing instances (kernel
  actuals below gadget; bound-form crossings above it).
- D3 spectrum/gadget stratum: actors = empty-oracle executions,
  oracle-query spectra, gadget codes (precChain, precTower,
  satCode, straightNest, nestedRfind) / currency = query counts
  (second component of tmCost) ordered against gadget counts /
  anchor = banked kernel actuals per family (GAP-side on every
  tested family; loop_sqbound_28 D5, loop_collapse_31).
- D4 depth/guard stratum: actors = hitDepth/spine-depth measures,
  cg guards and clamps (min(out0Val,F-1)), value envelopes
  (vBoundU and kin) / currency = depth indices and clamped
  inputs actually fed to subcodes / anchor = guard lemmas
  (fuel descent at rfind steps, cf-step lemma, loop_collapse_30
  D1; visited round inputs i_j <= sqrt F, loop_clockfreephi_11).
- D5 bridge stratum: actors = Circ instantiation, codings
  (prog/progL/progAll and the selector classes), BridgeData
  fields B0-B4, betas (size / steps / consumed) /
  currency = exactness at sufficient fuel (count and list
  forms), tmCost of the coding, slot satisfactions /
  anchor = theta/exactAt kernel theorems and the concrete
  discharged slots (bridgeequiv_02/03; progAll loop_17).
- D6 frontier stratum: actors = ACC0-THR formalized tier
  (cslib-frontier clone endpoints), THR-THR paper tier
  (STOC 2026 Thm 1.1/1.2, primary text not opened in any room —
  fetch failures banked), TC0 (open external mathematics) /
  currency = named hypotheses (htierA/TierAPinHyp, htransfer,
  Tc0OpenHyp) / anchor = scratch-build measurements (scratch A
  EXIT=1 at v4.36 pins; scratch B EXIT=0, ThrSAT only, at the
  v4.37.0 pin set; loop_frontierport_01, loop_bridgeequiv_03).

Partition or union? These six are a PARTITION of the residual by
accounting stratum, with two named unions (compounds with their
own loop, Fig 9) where one field is read by two strata at once:
U1 = the value fed across a comp node (D1's output is D4's clamp
input is D3's visited coordinate — the comp seam, loop_sqbound_29
D4), and U2 = the query count (D1 produces it, D3 orders it, D5
spends it as steps/consumed betas). Each union is censused inside
its compounds below, never averaged into either parent.

Order by dependency (Fig 3), CLASSIFICATION scope:
D1 -> D4 -> D3 -> D2, with the coordinate-determination and
trajectory-budget machinery (inside D4/D3, see recursion) sitting
between D1 and D3. A bound-form crossing measured at D2/D3 for a
family whose D4 coordinates were never prescribed (A1 general
pair) or whose D1 trajectory was never charged (A2 general codes)
is a reading below the break. P VS NP scope order is separate:
D5 spends D1/D2 outputs, D6 anchors D5's Tier-A fields; D6's TC0
link is upstream-external and cannot be manufactured in-repo
(REMAINING_TASKS B3c). The two orders are kept apart; no verdict
below mixes scopes.

## STRUCTURE MAP (one page; dial stations marked ◆, zoom exits marked ⤒)

Read bottom-up for dependency. ◆ = parameter turnable inside the
stratum (a dial). ⤒ = exit that changes stratum (a zoom). ✕ =
move proved impossible on file; do not retry.

```
D6 frontier (EXTERNAL anchor, P VS NP scope only)
  actors: clone ACC0-THR endpoints / THR-THR paper / TC0
  currency: named hypotheses htierA, htransfer, Tc0OpenHyp
  ◆ pin set (v4.37 lockstep turned in scratch B; ThrSAT only)
  ⤒ Tier A formalized -> paper tier -> TC0 open maths (import/hyp only)
  ✕ manufacturing TC0 in-repo
-|- membrane: only theorem statements + pin sets cross up;
   only named hypotheses come down (never a proved separation)
D5 bridge (P VS NP scope)
  actors: Circ, progAll/progL codings, BridgeData B0-B4, betas
  currency: ListExactAt/ExactAt, tmCost of coding, slot sat.
  ◆ fuel-formula packaging for progAll (max-plus-guard, in proof)
  ⤒ coding stratum -> traced-evaluation stratum (TAKEN, loop_11-17)
  ⤒ theta-model exactness -> tmCost/beta instantiation (OPEN)
  ✕ frozen betas (proved impossible); ✕ global prog B0 (surjectivity refuted)
-|- membrane: only exactness theorems cross up to B4 skeleton;
   only beta requirements come down to the coding room
D2 clock assignment (CLASSIFICATION scope)
  actors: sq1/sq0 clocks, K=3d+4, altQ, gadget thresholds
  currency: fuel budgets vs thresholds; attainment vs crossing
  ◆ clock constants/exponents PER CLOCK (sq vs prod kept apart)
  ✕ one constant C identifying Sharp with Psi-v5 (both dirs refuted)
-|- membrane: only per-clock attainment/crossing statements cross;
   a crossing in one clock buys nothing in another (loop_15/16 propagation: none)
D3 spectrum/gadget + trajectory/coordinate machinery
  actors: gadget families; depB2/essDepB2/headsB (coordinate side);
          stopIdx/BudOk/stopSumB (trajectory side)
  currency: query spectra (actuals); prescribed coordinate values;
          visited counts and descending budgets v-k
  ◆ head split (headsB) inside coordinate stratum (pure-head cases DONE)
  ◆ budget descent v-k inside trajectory stratum (nested DONE)
  ⤒ path coordinates -> essential (minimal determining) coordinates (TAKEN sq26-29)
  ⤒ per-step visited sums -> stopIdx telescope/BudOk (TAKEN loop30/31)
  ⤒ trajectory charging -> value-envelope base Bsup (OPEN, A2)
  ⤒ short (length<=1) essential coords -> zeroEq-system solving (OPEN, A1)
-|- membrane: only actual query counts / proved bounds cross up;
   only clock thresholds come down. Bound-form crossings are NOT
   attainments and do not cross as such.
D4 depth/guard + value envelopes
  actors: hitDepth/spine, cg clamp min(out0Val,F-1), vBoundU,
          Env5/Env5sharp2/Psi-v5/Sharp majorants
  currency: clamped subcode inputs; envelope values Bsup, Bg
  ◆ guard/reset exponents (8/9 absorbed only at Env5 level, loop_28)
  ⤒ uniform budgets -> fuel-indexed budgets (BudOk, TAKEN loop_31)
  ⤒ Env5-tower Bsup -> subcode-size budgets (OPEN, A2 ii)
  ✕ fuel-monotonicity of Env5sharp2 (refuted via comp clamp)
-|- membrane: only envelope lemmas cross down into D1 clauses;
   only actual clamped inputs cross up from D1 executions
D1 evaluator recursion (ground of the whole stack)
  actors: prec/rfind'/pair/comp on OEvalnQ, fuel F, size s, input #
  currency: (output, queries), fuel descent >=1 per rfind step
  ◆ fuel/size/input parameters s=#, n=# (the given dials of the model)
  ⤒ — none inside D1; every exit above is another stratum's zoom
  anchor: kernel actuals. Nothing above D1 is evidence about D1.
```

Minimum viable set of moving parts (Fig 13, applied — see TETHER
per domain): in-repo, the CLASSIFICATION stack needs exactly
D1 evaluator + D4 guards/envelopes + D3 coordinate-and-trajectory
accounting + D2 clock assignment; the P VS NP stack additionally
needs D5 bridge instantiation, with D6 frontier as an imported
anchor (named hypotheses), not a seventh in-repo mechanism. Remove
any one and a named done-when line becomes unstatable. That is a
census statement, not a proof of minimality (Fig 13's own claim is
marked as refutable in the figure; see LIMIT in its readout below).

## PER-DOMAIN DERIVATION (TETHER primary; census above decided the lines)

Sources for figure text: `watson/FIGURES_TEXT.md` in this workspace
(generated from the canonical SVGs; no `docs/FIGURES_TEXT.md`
exists in PvNP-Lean — checked this room). Line citations are the
figures' internal line numbers, as banked in prior loop records.

### D1 evaluator recursion stratum

Interactions (Fig 4 membrane): down into D1 come envelope lemmas
(D4) and clock thresholds (D2) as proof obligations inside
constructor clauses; up out of D1 cross only (output, queries)
actuals and fuel-descent facts. A recording carried up (one
family's actual tuple) is not a method: loop_collapse_31's
nestedRfind actual (K,3) proves nothing about arbitrary codes,
and the record correctly never spends it as one.
Constraints: permissible moves inside D1 are exactly the model's
own parameters (fuel F, codeSize s, input #). Forbidden on file:
treating a bound-form crossing (D2 arithmetic) as an attainment
(D1/D3 fact) — sqbound_28 D5 and loop_31 both disclose this split
explicitly. Dial stations: F, s, # per call. Zoom exits: none
inside D1; the stratum is the ground every other stratum prices.
Recursive application, level 2: inside D1, prec is itself a
two-stratum compound (cf rounds vs cg values — the cg seam is
D4's clamp), and rfind' is a compound of cf tries (D3 visited
inputs) under a fuel budget (D2). Turning F inside either compound
is a dial only until the compound's own accounting changes: that
is exactly what loop_30 (telescope: F descent becomes the
charging rule) and loop_29 sqbound (headsB: first-coordinate
classification becomes the prescription rule) each did — zooms
starting at D1's seams.

TETHER: Fig 4 :19-20 "The kernel is the part that does not change
with size: the same loop and the same rule for naming what worked,
whether one agent is running it or a thousand. Only the actors,
the currency and the anchor change." -> here: OEvalnQ is the
kernel; every stratum above re-prices the same executions, and
the anchor stays kernel actuals. Fig 4 :22 "Only methods cross
up. Only head starts come down." -> constructor-clause lemmas
(methods) cross up; clock thresholds (head starts) come down;
actual tuples of single families do not cross up as bounds.
Fig 3 :19-21 "Optimising a link that already works cannot rescue
one that does not. The chain is ordered by dependency, not by
importance." -> D1 readings are below every break; no D2/D3
work substitutes for a missing D1 clause.
Verdict D1: SOUND as ground; no blocker lives in D1 itself.
Triangulated (Fig 3 + Fig 4, low overlap: order vs membrane).

### D2 clock-assignment stratum

Interactions: up crosses per-clock attainment/crossing statements
only; down comes the requirement "Phi below gadget at k^2" /
"Psi-v5(K) < altQ at K=3d+4" as the form each bound must take.
Constraints (proved, on file): sq and prod clocks are different
assignments, not one dial setting — loop_clockfreephi_16
propagation is explicitly "none" between them; Sharp<->Psi-v5
constant comparison is refuted in BOTH directions forall C
(loop_15: Sharp <= C*Psi-v5 fails at straightNest, Psi-v5 = 0 <
Sharp; loop_16: Psi-v5 <= C*Sharp fails at .prec .query .query,
fuel 100, exponent gap 99 > 76). Dial stations: the constants
inside one named clock (k0 thresholds, rep forms m>=4, d>=d0).
Zoom exits: to a clock-free stratum (A3's PhiAssemblySharp is
that attempt's artefact — see A3 verdict; it did not unify, it
became a third per-clock form). Recursive level 2: inside the
squared clock, dial = rep choice (rep1/rep2, discharged per form,
loop_clockfreephi_11/12); zoom = changing what the clock is a
clock OF (fuel k^2 -> codeSize exponent in Env5 form, loop_28) —
the latter is a stratum change disguised as a parameter change,
banked as such by loop_28's "base10 required" disclosure.
Value-of-information check (seat move 1): any further C-dial
search between Sharp and Psi-v5 has an empty DECIDES line — both
outcomes (found / not found) are already decided by refutation.
Rejected here, not run.

TETHER: Fig 2 :29-30 "An anchor is whatever settles the question
and does not change its answer because of what any frame thinks."
-> the clock thresholds are anchors only per clock; a constant C
fitted to two frames is a frame-internal quantity. Fig 1 :27-28
"They are frame-internal. A frame cannot score itself with a
quantity it also produces." (internal lines 24-27 in the text:
coverage/compression list) -> C(Sharp,Psi) produced by the two
forms cannot score their identity. Fig 12 :125-130 (two
currencies: "Bits price the description. Actions price finding
out whether it holds. They are in different units... Summing
them into one figure is the error this names") -> fuel-budget
form and query-count form are two readings, held apart; loop_16's
precqq family is exactly a short description with expensive
settling in the other currency.
Verdict D2: per-clock dials DONE where banked; cross-clock/cross-
form identification REFUTED (not a gap — a closure). Single-
source for the currency reading (Fig 12), triangulated for the
refutation-rejection (Fig 1 + Fig 2 + kernel CEs).

### D3 spectrum/gadget stratum (with coordinate + trajectory machinery)

This domain is a union of three sub-domains with separate loops,
censused separately because their anchors differ:
D3a attainments (anchor: kernel actual query counts);
D3b coordinate determination (anchor: depB2/ess theorems);
D3c visited-trajectory charging (anchor: stopIdx telescope).
Averaging their verdicts is the Fig 1 error; they are never
averaged below.

D3a spectrum/gadget: dials = gadget parameters (depth D, rep m,
satCode size s); zooms = none left inside — every gadget family
tested is GAP-side in actuals (straight/depth1/cf4/L<=3 sqbound;
precChain1/nestedRfind prod). Constraint: bound-form crossing
(tower D>=2, PhiP at precTower4) is D3b/D2 arithmetic, never a
D3a attainment; the records keep them apart and so does this map.
Recursive level 2: within D3a, dial = family parameter (d in
nestedRfind delta, s in satCode); zoom = new family shape
(precTower4 was loop_15's zoom and its crossing is bound-form
only — a zoom that changed the bound stratum, not the spectrum).

D3b coordinate determination: actors depB2 paths, essDepB2
minimal determining sets, headsB first-coordinate classification.
Currency: prescribed fresh values at essential coordinates,
bounded in (a,m,code). Dials: (i) head split — SOLVED for pure
cases (sq29 D2: all-true-head ess => t-independence, Phi=m,
comp inner arbitrary outer; all-false-head => a-independence,
Phi1(m) transfer; prec rounds constant / a-independent, sq29 S3);
(ii) block perimeters / path length (depB2_length_le_coordDepth,
sqbound_24). Zoom exits: (i) depB2 paths -> minimal determining
sets (essDepB2, sq26/27 — TAKEN, after sq25's maximal-path
refutation was itself corrected by sq26/sq28: the [false,true]
witness is not a depB2 path; single-path semantic essentiality
is strictly stronger than minimal-determination and is empty on
pathCode [true] while {[true]} determines, sq28 D2); (ii) headsB
list form replaced the refuted single-head statement (sq29 D1
disclosure — a re-census inside D3b). Remaining zoom, OPEN:
length<=1 essential coordinates ([], [true], [false]) of BOTH
heads — [] reads the whole pair (a,t), coupling the systems; this
is the U1 comp seam seen from the coordinate side. Recursive
level 2 inside D3b: dial = within-length>=2 prescription (done,
pure-head); zoom = from path coordinates to zeroEq-system solving
over short coordinates as its own compound (two systems, one
unknown tuple — Fig 9 union, see A1 verdict).

D3c trajectory charging: actors stopIdx, visited inputs
(pair a (m+k)), BudOk budgets v descending. Currency: visited
counts charged once. Dials: stopIdx caps (stopIdx <= y-(m+k),
loop_30) and budget descent v-k at rfind nodes (loop_31 D1) —
nestedRfind is now delta-free at both sharp levels. Zoom exits:
(i) per-call visited sums -> telescope across the search (TAKEN
loop_30: nesting beyond level 1 is free because
stopIdx(nestedRfind delta cf) = 0 for delta>=1); (ii) telescope
on chains -> BudOk predicate closed under constructors with
stopSumB admissibility forall (c,x) (TAKEN loop_31 D1/D2:
Psi-v5 <= Env5sharp2 <= Env5 pointwise). Remaining open seam is
NOT in D3c: Bsup is still the Env5-tower value of cf at the
visited bound (a D4 quantity), and prec composition needs
fuel-uniform budgets Env5sharp2 does not have (D5 of loop_31).
Recursive level 2 inside D3c: dial = budget value v (exists via
stopSumB); zoom = charging RULE (min(stopIdx,v) truncation is
loop_31's rule change from loop_30's exact sum — sound under
BudOk, and the truncation is precisely where D3c hands off to D4).

TETHER: Fig 9 :54-58 "when the split lands on a union rather than
a partition, unbundle before you search again... a case in two
conditions is not a harder case of either. It stops being a
mixture and becomes a specific compound." -> D3a/D3b/D3c are
unbundled here; U1/U2 are the compounds. Fig 8 :40-42
"Underivable-in-principle and unreachable-at-this-budget are
different facts... Unreachable-at-budget: the term is already in
the closure and was not found, so the remedy is more search, not
another atom." -> sq29's correction history (sq25 refutation
framing corrected by sq26 computation) is the budget side; the
length<=1 term is in-closure search, not a new atom. Fig 6 :32
"An instrument is not built from a description. It is improved
from a worse instrument already returning something." -> depB2 ->
essDepB2 -> headsB is one instrument improved three times; the
same line governs Env5 -> Env5sharp -> Env5sharp2. Fig 4 :27-32
(the round-trip gap "is the measurement of what the coarser
description cannot hold") -> bound-form crossing vs attainment
is the named gap between D2's description and D3a's actuals;
it is measured (tower crossing D>=2, actual tmCost 0), not an
error to eliminate.
Verdict D3: D3a DONE per family (all GAP-side); D3b pure-head
DONE, mixed short-coordinate prescription OPEN (A1); D3c nested
+ BudOk DONE, base/prec seams pass to D4 (A2). Triangulated
(Fig 4 round trip + Fig 8 budget/principle + Fig 9 unbundle).

### D4 depth/guard + value-envelope stratum

Actors: hitDepth/spine measures, cg guards, comp clamp
min(out0Val,F-1), envelopes Env5/Env5sharp2/Psi-v5/Sharp and
vBoundU-class value bounds. Currency: clamped inputs fed to
subcodes; envelope values (Bsup at visited bound, Bg in prec
clause). Anchor: kernel guard lemmas (fuel descent, visited
i_j <= sqrt F) and the loop_27 fuel-nonmonotonicity refutation
at Psi-v5 level (comp clamp) — the proved constraint that no
fuel-uniform budget exists for the sharp majorant.
Interactions: down, envelope lemmas enter D1 constructor clauses
(prec cg budget via Env5 value, loop_29/31); up, only actual
clamped inputs/visited bounds cross from D1. The clamp is a
Fig 10 seam: one field (out0Val of cg) written by D1 evaluation,
read by D4 as the next input, with two readings (value vs
budget-index) — convention (the clamp formula) makes the
disagreement statable; it does not fix it.
Dials: reset exponents (^8 comp / ^9 rfind inside Env5, base-10
closed form EnvY^(10^(size+4)), loop_28 — REQUIRED at Env5 level
and only there; the telescope bypassed them for nesting, so
turning them further has an empty DECIDES for the remaining
term). Zoom exits: (i) uniform -> fuel-indexed budgets (BudOk,
TAKEN); (ii) Env5-tower Bsup -> subcode-size budgets through
prec nesting (OPEN: EnvPrec2' guarded composition with a
max-prefix fuel envelope, loop_31 D5/ii); (iii) guard-clamped
visited sums as the target form (Psi-v4/v5's zoom, loop_24-27).
Recursive level 2: inside the prec clause, dial = cg budget
source (Env5 value Bg, loop_29 — the only sound source on file);
zoom = making Bg itself a sharp2/stopSumB quantity at reset
(F-1, sqrt(F-1) Rm) (PARTLY TAKEN loop_29 D3 aux form; the
prev-chain budget at F-1 with SAME budgets is what fuel-
nonmonotonicity blocks — the remaining zoom is to a max-prefix
envelope, a different budget object, not a better Bg value).
Inside rfind', dial = stopIdx cap; zoom = min(stopIdx,v)
truncation under BudOk (loop_31) — already counted in D3c; the
seam is shared (Fig 10: one field, two strata, convention stated
in loop_31 D1's BudOk clauses).

TETHER: Fig 10 :12-17 "both locally correct / two frames, one
field, no shared reading... the convention does not fix the bug /
it makes the bug statable" (internal lines 11-17) -> the comp
clamp: D1-locally and D4-locally correct, jointly the source of
fuel-nonmonotonicity; BudOk's clause form is the convention that
states it. Fig 10 :47 "a convention that decides an outcome has
stopped being one" (+ Fig 2 :43 same line) -> a reset exponent
chosen to make the closed form cross/stay below altQ would be a
convention deciding a verdict; loop_28's base-10 disclosure is
the honest form (required by the Env5 recursion, not chosen
against altQ). Fig 12 :104-106 "A settled molecule becomes an
atom for whatever composes over it... Nothing composes over what
was never admitted as a part." -> Env5sharp2 is settled for
rfind/pair/comp clauses but prec composition over it is not
admitted (fuel-indexed budgets) — settled is not composable
(Fig 5 :69-72 amendment, same point).
Verdict D4: guards/clamps SOUND; envelope base replacement and
EnvPrec2' OPEN (A2). Triangulated (Fig 10 seam + Fig 5/12
settled-vs-composable).

### D5 bridge stratum

Actors: Circ, codings (prog, progL, progAll, selector classes),
BridgeData fields B0 (coding), B1 (grounding), B2 (presumably
the on-image/retraction side as restated), B3 (checker), B4
(equivalence), betas size/steps/consumed. Currency: exactness
(count ExactAt and list ListExactAt) at sufficient fuel; tmCost
of codings. Anchor: kernel theorems exactAt_iff_codeTrace(_circ)
(loop_11/12), progAll_listExactAt / progAll_exactAt (loop_17,
landed 1d1603ae), sufficientFuel_prog and leakZeroAt iff
(loop_03/04, replayed bridgeequiv_02), checkerOf_qBridge /
tm2CheckerOf_qBridge both grades, concrete slots discharged
(bridgeequiv_02/03).
Interactions: up crosses exactness theorems into the B4 skeleton
(bridge_equiv_prog_instance_v2 fires with remaining hypotheses
EXACTLY htierA + htransfer, bridgeequiv_03); down come beta
requirements (size beta, run-measured steps beta — frozen steps
form FALSE sister-side, bridgeequiv_01 — consumed forced-shape).
Constraints (proved, permanent): frozen-beta grounding
IMPOSSIBLE (REMAINING_TASKS B1 footer; do not retry — Fig 8
underivable side); prog global surjectivity REFUTED permanently
for the prog class, Nat reverse on-image only (B2 stands
restated on-image, discharged); progL is NOT a general witness
(progL_not_lazy_general, kernel) — its prec-headed dispatch pays
the unchosen branch (leak), which is a D1-shaped fact about one
coding, not about codings.
Dials: (i) fuel packaging for progAll — the proof carries a
max-plus-guard fuel (guard 3 not/query, 25 and/or pair inputs,
loop_14 assembly fuel at iteC) but no packaged fuelOf closed
form (loop_17 "Not closed" list). This is a genuine dial: the
parameter exists inside the proof; packaging it decides whether
a non-existential fuel bound can feed tmCost accounting.
(ii) pin-set form of TierAPinHyp (D6's dial, spent at D5's B3a).
Zoom exits: (i) coding stratum -> traced-evaluation stratum
(TAKEN loops_11-17: evalT + choiceCode-headed dispatch; progAll
list-exact on ALL Circ, no fragment restriction remains at model
level); (ii) theta-model exactness -> beta/tmCost instantiation
for progAll (OPEN — loop_03 progL tmCost results do not transfer
automatically, loop_17); (iii) exactness -> inverse properties
(OPEN, and global form REFUTED for prog; progAll inverse not
claimed). Recursive level 2: inside the traced stratum, dial =
routing/count form (count-exact but list-inexact routedGen2,
loop_14 — a dial setting that satisfies the weaker currency
only); zoom = list-level invariant (TAKEN for progAll; still
the open form for arbitrary Circ->OCode functions beyond named
classes, REMAINING_TASKS B1 loop_15 remainder — note this is now
a classification-of-arbitrary-codings question, NOT an existence
question: progAll witnesses existence).

TETHER: Fig 9 :43-45 "The verdict tells you to leave. The lookup
tells you where to go. Elimination is what you do after you
arrive." + :44 "searching and finding nothing proves nothing" ->
loop_12-16's per-class searches (counting fragments found) did
not prove absence of a universal coding; loop_17's construction
is the lookup arriving. Fig 5 :65-66 (ordinary-term discipline,
quoted in D3 cross-ref) -> progAll bound as a term and refused/
proved node by node. Fig 2 :40-42 "agreement about the world is
worthless when the agreeing frames share an evidence pool...
Buy independence in proportion to the cost of being wrong." ->
loop_17 builds on loop_11/14 machinery (same evidence pool):
progAll_exactAt is one instrument's theorem, not two independent
witnesses; the B4 replay in bridgeequiv_03 (file-local, separate
evidence) is what spends it downstream — marked single-source
here for exactly that reason.
Verdict D5 (P VS NP scope, chain items only — not the verdict):
B1-lazy at shadow-model level DISCHARGED by construction
(loop_17); B1 ite-free + leak fragment discharged (bridgeequiv_02);
B3 both grades discharged at QbBridge; B0 on-image discharged,
global REFUTED-permanent; B4 skeleton fires conditional on
htierA+htransfer exactly. OPEN: progAll fuelOf packaging (dial),
progAll tmCost/beta instantiation (zoom), GAP_LAZY_GENERAL_V2
component 2 and arbitrary-coding list classification (replay
pass needed — bridgeequiv_03 predates loop_17 landing).

### D6 frontier stratum

Actors/currency/anchor as censused. Interactions: down into D5
come htierA/htransfer as the only two remaining hypotheses of
the combined instance; up crosses nothing proved (scratch B
built ThrSAT only; NQuasiPNotACC0Thr NOT built, 1503-module
closure vs ThrSAT 962 — bridgeequiv_03 scope discipline).
Constraints: B3c TC0 is open external mathematics; it cannot be
manufactured in-repo (REMAINING_TASKS B3c) — carry as Tc0OpenHyp.
THR-THR tier: primary text never opened in-room (ACM
Unable-to-fetch + ECCC maintenance, cycles 1-8 banked verbatim
in records); per WATSON discipline this is a GAP, not evidence —
no figure line and no world source in this room decides anything
about Thm 1.1/1.2's content. Dial: pin set (v4.37.0 lockstep —
TURNED in scratch B, EXIT=0; whole-repo build at those pins
UNTESTED, frontierlockstep_01 unlanded at last check).
Zoom exits: formalized tier -> paper tier -> TC0, each a stratum
change with its own anchor (clone build; opened primary text;
external theorem). Recursive level 2: within the formalized
tier, dial = which endpoint is imported (decider exists_accThrSAT
#check-resolved vs separation not_forall_NQuasiP_mem_ACC0Thr
unbuilt — two different rungs, priced separately in
frontierport_01); zoom = importing the clone at all (path dep,
INFEASIBLE at v4.36 pins measured, feasible as pin set).
Limit case: at 10^6 scale the pin dial is flat (one lockstep
bump), the TC0 zoom is not a dial at any scale — it is outside
the closure by definition (open problem), which is Fig 8's
underivable side, priced honestly as a named hypothesis.

TETHER: Fig 8 :40-42 (budget vs principle, above) -> TierA
remaining is budget/pin fact (remedy: the bump, already priced);
TC0 remaining is principle side (import/hypothesis only). Fig 3
:27 "A link with no instrument is not a link that works. It is a
link nobody has looked at." -> the THR-THR primary-text link has
no instrument (no opened text) in any room; this record marks it
unlooked-at, never absent. Fig 13 :134-138 "Unreachable is a
verdict here, not a silence... it can say the answer is out of
reach with the library as it stands" -> TierAPinHyp/htransfer/
Tc0OpenHyp as named terms are exactly this verdict form.
Verdict D6 (per tier, never averaged): Tier A (ACC0-THR
formalized): dial turned, pin-set feasible, whole-repo unproven;
Tier THR-THR (paper): GAP (no opened primary source anywhere on
file); Tier TC0: external-open, hypothesis only. Triangulated
for the budget/principle split (Fig 8 + Fig 3); single-source
for the pin-set price (measured builds, not figures).

## WORLD (secondary corroboration only; every source opened this loop)

- Mathematics of program analysis: Patrick Cousot & Radhia
  Cousot, "Abstract interpretation: a unified lattice model for
  static analysis of programs by construction or approximation
  of fixpoints", POPL '77 (ACM Press, 1977), authors' page
  opened this loop: "Abstract interpretation of programs
  consists in using that denotation to describe computations in
  another universe of abstract objects, so that the results of
  abstract execution give some information on the actual
  computations." and "Despite its fundamental incomplete results
  abstract interpretation allows the programmer or the compiler
  to answer questions which do not need full knowledge of
  program executions". Predicts: an envelope stratum (Env5/
  Sharp) is a sound abstraction of D1 executions exactly when
  its concretisation back to executions is tracked — i.e. the
  round-trip gap (Fig 4) must be measured, as loop_28/31 do
  (Env5sharp2 <= Env5 pointwise, tmCost <= Env5sharp2), and an
  abstraction that does not concretise (a majorant never related
  back to visited inputs) cannot decide the concrete question.
  Corroborates the D4/D3c verdicts; does not decide them.
- Complexity accounting: R. Endre Tarjan, "Amortized
  computational complexity", SIAM Journal on Algebraic and
  Discrete Methods 6(2):306-318, 1985 — opened via the NIST
  Dictionary of Algorithms and Data Structures entry "potential
  function" (Paul E. Black, ed.), quoting: "if an expensive
  operation results in a decrease of the potential function that
  offsets the cost of the expensive operation, the amortized
  cost of the expensive operation may be small. For such an
  analysis to remain valid, the potential function must stay
  nonnegative, and begin with a value of zero." Predicts: a
  descending-budget accounting (BudOk's v-k budgets, stopSumB
  admissibility) is sound iff the budget is a potential that
  never goes negative along the trajectory — loop_31's
  BudOk_of_stopSumB is exactly a nonnegativity/admissibility
  lemma, and its prec gap is exactly where the potential is
  fuel-indexed rather than uniform. Corroborates A2's zoom
  diagnosis (the missing piece is a potential form, not a
  constant); silent on A1/A3.
- Cognition: Dedre Gentner, "Structure-mapping: A theoretical
  framework for analogy", Cognitive Science 7:155-170, 1983 —
  opened via the Northwestern QRG structure-mapping page:
  "an analogy is a mapping of knowledge from one domain (the
  base) into another (the target) which conveys that a system
  of relations which holds among the base objects also holds
  among the target objects" and "Whereas analogies disregard
  object descriptions and map relational structure, appearance
  matches do the opposite". Predicts: identifying Sharp with
  Psi-v5 because both are "bounds on the same executions"
  (appearance match on object descriptions) fails where their
  relational structure differs (visited/clamped sums vs closed
  envelope) — which is what loop_15/16's two refutations show
  from opposite sides. Corroborates the A3 re-census (mis-
  censused as comparison; correctly censused as two strata).
  No conflict with any figure verdict above; where the world is
  silent (A1's zeroEq solvability, D6's THR-THR content) this
  record says gap and does not borrow a verdict.

## PER-DOMAIN VERDICTS (never averaged; scope labelled per line)

- D1 evaluator: ground sound, no blocker in-stratum.
  [CLASSIFICATION + P VS NP scopes both spend it; decides neither.]
- D2 clock assignment: per-clock dials banked where tested;
  cross-form constant C REFUTED both directions (kernel).
  [CLASSIFICATION scope.]
- D3a spectrum: every tested gadget family GAP-side in actuals.
  [CLASSIFICATION scope.]
- D3b coordinates: pure-head prescription DONE (Phi=m / Phi1(m));
  mixed short-coordinate zeroEq prescription OPEN.
  [CLASSIFICATION scope.]
- D3c trajectory: telescope + BudOk + Env5sharp2 soundness DONE;
  nested delta-free DONE. [CLASSIFICATION scope.]
- D4 guards/envelopes: clamps sound; Env5-tower Bsup replacement
  and EnvPrec2' guarded prec composition OPEN; fuel-uniformity
  for sharp2 REFUTED (clamp). [CLASSIFICATION scope.]
- D5 bridge: B1-lazy (model level) DISCHARGED by progAll;
  B0 on-image discharged / global refuted-permanent; B3 both
  grades discharged; B4 fires on htierA+htransfer exactly;
  progAll fuelOf + tmCost instantiation OPEN.
  [P VS NP VERDICT chain items; NOT the P VS NP VERDICT.]
- D6 frontier: Tier A pin-set feasible-as-pins, whole-repo
  unproven; THR-THR tier GAP (no opened primary text on file);
  TC0 external-open hypothesis only. [P VS NP chain items.]

## BLOCKER DECISIONS (A1/A2/A3/B1 from REMAINING_TASKS.md)

### A1 — squared frontier-solving: ZOOM (already taken twice; one zoom remains)

Current stratum: D3b essential coordinates (zooms taken:
depB2 paths -> essDepB2 minimal determining sets, sq26/27;
single-head -> headsB list, sq29 D1; pure-head cases solved,
sq29 D2). Remaining exact term (sq29 D4): fresh values at
essential coordinates of length<=1 (both heads; [] couples a,t)
satisfying both zeroEq systems, bounded in (a,m,code).
Verdict: ZOOM to zeroEq-system solving over short coordinates
as its own compound domain (U1 from the coordinate side: two
zeroEq normal forms, one unknown tuple). NOT a dial: no turn of
Phi's form ((max m t0+2)^(2^D), Phi=m, exponents) decides the
mixed case — pure-head results show the bound's FORM follows
head type, so a form-dial's DECIDES line is empty for mixed sets.
Rejected dials: exponent/base of Phi_pair; maximal-path
bounding (refuted as framed sq25, corrected sq26/28 — the
instrument was improved, Fig 6 :32).
DECIDES (next test, for the sqbound room): if a bounded solution
of both zeroEq systems over length<=1 ess coords exists for
arbitrary straight pairs -> explicit Phi_pair assembled from
pure-head (solved) + short-coord (solved here) + preservation
(sq27); if a straight pair with mixed short ess coords and NO
bounded joint solution is exhibited (kernel) -> Phi_pair in
explicit form is refuted for that class and A1's done-when must
be restated on the preservation/min-form side (sq27 given-hit
form, disclosed not Phi(a,m)).
Cost if wrong: medium (one room-hour-scale attempt); fully
reversible (theorem or counterexample both bank as records).
Triangulated (Fig 8 budget side + Fig 9 union + Fig 6 instrument).

### A2 — product telescope/BudOk: ZOOM taken; ZOOM to value-envelope base remains, with ONE dial inside it

Current stratum: D3c visited trajectory (zooms taken: telescope
loop_30, BudOk/Env5sharp2 loop_31). Unbundled remainder (Fig 9
union — two conditions, not one harder bound): (i) Bsup still
Env5-tower in the visited bound (D4 quantity spent inside a D3c
bound); (ii) prec EnvPrec2' composition blocked by sharp2
fuel-nonmonotonicity (comp clamp, loop_27/31).
Verdict: ZOOM (two exits, both named in loop_31's REMAINING):
to a subcode-size value-envelope base replacing Env5-tower Bsup,
and to a max-prefix fuel envelope making prec budgets well-formed
for fuel-indexed stopSumB. Inside the value-envelope stratum
there is ONE genuine dial: the prec clause's cg budget source
(loop_29's Env5-value Bg, already reset at (F-1, sqrt(F-1) Rm)
in the aux form) -> sharp2 stopSumB budgets through prec nesting
with exponent linear in prec depth (vs EnvY^(10^(size+4))).
DECIDES for that dial: if EnvPrec2' proves with the max-prefix
envelope -> general Psi-v5(K) < altQ at K=3d+4 via subcode-size
budgets (A2 done-when, minimum 6 reachable); if a sharp2 prec
family saturates the max-prefix envelope (kernel attainments
>= altQ infinitely often) -> A2 GAP-PERSISTS fails for this
majorant and the stratum change needed is a new majorant, not a
budget-source turn. Rejected dial: reset exponents 8/9/10 at
Env5 level (empty DECIDES for the remaining term — telescope
already bypassed nesting compounding; the base value, not the
exponent, is the binding term now).
Cost if wrong: medium-high if misread as failed (weeks of
exponent tuning); low as stated (the two named zooms are each
one-lemma-shaped attempts with banking counterexamples).
Triangulated (Fig 9 unbundle + Fig 5/12 settled-vs-composable
+ Tarjan potential corroboration).

### A3 — clockfree Sharp<->Psi-v5: RE-CENSUS — mis-censused as comparison; ZOOM already closed it

Correction: A3's remainder in REMAINING_TASKS ("PhiAssemblySharp
<-> Psi-v5 identification") names a comparison that loop_15/16
REFUTED in both directions forall C (kernel, fixed code/fuel;
see D2). There is no dial left to turn: C, and every monotone
reparametrisation bounded in (codeSize,F) of the same shape, are
decided. The zoom loop_15/16 already took (into the visited-
trajectory stratum, structurally) is the correct final census:
Sharp (closed envelope, D4) and Psi-v5 (visited/clamped, D3c/D4)
are different strata; incomparability is the verdict, with
propagation explicitly NONE to substitutions (loop_16 Task 2).
Verdict: ZOOM-CLOSED as identification; remainder re-censused to
per-clock assembly only — PhiAssembly by-cases (loop_08), Sharp
substitutions per clock (banked loops_11-14; satCode odd for
Sharp only, loop_13; min-Phi at satCode REFUTED, loop_14). A
clock-free unification would be a THIRD stratum (a new clock),
pursued only if A4's minimum-set decision (6 vs 7) comes to
require a single clock-free bound — currently A4 follows A1+A2.
DECIDES for any future unification proposal: it must name the
new stratum and a family on which it decides against BOTH
Sharp and Psi-v5 forms; a proposal whose DECIDES line is "turn C"
is rejected on sight (same status as frozen betas: proved
impossible, do not retry).
Cost if wrong (i.e. if this re-census is wrong and a comparison
exists): the refutations are kernel theorems at fixed instances
with forall-C quantifiers; being wrong would require an error in
loop_15/16's kernel proofs, detectable by re-checking those
files, not by new search. Reversibility: full (record-level).

### B1 — lazy-general codings: RE-CENSUS — discharged at model level; remainder moved to D5 dial + bridge zoom

Correction: REMAINING_TASKS B1 (last reconciled before loop_17)
censuses B1 as "traced-prefix obstruction or exact construction
beyond prec-selector/eager-pair classes". Loop_17 (landed
1d1603ae) IS the exact construction: progAll, structural
recursion with lazySelCode at iteC, list-exact on ALL Circ
(progAll_listExactAt), count corollary progAll_exactAt; the
prec-leak fragment (progL/leakZeroAt, loop_03/04) is superseded
for the existence direction. The zoom to the traced-evaluation
stratum (loops_11-17) is TAKEN and closed. Bridgeequiv_03's
table (which records progAll as in-flight) is superseded on this
point and needs its replay pass; its GAP_LAZY_GENERAL_V2
component 1 (count-level all-circuits family) is discharged by
progAll_exactAt; component 2 (mod-k uniformity families) and
list-level classification of ARBITRARY Circ->OCode functions
remain named — existence is settled, classification is not, and
the two must not be averaged.
Remaining B1 content, correctly censused in D5: (a) DIAL — pack
progAll's in-proof max-plus-guard fuel into a fuelOf closed form.
DECIDES: if fuelOf bounds progAll's tmCost steps against the
run-measured steps beta at the concrete slots -> B1 feeds B4
without an existential-fuel gap; if fuelOf growth defeats the
steps beta bound -> the steps slot needs the run-measured form
spent directly (already its form, bridgeequiv_02) and B1's
contribution stays at exactness grade. (b) ZOOM — progAll
tmCost/beta instantiation upstream (theta-model -> Circ
instantiation with size/steps/consumed betas); loop_03 progL
tmCost does not transfer automatically. (c) NOT a dial: global
B0 for prog (surjectivity refuted permanent) and frozen betas
(impossible proved) — both stay on the do-not-retry list; B0
stands on-image, discharged.
Cost if wrong: low for (a) (packaging attempt, reversible),
medium for (b) (upstream instantiation is real work); the
expensive error would be re-running the obstruction search
loops_03-16 already closed — rejected here by value-of-
information (DECIDES empty: progAll_exactAt already decides
existence).

## Any other re-census corrections

- A1's done-when in REMAINING_TASKS ("frontier-value solving
  (prescribed depth-D values in (a,m,code) bounds)") predates
  essDepB2/headsB: "depth-D values" are now known to be the
  wrong currency for length>=2 coordinates (head type decides
  independence, sq29) and the right currency only for the
  length<=1 compound. Restate per A1 verdict above.
- A2's "sub-10 reset exponent envelope or size-aware visited
  bound" (loop_28 phrasing in REMAINING_TASKS) is superseded:
  size-aware visited bound landed (Env5sharp/2); reset exponents
  are no longer a live dial (see A2 rejected dial).
- D6/THR-THR: no room has opened the primary text; several
  records cite the tier through its skeleton (FrontierTierShadow,
  user-supplied verbatim). This record marks it GAP throughout;
  nothing above depends on its content.

## ANCHOR / provenance (this room)

Files read before structuring: REMAINING_TASKS.md (A1/A2/A3/B1
sections incl. updates to loop_31/sqbound_27 era — note its
"last reconciled" HEAD 1e4aa6e6 predates sq29/loop_17, flagged
where it matters above); papers/loop_sqbound_28.md,
loop_sqbound_29.md (sister record, lean commits f862e17c/
a12a8637/fcf2dd33 landed; record itself untracked at read time —
cited for its D1-D5 contents, status disclosed),
loop_collapse_30.md, loop_collapse_31.md, loop_clockfreephi_15.md,
loop_clockfreephi_16.md, loop_bridgecoding_17.md,
loop_bridgeequiv_02.md, loop_bridgeequiv_03.md; heads of
loop_boundedquery_01.md and loop_frontierport_01.md (D6 census).
Figure text: watson/FIGURES_TEXT.md opened directly (Figs 1,2,3,
4,5,6,8,9,10,12,13 read in full this room); no figure text was
taken from summaries. World: Cousot authors' POPL77 page (ENS),
NIST DADS potential-function entry (Black ed., citing Tarjan
1985), Northwestern QRG structure-mapping page (Gentner 1983
listed) — all fetched and quoted above; ACM/SIAM direct fetches
failed this room and are recorded as failures, with the opened
copies used instead. No Lean file was edited or built (sister
lean/lake processes running at write time; build protocol for
this record is therefore "none needed, none run", disclosed
rather than overlapped). Sister working-tree changes
(BothCollapseShadow, SquaredBoundShadow, BridgeCoding-adjacent
and frontierlockstep files) were not touched; this record is
committed alone.

Closures searched (residual-first, frame-second): each blocker's
records were searched inward (prior loops in the same stratum)
before any figure line was chosen; outward search was limited to
the three opened world sources above, each mapped by relations
not looks. Not searched: any new Lean test (no structural
question in this room was undecided by the records read — the
four DECIDES lines above are for the owning rooms, serialized);
STOC primary text (banked fetch failures stand; at most one
retry per hourly run belongs to the frontier room, not this one).

No P=NP or P!=NP claim. CLASSIFICATION VERDICT items above are
labelled CLASSIFICATION scope; P VS NP VERDICT chain items are
labelled as chain items only. Minimum stays 7 on current
evidence (loop_31/16 records); nothing here changes it.
