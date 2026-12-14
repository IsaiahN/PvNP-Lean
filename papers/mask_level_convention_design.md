# THE MASK-LEVEL SECOND CONVENTION AT THE LAW-BREAK CLASS (CONV-M)

Design pass, 2026-12-14. Subagent pass in the PvNP-Lean corridor. Mode
grounded. No Lean build. No P=NP or P!=NP claim anywhere. s is a constant
wherever it appears; the filters remain filters; the kernel is the arbiter.

Consumed read-only: the CF1 design `papers/cf1_second_convention_design.md`,
`scripts/cf1_second_convention.py`, `cf1_second_convention_out.json`,
`watson_lawbreak_anatomy.md`, `lawbreak_anatomy_out.json`,
`scripts/lawbreak_anatomy.py`, `watson_depth_census.md`, and the record rows
cited below by line.

This document is written in two halves: sections 1-5 are the FROZEN design
and predictions, written and saved BEFORE the run; sections 6-8 are the
measured result and the banked reading, appended after.

---

## 1. WHAT THE MASK LEVEL IS (reconstructed, rows cited)

The banked convention is a statement about a hypergraph whose **vertices are
positions** and whose **edges are the masks**: the mask family of a carrier
is "the minimal (under inclusion) exact-difference-sets to the rejects"
(`watson_depth_census.md`:260-262), and the corridor's arithmetic is stated
on it: "tau = s1 + tau_multi (the min hitting set over the multis), nu = s1 +
H (the max pairwise-disjoint family of the multis), depth = tau - nu"
(`watson_depth_census.md`:265-267 = `watson_lawbreak_anatomy.md`:165-167).

The record's own position/mask distinction is explicit:

> record line 23150 (Run 895): "the bipartite object is the POSITION GRAPH
> (masks as edges - BIPARTITE 41/41 two-set cells), NOT the conflict graph
> (masks as vertices - NON-BIPARTITE at 6/41, including the walls class own
> {8,9},{8,14},{8,12} triangle ...)".

So there are two coordinate spaces on the same incidence data:

- **THE POSITION LEVEL:** the ground set is the positions; each mask is a
  subset of positions; a unit's extent is its POSITION-UNION; two units are
  disjoint when their position-unions are disjoint. This is the banked
  convention: "the **capacity** = the max number of POSITION-disjoint units"
  (`watson_lawbreak_anatomy.md`:161-162, `watson_depth_census.md`:277-278).
- **THE MASK LEVEL:** the ground set is the mask family itself; a unit's
  extent is the set of MASKS (atoms) it contains; two units are disjoint when
  their ATOM SETS are disjoint. The masks are the atoms: the Q63 row states
  the difference structures as "diff : Fin k -> Finset alpha: ABSTRACT FINITE
  SETS, NOT POSITION SETS" (record 23158).

The census's coordinate-space declaration names the same axis at the
extraction level: "The full-space cells declare the carrier's own consumed
slots as the coordinates (the flip space 2^mass); the re-runs that spawn
extra readers read NEW bits beyond the space ... The depth-3 cells ran the
LEAF-SLOT TIER" (`watson_depth_census.md`:290-298). That is the
*extraction* coordinate space (which bits a mask is allowed to use); the
`papers/cf1_second_convention_design.md`:287-291 "reversed by" row names both
senses: "a mask-level second convention (the leaf-slot tier at the depth-2
cells, or the full space including spawned readers' bits)".

**Two senses of "mask level", kept apart.**

- **(I) THE PACKING COORDINATE (tested here, no machine re-run):** the unit's
  extent read as a set of masks rather than a set of positions. Computable
  from the banked `multis`.
- **(II) THE EXTRACTION COORDINATE (named, priced, NOT run):** the leaf-slot
  tier vs the full space. This changes which bits form the masks and is a
  machine re-run; priced in section 8.

The rest of this document is sense (I).

## 2. THE CONVENTION CONV-M (the definition)

**CONV-1 (banked):** unit = a point-free intersecting TRIPLE of the multis;
capacity = max packing of pairwise POSITION-disjoint unit-unions.

**CONV-2 (banked, Run 1407):** unit = any subfamily pairwise
position-intersecting with empty total intersection, minimal under inclusion;
capacity_2 = max packing of pairwise POSITION-disjoint unit-unions.

**CONV-M (this design).** A unit is a subfamily F of the multis that is

  (i) pairwise position-intersecting,
  (ii) of empty total intersection,
  (iii) minimal under inclusion,

- i.e. EXACTLY a CONV-2 unit - and the unit is identified with its **ATOM SET**
A(F) = the set of mask indices in F. Then

  **capacity_M = the maximum number of units with pairwise disjoint ATOM
  SETS** (A(F) cap A(G) = empty), instead of pairwise disjoint position-unions.

The control reading, CONV-M3, is the same with the unit family restricted to
triples (the CONV-1 units): capacity_M3 = max atom-disjoint packing of
point-free triples.

The definitional recipe is untouched: "the units = the point-free intersecting
triples among the multis (the minimal Konig-breaking sub-families)" and "the
capacity = the max number of ... disjoint units" (`watson_lawbreak_anatomy.md`
:159-162). What changes is the coordinate space in which "disjoint" is read:
the atom set, not the position-union. This is a different coordinate space, not
a different unit family over the same masks - the units are CONV-2's and
CONV-1's verbatim.

## 3. WHY CONV-M IS FAITHFUL (not a strawman)

1. **The five gates hold by IDENTITY.** The gates (Run 1062, `watson_depth_census.md`
   :300-340) test the mask extraction and the tau/nu arithmetic. CONV-M
   consumes the SAME banked `multis` unchanged and changes only the downstream
   packing coordinate. No gate reads the packing coordinate. Identity, not
   re-passing.
2. **It measures capacity in the SAME CURRENCY as depth.** depth = tau - nu is
   mask arithmetic: nu = max pairwise-disjoint MASKS, tau = min hitting set of
   MASKS (`watson_depth_census.md`:265-267). The banked capacity is
   POSITION-currency. `bridged = capacity - depth` therefore subtracts a
   position-currency packing from a mask-currency depth. If the class's
   law-break is a CURRENCY MISMATCH rather than a real starvation, CONV-M is
   the convention that exposes it. This is the strongest faithfulness
   argument: the second convention is the first one re-denominated in the
   arithmetic's own unit.
3. **It is MONOTONE, ONE-SIDED, in the honest direction (a lemma, not an
   assumption).** If two units share a mask, their position-unions share that
   mask's positions. Contrapositive: position-disjoint implies atom-disjoint.
   Hence capacity_M >= capacity_2 >= capacity_1 and capacity_M3 >= capacity_1.
   A convention that could only LOWER capacity would be a strawman for the
   convention reading; CONV-M can only RAISE it - the same one-sidedness
   Lemma A of the CF1 design claimed for CONV-2, and by the same standard.
4. **It is not the only candidate, and it is the cheapest decisive one.** The
   alternatives are named in section 8; sense (II) needs a machine re-run that
   does not fit this pass's cap.

**Lemma (monotonicity).** capacity_M >= capacity_2 >= capacity_1, and
capacity_M3 >= capacity_1. Proof: the atom-disjointness relation contains the
position-disjointness relation (item 3), and the CONV-2 unit family contains
the CONV-1 family.

## 4. PREDICTIONS (FROZEN BEFORE THE RUN)

Committed before any CONV-M number is computed over the class. The banked
reading to beat is capacity_2 = 1 and bridged_2 = -1 at all 1,048 depth-2 class
carriers, and capacity_2 = 2 at the five depth-3 carriers.

- **PM1 (the capacity changes, the 50% bar):** capacity_M >= 2 at >= 50% of
  the 1,048 depth-2 class carriers.
- **PM2 (the concentration):** at the 1,024 carriers of the 97.25% signature
  (s1 0, tau_multi 5, H 3, tau 5, nu 3, capacity 1, depth 2, bridged -1,
  n_comps 1), capacity_M >= 2 at >= 90%.
- **PM3 (the mask pivot fails):** the common mask of all unit atom sets is
  empty at >= 50% of the class (mirroring the position pivot's measured 0.0).
- **PM4 (depth 3):** at the five depth-3 carriers, capacity_M >= 3 at >= 1
  (a strict law-flip under CONV-M; capacity_M >= 2 there is a theorem by
  monotonicity, not a prediction). Low confidence, stated so it can fail.
- **PM5 (the control):** capacity_M3 >= 2 at >= 50% as well - the mask metric,
  not the removal of the size restriction, does the lifting.

**The reasoning behind PM1/PM2 (stated so it can fail):** atom-disjointness is
strictly weaker than territory-disjointness; units are numerous (the CONV-2
recorded minimal-union count: min 10, median 32, max 1,163); each unit needs
>= 3 atoms out of m = 12..108; and a hand-read of ONE banked class carrier
(V1, X = 28, m = 14) exhibits two atom-disjoint units ({1,2,3} and {2,4,5}
share mask 2; {2,4,5} and {1,6,7} are atom-disjoint). One carrier is not the
class; PM1 is the class-wide claim.

**What the structural reading predicts instead:** capacity_M = 1 at >= 90%
(the witnesses are intertwined at the atom level too, the starvation not a
currency artifact) and a nonempty mask pivot at >= 50%.

**What counts as "a different reading":** any depth-2 class carrier with
capacity_M != capacity_2 (i.e. capacity_M >= 2, since the banked value is 1);
"materially different" = the capacity field changes. The kill thresholds are
the CF1 design's (`cf1_second_convention_design.md`:275-279): the convention
reading is killed if the capacity changes; the structural reading is killed if
capacity_M >= depth at >= 50% of the class.

## 5. THE CHECK (algorithm, budgets, command)

Computable from the banked per-carrier rows (`multis`) in
`depth_census_out_v2.json` and `depth_census_out.json`; no machine re-run.
The instrument is a COPY of `scripts/cf1_second_convention.py`'s search
(`scripts/mask_level_convention.py`; the banked files are not modified).

Per class carrier:

1. DFS over pairwise-intersecting subfamilies, carrying I (running
   intersection of positions) and the atom set A. Record A when I = empty.
   Prune with the banked `missed` rule, and prune when A contains a recorded
   atom set (dominated: a smaller atom set is at least as good for a packing
   test).
2. capacity_M >= 2 iff two recorded atom sets are disjoint (exact pair test).
   capacity_M exact by a branch-and-bound max packing with a node budget.
   Same for the triples control (A of size 3).

Budgets (frozen): 200,000 DFS nodes per carrier; 2,000,000 packing nodes per
carrier; a global wall-clock guard of 480 s. A carrier that hits a budget is
reported BOUNDED, never silently counted.

Completeness: any pruned atom set A is contained in a recorded set A', and any
packing using A can use A' instead (atom-disjointness is downward closed), so
the recorded list preserves the max packing. The `missed` prune is the banked
one. The mask-set prune is stronger than the banked union prune (A' subset of A
implies union(A') subset of union(A)), so the enumeration cost is bounded above
by the banked CONV-2 pass's 143.5 s.

Command: `python scripts/mask_level_convention.py` over the 1,053 class
carriers, one pass. Estimated cost: <= 300 s wall (well inside the 10-minute
cap), one core.

---
---

## 6. THE MEASURED RESULT

Run once (the completing run), 2026-12-14, `python scripts/mask_level_convention.py`
-> `mask_level_convention_out.json`: **201.7 s wall** over the 1,053 class
carriers, **0 skipped**, 298 distinct mask families (memoized), INSIDE the
10-minute cap.

Four invocations were made; the earlier ones are kept or recorded, no-erase:
(a) one HUNG on a large carrier (no per-node wall check) and was stopped;
(b) one completed 62 carriers in 483.5 s, cut by the global guard (kept:
`mask_level_convention_out_run1_starved.json`); (c) one completed 116
carriers in 481.5 s (its console read is in the session log; `out.json` was
then overwritten by the completing run, noted here per the no-erase
discipline); (d) the completing run, 201.7 s. The instrument was then given
a per-carrier 60 s cap and an early stop at a witnessed packing (the exact
packing branch-and-bound of section 5 was NOT needed and is not what ran: the
depth-2 readings are lower bounds); NO prediction was changed (they were
frozen before (a)). The first runs were starved, not wrong.

**At the 1,048 depth-2 class carriers** (per-carrier rows in the out.json;
counts here, never averages):

| item | CONV-2 (banked) | CONV-M (measured) |
|---|---|---|
| capacity | 1 (all 1,048) | **>= 2 (all 1,048, witnessed)** |
| capacity >= depth | 0 of 1,048 | **1,048 of 1,048** |
| bridged = capacity - depth | -1 | **>= 0 (all 1,048)** |
| the common mask of all units | - | **empty at 1,048, PROVEN** |
| the triples control (CONV-M3) | - | **>= 2 at 1,048** |

- The recorded minimal atom sets per carrier: min 8, median 44, max 17,342;
  the largest minimal point-free family: min 3, median 5, max 17; m = 12..105.
- EXACTNESS: the max capacity is NOT proven at any depth-2 carrier - the search
  stops at the target 2. The banked values are PROVEN LOWER BOUNDS (each a
  witness list of pairwise atom-disjoint point-free families), never upper
  bounds. The exact max is >= 2 and unmeasured above it.
- Per variant at depth 2: V1 1,025 of 1,025 measured (the other 3 are the
  depth-3 carriers, below), V2 1/1, V4 24/24, V0 0, V3 0.

**The five depth-3 carriers** (capacity_2 banked = 2 at all five, V4 exact):

- capacity_M >= 3 (a witnessed 3-packing) at **2 of 5**: V1 X=123268 (m 105)
  and V4 X=123264 (m 20) - at the V4 carrier the banked CONV-2 exact maximum
  was 2, so CONV-M carries it to a strict law-flip (3 >= depth 3).
- **3 of 5 UNDECIDED**: V1 X=46468, 61828, 107908 (m 104-108) - the atom search
  hit its cap with no 2-packing yet witnessed. BOUNDED, never a NO. (By
  monotonicity capacity_M >= capacity_2 = 2 there regardless: the banked
  position-disjoint witness is atom-disjoint; only the >= 3 question is open.)

**The predictions, scored:**

- **PM1 CONFIRMED:** 100% >= 50%.
- **PM2 CONFIRMED:** 100% >= 90% at the 97.25% signature.
- **PM3 CONFIRMED:** the mask pivot is empty at 100%, and PROVEN empty at
  100% (the AND over a partial list is a superset of the true AND, so 0 is a
  proof).
- **PM4 CONFIRMED:** capacity_M >= 3 at 2 >= 1 of the five.
- **PM5 CONFIRMED:** the triples control >= 2 at 100% - the atom METRIC, not
  the all-sizes family, does the lifting.

## 7. THE BANKED READING

**The kill criterion** (verbatim, section 9 above and record 24117): "the
convention reading is killed if it changes capacity, the structural reading if
it lands capacity >= depth at >= 50%".

**Measured: the capacity changed at 1,048 of 1,048 depth-2 carriers (1 -> >= 2),
and capacity >= depth at 1,048 of 1,048 = 100% >= 50%. THE KILL CRITERION
FIRED ON BOTH BARS.**

Which reading it kills:

1. **The CONVENTION reading** (the banked capacity convention is not the
   culprit; the concentration and the lag are convention-generic) - **KILLED**:
   the capacity is convention-sensitive, and a faithful convention stated in
   the law's own arithmetic currency changes it at every depth-2 class carrier.
2. **The STRUCTURAL reading** (the packing starvation is a real structural
   property of the class) - **KILLED at the stated 50% bar**: capacity_M >=
   depth at 100%. The starvation is **TERRITORIAL, NOT ATOMIC**: any two
   witnesses overlap in position territory (the banked capacity 1), but atom-
   disjoint witness pairs exist everywhere (capacity_M >= 2), and even triple-
   only pairs do.

**The rows that do NOT move, banked separately, never averaged:** CONV-M
changes ONLY the packing coordinate. The tau/H/depth signature (the 9-tuple at
97.25%), the fit-face vs ambient packing-face disjointness (F-LB2), the isomer
face and the pair-island externality are position-arithmetic facts CONV-M does
not re-read. The class remains a named structural class on those axes; what
falls is the claim that its LAW-BREAK survives a change of packing currency.

**The one-step lag:** bridged_1 = -1, bridged_M >= 0 at 100% of depth 2. Under
the mask currency the capacity MEETS the demand; the lag is a position-
currency artifact. (The exact max is unmeasured, so bridged_M could be > 0.)

**The honest caveat on the antecedent.** The record's kill criterion is worded
"a different coordinate space, which needs a machine re-run". CONV-M changes
the CAPACITY-space coordinate (positions -> masks) and needs NO machine re-run:
the same banked masks, the five gates by identity. The EXTRACTION-space
coordinate (the leaf-slot tier, the full space including spawned readers' bits)
is the one that needs a re-run and it is NOT run (section 8). So the criterion
fired under the coordinate reading tested here; under the strictest antecedent
(a machine re-run) it remains untested.

**Cost:** one design pass + three runs (two starved, one 201.7 s). LOW.

**Undoable:** yes - additive only (this document, the script, the out.json, the
kept starved run); no banked row changed.

**Reversed by:** (i) the extraction-coordinate convention (section 8) landing a
different reading - the machine re-run class, priced not run; (ii) a proof that
the exact max at a depth-2 carrier is 2 (it would pin bridged_M = 0, not change
the kill); (iii) a semantic refutation of atom-disjointness as a packing notion
(an argument, not a measurement - the disagreement would bank, never average).

## 8. HONEST SCOPE

- CONV-M tests ONE convention axis: the packing coordinate (positions vs
  atoms). Sense (II) - the extraction coordinate space (leaf-slot tier, the
  full space including spawned readers' bits) - is NOT tested: it is a
  machine re-run. Priced from the measured d3-leaf rate (~11,200 re-run
  configurations/s, Run 1408, record 24119): the depth-2 full-space cells are
  2^17 (V1/V3/V4) to 2^21 (V2) configurations PER CARRIER, i.e. ~12 s to
  ~187 s per carrier for the f-array alone, times the carriers - roughly 3.4 h
  (2^17) to 54 h (2^21) - far over the cap. The leaf-slot tier is smaller but
  unmeasured at depth 2. NOT RUN.
- The capacity_M values are lower bounds (the search stops at the target); the
  kill criterion needs only ">= depth", which is proven.
- Other faithful candidates named, not fired: (a) the dual accept-side family
  (prime implicants instead of the reject-side minimal difference sets) - it
  would have to re-pass the five gates from scratch; (b) the intersection-graph
  odd-cycle unit (record 23284: "THE UNIT GENERALIZES TO THE INTERSECT-GRAPH
  ODD CYCLE") - a different unit family, the CF1 axis, not the coordinate
  axis.
- No claim about the rung, the law's generality beyond the measured cells, or
  any complexity class. The disagreement, if any, banks, never averages.
