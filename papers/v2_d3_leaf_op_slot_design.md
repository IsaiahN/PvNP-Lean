# V2-D3-LEAF + THE OP-SLOT RESIDUAL

Design + one bounded measurement, 2026-12-14. Subagent pass in the
PvNP-Lean corridor. Mode grounded. No Lean build. No P=NP or P!=NP claim
anywhere; s is a constant wherever it appears; the filters remain filters;
the kernel is the arbiter.

Consumed read-only: `watson_lawbreak_anatomy.md` (the class bank),
`lawbreak_anatomy_out.json`, `scripts/lawbreak_anatomy.py`,
`PvNP-Lean/papers/cf1_second_convention_design.md`,
`cf1_second_convention_out.json`, `scripts/cf1_second_convention.py`,
`scripts/depth_census.py`, `scripts/depth_census_v2.py`,
`depth_census_out.json`, `depth_census_out_v2.json`, and the record rows
cited by line below.

---

## 1. WHAT THE TWO ITEMS ARE (reconstructed from the record, lines cited)

**V2-d3-leaf** is the V2-F-3bits **depth-3 leaf-tier cell of the depth
census**: the flip space restricted to the *leaf slots* of the depth-3 base
carrier, which at V2 number 24, hence `2^24` configurations.

- record line 23692 (RUN 1189, the V2-d2 cell landing): "V2-d3-leaf
  [2^24] AND THE OP-SLOT RESIDUAL [2^37-class] STAY PRICED - NOT FIRED,
  HONESTLY NAMED [the leaf-tier zeros do not cover the residual]".
- record line 23430 (RUN 1062, the tier-3 both-columns census): "the
  depth-3 leaf tiers (four variants): ALL RUNG 0; ... V1/V3/V4-d2 and V2s
  cells priced by the pre-registered rule at MEASURED PROJECTIONS; ...
  then V2s cells and the op-slot residual".
- the banked instrument's own registration: `scripts/depth_census.py`
  :1312-1332 - "the depth-3 leaf tiers (the leaf slots; V2's leaf bits =
  24 -> by rule)", with `leaf_sel = [j for j, (p, i, b) in enumerate(rec)
  if len(p) >= 3]` and the inclusion test `if len(leaf_sel) <= 21`. V2's 24
  leaf bits fail that test, so the cell was priced, never run. The four
  variants that ran (V0, V1, V3, V4) had 16 leaf bits each, 65,536
  configurations, 256 accepted carriers each, and **ALL RUNG 0**
  (`depth_census_out.json`).

**The op-slot residual** is the rest of the depth-3 flip space: the
carrier's *own consumed slots* include the operator-token slots (the `op`
tokens of the serial descent) as well as the leaf slots, and the leaf tier
flips only the leaves. The op-slot residual is the full flip space at
depth 3 - `2^37` for f_bits = 2, `2^45` for V2 - i.e. the coordinate
subspace the leaf-tier zeros do **not** cover.

- record line 23692 (RUN 1189): "the op-slot residual [2^37-class] ...
  [the leaf-tier zeros do not cover the residual]".
- `scripts/depth_census_v2.py`:1377-1380 - the coordinate space is "the
  carrier's own consumed slots (the flip space 2^mass)" for the full tier,
  and "the leaf slots only (the declared tier) with the op-slot residual
  named" for the leaf tier.
- `scripts/depth_census_v2.py`:1470-1480 - the priced entries:
  "V2-F-3bits ... depth=3, tier=leaf, mass=24, configurations=1 << 24 ...
  stays priced"; and "the op-slot residual at depth 3 (the full flip space
  2^37 for f_bits=2, 2^45 for V2) and every full-space cell with mass > 21
  ... priced as a class, not run; NOT fired this pass (the leaf-tier zeros
  do NOT cover it)".
- record line 23440 (RUN 1067): the re-openers row names "the V2-d2
  landing/op-slot residual"; record line 23448 (RUN 1071): "the cheapest
  live fires remain ... (the V2-d2 landing; the op-slot residual; ...)".
- record line 24109 (RUN 1403, the law-break census): "the NEXT MOVE [the
  priced order]: the CF1 second-convention design at the class; then
  V2-d3-leaf + the op-slot residual".

The class bank's finding 4 (`watson_lawbreak_anatomy.md`:404-409) states
the expectation for both: "Any future depth-3 design (the V2-d3-leaf tier,
the op-slot residual) should expect the packing-starved shape: depth 3 has
never been measured at a bridged >= 0 carrier." Its honest remainder
(:461-471) lists them as (ii) "whether the one-step lag holds beyond the
measured extent ... PRICED, not fired", and its reversal condition
(:550-553) is "(iii) a completion (V2-d3-leaf, the op-slot residual)
landing carriers at bridged <= -2, at depth 3 with bridged >= 0, or at
law-break shapes contradicting the one-step lag or the variant scope".

---

## 2. THE QUESTION, STATED PRECISELY

- **What V2-d3-leaf would show:** the complete ledger of the V2 depth-3
  leaf-slot flip subspace (`2^24` machine re-runs). It would either
  (a) land rung-0 only, as the four banked variants did, extending the
  "ALL RUNG 0" reading to V2 and leaving the op-slot residual as the only
  uncovered part; or (b) land rung >= 2 carriers, each with a measured
  capacity/depth/bridged shape, from which one reads whether the
  one-step lag holds at V2's depth-3 leaf tier or whether a bridged >= 0
  (or bridged <= -2) carrier appears. It is a **coverage** cell: the fifth
  variant of a tier that has four.
- **What the op-slot residual would decide:** whether the leaf-tier zeros
  are a property of the depth-3 carrier or an artifact of the restricted
  coordinate subspace. If a rung >= 2 carrier lives in the op-slot
  subspace, the inference "the leaf tier is rung 0, so the depth-3 cell is
  empty" is refuted; if such a carrier has bridged >= 0 or bridged <= -2
  it reverses the packing-starved class reading per the bank's (iii). It
  is the **full-space** question, priced as a class.

Both are per-object readings (one ledger per cell), never averaged.

---

## 3. COST: WHY NEITHER NAMED ITEM FITS THE 10-MINUTE CAP

The measured d3-leaf f-array rates (from the four banked leaf cells,
`depth_census_out.json`, 65,536 configurations each): V0 11,233/s, V1
11,031/s, V3 11,240/s, V4 11,359/s. Use ~11,200/s (the slowest measured
depth-3 regime; conservative).

| item | configurations | estimated f-array | verdict |
|---|---|---|---|
| V2-d3-leaf (leaf bits 24) | 2^24 = 16,777,216 | ~1,498 s (~25 min) + ledger | **DOES NOT FIT (10-min cap)** |
| op-slot residual, f_bits = 2 (full mass 37) | 2^37 = 137,438,953,472 | ~1.23e7 s (~142 days) | **DOES NOT FIT** |
| op-slot residual, V2 (full mass 45) | 2^45 = 35,184,372,088,832 | ~3.14e9 s (~99 years) | **DOES NOT FIT** |

The exact commands that would fire them (not run here):

- V2-d3-leaf: a one-cell driver over the banked engine,
  `parallel_cell('V2-F-3bits', VARIANTS['V2-F-3bits'], 3, 'leaf',
  slot_sel=[j for j, (p, i, b) in enumerate(rec) if len(p) >= 3])`
  (`scripts/depth_census.py`:1316-1322, with the `len(leaf_sel) <= 21`
  rule bypassed; `rec` is the depth-3 base carrier's consumed-slot records).
- op-slot residual: the depth-3 full-space cell,
  `parallel_cell('V2-F-3bits', VARIANTS['V2-F-3bits'], 3, 'full')`
  (`scripts/depth_census_v2.py`:1232, mass_total = 45), and the same at the
  f_bits = 2 variants (mass_total = 37).

A 480 s envelope would cover less than a third of V2-d3-leaf's f-array and
a fraction ~4e-5 of the op-slot residual at f_bits = 2.

---

## 4. THE ONE BOUNDED CHECK THAT DOES FIT: CONV-2 AT THE FIVE DEPTH-3 CARRIERS

The CF1 design (`cf1_second_convention_design.md` sec 7-9; record line
24117, RUN 1407) measured CONV-2 (the all-sizes Konig family) at the class:
capacity_2 = 1 at all 1,048 depth-2 class carriers, but at the **five
depth-3 carriers** only a disjoint pair was witnessed (`capacity_2 >= 2`);
a law-flip needs `capacity_2 >= 3`, which the 200,000-node budgets left
**UNDECIDED** - four V1 carriers hit the budget, the V4 carrier's 14 unions
were exact but its 3-packing was not run (the design's sec 8 flags this
deviation). P4 is therefore OPEN under the strict reading (the design's
correction; RUN 1407's banked row).

This check is small (five carriers, banked masks, no machine re-run) and
fits the cap. It is the record's own next step on the CONV-2 axis: "the
exact 3-packing at the five depth-3 carriers landing capacity_2 >= 3" is
named as reversal (iii) in the CF1 design (sec 9).

### Predictions (FROZEN BEFORE THE MEASUREMENT; also banked in the script's registration dict)

- **Q1.** V4-single-var: the union enumeration is EXACT at n_unions = 14
  and the exact max packing is 2 (NO 3-packing; capacity_2 = 2).
- **Q2.** The four V1 carriers: the union enumeration stays BOUNDED at the
  1,000,000-node budget (the family is combinatorially large: 1,191-2,847
  unions recorded in the first 200,000 nodes, largest family size 18).
- **Q3.** NO 3-packing is witnessed at any of the five carriers
  (capacity_2 >= 3 absent everywhere).
- **Q4.** No carrier reaches a packing of 4.
- **Q5.** The check DECIDES the V4 carrier under CONV-2 and leaves the four
  V1 carriers UNDECIDED (bounded).

The reasoning, stated so it can fail: the class's measured shape is extreme
packing starvation - at the 1,048 depth-2 carriers a Konig family of median
32 minimal-union units still packs only 1. A third disjoint unit at a
depth-3 carrier must live in the complement of two already disjoint
point-free families, and the banked pair test needed a large part of the
budget to find even the second.

### The algorithm and the frozen budgets

`scripts/v2_d3_leaf_op_slot_check.py` -> `v2_d3_leaf_op_slot_out.json`,
over the five depth-3 rung-2 carriers of the banked depth-2 full cells
(V1 4, V4 1; V0/V3 have none, V2 has none).

1. The minimal-union point-free families (CONV-2 units, dominated unions
   pruned) by the same DFS as `scripts/cf1_second_convention.py`, budget
   **1,000,000 DFS nodes per carrier**, global wall guard **480 s**.
2. If the enumeration is exact: the exact maximum packing of pairwise
   disjoint unions, budget 1,000,000 nodes.
3. If bounded: a **witness-only** 3-packing search - for at most 200
   recorded unions U1 ascending by size, find a point-free family in the
   complement of U1 (U2), then one in the complement of U1|U2 (U3), 50,000
   nodes per point-free test. A witness proves `capacity_2 >= 3`; a
   non-witness proves nothing (BOUNDED, reported as such).

The V4 carrier is ordered first. Every carrier hitting a budget is
reported BOUNDED, never silently counted.

---

## 5. THE MEASURED RESULT

Run once, 2026-12-14, `scripts/v2_d3_leaf_op_slot_check.py` ->
`v2_d3_leaf_op_slot_out.json`: **368.5 s wall**, inside the 480 s global
guard (no carrier was skipped by the guard). Five carriers, one row each,
never averaged.

| carrier | cap_1 / depth / bridged_1 | union enumeration | capacity_2 |
|---|---|---|---|
| V4-single-var idx 47864 (X 123264) | 2 / 3 / -1 | **EXACT**: 14 unions, min union 3, largest family 3, 89 nodes | **2 (exact)** - the 14-union list has no 3 pairwise-disjoint unions |
| V1 idx 24664 (X 46468) | 2 / 3 / -1 | **BOUNDED** at 1,000,001 nodes (149.4 s): 2,865 unions recorded, min union 5, largest family 18 | >= 2 - no third disjoint unit in the first 200 unions tried |
| V1 idx 33142 (X 61828) | 2 / 3 / -1 | **BOUNDED** at 1,000,001 nodes (81.2 s): 1,771 unions, min union 4, largest family 18 | >= 2 - no third in the first 200 |
| V1 idx 57741 (X 107908) | 2 / 3 / -1 | **BOUNDED** at 1,000,001 nodes (77.6 s): 1,682 unions, min union 5, largest family 18 | >= 2 - no third in the first 200 |
| V1 idx 66089 (X 123268) | 2 / 3 / -1 | **BOUNDED** at 1,000,001 nodes (57.2 s): 1,226 unions, min union 4, largest family 18 | >= 2 - no third in the first 200 |

The V4 carrier is the one decision the check lands: under CONV-2 its whole
minimal-union family is 14 units and its maximum packing is exactly 2, so
`capacity_2 = 2 < depth = 3` at V4 - **no law-flip**. The four V1 carriers
are still bounded at five times the CF1 node budget: the recorded family at
1M nodes (1,226-2,865 unions) is the same order as at 200k nodes
(1,191-2,847), so the enumeration is far from complete, and the witness
search over the 200 smallest-union units found no third disjoint unit.

**The predictions, scored:**

- **Q1 CONFIRMED:** V4 exact at 14 unions, max packing 2.
- **Q2 CONFIRMED:** all four V1 carriers bounded at 1,000,000 nodes.
- **Q3 CONFIRMED within the witness scope:** no 3-packing was witnessed at
  any of the five (`capacity_2 >= 3` absent; not a proof at the four V1).
- **Q4 CONFIRMED within the witness scope:** no packing of 4 (V4 exact max
  2; V1 witness search max 2).
- **Q5 CONFIRMED:** V4 decided; the four V1 UNDECIDED (bounded).

No prediction was refuted. No floor was adjusted.

---

## 6. THE BANKED READING

**P4 stays OPEN under the strict reading, one carrier decided.** At the
five depth-3 law-break carriers:

1. **V4: capacity_2 = 2 exactly** (14 minimal-union units, max packing 2
   by exhaustive search over all subsets - 55 nodes). CONV-2 does not flip
   this carrier; the banked pair lower bound is the truth and the lag
   reading is not contradicted.
2. **V1 (four carriers): UNDECIDED.** The union enumeration is bounded at
   1,000,000 nodes; no 3-packing was witnessed over the 200 smallest-union
   units. A witness would have proved `capacity_2 >= 3` regardless of
   exactness; a non-witness proves nothing. The reason is named
   (combinatorial family size, `m` = 104-108 positions, largest family 18),
   not silent.

The one-step-lag class reading is neither extended nor reversed by this
check: nothing landed at `bridged <= -2`, nothing at depth 3 with
`bridged >= 0`, and no `capacity_2 >= 3` was found. The bank's reversal
condition (iii) (`watson_lawbreak_anatomy.md`:550-553) is not fired.

The two named priced items remain PRICED, with their costs now stated from
the measured d3-leaf rate: V2-d3-leaf ~25 min (over the 10-min cap), the
op-slot residual ~142 days (`2^37`) / ~99 years (`2^45` at V2). Neither is
covered by anything in this pass: the CONV-2 check varies the unit family
over the banked masks, while V2-d3-leaf and the op-slot residual vary the
coordinate space (which consumed slots are flipped) - a machine re-run.

**Reversed by:** (i) a 3-packing witness at any of the five depth-3
carriers (proves `capacity_2 >= 3`, a law-flip under CONV-2); (ii) an exact
enumeration at a V1 carrier landing max packing 2 (decides P4 there);
(iii) a mask-level second convention (the coordinate-space axis, i.e. the
V2-d3-leaf / op-slot residual class) landing a different capacity reading.

---

## 7. HONEST SCOPE

- This pass fires neither named priced item; their cost is estimated from
  the measured d3-leaf rate, not re-measured.
- The CONV-2 check at the five depth-3 carriers can only decide a carrier
  whose union enumeration completes. A bounded carrier stays UNDECIDED; a
  witness of 3 disjoint unions would prove `capacity_2 >= 3` regardless of
  exactness.
- CONV-2 tests one convention axis (the unit family's size restriction);
  it does not test the mask extraction itself (the coordinate space),
  which is exactly what V2-d3-leaf and the op-slot residual vary - hence
  the residual is not covered by anything here.
- No claim about the rung, the law's generality beyond the measured
  cells, or any complexity class. The disagreement, if any, banks, never
  averages. P VS NP: OPEN.
