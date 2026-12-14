# V2-d3-leaf census cell - findings

Bounded subagent run, 2026-12-14, PvNP-Lean corridor. Mode grounded. No Lean
build. No P=NP or P!=NP claim; s is a constant wherever it appears; the
filters remain filters; the kernel is the arbiter. The op-slot residual was
**not started** (intractable by enumeration, ~142 days / ~99 years; design
sec 3).

## The command run

The design's exact command (sec 3), a one-cell driver over the banked engine
with the `len(leaf_sel) <= 21` inclusion rule bypassed:

```python
parallel_cell('V2-F-3bits', VARIANTS['V2-F-3bits'], 3, 'leaf',
              slot_sel=[j for j, (p, i, b) in enumerate(rec) if len(p) >= 3])
```

Driver: `scripts/v2_d3_leaf_census.py` (executes `scripts/depth_census.py`'s
prefix - the gates A-D and the schedule extent - then fires the single cell;
`depth_census.py`'s banked `OUT_JSON` was redirected to this pass's output
before its prefix executed, so the banked file was never touched).
Output: `v2_d3_leaf_out.json`. Log:
`%TEMP%\opencode\v2_d3_leaf_census_20261214_120023.log`.

## Cost, measured

- V2 depth-3 base carrier: mass 45, leaf slots 24 -> 2^24 = 16,777,216
  configurations.
- f-array: **1531.4 s** (~25.5 min) at **10,956/s** (the design projected
  ~1,498 s at 11,200/s: the estimate was 2.3% optimistic - the measured rate
  is the slower one).
- ledger: 3.9 s. Cell wall: 1535.4 s. Whole pass (gates + cell): 1563.1 s.

## Memory

- Peak working set: **69,804,032 bytes (~69.8 MB)** - the 5 s external
  sampler; the in-process ctypes call returned 0 on this host, so the
  sampler's max is banked in the JSON instead.
- Minimum free physical memory sampled: **~48.4 GB**.
- The 40 GB working-set ceiling and the 12 GB free floor were never
  approached. No kill, no breach.

## The result (per object, never averaged)

- accepted carriers: **65,536** (exactly 2^24 / 256, the same 1-in-256
  accept fraction as the four banked sibling variants at 256/65,536).
- rung counts: **{0: 65,536}** - **ALL RUNG 0**.
- landed carriers at rung >= 2: **ZERO** (max depth 0; rung2_count 0).
- nu >= 2 at all 65,536 accepted carriers; H-budget flags 0; capacity-budget
  flags 0; law-breaks 0.
- Run 905 parallel form: 65,536 re-run carriers, events <= mass-2 holds at
  all 65,536, 0 breaks.

## Reversal condition

**NOT FIRED.** No landed carrier exists, so there is no carrier at
bridged >= 0 or bridged <= -2, and no depth-3 carrier anywhere at
bridged >= 0 (the `any_carrier_bridged_ge_0` count is 0). The packing-starved
class reading is neither extended nor reversed by this cell.

## Against the frozen predictions

- The design's outcome (a) - "land rung-0 only, as the four banked variants
  did, extending the ALL RUNG 0 reading to V2" - is **CONFIRMED**: V2 is the
  fifth variant of the depth-3 leaf tier and lands rung 0 only.
- The class bank's finding 4 (the expected packing-starved shape) is
  **CONFIRMED**: no rung >= 2 carrier, so no bridged shape to contradict it.
- The cost estimate is a mild miss (2.3% optimistic), not a refutation of a
  decision-relevant prediction.
- No prediction was refuted. No floor was adjusted.

## The banked reading

The V2 depth-3 leaf-tier cell is measured and is **ALL RUNG 0**: 65,536
accepted carriers, every one at rung 0, depth 0, with the Run 905 law holding
at all of them. This covers the V2 leaf subspace of the depth-3 flip space and
leaves the op-slot residual (the coordinate subspace the leaf tier does not
flip) as the only uncovered part - still PRICED, not fired, as intractable by
enumeration. The depth-3 leaf tier now has all five variants measured, all
rung 0.
