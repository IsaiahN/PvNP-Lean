# PvNP Lean

> **P = NP ? : OPEN. Actively worked. No proof exists in either direction in this repository.**
>
> Every claim below carries its verification status. Closed items link to machine-checked proofs.
> Open items are priced, not held. This file is the glanceable status board; the full derivation
> history lives in `record/TETHER_VPVNP_TRANSFER_RECORD.md`.

Last updated: 07 Dec 2026 (the Docs-6 refresh banked (the hub and the site current at run 558: the runs 526-557 landings carded - NINE new Lean cards (Block5v G1 the class-exact function identity, Block5w the S0 Route B's discharge at the six viable windows with the counterweight full_empty_all and the fragile rungs named, Block5x the frontier's receipts' consumption - the empirical verdicts now kernel theorems: the depth witnesses, the notref word-set identity axiom-free, the w=3 collapse exhibit, Block5y G2 the forced-leaf structure theorem with g2_forced_leaf_supply FOR EVERY s and the scoped forms OrFnDatumW/SelDagOneW per the pin's scoping finding) and FIVE new data cards (the extended DAG census: depth HOLD / notref ABSORBED / w=3 COLLAPSES at n=5, the G2 leaf pin with the scoping finding and the (6,1) mismatch resolved, the coupling-relaxed verdict (a): THE WALL CLOSES at 38/38, the NAT-premise verdict: binds 29/29 with 0 slack-open and the hfrac split 6/29 rung-selective, the reduced n16-pairwise: s=1 DODGED both families and the deep rungs OUT-OF-SCOPE); the counts refreshed to 558 stamped runs; THE SYNC-HAZARD VERDICT: both OOM guards (the RUN-529 defs + the integer_cover body's guarded _build_covers_with_retry call + packing_lp's own guarded build) verified present in the workspace master AND the repo copy byte-identical, the run-469/486/greedy-first/cover-cause patches intact, the OUTPATH literal retired - no wipe found this pass; the in-flight lanes untouched: Block5q + Block5z + Block5aa)

| Question | Status | Created | Last modified | Proof |
|---|---|---|---|---|
| P vs NP | **OPEN** (no claim, no receipt, no crossing) | n/a | n/a | n/a |
| Rung 1: 3-point antichecker vs 1-term DNFs, every n >= 4 | **CLOSED (proven)** | 30 Nov 2026, 15:47 | 30 Nov 2026, 16:02 | [Solution.lean](lean/LeanReceipts/Solution.lean) |
| Rung 2: 5-point set vs 2-term DNFs, n = 8 | **CLOSED (proven)** | 30 Nov 2026, 14:28 | 30 Nov 2026, 20:08 | [Rung2.lean](lean/LeanReceipts/Rung2.lean) |
| Rung 3: 6-point set vs 3-term DNFs, n = 8 | **CLOSED (proven)** | 30 Nov 2026, 20:13 | 30 Nov 2026, 20:13 | [Rung3.lean](lean/LeanReceipts/Rung3.lean) |
| The s = 2 wall (a 2-term DNF correct on the 3-point set) | **CLOSED (proven)** | 30 Nov 2026, 15:47 | 30 Nov 2026, 16:02 | [Solution.lean](lean/LeanReceipts/Solution.lean) |
| COLLAPSE n = 7 (SAT_7 has a 3-term DNF) | **CLOSED (proven)** | 30 Nov 2026, 15:47 | 30 Nov 2026, 16:02 | [Solution.lean](lean/LeanReceipts/Solution.lean) |
| COLLAPSE n = 10 (a 13-term DNF) | **CLOSED (proven)** | 30 Nov 2026, 15:47 | 30 Nov 2026, 16:02 | [Solution.lean](lean/LeanReceipts/Solution.lean) |
| WITNESS n = 10 (balanced, 59,049 patterns) | **CLOSED (proven)** | 30 Nov 2026, 15:47 | 30 Nov 2026, 16:02 | [Solution.lean](lean/LeanReceipts/Solution.lean) |
| WITNESS n = 12 (chunked certification) | **CLOSED (proven)** | 30 Nov 2026, 13:56 | 30 Nov 2026, 17:00 | [Chunk12.lean](lean/LeanReceipts/Chunk12.lean) |
| Rung 4: 10-point set vs 4-term DNFs, n = 8 | **CLOSED (proven)** | 1 Dec 2026 | 1 Dec 2026 | [Rung4.lean](lean/LeanReceipts/Rung4.lean) |
| Rung 5 (the n=8 WITNESS ceiling): certificate subset vs 5-term DNFs | **CLOSED (proven)** | 1 Dec 2026 | 1 Dec 2026 | [Rung5.lean](lean/LeanReceipts/Rung5.lean) |
| Rung 6 / the n=8 ceiling: SAT_8 has a 6-term DNF (COLLAPSE) | **CLOSED (proven)** | 1 Dec 2026 | 1 Dec 2026 | [Rung6.lean](lean/LeanReceipts/Rung6.lean) |
| The minimum DNF size for SAT_8 is exactly 6 (both sides certified) | **CLOSED (proven)** | 1 Dec 2026 | 1 Dec 2026 | [Rung6.lean](lean/LeanReceipts/Rung6.lean) + [Rung5.lean](lean/LeanReceipts/Rung5.lean) |
| The s = 12 WITNESS (the fractional regime, n = 10): no 12-term DNF of length-10 terms is correct on the 51-point weighted certificate A12w (18 weighted ON points, total scaled weight 25; every pattern either errs on an OFF point or carries load <= 2; 25 > 12 * 2 = 24) | **CLOSED (proven)** | 2 Dec 2026 | 2 Dec 2026 | [ScratchS.lean](lean/LeanReceipts/ScratchS.lean) + [Rung12w.lean](lean/LeanReceipts/Rung12w.lean) |
| The general-s step (a uniform antichecker generator) | **OPEN, frontier-priced** | open problems | | |
| EF not p-bounded; S1_2-provable anticheckers; E-hardness; OWFs | **OPEN, frontier-priced** | open problems | | |
| P = NP or P != NP | **OPEN** | n/a | n/a | n/a |

The Created and Last modified columns are the file-system times of the proof source that
carries the receipt (NTFS creation and last-write, read by the sync script on every publish),
so they cannot drift from the artifact.

What "CLOSED (proven)" means here: the statement is compiled and checked by the Lean 4 kernel
(pure core, version 4.36.0), with the axiom profile `[propext, Quot.sound]` printed by the
checker scripts. No `sorryAx` anywhere. The axiom norm is per-theorem and audited (Run 794's consolidation sweep, 41 headline theorems, zero deviations): the certified norm is `[propext, Classical.choice, Quot.sound]` (Classical.choice enters via core's simp-proven list lemmas), with 8+ headlines stricter (`[propext, Quot.sound]` or `[propext]` pure). The Python ground agrees
with every Lean receipt by brute force.

---

## What this is

This repository is the receipt layer of a longer research record. The program: turn the
P vs NP question into a ladder of small statements, prove each one in a machine checker, and
measure how the ladder behaves. The toy setting is SAT_n over dense padded binary formula
encodings, with s-term DNFs as the proxy circuit class. The point of the toy is not to solve
P vs NP. The point is to have a place where every step is either machine-checked or explicitly
priced, so that nothing quietly becomes a claim.

The master derivation record (456 numbered runs, each stamped with what was found, what was
wrong, and what would reverse it) is in `record/`. The interactive maps are in `docs/`.

## What has been proven (the novel parts)

1. **The canonical 3-point antichecker, uniform in n.** For every n >= 4, three explicit points
   kill every 1-term DNF pattern for SAT_n. Proven by case analysis in Lean: five miss cases and
   one covering case. No enumeration. This is the only rung with a closed form so far.
2. **The dual-measure method.** Rungs 2 and 3 are certified by a counting argument rather than
   enumeration: place the uniform measure on the ON points of the antichecker set; if every
   subcube avoiding the OFF points covers at most M ON points, and the ON mass exceeds s*M, then
   no s-term DNF is correct on the set (a cover would give mass at most s*M). Rung 2: M = 1,
   mass 3 > 2. Rung 3: M = 1, mass 4 > 3. The M = 1 claim itself is verified by a complete scan
   of all 3^8 = 6,561 subcubes at the Python ground, and the per-pair geometry (a cube covering
   two ON points must contain an OFF point) is proven in Lean by case analysis.
3. **The Pointwise3 / stepSat / geo_gen machinery.** The Lean formalization of the per-pair
   geometry as one induction with no hypothesis threading: a pointwise triple-relation
   (`Pointwise3`), a per-position fact (`stepSat`), a recursion (`geo_gen`), then generated
   pigeonhole trees. Rung 3's proof reuses rung 2's machinery verbatim; the pigeonhole tree
   (4 points in 3 cubes) is generated programmatically.
4. **The certified sharp-threshold fact.** At polynomial size, witness = separation. The rungs
   do not stack: the last rung is as hard as the whole problem. This is the reason the ladder is
   a measuring instrument and not a staircase.
5. **The per-k trichotomy and the fixed-n ceiling.** For each problem size k there are three
   possible worlds: WITNESS (an antichecker set exists and is printable), GAP (it exists but is
   not printable), COLLAPSE (a small circuit/DNF classifies everything correctly). At any fixed
   n the rung ladder terminates: past the minimum DNF size for SAT_n, no antichecker can exist,
   so the fixed-n ladder ends in COLLAPSE. n = 7 is the worked example: SAT_7 has a 3-term DNF,
   so no antichecker exists there at all (receipt7).
6. **The chunked certification pattern.** The n = 12 witness is certified as 32 independent
   chunks of 2^15 checks each, the receipt being the conjunction of the chunk propositions.
   This circumvents the memory axis of the kernel's limits and is the template for scaling the
   finite checks.

## What is not proven

1. **The s-strata beyond the certified ones.** The table's rung 4-6 rows are the n = 8
   WITNESS rungs — CLOSED (proven, 1 Dec 2026). The open axis is the S-STRATA ladder: the
   apex is REDUCED to the per-s instance family (`ApexRemaining`; Run 744), and the strata
   recursions — the per-s scan receipts beyond the certified instances — are the remaining
   content. The dual-measure pattern that closed the early strata (M = 1) breaks where
   M = 2 appears (the mixed certificate: per-pair geometry plus a separate argument for the
   co-coverable pairs).
2. **The general-s step.** A uniform generator: for every budget s, produce a small antichecker
   set with a short proof that it kills every s-term DNF. This is the closed form the ladder is
   searching for. It is not testable by finite computation; it is provable or refutable only by
   new mathematics. If found in feasible form with S1_2-provable correctness, it discharges one
   of the four open premises and the general-s step at once.
3. **The four open premises.** EF not p-bounded; S1_2-provable anticheckers; E-hardness
   (a hard truth table as the generator's input); one-way functions. Each is priced at the
   frontier, certified three independent ways, and none is discounted.
4. **P vs NP itself.** Nothing in this repository proves, disproves, or approximates P = NP.
   The word "receipt" in this repo always means a machine-checked statement about the toy.

## The shape of what an answer must look like

The record reduces the question to a truth table with two leaves and a standing cell:

- **WITNESS leaf (P != NP side):** an explicit, printable antichecker: a small set A of inputs
  and a verifier showing every polynomial-size circuit errs on A, plus the print chain (the
  construction is feasible and its correctness is provable in the weak theory). The rungs are
  finite, hand-sized rehearsals of this leaf.
- **COLLAPSE leaf (P = NP side):** an explicit small circuit (or DNF term family) that
  classifies SAT correctly at some n where anticheckers were hoped for. receipt7 is the toy
  version: SAT_7 genuinely has a 3-term DNF, so the n = 7 ladder is empty.
- **GAP (where we stand):** antichecker sets exist for the budgets tested but are not printable
  by any known efficient procedure. The Kabanets-Cai wall is the certified reason: an efficient
  procedure that finds hardness certificates would be an easy natural property breaking
  pseudorandom generators.

Any resolution of P vs NP through this lineage must land on one of the two leaves with a
ground-certified receipt: a finite object (a set and verifier, or a circuit) plus a
machine-checked correctness proof. Conditional implications do not land; they are recorded as
filters.

## The conditionals (proved implications in the map)

The map around the ladder holds one composition, eight inclusion rules and three proved
conditional implications. The load-bearing ones:

- **The complement-seal route:** NP != coNP implies EF not p-bounded. This is the cheapest
  known edge into the print chain, and it is one-directional.
- **The Upton-Young conditionality:** antichecker set existence is conditional on hardness
  premises. The set A in the WITNESS leaf does not come for free; it is exactly as hard as the
  hardness premise feeding it.
- **The Kabanets-Cai wall:** an efficient hardness-certifying test would break natural proofs
  and pseudorandom generators. This is the standing reason no one has built the generator.

Each conditional is recorded with its reversal condition. Convergence, analogies and agent
flags are filters, downgraded on sight (see `record/reverser_flag_notice.md`).

## The collapse on certain levels

Two collapse phenomena are certified and should not be confused:

1. **The fixed-n ceiling.** At any fixed problem size n, the antichecker ladder terminates:
   past the minimum DNF size of SAT_n every point set is correctly classified by some s-term
   DNF, so the ladder's last rung is a COLLAPSE receipt. This is a feature of the instrument:
   each n gives a bounded measurement window, not an ascent.
2. **The small-n collapse.** At n = 7 the collapse happens immediately (a 3-term DNF for SAT_7
   exists), which is why the WITNESS receipts start at n = 8. The boundary between COLLAPSE and
   WITNESS as n grows is itself measured (n = 7: COLLAPSE; n = 8, 10, 12: WITNESS at growing
   set sizes; the minimum DNF size at n = 10 is 13 terms).

## Repository layout

```
PvNP-Lean/
├── README.md            this status board and guide
├── lean/                the LeanReceipts package (pure Lean core 4.36.0)
│   ├── LeanReceipts/    Statement, Solution, Rung2, Rung3, Chunk12, Challenge
│   ├── scripts/         axiom-purity and receipt checkers
│   └── lakefile.toml, lean-toolchain
├── runs/                the run data: extraction, generation, closure, verification scripts
├── record/              the master derivation record, the census, the notices, the data files
└── docs/                the interactive maps and the converted documents (cross-linked; served by GitHub Pages)
```

## Verify

```
cd lean
lake build
lake env lean scripts/PrintAxioms.lean
```

Expected: the build completes with warnings only in Challenge.lean (the `sorry` frontier is
there by design: it mirrors what is proven so the gap between claimed and proven is visible).
PrintAxioms prints each receipt's axiom list; the honest profile is `[propext, Quot.sound]`.

## The maps and documents

- [Literature graph](docs/problem_space_graph.html): the L0-L5 map of the literature and the import ledger.
- [P vs NP Venn](docs/p_np_venn.html): the grounded Euler-Venn map of the problem space.
- [Proto instrument](docs/proto_instrument.html): the failing-residual instrument.
- [The record](docs/record.html): all 456 runs, stamped.
- [The census](docs/census.html): theorem classes and ranks.
- [The truth table](docs/truth_table.html): the per-k trichotomy data.
- [The receipts](docs/receipts.html): the Lean artifact guide.
- [Why this program exists](docs/why.html): the deep why, in full.

## Why this program exists

The short version: not to win, but to make sure that if the win is reachable from here,
everything between here and there is already built and already true.

- **Why a toy ladder instead of direct attacks:** every known technique for P vs NP dies on a
  certified wall (relativization, natural proofs, algebrization). So the record builds the
  small things that must be true if the big thing is true, and measures how they grow. If
  P != NP, antichecker sets exist and are printable at every scale. If P = NP, small DNFs
  compute SAT at checkable sizes. Either way the toy tells the truth, because everything in it
  is machine-checked.
- **Why Lean:** the failure mode of this work is not being wrong; it is thinking you are right.
  A claim that is not machine-checked is a filter, never a verdict. Lean's kernel is the one
  judge that cannot be sweet-talked.
- **Why the ladder's shape matters:** the rungs are rehearsals of the WITNESS leaf; the
  COLLAPSE receipts (n=7, n=8) are rehearsals of the other leaf; and the place where the
  certificate's form changes (the integral-to-fractional transition at s=12) is data any
  closed-form proof must explain.
- **Why keep circling:** the residual either shrinks or the wall gets located more precisely.
  Neither is a reason to stop. The only stopping condition is a ground-certified receipt.

The full statement: [Why this program exists](docs/why.html).

## A note on honesty

The figures and the method this record runs on (the Tether figures and WATSON) are cited in the
record. Nothing here is a claim about the world; everything is either machine-checked, measured
at the Python ground, or explicitly marked as open and priced. When a result was wrong, the
record says so and keeps the retraction (run 190 retracted its own first extraction verdict).
The status header at the top of this file is the single source of truth for what is open and
what is closed.
