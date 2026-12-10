# Q81 — THE q = 3 TEST: CAN THE COMPLETION BUILD THE q = 3 TRUNCATED
# PLANE?

Written 2026-12-09. Subagent pass over Run 987's pose, Python only, through
the banked operator (`scripts/q73_operator.py`, Run 982's landed engine) +
the banked census data. NO LEAN BUILD (the crash guard). NO P=NP OR P≠NP
CLAIM anywhere — the test is about the TOYS grammar's completion; the
filters remain filters; the kernel is the arbiter. This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps).

Bank list: `scripts/q81_q3test.py` -> `q81_q3test_out.json` +
`q81_q3test_registration.json` (Phase 0, frozen first) + the unique log
`Temp\opencode\q81_q3test_20261209_023837.log` (compute ~34 min: the
census scan 810 s + the skip resolution + the variants + the pad line; the
no-erase discipline: the two discarded BK pivot variants' symptoms are in
the session's exploration logs and the registration records the final
instrument). Consumed VERBATIM: `scripts/wf_v3_attempt.py` (the banked f,
imported, never reimplemented), the descent machine / comp_scan /
mult_pack / tau_hitting / parse_variant transcribed verbatim from
`scripts/q73_operator.py`, and the banked census JSONs
(`q67_band_out_full_census_5to19.json`, `q67_depth2_receipts.json`,
`poseb_variants_out.json`).

---

## The header

```
DECIDES:     the corridor's depth row's construction target.  If the
             completion CAN assemble the q = 3 truncated-plane shape (an
             intersecting family with tau = 3, nu = 1, per-component
             surplus 2) -> the depth row OPENS as a confirmed-reachable
             construction target and the pose's falsifier (Run 905's law
             + the Run 984 trade-off transfer) CANNOT fire — no
             signature-level depth ceiling banks; if the completion
             provably cannot -> the signature-level depth fact banks and
             feeds Q79.  Either way the next act is decided: reachable ⇒
             Pose B's next variant is judged by the PURE-assembly (the
             q = 3 material as an unbridged component) and then the q = 4
             rung; provably-cannot ⇒ the depth ceiling is the family's.
             VERDICT LANDED: BUILDABLE (with the pose arithmetic
             corrected) — see §6.
HOURS:       ~1 agent-session (the context read + the arithmetic
             verification + the census mining + the consolidated pass
             ~34 min compute + this report; no builds).
PRIOR CASE:  Run 927/930 (the q = 2 anatomy: the point-free triple, the
             (P, C) certificate, the two-units template, the pad rule);
             Run 939 (the depth-2-confined clause — the wall clause this
             test re-reads as a construction target); Run 950 (the two
             mechanisms: #1 the bridges owns the consumed cells, #2 the
             packing rise owns the deep cells); Run 984 (the V3/V4
             transfer legs: V3's depth ceiling, V4's 32 depth-2 cells);
             Run 987 (this pose).  No earlier pass tested a catalogued
             hypergraph construction against the grammar's realizable-
             mask structure — this is the first.
ANALOGUE:    the combinatorial-design catalogue: the truncated projective
             planes (Erdős–Lovász) as the field's catalogued family of
             intersecting hypergraphs with unbounded covering number,
             here read as the corridor's construction BLUEPRINT and
             tested against the grammar's realized-mask structure rather
             than assumed; the Fano plane (STS(7)) as the smallest tau-3
             intersecting object — and, it turns out, the exact uniform
             form the completion BUILDS.
LIMIT:       toy scale (the census 13..19 full-exact + the pad line at
             20..22; the full 20..22 populations not censused in this
             pass); the tau-3-detection instrument exact per cell
             (max-clique enumeration complete, or budget-reported and
             never guessed: 1 cell of 7,297); the PURE-ASSEMBLY law
             measured, NOT derived (the grammar-rule-level derivation
             queued — the honest (b)-residual); no P=NP or P≠NP claim
             anywhere.
```

---

## §0 THE ONE-LINE CLAIM

**The q = 3 truncated-plane SHAPE is buildable — the parse grammar's
completion assembles intersecting families with τ = 3, ν = 1 (per-
component surplus 2) in 450 census cells, growing 1 / 15 / 81 / 353 with
width 16..19, including the FANO PLANE ITSELF as an exact uniform 7×3
sub-family — so the pose's falsifier fails and no signature-level depth
ceiling banks; what remains blocked is the PURE/UNBRIDGED assembly (the
measured law: every pure-intersecting residue stops at τ_C = 2, the q = 2
plane is the largest pure intersecting component) and the surplus-3 rung
(q = 4).** And the pose's arithmetic is corrected by hand before
simulating: the truncated plane of order q carries surplus **q − 1**, so
the pose's "per-component surplus 3" belongs to the q = 4 rung.

---

## §1 THE q = 3 STRUCTURE, SPECIFIED EXACTLY (the arithmetic verified)

### §1.1 The catalogued construction (Erdős–Lovász), verified by construction

The **truncated projective plane of order q**: take PG(2,q) (q²+q+1
points and lines, each line q+1 points, each point q+1 lines, any two
lines meeting exactly once), delete a point P **and the q+1 lines through
P**.  The remaining **q² lines** — each of size **q+1**, using all q²+q
remaining points, each point on exactly **q** lines — form a
pairwise-intersecting family: **ν = 1, τ = q, per-component surplus
τ − ν = q − 1** (a cover must hit all q² lines, each point covering
exactly q of them; the q non-P points of any deleted P-line are a min
cover).  Verified by construction at q = 2, 3, 4 (GF(4) arithmetic
included), `q81_q3test_out.json` `arithmetic`:

| order q | edges | edge size | points | τ | ν | surplus |
|---|---|---|---|---|---|---|
| 2 | 4 | 3 | 6 | 2 | 1 | **1** |
| 3 | 9 | 4 | 12 | 3 | 1 | **2** |
| 4 | 16 | 5 | 20 | 4 | 1 | **3** |

### §1.2 The pose's literal guess, checked and REFUTED (all three counts)

"Fano plane minus a point: 6 lines remain … τ = 3" — **wrong on all three
counts**: Fano minus P leaves **7 line-traces** (4 intact 3-lines + 3
truncated 2-lines), not 6; the 3 truncated lines are pairwise **DISJOINT**
(so all 7 is not an intersecting family); the 4 intact lines are pairwise
intersecting with **τ = 2, not 3**.  The honest q = 3-class objects
(intersecting, τ = 3, ν = 1) are:

- the **order-3 truncated plane**: 9 uniform 4-set masks on 12 points,
  each point on exactly 3 (surplus 2); and
- **the Fano plane ITSELF** — the untruncated plane of order 2: 7 uniform
  3-set masks on 7 points, each point on exactly 3 (τ = 3, ν = 1,
  surplus 2).  The pose's construction guess stopped one truncation short.

### §1.3 The arithmetic correction banked

The pose's "the depth = the per-component surplus **3** measured" belongs
to the **q = 4 rung** (16 five-sets, τ = 4, surplus 3).  The **q = 3
rung carries surplus 2** — which happens to be exactly the grammar's
measured per-component record (Run 987's τ_C 7 / ν_C 5 = 2).  The test's
verdict numbers below are quoted in the corrected arithmetic.

---

## §2 THE REACHABILITY TEST OVER THE BANKED CENSUS (7,297 cells, 13..19)

The instrument: per cell, the conflict components of the banked minimal-
mask residue; per component and per sub-layer, **all maximal cliques** of
the conflict graph enumerated (Bron–Kerbosch with pivoting, the
open-neighborhood pivot), each clique's τ tested by the exact 1-/2-cover
scan (τ ≥ 3 ⟺ no 1-cover and no 2-cover — exact, cheap).  Two
instrument-variant refuters fired and were caught by the asserts before
any number was banked: the closed-neighborhood pivot (the pivot excluded
itself — a mask intersects itself — collapsing the enumeration to zero
terminals) and its "fix" that still excluded the pivot; the correct
open-neighborhood form (the pivot is itself branchable) was validated on
the hand-checkable cases (triangle → 2, star → 1, the Pasch+killers
witness → 3, the Fano plane → 3) plus the **4-mask theorem** over 300
random families (every ≤ 4-mask pairwise-intersecting family has a
2-point transversal — x ∈ A∩B, y ∈ C∩D — so a τ-3 intersecting family
needs ≥ 5 masks).  Complete at every cell but one: 0 budget-skips except
2 cells at the 3M-node cap, one resolved complete at the 12M cap, one
left budget-reported (§2.3).

### §2.1 THE TAU-3 POPULATION: BUILDABLE, GROWING

**Cells hosting a τ ≥ 3 intersecting sub-family: 450** (1 at n = 16, 15
at 17, 81 at 18, 353 at 19; 54 of them deep cells) — the q = 3 SHAPE
CLASS is assembled by the completion, and its population GROWS with
width (the max-clique-τ histogram: the τ-3 column rises 1 → 15 → 81 →
353 while the τ-2 column dominates).  **The max clique-τ anywhere in the
census is 3** — no τ-4 (surplus-3-shape) intersecting material exists at
the census widths.

### §2.2 THE EXACT CATALOGUED FORMS

- **The Fano plane is BUILT**: 4 exact uniform 7×3 sub-families (2 cells
  × 2 witnesses each), e.g. at `1110111110000001000`:
  {4,9,13},{4,10,11},{4,12,14},{9,10,14},{9,11,12},{10,12,13},{11,13,14}
  — 7 three-set masks, pairwise intersecting, 7 points, each point on
  exactly 3, and every point-pair in exactly one edge (21 = 7·3): the
  unique Steiner triple system **STS(7) = the Fano plane**, τ = 3, ν = 1,
  surplus 2 — the catalogued q = 3-class object, assembled by the
  completion from the grammar's own realized 3-set masks.
- **The order-3 truncated plane (9 uniform 4-sets) is NOT built**: 0 hits
  (the uniform-layer BK, complete).  The completion's τ-3 material is
  mixed-size (the 450 witnesses run 3- to 7-set masks).

### §2.3 The budget-reported cell (honest, never guessed)

`1011000100000000000` (n = 19): the max-clique enumeration hit the node
budget with best-so-far 3; the cell's own τ_multi = 4 bounds every
clique τ ≤ 4; 4,000 randomized restarts also cap at 3.  So its exact max
is 3-or-4 — the ONLY open τ-4 candidate at the census widths — reported,
never guessed.

### §2.4 THE PURE-ASSEMBLY LAW (measured, complete at 6..19)

**Every pure-intersecting residue has τ_C = 2.**  251 cells have their
WHOLE multi-mask residue pairwise intersecting (one clique component):
250 of exactly 3 masks + ONE of 7 masks (`1111011101110001000`, 7
three-sets on 6 points, τ = 2) — **all with τ_C = 2**.  The q = 2
truncated plane is the LARGEST pure intersecting component the
completion builds; the q = 3 component NEVER appears pure.  This is
COMPLETE at the census widths by the population argument: a pure τ ≥ 3
residue has component gap ≥ 2, so cell depth ≥ 2 → a deep cell → one of
the 174 (all checked: none) — and at 6..12 the census has 0 band cells
at all.  The τ-3 material always comes EMBEDDED in packing-rich
components (83–109 masks, τ_C 7–8 / ν_C 5–6, non-clique — Run 950's
mechanism #2 owns them).

---

## §3 THE BYTE-ANCHOR (the frozen refuter)

All 449 named carriers re-derived through the banked f
(`wf_v3_attempt.ftab_for` + comp_scan) and byte-compared against the
banked receipts: **449/449 byte-equal** (the minimal-mask families, s1,
H, ν).  ONE MISMATCH WOULD HAVE BEEN A REFUTER.  No buildability claim in
this pass rests on the abstract construction's existence alone — the
CATALOGUED-BLUEPRINT GUESS is discharged: every claim runs through the
banked realized-mask structure.

---

## §4 THE q = 2 BASELINE: HOW THE COMPLETION BUILT THE q = 2 TRIANGLES

- **The descent paths (the operator's machinery):** the 174 deep cells'
  parents are 173 **pad-accepted** accepted carriers + 1
  **suspended-completion** (the deepest cell `1111010101110001000`'s
  parent `111101010111000100`).  The deep cells ride the PAD route (the
  banked pad rule: pads preserve τ and ν exactly, Run 930) from their
  crossing-step ancestors; Run 982's D.2 predicted all 174 families from
  the parents' states alone.
- **The q = 2 triangles as STANDALONE components:** the depth-1 cells'
  gap-1 components are the {a,b},{a,c},{b,c} 2-mask triangles
  (τ_C = 2, ν_C = 1 — the q67 anatomy's unit), and the 251 pure
  residues (§2.4) bank the q = 2 plane as the WHOLE residue, unbridged.
  **The completion builds the q = 2 plane as an unbridged component
  routinely (251 cells); it never does so for q = 3.**

---

## §5 THE FORWARD LEGS: THE VARIANTS AND THE SCALED WIDTHS

### §5.1 V3/V4 (Run 984's transfers)

- **V3:** the banked depth column stands — max depth 0 through 13, depth
  1 only at n = 14, the rung 2 NEVER held: V3's completions never reach
  the depth-2 rung at all; the q = 3 ask is out of V3's reach.
- **V4:** the engine re-derived byte-equal (accepted counts anchored at
  every width 5..14); its 32 depth-2 cells reproduced exactly; and V4's
  completions **DO build the τ-3 material once**: at n = 14, carrier
  `10110000000000`, a 12-mask witness (3 three-sets + 9 four-sets on 9
  points), pairwise intersecting, **τ = 3 exactly** (min cover {5,6,7}),
  ν = 1.  0 pure-intersecting residues in all 32 cells.

### §5.2 The falsifier's verdict

The pose's falsifier ("if both variants' completions PROVABLY CANNOT
assemble the q = 3 component, the grammar family's depth ceiling is a
SIGNATURE-LEVEL fact") **CANNOT FIRE**: the parse grammar's completion
assembles the τ-3 material in 450 cells and V4's in one — the premise
("provably cannot assemble") is FALSE at the material level.  **No
signature-level depth ceiling banks from this test.**  The candidate
signature-level law that SURVIVES is the **PURE-ASSEMBLY law** (§2.4:
pure-intersecting residues stop at τ_C = 2) — measured in the parse
grammar (251/251), in V4 (0 pure residues, none above τ 2), and
consistent with V3's ceiling — stated as a MEASURED law; the grammar-
rule-level derivation is the queued leg (the honest (b)-residual: the
law is NAMED, its mechanism attributed to Run 950's mechanism #2 — the
packing rise always couples the intersecting material with disjoint
siblings — but not yet derived from the step function).

### §5.3 The pad line at the scaled widths 20..22

Through the banked ftab (20/21/22 built fresh): **s1/H/ν preserved at
every pad** (the banked pad rule verified fresh), the residues grow
(80 → 107 → 175 → 239 multis on the first line) and stay non-clique, and
**the τ-3 material PERSISTS at every measured pad** (12/12 pads, witnesses
found; up to 68-mask witnesses at n = 22).  The scaled widths do not
change the verdict.  Honest scope: the full 20..22 populations are not
censused in this pass (the tiered census's fail cells are not banked with
families); the pad line is the measured extension.

---

## §6 THE VERDICT AND THE DEPTH ROW

**(a) BUILDABLE — with the pose arithmetic corrected.**  The corridor's
depth row **OPENS**: the construction target is confirmed reachable at
the material level.  Precisely:

1. **The q = 3 SHAPE CLASS (intersecting, τ = 3, ν = 1, surplus 2) is
   assembled**: 450 cells, growing with width, τ exactly 3, through the
   banked f.  **The Fano plane itself is the built exact uniform form**
   (4 witnesses); the order-3 truncated plane (9×4) is not.
2. **The recipe's full form remains unmet** — the plane as an UNBRIDGED
   PURE component carrying the depth: the PURE-ASSEMBLY law (measured,
   complete at 6..19) blocks it.  The embedded τ-3 material is
   LOAD-BEARING for ONE unit of the depth in 17/40 tested deep cells
   (removing the τ-3 sub-family drops the cell depth 2 → 1) and a
   passenger in 23/40 — it never carries the full depth-2 by itself.
3. **The surplus-3 rung (q = 4) is not reached**: max clique-τ = 3
   everywhere measured, max per-component gap = 2; one budget-reported
   cell is the only open τ-4 candidate (bounded ≤ 4).
4. **Pose B's next variant target, CONFIRMED**: a completion judged by
   whether it assembles the τ-3 material PURELY (as an unbridged
   component with gap 2 — the recipe's full form) and then the q = 4
   rung.  V3 fails at depth 2 entirely; V4 reaches the material once at
   n = 14 but never purely.

**What the corridor's depth row now says:** Run 939's depth-2-confined
clause was a wall clause; Run 987 re-read it as a construction target
with a catalogued blueprint; THIS TEST LANDS THE RE-READ: the blueprint's
q = 3 shape is not just catalogued — the completion already builds it
(450 cells, the Fano plane included), so the depth row's construction
target is confirmed reachable and the binding constraint moves to the
ASSEMBLY form (pure/unbridged) and the q = 4 rung.  The depth lever's
abstract ceiling stays unbounded (the truncated planes, surplus q − 1);
the grammar's realized per-component ceiling is 2, reached both ways —
the packing-rich mechanism-#2 components AND the τ-3 intersecting
material's one-unit contribution.

**The Q79 feed (the free-theorem question, from the depth side):** the
trade-off clause does NOT extend to a signature-level depth ceiling —
the material is buildable, so the Run 984 transfer's premise fails.
The candidate free theorem is the **PURE-ASSEMBLY law**: every
completion's pure-intersecting residue has τ_C ≤ 2.  It holds in the
parse grammar (251/251) and V4 (0/32 above τ 2) and is consistent with
V3's ceiling — three grammars, one measured law.  Deriving it from the
signature (the append-one-bit step over the two-kind alternation) is the
queued leg; if it derives, the corridor's pure-assembly target is
signature-blocked and the depth escape must leave the signature — the
same conclusion shape as Run 985's Q79, now anchored on measured data.

---

## The refuters (frozen / honored)

1. **THE FROZEN REFUTER (carried verbatim — HONORED):** every
   buildability claim through the banked f — the 449/449 byte-anchor
   (§3); the q = 3 arithmetic verified BY CONSTRUCTION before any census
   claim (§1); the detection instrument validated on hand-checkable
   cases; one cell budget-REPORTED, never guessed.  A buildability claim
   from the abstract construction's existence alone would have been the
   CATALOGUED-BLUEPRINT GUESS — none is made.
2. **The instrument refuter (self-caught, banked):** the two discarded
   BK pivot variants (the closed-neighborhood forms) were caught by the
   zero-terminal symptom before any census number was banked; the
   correct open-neighborhood pivot is the banked instrument.
3. **The relabeling refuter (carried — QUIET):** every quoted number is
   from the on-disk banked files or this pass's own freshly computed and
   registered objects; the (P, C) certificate, the depth law, and the
   mechanisms are quoted under their banked names.
4. **The scoping refuter (self-imposed — HONORED):** the full 20..22
   populations are not censused here (the pad line only); the
   PURE-ASSEMBLY law is measured, not derived (the (b)-residual named);
   one cell's exact max is budget-reported; no uniformity claim beyond
   the measured populations.

## The honest boundary

No Lean build.  No P=NP or P≠NP claim anywhere — every object above is a
census, a certificate shape, a measured law, or a construction test about
the decode algebra's own strings at n ≤ 22 through the banked f; the
filters remain filters; s = 8 is a constant; the kernel is the arbiter.
Named open objects carried, not closed: (i) the PURE-ASSEMBLY law's
derivation from the signature (Q79's leg); (ii) the q = 4 rung and the
pure/unbridged assembly (Pose B's next variant target); (iii) the full
20..22 populations' tau-3 census (the tiered data lacks families);
(iv) the one budget-reported cell's exact max.  Circle.

Prior cases: Run 987 (the pose), Run 984 (the variant legs + the
trade-off transfer), Run 982/981 (the operator), Run 950 (the two
mechanisms), Run 939 (the depth-2-confined clause), Run 937 (the band
census + the depth law), Run 930/927 (the (P, C) certificate + the
under-consumption autopsy), Run 905 (the zero-leak law).  This file
adds: the truncated-plane arithmetic verified at q = 2, 3, 4 with the
pose's construction guess refuted, the corrected surplus rungs, the
τ-3 shape class measured GROWING in the grammar's own census (450
cells), the Fano plane built as an exact uniform sub-family, the
PURE-ASSEMBLY law measured complete at 6..19 across three grammars, the
contribution test (17/40 load-bearing at one unit), the variants'
verdicts, the pad line at 20..22, and the falsifier's failure.  The
corridor's depth row now says: the q = 3 shape is REACHED; the pure
assembly and the q = 4 rung are the standing construction targets.
Circle.
