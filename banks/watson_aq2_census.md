# A-Q2 — THE TIED-OPTIMUM CENSUS: WHAT DETERMINES THE FOUND VERTEX'S CLASS? — MEASURED VERDICT: **(iii) MIXED — the class is a PATH COIN at exactly the two cells Run 870's divergence lives on, and path-free everywhere else**

Working dir `C:\Users\Admin\Desktop\decode`. Python ground truth first:
`scripts\watson_aq2_census.py` → `aq2_census_out.json` (smoke-stage results preserved in
`aq2_census_smoke_out.json`; the anomaly-resolution probes in `scripts\aq2_probe_vertex.py`
and `scripts\aq2_probe_nocross.py`; extraction tables via `scripts\aq2_extract1.py`,
`scripts\aq2_extract2.py`). The certified pipeline of Run 870 (`scripts\watson_a2_gap.py`)
is REUSED verbatim — banked A lists, the maximal OFF-avoiding cubes (Berge), the exact
rational certification; the banked exact optima (`a2_gap_out.json`, 80 cells), den classes
(`q2_grid_out.json`), M_supp (`q2_discriminator_out.json` + `corpusC_msupp_new.json`) and
w-maps (rung jsonls + A12w) are QUOTED, zero re-enumeration of any banked table. **566
variant-solves over 19 cells, 553 certified exactly in rational arithmetic (13 uncertified
interior iterates, priced); NO P=NP OR P≠NP CLAIM ANYWHERE — the census is about the TOY
pipeline's determinism; the filters remain filters.**

---

## 0. THE FIVE-LINE HEADER

- **DECIDES**: whether the found vertex's class at the tied cells (the banked den-class =
  the flicker's regime) is a PROPERTY of the problem's vertex structure or a SOLVER ARTIFACT
  of the path. **Measured answer: MIXED, with the divergence exactly located.** At the CLASS
  level (integral vs fractional): 17 of 19 cells are path-invariant (the 13 positive-gap
  cells fractional under all 31+ certified paths — forced, never an integral return; the 4
  gap=0 cells n12-s25, n14-s13, n14-s29, n16-s13 integral under all certified vertex-paths);
  **2 of 19 cells are CLASS-PATH-DEPENDENT: n12-s23 and n12-s24 — precisely the two cells of
  Run 870's refuter divergence.** At the STRUCTURE level (which vertex within the class):
  12 of 19 cells path-dependent, 7 invariant (3 forced cells n14-s16/18/19 with a single
  half-vertex across all 31 certified paths; 4 gap=0 cells single-vertex).
- **HOURS**: ~2.5h: the two-form instrument (maximal-cube LP + the exact full-pattern
  union-of-refinements LP), 18 cube-form + 14 full-form path variants per cell, one pass
  over the 19 cells (~52 min), the two probes (the exact vertex-rank tests; the banked-call
  reproduction census), the bank.
- **PRIOR CASE**: Run 870's full autopsy (`watson_a2_gap.md` §5a — the death cell's anatomy:
  LP 25 = nu* integrally attained, banked w = 17×1+7×(2/3)+10×(1/3), M_supp = 3, tied optima
  of both kinds); the banked exact LP/ILP optima (a2_gap_out.json); Q2's discriminator and
  Campaign C's M_supp scans; the banked w-maps; the banked 414,694-pattern count (Run 870
  §5a) — reproduced here as the full-form row count at n12-s24; the banked 25-point packing
  exhibit (reused as a warm start, re-verified pairwise non-co-coverable at run time).
- **ANALOGUE**: degeneracy/alternative-optima behavior of LP implementations — WHICH optimal
  vertex a pivoting rule (or a redundant-row formulation, or a presolve reduction) lands on;
  the classical question, asked of the toy pipeline's own banked vertices under a controlled
  two-axis sweep (model form × solver options × order × start).
- **LIMIT**: the census re-runs the banked pipeline's LP only (the two banked forms; no
  reformulation, no new points; the two 3^12 scans (n12-s23, n12-s24) verify the
  union-of-reductions against the banked instrument's own enumeration). The full-form sweep
  is CAPPED at 6M rows: skipped at n16-s12/s13/s14 (the exact union counts 41,345,873 /
  41,345,873 / 41,231,985 — banked as priced numbers; the cube-form sweep covers those
  cells). The barrier-no-crossover variant returns the INTERIOR iterate, not a vertex: 13
  such runs failed exact certification (excluded); 6 certified (4 at forced cells — class
  unchanged; **1 at n14-s13, exact-rank-tested NOT a vertex (21/22) — the fractional-optimal-
  FACE datum**; 1 at n16-s13, integral). Vector-exact reproduction of the banked w: 12/16
  full-form-solved cells; the other 4 (n10-s12, n12-s12, n12-s23, n14-s13) reproduce the
  CLASS but a different support (same value, same den class, different vertex).

## 1. THE INSTRUMENT AND THE TWO FORMS (the census's discovered second axis)

The banked w-maps were produced by the rung campaigns' own LP — `rung_n12.py`'s
`packing_lp`, verbatim: `linprog(c=-1, A_ub=A, b_ub=1, bounds=(0,None), method='highs')`
over **ALL admissible patterns** (the full OFF-avoiding cube family, e.g. 414,694 rows at
n12-s24). Run 870's certified pipeline instead solves the **maximal-cube form** (R3: 323
rows at n12-s24 — every admissible cube dominated by a maximal one; exact for the feasible
region and the optimum). The census therefore runs BOTH forms per cell — verified against
the banked instrument's own complete 3^12 scans at n12-s23 (415,334 rows) and n12-s24
(414,694 rows, Run 870's banked count digit for digit; `aq2_probe_vertex.py`):

- **CUBE form** — 18 path variants (the HiGHS option set: presolve on/off × solver
  choose/dual/primal/barrier±crossover × pivoting rule Dantzig/Devex/steepest × seeds 1/42;
  the ILP-order variants; the warm-start variants).
- **FULL form** — 14 path variants, headed by `full:sci-default` = the banked instrument's
  exact call (verbatim scipy linprog). The full row set is built EXACTLY as the union of the
  **refinements** of the maximal cubes (every admissible pattern extends to a maximal one;
  refinements of OFF-avoiding cubes stay OFF-avoiding).

Certification discipline unchanged: every found x is snapped to exact Fractions and
re-verified against the MAXIMAL-CUBE family (loads ≤ 1, 0 ≤ x ≤ 1) and accepted only when
its exact value equals the banked exact LP optimum — 553/566 certified.

## 2. THE ANOMALY RESOLUTION (subsidiary pre-registration (c) fired, then resolved)

**(c) fired at the first smoke**: on the cube form, NO variant — including the default path
and a warm start AT the banked w — reproduced the banked w at any cell. The mandated
resolution, before any verdict:

1. **Provenance**: the banked w is the rung instrument's own LP output (`rung_n12.py` line
   56–58: `w = {x: float(res.x[i]) ...}` from the FULL-pattern `packing_lp`), stored in the
   rung jsonls (dated Dec 1–2, 2026 — the current scipy 1.18.1/HiGHS stack; version drift
   ruled out).
2. **The exact reproduction**: re-running that exact call TODAY on the banked A lists
   reproduces the banked w **exactly** at n12-s24 (17×1+7×(2/3)+10×(1/3), `w_match=True`),
   n14-s30 (23×1+3×(3/4)+8×(1/2)+5×(1/4), `True`) — and across the whole census at
   **12/16 full-form-solved cells vector-exact, 16/16 class-exact** (the 4 exceptions return
   the same class on a different support: n10-s12, n12-s12, n12-s23, n14-s13).
3. **The banked w is a genuine VERTEX** (exact rational rank test on the tight-constraint
   gradients): n12-s24 thirds w rank 106/106; n14-s30 quarters w 87/87; n12-s23 integral w
   105/105. Run 870's "fractional optimal vertex" wording stands, exact-measured.
4. **The cube form never returns it**: at n12-s24 all 17 certified cube-form paths return
   the INTEGRAL vertex 25×1 (M_supp = 1) — path-invariantly — including the default path,
   the barrier+crossover path, all pivoting rules and seeds, and `warm-banked-w` (warm-started
   AT the banked fractional vertex, HiGHS walks away to the integral vertex).

**Conclusion of the resolution: the two forms are the same LP (same feasible region, same
optimum — every full-form return certified against the maximal-cube family at the banked
optimum), and they disagree on the FOUND VERTEX at the tied cell.** The class question is
then decided by the census, not by the form alone (§4).

## 3. THE REFUTER (pre-registered; staged honestly, both stages quoted)

**Stage 1 (before any variant number; fixed in the script docstring):** EXPECTED — at
n12-s24 every certified path returns the SAME class (fractional, thirds, M_supp = 3), the
path-invariant attractor; the determinism certified. DIES if any certified path at a tied
cell returns a DIFFERENT class → solver artifact, the retraction lands. Subsidiaries: (a)
at positive-gap cells the class must be fractional under every path; (b) at integral
control cells integral under every path; (c) default should reproduce the banked w — a
mismatch is an instrument anomaly to resolve before any verdict.

**Stage 2 (the addendum, registered after the smoke + the anomaly resolution, before the
full-form sweep):** EXPECTED — the full form returns the banked w under EVERY HiGHS path
(the class form-determined, path-invariant within each form). REFUTER — any full-form
certified variant returning a class other than the banked one makes the full-form's own
pick path-dependent. (The staging is forced by the record's own norm: (c) fired, the
form axis was discovered resolving it, and the new axis's refuter was fixed before its
sweep ran. Stage-1 smoke results banked unmodified in `aq2_census_smoke_out.json`.)

**Both stages' expected outcomes were REFUTED.** Stage 1's expectation died at the smoke
(the cube form returns INTEGRAL at n12-s24 under all paths). Stage 2's died at the full
sweep (the full form SPLITS: the default family returns the banked thirds vertex,
presolve-off/simplex paths return integral, seed42 returns a third species). What survives
is the branch-(iii) census below.

## 4. THE CENSUS TABLE (19 cells; cert = exactly-certified returns; int/frac = class counts)

| cell | den | gap | tie status | cube form cert (int/frac) | full form cert (int/frac) | class verdict | distinct vertices (cube/full) |
|---|---|---|---|---|---|---|---|
| n10-s12 | dyadic | 1/2 | forced | 18 (0/18) | 14 (0/14) | fractional, forced | 2/3 |
| n12-s10 | dyadic | 1/2 | forced | 17 (0/17) | 14 (0/14) | fractional, forced | 3/2 |
| n12-s12 | dyadic | 1/2 | forced | 17 (0/17) | 14 (0/14) | fractional, forced | 3/3 |
| **n12-s23** | integral | 0 | **tied (vertex-level)** | 17 (**15/2**) | 14 (**11/3**) | **CLASS-PATH-DEPENDENT** | 3/3 |
| **n12-s24** | finer | 0 | **tied (vertex-level)** | 17 (**17/0**) | 14 (**10/4**) | **CLASS-PATH-DEPENDENT (full form only; cube-invariant integral)** | 1/3 |
| n12-s25 | integral | 0 | not tied as measured | 17 (17/0) | 14 (14/0) | invariant integral | 1/1 |
| n14-s13 | integral | 0 | face-tied only | 18 (17/0 + 1 face-point) | 14 (14/0) | invariant integral (vertex level) | 2†/1 |
| n14-s14 | dyadic | 1/2 | forced | 18 (0/18) | 14 (0/14) | fractional, forced | 3/2 |
| n14-s16 | dyadic | 1/2 | forced | 17 (0/17) | 14 (0/14) | **invariant**: 15×1+3×(1/2), 31/31 | 1/1 |
| n14-s18 | dyadic | 1/2 | forced | 17 (0/17) | 14 (0/14) | **invariant**: 16×1+5×(1/2), 31/31 | 1/1 |
| n14-s19 | dyadic | 1/2 | forced | 17 (0/17) | 14 (0/14) | **invariant**: 18×1+3×(1/2), 31/31 | 1/1 |
| n14-s24 | dyadic | 1/2 | forced | 17 (0/17) | 14 (0/14) | fractional, forced | 3/4 |
| n14-s28 | finer | 1/3 | forced | 17 (0/17) | 14 (0/14) | fractional (thirds), 3 species | 3/3 |
| n14-s29 | integral | 0 | not tied as measured | 17 (17/0) | 14 (14/0) | invariant integral | 1/1 |
| n14-s30 | finer | 1/2 | forced | 17 (0/17) | 14 (0/14) | fractional, forced; 6/7 species (richest) | 6/7 |
| n16-s12 | dyadic | 1/2 | forced | 18 (0/18) | SKIPPED (41,345,873 rows > cap) | fractional (cube) | 1/– |
| n16-s13 | integral | 0 | not tied as measured | 18 (18/0) | SKIPPED (41,345,873 rows > cap) | integral (cube) | 1/– |
| n16-s14 | dyadic | 1/2 | forced | 18 (0/18) | SKIPPED (41,231,985 rows > cap) | fractional (cube) | 3/– |
| n16-s24 | dyadic | 1/2 | forced | 17 (0/17) | 14 (0/14) | fractional, forced | 3/4 |

† n14-s13's second cube-form return is the certified barrier-nocross interior point
(13×1 + 136/217 + 81/217 = 14): exact-rank-tested **NOT a vertex (rank 21/22)** — it is a
face-interior optimal point, proving the optimal FACE has fractional interior at n14-s13
while no vertex-path returns a fractional VERTEX there. Under the pre-registered rule's
own words ("a found VERTEX of a different class") n14-s13 is class-invariant; the
as-implemented verdict key (all certified returns) printed it PATH-DEPENDENT — corrected
here, with the face datum banked. The other 5 certified nocross returns (n10-s12, n14-s14,
n16-s12, n16-s13, n16-s14) sit at cells whose class is forced either way.

**The pre-registered tie-rule prediction held**: among the 14 den-F cells the ONLY
gap=0 (both-kinds-tied) cell is n12-s24; the other 13 are fractional-forced (alpha = s <
nu*, no integral optimum exists) — and the census confirms: **zero integral returns at any
of the 13 forced cells across all 379 certified paths there** (subsidiary (a) holds);
zero fractional VERTEX returns at n12-s25, n14-s29, n16-s13 (subsidiary (b) holds for
them).

## 5. THE TIED CELLS' ANATOMY (where the class is a coin)

**n12-s23 (banked den integral, M_supp = 1 — Run 870's "honest neighbour"):** the LP has
tied optima of BOTH kinds and the paths split — cube form: 15 paths integral (24×1),
`barrier-xover` a certified fractional VERTEX 17×1+6×(2/3)+9×(1/3) (M_supp = 3 — the same
species as the banked w one cell over!), `seed1` the halves vertex 21×1+6×(1/2); full
form: 11 integral, `seed42` 18×1+12×(1/2), `dantzig`/`devex` 15×1+18×(1/2). **The banked
"integral" at n12-s23 is the default path's pick, not the cell's property.**

**n12-s24 (the death cell):** cube form: 17/17 certified paths return the integral vertex
25×1 (M_supp = 1) — path-INVARIANT, the opposite class from the bank. Full form: the class
splits three ways — the default family (`full:sci-default`, `full:default`,
`full:ilp-first`) returns **exactly the banked w** (thirds, M_supp = 3); 10 presolve-off /
simplex-variant / barrier-xover paths return integral 25×1; `full:seed42` a third species
21×1+8×(1/2). **The banked fractional class at n12-s24 is the FULL FORM × PRESOLVE-ON
default family's pick.** The certified pipeline's own form (maximal cubes) would have
banked INTEGRAL there.

**What does NOT determine the class** (measured, per task-named dimension — with the
precise census of each knob's reach):
- **The pivoting rule**: inert in class at every class-invariant cell; AT THE TIED CELLS
  it is one of the coin's throwers — full:dantzig/devex at n12-s23 (→ fractional) and
  full:dantzig/devex/steepest at n12-s24 (→ INTEGRAL, away from the banked w); elsewhere
  it splits only the structure (8 cells: n10-s12, n12-s10/s12, n14-s14/24/28/30, n16-s24).
- **The seeds**: same shape — inert in class at class-invariant cells; class-throwers at
  the tied cells (n12-s23: cube seed1, full seed42 → fractional; n12-s24: full seed1 →
  integral, full seed42 → a third fractional species); structure departures at 12
  (cell, form) spots otherwise.
- **The common invariant across ALL knobs**: no variant at any cell ever returned a class
  that another variant at that same cell does not also return — the per-cell class SET is
  closed under all 33 form×path variants. The knobs move the coin among the available
  classes; none creates a class of its own.
- **The start points**: warm starts bind only partially and never create a new class.
  `warm-banked-w` returns the banked w EXACTLY at 6 cells (n10-s12 full; n14-s14, n14-s16,
  n14-s19, n16-s12, n16-s13 cube — at four of which the cold default path returns a
  different same-class vertex, so the hint DID bind there), and walks away from the banked
  vertex it was handed at n12-s24 (cube), n12-s23 (full) and n14-s30 (full). No warm start
  at any cell returned a class that some cold path at that cell does not also return.
  `warm-integral` at n12-s24 returns integral on both forms (consistent with the cube
  attractor, overridden on none).
- **The ILP order**: `ilp-first-fresh` = the default everywhere (fresh instances are
  stateless — the pipeline's banked order is inert at the class level);
  `ilp-first-shared` changed the found vertex only within the fractional class (n14-s30,
  n12-s10, n12-s12, n14-s24 structure-level groupings).
- **What DOES determine it**: the (form × presolve × variant) path at the tied cells —
  the full form's 414,694 redundant rows under presolve-ON land the default family on the
  fractional thirds vertex; the same form under presolve-OFF, and the reduced cube form
  under either, land integral; pivoting rules and seeds then scatter the picks within the
  available classes. No single knob controls the coin (presolve-off sends n12-s24's full
  form to integral, while at n12-s23's full form presolve-off itself stays integral and
  only its dantzig/devex/seed42 children flip to fractional); the coin is path-specific
  per cell.

## 6. THE CLASSIFICATION: **(iii) MIXED — and the mix is exactly Run 870's divergence**

1. **The 13 forced cells (gap > 0)**: the found-vertex class is FRACTIONAL under every
   certified path on both forms (379 certified returns, zero integral). **The flicker's
   F-labels at the positive-gap cells are REAL — they are the integrality gap's own
   forcing, not a solver choice.** (Their STRUCTURE is still path-dependent at 9 of 13 —
   which half-vertex/thirds-vertex you get is the path's; at n14-s16/18/19 a single vertex
   across all 31 certified paths, a measured invariant worth its own note.)
2. **The 6 testable gap=0 cells**: 4 are class-invariant-integral (n12-s25, n14-s13,
   n14-s29, n16-s13 — with n14-s13 carrying the fractional-FACE datum: an optimal
   non-vertex fractional point exists, exact-rank-proven); **2 are CLASS-PATH-DEPENDENT:
   n12-s23 and n12-s24 — the exact pair of events where Run 870's pre-registered refuter
   fired and A2 died.** The tied-optimum census is thereby COMPLETED: among the banked
   cells with point data, vertex-level both-kinds ties are confirmed at exactly n12-s23
   and n12-s24; n14-s13 is face-tied only; n12-s25, n14-s29, n16-s13 show no fractional
   optimal return in 31 certified paths each (n16-s13 on the cube form; full form priced).
3. So the flicker's banked den column decomposes, cell class by cell class, into: the GAP's
   forcing (13 forced cells — real), the default path's coin at the two tied cells (the
   n12 s23→24 and s24→25 "regime" — artifact), and path-invariant integral elsewhere.

## 7. WHAT IT MEANS FOR THE SELECTION STORY (the retraction lands, per the record's norm)

- **RETRACTED in its solver-form**: "the pipeline deterministically finds the fractional
  vertex at tied cells" is FALSE — measured. At n12-s24 the certified pipeline's own form
  returns the integral vertex under ALL 17 of its certified paths; the banked fractional
  class is an artifact of the RUNG stage's full-pattern form under presolve-on — a
  version-stable but form- and path-specific pick among tied optima. Any story that reads
  the den class at a gap=0 cell as the LP's property is refuted at exactly two cells —
  and those two cells are precisely where the flicker and the gap already disagreed.
- **SHARPENED everywhere else**: at 17 of 19 cells the found-vertex class is path-free
  (forced-fractional where the gap is positive — the flicker's real content — and integral
  at the clean gap=0 cells). The M_supp discriminator inherits the same retraction: its
  banked value at a cell is the banked w's property = the rung default-path's pick
  (M_supp(found) = 3 at n12-s24 only on the paths that return the banked w; 1 on the
  integral paths; 2 on the halves path).
- **The n12-s23 discovery**: the corpus's "honest integral" neighbour is itself a
  both-kinds tie whose class flips under barrier-xover (to a THIRDS vertex with M_supp = 3
  — the same species the bank carries at s24) and under seed1 (cube), seed42/dantzig/devex
  (full). The banked integral there is the default path's luck. The flicker's local
  n12 stretch s23–s25 is a path-coin zone sitting on top of a gap-zero stretch.

## 8. WHAT IT MEANS FOR B1 (the constraint surface)

1. **The alpha table is the path-free core**: alpha(n, s) ∈ {s, s+1} with the flip at
   alpha = s (Run 870's exact 80-cell law) is untouched by any of this — it lives on the
   ILP/LP VALUES, which every one of the 553 certified returns confirms (value = the banked
   exact optimum at every certified solve, both forms). The four-shape run's constraint
   "produce a packing number that is always s or s+1 and crosses at the budget" stands
   exactly as banked.
2. **The den class must NOT enter the closed form as a regime constraint at gap=0 cells** —
   it is a path coin there (measured at n12-s23/n12-s24; unmeasured-but-single-vertex at
   n12-s25/n14-s29/n16-s13). A closed form that predicts the den class will be refuted at
   n12-s24 unless it models the INSTRUMENT (the rung form × presolve default), not the LP.
3. **If B1 wants the found-vertex class at all, the object to model is the tie census plus
   the path**: vertex-level ties confirmed at exactly {n12-s23, n12-s24}; face-tie at
   n14-s13; none found at {n12-s25, n14-s29, n16-s13}; forced fractional at the 13
   positive-gap cells (class), with structure path-dependent at 9 of 13 and a
   single-vertex invariant at n14-s16/18/19 (a crisp sub-law for a mechanism to explain:
   why are those three cells' optimal faces single-vertex-dominant?).
4. **The reproductions B1 may lean on**: the banked w = the full-form default call's vertex,
   12/16 vector-exact, 16/16 class-exact (the corpus's w-maps are REPRODUCIBLE from the
   banked A lists by the banked instrument, today); the flicker's F-labels at positive-gap
   cells are gap-forced; the M_supp = 1 ⟺ integral law holds verbatim at the
   class-invariant cells and inherits the coin at the two tied ones.

## 9. THE LIMIT (restated)

- The full-form sweep is capped (6M rows): skipped at n16-s12/s13/s14 (exact union counts
  41,345,873 / 41,345,873 / 41,231,985, banked as priced); those cells carry the cube-form
  sweep only (18 certified paths each, class-invariant there).
- The barrier-no-crossover variant is the interior iterate, not a vertex: 13 runs failed
  exact certification (excluded); 6 certified — one is the n14-s13 face datum (rank-tested
  21/22, NOT a vertex), four sit at forced cells, one (n16-s13) is integral.
- Vector-exact reproduction of the banked w is 12/16; the 4 exceptions are same-class
  different-support vertices (the class law, not the vector law, is the census's object).
- The census concerns the TOY pipeline's determinism on the banked cells' own incidence
  structure. It decides NOTHING about P vs NP in either direction; the filters remain
  filters.

**THE A-Q2 VERDICT: (iii) MIXED — the tied-optimum census completed.** The found vertex's
class at the toy allocation LP is path-free at 17 of 19 banked cells (forced-fractional
where the gap is positive — the flicker's real content — and integral at the clean gap=0
cells), and a genuine PATH COIN at exactly n12-s23 and n12-s24 — the two cells where Run
870's refuter fired. The banked fractional class at n12-s24 is the rung instrument's
full-pattern form under presolve-on picking the thirds vertex among tied optima; the
certified pipeline's own maximal-cube form picks the integral vertex under every path it
has. The selection story retracts in its solver-form; the gap, the exact alpha table, and
the tie census survive as the measurement's yield. Circle.

NO P=NP OR P≠NP CLAIM ANYWHERE. Circle.
