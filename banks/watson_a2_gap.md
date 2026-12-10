# A2 — IS THE FLICKER THE INTEGRALITY GAP'S GEOGRAPHY? — THE MEASURED VERDICT: **A2 DIES**

Working dir `C:\Users\Admin\Desktop\decode`. Python ground truth first:
`scripts\watson_a2_gap.py` → `a2_gap_out.json` (log `a2_gap_py.log`) — the toy allocation LP's
relaxation and its integral counterpart, computed EXACTLY at every banked cell with point data
(**80 cells**: n=8 s=1..5; n=10 s=1,12; n=12 s=9..25; n=14 s=1..32; n=16 s=1..24), then certified
in exact rational arithmetic (primal AND dual both snapped to `Fraction`s and re-verified against
every constraint; a cell's LP value is accepted only when the exact primal value equals the exact
dual value). Banked data REUSED throughout, zero re-enumeration of any banked table: the ON/OFF
point sets are the banked A lists (value partition per the banked parse); the banked nu* / den
classes (`q2_grid_out.json`) and M_supp (`q2_discriminator_out.json` +
`corpusC_msupp_new.json`) are quoted; the banked w-maps are reused as exact lower bounds (their
feasibility re-verified exactly over the maximal-cube family, mass = the LP optimum at
**80/80** cells). **The freshly computed LP optimum equals the banked nu* at 80/80 cells** —
the two accounts are the same object. One measurement instrument was caught wrong and replaced
before any verdict (§2, per the falsifier-as-theorem norm). **NO P=NP OR P≠NP CLAIM ANYWHERE —
A2 is about the TOY's allocation structure; the filters remain filters.**

---

## 0. THE FIVE-LINE HEADER

- **DECIDES**: whether the flicker's regime (the banked den classes: integral vs
  dyadic/finer) IS the integrality gap of the toy allocation LP — the covering/packing LP whose
  dual is the banked mass-argument certificate — as the parameters cross the thresholds.
  **Measured answer: NO. The refuter fired at exactly one cell.** The gap's flip census (21
  crossings) coincides with the flicker's banked crossings at 21 of the 23 cells testable with
  point data — and DIVERGES at the two events flanking **n12-s24**, where the exact LP/ILP
  measurement proves the gap is ZERO while the banked regime is "finer" (fractional).
- **HOURS**: ~2h: the exact instrument (kill-literal transversals → maximal OFF-avoiding cubes →
  HiGHS LP + exact rational certification; the co-coverability graph → exact MILP for alpha), one
  33-second pass over the 80 banked cells, the independent re-verification of the decisive cell
  (a pure-string conflict graph, an all-pairs packing check, and a complete 3^12 scan), the
  coincidence census, the bank.
- **PRIOR CASE**: Q2's discriminator and its two fired density refuters; Q3–Q4's LP
  formalization (the banked mass arguments ARE feasible dual solutions; the exact re-solves
  confirmed the banked nu* at the computable cells) and the alpha/nu* divergence table (10
  directly-measured cells); Campaign C's flip census (24 events from the den column) and the
  M_supp law; the banked grid + discriminator + Campaign-C scan files.
- **ANALOGUE**: total-unimodularity theory's cellwise integrality and the set-cover
  integrality-gap tradition — here measured by the classical object itself: the LP relaxation
  and its 0/1 counterpart, per cell, exactly, with the gap's own geography compared to the
  flicker's.
- **LIMIT**: the LP/ILP live on the incidence structure of the rung's OWN ON/OFF sets (the
  greedy's OFF-growth — Campaign C's frame); no 3^n separation scan is run (the exact reductions
  of §2 replace it; the ONE exception is the n12-s24 re-verification scan, a check not a
  search). The point-data-empty cells stay out, priced, unchanged: n10 s=2..11 (recipe-only;
  the n10 crossing 11→12 is therefore UNTESTABLE by the gap — the flicker's 24th event), n12
  s=26/27 (their banked A lists are EMPTY — discovered here: the rows carry on/off/nu but no
  points), both collapse cells. The n16 s=20..24 rows are the first-campaign lift rows (the
  grid's own provenance), measured on the stored strings (the zero-pad lift adds only trivial
  coordinates — every lifted point shares the pad bits — so the LP/ILP are lift-invariant; their
  values equal the n14 source cells' exactly, a bonus lift-invariance datum).

## 1. THE TOY ALLOCATION PROBLEM (derived from the corpus's own structure)

At a banked (n, s) cell the rung holds the ON set and the OFF set (the value partition of the
banked A list). A DNF term consistent with the sample occupies an OFF-avoiding subcube; the mass
argument's per-term capacity is the load constraint

> **for every OFF-avoiding subcube C:  sum_{p ∈ C∩ON} x_p ≤ 1**

and the allocation problem is **maximize Σ_p x_p** over x ≥ 0 (the LP relaxation, 0 ≤ x ≤ 1) or
over x ∈ {0,1} (the ILP). The LP optimum is the fractional covered mass; the ILP optimum is the
maximum pairwise-non-co-coverable ON subset — **alpha**, the packing number of the rung's OWN
co-coverability hypergraph (Campaign C's object). **THE GAP = LP − ILP.** This is exactly
Q3–Q4's formalization read from the packing side: the banked certificate w IS a feasible point
of this LP (load ≤ 1 per term), and its mass is a lower bound on the LP optimum.

## 2. THE EXACT REDUCTIONS (proved, then verified — and one caught and fixed)

- **(R1) the pair test**: two concrete ON points are CO-COVERABLE (some OFF-avoiding cube
  covers both) iff their minimal co-cube — fixing every coordinate where they AGREE, `*` where
  they differ — avoids OFF (any common covering cube is a coarsening of the minimal one, and
  coarsenings only add coverage). This is Campaign A's minimal-co-cube lemma, reused.
- **(R2) the ILP = MIS**: the 0/1 allocation ILP over the cube constraints is exactly the MAX
  INDEPENDENT SET of the co-coverability graph on the ON points (a cube covering two selected
  points would make the pair co-coverable, and conversely). Computed as an exact HiGHS MILP;
  cross-checked by a greedy independent-set lower bound at every cell.
- **(R3) the LP needs the true HYPERGRAPH — the caught instrument**: the first implementation
  constrained the LP by the maximal CLIQUES of the conflict graph. That reduction is WRONG: a
  clique's common cube fixes only the coordinates where ALL members agree — a SUBSET of any
  pair's co-cube coordinates — so it covers a SUPERSET and can hit OFF even when every pair
  inside is co-coverable (measured at n12-s10: the clique-constrained LP gives 10 against the
  true 21/2; 10 of its 24 "cliques" have common cubes covering OFF points). The correct exact
  family: the **maximal OFF-avoiding cubes**, in bijection with the **minimal transversals** of
  the kill-literal hypergraph `{(i, 1−o_i) : i}` over the OFF points o (a cube dodges o iff it
  fixes some coordinate to 1−o_i; at most one literal per coordinate); enumerated by Berge's
  algorithm (counts 14..1109 across the 80 cells, ≤ 4.6 s each). The LP over the maximal cubes'
  constraints = the cube-constrained LP EXACTLY (every admissible cube is dominated by a maximal
  one), and the banked w's load verified over them = verified over all cubes.
- **(R4) the exact certification**: HiGHS solves the LP and its dual (the fractional cube cover);
  both solutions are snapped to `Fraction`s and re-verified EXACTLY (primal: every maximal-cube
  load ≤ 1; dual: every ON point's coverage ≥ 1); the value is banked only when the exact primal
  value equals the exact dual value. **80/80 cells certified, zero failures.** The banked w gives
  an independent exact lower bound (mass/b, b = 2 at the scaled A12w cell, 1 elsewhere):
  **feasible with mass = the LP optimum at 80/80** — the banked certificates are optimal.

## 3. THE GAP TABLE (every banked cell with point data)

| n | s | ON | OFF | max-cubes | LP opt (exact) | ILP (=alpha) | GAP | regime | banked nu* | M_supp |
|---|---|---|---|---|---|---|---|---|---|---|
| 8 | 2 | 3 | 2 | 8 | 3 | 3 | zero | I | 3 | 1 |
| 8 | 3 | 4 | 2 | 8 | 4 | 4 | zero | I | 4 | 1 |
| 8 | 4 | 5 | 5 | 14 | 5 | 5 | zero | I | 5 | 1 |
| 8 | 5 | 6 | 4 | 15 | 6 | 6 | zero | I | 6 | 1 |
| 8 | 1 | 2 | 1 | 8 | 2 | 2 | zero | I | 2 | - |
| 10 | 12 | 18 | 33 | 78 | 25/2 | 12 | pos 1/2 | F | 25/2 | 2 |
| 10 | 1 | 2 | 1 | 10 | 2 | 2 | zero | I | 2 | - |
| 12 | 9 | 48 | 19 | 62 | 10 | 10 | zero | I | 10 | 1 |
| 12 | 10 | 51 | 22 | 88 | 21/2 | 10 | pos 1/2 | F | 21/2 | 2 |
| 12 | 11 | 54 | 23 | 82 | 12 | 12 | zero | I | 12 | 1 |
| 12 | 12 | 59 | 27 | 104 | 25/2 | 12 | pos 1/2 | F | 25/2 | 2 |
| 12 | 13 | 61 | 32 | 114 | 14 | 14 | zero | I | 14 | 1 |
| 12 | 14 | 63 | 34 | 130 | 15 | 15 | zero | I | 15 | 1 |
| 12 | 15 | 67 | 39 | 161 | 16 | 16 | zero | I | 16 | 1 |
| 12 | 16 | 72 | 44 | 187 | 17 | 17 | zero | I | 17 | 1 |
| 12 | 17 | 75 | 48 | 208 | 18 | 18 | zero | I | 18 | 1 |
| 12 | 18 | 79 | 51 | 209 | 19 | 19 | zero | I | 19 | 1 |
| 12 | 19 | 82 | 54 | 215 | 20 | 20 | zero | I | 20 | 1 |
| 12 | 20 | 91 | 63 | 259 | 21 | 21 | zero | I | 21 | 1 |
| 12 | 21 | 96 | 70 | 294 | 22 | 22 | zero | I | 22 | 1 |
| 12 | 22 | 98 | 72 | 313 | 23 | 23 | zero | I | 23 | 1 |
| 12 | 23 | 105 | 76 | 323 | 24 | 24 | zero | I | 24 | 1 |
| 12 | 24 | 106 | 77 | 323 | 25 | 25 | zero | I | 25 | 3 |
| 12 | 25 | 118 | 85 | 408 | 26 | 26 | zero | I | 26 | 1 |
| 14 | 1 | 2 | 1 | 14 | 2 | 2 | zero | I | 2 | - |
| 14 | 2 | 3 | 2 | 14 | 3 | 3 | zero | I | 3 | - |
| 14 | 3 | 4 | 3 | 15 | 4 | 4 | zero | I | 4 | - |
| 14 | 4 | 5 | 5 | 20 | 5 | 5 | zero | I | 5 | - |
| 14 | 5 | 6 | 8 | 23 | 6 | 6 | zero | I | 6 | - |
| 14 | 6 | 7 | 13 | 36 | 7 | 7 | zero | I | 7 | - |
| 14 | 7 | 9 | 18 | 63 | 8 | 8 | zero | I | 8 | - |
| 14 | 8 | 11 | 28 | 107 | 9 | 9 | zero | I | 9 | - |
| 14 | 9 | 12 | 31 | 124 | 10 | 10 | zero | I | 10 | - |
| 14 | 10 | 13 | 38 | 163 | 11 | 11 | zero | I | 11 | - |
| 14 | 11 | 14 | 60 | 212 | 12 | 12 | zero | I | 12 | - |
| 14 | 12 | 16 | 67 | 220 | 13 | 13 | zero | I | 13 | - |
| 14 | 13 | 22 | 82 | 230 | 14 | 14 | zero | I | 14 | 1 |
| 14 | 14 | 25 | 87 | 242 | 29/2 | 14 | pos 1/2 | F | 29/2 | 2 |
| 14 | 15 | 29 | 102 | 276 | 16 | 16 | zero | I | 16 | 1 |
| 14 | 16 | 32 | 107 | 326 | 33/2 | 16 | pos 1/2 | F | 33/2 | 2 |
| 14 | 17 | 35 | 109 | 322 | 18 | 18 | zero | I | 18 | 1 |
| 14 | 18 | 39 | 111 | 358 | 37/2 | 18 | pos 1/2 | F | 37/2 | 2 |
| 14 | 19 | 42 | 129 | 466 | 39/2 | 19 | pos 1/2 | F | 39/2 | 2 |
| 14 | 20 | 48 | 132 | 468 | 21 | 21 | zero | I | 21 | 1 |
| 14 | 21 | 51 | 137 | 464 | 22 | 22 | zero | I | 22 | 1 |
| 14 | 22 | 55 | 146 | 571 | 23 | 23 | zero | I | 23 | 1 |
| 14 | 23 | 60 | 154 | 615 | 24 | 24 | zero | I | 24 | 1 |
| 14 | 24 | 64 | 161 | 683 | 49/2 | 24 | pos 1/2 | F | 49/2 | 2 |
| 14 | 25 | 70 | 171 | 709 | 26 | 26 | zero | I | 26 | 1 |
| 14 | 26 | 72 | 178 | 688 | 27 | 27 | zero | I | 27 | 1 |
| 14 | 27 | 74 | 190 | 798 | 28 | 28 | zero | I | 28 | 1 |
| 14 | 28 | 78 | 193 | 828 | 85/3 | 28 | pos 1/3 | F | 85/3 | 3 |
| 14 | 29 | 81 | 201 | 925 | 30 | 30 | zero | I | 30 | 1 |
| 14 | 30 | 87 | 215 | 940 | 61/2 | 30 | pos 1/2 | F | 61/2 | 3 |
| 14 | 31 | 89 | 230 | 1107 | 32 | 32 | zero | I | 32 | 1 |
| 14 | 32 | 91 | 248 | 1089 | 33 | 33 | zero | I | 33 | 1 |
| 16 | 1 | 2 | 1 | 16 | 2 | 2 | zero | I | 2 | - |
| 16 | 2 | 3 | 2 | 16 | 3 | 3 | zero | I | 3 | - |
| 16 | 3 | 4 | 3 | 17 | 4 | 4 | zero | I | 4 | - |
| 16 | 4 | 5 | 5 | 22 | 5 | 5 | zero | I | 5 | - |
| 16 | 5 | 6 | 8 | 25 | 6 | 6 | zero | I | 6 | - |
| 16 | 6 | 7 | 12 | 35 | 7 | 7 | zero | I | 7 | - |
| 16 | 7 | 8 | 19 | 40 | 8 | 8 | zero | I | 8 | - |
| 16 | 8 | 9 | 34 | 93 | 9 | 9 | zero | I | 9 | - |
| 16 | 9 | 11 | 59 | 134 | 10 | 10 | zero | I | 10 | - |
| 16 | 10 | 12 | 65 | 140 | 11 | 11 | zero | I | 11 | - |
| 16 | 11 | 14 | 69 | 168 | 12 | 12 | zero | I | 12 | 1 |
| 16 | 12 | 17 | 75 | 184 | 25/2 | 12 | pos 1/2 | F | 25/2 | 2 |
| 16 | 13 | 20 | 75 | 184 | 14 | 14 | zero | I | 14 | 1 |
| 16 | 14 | 24 | 81 | 218 | 29/2 | 14 | pos 1/2 | F | 29/2 | 2 |
| 16 | 15 | 26 | 97 | 300 | 16 | 16 | zero | I | 16 | 1 |
| 16 | 16 | 28 | 101 | 336 | 17 | 17 | zero | I | 17 | 1 |
| 16 | 17 | 29 | 115 | 455 | 18 | 18 | zero | I | 18 | 1 |
| 16 | 18 | 30 | 118 | 518 | 19 | 19 | zero | I | 19 | - |
| 16 | 19 | 31 | 120 | 545 | 20 | 20 | zero | I | 20 | - |
| 16 | 20 | 48 | 132 | 468 | 21 | 21 | zero | I | 21 | - |
| 16 | 21 | 51 | 137 | 464 | 22 | 22 | zero | I | 22 | - |
| 16 | 22 | 55 | 146 | 571 | 23 | 23 | zero | I | 23 | - |
| 16 | 23 | 60 | 154 | 615 | 24 | 24 | zero | I | 24 | 1 |
| 16 | 24 | 64 | 161 | 683 | 49/2 | 24 | pos 1/2 | F | 49/2 | 2 |

(LP opt exact = the exact-certified rational LP optimum; ILP = the exact MILP optimum = alpha;
GAP = LP − ILP; regime I/F = zero/positive gap; banked nu* quoted from `q2_grid_out.json` —
**LP opt = banked nu* at 80/80**; M_supp banked where a scan exists.)

**The exact laws, at every one of the 80 cells (zero exceptions):**

1. **alpha ∈ {s, s+1}** — the packing is either the full s+1 or stalls at s. Never anything else.
2. **GAP = frac(nu*)** — the gap equals the fractional part of the banked LP value exactly:
   0 at the 67 integral-value cells; **1/2 at the 12 dyadic cells; 1/3 at n14-s28** (the
   1/3-denominator episode). alpha = s+1 exactly when nu* ∈ ℤ, alpha = s exactly when not.
3. **The gap-positive cells are exactly the 13 fractional-slack cells**: n10-s12; n12-s10,
   s12; n14-s14, 16, 18, 19, 24, 28, 30; n16-s12, 14, 24 — the flicker's fractional episodes
   with fractional slack, one per episode, no exceptions.

## 4. THE PRE-REGISTERED REFUTER AND THE COINCIDENCE CENSUS

**Pre-registered before the measurement** (fixed in the script's docstring before any gap number
was computed; the comparison consumes only the banked den classes and the freshly computed exact
optima):

> A2 DIES if the gap's regime flips (zero ↔ positive, from the exact LP/ILP optima) do NOT
> coincide with the flicker's banked crossings (integral ↔ fractional, from the q2_grid den
> classes) — per window, cell for cell, on every cell whose flicker regime is banked. A mismatch
> in the flip COUNT or in any flip LOCATION kills A2.
>
> A2 STRENGTHENS if the flips coincide AND the gap's structure matches the dual's measured
> structure: gap = 0 exactly at the M_supp = 1 cells (the banked discriminator), and at every
> positive-gap cell the gap equals the fractional part of the banked nu*.

**The census** (the flicker's banked crossings = the den-column changes between consecutive s
with a banked regime — Campaign C's 24 events: n8: 0; n10: 1 (11→12); n12: 6; n14: 12; n16: 5;
the count reproduces the banked 24 exactly):

| window | flicker crossings (banked) | gap-testable (both endpoints have point data) | gap crossings | matched | flicker-only (mismatch) |
|---|---|---|---|---|---|
| n=8 | 0 | 0 | 0 | — | — |
| n=10 | 1 (s=11→12) | 0 — s=11 is recipe-only, no point data | — | — | UNTESTABLE |
| n=12 | 6 | 6 | 4 | 4 | **(23→24), (24→25)** |
| n=14 | 12 | 12 | 12 | 12 | none |
| n=16 | 5 | 5 | 5 | 5 | none |
| **total** | **24** | **23** | **21** | **21** | **2** |

## 5. THE VERDICT: **A2 DIES — the refuter fired at exactly one cell (n12-s24) and its flanks**

**The gap's flip census (21) differs from the flicker's banked census (23 testable of 24) — the
flip count AND two flip locations differ — so the pre-registered refuter fires and A2, as
stated, is DEAD.** The two divergent events are n12 s=23→24 and s=24→25: the flicker flips
integral→finer→integral there (the den classes), while the gap stays ZERO through s = 23, 24,
25. The coincidence fails at 2 of 23 locations (21/23 = 91.3%), not at the 12 n14 events nor at
any n16 event — the divergence is ONE CELL wide.

### 5a. The death cell's anatomy (n12-s24), each claim independently verified

- **The LP optimum is integrally attained**: the exact-certified LP optimum is **25 = nu\***
  (exact primal + exact dual, both rational-verified), and the exact MILP packing is
  **alpha = 25 = s + 1** — a verified 25-point pairwise-non-co-coverable ON subset
  (all C(25,2) = 300 pairs re-checked with a from-scratch pure-string co-cube test; the exhibit:
  `011000000000, 100000100000, 101001010000, 101010010000, 101010100100, 101010101000,
  101011100010, 101011101100, 101100100100, 101100111000, 101101001000, 101110010010,
  110010100000, 110010100110, 110011010000, 110011100100, 110100001010, 110100010000,
  110100100110, 101110001001, 101101000001, 110100110100, 111000100000, 111001000100,
  111001010010`). **GAP = 0.**
- **The banked dual certificate is a FRACTIONAL optimal vertex**: the banked w = 17×1 +
  10×(1/3) + 7×(2/3) = mass **25.0** on 34 support points — feasible (max load 1.0, re-verified
  by a complete 3^12 scan: 414,694 admissible patterns) and OPTIMAL (mass = the exact LP
  optimum). Its **M_supp = 3** (re-confirmed by the complete scan; some admissible cube covers
  three 1/3-weights). The banked den class "finer" is this vertex's class.
- **So the LP has TIED OPTIMA of both kinds at n12-s24**: an integral optimal allocation (the
  25-point packing) and a fractional one (the banked w with thirds). The banked row itself
  carried the tension (slack 1.0 = integral-shaped value, den "finer" = fractional-shaped
  vertex); A2's exact measurement resolves it: **the slack/value column is the
  integrality-bearing one; the den column is the FOUND-VERTEX's class.**
- The neighbours are honest integral cells: n12-s23's w = 24×1 (mass 24, integral), n12-s25's w
  = 26×1 (mass 26, integral).

### 5b. The corrected reading of the flicker (what the death means)

The flicker, as banked, is **the geography of the pipeline's returned dual vertex's denominator
class**, not the geography of the LP's integrality. At 79 of 80 cells the two coincide (the
pipeline's vertex is integral iff the value is integrally attained); at n12-s24 the pipeline
returned a fractional vertex among tied optima and the den census recorded it as a regime flip
that the integrality gap does not have. The corpus's own banked texts straddled this cell:
Q2 §3 and Q3–Q4 §4 count s=24 as a fractional episode (the w-maps), while Campaign C's
flip-back enumeration omits the n12 24→25 event and Campaign C's alpha-stall criterion
("fractional ⟺ alpha = s") — now exact-measured at all 80 cells — sides with the GAP (alpha =
25 ≠ 24 = s at n12-s24). **A2's measurement arbitrates: the alpha/nu* criterion (equivalently
the gap, equivalently the slack's fractional part) is the LP's integrality; the den class and
M_supp track the found vertex, which is selection-dependent at tied optima.**

## 6. THE STRUCTURE TESTS (the strengthen clause, honestly scored)

- **The M_supp zero-test** ("gap = 0 ⟺ M_supp = 1", 51 M_supp-banked cells — the discriminator
  scans plus Campaign C's 19 new scans, merged): **50/51** — the single failure is
  **n12-s24 (M_supp = 3, gap = 0)**. Campaign C's corpus-wide law
  "M_supp = 1 ⟺ integral, M_supp ≥ 2 ⟺ fractional" stands verbatim against the DEN classes (its
  own frame) but FAILS as an integrality-gap test at exactly this cell.
- **The reciprocal test** ("gap = 1/M_supp" at the positive cells, 13 cells): **12/13** — the 12
  dyadic cells all have M_supp = 2 = 1/(1/2) ✓; n14-s28 has M_supp = 3 = 1/(1/3) ✓; the failure
  is **n14-s30: M_supp = 3 but gap = 1/2** — the banked w there has QUARTERS (5×(1/4), 8×(1/2),
  3×(3/4), 23×1 = 61/2), so M_supp counts the vertex's support geometry (three weights summing
  to 1: 1/4+1/4+1/2), not the value's class. (Note: Campaign C's text labels n14-s30 a
  "1/3-denominator episode"; the banked w-map holds quarters and the VALUE class is 1/2 — the
  gap measurement refines the label.)
- **The gap's denominators are the LP value's fractional parts** — 1/2 (twelve cells) and 1/3
  (one cell) — and at every one of those 13 cells NO integral optimal allocation exists (alpha
  = s < nu*), so the positive gap is forced, not selected.

## 7. WHAT IT MEANS FOR B1 (alpha's mechanism, the four-shape run)

1. **The gap structure is NOT admissible as a regime constraint** — the pre-registered refuter
   fired, so the four-shape run does NOT gain "the gap pins the regime". The regime the corpus
   banks (den classes) is one cell away from the gap, and the closed form must model the
   found-vertex selection (a pipeline artifact at tied optima) separately.
2. **What B1 gains instead — the exact alpha table**: alpha(n, s) ∈ {s, s+1} at all 80 cells,
   with **the flip exactly at alpha = s** (13 cells). Campaign C's alpha-stall signature
   ("fractional ⟺ alpha = s") is now EXACT at every cell with point data — measured, not
   inferred — and is the natural constraint for the four-shape run: **any candidate mechanism
   must produce a packing number that is always s or s+1 and crosses at the budget.** The
   alpha=nu* criterion (Q3–Q4 §5.2's "integral exactly where alpha = nu*") is confirmed as the
   exact integrality criterion corpus-wide — with n12-s24 as its cleanest exhibit (alpha = nu* =
   25 = s+1, integral, against the "finer" den label).
3. **The named refinement for the closed form**: the object to model is alpha(n, s) as a
   function of the incidence structure (Campaign C's named-remains, now with 80 exact cells as
   its data — up from the 10 directly-measured cells of Q3–Q4), PLUS the tied-optimum census
   (which cells have both integral and fractional optimal dual vertices — n12-s24 is the first
   banked instance; a second species, n14-s30, has a genuinely fractional value with a
   finer-than-needed vertex). A closed form that predicts the den class will be refuted at
   n12-s24 unless it models the vertex selection; a closed form that predicts alpha = s vs s+1
   has an exact 80-cell target.

## 8. THE LIMIT

- The measurement is exact at the 80 banked cells with point data; the n10 s=2..11 and n12
  s=26/27 cells carry no banked points (the n12 s=26/27 A lists are empty — a corpus gap
  re-confirmed here), so the flicker's n10 11→12 crossing is UNTESTABLE by the gap and the
  24-event census reduces to 23 testable events. n8 has no crossings on either side (vacuous
  coincidence).
- The reductions are exact (proved + verified 80/80 against the banked nu* and the banked
  certificates); no 3^n separation scan is used except the n12-s24 re-verification (a check).
- The verdict concerns the TOY's allocation structure — the flicker's regime vs the toy LP's
  integrality gap. It decides nothing about P vs NP in either direction; the filters remain
  filters.

**THE A2 VERDICT: DIED, surgically.** The integrality gap of the toy allocation LP reproduces
the flicker's crossings at 21 of 23 testable events (every n14 and n16 event, every n12 event
except the two flanking n12-s24) and its structure matches the dual's at 12 of 13 positive cells
(all denominators = the value's fractional parts; the M_supp zero-test 50/51). The refuter fires
at the ONE cell where the LP has tied integral and fractional optima and the pipeline banked the
fractional vertex: **the flicker's den class is the found-vertex's class, not the LP's
integrality; the gap is real but one cell out of phase with the banked regime.** A2 as stated is
dead; the exact alpha table (80 cells) and the tied-optimum census are the measurement's
surviving yield.

NO P=NP OR P≠NP CLAIM ANYWHERE. Circle.
