# Q7–Q9 (TASK C, CATEGORY 4) — THE ENEMY-MODELING VERDICTS: the cover-number certificate (the Pitt–Valiant bridge), the switching-lemma import, and the Sipser–Stockmeyer import

Working dir `C:\Users\Admin\Desktop\decode`. Python ground truth FIRST, one bounded probe per
question: `scripts\q7_cover_probe.py` → `q7_cover_out.json` (log `q7_cover_py.log`) — the EXACT
minimum consistent-DNF sizes; `scripts\q8_restriction_probe.py` → `q8_restriction_out.json` (logs
`q8_restriction_py*.log` — log 1 caught a numpy scatter-with-duplicates bug in the cover DP, fixed
with `np.minimum.at`; log 2 is the corrected run); `scripts\q9_sipser_probe.py` → `q9_sipser_py.log`
— the language inventory and the decode census. Literature anchors: Q10's sweep (`watson_q10_literature.md`,
passes 3–5, SEARCHED). No Lean builds. **NO P VS NP CLAIM.**

---

## Q7 — THE COVER-NUMBER CERTIFICATE (the toy's A_s as an explicit NO-instance; the Pitt–Valiant bridge)

### The five-line header

- **DECIDES**: what the antichecker IS in the consistency problem's terms, and what the hardness
  literature buys. The bridge, stated before the probe: a labeled sample (ON, OFF) is consistent
  with an s-term DNF **iff** the ON set can be covered by ≤ s OFF-avoiding subcubes (a term
  covering an OFF point errs; WLOG every term of a consistent DNF avoids OFF) — so
  **min-consistent-DNF(A_s) = the cover number of the (ON, OFF) incidence structure**, and the
  antichecker certificate is exactly the statement **cover(A_s) > s**. The toy's A_s is therefore
  an explicit small NO-instance of the k-term-DNF consistency problem (Pitt–Valiant 1988: 2-term
  hardness; Kearns–Schapire–Sellie 1994; Alekhnovich–Braverman–Feldman–Klivans–Pitassi 2007;
  Shalev-Shwartz–Ben-David 2014 §8.2.4: 3-term-DNF ERM NP-hard).
- **HOURS**: ~40 min: the exact cover probe (the complete 3^8 and 3^10 pattern enumerations,
  maximal-mask prune, exact MILP per cell).
- **PRIOR CASE**: Q1's census (the certificate rows and the load bounds); runs 190–191 (the LP/MILP
  pipeline and its premature-enumeration bug — the lesson that drove this probe's complete
  enumeration); run 194 (minDNF(10) = 13 exact, both sides); run 814's collapse identity; Q10's
  sweep pass 3 and pass 7 (the unrealizable-sample framing and its literature).
- **ANALOGUE**: the set-cover/covering-LP duality (the cover number is the integral objective whose
  fractional relaxation is Q3's LP); the teaching-dimension literature's unrealizable samples
  (Samei–Semukhin–Yang–Zilles TCS 2013, via Q10 pass 3) — the toy's A_s is a teaching NEGATIVE.
- **LIMIT**: the exact cover computation is bounded to n=8 (the whole banked ladder) and n=10 (the
  canonical cell + the landed A12w); at n=12/14/16 only the certificate bounds hold (cover ≥
  ⌈nu*⌉ > s by weak duality — Q3's datum). The Pitt–Valiant hardness is a worst-case statement
  about the SEARCH problem; it is imported here only as the reading of the pipelines' measured
  non-optimality, never as a verdict.

### The pre-registered refuter

The bridge is refuted if ANY banked cell's exact cover number is ≤ s (then a consistent s-term DNF
exists and the killing is wrong). **It did not fire** — the measured cover numbers:

| cell | cover (exact) | s+1 | verdict |
|---|---|---|---|
| n=8 s=1 | 2 | 2 | TIGHT |
| n=8 s=2 | 3 | 3 | TIGHT |
| n=8 s=3 | 4 | 4 | TIGHT |
| n=8 s=4 | 5 | 5 | TIGHT |
| n=8 s=5 | 6 | 6 | TIGHT (= minDNF(8) − 1 + 1: the top-rung identity) |
| n=10 s=1 (canonical) | 2 | 2 | TIGHT |
| n=10 s=12 (A12w) | **13** | 13 | TIGHT (= minDNF(10): the top-rung identity, exact) |

Witness covers are exhibited in `q7_cover_out.json` (each ON point's own pattern is admissible —
the singletons — so the upper side is constructive; the maximal-admissible-mask counts per cell are
2–19). **At every exactly-computable cell, cover(A_s) = s+1 exactly**: the mass arguments are not
just valid but TIGHT — the sample's hardness exceeds the budget by exactly one term everywhere
measured, and at the top rungs that hardness IS the function's minimum DNF (the collapse identity
of Run 814, now restated as a cover-number identity and verified exact at both kernel-backed
points).

### The verdict: KIND 1 on the classification; the generator question stays open (named)

1. **The classification (Kind 1): the antichecker IS the cover-number certificate.** The toy's
   A_s is an explicit, small, PROVED NO-instance of the s-term-DNF consistency problem — proved
   not by search but by the dual-certificate mass argument, and now verified exact at every
   computable cell (cover = s+1 > s).
2. **What the hardness literature buys (the bridge's content):** (i) the extraction pipelines'
   measured non-optimality is EXPECTED — minimum-consistent-DNF is NP-hard in general, so the
   greedy/LP pipeline's oversized extractions are consistent with the search problem's hardness
   and carry no information against the objects (this sharpens Q6's "the growth is the pipeline's");
   (ii) the hardness does NOT produce generators — an explicit small NO-instance with proofs is
   orthogonal to the search problem's difficulty; the uniform-in-(n,s) generator remains the
   corpus's own open question, and the sweep (Q10 pass 7) found no literature generator of small
   unrealizable samples for DNF classes. Named, not discharged.

## Q8 — THE HÅSTAD SWITCHING-LEMMA IMPORT PROBE

### The five-line header

- **DECIDES**: whether the general-s antichecker is an instance of the field's DNF-hardness engine
  (the switching lemma: Ajtai 1983; Furst–Saxe–Sipser 1984; Håstad 1986 — the Razborov
  decision-tree proof standard) or out-of-closure. The lemma's route REQUIRES: (R1) a hard core
  that SURVIVES typical restrictions (f|ρ stays hard while the assumed small DNF makes f|ρ
  easy — the contradiction's two halves); (R2) the output to be an EXPLICIT input set killing all
  s-term DNFs of the toy's function (the antichecker object — the lemma outputs an
  existence-over-restrictions statement); (R3) the toy's structure to be restriction-friendly.
- **HOURS**: ~1h: the n=6 window probe (exact min-DNF and exact min decision-tree depth of the
  toy's function and of 600 sampled restricted functions; one numpy scatter bug caught and fixed
  on the way — the first log is the bug, the second the corrected run).
- **PRIOR CASE**: Q10's sweep pass 4 (the shape comparison: the lemma is probabilistic-existence
  over restrictions; the toy is a fixed explicit certificate — "the import probe remains
  unexecuted" — this pass executes it); the falsifier map's certified cells (B5Q: w=2 TRUE, w=3
  FALSE, boundary 62); O4 kernel-landed (the F-class flips under zero-padding lifts).
- **ANALOGUE**: the restriction-based lower-bound tradition (the AC0 depth hierarchy); the toy's
  own lift structure (Q5–Q6: the value partition's stability boundary is the DECODABILITY of the
  points — a variable the switching machinery does not carry).
- **LIMIT**: the probe's window is n=6 (the B5Q falsifier map's own window width; the exact
  computations are bounded there). The probe measures the mechanism's PRECONDITION (R1) at the
  toy's range, not every window; the base datum (minDNF(n=6) = 2) plus the decode range's
  triviality (Q9's probe) bound what any window's restriction could protect.

### The pre-registered refuter

The import is REFUTED (Kind 2) if, at the toy's own bounded window, typical restrictions COLLAPSE
the function to a trivial base (exact min-DNF ≤ 2 AND decision-tree depth ≤ 2 for the large
majority of restrictions) — then (R1) fails: the lemma's pipeline has no base case for
SAT-on-encodings.

### The measured probe (`q8_restriction_out.json`, the corrected run)

The n=6 window: |ON| = 24/64; **the toy's function itself has exact min-DNF 2 and exact min
decision-tree depth 3** — the function is ALREADY trivial as a DNF at the falsifier map's window;
its antichecker hardness lives only in the LARGER windows' encoding geometry. Under random
coordinate restrictions (200 samples per k):

| fixed coords k | restricted min-DNF (mean / max) | restricted DT depth (mean / max) | trivial fraction (DNF ≤ 2 & DT ≤ 2) |
|---|---|---|---|
| 1 | 1.58 / 2 | 2.33 / 3 | 51.5% |
| 2 | 1.19 / 2 | 1.70 / 3 | 82.5% |
| 3 | 1.00 / 2 | 1.17 / 3 | 96.0% |

**The refuter FIRED: the toy's function collapses under typical restrictions** — no hard core
survives to protect, and there is none at the base window to begin with (min-DNF 2). The lemma's
contradiction ("f|ρ is easy by the assumed small DNF, f|ρ is hard") has no second half anywhere in
the toy's range.

### The verdict: KIND 2 — the import is out-of-closure, named precisely

The general-s antichecker is NOT an instance of the switching machinery. The import's price, named
in the field's own terms (banked; per the discipline the wait is the honest strategy):
1. **The base case (measured absent)**: the decode range contains no restriction-stable hard
   function (this probe; and per Q9's probe every decoded 2-variable function has min-DNF ≤ 2) —
   the switching pipeline's leaf contradiction cannot be supplied by the toy's function side.
2. **The explicitness mismatch**: the lemma yields existence-over-restrictions; the antichecker is
   a FIXED EXPLICIT SET with a checkable mass bound (the record's kernel-landed receipts).
3. **The structure mismatch**: the toy's hardness is encoding-geometry (the padded prefix-free
   decode is not coordinate-local — restricting input bits does not restrict the decoded formula's
   variables), and the toy's certificate structure is certified unstable under coordinate
   extension exactly at the failed decodes (O4) and stable exactly at the decodable points (Q5–Q6)
   — a stability boundary keyed to DECODABILITY, which the restriction machinery does not carry.
   The falsifier map's certified cells are WINDOW-WIDTH cells — an axis the lemma does not have.

## Q9 — THE SIPSER–STOCKMEYER IMPORT PROBE (the highest-prior candidate)

### The five-line header

- **DECIDES**: whether the Sipser–Stockmeyer hierarchical functions (Sipser 1983; Håstad 1986
  Theorem-2 form; survey Rossman–Servedio–Tan STOC 2015 §2; Li–Mossel 2025–26: "recursive
  constructions, i.e., Sipser functions, provide the best results in circuit lower bounds") port
  to the padded encoding as antichecker generators. The port's requirement (pre-registered): the
  hierarchical construction is a FAMILY OF FUNCTIONS — depth-(k+1) read-once alternating AND/OR
  layers of fan-in n^{1/(k+1)} over n DISTINCT variables — and it contributes hardness only
  through the FUNCTION side; the port needs hard-function instances INSIDE the toy's semantic
  range.
- **HOURS**: ~30 min: the instrumented-parse inventory, the complete n=5 decode census (32
  strings), the decode census of all 9,727 banked ladder certificate points.
- **PRIOR CASE**: Q10's sweep pass 5 (the candidate's standing confirmed; "the import probe …
  remains Q9's open task" — this pass executes it); Q1's shape census (the run-203 strata
  families); the Q2 report's windows.
- **ANALOGUE**: the explicit-hard-function tradition (the field's own); the toy's
  encoding-geometry hardness source (Q8's finding, shared).
- **LIMIT**: the decode census is complete at the n=5 window and census-complete (not
  space-complete) over the banked certificates; the language inventory is read from the toy's
  parse spec and instrument-verified over every decoded string.

### The pre-registered refuter

The import is REFUTED (blocked at the language) if the toy's formula language has only TWO
variables, every decoded function's min-DNF is ≤ 2, and the max distinct-variable count over ALL
banked certificates' decoded formulas is 2 — then NO read-once layered function over ≥ 3 variables
exists in the toy's decode range and the hierarchical construction cannot even be STATED as a
generator over it.

### The measured probe (`q9_sipser_py.log`)

1. **The language has exactly 2 variables**: the parse's variable codes are '010' and '011'
   (instrument-verified over all 288 sampled strings) — the toy's formulas are binary trees over
   {va, vb}.
2. **The complete decode census at n=5**: 20 of 32 strings decodable; **6 distinct decoded truth
   tables; every one of them has exact min-DNF ≤ 1** (the toy's decode range's richest function is
   a one-term DNF).
3. **The decode census of every banked certificate point (9,727 points across the n=12/14/16
   ladders + the landed n=8 sets)**: the max distinct-variable count in any decoded formula is **2**;
   the shapes are exactly Q1's families (variables, negation towers up to depth 7, and/or, false,
   failed decodes) — no layered read-once structure appears anywhere (it cannot: 2 variables).
4. **The general bound**: every 2-variable Boolean function has min-DNF ≤ 2 (XOR needs exactly 2;
   nothing needs more) — so the toy's decode range contains NO function that is hard for any
   ≥ 3-term DNF.

### The verdict: KIND 2 — the import is BLOCKED AT THE LANGUAGE, named precisely

The Sipser–Stockmeyer construction cannot be stated as an antichecker generator over the toy's
semantic range: the hierarchical hardness lives in read-once alternating layers over MANY
variables, and the toy's language has 2 (measured), whose every function is a ≤ 2-term DNF
(measured). The SAT-on-encodings hardness — the thing the anticheckers actually kill — lives in
the ENCODING GEOMETRY (which strings decode where), not in formula richness (the same finding as
Q8's, from the decode side). **The port's actual price: a language extension** — new variable
codes give new formula coordinates and a different toy — named and priced as a new-toy decision,
NOT discharged by this corpus's object. Per Run 813's order, this is the honest terminal for the
highest-prior import candidate: the candidate remains open ONLY in the extended-language form.

---

## WHAT THE ENEMY-MODELING THREAD HANDS TO THE CORPUS

- **To Q3–Q4**: the cover number (integral) and the fractional cover number nu* (the LP) are the
  two objectives on the SAME incidence structure — the mass arguments are dual-feasible points and
  the exact covers show them TIGHT at every computable cell; the integrality question (Q4) is
  exactly "when does the LP's optimum stop being achieved by a 0/1 cover/packing" — the probe's
  cover numbers are the integral side's ground truth at the computable cells.
- **To the closed-form hunt**: both import probes close as Kind 2 with MEASURED reasons (no hard
  core under restrictions; a 2-variable language), not as appeals to difficulty — the toy's
  hardness source is the encoding geometry, and the surviving route for the general-s generator
  is the corpus's own: the dual-certificate structure at the (n, s) cells (Q3–Q4's formalization)
  plus the lift/collapse trichotomy (Q5–Q6 + Q2).
- **Record hygiene**: Q8's probe caught and fixed its own DP bug before banking (the first log is
  the buggy run, kept); no banked claims were corrected in this thread (Q5–Q6's correction of the
  Q11 flip count is recorded in its own file).

**THE Q7–Q9 VERDICTS: Q7 KIND 1 (the classification: the antichecker is the cover-number
certificate, verified exact and TIGHT at every computable cell; the generator question open,
named). Q8 KIND 2 (the switching import is out-of-closure: no hard core survives restrictions —
measured; the three prices named). Q9 KIND 2 (the Sipser–Stockmeyer import is blocked at the
toy's 2-variable language — measured; the port requires a language extension, named + priced).**

NO P VS NP CLAIM. Circle.
