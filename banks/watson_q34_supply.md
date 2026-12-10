# Q34 — THE GATE-MEASURE SUPPLY TEST (the narrowing stack's first number)

Written 2026-12-08. Subagent pass, Python only, executing Q34 as posed: the
targets own keying (Run 875b) DOUBLES the packing demand to 2s+1 = 17 at
s = 8, and the toy's (0,0) carrier — the one Attempt 3 just lit — has its
complete difference-structure data recomputable from disk. This file does
NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO LEAN
BUILD. NO P=NP OR P!=NP CLAIM — the supply test is about the TOY's instance
at the TARGET's keying; the filters remain filters.

Bank list: `scripts/q34_supply.py` -> `q34_supply_out.json` (compute 1.7 s),
`q34_supply_py.log`, and this file. Consumed verbatim: the banked
instrument's own `f`/`ftab`/`min_hit`/`brute_cube_search`
(`scripts/wf_v3_attempt.py`, imported, not reimplemented), the on-disk
carrier and gamma (`wf_attempt3_out.json`, `new_form_gammas[0]`).

---

## The header

```
DECIDES:     whether the (0,0) carrier `1011100111010011` — the one
             Attempt 3 lit — supplies the DOUBLED demand 2s+1 = 17
             pairwise-disjoint difference structures at the DECLARED
             gate-measure keying (wit(C) <= 2*size(C), the fan-in-2 gate
             count). MEASURED: m = 9 (exact, doubly confirmed), deficit
             d = 17 - 9 = 8 -> VERDICT (b): THE FIRST MEASURED SUPPLY
             DEFICIT AT THE TARGETS OWN KEYING, on the instance Attempt 3
             certified. Named alongside (the sharp re-pricing datum, banked
             not asserted): the exact fan-in-2 connectivity wit(C) <=
             size(C)+1 re-prices the gate-keyed demand to s+2 = 10 — the
             deficit is STILL positive (1). Verdict (b) under BOTH readings
             of the keying. Q35 (the curve at larger n) takes over with
             d = 8 as its first measured point and its decomposition
             (1 universe-floor + 7 carrier-shortfall) as its first shape.
HOURS:       this pass ~1.5 (the instrument + the exact searches, 1.7 s
             compute; read + arithmetic + bank; no builds).
PRIOR CASE:  Run 875b (the discharge split: the independence leaf
             PROOF-SHAPED, the packed-cover leaf WITNESS-SHAPED; THE WALL
             RE-LOCATED to the packing-supply line; the demand 2s+1);
             Attempt 3 (wf_attempt3_out.json: the (0,0) carrier lit, the
             stage-1 9-packing, min-hit 9, the 39,203-cube receipt); Q28
             sec 2-3 (the forcedness theorem and the budget-line
             arithmetic); L6' / R.0.2 (the declared-measure norm: a
             mispricing is named, not silently adopted); Q7 (the
             antichecker IS the cover-number certificate).
ANALOGUE:    the antichecker lineage (Lipton-Young -> Krajicek -> OPS) —
             the packing IS the certificate's supply side; the connectivity
             arithmetic (the CEIL(n/2)-gate argument, Alon Krymgand's
             circuit notes; Savage Ch. 9) — sharpened here to the tight
             form wit <= size+1, which the loose 2*size bound implied but
             did not state.
LIMIT:       toy scale (n = 16, ONE carrier, one instance); the
             certifier-side instrument is the CUBE class (the general
             circuit class is covered by the landed size-free theorems,
             not by enumeration — stated, not scanned); the sharp
             re-pricing is banked as a DATUM, not as a re-keying of the
             frozen stack (the declared demand stands as the test's basis,
             per the restart rule); the packing searches are exact and
             completed (no budget exhaustion).
```

---

## §0 THE ANCHORS (every banked receipt reproduced before any new number)

- `min_hit` (the banked instrument, verbatim) = **9** at the (0,0) carrier;
  `brute_best = None`, `brute_cubes = 39,203` — byte-identical to the
  Attempt 3 receipts (`pack_receipts`).
- The landed gamma (`new_form_gammas[0]['gamma']`, 9 strings from disk):
  all 9 are D-rejects (f = 0, != z), all 9 diff masks **pairwise
  disjoint** — the Attempt 3 emission reproduced from the strings alone.
- **A two-row transcription slip named** (data hygiene, the corpus norm):
  Part III of `watson_v3_attempt3.md`'s packing table lists the third and
  fourth singleton diffs as {4} and {5}; the on-disk strings give {5} and
  {6} (0-indexed string positions). The STRINGS are the arbiters; the
  structural claim (6 singletons + 3 two-sets, pairwise disjoint) is
  unaffected. No banked receipt depended on the doc's diff column.

## §1 THE RE-DERIVATION AT THE GATE KEYING (the frozen refuter honored)

The refuter was frozen as: *the search must run under the DECLARED
gate-measure keying; a count under the literal keying relabeled as
gate-measure is the enumeration wearing the new convention.* Honored by
DERIVING the structure family at the gate pricing, not relabeling it:

1. **FORCEDNESS at the gate keying (receipts computed per position).** The
   gate-budgeted family F_8 = {fan-in-2 circuits, size <= 8} contains every
   single-variable circuit: `x_b` is a wire (0 gates), `NOT x_b` is 1 gate.
   For each position b of each structure D_j, the forcing circuit that
   fires on z and refuses y_j (the literal matching z's own bit) is
   gate-cheap — **12 receipts computed** (6 singletons + 3 two-sets = 12
   positions, each with its forcing circuit and gate count logged in
   `q34_supply_out.json`). So D_j ⊇ diffZ(y_j) is forced AT THE GATE
   KEYING, exactly as at the literal keying: the forcing circuits are the
   cheapest circuits there are, and the gate budget does not exclude them.
2. **DISCHARGE (size-free, premise machine-checked).** Outside diffZ(y_j)
   the strings agree bit-for-bit (verified programmatically for all 9
   structures), so any circuit blind to D_j reads identical projections at
   z and y_j and cannot separate them — for ALL circuits of EVERY size.
   The gate keying changes nothing in this sentence.
3. **THE FINDING: the hypergraph is keying-invariant.** The gate pricing
   neither enlarges the minimal structures (forcedness is driven by
   gate-cheap circuits) nor requires larger ones (the discharge is
   size-free). The keying enters ONLY through the demand
   (wit <= 2·size <= 16 => k >= 17) and the budget predicate. This is what
   makes the supply test clean: **m is a demand-side-independent number,
   and the deficit is a demand-side fact.**

## §2 THE COMPLETE HYPERGRAPH AND THE EXACT PACKING (ground truth)

Recomputed from disk (the carrier string through the banked `f`, all 2^16
strings):

- **31,927 distinct nonempty difference sets realized** (f(y) = 0, y != z).
- **11 minimal masks under inclusion** — the hypergraph COLLAPSES:
  6 singletons {0}, {1}, {5}, {6}, {10}, {13} (string positions) and
  5 two-sets {3,4}, {8,14}, {8,12}, {8,9}, {11,12}. Every realized mask
  contains one of the 11, so the packing question is exactly a question
  about these 11 edges.
- **tau = 9 EXACT** (ascending exhaustive subset scan: all 39,203 subsets
  of size <= 8 exhausted — the banked receipt — plus part of size 9 until
  the first transversal; witness positions {0,1,4,5,6,8,10,12,13}).
- **m = nu = 9 EXACT**, two independent methods agreeing:
  (i) the subset DP over all 2^16 available-bit states restricted to
  minimal masks (WLOG: shrinking preserves disjointness and realization);
  (ii) an independent pruned DFS maximality search. Seeded at the landed
  9, both searches prove **no 10th structure exists**.
- **THE STRUCTURAL CERTIFICATE (why 9, not just a search result):** the
  only realized singletons are the 6 contrastive directions (|I| = 6 — the
  same count that made the one-hot form dark in Attempt 2); every realized
  mask of size >= 3 shrinks to a 1- or 2-mask; among the 5 two-sets, three
  share position 8 and two share position 12, so at most 3 are mutually
  disjoint ({3,4} + one 8-set + {11,12}). Hence nu <= 6 + 3 = 9, and the
  landed packing attains it. **The (0,0) carrier's packing supply is
  |I| + (the two-set harvest) = 6 + 3 = 9 — the Attempt 2 residue's own
  number, now seen as the supply ceiling.**
- **THE MAX-PACKING (which structures):** the landed stage-1 gamma IS a
  max-packing — 6 forced singletons {0},{1},{5},{6},{10},{13} + the
  two-sets {3,4},{8,14},{11,12} (each realized by a D-reject string on
  disk; the DP's alternate optimum swaps {8,14} for {8,9} — the max-packing
  is not unique, its SIZE is).

## §3 THE GATE-KEYED BUDGET INSTRUMENT (the demand side, at the toy)

A cube fixing S to z's values as a fan-in-2 circuit costs
(|S|-1) AND gates + one NOT per negated literal (positions where z = 0);
gate cost g(S) = (|S|-1) + |S ∩ zeros(z)|. All 65,535 subsets scanned
against the 11 minimal masks:

- **Min gate-cost certifying cube = 13 gates** (wit = 9; a 9-transversal
  costing 8 ANDs + 5 NOTs). **0 certifying cubes within 8 gates.**
- **THE GATE-KEYED NO SIDE (cube class) HOLDS.** The literal keying's NO
  side (0 certifiers within 8 literals, tau = 9) is not an artifact of the
  keying: at the gate pricing the instance is STILL a NO instance, with
  slack (13 > 8). The deficit measured below is therefore a genuine
  SUPPLY deficit on a genuine NO instance — not a NO-side flip.
- General circuits (beyond cubes), stated not scanned: every correct
  circuit has wit ⊇ a transversal, so wit >= tau = 9 (class-free, the
  landed independence's form), and wit <= size+1 (§4) gives size >= 8;
  the exact general-class minimum is out of scope and not needed — the
  budget line runs on the wit bounds, not on the certifier minimum.

## §4 THE DEMAND ARITHMETIC — the declared test AND the sharp re-pricing

- **THE DECLARED TEST (as frozen, run as declared):** wit(C) <= 2·size(C)
  (Run 875b's keying, the CEIL(n/2)-gate argument's form). At s = 8:
  wit <= 16, so the budget line needs **k >= 17**. Universe bound:
  pairwise-disjoint nonempty subsets of [16] number <= 16 — so even a
  perfect carrier could not host 17 at n = 16; the structural floor
  deficit is 1.
- **MEASURED: m = 9.  DEFICIT d = 17 - 9 = 8**, decomposing as
  **1 (n = 16 < 17: the toy window cannot host the doubled demand at all)
  + 7 (the carrier's own shortfall below the universe bound 16)**.
- **THE SHARP RE-PRICING DATUM (banked, per the R.0.2 declared-measure
  norm).** The exact fan-in-2 connectivity is **wit(C) <= size(C) + 1**:
  in the dependency-closed subgraph H (h gates), every non-output gate has
  an internal out-edge, so >= h-1 of the 2h input slots are gate-to-gate
  wires and the variable slots number <= h+1; each essential variable
  occupies one. Tight (the full binary tree). The declared 2·size is the
  looser corollary (valid for size >= 1; the wire at size 0 is harmless —
  wit 1 << tau). Cross-check on the toy: the min certifier has wit =
  tau = 9 <= 8 + 1. Under the sharp form the gate-keyed demand is
  **s + 2 = 10**, and the deficit is **10 - 9 = 1 — STILL POSITIVE.**
  **No reading of the gate keying rescues the toy: (b) under the declared
  2s+1 = 17 AND under the sharp s+2 = 10.** The declared demand stands as
  the test's basis (the restart rule; the sharp arithmetic is a named
  datum for the stack, not a silent re-keying — it NARROWS the deficit
  from 8 to 1 at the same m).

## §5 THE VERDICT

**(b) NO.** The toy's (0,0) carrier — the instance Attempt 3 certified
(min-hit 9, P = 1, exhaustive receipts) — supplies **m = 9** pairwise-
disjoint difference structures at the gate-measure keying, exactly its
LITERAL-keying demand (s+1 = 9, tight both directions: the toy sits at its
literal-measure optimum and has nothing beyond it), and **tops out 8 short
of the DOUBLED demand 17**. THE DEFICIT d = 8 IS THE FIRST MEASURED SUPPLY
DEFICIT AT THE TARGETS OWN KEYING — the wall's first number, on the
instance the emission rule just certified. The supply gap defers to Q35
(the curve at larger n), which inherits:

1. the decomposition 1 + 7 (universe floor vs carrier shortfall) — at
   larger n with s fixed the floor vanishes (2s+1 <= n) and the whole
   deficit becomes carrier-structural;
2. the mechanism — the supply ceiling is |I| + (harvest) = 6 + 3: the
   contrastive count caps the singleton supply, and the two-set harvest is
   capped by the conflict structure of the minimal multi-masks;
3. the sharp re-pricing datum (wit <= size+1, demand s+2) — the gate
   keying's honest arithmetic, which the stack's 2s+1 demand overprices by
   s-1 at every s (named, not adopted: the declared keying stands until
   the stack re-keys it);
4. the gate-keyed NO side receipt (min certifier 13 gates at the cube
   class) — the instance stays a NO instance at the target's pricing, so
   the deficit is supply-side all the way down.

---

## The refuters (pre-registered / honored)

1. **The relabeling refuter (frozen by the prompt — HONORED).** The
   structures were re-derived AT the gate pricing: 12 forcedness receipts
   (every forcing circuit <= 1 gate <= 8, inside the budget) + the
   size-free discharge (premises machine-checked). The derivation's
   finding — the hypergraph is keying-invariant — is what licenses
   carrying m across keyings; a bare relabel would have been the
   enumeration wearing the new convention. The demand side was re-derived
   too (wit <= 2·size receipts; the sharp wit <= size+1 named alongside).
2. **The measure refuter (Q28's, carried).** The demand names its measure:
   declared 2s+1 = 17 (wit <= 2·size); sharp s+2 = 10 (wit <= size+1).
   Under BOTH, the deficit is positive (8 and 1). A claim that the toy
   "meets the gate demand" is dead under either reading.
3. **The packing-exactness refuter.** nu was computed by two independent
   exact methods (the 2^16-state subset DP and a pruned DFS) and is pinned
   between the landed 9-packing below and tau = 9 (exhaustive ascending
   scan) above — plus the structural certificate (6 singletons + the
   3-of-5 conflict-capped two-set harvest). A wrong search cannot move the
   number: the minimal-edge structure alone proves nu = 9.
4. **The NO-side refuter.** If a <= 8-gate certifier had existed, the
   instance would not be a NO instance at the gate keying and the supply
   deficit would be moot. Measured: 0 certifying cubes within 8 gates
   (min 13). The NO side HOLDS; the deficit is genuine.
5. **The transcription refuter (new, small).** Part III of
   `watson_v3_attempt3.md`'s packing-table diff column has a two-row
   off-by-one ({4},{5} vs the strings' {5},{6}). The on-disk strings are
   the arbiters; the landed packing's disjointness and structure
   reproduce. No receipt depended on the doc column.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters. This pass
does not construct any real-scale packed cover, does not discharge
REMAINING_TARGET_WORK §5.1's obstacle, and does not re-key the frozen
stack — the declared 2s+1 demand was run AS DECLARED, and the sharp
arithmetic is banked as a datum for the stack's own adjudication. The
certifier-side instrument is the cube class; the general circuit class is
carried by the landed size-free theorems (wit >= tau; wit <= size+1), not
by enumeration. The prior case for the closed independence leaf is Run
874b; for the open supply leaf, Run 873b + Attempt 3; this file adds the
supply test's first number. TETHER_VPVNP_TRANSFER_RECORD.md NOT written
(the main session stamps). Circle.
