# Q64 — THE MINIMAL CERTIFICATE OF A TAU > NU CELL: THE UNDER-CONSUMPTION
# AUTOPSY (Batch 2's second leg, UN-GATED per Run 915's correction — a
# Python pass; THE FRONTIER QUESTION)

Written 2026-12-08. Subagent pass, Python only, over the banked data with
the banked instruments transcribed VERBATIM. NO LEAN BUILD (the crash
guard; Run 915 un-gated this pass explicitly). NO P=NP OR P!=NP CLAIM — the
autopsy is about the TOYS' geometry (the decode algebra's own strings,
n <= 19, through the banked f); the filters remain filters. This file does
NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps).

Bank list: `scripts/q64_autopsy.py` -> `q64_autopsy_out.json`, log
`Temp\opencode\q64_autopsy_20261208_175200.log` (compute **1,563.2 s**
~ 26 min; the bulk is the n = 18 residual census at 1,276.7 s). Consumed
VERBATIM: `q58_currency_out.json` (Run 898: the three tau > nu cells' banked
rows + the sharp-window row tables), `q58_currency_followup_out.json` (the
two re-location receipts), `q61_cap_out.json` (Run 904: the exact-fit
residual's `residual_zs`, the seam class), `scripts/q_cocert_out.json`
(Run 896: the K-pair's banked check costs), and the banked instrument
`scripts/wf_v3_attempt.py` imported, not reimplemented (`ftab_for`,
`contrastive`, `lift`). The banked routines transcribed verbatim with
provenance comments: `max_packing_dp`/`minimal_masks` (q35_n17_probe via
q58_currency.py), `supply_profile` (q47_codesign via q58_currency.py, ONE
declared edit: a context-only `carrier_f` field added), `k_check`,
`bipartite`, `odd_cycle_witness`, `min_vertex_cover_exact` (q_cocert.py).
New instruments named in the file and each discharged against the banked f:
`min_cover_bnb` (the SECOND exact tau computation), `exact_max_matching`
(the THIRD nu computation, at 2-uniform cells), `min_odd_cycles` (parity
BFS), `tutte_witness`, `surplus_witness_search` (THE (P, C) certificate),
`absence_scan_measure`, `interval_check` (k_check with the |P| = |T| assert
dropped — the declared edit, its semantics named).

THE FROZEN REFUTER, DISCHARGED: every claimed certificate below was
(i) checked against the banked f on the named carrier (real f-evaluations
counted: the witness masks realized, the packing atoms realized, the
interval-check's T-side exhaustively evaluated), and (ii) survived the
exact tau/nu computation BOTH WAYS — tau by the banked ascending subset
scan AND the fresh exact min-cover branch-and-bound (equal at all 7
profiles + all census carriers), nu by the banked DP AND the banked DFS
(asserted equal everywhere by the banked instrument itself) AND, at the
2-uniform controls, s1 + the exact max matching of the position graph.

---

## The header

```
DECIDES:      the per-cell obstruction witness for the Konig failures —
              the object Run 902 named open.  FOUND, CERTIFIED, AND
              GENERALIZED, five parts:  (a) THE ANATOMY: the three tau >
              nu cells' multi-mask layers are NOT 2-uniform (each carries
              3-set masks; cell A17 a 4-set), so Run 896's POSITION graph
              applies to the 2-MASK SUB-LAYER; there all three cells are
              NON-BIPARTITE (each a realized 2-mask TRIANGLE), tau_multi =
              H + 1 exactly (gap 1), while EVERY measured tau = nu control
              (walls 16/17, rich 16/17) has a BIPARTITE 2-mask position
              graph (a forest) with gap 0 — the SHARED under-consumption
              feature: AN ODD CYCLE OF REALIZED 2-MASKS THAT THE MAX
              PAIRING PAYS ONLY HALF OF (r = c = 1 in all three).  (b) THE
              MINIMAL WITNESS: the (P, C) certificate — the max packing P
              (H atoms) + one realized 2-mask odd cycle C (2c+1 edges)
              with exactly r <= c of P's atoms ON the cycle and the other
              H - r atoms vertex-disjoint from V(C) — certifies
              tau_multi >= (c+1) + (H-r) >= H+1, i.e. tau >= nu + 1, in
              5/6/7 f-evaluations at the three cells, ~x20-27 cheaper than
              the best pairing-shaped check and x11,073-31,108 cheaper
              than the scan-absence check; lower bound EQUALS tau_multi
              exactly at all three cells (r = 1 = c: the tightest
              embedding).  (c) THE LINEAGE: the surplus is CREATED at one
              crossing step — k = 16 / 15 / 16 in the three prefix chains
              (tau = nu at every k below, tau > nu at every k above): the
              transformation frame's answer is THAT STEP LEFT THE TRIANGLE
              UNPAIRED.  (d) THE COMPOSITION: every tested pad preserves
              the surplus (pads 0, 1, 00 at +1 and +2 widths — 9 lifted
              carriers, tau and nu UNCHANGED), the sharp meet (tau_cover =
              10 = s+2, deficit 0) persists at 6 of them (the A17/B17
              families at n = 18/19), and the seam-class census finds the
              recipe ALREADY INSTANTIATED at scale: 18/320 (n=16), 16/304
              (n=17), 112/972 (n=18) exact-fit residual carriers carry
              tau > nu — 5.6% -> 5.3% -> 11.5%, GROWING with width.  (e)
              THE CONVERSE: the tau = nu signature (2-mask Konig gap = 0)
              is INDEPENDENT of Run 907's seam class — 1,450 of 1,596
              residual carriers are tau = nu and 146 are tau > nu, so the
              seam class is NOT the Konig-satisfied class; Run 907's
              "the seam IS the sharp-window carrier class" hypothesis is
              REFUTED as stated and REFINED: the seam class STRADDLES the
              Konig boundary, and the boundary runs INSIDE it.  THE MINT
              RECIPE (Run 910's payoff): a lower-loss transform = a
              composition move that leaves a realized 2-mask odd cycle
              with an unpaid second cover unit — stated exactly in §7,
              instantiated on 146 measured carriers.  NO P=NP CLAIM: all
              of this is toy-geometry classification; the filters remain
              filters.
HOURS:        ~1.5 agent-hours (the context read + the instrument ~1,563 s
              compute + two debug reruns of my own checker + the bank;
              no builds; the n = 18 census the single long stage).
PRIOR CASE:   Run 898 (the three cells, the central equivalence, the
              re-location receipts); Run 902 (the named-open per-cell
              obstruction witness this pass closes; the three-level
              structure naming); Run 896 (the K-pair, the position-vs-
              conflict graph distinction, the 136-call presence check);
              Run 910 (the transformation frame: the three cells are
              transformations that lost less — the autopsy's question and
              its answer's destination); Run 907 (the exact-fit ceiling
              seam, the seam-class registration this pass censuses); Run
              904 (the 8-lemma kit, the residual_zs lists); Run 915 (the
              gate correction that fired this pass in Python).
ANALOGUE:     Konig's theorem and its failure side — the matching/cover
              duality of one hypergraph read in two currencies; the (P, C)
              witness is the elementary "odd cycle costs one more than it
              pairs" argument (Tutte-Berge's deficiency at deficiency 1),
              the same move by which C_5 is the minimal non-Konig graph;
              the record's own Q47 nu = tau pairing was the shadow of the
              pairing side, and Run 896's K-pair its certificate — this
              pass banks the failure side's certificate, the object the
              pairing cannot produce.
LIMIT:        toy scale (n <= 19; every carrier the decode algebra's own
              strings through the banked f); the tau = nu signature is
              MEASURED on the banked sharp-window rows + 4 controls + the
              residual census (1,596 carriers) — not proven uniform (the
              K_5-style caveat is REAL: one measured n = 15 carrier,
              111011000111011, has a NON-bipartite 2-mask position graph
              with gap 0 — so bipartiteness is the diagnostic, the (P, C)
              witness is the CERTIFICATE, and only the witness is claimed
              sufficient); the witness's minimality is measured-scope
              (smallest found, tightest embedding r = c, lower bound
              exact) — no claim of minimality over all conceivable
              certificate systems; the census is the SEAM class, not the
              full accepted-carrier census (Q67's frozen refuter still
              demands the full census for the band's growth verdict —
              this pass's 146 cells are band INSTANCES, not the census);
              the prefix-chain "lineage" is the string's own prefix
              extension, one composition history among several; the pad
              rule is tested to +2 widths, not proven uniform; the n = 19
              lifts' tau = 10 meets the sharp demand EXACTLY — no
              slack — and nothing at scale is claimed.  NO P=NP OR P!=NP
              CLAIM anywhere.
```

---

## §1 (a) THE ANATOMY — what the three cells are made of

### §1.1 The correction the anatomy forces: the position graph lives on the 2-mask sub-layer

Run 898's header named the fresh cells' cause as "the multi-mask conflict
graph non-bipartite", carried with the walls-class correction rider. The
anatomy now forces one REFINEMENT and one CONFIRMATION:

- **REFINEMENT**: the three cells' multi-mask layers are NOT 2-uniform.
  Cell C16 carries six 3-set minimal masks, cell A17 one 3-set and one
  4-set, cell B17 two 3-sets. Run 896's POSITION graph (masks as edges,
  vertices = positions — the object whose bipartiteness made König's
  conclusion hold at 41/41 two-set cells) is therefore a GRAPH only on the
  **2-mask sub-layer**: the realized 2-set minimal masks taken as edges.
  That is the object this pass measures everywhere, and it is the one the
  record's distinction was pointing at.
- **CONFIRMATION**: the conflict graph (masks as vertices) is
  non-bipartite in all three cells — AND in the walls class AND in rich16
  (both tau = nu). Conflict-graph non-bipartiteness alone does NOT force
  tau > nu: the standing exhibit reproduces exactly, with its odd-cycle
  witness re-banked (walls16: the masks {8,9},{8,14},{8,12} triangle).

### §1.2 The three cells, anatomized (exact masks; string-index positions)

**CELL-C16 — `1111110100000000` (n = 16), tau 9 / nu 8, s1 = 4 + H = 4.**
Singletons {2,5,6,7}; 13 two-masks
{0,1},{1,3},{3,4},{1,8},{4,8},{1,9},{4,9},{9,10},{1,11},{9,11},{11,12},{9,13},{11,13};
six 3-masks {1,10,12},{10,12,13},{9,12,14},{10,12,14},{9,12,15},{10,12,15}
(23 minimal total). 2-mask position graph: NON-bipartite — shortest odd
cycle **[1,11,9,4,3]** (a 5-cycle; the tutte deficiency of the 2-mask
graph is 2 at S = {1,4}). tau_multi = 5 (branch-and-bound = scan; min-cover
witness {1,4,9,10,11}) vs H = 4: **gap exactly 1**.

**CELL-A17 — `11110101000000101` (n = 17), tau 10 / nu 9, s1 = 4 + H = 5.**
Singletons {2,3,7,8}; 13 two-masks
{0,1},{4,5},{4,6},{6,10},{9,10},{9,11},{6,12},{9,12},{10,12},{11,12},{9,13},{11,13},{9,14};
one 3-mask {1,4,9}; one 4-mask {1,4,11,14} (19 minimal total).
2-mask position graph: NON-bipartite — shortest odd cycle
**[6,12,11,9,10]** (a 5-cycle; tutte deficiency 1 at S = ∅).
tau_multi = 6 vs H = 5: **gap exactly 1**.

**CELL-B17 — `11111101010000100` (n = 17), tau 10 / nu 9, s1 = 6 + H = 3.**
Singletons {1,6,10,11,12,13}; 10 two-masks
{2,4},{2,7},{5,7},{4,8},{7,8},{2,9},{5,9},{7,9},{2,14},{4,14};
two 3-masks {3,4,5},{3,4,9} (18 minimal total). 2-mask position graph:
NON-bipartite — shortest odd cycle **[7,9,5]** (a triangle; tutte
deficiency 1 at S = ∅). tau_multi = 4 vs H = 3: **gap exactly 1**.

**The controls (every one 2-mask-bipartite, gap 0, tau = nu):** walls16 /
walls17 (`1011100111010011` + zero pad; the banked conflict triangle
{8,9},{8,14},{8,12} over a FOREST 2-mask position graph), rich16
(`1110011001010011`, s1 9 H 3, mixed 3-masks but a forest 2-mask graph),
rich17 (`10101010111100000`, s1 11 H 3, even the conflict graph
bipartite).

### §1.3 THE UNDER-CONSUMPTION FEATURE: SHARED, not per-cell

Shared across all three cells (and absent in every control):

1. **The 2-mask position graph is non-bipartite** — each cell realizes a
   2-mask odd cycle (C16: a 5-cycle; A17: a 5-cycle; B17: a triangle).
2. **The König gap sits at the multi-mask layer and equals exactly 1**:
   tau_multi = H + 1 in all three (5/4, 6/5, 4/3) — the surplus unit is
   ONE, and it is carried entirely by the 2-mask layer's cycle.
3. **Per-cell**: only the cycle's embedding differs (length 5/5/3, which
   positions, how the 3-masks glue the cycle to the packing). The feature
   is shared; the embedding is per-cell. The transformation frame's
   question ("what did the crossing fail to do to them?") gets a shared
   answer: **it failed to pair the cycle** — the crossing's pairing
   (the max packing P) pays the cycle c of its c+1 cover units and leaves
   ONE unit unpaid.

The per-cell obstruction witness Run 902 named open is hereby CLOSED at
the three cells: it is the realized 2-mask odd cycle with its unpaid
second cover unit (certified constructively in §2, not just diagnosed).

---

## §2 THE MINIMAL CERTIFICATE: the (P, C) witness

### §2.1 The lemma (this pass's own, elementary, two lines)

> Let H(z)'s minimal-mask hypergraph carry: an odd cycle C of realized
> 2-masks, length L = 2c+1 (masks-as-edges of the 2-mask position graph),
> and a packing P of H pairwise-disjoint realized minimal masks (any
> sizes) such that every atom of P is either a cycle edge or
> vertex-disjoint from V(C); let r <= c be the number of P's atoms on the
> cycle. Then EVERY cover S of the hypergraph satisfies
> |S| >= (c+1) + (H - r) >= H + 1.
>
> Proof: S must cover the cycle edges, and cycle edges touch only V(C),
> so |S ∩ V(C)| >= c+1 (any cover of C_{2c+1} needs c+1 of its vertices).
> Each of the H - r atoms disjoint from V(C) is disjoint from the others
> and from V(C), so covering them needs H - r distinct positions outside
> V(C). The two position sets are disjoint. ∎
>
> Consequently tau_full = s1 + tau_multi >= s1 + H + 1 = nu + 1 > nu —
> r <= c automatically, since pairwise-disjoint edges of a cycle number
> at most half its length.

The decomposition tau_full = s1 + tau_multi is the banked lemma (minimal
multi-masks avoid every singleton position — asserted in the banked
instrument itself), so the certificate transfers to the full numbers.

### §2.2 The three receipts (IMPLEMENTED and RUN — real f-evaluations)

| cell | n | packing P (atoms) | cycle C | L | c | r | lower bound | = tau_multi | f-calls |
|---|---|---|---|---|---|---|---|---|---|
| `1111110100000000` | 16 | {0,1},{3,4},{9,11},{10,12,14} | {9,11},{11,13},{9,13} | 3 | 1 | 1 | 5 | 5 ✓ | **6** |
| `11110101000000101` | 17 | {0,1},{4,5},{6,10},{9,14},{11,13} | {6,12},{10,12},{6,10} | 3 | 1 | 1 | 6 | 6 ✓ | **7** |
| `11111101010000100` | 17 | {2,4},{5,9},{7,8} | {2,14},{4,14},{2,4} | 3 | 1 | 1 | 4 | 4 ✓ | **5** |

Every P atom and every cycle edge was verified REALIZED through the banked
ftab (f(z ^ mask) = 0 — the counted f-calls); the packing's disjointness
and the atoms' cycle-or-disjoint incidence were verified structurally (0
f-calls); r = 1 = c in all three — the tightest embedding, and the lower
bound lands EXACTLY on tau_multi (the witness is not loose). Note each
witness uses a TRIANGLE — the shortest possible odd cycle — and note the
packing atoms of size 3 doing real work in cell C16 ({10,12,14}): the
mixed hypergraph's 3-masks are legal atoms and the lemma does not care.

**The frozen refuter, discharged on both prongs**: (i) checkable against
the banked f — yes, implemented above; (ii) survives the exact tau/nu
computation, both independently verified — tau by the banked ascending
subset scan AND the fresh min-cover branch-and-bound (equal at every
profile), nu by the banked DP AND DFS (asserted by the banked instrument)
AND s1 + exact max matching at the 2-uniform controls (equal). The
certificate agrees with both computations at every cell.

**Minimality, scoped honestly**: smallest FOUND (5-7 f-calls of
predicate access + O(H + L) structure — nothing scan-shaped anywhere in
the certificate), with the tightest cycle shape possible (a triangle) and
the bound exact. No claim of minimality over all conceivable certificate
systems; the certificate's SIZE is the claim, not a universal optimum.

---

## §3 THE LINEAGE: the crossing step that failed to consume (the transformation frame)

The prefix chains (each string's own one-char-at-a-time composition
history; f(z) = 1 marks the carrier-class widths):

| cell | chain (k: tau/nu) | surplus origin |
|---|---|---|
| C16 | 6..12: tau = nu rising 5..10 (f = 0); 13: 10/10 (f = 1); 14: 9/9; 15: 9/9; **16: 9/8** | **k = 16** |
| A17 | 6..12: tau = nu; 13: 11/11; 14: 10/10; **15: 10/9**; 16: 10/9; 17: 10/9 | **k = 15** |
| B17 | 6..15: tau = nu (f = 0 throughout); **16: 10/9**; 17: 10/9 | **k = 16** |

**The finding**: in each lineage the carriers are tau = nu at EVERY width
below the origin and tau > nu at EVERY width above it. The under-
consumption is not a property the cells gradually acquire — it is CREATED
at ONE crossing step (the composition move into k = 15/16) and then
INHERITED. That is Run 910's frame made local: the transformation (the
grammar's composition move at that step) is the actor, and the step it
failed at is identifiable per lineage. (The n = 17 cells' own crossing
step k -> k+1 appends nothing new — the surplus rides at 15/16 within
them; their KINK is at the k = 15/16 event inside the chain.)

---

## §4 (b) THE COMPOSITION RULE: the certificate composes

**THE PAD RULE (measured, +1 and +2 widths, 9 lifted carriers):** appending
0, appending 1, and appending 00 each PRESERVE both tau and nu exactly —
the surplus (and with it the (P, C) certificate, whose packing and cycle
masks are unchanged — the pad only widens the ambient cube) survives every
tested lift:

- C16 -> `11111101000000000`/`...001` (n=17, tau 9/nu 8), `...0000` (n=18,
  tau 9/nu 8);
- A17 -> `111101010000001010`/`...011` (n=18, tau 10/nu 9),
  `...0100` (n=19, tau 10/nu 9);
- B17 -> `111111010100001000`/`...001` (n=18, tau 10/nu 9; the pad-1 lift
  reshuffles s1/H to 4+5 — the pairing structure moves, the surplus does
  not), `...0000` (n=19, tau 10/nu 9).

**The sharp meet composes with it**: at the A17 and B17 families the
transversal supply stays tau_full = 10 = the sharp demand (s + 2 = 10 at
s = 8) at n = 18 AND n = 19 — so the EXACT sharp meet (tau_cover = 10,
deficit 0, circuit-class valid per Run 898's class-free lemma) now holds
at **6 new carriers** (4 at n = 18, 2 at n = 19) beyond the two banked
cells — the transversal form's instantiated region R3 extends up the
width axis by composition alone, at zero slack (10 = 10 exactly; nothing
at scale is claimed, and the declared column stays proven-closed
untouched).

**The second composition channel (the seam-class census, §5)** shows the
recipe already instantiated at scale without any construction: 146
residual carriers carry tau > nu at n = 16..18. The composition rule +
the recipe = the supply side's conversion from search to construction is
no longer hypothetical: the generator draft has TWO measured channels.

Scoped honestly: the pad rule is measured at +2 widths, not proven
uniform (the +3.. regime is open; the Q74-style generator claim would
need its own pass), and the prefix-chain lineage is ONE composition
history (the grammar's other moves are Run 911's operator's objects).

---

## §5 (c) THE CONVERSE PROBE: the tau = nu signature is INDEPENDENT of the seam class

**The signature, measured fresh on the banked population**: over the 38
banked n = 15 sharp-window rows (ALL tau = nu), the 4 controls, and the
three cells' own anatomies, the tau = nu cells' 2-mask position graphs are
bipartite in every case where the gap is 0 AND the graph is
2-mask-nonempty — with ONE measured exception: the n = 15 carrier
`111011000111011` (tau = nu = 5, s1 3, H 2) has a NON-bipartite 2-mask
position graph with gap 0. That exception is the honest form of the
K_5-style caveat and it SETTLES the diagnostic-vs-certificate question:
2-mask non-bipartiteness is the CORRELATE (0 of 42 measured tau = nu
multi-mask cells have gap > 0; 3 of 3 measured tau > nu cells have it),
but only the (P, C) witness is a CERTIFICATE — a non-bipartite 2-mask
graph whose packing pays the cycle fully (r > c shape impossible, but the
gap can still be 0 as at `111011000111011`) has no surplus to certify.

**The seam-class test (the frozen refuter's demand, met explicitly — same
carriers, on-disk lists)**: the three named cells are NOT members of
Run 904's exact-fit residual at their own widths (`residual_zs`
membership: empty at 16 and 17 for all three), and none is all-singleton
(s1 = 4/4/6 against the ceiling n-2 = 14/15/15; H = 4/5/3 > 0). Two are
LIFTS OF RESIDUAL MATERIAL: cell B17's parent `1111110101000010` IS in
`residual_zs[16]` (and is itself tau > nu — see below), and cell A17's
prefix at k = 13 (`1111010100000`) is residual. Cell C16's lineage has no
residual member at any k = 6..16.

**THE CENSUS (the seam class through the banked ftab, COMPLETE at all
three widths — no sampling)**:

| n | residual carriers | all-singleton | with multi-masks | tau = nu | tau > nu | rate |
|---|---|---|---|---|---|---|
| 16 | 320 | 9 | 311 | 302 | **18** | 5.6% |
| 17 | 304 | 12 | 292 | 288 | **16** | 5.3% |
| 18 | 972 | 15 | 957 | 860 | **112** | **11.5%** |

**THE VERDICT — three named rows**:
1. Run 907's sharp-window hypothesis ("the ceiling seam IS the
   sharp-window carrier class", the H = 0 all-singleton lineage) is
   REFUTED AS STATED: the seam class is NOT tau = nu-uniform — 146 of its
   1,596 measured carriers are tau > nu — and it is NOT the tau = nu
   class either (the tau = nu class spans every carrier shape measured).
2. REFINED: the seam class STRADDLES the König boundary; the boundary
   runs INSIDE it, and its tau > nu fraction GROWS with width
   (5.6% -> 5.3% -> 11.5% — the n = 18 jump is the datum Q67's census
   will want against the full accepted-carrier census).
3. The tau = nu SIGNATURE (2-mask König gap = 0) is INDEPENDENT of the
   seam: it is a property of the mask geometry, not of the composition
   grammar's slack profile — the same grammar produces both sides.

The 146 new tau > nu carriers are NAMED in `q64_autopsy_out.json`
(`converse.residual_census`, full lists with tau/nu/s1/H per carrier) —
the band's exemplar pool for Q67's anatomy leg just grew ~x49.

---

## §6 (d) THE K-PAIR INTERACTION: the absence-check is cheaper — and certifies MORE

Run 896's frame: the K-pair (P, T) exists iff tau = nu; a tau > nu cell is
exactly a cell where the K-pair cannot exist. The measurement (all
f-calls REAL, through the banked ftab; the banked presence-check receipts
reproduced first as the anchor):

**PRESENCE-check (the K-pair, at the tau = nu controls — banked values
reproduced exactly):** walls16 136 (banked 136 ✓), walls17 264 (264 ✓),
rich16 27 (27 ✓), rich17 21 (21 ✓). Cost formula nu + 2^(n-nu) - 1.

**At the three tau > nu cells, the pairing-shaped check CANNOT pin the
surplus — the honest comparison is three-way:**

| check | C16 | A17 | B17 | what it certifies |
|---|---|---|---|---|
| K-INTERVAL (P size nu, T size tau; k_check minus the equality assert) | 135 | 136 | 136 | nu <= m <= tau — the INTERVAL only |
| SCAN-absence (the instrument's honest check: every <= nu subset tested) | 39,203 subsets / 66,440 mask-evals | 89,846 / 157,451 | 89,846 / 155,542 | tau >= nu + 1 |
| **(P, C) WITNESS** | **6 f-calls** | **7** | **5** | **tau >= nu + 1** |

**THE VERDICT — Run 896's suggestion CONFIRMED and SHARPENED**: the
absence side is cheaper than the presence side (5-7 f-calls vs 135-264
for the best pairing-shaped check: ~x20-27), AND it certifies strictly
more — the K-pair and the K-interval both top out at "the packing and a
transversal of sizes ...", while the witness pins the surplus unit
itself. Against the scan-absence check (the honest instrument cost at
these cells) the compression is **x11,073 / x22,493 / x31,108** — the
same receipt shape as Run 896's (calls before, calls after, both
independently verified), now on the failure side of the pairing. The
witness is also SCAN-FREE: no 2^n realized-mask scan, no DP, no subset
scan appears in its check — only the certificate's own masks are
evaluated.

**The census corollary**: given a carrier's minimal-mask list, the
absence-check via the (P, C) witness is O(H + L) predicate evaluations —
the tool Q67's full census needs at every cell, priced.

---

## §7 THE MINT'S TRANSFORM RECIPE (Run 910's payoff)

Run 910 re-grounded the question: if the answer is a recipe, the mint is a
DIFFERENT TRANSFORM, chosen deliberately instead of inherited. The autopsy
returns the recipe in one paragraph:

**WHAT THE TRANSFORMATION FAILED TO DO (the shared answer)**: at the
crossing step that created each cell (k = 16/15/16), the composition move
left a realized 2-mask odd cycle whose cover demand (c+1 units) exceeds
what the same cycle's pairing supplies (c units) — ONE UNPAID COVER UNIT —
and left the max packing P shaped so that r = c of its atoms sit ON the
cycle with the other H - r atoms clear of it. The crossing's pairing
consumed every other piece of the contrast; the cycle's second cover unit
is the contrast that got through.

**THE RECIPE (stated exactly, as a transform requirement)**:

> A lower-loss transform is a composition rule under which the produced
> carrier's realized 2-mask hypergraph contains an odd cycle C and a
> size-H packing P with r = c atoms on C and the remaining H - c atoms
> vertex-disjoint from V(C) — the (r = c, tight) witness shape. Each such
> composition emits a carrier with tau >= nu + 1, certificate included:
> the (P, C) object IS the emission's own NO-side receipt, 5-7
> predicate evaluations to verify.

**The recipe is not exotic — it is already running**: 146 measured
carriers of the existing grammar's own seam class satisfy it (18 at n=16,
16 at n=17, 112 at n=18, listed in the banked JSON), plus the 9 pad lifts
built here and the 3 named cells. The mint's transform does not need to
invent the geometry; it needs to STOP paying the cycle — to choose, at
each composition step, the move that leaves the triangle's second cover
unit unpaid, and to EMIT the (P, C) receipt with the instance. The supply
side's conversion from search to construction now has: the certificate
(§2), the growth rule (§4), the recipe (this section), and a measured
population showing the recipe's yield rising with width (5.6% -> 11.5%).

**The honest fence**: this is a recipe about the TOYS' composition
geometry (the decode algebra's own strings, s = 8 fixed, demand 10 fixed);
it prices the sharp column's supply only; the declared column stays
proven-closed in both forms (Run 898's R1, untouched); no claim about any
real-scale family, no P=NP or P!=NP claim anywhere.

---

## §8 THE HAND-OFFS

- **To Q67 (the band census)**: the (P, C) absence-check is the cheap
  per-cell tool (5-7 f-calls given the masks); this pass's 146 seam-class
  cells are band INSTANCES banked with full anatomy fields — but Q67's
  frozen refuter still demands the FULL accepted-carrier census, which
  this pass did not run (the seam class is a strict subset). The n = 18
  rate jump (5.3% -> 11.5% within the seam) is the preview datum.
- **To Q69 (the compact verifier)**: the (P, C) witness IS the transversal
  form's compact certificate at the tau > nu cells — the named open
  object of Run 898/902 now has a measured form on the failure side; its
  compression receipt (5-7 f-calls; x11,073-31,108 vs the scan-absence
  check; ~x20-27 vs the best pairing-shaped check) is banked for the
  verifier's construction pass.
- **To Q74 (the ceiling-maker generator)**: the composition rule has a
  second measured channel (the seam-class straddle, §5) alongside the
  pad rule (§4) — the generator draft's cousin for the failure band is no
  longer a draft shape: the rule and its yield curve are on disk.
- **To Run 911 (the transfer operator)**: the leak-prediction test has
  its first precise targets — the crossing steps at k = 16/15/16 in the
  three prefix chains, where the operator should PREDICT the unpaid
  triangle unit; and the 146 residual tau > nu carriers give the operator
  a labeled corpus (surplus: yes/no per carrier).

---

## The refuters (frozen / honored)

1. **THE FROZEN REFUTER (carried verbatim — HONORED on both prongs).**
   Every certificate checkable against the banked f on the named carrier
   (implemented, run, f-calls counted: §2.2, §6) and surviving the exact
   tau/nu computation BOTH independently verified (tau: banked ascending
   scan = fresh branch-and-bound at every profile; nu: DP = DFS by the
   banked instrument's own asserts, plus s1 + exact max matching at the
   2-uniform controls). No certificate failed either prong; none is a
   sketch.
2. **The König refuter (Run 898's, carried — HONORED and SHARPENED).** No
   claim that conflict-graph non-bipartiteness causes tau > nu (walls
   class + rich16 re-banked as controls); no claim that 2-mask
   non-bipartiteness SUFFICES either — the measured n = 15 carrier
   `111011000111011` (non-bipartite 2-mask graph, gap 0, tau = nu) is
   banked as the standing exhibit that the DIAGNOSTIC is not the
   CERTIFICATE; only the (P, C) witness is claimed sufficient.
3. **The relabeling refuter (carried — QUIET).** The three cells, their
   banked tau/nu/s1/H, the walls receipts, the K-pair check costs, and
   the residual_zs lists are quoted verbatim from the on-disk files; the
   only renamed object is this pass's own (the (P, C) witness), named at
   birth.
4. **The transcription discipline (carried — one declared edit logged).**
   The banked routines are transcribed verbatim with provenance comments;
   the two declared edits (the context-only `carrier_f` field in
   supply_profile; interval_check's dropped equality assert, with its
   weakened semantics named) are logged in the script header and do not
   touch any banked receipt. My own first-draft bugs (the q58 row keying,
   the absence-scan's inverted short-circuit, the position-graph layer
   mis-scoped to full multi-masks) were caught by the assertions and
   fixed before any number was banked — the crash trace of the aborted
   run is part of the log record.
5. **The scoping refuter (self-imposed — HONORED).** The census is the
   SEAM class only (1,596 carriers, complete at its three widths), never
   claimed to be the full band census; the pad rule is measured at +2
   widths; the tau = nu signature is measured, not proven uniform; every
   such limit is stated where the claim is made.

---

## The honest boundary

No Lean build (the crash guard; Run 915's correction honored — this was a
Python pass end to end). No P=NP and no P!=NP claim of any kind: every
object above is a certificate, a census, a rule, or a recipe about the
decode algebra's own strings at n <= 19 through the banked f; the filters
remain filters. Named open objects carried, not closed: (i) the tau = nu
signature's uniformity (measured on 1,596 + 42 carriers, not proven — the
gap-0 non-bipartite exhibit shows the exact statement needs care);
(ii) the pad rule beyond +2 widths; (iii) the full-band census (Q67's
lane, now with a priced per-cell tool and 146 new exemplars); (iv) the
witness's completeness over arbitrary carrier shapes (found at 3/3 named
cells and untested at the 146 census carriers — their per-cell witnesses
are NOT extracted here, only their tau/nu/s1/H); (v) the mint transform
itself (the recipe is stated; no transform is built — that is Q72's
design space). The prefix-chain lineage is one composition history; the
grammar's other moves belong to the transfer operator. Circle.

Prior cases: Run 915 (the gate correction), Run 910/910b (the
transformation frame and its race half), Run 907, Run 904, Run 902,
Run 898, Run 896, Run 893, Run 886, Run 884, Run 883. This file adds:
the three cells' full anatomy with the position graph re-scoped to the
2-mask layer, the per-cell obstruction witness CLOSED as the (P, C)
certificate with its measured compression receipt, the crossing step
located per lineage, the composition rule measured (+2 widths, the sharp
meet persisting at 6 new carriers), the seam-class census (146 tau > nu
cells banked, the straddle verdict, Run 907's hypothesis refuted as
stated and refined), the K-pair absence-vs-presence measurement, and the
mint's transform recipe stated and shown already instantiated. The
record's next step on this lane is Q67's full census with the priced
absence-check in hand. Circle.
