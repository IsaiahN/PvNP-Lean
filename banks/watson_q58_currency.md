# Q58 — THE CURRENCY QUESTION: IS THE WALL CURRENCY-ROBUST, OR A SHADOW OF
# THE INSTRUMENTS COORDINATE CHOICE?

Written 2026-12-08. Subagent pass, Python over the held data + the banked
instruments verbatim, executing the vantage stack's first-fired question (the
stack's Q53 entry, renumbered Q58 per Run 889's arbitration — the only
question that could MOVE the wall). This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO LEAN BUILD. NO
P=NP OR P!=NP CLAIM — the probe is about the INSTRUMENTS GEOMETRY; the
filters remain filters.

Bank list: `scripts/q58_currency.py` -> `q58_currency_out.json` +
`q58_currency_registration.json` (Phase 0, frozen first), log
`Temp\opencode\q58_currency_py.log`; `scripts/q58_currency_followup.py` ->
`q58_currency_followup_out.json`, log
`Temp\opencode\q58_currency_followup_py.log`; and this file. Consumed
VERBATIM: the banked instrument's own `f_n`/`ftab_for`/`min_hit`/
`brute_cube_search`/`contrastive`/`lift` (`scripts/wf_v3_attempt.py`,
imported, not reimplemented); the exact search routines transcribed VERBATIM
from the banked scripts (the subset DP + `minimal_masks` + the pruned DFS
from `scripts/q35_n17_probe.py`; the per-carrier profile from
`scripts/q47_codesign.py` with ONE declared edit — the banked NO-side
receipts gated behind a flag, ON at every anchor); the on-disk carrier data
`wf_attempt3_out.json` (the walls carrier + the landed gamma),
`q34_supply_out.json`, `q35_curve_out.json` (the complete census profiles —
the curve's exact data).

---

## The header

```
DECIDES:     whether the wall's covering arithmetic survives re-keying into
             the QUERY CURRENCY (the partial-assignment carrier: the
             difference structures as sets of PARTIAL ASSIGNMENTS, not
             input positions), per window and per keying, with the mandatory
             sub-audit (the constructive-planting classification per
             currency).  MEASURED + PROVEN, three-part: (1) THE DECLARED
             KEYING: the meet is PROVEN IMPOSSIBLE at every carrier of every
             probed window in BOTH currencies and BOTH supply forms — the
             position route (nu <= maxUB(n) < 2s+1) and the query route
             (tau_cover <= tau_full <= n-1 < 2s+1) are independent corollaries
             of the SAME cause, the contrastive cap maxI(n) <= n-2 —
             CURRENCY-ROBUST (branch 1).  (2) THE SHARP KEYING AT THE WALLS
             CLASS: the deficit-1 residual is PROVEN in BOTH currencies by
             INDEPENDENT routes (the packing cap nu = 9; the transversal cap
             tau_cover <= tau_full = 9 < 10 for EVERY cover of ANY shape —
             packings and non-packings alike) — CURRENCY-ROBUST.
             (3) THE SHARP KEYING AT THE WINDOW LEVEL: THE RE-LOCATION
             BRANCH FIRES — the query currency's native transversal-form
             supply (tau_full, ATTAINED by the full-minimal-mask cover)
             EXCEEDS the packing supply: 3 fresh tau>nu cells found
             (1 at n=16: tau 9 / nu 8; 2 at n=17: tau 10 / nu 9), and at the
             two n=17 carriers the EXACT sharp meet (tau_cover = 10 = s+2,
             deficit 0) is certified at carriers whose PACKING supply fails
             the same demand by 1.  The re-located certificate (the
             transversal-form cover, k = 19/18 points) is valid against BOTH
             certifier classes (decision trees AND circuits — the banked
             wit >= tau_cover arithmetic, Q34 Phase 3), so the re-location is
             at the FORM level (packing -> transversal) surfaced by the
             currency probe, not a currency-only effect.  THE BUDGET'S
             RE-KEYED DERIVATION: the prompt's guess "a size-s circuit
             induces at most 2s+1 query-sets" is REFUTED by derivation and by
             a computed exhibit (parity_m has exactly 2^m minimal
             certificates from a constructive 5(m-1)-gate fan-in-2 circuit;
             2^m > 2*5(m-1)+1 already at m = 6; verified exhaustively at
             m = 4..10); the honest budget is TWO-COORDINATE (width <= 2s
             declared / <= s+1 sharp per query-set; verdict-space <= 2^depth).
             THE SUB-AUDIT: the barrier-legality TRANSFERS at the packing
             cells (the k + k^2 + (k+1) cost class and the per-point verdict
             locality survive; no truth-table reads; no circuit
             enumeration); at the NEW tau-form cells the check is SCAN-shaped
             (a forall over width-<=B partial assignments — still no
             truth-table reads, no circuit enumeration, per-point label
             locality preserved, but NOT planting-shaped) — scoped
             accordingly; and the CERTIFIER-CLASS boundary does NOT transfer
             (the depth<=B tree class is a strict relaxation of the size-s
             circuit class, lossy BOTH ways, exhibited: the walls carrier's
             9-query/13-gate transversal tree is a budgeted query-certifier
             correct on the certified cover at BOTH keyings, while the
             exact-match tree (16 queries, 21 gates) is budgeted at declared
             whenever n <= 2s) — the query currency prices the MEET, not the
             NO side.
HOURS:       this pass ~3 (the re-keying design + the instrument + the
             probes + the follow-up verification, ~6 min compute; read +
             arithmetic + bank; no builds).
PRIOR CASE:  Run 883 / Q35 (the supply curve, the contrastive cap
             maxI <= n-2, the crossing verdict, the exact per-carrier
             profiles); Run 875b / Q28 (the forcedness + discharge theorems,
             the budget line's measure-relativity: wit <= 2*size declared /
             <= size+1 sharp); Run 877 / Q34 (the gate-keyed supply test:
             tau = 9 exact, min gate-certifier 13, the wit >= tau lemma
             class-free); Run 884 (the GATE keying declared — a SIZE ruling,
             not a currency ruling; this pass is the currency ruling's
             probe); Run 874b (the BARRIER-LEGAL constructive-planting
             classification being re-audited); Q47 (the walls class-wide
             ceiling); the N17 probe (the pad lift).
ANALOGUE:    the query-complexity frame itself — certificate complexity,
             decision-tree depth, the certificate-width arithmetic (the
             field's native frame for exactly these objects; the re-keying
             is not exotic, the literature exists to check it against);
             LP-duality's shape (nu <= tau, the packing vs the transversal).
LIMIT:       toy scale (n <= 17; every carrier an accepted string of the
             decode algebra through the banked f); the query-currency
             certifier class is the depth-bounded TREE class — a strict
             relaxation of the size-s circuit class (the lossiness named,
             the probe's scoping); the fresh tau/nu census is a STRATIFIED
             SAMPLE (top-|I| tier + top-UB tier + seeded random + the named
             carriers: 114 fresh profiles), NOT exhaustive at n >= 15 — the
             no-new-cells claims are scoped to the 202 measured profiles
             (88 banked + 114 fresh), while the declared/sharp walls
             verdicts rest on PROVEN caps, not on the sample; the sharp
             s+2 arithmetic stays a DATUM (the declared 2s+1 stands as the
             test's basis, the restart rule); the tau-cells' certificate
             form (a compact verifier for tau_cover >= B+1) is the named
             open object; no P=NP or P!=NP claim anywhere.
```

---

## §0 THE ANCHORS (every banked receipt reproduced before any new number)

- `min_hit` (the banked instrument, verbatim) = **9** at the walls carrier;
  `brute_best = None`, `brute_cubes = 39,203` — byte-identical to the Q34
  receipts.
- The walls hypergraph re-derived from the carrier's OWN strings:
  **31,927 realized / 11 minimal / tau 9 / nu 9 (s1 = 6, H = 3)** — Q34's
  receipts verbatim.
- The pad lift at 17: **63,024 realized / 11 minimal / tau 9 / nu 9** — the
  N17 probe's receipts verbatim.
- The banked curve profiles: **88/88 carry tau = nu** (the Q35 exact
  profiles, consumed verbatim).

## §1 THE RE-KEYING DESIGN (the exact query-currency definitions)

**The carrier object.** A partial assignment ρ ∈ {0,1,*}^n; ρ ⊨ v ("ρ
covers v") iff v agrees with ρ on dom(ρ); ρ, σ are INCOMPATIBLE iff they fix
a common position with different values.

**The certifier class (derived, not assumed).** A certifier is a DECISION
TREE; its verdict-space is its leaf set (each leaf a partial assignment;
distinct leaves are pairwise incompatible — the leaves partition the cube).
The budget is derived from the banked size arithmetic: a fan-in-2 circuit C
of size s induces a decision tree of depth ≤ wit(C) ≤ 2s (declared, Run
875b's keying) / ≤ s+1 (sharp, Q34's banked datum) — query the essential
variables. So the tree class of depth ≤ B (B = 2s declared / s+1 sharp)
CONTAINS every size-s circuit's simulation — the query-currency certifier
class, and a strict relaxation of the circuit class (§4's exhibits).

**The difference structures (from the SAME on-disk carriers — the frozen
refuter).** For a realized difference mask M (from the carrier's own
hypergraph {v ^ z : f(v) = 0, v ≠ z}, string-position indexing):

- **The y-side structure** (the packing side): Φ(z, M) := {σ : dom(σ) ∩ M ≠
  ∅, σ = 1−z on dom ∩ M, σ = z on dom \ M} — exactly the partial assignments
  consistent with the reject y and inconsistent with the carrier z; a
  function of (z, M) alone. Its minimal members are the singletons
  {p ↦ 1−z(p)}, p ∈ M.
- **The z-side structure** (the certificate side): Z(z, M) := {ρ : ρ = z on
  dom(ρ), dom ∩ M ≠ ∅} — the partial assignments consistent with z that
  rule out y. Its minimal members are the singletons {p ↦ z(p)}, p ∈ M.

**The disjointness predicate, re-keyed EXACTLY (THE ISOMORPHISM LEMMA).**
Φ(z, M_i) ∩ Φ(z, M_j) ≠ ∅ **⟺** M_i ∩ M_j ≠ ∅. (⇐: the common-position
singleton {p ↦ 1−z(p)} lies in both. ⇒: a σ in both would fix p_i ∈ M_i at
1−z while agreeing with z on dom \ (M_i ∪ M_j) — if the masks are disjoint,
σ ⊨ z, contradicting dom ∩ M_i ≠ ∅ with σ = 1−z there.) **Verified
computationally**: the width-8 census carrier (7 minimal structures, all 21
pairs, all 3⁸ = 6,561 partial assignments scanned pairwise) and the width-10
census carrier (8 structures, 28 pairs, 3¹⁰ = 59,049 per pair) — 0
violations. **CONSEQUENCE: the supply is currency-invariant** — the
assignment-currency packing number (max # of pairwise-Φ-disjoint
structures) equals the banked ν. Independently confirmed at n = 8: the
PA-incidence conflict graph (built by scanning all 3⁸ partial assignments
for structure membership) has max independent set 7 = the banked ν (the DP
and the pruned DFS both say 7).

**The z-side is a WIDTH-counted side, not a count side**: Z(z, M_i) ∩
Z(z, M_j) ≠ ∅ ALWAYS (any ρ = z on a domain meeting both masks lies in
both) — verified computationally. So the z-side's budget unit is the
certificate's WIDTH, and the z-side supply object is the transversal number.

## §2 THE BUDGET'S RE-KEYED DERIVATION (the prompt's guess REFUTED)

**The width coordinate (the direct image of the banked arithmetic).** Every
query-set (leaf) of a budgeted certifier has |dom| ≤ B: B = 2s = 16
declared / s+1 = 9 sharp at s = 8. This is Run 875b's wit ≤ 2·size and
Q34's sharp wit ≤ size+1, re-keyed: the read positions ARE the queryable
positions.

**The count coordinate — THE PROMPT'S GUESS IS REFUTED.** "In query
currency a size-s circuit induces at most 2s+1 query-sets?" — NO, under
every natural reading. Derived: the verdict-space of a depth-≤B tree has ≤
2^B leaves (65,536 declared / 512 sharp at s = 8) — exponential, never
2s+1. Exhibited (computed, exhaustive at m = 4..10): **parity_m has exactly
2^m minimal certificates** (every full assignment; any partial assignment
with a free position leaves both parities — verified over all 3^m partial
assignments), from a CONSTRUCTIVE fan-in-2 {AND, OR, NOT} circuit of size
5(m−1) gates (the XOR2 block: 2 NOTs + 3 AND/OR; the XOR chain). At m = 6:
64 > 2·25+1 = 51 — the linear guess refuted at toy scale, and the gap grows
(2^10 = 1024 > 91 at m = 10). The banked size arithmetic bounds the WIDTH
of each query-set, never the count.

**The covering lemma's hypothesis, re-keyed EXACTLY (the central
equivalence).** For a cover (z; y_1..y_k) with masks M_j = diffZ(y_j):

> **No budgeted certifier is correct on the cover ⟺ τ_cover ≥ B+1**,

where τ_cover = min{|S| : S ∩ M_j ≠ ∅ ∀j} — the transversal number of the
cover's own masks. (⇐: if τ_cover ≤ B, the transversal tree — query S,
accept iff v matches z on S — has depth ≤ B, fires on z, and refuses every
y_j. ⇒: a correct tree's z-leaf ℓ_z must be consistent with z and
incompatible with every y_j — else y_j reaches ℓ_z and gets 1 — so
dom(ℓ_z) is a transversal of width ≤ depth ≤ B.) **Validated end-to-end**:
(i) TREE REALIZABILITY — all 513 decision trees of depth ≤ 2 over 8
positions enumerated exhaustively; the union of their z-leaves is EXACTLY
the 37 width-≤2 z-consistent partial assignments; (ii) the equivalence
holds at **381 (cover, B) cells** (every subset-cover of the width-8 census
carrier's 7-structure family × B ∈ {2,3,4}), τ_cover exact (the ascending
subset scan) vs the exhaustive width-≤B certifier-existence scan — 0
disagreements; (iii) the ⇒-direction's analytic core is Q28's two-line
discharge re-keyed (the landed lemma shape).

**The demand and the supply, re-keyed.** The packing route: k
pairwise-query-disjoint structures (⟺ position-disjoint, by the isomorphism
lemma) force τ_cover ≥ k, so the demand re-keys to **k ≥ B+1 — the SAME
NUMERIC FORM as the position currency** (2s+1 declared / s+2 sharp). The
native τ-route: the meet condition is τ_cover ≥ B+1 directly, with the
supply object **τ_full(z)** — the full hypergraph's transversal number —
because **max over covers of τ_cover = τ_full EXACTLY** (any τ_full-set
hits every realized mask hence every chosen mask: τ_cover ≤ τ_full; the
full-minimal-mask cover — z plus one realizing y per minimal mask — attains
τ_cover = τ_full). And the cap transfers: **τ_full ≤ n−1 at every carrier**
(drop one non-contrastive position from [n]: the cap maxI ≤ n−2 guarantees
≥ 2 non-contrastive positions, and no minimal mask is {q} for
non-contrastive q) — asserted per carrier, 0 violations in 202 profiles.

## §3 THE MANDATORY SUB-AUDIT (the constructive-planting classification,
## re-audited per currency)

**The position currency's check** (Run 874b's landed verifier, carried per
Q28 §3): k nonemptiness checks + k² disjointness tests + (k+1) per-point
label evaluations; no truth-table reads; no circuit enumeration; the ∀ paid
once at the lemma layer.

**The query currency's check, packing-form meets**: (i) derive the
structures from the emitted points: O(kn); (ii) disjointness: the
Φ_i ∩ Φ_j test = the common-position test, O(n) per pair, VIA THE
ISOMORPHISM LEMMA (the lemma layer — without it the test is a search over
partial assignments; the lemma is load-bearing for barrier-legality);
(iii) labels: (k+1) point evaluations. **The cost class k + k² + (k+1)
SURVIVES; the per-point verdict locality SURVIVES** (the separation lemmas —
the z-certificate's transversal forcing and the y-leaf forcing — are
per-point derivations: they read the certifier ONLY at the k+1 cover
points); no truth-table reads; no circuit enumeration. **VERDICT: the
barrier-legality TRANSFERS at the packing cells** (BARRIER-LEGAL /
CONSTRUCTIVE-PLANTING in the query currency).

**At the NEW τ-form cells** (§6): the emitted certificate is the cover (k =
19/18 points) + the claim τ_cover ≥ B+1. The label evaluations stay
per-point (k+1 evaluations ✓); but the τ-claim's honest verification is the
exhaustive subset scan (all width-≤B position sets × the k masks — at toy
scale ~24k × 19 ≈ 4.6·10⁵ tests) — **no truth-table reads, no circuit
enumeration, per-point label locality preserved, but NOT planting-shaped
and NOT k+k²-local**. The τ-cells' check is therefore scoped: the NO side
is TRUE there (the domination is airtight), but the certificate's verifier
form is the instrument's scan, not the plantedCheck — **the compact
certificate form for τ_cover ≥ B+1 is the named open object**. (No banked
cell needs it: every previously-banked meet is packing-exhibited.)

**The certifier-CLASS boundary does NOT transfer** — the sub-audit's second
face, and the re-keying's deepest finding. The depth-≤B tree class strictly
relaxes the size-s circuit class (the wit ≤ 2·size arithmetic licenses the
depth bound but loses the COMBINING cost). The relaxation is lossy BOTH
ways, exhibited:

- **The walls carrier's transversal tree** (query the τ-witness positions
  [0,1,3,5,6,8,10,11,13], accept iff v matches z): correct on the CERTIFIED
  cover (fires on z, refuses all 9 landed gammas — S hits every realized
  mask), depth 9 ≤ 9 = B_sharp AND ≤ 16 = B_decl — **a budgeted
  query-certifier correct on the walls cover exists at BOTH keyings** —
  while as a fan-in-2 circuit it costs **13 gates > 8** (Q34's own
  min-gate-certifier receipt: 13 gates, wit 9 — the same object). In the
  query currency the walls carrier is NOT a NO instance at either keying;
  in the position currency (circuits) it is, at declared.
- **The exact-match tree** (query all 16 positions, accept iff v = z):
  depth 16 ≤ B_decl = 16 — **budgeted at declared whenever n ≤ 2s** — while
  its circuit costs 21 gates > 8. At the toy regime (n = 15, 16 ≤ 2s) the
  declared query-class NO side is FALSE at every carrier for this reason.

So the query currency is a valid instrument for the MEET (the supply-demand
arithmetic), not for the NO side (the certifier-class facts): the NO-side
statements (min-gate receipts, the walls carrier's circuit-class status)
remain position-currency-only.

## §4 THE PROBE PER WINDOW (the walls window + two more curve windows; s = 8;
## both columns quoted, both currencies)

The fresh census (stratified: top-|I| tier, top-UB tier, seeded random,
named carriers — 114 fresh profiles through the banked `supply_profile`
verbatim; the contrastive bound and the structural certificate asserted per
profile, 0 violations; the τ-cap τ ≤ n−1 asserted per profile, 0
violations):

| n | accepted | maxI | maxUB | profiles | τ=ν | τ range | ν max |
|---|---|---|---|---|---|---|---|
| 15 | 16,554 | 11 | 13 | 38 | 38/38 | [2, 12] | 12 |
| 16 | 33,609 | 13 | 14 | 42 | 41/42 | [2, 14] | 14 |
| 17 | 68,048 | 13 | 15 | 34 | 32/34 | [2, 14] | 14 |

**THE τ=ν LAW IS NOT UNIVERSAL**: 199/202 measured profiles carry τ = ν;
**3 violations, all τ > ν by 1** — the first measured König-failures of the
difference-structure hypergraphs (the multi-mask conflict graph
non-bipartite). They are the re-location cells (§5).

### Window (16, 8) — THE WALLS WINDOW

| column | query currency | position currency (banked) | agree |
|---|---|---|---|
| **DECLARED** | demand τ_cover ≥ 17 (⟺ k ≥ 17); PROVEN caps: τ ≤ 15, ν ≤ 14 → **MEET PROVEN IMPOSSIBLE at every carrier** | BLOCKED (PROVEN: maxUB 14 < 17) | **YES** |
| **SHARP, walls class** | τ_full = 9 < 10 → τ_cover ≤ 9 for EVERY cover of ANY shape → **MEET PROVEN IMPOSSIBLE, deficit 1** | BLOCKED (deficit 1, class-wide per Q47) | **YES** |
| **SHARP, window** | the ceiling carrier `1101001111100010`: ν = 14, τ = 14 ≥ 10 → **MEET** (packing-exhibited) | CROSS sharp (d_sharp = −4) | **YES** |

Hypothesis-side scoping at declared: the NO side is FALSE over the query
class at every carrier (the exact-match tree, 16 ≤ 16, and the transversal
tree, τ_full ≤ 15 ≤ 16, are both budgeted).

### Window (15, 8)

| column | query currency | position currency (banked) | agree |
|---|---|---|---|
| **DECLARED** | caps τ ≤ 14, ν ≤ 13 < 17 → **MEET PROVEN IMPOSSIBLE at every carrier** | BLOCKED (PROVEN: maxUB 13 < 17) | **YES** |
| **SHARP, window** | 7/38 profiles meet (ν ≥ 10 or τ ≥ 10); the best: `110100111010010` ν = 12, τ = 12 → **MEET** (the banked k(15) carrier; TS1's ν = 10 exact meet reproduced) | CROSS sharp (met away from the walls class) | **YES** |
| **SHARP, lean classes** | τ = 8 < 10 → blocked (deficit 2) | the lean classes' min-hit 8 (banked) | **YES** |

(the walls class has no n=15 row — it lives at n=16/17.)

### Window (17, 8)

| column | query currency | position currency (banked) | agree |
|---|---|---|---|
| **DECLARED** | caps τ ≤ 16, ν ≤ 15 < 17 → **MEET PROVEN IMPOSSIBLE at every carrier** | BLOCKED (PROVEN: maxUB 15 < 17) | **YES** |
| **SHARP, walls lift** | τ_full = 9 < 10 → **MEET PROVEN IMPOSSIBLE, deficit 1** (every cover of any shape) | BLOCKED (deficit 1, lift-confirmed) | **YES** |
| **SHARP, window** | the ceiling carriers ν = 14, τ = 14 ≥ 10 → **MEET** | CROSS sharp (d_sharp = −4) | **YES** |
| **SHARP, NEW** | **2 τ-form MEET cells at packing-blocked carriers** (§5) | not in the banked crossing cells (ν = 9 < 10 there) | **RE-LOCATION** |

## §5 THE RE-LOCATION CELLS (the branch-2 lane; verified in the follow-up
## instrument)

The three fresh τ>ν cells (the stratified census):

| carrier | n | τ_full | ν | s1 | H | minimal masks |
|---|---|---|---|---|---|---|
| `1111110100000000` | 16 | 9 | 8 | 4 | 4 | — |
| `11110101000000101` | 17 | **10** | 9 | 4 | 5 | 19 |
| `11111101010000100` | 17 | **10** | 9 | 6 | 3 | 18 |

At the two n=17 carriers, **THE EXACT SHARP MEET**:

- The full-minimal-mask cover (z + one realizing y per minimal mask; k = 19
  / 18 points): every y verified a reject (f = 0, ≠ z) through the banked
  ftab; every chosen mask = its minimal mask; **τ_cover = 10 EXACT** (the
  ascending subset scan) = τ_full.
- **The sharp demand s+2 = 10: the τ-form MEETS (deficit 0)** while the
  PACKING form at the SAME carrier FAILS (ν = 9 < 10, deficit 1). The
  declared form is blocked (τ_cover = 10 ≪ 17).
- **The certificate is valid against the CIRCUIT class too**: a correct
  size-8 circuit's wit set hits every chosen diffZ (the banked lemma,
  Q34 Phase 3, class-free), so wit ≥ τ_cover = 10 > s+1 = 9 ≥ wit
  (the sharp datum) — contradiction. The re-located certificate kills all
  size-8 circuits on that cover, by the position currency's OWN banked
  arithmetic.
- The n=16 τ-rich cell: τ = 9 > ν = 8 (the packing understates the
  transversal supply by 1) but 9 < 10 — no meet; the τ>ν phenomenon is
  real at n=16, the meet is not.

**WHAT RE-LOCATED, PRECISELY.** Not the currency of the certificate — the
SUPPLY OBJECT. The record's crossing table priced the supply as the
PACKING (ν, the antichecker's certificate shape: k pairwise-disjoint
structures). The query currency's native demand form (the z-certificate is
a partial assignment; its width is the budget) prices the supply as the
TRANSVERSAL (τ_full, attained by the full-minimal cover — a cover whose
structures need NOT be pairwise disjoint; the disjointness was the packing
route's device, and the isomorphism lemma shows it prices the same
predicate — but the τ-route never needs it). At 3 measured carriers
τ_full > ν, and at 2 of them the sharp demand is met exactly where the
packing form is 1 short. The re-located certificate is currency-agnostic
(valid against trees AND circuits), so this is a FORM re-location surfaced
by the currency probe: **the position-currency wall's sharp-column supply
statement was incomplete — the packing curve k(n) understates the
transversal supply at τ>ν carriers.** No banked receipt is contradicted:
the packing numbers, the walls-class residual, and the declared block all
stand; the sharp-crossing claim ("CROSS sharp at 15/16/17") is EXTENDED to
new cells, not overturned.

## §6 THE CORPUS OBSERVATION (from the banked data; the corpus windows in
## the query currency)

| cell | banked τ (profiles) | B_decl vs n | B_sharp vs n | exact-match tree budgeted | query-currency wall |
|---|---|---|---|---|---|
| (10, s_top=12) | {5, 6, 7} | 24 ≥ 10 | 13 ≥ 10 | BOTH keyings | **NONE** — NO side false at every carrier |
| (12, s_top=27) | {10} | 54 ≥ 12 | 28 ≥ 12 | BOTH keyings | **NONE** |
| (14, s_top=32) | {10, 12} | 64 ≥ 14 | 33 ≥ 14 | BOTH keyings | **NONE** |

At every corpus killing window, n ≤ s_top+1 ≤ B at BOTH keyings: the
exact-match tree is a budgeted query-certifier, so the query-currency NO
side is false at every carrier — **the corpus windows' walls (the banked
proven declared deficits 17/45/53) have NO query-currency existence: they
are circuit-class facts.** The toy regime (n = 15..17 > s+1 = 9) is the
only region where the query currency has a wall at all — and there the
declared column is proven-blocked and the walls-class sharp residual
survives (§4).

## §7 THE VERDICT

**A measured SPLIT — both branches fire, on different columns; each clause
banked.**

1. **THE DECLARED KEYING: CURRENCY-ROBUST (branch 1, clean).** The meet is
   PROVEN IMPOSSIBLE at every carrier of every probed window in BOTH
   currencies and BOTH supply forms: the position route (ν ≤ maxUB(n) <
   2s+1: 13/14/15 at n = 15/16/17) and the query route (τ_cover ≤ τ_full ≤
   n−1 < 2s+1) are INDEPENDENT corollaries of the SAME cause — the
   contrastive cap maxI(n) ≤ n−2. The declared wall is not a shadow of the
   coordinate choice: re-key the instruments however you like, the cap's
   two faces close the declared meet at every carrier. **This is the first
   currency-robust hardness-gap statement, at the test's own basis (the
   declared 2s+1, Run 884's keying).**

2. **THE SHARP KEYING AT THE WALLS CLASS: CURRENCY-ROBUST.** The deficit-1
   residual is PROVEN in BOTH currencies by INDEPENDENT routes: the
   position currency's packing cap (ν = 9, class-wide per Q47, across the
   pad lift) and the query currency's transversal cap (**τ_cover ≤ τ_full
   = 9 < 10 for EVERY cover of ANY shape** — packings and non-packings
   alike; the follow-up instrument's receipt). The query route is STRONGER:
   it closes all cover shapes, not just packings. The walls class's
   carrier, not the window, is where the stack's certified instance lives —
   now proven in both currencies.

3. **THE SHARP KEYING AT THE WINDOW LEVEL: THE RE-LOCATION BRANCH FIRES**
   (branch 2) — at the FORM level (packing → transversal), surfaced by the
   currency probe. The query currency's native τ-supply EXCEEDS the packing
   supply at 3 measured carriers, and at the two n=17 carriers the EXACT
   sharp meet (deficit 0) is certified at packing-blocked carriers. The
   re-located certificate is valid against both certifier classes; what
   the probe exposed is that the packing form was the NARROWER supply
   object, and the query currency — the frame where the certificate IS a
   partial assignment — is where the transversal form is native. The
   real-scale program's supply line should carry BOTH objects: ν (the
   planting-shaped certificate) and τ_full (the richer supply, whose
   compact certificate form is the named open object).

4. **THE BUDGET'S RE-KEYED FORM (the derivation the prompt demanded):** the
   guess "a size-s circuit induces at most 2s+1 query-sets" is REFUTED —
   the honest budget is two-coordinate (width ≤ 2s declared / ≤ s+1 sharp
   per query-set; verdict-space ≤ 2^depth), the width coordinate is the
   banked arithmetic's direct image, and the count coordinate is
   exponential (the parity exhibit). The demand re-keys to budget+1 — the
   SAME numeric form as the position currency — via the packing route, and
   to τ_cover ≥ budget+1 EXACTLY via the transversal route (the central
   equivalence, validated at 381 cells + 513 trees).

**One sentence:** *the supply is currency-invariant (the isomorphism
lemma), the demand re-keys to budget+1 (the same numbers), the declared
meet is proven impossible at every carrier in both currencies by two
independent routes tracing to the contrastive cap, the walls-class sharp
residual survives both currencies by two independent proofs — and the only
thing that moved is the SHARP column's supply OBJECT: the query currency's
native transversal form opens two exact sharp-meet cells the packing form
closes, a form re-location valid against circuits too, at cells the
packing instrument had scored blocked.*

---

## The refuters (pre-registered / honored)

1. **The frozen refuter (carried verbatim — HONORED).** "The re-keyed
   structures must be derived from the SAME CARRIERS' on-disk data under
   the query currency's own definitions; a re-keying that changes the
   carriers' data to make the meet possible is NOT a re-keying — it is a
   different instance." Honored: every structure is derived from the
   on-disk carriers (wf_attempt3_out.json's walls carrier + gamma;
   q35_curve_out.json's profiles; the fresh census carriers are the SAME
   corpus's accepted strings through the SAME banked ftab — no new
   instance is constructed and no carrier's data is altered). The probe
   changes only the currency of the arithmetic. The re-location cells were
   FOUND by the probe, not manufactured by it — they are ordinary accepted
   strings of the decode algebra.
2. **The relabeling refuter (Q34's, carried — HONORED).** The re-keying is
   derived, not relabeled: the isomorphism lemma (verified at 3⁸ and 3¹⁰
   exhaustive scans), the budget's two-coordinate derivation, the central
   equivalence (validated at 381 cells + 513 enumerated trees), and the
   τ-attainment construction (the full-minimal cover, every y verified a
   reject through the banked ftab).
3. **The guess refuter (the prompt's own parenthetical — FIRED, as
   designed).** "In query currency a size-s circuit induces at most 2s+1
   query-sets?" — REFUTED by derivation (the count coordinate is 2^depth)
   and by the computed exhibit (parity_m: 2^m minimal certificates from
   5(m−1) gates; refuted from m = 6; exhaustive at m = 4..10). The banked
   size arithmetic bounds the WIDTH of each query-set, never the count.
4. **The τ-exactness refuter — QUIET.** τ is exact by the ascending subset
   scan; ν is doubly computed (the subset DP + the independent pruned DFS,
   verbatim); the structural certificate ν = s1 + H asserted per profile
   (0 violations in 202); the contrastive bound asserted per profile (0
   violations); the τ-cap τ ≤ n−1 asserted per profile (0 violations). The
   3 τ>ν cells are exact on both numbers (the DP/DFS pair and the scan).
5. **The sampling refuter — NAMED.** The fresh census is stratified (top-|I|
   tier, top-UB tier, seeded random, named carriers), NOT exhaustive at
   n ≥ 15. The no-new-τ>ν-cells claims are scoped to the 202 measured
   profiles. The verdicts that MATTER (the declared block, the walls-class
   residuals) rest on PROVEN caps (τ ≤ n−1 from maxI ≤ n−2; τ_cover ≤
   τ_full), not on the sample.
6. **The transcription refuter (the carried norm) — QUIET.** The
   string-position convention (the banked q35 convention) used throughout;
   the walls masks, the lift masks, and the landed gamma's masks all
   reproduce the banked profiles; Q34's bit-indexed tau_witness converted
   (the follow-up uses the q35-convention witness [0,1,3,5,6,8,10,11,13]).
   No banked receipt depended on a convention slip.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters. This pass
does not construct any real-scale packed cover, does not discharge
REMAINING_TARGET_WORK §5.1's obstacle, and does not re-key the frozen
stack — the declared 2s+1 demand ran AS DECLARED and stands as the test's
basis (the restart rule); the sharp s+2 arithmetic stays a datum. The
query-currency certifier class is the depth-bounded tree class — a strict
relaxation of the size-s circuit class; the probe's NO-side verdicts are
scoped to that class and do NOT adjudicate the circuit class (the
certifier-class boundary is not currency-robust — the exhibits in §3); the
query currency prices the MEET, not the NO side. The τ-cells' certificate
verifier is the instrument's scan, not a planting-shaped check — the
compact certificate form for τ_cover ≥ B+1 is the named open object. The
fresh census is a stratified sample; the exhaustive claims are the PROVEN
caps. The reason no carrier is all-contrastive remains MEASURED, not
proven (Run 883's named open sub-question — inherited untouched). Prior
cases: Run 883 (Q35, the curve + the cap), Run 875b (Q28, the forcedness +
discharge + the budget line), Run 877 (Q34, the gate-keyed supply test +
the wit ≥ τ lemma), Run 884 (the GATE keying declared — a size ruling),
Run 874b (the classification re-audited here), Q47 (the class-wide
ceiling), the N17 probe (the lift). This file adds the currency verdict,
the isomorphism lemma, the central equivalence, the refuted linear-guess
budget, the re-location cells, and the certifier-class scoping.
TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).
Circle.

Run artifacts: `scripts/q58_currency.py` (the instrument: the banked chain
imported verbatim + the partial-assignment layer + the census),
`q58_currency_out.json` (the design, the anchors, the lemma receipts, the
budget rows, the probe tables, the verdict rows),
`q58_currency_registration.json` (Phase 0, frozen first),
`Temp\opencode\q58_currency_py.log` (the full log);
`scripts/q58_currency_followup.py` -> `q58_currency_followup_out.json` +
`Temp\opencode\q58_currency_followup_py.log` (the equivalence validation +
the re-location cells' certificates). NO LEAN BUILD.
