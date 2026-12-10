# Q47 — THE CO-DESIGN SUPPLY LEVER (the queue updates NEW item: is the walls
# number partly a design choice?)

```
DECIDES:      whether the tied-minimum-tree arrangements of the merge
              classes yield DIFFERENT supply ceilings — if the (0,0)
              killing class's tied trees supply m > 9, the walls deficit
              is PARTIALLY CHOOSABLE by co-design (outcome (a), the lever
              live); if every tied arrangement of the class supplies
              exactly m = 9, the ceiling is CLASS-WIDE and the lever is
              DEAD for the walls number (outcome (b)).  MEASURED over all
              6 tie sets / 18 fitting arrangements (the banked machinery's
              own co-design space): AT THE WALLS CLASS, (b) EXACTLY — the
              three tied trees carry three MATERIALLY DIFFERENT
              hypergraphs (11 / 15 / 12 minimal masks; different
              singleton sets; different multi-mask conflict structures)
              yet ALL THREE supply m = 9 = tau = 9 (spread 0); the
              certificate nu = s1 + H pins the ceiling at (6, 3) = (the
              contrastive count, the harvest cap) at every arrangement of
              the class.  THE WALLS NUMBER IS HARDENED CLASS-WIDE: the
              deficit d = 8 (declared) / 1 (sharp) SURVIVES EVERY
              ARRANGEMENT of its own class — it is STRUCTURAL, not
              choosable.  Named alongside (banked as data, not as a
              rescue): the ceiling IS arrangement-relative at three of the
              six tie sets (spread exactly 1: 10 vs 9; 13 vs 12; 13 vs
              12) — the co-design lever's mechanism is REAL — but the
              declared E2 walk (the C3b lex-min pick FIRST) has ZERO
              supply gain at 6/6 tie sets (the pick is already
              supply-maximal everywhere measured), and the spread never
              touches the walls number.  Also banked: the lean (1,1)
              classes supply m = 8 = tau = 8 at EVERY arrangement with
              min-hit 8 (a <= 8-literal certifier EXISTS) — the NO side
              is FALSE arrangement-class-wide there (R-E1's negative half
              confirmed at the supply level); and nu = tau at ALL 18
              measured arrangements (the König pairing holds
              arrangement-wide at the toy).
HOURS:        this pass ~2 (the instrument + the exact searches, 26.5 s
              compute per bank run; read + arithmetic + bank; no builds).
PRIOR CASE:   Run 877 / Q34 (the supply ceiling m = 9 STRUCTURAL at the
              (0,0) carrier: 11 minimal masks = 6 singletons + 5
              two-sets, the two-set conflict structure caps the harvest
              at 3, nu = 6+3 = 9, tau = 9 PINNED); Run 875 / Q25 (the
              bonus datum: mu_C is ARRANGEMENT-SENSITIVE within every
              merge tie class, the spread up to 0.505; the co-design
              lever priced as A REAL LEVER in E2); Run 873bs (the design
              receipt: EVERY merge class carries 2-4 tied minimum-length
              trees, min_unique = False at all 9, the C3b pick = the
              lex-min of every tie set); Attempt 3 (the 340; the
              co-design clause, merge-branch only); Run 872e (the N4
              feed-forward: in-window instance engineering FREE, the
              hardness floor by the mass lemma).
ANALOGUE:     Q25 Part III — there the arrangement moved the
              certificate-lane rank 2 -> 5 (mu_C_cert 10.000 -> 12.565):
              arrangement-sensitivity CONFIRMED at the measure lane.
              Here the arrangement moves the hypergraph's SHAPE (11 vs 15
              vs 12 minimal masks at the walls class) but NOT its supply
              ceiling (m = 9 at every arrangement): the two levers are
              DIFFERENT — the co-design moves what the certificate
              LOOKS like, not what its hypergraph SUPPLIES.  Also the
              antichecker lineage (the packing IS the certificate's
              supply side) and the König duality shadow (nu = tau at
              every arrangement measured).
LIMIT:        toy scale (n = 15/16; 6 tie sets deduped from the 9 merge
              classes per the receipt's own (multiset, target) rule; 18
              arrangements = the FULL declared co-design space, encoding
              <= 16 — arrangements outside the grammar bound unpriced,
              R-G3's bound standing); the demand side is the toy's
              declared 2s+1 = 17 and the banked sharp s+2 = 10 (no stack
              re-keying); the searches are exact and completed (no
              budget exhaustion); NO P=NP OR P!=NP CLAIM anywhere — the
              supply lever is about the TOY's arrangements; the filters
              remain filters.
```

Written 2026-12-08. Subagent pass, Python only, executing Q47 as posed. This
file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session
stamps). NO LEAN BUILD. NO P=NP OR P!=NP CLAIM.

Bank list: `scripts/q47_codesign.py` -> `scripts/q47_codesign_out.json` +
`scripts/q47_codesign_py.log` (26.5 s compute), and this file. Consumed
VERBATIM: the banked instrument's own
`gen_trees`/`wired_target`/`lift`/`ftab_for`/`contrastive`/`min_hit`/
`brute_cube_search` (`scripts/wf_v3_attempt.py`, imported, not
reimplemented), the design receipt's arrangement census
(`scripts/wf_v3_design_out.json`), the banked pack receipts
(`wf_attempt3_out.json`), and Q34's banked hypergraph receipt
(`watson_q34_supply.md`).

---

## The header's summary verdict

**THE WALLS NUMBER IS NOT PARTLY A DESIGN CHOICE.** At the (0,0) killing
class — the 85-cell class whose carrier's certificate is packing-keyed and
whose m = 9 is the walls number — all THREE tied minimum trees supply
EXACTLY m = 9, tau = 9, min-hit 9 (spread 0). The outcome is **(b) THE
CEILING CONFIRMED CLASS-WIDE** at the walls number's own class, and the
verdict is the STRONG form of (b): the refuter's demand was met in full —
the hypergraphs were re-derived per arrangement from each arrangement's own
strings, and they DIFFER MATERIALLY (below) — and the ceiling did not move.
The deficit is **structural, not partially choosable**.

---

## §0 THE ANCHORS (every banked receipt reproduced before any new number)

1. **The census and the 9 merge classes** reproduce: 1348 pairs, the C3b
   application, and — from the banked machinery itself — the design
   receipt's `min_ties` lists for **9/9 classes** (the tied
   minimum-length trees, regenerated by `gen_trees` at the declared
   budget, sorted (length, lexicographic), the min-length heads = the
   receipt's lists verbatim).
2. **The co-design space dedupes to 6 tie sets** exactly as the receipt's
   NOTE declares: `1000|w` and `10101000|w` share fitting sets per w (same
   leaf multiset, same wired table) — 9 classes -> 6 distinct (multiset,
   target) tie sets, carrying 2-4 fitting trees each (the receipt's
   "2-4", reproduced: 3, 3, 2, 3, 3, 4).
3. **The banked pack receipts** reproduce verbatim at every arrangement
   where one exists (4 of the 5 carriers sit inside the measured tie
   sets): min_hit 9, brute None/39203 at `1011100111010011`,
   `1101011100010011`, `1101110001010011`, `1101101000010011`; min_hit 9,
   brute None/22819 at the lifted carrier `110111000100110`.
4. **The q34 hypergraph receipt** reproduces exactly at the walls carrier
   `1011100111010011`: 31,927 realized difference sets; 11 minimal masks =
   6 singletons {0,1,5,6,10,13} + 5 two-sets {3,4},{8,9},{8,12},{8,14},
   {11,12}; tau = 9 (witness {0,1,3,5,6,8,10,11,13}); nu = 9 (DP + DFS
   both); min gate-cost certifier 13 gates (wit 9). (One presentation
   slip named: q34's two-set list order is a listing order; this
   instrument's is (popcount, mask)-sorted — the SETS are identical.)

## §1 THE MEASUREMENT'S DEFINITION (exact, per arrangement, before any value)

**The arrangement set.** Per tie set: ALL fitting trees at encoding <= 16
in (length, lexicographic) order — the declared E2 walk's space — the
tied-MINIMUM trees tagged (`is_min_tie`). Each head is lifted by the
corpus's declared zero-pad rule (heads < 15 bits pad to 15) to the FINAL
string z; 18 distinct (head, z) arrangements measured in full.

**Per arrangement (Run 877's methodology, re-derived per arrangement —
never the class's shared data):**

- the hypergraph from THE ARRANGEMENT'S OWN strings: all realized
  difference masks {v ^ z : f(v) = 0, v != z} over the full 2^n cube
  through the banked `ftab_for(n)`;
- the minimal masks under inclusion (ascending scan; subsets precede
  supersets);
- **tau EXACT**: the ascending subset scan for the first transversal of
  the minimal masks (complete — the scan terminates at the first hit);
- **nu EXACT, doubly computed**: the subset DP over all 2^n available-bit
  states restricted to the minimal masks (WLOG), PLUS an independent
  pruned DFS maximality search — agreement asserted per arrangement;
- **THE STRUCTURAL CERTIFICATE** (the refuter's arbiter): an optimal
  packing may be taken to contain EVERY realized singleton (the exchange:
  a multi-mask using a realized singleton position p swaps to {p}, size
  kept), hence **nu = s1 + H**, where s1 = the realized singleton count
  (= |I|, the contrastive count — asserted equal per arrangement) and H =
  the max disjoint harvest of multi-masks inside the singleton complement
  (exact small DFS). Asserted per arrangement: **18/18 certificates
  hold**. Every supply number below is thus tied to the arrangement's own
  conflict structure — a difference cannot be measurement variance.
- the gate-keyed budget instrument (the cube class, Q34's form): min
  gate-cost certifier + the within-budget count; and the banked
  `min_hit`/`brute_cube_search` receipts (the NO side).

**The demand side** (unchanged from the frozen stack): declared
2s+1 = 17 (wit <= 2·size, s = 8); sharp s+2 = 10 (wit <= size+1, Q34's
banked datum). The deficit re-priced PER ARRANGEMENT.

## §2 THE SUPPLY CEILING PER TIED ARRANGEMENT (the full table)

Per tie set (TT = the wired target, one-hot at w; cells = the census
cells in the set's classes):

**TS4 — THE WALLS CLASS, w = (0,0), 85 cells, 3 tied trees at 16 bits:**

| arrangement (head) | z | minimal masks | singletons | multi-mask conflict structure | tau | **nu (m)** | min-hit | deficits (decl/sharp) |
|---|---|---|---|---|---|---|---|---|
| `1011100111010011` (the C3b pick) | 1011100111010011 | **11** = 6+5 | {0,1,5,6,10,13} | 5 two-sets (three share 8, two share 12) | 9 | **9** | 9 | 8 / 1 |
| `1011111100010011` | 1011111100010011 | **15** = 6+7+2 | {0,1,8,9,10,13} | 7 two-sets + 2 three-sets | 9 | **9** | 9 | 8 / 1 |
| `1110010111010011` | 1110010111010011 | **12** = 6+6 | {2,3,5,6,10,13} | 6 two-sets | 9 | **9** | 9 | 8 / 1 |

**THE WALLS CLASS'S CEILING: m = 9 AT EVERY TIED ARRANGEMENT (spread 0).**
The mechanism, at the certificate: s1 = 6 and H = 3 at all three — the
singleton count and the harvest cap are INVARIANT even though the
hypergraphs are not (11 vs 15 vs 12 minimal masks; the singleton SETS
move — {0,1,5,6,10,13} vs {0,1,8,9,10,13} vs {2,3,5,6,10,13}; the
multi-mask conflict structures differ in size, in mask sizes, and in
shape — two of the three even carry size-3 minimal masks). The harvest
stays 3 whatever the conflict structure does. tau = 9 at all three (the
witnesses differ; the number does not).

**TS1 — the lifted class, w = (1,1), 5 cells, 2 tied at 14 + 2 at 16:**

| arrangement | len | minimal masks | singles | harvest | tau | **nu** | min-hit |
|---|---|---|---|---|---|---|---|
| `11011100010011` (C3b pick) | 14 | 11 = 9+2 | 9 positions | H = 1 ({0,1}) | 10 | **10** | 9 |
| `11100110010011` (tied) | 14 | 13 = 6+4+3 | 6 positions | H = 3 | 9 | **9** | 9 |
| `1101000110010011` (fitting, not min) | 16 | 12 = 7+4+1 | 7 | H = 3 | 10 | **10** | 9 |
| `1101101000010011` (fitting, not min) | 16 | 11 = 9+1+1 | 9 | H = 1 | 10 | **10** | 9 |

Tied-minimum ceilings [10, 9] — **spread 1: the ceiling IS
arrangement-relative at this class.** (And the second tied tree
`11100110010011` is a walls-shaped twin: 6 singletons + harvest 3 ->
m = 9 = tau — the (6,3) -> 9 signature of the walls class reproducing
inside another class's tie set.)

**TS2 — w = (1,0), 85 cells, 2 tied at 16:** ceilings **[13, 12]**
(spread 1). Pick `1101110001010011`: 14 = 12+2 minimal, s1 = 12, H = 1,
m = 13 = tau. Other `1110011001010011`: 16 = 9+4+3, s1 = 9, H = 3,
m = 12 = tau.

**TS3 — w = (0,1), 85 cells, 3 tied at 16:** ceilings **[13, 13, 12]**
(spread 1). Pick `1101011100010011`: s1 = 11, H = 2, m = 13 = tau.
`1101110010010011`: s1 = 12, H = 1, m = 13 = tau. `1110011010010011`:
s1 = 10, H = 2, m = 12 = tau.

**TS5 — the lean class A, w = (1,1), 10 cells, 3 tied at 15:** ceilings
**[8, 8, 8]** (spread 0). tau = 8, min-hit 8, brute_best = 8 at ALL
three — **a <= 8-literal certifier EXISTS at every arrangement: the NO
side is FALSE arrangement-class-wide.** The killing is absent, not
short: co-design has nothing to rescue (R-E1's negative half, confirmed
at the supply level).

**TS6 — the lean class B, w = (1,1), 10 cells, 3 tied at 15:** ceilings
**[8, 8, 8]** (spread 0); min-hit 8 at all three — same finding.

**Cross-cutting datum (all 18 arrangements): nu = tau at EVERY measured
arrangement** — the König pairing holds arrangement-wide at the toy; the
supply ceiling and the killing floor coincide everywhere measured.

## §3 THE COMPARISON (the arrangement-relative spread, per the frozen protocol)

| tie set | w | cells | arrangements | tied-minimum ceilings | spread | C3b pick | pick = supply-max? |
|---|---|---|---|---|---|---|---|
| TS1 | (1,1) | 5 | 2 tied (+2 fitting) | [10, 9] | **1** | 10 | YES |
| TS2 | (1,0) | 85 | 2 | [13, 12] | **1** | 13 | YES |
| TS3 | (0,1) | 85 | 3 | [13, 13, 12] | **1** | 13 | YES |
| TS4 | **(0,0)** | 85 | 3 | **[9, 9, 9]** | **0** | **9** | YES |
| TS5 | (1,1) lean | 10 | 3 | [8, 8, 8] | 0 | 8 | YES |
| TS6 | (1,1) lean | 10 | 3 | [8, 8, 8] | 0 | 8 | YES |

- The max m across the tied arrangements of **the walls class = 9, NOT
  > 9** — outcome (a)'s materiality condition FAILS at the walls number's
  own class.
- The ceiling IS arrangement-relative at TS1/TS2/TS3 (spread exactly 1
  each — never more): the lever's MECHANISM is real, banked as data.
- **But the declared co-design walk has ZERO supply gain at 6/6 tie
  sets**: the C3b lex-min pick is already the supply-maximal arrangement
  of every tie set measured. The walk as declared (pick first, first
  hosting selected) can never select a supply-richer tied tree, because
  none exists behind the pick anywhere in the measured space.
- The NO side (min-hit >= 9) holds at EVERY arrangement of every killing
  tie set (TS1-TS4: min-hit 9 across all 11 killing arrangements) — the
  killing is arrangement-robust within its class; and it FAILS at every
  arrangement of the lean tie sets (min-hit 8, arrangement-class-wide).
  Arrangement moves neither the walls class's killing nor its supply.

## §4 THE VERDICT

**(b) AT THE WALLS NUMBER — THE CEILING IS CLASS-WIDE, HARDENED. THE
CO-DESIGN LEVER IS BANKED DEAD FOR THE WALLS NUMBER'S DEFICIT.**

The strongest available form of (b), because the refuter was honored to
the letter: the three tied trees of the walls class carry three
DIFFERENT hypergraphs — different minimal-mask counts (11/15/12),
different singleton sets, different multi-mask conflict structures
(including size-3 minimal masks at two of the three) — and STILL the
same ceiling. The walls number m = 9 is therefore not an artifact of the
C3b arrangement pick: it is a property of the KILLING CLASS. The
certificate localizes it exactly: **(s1, H) = (6, 3) at every
arrangement of the class** — six is what the contrastive count does, and
three is what the class's conflict geometry does to any harvest, whatever
shape it re-arranges into. The co-design can move what the hypergraph
LOOKS like; it cannot move what it SUPPLIES.

The lever is not dead as a MECHANISM (banked honestly): arrangement-
relative spreads of exactly 1 exist at TS1/TS2/TS3, and at TS1's second
tied tree the walls-shaped (6,3) -> 9 signature reappears. But the
lever's GAIN — the only thing the deficit cared about — is zero: the
declared walk's pick is already supply-maximal everywhere measured, the
spread never exceeds 1, and the walls number never moves under any
arrangement of its class.

## §5 WHAT IT MEANS FOR THE DEFICIT

- **The walls deficit d = 8 (declared 17 - 9) / 1 (sharp 10 - 9) is
  STRUCTURAL, not partially choosable.** It survives every tied
  arrangement of its own class; no selection inside the declared
  co-design space (encoding <= 16, same multiset, same wired target)
  designs any part of it away. Q35's curve inherits the deficit as a
  CLASS property: the decomposition 1 (universe floor) + 7 (carrier
  shortfall) stands at every arrangement of the class, and the
  "carrier shortfall" term is now pinned to the class, not to the
  arrangement pick.
- **The deficit varies BY CLASS, never by arrangement within the walls
  class**: declared deficits per tie set (at the supply-max): TS4: 8;
  TS2/TS3: 4; TS1: 7; TS5/TS6: 9. The class-to-class variation is the
  (s1, H) pair moving (12+1 = 13, 11+2 = 13, 9+1 = 10, 6+3 = 9,
  6+2 = 8) — a class-structural quantity, consistent with Run 877's
  mechanism (|I| + the harvest), now measured across the whole merge
  block.
- **The sharp re-pricing datum at the toys**: the sharp demand s+2 = 10
  is MET (deficit 0) by three of the killing tie sets' supply-max
  arrangements (TS1's pick at 10, and TS2/TS3's at 13 >= 10) — the
  sharp-measure gap is class-relative too: closed at TS1-TS3, OPEN
  exactly at the walls class (10 - 9 = 1 at every arrangement). The
  walls class remains the unique sharp-positive killing class.
- **The lean classes' non-killing is arrangement-class-wide** (m = 8 =
  tau = 8, min-hit 8, everywhere): no arrangement of those classes
  emits, consistently with the banked dark classification — the co-
  design lever is dead there in the STRONGEST direction (nothing to
  rescue, not merely nothing gained).

## The refuters (pre-registered / honored)

1. **The frozen refuter (HONORED, and it fired usefully).** "A supply
   difference across tied arrangements must come from the hypergraphs'
   computed conflict structures, not from measurement variance — the
   structures re-derived per arrangement, the arbiter deciding."
   Honored by: per-arrangement re-derivation from each arrangement's own
   strings (never the class's shared data); nu doubly computed (DP +
   DFS) and tau exact per arrangement; the structural certificate
   nu = s1 + H asserted 18/18, tying every ceiling to its arrangement's
   own conflict structure. The measured shape differences at the walls
   class (11 vs 15 vs 12 minimal masks) are therefore REAL, and the
   invariance of m = 9 across them is a STRUCTURAL finding, not a
   measurement artifact.
2. **The relabeling refuter (Q34's, carried).** The demand side was not
   re-keyed: declared 17 and banked sharp 10, both stated, the declared
   demand as the test's basis (the restart rule). Deficits reported
   under BOTH.
3. **The exactness refuter.** Every nu is DP + independent DFS; every
   tau is a complete ascending scan; every certificate is asserted. A
   wrong search cannot move a number.
4. **The NO-side refuter.** min-hit and the gate-keyed cube instrument
   were run per arrangement: min-hit 9 at all 11 killing arrangements
   (the NO side holds — the deficits measured are genuine supply
   deficits on genuine NO instances); min-hit 8 at all 6 lean
   arrangements (the NO side FALSE — those classes are correctly
   non-emitting, banked as the R-E1 negative half at the supply level).
5. **The transcription refuter (small, named).** Q34's two-set listing
   order ({3,4},{8,14},{8,12},{8,9},{11,12}) is a listing order; this
   instrument sorts (popcount, mask). The SETS are identical (anchor
   assertion compares them order-insensitively); no receipt moved.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters. The
measurement covers the toy's DECLARED co-design space (encoding <= 16,
same multiset, same wired target — 18 arrangements, the full space per
the design receipt); arrangements outside the grammar bound are unpriced
(R-G3's bound stands — that is the declared window's own edge, named not
scanned). The demand side is the toy's keying at s = 8; the frozen stack
is not re-keyed (the sharp arithmetic remains a named datum per Q34).
The nu = tau observation is a measured datum at 18 toy arrangements, not
a theorem claim. The co-design lever's death is scoped to the WALLS
NUMBER'S DEFICIT and to the declared walk's gain; the arrangement-
sensitivity of mu_C (Run 875) and of the certificate-lane rank (Q25
Part III) is untouched — the co-design moves what the certificate looks
like, and this pass shows it does not move what the walls class's
hypergraph supplies. The prior case for the supply line is Run 877
(Q34); for the lever's pricing, Run 873bs + Run 875; this file adds the
lever's measurement and its verdict. TETHER_VPVNP_TRANSFER_RECORD.md NOT
written (the main session stamps). Circle.

Run artifacts: `scripts/q47_codesign.py` (the instrument: the banked
chain imported verbatim + the Q47 per-arrangement layer),
`scripts/q47_codesign_out.json` (all 18 profiles, the tie sets, the
comparison, the verdict block), `scripts/q47_codesign_py.log` (the full
log), this file. NO LEAN BUILD.
