# THE PAD-VS-NEAR-MISS PROBE (the deepest vantage follow-up; WALL-FACE
# STAKES; the two landings compose into it)

Written 2026-12-08. Subagent pass, Python only over the held data, the
banked instruments verbatim (`scripts/wf_v3_attempt.py` imported, never
reimplemented; the exact searches transcribed verbatim from
`scripts/q35_curve.py`'s own transcriptions). NO Lean builds. NO P=NP OR
P!=NP CLAIM — the probe is about the TOY'S completion mechanics; the
filters remain filters. This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps).

Bank list: `scripts/padnearmiss_probe.py` -> `padnearmiss_out.json` +
`padnearmiss_registration.json` (Phase 0, frozen first), log
`Temp\opencode\padnearmiss_py.log` (compute **171 s**), and this file.

---

## The header

```
DECIDES:     THE COMPLETION QUESTION, BOTH BRANCHES, MEASURED EXHAUSTIVELY
             AT THE NEAR-MISS FAMILY: (1) a contrast-preserving completion
             EXISTS — 788 of the 2,821 suspended |I| >= 14 strings at 16
             (and 978 of the 9,025 at 17) have an accepted completion with
             |I| >= the prefix's count, so the pad mechanism does NOT
             universally collapse the count below the prefix's; (2) YET THE
             ESCAPE IS DEAD — 0 completions of ANY suspended prefix (ALL
             tails, depths <= 8/6, both families, ~330k accepted completion
             events) beat the accepted census cap maxI(n) at ANY
             census-covered landing width (17..21), and the best
             completions ATTAIN it exactly (the route rediscovers the
             census's own best carriers, never exceeds them): the
             completion act mints ZERO supply beyond the exhaustive
             census. THE SUPPRESSION'S TRUE SHAPE (neither prompt branch
             alone): the near-miss |I| = 15/14 tier is a REJECT-CURRENCY
             count — it charges a position whose flip is merely NOT a
             carrier (for a suspended string, nearly every position);
             completion RE-DENOMINATES the string into the ACCEPT currency,
             where contrast requires a decodable-UNSAT flip and the
             denomination is exhaustively capped (maxI(n) <= n-2, measured
             n-3/n-4 at 16..21). THE COLLISION RESOLVES: the completion act
             is not a destruction event; it is a re-denomination into a
             currency that was already capped — and carrierhood = census
             membership makes the escape arithmetically dead, not
             choice-dependent. THE MECHANISM RECEIPT ADJUDICATED: the
             mid-flight Q48 receipt's decode-FAIL (rest=16) and the +00
             completion at 18 REPRODUCE EXACTLY; the relayed "|I| collapse
             6 -> 3 -> 1 under lifting" does NOT reproduce (0 of 4,056 pad
             paths over all 1,014 accepted |I| = 6 carriers; named for the
             main session's mid-flight check).
HOURS:       this pass ~2.5 (the reconnaissance + the instrument + the
             three-phase enumeration, 171 s compute; read + arithmetic +
             bank; no builds).
PRIOR CASE:  Run 883/Q35 (the contrastive cap, the near-miss geometry, the
             134,113-carrier exhaustive census); Run 888/Q55 (the mints
             clause (a)'s two escape routes); the Q48 mechanism receipt
             (mid-flight: pads complete suspended parses and suppress
             contrast; the flip-string exemplar); Run 879b/Q35-feed (the
             N17 probe: 830 flips, 586 strings, the boundary-spanning-
             symbol mechanism, the 10,059 parse-incomplete class); Q47
             (the class-wide hypergraph receipts); Q34 (the keying-
             invariant supply object).
ANALOGUE:    a currency re-denomination audit — the near-miss count is a
             balance quoted in a suspended ledger; completion converts the
             account into the carrier ledger, whose ceiling (the
             exhaustive census) was already measured; the probe is the
             conversion table, line by line.
LIMIT:       toy scale; the census exhaustive at n = 16..21 (17..21 fresh
             this pass, through the banked ftab; 16 reproducing Run 883's
             banked maxI = 13); completion tails capped (depth <= 6 on ALL
             10,059 suspended strings, <= 8 on the 2,821-strong near-miss
             family, <= 6 on the 9,025-strong corridor family at 17 — the
             caps frozen in Phase 0); completions landing at n >= 22 are
             MEASURED but census-UNPRICED (declared gap); the cap's general
             form stays MEASURED-NOT-PROVEN (Run 883's named open
             sub-question, Q61's object); the searches are exact and
             complete within the declared caps; the six->three->one
             non-reproduction is a negative hunt over pad paths only.
```

---

## §0 THE ANCHORS (every banked receipt reproduced before any new number)

- `min_hit(walls) = 9`, `brute = None/39,203` — the banked receipts,
  byte-identical.
- The walls carrier `1011100111010011`: |I| = 6, positions
  [0, 1, 5, 6, 10, 13] — banked.
- THE Q48 MECHANISM RECEIPT'S EXEMPLAR, reproduced exactly: the flip string
  `1111100111010011` (the walls carrier's position-1 flip) is a
  **decode-FAILURE — parse FAIL, rest = 16** (the parse consumes the
  `and`-subtree ending at 16 inside a pending `or`-root and needs a second
  operand beyond the bits); f_16 = 0. **At 18 bits the same string + `00`
  parses completely (end = 18, decodable-SAT) -> accept.** The pads
  complete suspended parses: CONFIRMED ON DISK.
- Run 883's near-miss pair, confirmed and CORRECTED: `1011110101010000`
  (|I| = 15) and `1011110111011000` (|I| = 14), both parse-fail suspended
  (rest = 15 — the pending leaf starts INSIDE the prefix at position 15),
  f_16 = 0, and their +0 pads are the two 17-bit-native maxUB carriers.
- maxI(17) = 13 reproduced (the banked exhaustive cap; 68,048 accepted
  carriers).
- The 16-bit suspended class: **10,059 strings** — the N17 probe's banked
  parse-incomplete class, reproduced exactly.
- The depth-1 enumeration's minimal-completion histogram: **586 prefixes
  complete on a single pad bit** — the N17 probe's banked 586 distinct
  pad-flip strings, reproduced exactly (a cross-instrument anchor).

## §1 THE NEAR-MISS GEOMETRY IS A FAMILY (the exhaustive 16-bit census)

Exhaustive trichotomy through the banked f (2^16): accepted 33,609;
decodable-UNSAT 21,868; **suspended (parse-fail) 10,059**.

- Accepted |I| histogram: max **13 = n−3** (1 carrier at 13; 9 at 12; ...),
  Run 883's cap reproduced.
- Rejected |I| histogram: max **15 = n−1** (5,185 strings at 15, 14,217 at
  14) — the reject currency reaches ONE above the accepted cap of 13, and
  NEVER 16: **every string, of either value, has at least one accepted
  single-bit flip** (measured at every census width 16..21: rejected
  maxI = n−1 each time).
- **THE NEAR-MISS FAMILY (suspended, |I| >= 14): 2,821 strings** (762 at
  |I| = 15, 2,059 at |I| = 14). Run 883's named pair is the geometry's
  named instance, not its extent.
- THE LADDER (fresh exhaustive, n = 17..21, through the banked ftab —
  extends Run 883's census beyond 17): maxI = **13, 15, 15, 16, 18** at
  n = 17..21 (n − maxI = 4, 3, 4, 4, 3 — the cap's shape continues, always
  <= n−3 in this range); the rejected |I| max = **n−1 at every width**
  (16, 17, 18, 19, 20); the suspended |I| >= 14 family counts
  **45,011 / 101,164 / 219,442 / 451,668 / 918,595** — the near-miss
  geometry SCALES with width in the reject currency.

## §2 THE COMPLETION ENUMERATION (the deliverable — all completions, the |I| per completion)

Every tail of every suspended string, depths frozen in Phase 0 (<= 6 on
ALL 10,059; <= 8 on the 2,821 near-miss family; <= 6 on the 9,025 corridor
family at 17); per completion the parse outcome via the banked
`parse_prefix`/`satisfiable`, and for accepted completions |I| at the
landing width via the banked `contrastive` definition (direct f
evaluation; no dedup — every event kept).

**ALL-SUS (10,059 prefixes, depth <= 6): 1,267,434 completion events;
5,842 prefixes have >= 1 accepted completion; minimal accepted-completion
depth: 586 at 1, 738 at 2, 1,170 at 3, 1,015 at 4, 1,298 at 5, 1,035 at
6.** (No completion exists at ALL for 4,217 suspended strings within
depth 6 — carrierhood is not universal.)

**THE NEAR-MISS FAMILY (2,821, depth <= 8): PRESERVED 788 / 2,821** — some
accepted completion with |I| >= the prefix's count exists for 788 of them.
**BEATS the accepted census cap at its landing width: 0 / 2,821.**

**THE CORRIDOR (the suspended |I| >= 14 family at 17: 9,025 strings,
depth <= 6): PRESERVED 978 / 9,025; BEATS the census cap: 0 / 9,025.**

The accepted completions by landing width (events / max |I| seen /
preserved-events / attains-the-census-cap):

| landing n | events | max \|I\| seen | preserved events | attains maxI(n) |
|---|---|---|---|---|
| 17 | 848 | **13 = maxI(17)** | 12 | 10 |
| 18 | 3,297 | **15 = maxI(18)** | 125 | 3 |
| 19 | 9,765 | **15 = maxI(19)** | 442 | 6 |
| 20 | 26,052 | **16 = maxI(20)** | 1,398 | 3 |
| 21 | 65,152 | **18 = maxI(21)** | 4,112 | 3 |
| 22 | 154,947 | 18 (census unpriced) | 10,855 | — |
| 23 | 67,565 | 20 (census unpriced) | 5,199 | — |
| 24 | 56,733 | 20 (census unpriced) | 5,811 | — |

**THE KEY COLUMN: the best completion's |I| EQUALS the accepted census cap
maxI(n) at every census-covered landing width, and never exceeds it.** The
completion route's best carriers are the census's own best carriers.

## §3 THE PER-CARRIER VERDICT + R1's FULL RECEIPT

- The named pair, priced: `1011110101010000` (|I| = 15) -> best completion
  |I| = **13** (+0 at 17; the drop = 2; 12 of the 15 prefix positions
  survive, the pad position itself becomes contrastive). `1011110111011000`
  (|I| = 14) -> best **13** (+0 at 17; drop = 1). BOTH land exactly AT
  maxI(17) = 13 — at the cap, never above.
- The family's drop distribution (prefix |I| minus the best completion
  |I|): −6: 2, −5: 13, −4: 75, −3: 134, −2: 169, −1: 192, **0: 203,
  +1: 217, +2: 205, +3: 159, +4: 44, +5: 7, +6: 1** — bidirectional and
  mild, centered near +1: the count is NOT the point. The negative drops
  (gains) happen only by landing at wider widths where the census cap is
  higher — never by escaping it.
- **R1's FULL RECEIPT (the best preserved completion at a census width,
  same on-disk carrier data, full parse trace):** prefix
  `1101111110010011` (|I| = 14, suspended) -> tail `+00010`, z =
  `110111111001001100010` at n = 21, parse end = 21 (EXACT), tree
  `(((F or !x1) or F) and x0)`, spans [(9,11,false), (13,16,var1),
  (11,16,not), (6,16,or), (16,18,false), (3,18,or), (18,21,var0),
  (0,21,and)], the straddling symbol `false` [16,18], **|I| = 18 at n = 21
  = maxI(21) exactly** (contrastive positions [3..20]; 13 of the 14 prefix
  positions survive). PRESERVED — and precisely AT the census cap: the
  supply contribution is zero beyond the census.

## §4 THE MECHANISM'S ANATOMY (is the loss bound to the completion act, or to the pad choices?)

- **The straddling merge is FORCED in position, choice-dependent in
  shape.** Every accepted completion's parse contains exactly one symbol
  spanning the pending region (measured via the span-tracked parser,
  cross-checked per completion against the banked `parse_prefix`): for the
  named pair the pending leaf starts INSIDE the prefix (the `false`
  [15,17] or `var0` [15,18] span; rest = 15), for the flip string it starts
  in the pad (`false` [16,18]; rest = 16). Deeper tails wrap it
  (`not` [16,22] for the flip string's +101000). The kind varies with the
  pad choice; the EXISTENCE of a boundary-completing symbol never does.
- **The consequence is CHOICE-INDEPENDENT.** The pad-choice tables (every
  tail depth <= 4, per exemplar, in `padnearmiss_out.json`): |I| varies
  with the tail (NM_A: 13, 12, 12, 11, 10, 9...; NM_B: 13, 13, 12...; the
  flip string: 9, 8, 7, 6...) — but EVERY accepted tail of EVERY prefix
  lands at or below the landing width's census cap (0 exceptions over
  ~330k accepted completion events, both families, all depths). The
  suppression is not a per-choice event: it is the re-denomination itself.
- **The survival anatomy:** completion kills 1-4 of the prefix's
  contrastive positions (the positions whose flips were the ACCEPTED
  escapes die first — NM_A's single escape position 2 is dead in every
  completion), keeps 12-13, and the tail's own positions can join the
  contrastive set. The count survives or shrinks mildly; the CURRENCY
  switches, and the switched-to currency is the capped one.
- **THE 6 -> 3 -> 1 HUNT (the mid-flight receipt's relayed sequence):
  NON-REPRODUCTION.** Over all 1,014 accepted 16-bit carriers with |I| = 6
  (the walls carrier's tier) x all four 1-pad/2-pad paths: **0 trajectories
  of shape (6,3,1)**; nor on the named exemplars. What DOES reproduce:
  the walls carrier's |I| = 6; the flip string's SIX accepted single-flip
  escapes at 16 (its |I| = 10 — the flip string is NOT in the near-miss
  tier; it is the mechanism's exemplar, not a near-miss carrier); the
  decode-FAIL rest = 16; the +00 completion at 18. The relayed
  "|I| collapse 6 -> 3 -> 1" is banked as NOT REPRODUCED under pad lifting
  — flagged for the main session's mid-flight receipt check.

## §5 THE SUPPRESSION LEMMA (drafted — the formalization stages as the follow-up)

**THE RE-DENOMINATION LEMMA (toy form; measured at n <= 21, depths per the
frozen caps).** Let z be any string at width n with f_n(z) = 0 and a
suspended parse, and let z' = z·t be any accepted completion (f_{n'}(z') =
1, t nonempty). Then:

- **(a) THE CENSUS BOUNDS THE COMPLETION.** z' is an accepted string at
  width n', hence |I(z')| <= maxI(n') — the exhaustive census cap over ALL
  accepted strings (measured 13/15/15/16/18 at n' = 17..21, extending Run
  883's 6..17; the cap's general form maxI(n) <= n−2 remains
  MEASURED-NOT-PROVEN). Measured: 0 exceptions — the max |I| over ALL
  accepted completions EQUALS maxI(n') at every census-covered landing
  width (§2's table, the attains column).
- **(b) THE NEAR-MISS COUNT IS A REJECT-CURRENCY ARTIFACT.** The suspended
  prefix's |I| = n−1/n−2 counts positions whose flip is merely f = 0 —
  for a suspended string, a flip that stays suspended or lands
  decodable-UNSAT qualifies. The accept currency charges a position only
  when its flip is decodable-UNSAT. The two counts are not the same
  quantity, and no completion protocol converts between them — carrierhood
  IS the conversion, and it lands inside the cap.
- **(c) THE COMPLETION ACT MINTS NO SUPPLY.** The completion route's
  carriers are accepted strings; the exhaustive census k(n) <= maxUB(n)
  already counts every accepted string at every width. Hence the
  completion protocol's supply contribution is EXACTLY ZERO beyond the
  census, at every census-covered width — measured as an equality at the
  cap (§2), not an inequality.
- **(d) THE FORCEDNESS SPLIT (R2's answer).** The straddling merge is
  FORCED as an act (every accepted completion completes a pending symbol
  spanning the prefix/tail junction) but CHOICE-DEPENDENT in shape (the
  symbol's kind and span vary with the tail), and the ESCAPE-RELEVANT
  consequence — the landing at or below maxI(n') — is FORCED over all
  measured choices: all tails, both families, all depths, 0 exceptions.
  The suppression is not bound to the pad choices; it is bound to
  carrierhood itself.

*Proof sketch of (a)-(c):* (a) is definitional given the census (z' is in
the census's universe); the non-trivial content is the ATTAINMENT data —
the route reaches the census's best carriers (10 attainments at 17, 3 at
18, 6 at 19, 3 at 20, 3 at 21) and never anything richer, because there is
nothing richer in the universe. (b) is the currency decomposition: the
reject-currency count decomposes as (flips that stay non-carriers) +
(decodable-UNSAT flips), and only the second survives carrierhood; the
measured survival is 12-13 of the 14-15 prefix positions at the pair's
landings, with the rest re-charged at the tail. (c) follows from (a) and
the census's own exhaustiveness (Run 883's instrument, uncapped in n).
The open residue is exactly Run 883's named sub-question: WHY
maxI(n) <= n−2 — the completion route inherits the cap, it does not
explain it.

## §6 THE WALL-FACE CONSEQUENCE (the mints clause (a), re-scoped)

**THE CARRIER ESCAPE VIA THE PAD MECHANISM DIES AT THE CENSUS ARITHMETIC —
not at a collapse theorem.** The escape's premise (clause (a.i)) was: the
rejected prefixes carry |I| = 15/14, ABOVE any accepted 16-bit string's
cap of 13, one unfinished symbol from carrierhood — hoping the completed
carrier RETAINS the count. The probe's answer, measured exhaustively on
the whole family (not just the walls carrier — R2 honored):

1. The count is NOT retained at the same width: every accepted completion
   landing at a census-covered width lands at or below that width's
   census cap; the best ATTAIN the cap exactly. The near-miss tier's
   15/14 lives only in the reject currency, where it is charged for
   non-carrier flips.
2. "Preservation" exists (788 + 978 carriers) but only in the trivial
   sense that landing wider moves the cap faster than completion moves
   the count — the preserved completions' supply is already inside the
   census at their landing widths (§2's attains column). **THE PROTOCOL
   EXISTS AND IS SUPPLY-EMPTY: named (append-a-completing-tail), priced
   (0 additional packing units beyond the exhaustive census, at every
   census-covered width), and dead as an attack surface.**
3. **THE RE-SCOPE (clause (a) amended in its own language): the escape
   must be NON-COMPLETION-SHAPED.** No mint whose carriers are produced
   by finishing suspended parses through the banked f can escape the
   contrastive cap, because carrierhood = acceptance = census membership,
   and the census is exhaustive per width. The escape — if it lives —
   must change the CARRIER FAMILY itself (a different accept predicate
   already named in clause (a.i)'s own text), not the route to
   carrierhood through this one.
4. The cap's CAUSE remains measured-not-proven (the completion route
   INHERITS the cap rather than explaining it); Q61 (the cap's general
   proof) is the follow-up that would turn §5's lemma (a) from a measured
   bound into a theorem and close the escape's residue class-wide.

## The refuters (pre-registered / honored)

1. **R1 (the contrast-preserving-completion refuter) — HONORED, and it
   FIRED PARTIALLY.** A preserved completion exists (§3's R1 receipt: the
   full parse trace, the spans, the straddling symbol, the |I|
   measurement per position, on the same on-disk carrier data through the
   banked f — no new instances). Its firing is the probe's own
   finding: preservation exists, and its priced supply contribution is
   zero beyond the census (the receipt's |I| = 18 = maxI(21) exactly).
2. **R2 (the forcedness refuter) — HONORED.** The enumeration covers ALL
   completions on the ENTIRE parse-fail class (10,059 strings x all tails
   depth <= 6 = 1,267,434 events), the whole |I| >= 14 near-miss family at
   16 (2,821 x depth <= 8), and the whole corridor family at 17 (9,025 x
   depth <= 6) — not just the walls carrier. The suppression's
   escape-relevant consequence (landing at or below the census cap)
   survived: 0 exceptions.
3. **The anchor refuter (the transcription norm) — QUIET.** Every banked
   receipt reproduced: min_hit 9 / brute None/39,203; walls |I| = 6 at
   [0,1,5,6,10,13]; maxI(17) = 13; the 10,059 suspended class; the 586
   one-pad completions (the N17 probe's 586 pad-flip strings); maxI(16) =
   13. The span-tracked parser was cross-checked per completion against
   the banked `parse_prefix` (tree equality + end equality).
4. **The receipt-fidelity refuter (new, small, FIRED as a correction).**
   The mid-flight Q48 mechanism receipt's parse-FAIL/rest=16 and +00
   completion claims REPRODUCE exactly; its relayed "|I| collapse
   6 -> 3 -> 1 under lifting" does NOT (§4's hunt: 0 of 4,056 paths; the
   flip string's own |I| is 10, not 15 — it is the mechanism exemplar,
   not a near-miss carrier). Banked as data for the main session's
   mid-flight check; nothing else in this file depends on it.
5. **The sampling refuter — declared.** Completions landing at n >= 22
   are measured but census-unpriced (maxI(22..24) not exhaustively
   banked); the depth caps are frozen in the registration. No verdict
   above rests on an unpriced landing: every "0 exceptions" claim is over
   census-covered widths only, and the unpriced rows are reported as
   measured values without cap adjudication.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters. Toy scale:
the census is exhaustive at n = 16..21 only (17..21 fresh this pass); the
completion depths are capped as frozen; the cap's general form
(maxI(n) <= n−2) stays MEASURED-NOT-PROVEN — the probe measured the
completion route's INHERITANCE of the cap, not the cap's cause; Q61's
general-proof question is untouched and is the natural follow-up. The
suppression lemma (§5) is drafted as a measured statement with its proof
sketch — the formalization stages as the follow-up; NO LEAN BUILD this
pass. No emission was constructed, no registration clause was touched,
no census cell was moved: this pass measured the completion route's
supply contribution and found it EMPTY, and re-scoped the mints clause
(a)'s escape accordingly. The 6->3->1 non-reproduction is banked as a
receipt-fidelity datum for the main session's mid-flight check — the
receipt's other claims reproduce. Prior case: Run 883 (the cap, the
near-miss geometry) + the Q48 mechanism receipt (mid-flight) + Run 879b
(the N17 probe's flip mechanism) + Q47/Q34 (the supply object). This file
adds: the near-miss family's extent (2,821 at 16; 9,025 at 17; the
n−1 reject ceiling at every census width), the completion enumeration's
verdict (preservation exists; the escape dies at the census arithmetic),
the re-denomination lemma, and the clause (a) re-scope (the escape must
be non-completion-shaped). TETHER_VPVNP_TRANSFER_RECORD.md NOT written
(the main session stamps). Circle.

Run artifacts: `scripts/padnearmiss_probe.py` (the instrument: the banked
chain imported verbatim + the census/enumeration/anatomy layer),
`padnearmiss_out.json` (the census, the per-carrier near-family receipts,
the corridor, the anatomy, the R1 receipt, the hunt),
`padnearmiss_registration.json` (Phase 0, frozen first),
`Temp\opencode\padnearmiss_py.log` (the full log), this file. NO LEAN
BUILD.
