# Q37 — THE REPAIR TEST (the v4 re-scoped as SUPPLY-LINE REPAIR; the first
# supply-line repair experiment)

Written 2026-12-08. Subagent pass, Python only, executing Q37 as RE-SCOPED:
THE LENGTH-15 SINGLETON REPAIR ONLY (the sharp-deficit closing moved to
Q47, which LANDED STRUCTURAL — Run 879c). The two v4 priced fixes — priced
from banked data, NOT RUN, per the restart rule (watson_v3_attempt3.md
Part IV; Run 873b/Run 875b context) — are RUN HERE FOR THE FIRST TIME.
This file does NOT stamp TETHER_VPVNP_TRANSFER_RECORD.md (the main session
stamps). NO LEAN BUILD. NO P=NP OR P!=NP CLAIM — the repair test is about
the TOYS singleton; the filters remain filters.

Bank list: `scripts/q37_repair.py` -> `scripts/q37_repair_out.json` +
`q37_registration.json` (Phase 0, frozen first) +
`C:\Users\Admin\AppData\Local\Temp\opencode\q37_repair_*.log` (the unique
log, per the posing; 11.3 s compute), and this file. Consumed verbatim: the
banked instrument's own
`parse/satisfiable/encode/f_n/ftab_for/contrastive/ifree_of/min_hit/
brute_cube_search/P_check/P_check_v3/stage1_packing/gen_trees/
wired_target/lift/c3_rule` (`scripts/wf_v3_attempt.py`, imported, not
reimplemented), the on-disk receipts (`wf_attempt3_out.json`:
`pack_receipts`, `s3`, `emitted_records`), the banked Q47 per-arrangement
supply layer (`scripts/q47_codesign.py`'s `supply_profile`, transcribed
byte-for-byte and ANCHORED against `scripts/q47_codesign_out.json`'s
banked profiles before any new number).

---

## The header

```
DECIDES:     whether either priced repair — LIFT-TO-16 or K1-ONLY
             REVERSION — RESTORES MULTI-CARRIER SUPPLY AT THE DEFICIT
             (the length-15 singleton: 5 census cells, all w=(1,1),
             carrier `110111000100110` at n = 15, the K2 clause's firing
             site — 1 distinct emitted carrier at length 15 against the
             clause's >= 2). MEASURED: (1) LIFT-TO-16 RESTORES the
             multi-carrier supply WITH THE KILLING INTACT — the lifted
             carrier `1101110001001100` (n = 16) is a NEW 6th-family
             carrier carrying min-hit 9 = s+1 TIGHT, brute None (the
             exhaustive NO side), 0 gate-certifying cubes within 8 gates
             (min certifier 13 gates, wit 10), |I| = 9 (the one-hot form
             owns it), nu = 10 = tau = 10 (DP + independent DFS, the
             certificate nu = s1 + H = 9 + 1 exact), all 9 one-hot
             certificate points surviving the lift (9/9 f = 0), the
             11-mask minimal skeleton UNCHANGED as a set — and the
             repaired family is 5 distinct carriers at the single length
             class 16 (K1 AND K2 both pass), coverage 340/340 and the
             witness balance 85/85/85/85 preserved; (2) K1-ONLY
             REVERSION RESTORES NOTHING — the strings are unchanged, the
             carrier count at length 15 stays 1, and the clause's pass
             is obtained ONLY by weakening the S-clause (dropping K2):
             THE FROZEN REFUTER FIRES AT ITS LETTER — NOT A REPAIR.
             VERDICT (a): REPAIRABLE — the deficit is a PRICING ARTIFACT
             of the v3 lift destination (LIFT_TO = 15 landed the
             singleton alone in a length class whose other arrangements
             are lean NO-side-false merges); the fix was priced, and now
             RUN, with the killing intact. Named alongside (the
             at-15 shortage's own shape, measured): no repair
             multiplies carriers AT length 15 — the class hosts 2
             killing arrangements (the selected pick nu = 10; the tied
             tree `11100110010011` -> nu = 9, NEVER selected under C3b)
             and 6 lean arrangements (min-hit 8, a certifier EXISTS, the
             NO side FALSE arrangement-class-wide, Run 879c), so the
             AT-15 shortage is RULE-STRUCTURAL (one emission per (T,w)
             class) + NO-SIDE-STRUCTURAL (the lean classes); the working
             repair acts on the DESTINATION KEYING and relocates the
             singleton into the multi-carrier class.
HOURS:       this pass ~1.5 (the instrument + the exact searches, 11.3 s
             compute; read + arithmetic + bank; no builds).
PRIOR CASE:  Run 877 / Q34 (m = 9 at the gate keying, d = 8 = 1 + 7, the
             sharp datum s + 2 = 10); Run 879b (the n = 17 probe: the
             decomposition confirmed, the deficit CARRIER-STRUCTURAL,
             the flips REAL — 830 at n16->17 — the
             boundary-spanning-symbol mechanism named); Run 879c / Q47
             (the co-design lever DEAD for the walls number: m = 9
             class-wide, spread 0; the sharp-deficit closing landed
             STRUCTURAL); Attempt 3 (the K2 firing at the relocated
             length-15 singleton; the v4 pricing of both repairs, banked
             NOT run); Attempt 2 (the two named residues, the length-14
             singleton the first observed supply deficit); Run 873b/875b
             (the pricing context).
ANALOGUE:    the restart rule's own discipline executed end-to-end: the
             fix priced from banked data BEFORE the run, the run then
             measuring the priced fix without revising it; the finite-
             size lift as an instrument (Q35's form), its flip cost
             MEASURED not assumed (the Run 872b -> 879b caveat line,
             here at its third width step).
LIMIT:       toy scale (ONE singleton class, 5 cells, ONE +1 lift step at
             s = 8); the repair is scoped to the singleton's lift
             destination — the v4 pricing's global "pad to 16 for
             n* < 16" would also move the DARK cells' carriers (the lean
             15-bit heads), which emit nothing and stay dark; their
             padded-16 forms are new arrangements not adjudicated here
             (the singleton repair does not need them — the K2 check
             runs on the EMITTED family); the supply-line wall itself
             (the walls class d = 8 declared / 1 sharp, Run 877/879c) is
             NOT this test's object and is untouched; the demand side is
             the toy's declared 17 and banked sharp 10 (no stack
             re-keying); the searches are exact and completed.
```

---

## §0 THE ANCHORS (every banked receipt reproduced before any new number)

- The census: **1348/1348 pairs** (widths 8 and 10) — reproduced.
- The banked S3 block (`wf_attempt3_out.json`) reproduced VERBATIM: **K1
  ok** (5 distinct carriers at phi-width 8 AND 5 at width 10); **K2
  FAIL** (length 15: exactly 1 distinct emitted carrier
  `110111000100110`; length 16: 4). This is the deficit under test.
- The banked `pack_receipts` reproduced verbatim at all 5 carriers:
  min-hit **9**, brute **None**; 39,203 cubes at the four 16-bit
  carriers, 22,819 at the lifted n = 15 carrier.
- The singleton identified from disk: 5 census cells (phi `10101000`,
  `1010100000`, `1010100001`, `1010100010`, `1010100011`; all w = (1,1);
  merge; one-hot; n* = 14 -> n = 15).
- **The transcribed Q47 supply layer ANCHORED**: at the singleton
  carrier it reproduces the banked profile field-for-field (nu = 10,
  tau = 10, s1 = 9, H = 1, min-hit 9, brute None/22819, minimal 11 = 9+2,
  multi {0,1},{1,2}, min-certifier 13 gates wit 10, within-8 = 0,
  deficits 7/0); at the walls carrier it reproduces the q34 hypergraph
  receipt (11 minimal = 6 singletons + 5 two-sets, tau = 9, nu = 9,
  D-family 31,927, min certifier 13 gates wit 9).
- The deficit point's own supply side (banked Q47 profiles): at length
  15 there are **2 killing arrangements** (the singleton `110111000100110`,
  nu = 10, min-hit 9; the tied tree `111001100100110`, nu = 9, min-hit 9
  — never selected: the C3b lex-min pick hosts first) and **6 lean
  arrangements** (nu = 8, min-hit 8, brute 8 — a certifier EXISTS, the NO
  side FALSE arrangement-class-wide, Run 879c).

## §1 REPAIR 1 — LIFT-TO-16 (the priced fix, RUN)

The lift: head `11011100010011` + '00' = **`1101110001001100`** (= z15 +
'0', the two descriptions of the priced repair coincide), n = 16, in
window.

**The value cost, MEASURED not assumed (the Run 879b caveat, at its third
width step):**

- f_16(z16) = **1** — the accept anchor HOLDS (L7 scoped, held again).
- The pad position (string pos 15) is **NON-contrastive**: f_16(z15++'1')
  = 1.
- **THE FLIPS ARE REAL: 355 zero-pad + 146 one-pad = 501 flip events**
  over the 2^15 embedded strings (all 0 -> 1, never 1 -> 0 — the Run 863
  dichotomy's direction again; the flip-capable class: 27,378 decodable /
  5,390 parse-incomplete at 15). Per event, asserted exhaustively: the
  parse completes EXACTLY at j = 16 with the 15-bit head suspended — the
  **boundary-spanning-symbol mechanism, third replication**: '00'
  (false, u[14]+pad) 209 events + '010' (var, u[13]+u[14]+pad) 146
  (zero-pad), '011' (var) 146 (one-pad); **other = 0**.
- **The blast radius on the skeleton: ZERO.** All 9 one-hot certificate
  points keep f = 0 (9/9); **all 11 minimal masks of the n = 15
  hypergraph are realized at 16 by their lifted realizers — the minimal
  mask SET is UNCHANGED** (singletons [3,4,5,6,7,8,9,11,12] + multi
  {0,1},{1,2} at both widths); **no minimal mask contains the pad
  position** (measured 0; 16,068 realized masks do). The hypergraph is
  NOT monotone and was not assumed so: of the 16,214 n = 15 realized
  masks, **15,859 survive and 355 lose their realizer** — and the
  consistency identity is MEASURED: the vanished = the 355 zero-pad flip
  events exactly (diff determines the string uniquely, so each flipped
  realizer kills exactly its own mask; 15,859 + 16,068 = the 31,927
  realized masks at 16). All vanished masks are non-minimal.

**The hypergraph at the LIFTED string (re-derived from its own 2^16
cube):** 31,927 realized masks, **11 minimal = 9 singletons + 2 two-sets
— the SAME skeleton**; **tau = 10 EXACT** (witness {1,3,4,5,6,7,8,9,11,
12}); **nu = 10 EXACT** (the 2^16-state subset DP + an independent pruned
DFS, agreeing); the structural certificate **nu = s1 + H = 9 + 1** holds;
|I| = 9 (one-hot-owned); F-free = 7; 11 forcedness receipts (every
measured position of every packing structure forced by a gate-cheap
<= 1-gate single-variable circuit inside the size-8 budget). Deficits at
the lifted carrier: **declared 17 - 10 = 7; sharp 10 - 10 = 0** (the
singleton carrier MEETS the sharp demand — as it already did at n = 15;
the sharp line is not this test's object).

**THE KILLING RE-CHECK at the repaired configuration (the FROZEN
refuter, run AFTER the supply computation):** anchor OK; **min-hit 9 =
s+1 TIGHT**; **brute None** (0 certifying cubes within 8 literals, the
complete 39,203-cube enumeration); **0 gate-certifying cubes within 8
gates** (min certifier 13 gates, wit 10 — the budget < k); the 9 gamma
labels hold (P = 1 verbatim on all 5 repaired emissions); the skeleton
intact. **THE KILLING IS INTACT.**

**THE MULTI-CARRIER SUPPLY COUNT:** the repaired family (the banked 340
emitted records with the singleton's 5 z-swapped) carries **5 DISTINCT
CARRIERS at the single length class 16** — `1011100111010011`,
`1101011100010011`, `1101101000010011`, `1101110001010011`, and the NEW
`1101110001001100` (distinct from the four banked carriers and from all
18 banked arrangement strings of the co-design space). **K2 PASSES**
(>= 2 per carrier length: 5 at 16, no other emitted length); **K1
PASSES** (5 carriers at width 8 AND 5 at width 10); the witness balance
85/85/85/85 and the 340/340 coverage are preserved (a z-swap moves no
(phi,w) key). **THE MULTI-CARRIER SUPPLY IS RESTORED.** The deficit point
(length 15) is VACATED: 0 emitted carriers at 15 — the singleton moved
INTO the multi-carrier class rather than multiplying carriers at 15.

## §2 REPAIR 2 — K1-ONLY REVERSION (the priced alternative, RUN)

The reverted binding: K1 bound (per tested input length), K2
stated-and-flagged — the Attempt-2 status quo ante, the v4 pricing's own
form. **The strings are UNCHANGED: this is a re-keying of the CHECK, not
of the data.**

- The supply data is **binding-keying-invariant**, as re-derived: the
  singleton's hypergraph at `110111000100110` is UNCHANGED (nu = 10,
  tau = 10, s1 = 9, H = 1, min-hit 9, brute None/22819, min-certifier 13
  gates wit 10, within-8 = 0 — identical to the bound keying's numbers).
- **THE MULTI-CARRIER SUPPLY AT THE DEFICIT = 1 — NOT RESTORED.** The
  reverted family is IDENTICAL to the banked family: carrier census by
  length {15: 1, 16: 4}.
- The K1 clause PASSES (5/5 per width) — but **the frozen refuter FIRES
  AT ITS LETTER**: the clause's pass is obtained by WEAKENING the
  S-clause (dropping K2) while restoring nothing. Per the refuter's own
  words — *a repair that restores the carrier count only by weakening an
  S-clause is not a repair* — **K1-ONLY REVERSION IS NOT A REPAIR.**
- The killing re-check at the reverted configuration: min-hit 9 / brute
  None at all 5 carriers (the banked receipts, re-asserted) — intact,
  trivially: nothing was changed. The deficit stands as MEASURED DATA,
  reclassified (the flag consequence removed, the O2P mechanism's
  non-firing still stated, as banked in Attempt 3).

## §3 THE VERDICT

**(a) REPAIRABLE.** The length-15 singleton's deficit is a **PRICING
ARTIFACT of the v3 lift destination**: LIFT_TO = 15 landed the stability
singleton alone in a length class whose other arrangements are lean
NO-side-false merges, and the K2 clause (>= 2 carriers per length) fired
on the composition, not on the killing. LIFT-TO-16 — the priced fix —
restores the multi-carrier supply (5 distinct carriers at the single
length class 16; K1 AND K2 both pass) **WITH THE KILLING INTACT at every
carrier** (min-hit 9 = s+1, brute None, 0 gate-certifiers within 8, the
skeleton unchanged, the certificate P = 1). K1-ONLY REVERSION restores
nothing and is classified by the frozen refuter as NOT A REPAIR.

**THE EXACT STATUS OF THE LENGTH-15 SINGLETON AFTER THE TEST:**

1. **Under LIFT-TO-16 (the working repair): REPAIRED.** The singleton's
   5 cells emit ONE-HOT at the lifted carrier `1101110001001100`
   (n = 16), k = 9 = s+1, gamma idx [3,4,5,6,7,8,9,11,12], P = 1,
   min-hit 9, brute None, 0 gate-certifiers within 8; the family is 5
   carriers at the single length class 16; coverage 340/340; the balance
   85/85/85/85; the lift's flip cost MEASURED (355 + 146 events, the
   boundary-spanning mechanism, skeleton-inert). The repair is a
   DESTINATION re-keying of the corpus's own lift mechanism — no clause
   weakened, no killing touched.
2. **Under K1-ONLY REVERSION: NOT REPAIRED (the refuter's letter).** The
   singleton stays at `110111000100110` (n = 15) as the unique emitted
   carrier of length 15; the clause passes only by dropping K2; the
   deficit stands as data.
3. **The AT-15 shortage itself is structural, measured, and untouched by
   either repair**: the length-15 class hosts 2 killing arrangements
   (one selected, one never selected under C3b) and 6 lean arrangements
   whose NO side is FALSE arrangement-class-wide (Run 879c) — no repair
   multiplies carriers AT 15. The supply-line wall (the walls class
   d = 8 declared / 1 sharp) is a DIFFERENT, Q47-hardened quantity and
   is not moved by this test: the singleton repair changes no walls-class
   number (the walls carrier's m = 9 is untouched; the family's minimum
   carrier supply stays 9 at `1011100111010011`).

---

## The implementation disclosure (kept per the corpus norm)

The first pass completed its entire measurement and produced a SPURIOUS
"(b) STRUCTURAL" from an embedding-check convention slip in the NEW
ad-hoc embedding block (not in any banked instrument): it embedded the
n = 15 masks as m<<1 — the n17 probe's form, which is correct in THAT
probe's bit-indexed space (bit b = string position n-1-b) but WRONG in
this transcript's string-position space (bit i = string position i),
where a zero-pad lift APPENDS a position and head masks are UNCHANGED.
The profile layer itself (transcribed verbatim from Q47) was never
affected — its own 16-bit minimal set already read identical to the
15-bit one. The fix corrected only the ad-hoc check; no measurement,
receipt, or banked value changed; the corrected pass re-ran the full
instrument (11.3 s). The corrected embedding is self-proving: the
vanished-mask count (355) equals the measured zero-pad flip count
exactly, and survived (15,859) + pad-realized (16,068) = the measured
31,927.

## The refuters (pre-registered / honored)

1. **The frozen refuter (verbatim from the posing — HONORED, and it
   FIRED usefully).** "A repair that restores the carrier count only by
   weakening an S-clause is not a repair; the fix must hold the killing
   intact." Honored by: the killing re-check run AFTER each supply
   computation, at the repaired configuration, with the banked
   instruments verbatim (min-hit >= 9 across ALL FIVE carriers of the
   repaired family — the merged w-diverse cells' carriers all included —
   the budget < k at 0 gate-certifying cubes within 8, the NO side brute
   None). It fired at K1-ONLY REVERSION (the pass is a clause-weakening;
   not a repair) and did NOT fire at LIFT-TO-16 (every killing receipt
   held).
2. **The flips refuter (the Run 879b caveat carried; HONORED).** The
   flips were MEASURED exhaustively (501 events), never assumed; the
   mechanism asserted per event; the blast radius measured per mask
   (355 vanished, all non-minimal; the skeleton unchanged). A
   zero-flip assumption would have been unearned — the flips are real,
   and the killing survives them anyway.
3. **The relabeling refuter (Q34's, carried).** The demand side was not
   re-keyed: declared 17 and banked sharp 10, both stated; the deficit
   arithmetic reported under BOTH at the lifted carrier (7 / 0). No
   stack re-keying anywhere.
4. **The exactness refuter.** nu doubly computed (the 2^16-state subset
   DP + an independent pruned DFS) at the lifted carrier; tau by the
   complete ascending scan; the structural certificate nu = s1 + H
   asserted; the transcribed supply layer ANCHORED against the banked
   Q47 and q34 receipts before any new number. A wrong search cannot
   move a number.
5. **The data-invariance refuter (Repair 2's own).** The reversion
   claims to change nothing — verified: the re-derived hypergraph under
   the reverted keying is field-identical to the bound keying's, and the
   family census is byte-identical to the banked S3 block. The
   reversion's only effect is on the CHECK, which is exactly what the
   frozen refuter adjudicates.
6. **The transcription refuter (this pass's own, disclosed above).** The
   first pass's ad-hoc embedding mask convention (m<<1 carried over from
   the n17 probe's bit-indexed space) produced a spurious skeleton
   break; corrected to the transcript's own string-position convention,
   disclosed, and re-run. No banked receipt depended on it.

## The honest boundary

No P=NP and no P!=NP claim of any kind. Every object above is a FILTER on
the landed verification structure; the filters remain filters. Toy scale:
ONE singleton class (5 cells, all w = (1,1)), ONE +1 lift step at s = 8 —
the repair test says nothing about any other class's deficit and nothing
about real scale (the toy-to-real gap carried). The repair is scoped to
the singleton's lift destination: the v4 pricing's global "pad to 16 for
n* < 16" also moves the DARK cells' carriers (the lean 15-bit heads pad
to 16); those cells emit nothing, stay dark, and their padded-16 forms
are new arrangements not adjudicated here — the K2 check runs on the
EMITTED family, which is all the clause's letter consumes and all the
singleton repair needs. The supply-line wall itself (the walls class
m = 9, d = 8 declared / 1 sharp, hardened class-wide at Run 879c) is NOT
repaired or re-opened by this pass — the singleton repair touches no
walls-class number; the sharp-deficit line remains Q47's structural
finding. The at-15 shortage's rule-structural half (one emission per
(T,w) class) is a property of the DECLARED rule as banked, not a new
claim; changing the selection rule was not one of the priced repairs and
was not attempted. The declared 17 / sharp 10 demands stand as the test's
basis (the restart rule). The prior case for the supply line is Run 877 +
Run 879b + Run 879c; for the repairs' pricing, Attempt 3's Part IV (the
v4 objects, priced from banked data, not run — until this pass). This
file adds the first supply-line repair experiment's verdict.
TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).
Circle.

Run artifacts: `q37_registration.json` (frozen first, Phase 0, before any
measurement), `scripts/q37_repair.py` (the instrument: the banked chain
imported verbatim + the Q47 supply layer transcribed byte-for-byte and
anchored + the two repairs + the frozen refuter's post-supply killing
re-checks), `scripts/q37_repair_out.json` (all receipts, the verdict
block, the singleton's exact status), the unique log
`C:\Users\Admin\AppData\Local\Temp\opencode\q37_repair_*.log`, and this
file. NO LEAN BUILD.
