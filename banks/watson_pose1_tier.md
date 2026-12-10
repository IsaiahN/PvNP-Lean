# POSE 1 — THE CERTIFIED TIER CLIMBS INSIDE THE CENSUS EDGE: THE s = 9 AND
# s = 10 KILLING EVIDENCE ON THE n = 23/24 ATTAINERS NOW IN HAND

Written 2026-12-08. Subagent pass, Python only (the EVIDENCE half of the
certification split), executing the authors' directive exactly: run the
S = 9 and S = 10 killing evidence on the Run 917 attainers now in hand —
ZERO NEW ENUMERATION — deliver the verdict per candidate, the demonstrated
pair's update, the staged certification plan per new (n, s) cell, and what
the wrap's scaling row now carries. NO LEAN BUILD — the certification of
every NEW (n, s) cell is STAGED behind the strict lean queue (the split →
Q71's certifications; this pass is the evidence half; at pass start the
tau-pilot's lean.exe PID 11012 was LIVE — the crash guard held, zero builds
fired, one lean at a time preserved). This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps). NO P=NP OR
P!=NP CLAIM — s = 9 and s = 10 are CONSTANTS; the demonstration is about
the RANGE THEOREM'S REACH, not about asymptotics; the filters remain
filters.

Bank list: `scripts/pose1_tier.py` (334.1 s total compute) ->
`Temp\opencode\pose1_tier_20261208_164350.log` (the COMPLETE pass, the
banked receipts below) + the three earlier attempt logs KEPT per the
no-erase discipline: `pose1_tier_20261208_163227.log` and
`pose1_tier_20261208_163556.log` (two refuter aborts — the banked-cell
anchor table was consulted unconditionally for a NEW merged lift cell; the
refuter's own KeyError caught it before any number was claimed, twice, and
the fix made the anchor conditional: banked cells byte-equal, new cells
declared fresh) + `pose1_tier_20261208_163858.log` (the full pass whose
INSTRUMENT columns are identical to the final pass but whose VERDICT
composer carried a bug — it compared `brute_cubes[s] == brute_cubes[10]`,
a cross-budget cube-count equality that can never hold at s < 10, falsely
failing s = 9; caught on read-back, the verdict predicate corrected to the
exact no-hit-within-s form `brute_best is None or brute_best > s`, and the
pass re-run in full — the instrument columns of the two passes agree
everywhere) + `pose1_tier_out.json` + `pose1_tier_registration.json`
(Phase 0, frozen first). Consumed VERBATIM: `scripts/wf_v3_attempt.py`
(`ftab_for`, the banked f, imported never reimplemented);
`scripts/q71b_ladder.py`'s killing machinery transcribed verbatim
(fast_profile / mult_pack / tau_split / gate_instrument / brute_minimal /
pos_mask_of / flipbits_to_positions / dfs_max_packing) with the ONE
declared delta — the budget constant S = 8 becomes the parameter
s ∈ {8, 9, 10}, anchored byte-equal against the banked receipts at s = 8
BEFORE any new number; the banked receipts (`q71b_ladder_out.json` Run 917
— the six s = 8 killing receipts + the 11-carrier attainer set;
`q71_scaled_out.json` Run 912; the manifests
`q71_ladder_n{23,24}_manifest.json`). Banked rulings consumed: Run
908/Q66 (the range theorem R(n) ≤ floor(n/2)−1), Run 884/Q38 (the gate
keying), Run 882/877 (the killing receipt shape), Run 909 (the
kernel-cost law), Run 890/Q54 (the pipeline, the staged instances' budget
= k − 1).

---

## THE FIVE-LINE HEADER

```
DECIDES:     THE CERTIFIED TIER CLIMBS INSIDE THE CENSUS EDGE — THE
             DEMONSTRATED PAIR UPDATES (24, 8) -> (24, 10)*.  The s = 9
             AND s = 10 killing evidence RUN on every banked Run 917
             attainer (11 carriers: 7 at n = 23, 4 at n = 24) and on
             every merged zero-pad cell (7 f = 1 lifts at w = 24: the 3
             banked + 4 NEW this pass) — THE KILLING HOLDS AT BOTH
             BUDGETS, 11/11 candidates × both budgets × 7/7 cells, ZERO
             exceptions.  Per cell: tau EXACT 18–21 (min_hit = 10 at
             s = 9, 11 at s = 10 — both ≥ s+1), brute NONE over
             1,698,160 / 2,842,226 cubes at n = 23 and 2,579,130 /
             4,540,386 cubes at n = 24, 0 gate-certifying cubes within 9
             and within 10 at EVERY base AND cell (the Q38 gate keying
             verbatim).  The s = 8 anchor gate held FIRST: every
             instrument column byte-equal to the banked Run 917 receipts
             (6 candidates + 3 cells).  NEW receipts this pass: the five
             attainers outside Run 917's receipt cap (tau 18–20 EXACT,
             all killed) + four NEW merged f = 1 cells (all killed).
             NO BUILD FIRED (the certification STAGED: (24, 10)*, the
             asterisk).
HOURS:       334.1 s total compute, single Python pass (the ftab rebuilds
             49.9 s at n = 23 + 118.7 s at n = 24 through the BANKED
             instrument are the largest line items; the brute batch —
             measured FIRST at the prime, 3.5 s for one pass to s = 10
             over 2,842,226 combos — ran ~25 s across the 18 cells; the
             gate passes ~2 s each at n = 24).  Zero new enumeration:
             no census, no carrier search, no new candidates — the
             attainer set is Run 917's, banked; the ftab rebuilds are
             the banked f itself.  The lean queue was NEVER touched
             (lean.exe PID 11012 live throughout; one lean at a time
             preserved; the certification of the four new (n, s) cells
             rides the ALREADY-STAGED Q71ScaledN23/N24 instances whose
             emitted budget 19 dominates both new budgets).
PRIOR CASE:  Run 917/Q71B (the attainers in hand: k(23) = 20 EXACT,
             k(24) = 21 EXACT, the six s = 8 killing receipts, the staged
             N20–N24 emission) is the controlling case; Run 912/Q71 (the
             same demonstration shape at s = 8, widths 20–22); Run
             882/877 (the receipt shape: min_hit ≥ s+1 across the merged
             w-diverse cells, brute None, 0 gate-certifying cubes within
             the budget); Run 884/Q38 (the gate keying); Run 908/Q66 (the
             range theorem: the permission is NECESSARY NOT SUFFICIENT).
             The Q66/Q61 refuter family governed the pass: the two abort
             logs are the standard WORKING (the anchor table refused to
             certify an unbanked cell silently; the composer bug was
             caught on read-back and the pass re-run — no number in this
             file stands on the buggy verdict line).
ANALOGUE:    Run 917's aborted first attempt (`q71b_ladder_
             20261208_160747.log`, kept): the same refuter shape — an
             anchor assert refusing a mis-composed instrument call — and
             the same lesson: the certified-cell standard's asserts are
             the pass's own immune system.  The staged-certification
             structure (evidence here, kernel behind the queue) is the
             Q71 split's declared shape (POSE 1 = the evidence half).
LIMIT:       The evidence half is COMPLETE at (24, 10); the CERTIFIED
             tier stops where the kernel lane stops: the four new cells
             (23, 9), (23, 10), (24, 9), (24, 10) are STAGED, not
             built — one lean at a time, strictly behind the queue (the
             tau-pilot's build owns the machine; the Q54 build law ~36–41
             s/window, Run 890).  The census edge does not move: the
             attainer set is banked, maxI = 20 at both widths, the
             ceiling carriers unchanged.  R(24) = 10 is the width's
             demonstrated reach; R(25) = ? is the NEXT pose's territory
             (the range theorem's ceiling at 25 is 11, but k(25) is NOT
             measured — nothing banked reaches it; the ~2.02x census law
             prices the next layer-A at ~1,860 s and the killing-evidence
             brute families scale by another ~2.2x at s = 10).
```

---

## THE REFUTER (FROZEN — carried verbatim from the pose)

THE CERTIFIED-CELL STANDARD CARRIES: the evidence must come from the
banked f through the banked machinery (the killing_receipts composition
verbatim); a budget claimed from the tau arithmetic alone without the
brute-none receipt is the GUESS, not the evidence; AND the range theorem's
permission is NECESSARY NOT SUFFICIENT — the killing evidence is the
sufficiency test (the Run 912 shape: the cell came through the census +
the killing evidence, NOT the projection).

The pass implements the refuter as an ANCHOR GATE: every instrument run
first reproduces the banked s = 8 receipts BYTE-EQUAL (tau, tau_witness,
min_hit = 9, brute None over 880,970 / 1,271,626 cubes, min_gates,
min_gw, gate_budgeted = 0) at all six banked receipt carriers AND their
three merged f = 1 cells, or the script ABORTS. It aborted TWICE (the two
kept logs — the anchor table was being consulted unconditionally for a
lift cell Run 917 never receipted; the standard refused). The new s = 9/10
columns are read off the SAME passes (the declared additive extension:
the brute one-pass-to-10 with per-k counters — best = the minimum k with
a hit over one pass, so `best is None` ⟺ brute(s) = None at EVERY
s ≤ 10 exactly as the verbatim per-budget pass; the gate counters per
budget — the gates value is budget-independent — the same iteration
order, the same predicates). The one verdict-composer bug
(`brute_cubes[s] == brute_cubes[10]`) was caught on read-back of the
163858 pass and corrected to the exact predicate; the final pass's
instrument columns are identical to the buggy pass's — only the verdict
line changed.

## THE WIT-LAW ARITHMETIC (CHECKED BEFORE RUNNING, per the pose)

The covering lemma's budget predicate: a certifier of size ≤ s has
wit ≤ s; every hitting witness meets ALL the minimal masks; the minimum
witness size is tau (the gate instrument's min_gw confirms it — banked
min_gw = tau at every banked cell). The read-count bound: a certifier of
size ≤ 10 has wit ≤ 10 < 20 = the prime's structure count (the packing =
the 20 singletons). Banked wit law: min_gw 18–21 and tau 18–21 across all
six receipts and cells — ALL exceed s = 10. BOTH predicates (the tau lane
and the packing lane) predicted the killing at s = 9 and s = 10 WITH
ROOM, at every candidate, BEFORE any new number was run. The pass below
was the SUFFICIENCY test: the brute-none and gate-zero receipts, not the
projection. The prediction held everywhere — no candidate came within
eight cubes-gates of either budget (the banked s = 8 room carried: the
minimum witness is 18 at the tightest cell vs the budget 10).

## THE EVIDENCE PER CANDIDATE (the killing_receipts composition verbatim)

Profiles FIRST (the banked f, fresh): every one of the 11 attainer
profiles re-derived through `fast_profile` verbatim and asserted equal to
the banked slim profile (s1, nu = s1 + H, H, n_minimal, the contrastive
set, the multi family); nu cross-checked by the banked exact DFS engine
(dfs_max_packing, q62_beyond.py verbatim) — 18–21 == nu at 18/18 targets.
The merged cells: the zero-pad lifts at w = 24 — the three BANKED cells
byte-equal to their banked cell profiles, plus FOUR NEW f = 1 lifts (the
attainers outside Run 917's receipt cap; f = 1 proved by the accept
anchor, profiles exact, DFS-crosschecked): 101110111011111100010000
(s1 18, nu 18), 110101110111100010000100 (s1 19, nu 20),
110101111101000000010000 (s1 18, nu 19), 101110111111011100010000
(s1 18, nu 18). The n = 24 candidates' lifts need w = 25/26 — NO ftab
banked there, cells = [] exactly as the banked receipts state.

The receipts (every column = the verbatim instrument; the s = 8 column
anchored byte-equal to the banked receipts before the new columns were
read; brute cubes = the combinations examined within the budget):

| # | n | carrier | tau | s=8 anchor | s=9: min_hit / brute cubes / gates≤9 | s=10: min_hit / brute cubes / gates≤10 | verdicts |
|---|---|---------|-----|------------|--------------------------------------|----------------------------------------|----------|
| 1 | 23 | `10111011101110011100010` PRIME | 20 | byte-equal (brute None/880,970; gates min 28 wit 20, 0≤8) | 10 / None over 1,698,160 / 0 | 11 / None over 2,842,226 / 0 | HOLDS, HOLDS |
| 2 | 23 | `10111011101110011101000` | 19 | byte-equal (brute None/880,970; gates min 27 wit 19, 0≤8) | 10 / None over 1,698,160 / 0 | 11 / None over 2,842,226 / 0 | HOLDS, HOLDS |
| 3 | 23 | `10111011101111110000010` | 19 | byte-equal (brute None/880,970; gates min 27 wit 19, 0≤8) | 10 / None over 1,698,160 / 0 | 11 / None over 2,842,226 / 0 | HOLDS, HOLDS |
| 4 | 23 | `10111011101111110001000` | 19 NEW | — (receipts new) | 10 / None over 1,698,160 / 0 | 11 / None over 2,842,226 / 0 | HOLDS, HOLDS |
| 5 | 23 | `11010111011110001000010` | 20 NEW | — | 10 / None over 1,698,160 / 0 | 11 / None over 2,842,226 / 0 | HOLDS, HOLDS |
| 6 | 23 | `11010111110100000001000` | 20 NEW | — | 10 / None over 1,698,160 / 0 | 11 / None over 2,842,226 / 0 | HOLDS, HOLDS |
| 7 | 23 | `10111011111101110001000` | 18 NEW | — | 10 / None over 1,698,160 / 0 | 11 / None over 2,842,226 / 0 | HOLDS, HOLDS |
| 8 | 24 | `101110111011100111000100` FIRST-MEASURED | 20 | byte-equal (brute None/1,271,626; gates min 28 wit 20, 0≤8) | 10 / None over 2,579,130 / 0 | 11 / None over 4,540,386 / 0 | HOLDS, HOLDS |
| 9 | 24 | `101110111011100111000101` | 20 | byte-equal (brute None/1,271,626; gates min 28 wit 20, 0≤8) | 10 / None over 2,579,130 / 0 | 11 / None over 4,540,386 / 0 | HOLDS, HOLDS |
| 10 | 24 | `110101110111100111000010` CEILING | 21 | byte-equal (brute None/1,271,626; gates min 29 wit 21, 0≤8) | 10 / None over 2,579,130 / 0 | 11 / None over 4,540,386 / 0 | HOLDS, HOLDS |
| 11 | 24 | `101110111011100111011010` | 20 NEW | — | 10 / None over 2,579,130 / 0 | 11 / None over 4,540,386 / 0 | HOLDS, HOLDS |

The MERGED w-DIVERSE CELLS (the killing must hold across them — it does,
7/7 f = 1 lifts): the three banked lifts byte-equal at s = 8 (tauship:
20 / 18 / 19; brute None over 1,271,626; gates min 28/25/27, wit
20/18/19, 0 within 8) hold at s = 9 (min_hit 10, brute None, 0 gates) and
s = 10 (min_hit 11, brute None, 0 gates); the FOUR NEW lifts (taus 18,
20, 19, 18; receipts fresh at all budgets) hold identically. Zero
exceptions across base × cell × budget: 18 cells × 2 new budgets, all
clean.

The tau receipts for the five previously-unreceipted attainers (the
tau_split equivalent, anchored at the six banked carriers this pass):
`10111011101111110001000` tau 19 (witness = the 19 singletons);
`11010111011110001000010` tau 20 (the 19 singles + position 0 of the one
multi [0,1]); `11010111110100000001000` tau 20 (same shape);
`10111011111101110001000` tau 18 (the 18 singletons); 
`101110111011100111011010` tau 20 (the 19 singles + position 7 of the
multi [7,20]).

## THE VERDICT PER CANDIDATE

**The killing holds at s = 9 on ALL ELEVEN attainers (7/7 at n = 23, 4/4
at n = 24), and at s = 10 on ALL ELEVEN.** No failing budget exists at
any candidate — the pose's "exact failing budget per candidate" column is
EMPTY. The s = 9 receipts at n = 23/24 and the s = 10 receipts at n = 24
are the three legs the certified-cell standard demands (min_hit ≥ s+1;
brute-none; 0 gate-certifying cubes), each from the banked f through the
banked machinery, each anchored at s = 8 first.

## THE DEMONSTRATED PAIR UPDATE

**THE DEMONSTRATED PAIR UPDATES: (24, 8) → (24, 10)\*.** The certified
tier climbs INSIDE THE CENSUS EDGE — the strongest form of the scaling
row the wrap can carry. Per-width: the reach at n = 23 is s = 10
demonstrated (7/7) and the reach at n = 24 is s = 10 demonstrated (4/4);
the pair (23, 9) and (24, 10) are the range theorem's own reaches
DEMONSTRATED, and s = 10 at n = 23 additionally demonstrated (within the
theorem's ceiling 10). THE ASTERISK: the kernel certification is STAGED —
the evidence half is complete, the Q54 emitter's extension to the s = 9/10
instances is declared, and the builds wait ONE at a time behind the
strict lean queue.

## THE RANGE THEOREM'S REACH NOTE

The banked rows (Run 917, consumed): R(23) = 9 ≤ ceiling 10; R(24) = 10 ≤
ceiling 11 — the range theorem PERMITS s = 9 at n = 23 and s = 10 at
n = 24 EXACTLY. The killing evidence at those budgets is the theorem's
corollary DEMONSTRATED — the same demonstration shape Run 912 banked at
s = 8. The permission was necessary (the refuter: a budget beyond the
ceiling would be uncertifiable at the keyed demand 2s+1); the receipts
are the sufficiency. The reach ladder now reads: R(20) = 8, R(21) = 9,
R(22) = 9, R(23) = 9, R(24) = 10 — and the DEMONSTRATED reaches now match
at the top two rungs exactly.

## THE STAGED CERTIFICATION PLAN PER NEW (n, s) CELL

| cell | staged instance | emitted budget | covers | build (ONE lean at a time, behind the queue) |
|------|-----------------|----------------|--------|------------------------------------------------|
| (23, 9) | Q71ScaledN23 (already staged, Run 917) | 19 | 19 ≥ 9: the covering kills every certifier with \|wit\| ≤ 19 | `lake env lean -M 32768 LeanReceipts\Q71ScaledN23Check.lean` |
| (23, 10) | Q71ScaledN23 | 19 | 19 ≥ 10 | same line as (23, 9) |
| (24, 9) | Q71ScaledN24 (already staged, Run 917) | 19 | 19 ≥ 9 | `lake env lean -M 32768 LeanReceipts\Q71ScaledN24Check.lean` |
| (24, 10) | Q71ScaledN24 | 19 | 19 ≥ 10 | same line as (24, 9) |

The Q54 emitter's extension to the s = 9/10 instances: the staged
instances' budget = k − 1 = 19 ALREADY carries both new budgets — the
certification of (23, 9), (23, 10), (24, 9), (24, 10) rides the EXISTING
staged N23/N24 builds exactly as they stand (the files in
`Temp\opencode\q71_stage\`, the plan `q71_stage\q71_build_plan.txt`
covering N20..N24). The extension (per-cell s = 9/10 NAMED instances,
budget 10) is DECLARED, files NOT re-emitted, NO BUILD FIRED — the crash
guard held: the tau-pilot's lean.exe (PID 11012) was live at pass start
and throughout; ONE lean at a time preserved. The build order stays the
staged plan's: N20, N21, N22, N23, N24, each `lake env lean -M 32768`,
each timed (`q71_cert_N*.log`), then the axiom audit (expected all ≤
[propext, Classical.choice, Quot.sound], no sorryAx).

## WHAT THE WRAP'S SCALING ROW NOW CARRIES

The scaling row's demonstrated form is now **(24, 10)\***: at the census
edge's top width, the killing evidence — min_hit ≥ s+1, brute-none over
the minimal diffs, 0 gate-certifying cubes within the budget, across the
merged w-diverse cells — is banked at s = 10 = R(24) EXACTLY, with the
certification staged on the already-emitted instances. The row reads:
the range theorem's reach is demonstrated hand-in-hand with the census at
every width the census has measured (k exact through 24; the killing
evidence at s = R(n) exact at 23–24, at s = 8 everywhere below). The row
does NOT carry: any claim past the census edge (n ≥ 25 unmeasured), any
P=NP or P!=NP content (s = 9 and s = 10 are CONSTANTS — the
demonstration is about the range theorem's reach, the filters remain
filters), or a kernel-green cell (the four new cells are STAGED — the
next lean lane clears them one build at a time).

The evidence half of the Q71 split is COMPLETE. Circle.
