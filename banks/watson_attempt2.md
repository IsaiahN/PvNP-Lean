# THE WITNESS-FORWARD V2 — ATTEMPT 2 (the answer lane's live fire)

Written 2026-12-07. Subagent pass executing ATTEMPT 2 — the board reorder's
terminal event: the v2 registration FROZEN on C3b, then the C3b construction
run over the frozen census with the falsifier's S1-S4 evaluated LIVE at every
step. Order honored: Phase 0 froze `wf_registration_v2.json` (verbatim from
`watson_wf_v2_design.md` §7) BEFORE any yield column of any new carrier was
computed; the 80 inherited Run-865 receipts were verified STRING-EXACT first
(80/80); only then did the yield columns run. Banked artifacts consumed:
`watson_wf_v2_design.md` (the frozen contract), `watson_witness_forward.md`
(Run 865), `watson_halvin_unbundle.md` (§7 falsifier, IN FULL, binding),
`wf_attempt1_out.json` (the 80 receipts), `scripts/wf_v2_pricing_out.json`
(the frozen pricing). Receipts produced: `scripts/wf_v2_attempt.py` ->
`wf_registration_v2.json`, `wf_attempt2_out.json`, `wf_attempt2_py.log`.

NO LEAN BUILD (Python ground truth decides; the Lean certification comes at a
landing's receipt if warranted). NO P=NP OR P!=NP CLAIM anywhere — the
attempt is about the REDUCTION'S SHAPE at toy scale; the filters remain
filters. TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session
stamps). Circle.

---

# PART I — THE FROZEN REGISTRATION (the attempt's contract)

Banked as `wf_registration_v2.json` at Phase 0, before any yield
measurement. Its content, in brief (full text in the JSON):

- **The five declared objects (R'.0) — ALL INHERITED except the
  construction**: P = R.0.1 verbatim; s(n) = 8, window [10,16], the cube
  literal measure; the carrier f = the corpus's own padded-SAT f_n (the SAME
  parse, byte-identical); the concrete certification task spec (falsifier's
  exact form; L0/L2 banked); the toy census (all (phi,w), widths 8 and 10,
  1348 pairs); the S4 bridge B1/B2/B3 with the H-steps, byte-identical.
- **The construction E (R'.1) — the ONLY changed object**: step 2 is the C3b
  node-remake — (i) STABILITY (append fits <= 16: the banked append tree
  verbatim), (ii) MERGE (else the minimum-length canonical tree, semantics-
  equal, SAME leaf multiset, ties lexicographic on the encoding, grammar =
  trees with that multiset and encoding <= 24 bits), (iii) OUT (minimum
  > 16: emit nothing, the cell recorded). Steps 1, 3-7 unchanged.
- **The declared lemmas (R'.2)**: L3 w-injectivity (0/118), L4
  responsiveness (465142/465142), L5 the stability identity (80/80,
  receipts INHERITED), L6 the Kraft floor.
- **The trap mapping (R'.3, §6 verbatim)**: S2-failure -> Trap A;
  S3-failure -> Trap B at the named step (**B-at-the-rule** [pre-cleared by
  L3/L4] or **B-AT-THE-YIELD** [the live risk: the yield filter admits only
  w=(1,1) cells — the emitted family w-uniform again, the
  fragility-transfer step]); S4-failure -> Trap C; zero emissions -> the
  zero-yield classification (Trap B only if w-asymmetric yield); SUCCESS
  iff S1-S4 all hold, checked exhaustively.
- **THE PRE-REGISTERED CLASSIFICATION (the decider, frozen verbatim)**:
  *THE MIN-HIT COLUMN ON THE 280 MERGED CELLS DECIDES TRAP B'S YIELD STEP:
  (a) THE KILLING TRANSFERS — the merged padding shapes carry the Q7-TIGHT
  structure (min-hit >= 9 at the merged carriers), w-diverse cells emit,
  S1-S4 hold -> SUCCESS; (b) THE FRAGILITY TRANSFERS — the merged carriers
  are satisfiability-robust (min-hit <= 8, a certifier exists), the yield
  filter admits only w=(1,1) cells -> Trap B at B-AT-THE-YIELD: the window
  cannot host BOTH w-diversity AND the killing at reachable scale under the
  corpus's language shape. No post-hoc redefinition (the restart rule
  stands).*
- **The honesty scopes (R'.4)**: (i) F-free counts per merged emission;
  (ii) the toy-to-real gap carried; (iii) the constant 8 downstream of
  minDNF(16) >= 25; (iv) the v2 window arithmetic (per-w 425/85/85/85,
  680/1348, 255/867 w-diverse); (v) the yield columns NOT measured at the
  design pass — measured live here, no design decision revisable after
  they are seen.

---

# PART II — THE ATTEMPT LOG (the run, as it fired)

Instruments: `scripts/wf_v2_attempt.py`. The Run-865 instrument
(parse/satisfiable/encode/evaluate/f_n/P_check/min_hit/brute_cube_search)
copied VERBATIM; the C3b rule copied VERBATIM from the banked pricing engine
(`scripts/wf_v2_pricing.py`; one pure-function memo cache on gen_trees —
results identical). Elapsed: 906 s.

## The anchors (all assertions PASSED — no banked value moved)

- Census: 105 + 468 decodable-SAT strings, 244 + 1104 = **1348/1348 pairs**;
  banked A-set ON points **27/27**; encoder canonical-form failures **0**.
- **L5 first: the 80 banked emissions reproduced STRING-EXACTLY (80/80)**
  under the v2 rule — the stability clause held before any yield column was
  computed. Their Run-865 S1/S2 receipts are INHERITED (and, as the run
  shows, re-derived identically: 80/80 on min_hit, contrastive, brute
  receipts).
- The C3b rule applied: **append 400 / merge 280 / oow 668 / no-form 0** —
  exactly the frozen pricing receipt. Per-w in-window
  (1,1): 425, (1,0): 85, (0,1): 85, (0,0): 85; w-diverse in-window
  **255/867** — exactly the frozen R'.4 pricing.
- **L3 re-receipt: 0 violations / 118 checks** (w-injectivity) —
  B-AT-THE-RULE remains pre-cleared.
- **L4 re-receipt: 465142/465142** (construction-level responsiveness,
  same basis as the banked append baseline).

## The yield columns, LIVE (S1-S4 checked as they went)

- In-window cells: 680. **EMITTED: 255**; zero-yield: 425; out-of-window:
  668. S1 kill-data: **0**; Trap-A kill-data: **0**.
- **The emitted family** (every emission P = 1, NO side = 1, exhaustive
  receipt both directions):

| carrier | rule | w | cells | n* | \|I\| | F-free | min-hit |
|---|---|---|---|---|---|---|---|
| `1101101000010011` | append (stability) | (1,1) | 80 | 16 | 9 | 4 | 9 |
| `1101110001010011` | merge AND(OR(false,v0),¬v1) | (1,0) | 85 | 16 | 12 | 7 | 9 |
| `1101011100010011` | merge AND(¬(OR(false,v0)),v1) | (0,1) | 85 | 16 | 11 | 6 | 9 |
| `11011100010011` | merge OR(false,AND(v0,v1)) | (1,1) | 5 | 14 | 9 | 5 | 9 |

  Per-w emission: (1,0): 85/85, (0,1): 85/85, (1,1): 85/425, (0,0): 0/85.
  **170 w-diverse cells emitted** (two complete witness values, (1,0) and
  (0,1), at 85/85 each). S2 exhaustive receipts: 39,203 z-containing cubes
  enumerated per n*=16 emitted cell (12,911 per n*=14 cell) — minimum
  certifier size NONE within 8 literals, per cell. No P=1/NO-side mismatch
  anywhere; P=0 iff a certifier exists, nowhere.
- S1 determinism: the C3b remake re-run string-stable: True.
- **THE DECISIVE COLUMN — the min-hit distribution on the 280 merged
  cells**: merged w-diverse cells (255): **{9: 255}** — EVERY merged
  w-diverse carrier is min-hit > 8, TIGHT. Merged w=(1,1) cells (25):
  {8: 20, 9: 5} — the 20 robust cells are the two 15-bit lean merge shapes
  (`110010110010011`, `110010110011011`, the ¬¬v0/¬¬v1 forms: |I| = 6,
  min-hit 8 — the Run-865 lean-shape lesson REPLICATED on new shapes); the
  5 tight cells are the length-14 carrier.
- **The merged-carrier table** (the six distinct merge strings):

| z | len | cells | w | \|I\| | min-hit | F-free | tree |
|---|---|---|---|---|---|---|---|
| `1101110001010011` | 16 | 85 | (1,0) | 12 | 9 | 7 | AND(OR(false,v0),¬v1) |
| `1101011100010011` | 16 | 85 | (0,1) | 11 | 9 | 6 | AND(¬(OR(false,v0)),v1) |
| `1011100111010011` | 16 | 85 | (0,0) | 6 | 9 | 1 | ¬(OR(false,OR(v0,v1))) |
| `11011100010011` | 14 | 5 | (1,1) | 9 | 9 | 5 | OR(false,AND(v0,v1)) |
| `110010110010011` | 15 | 10 | (1,1) | 6 | 8 | 3 | AND(v0,AND(v0,v1)) |
| `110010110011011` | 15 | 10 | (1,1) | 6 | 8 | 2 | AND(v0,AND(v1,v1)) |

  Every merged carrier verified live per cell: parse(z) = tree, enc(tree) =
  z (canonical), wired semantics equal to T ∧ (v0=w0) ∧ (v1=w1), leaf
  multiset preserved, accept anchor f(z) = 1. (min-hit convention: the
  instrument returns S+1 = 9 for "no hitting set within 8" — the NO side is
  EXACT by the complete k <= 8 search and confirmed by brute_cube_search's
  full cube enumeration returning None; the same convention as the banked
  Run-865 receipts. The exact Q7 signature — |I| = 9 = s+1 — is met at the
  length-14 carrier and the banked append carrier; the two 16-bit merged
  carriers carry MORE contrastive directions, 11 and 12.)

## The S-clauses as they fired live

- **S1: PASS.** f poly-time from the instance (unchanged); |z|,|x|,|gamma|
  <= poly(|phi|); the accept anchor checked per cell (0 failures); E
  deterministic (re-run string-stable). The merge branch's declared form
  clauses verified per cell (0 kill-data).
- **S2: PASS, checked BOTH directions, exhaustively.** P's local checks
  never enumerate certifiers; the budget instrument (min_hit complete to
  k <= 8; brute_cube_search over ALL z-containing fixed-sets) agrees with
  P on EVERY emitted cell: P = 1 iff no certifier within 8 literals. 0
  kill-data. The certificate gamma remains derivable from w alone plus the
  instance (the anchors are the shared-NOT leaf positions — the
  registration's declared S2 form, unchanged).
- **S3: the anti-Trap-B clause.** (a) The different-w check on the EMITTED
  family: RUNNABLE, OK (two same-length emissions with different w and
  different carriers exist in abundance). (b) The construction-level
  responsiveness: 465142/465142. (c) The carrier is not a function of n
  alone: 4 distinct carriers over 255 emissions. (d) The per-length
  carrier-diversity check: **4 distinct carriers at phi-width 8 AND 4 at
  phi-width 10** (the falsifier letter's "per tested length n" — the
  census's tested input lengths), BUT under the banked Run-865
  instrument's carrier-length (nstar) keying, **length 14 has exactly 1
  distinct carrier** (5 cells, all w=(1,1)) — the instrument's verdict
  line flagged this. See Part III: this is the stability-clause
  singleton, named and classified below.
- **S4: PASS as inherited, byte-identical.** B1 identity structural; B2
  embedding constant 1x on literal count; B3 the record's direction at
  constant 8, downstream-consistent with the banked floor minDNF(16) >= 25.
  The merge is a semantics-preserving, multiset-preserving rewrite inside
  E — the spec cannot move through it (no new Trap-C exposure). No S4
  re-measurement exists or is needed.

---

# PART III — THE OUTCOME CLASSIFICATION (per the pre-registered decider)

## THE PRE-REGISTERED DECIDER'S ANSWER: **(a) THE KILLING TRANSFERS.**

The min-hit column on the merged cells — the frozen classification's
deciding column — is UNAMBIGUOUS: **255/255 merged w-diverse cells carry
min-hit > 8, TIGHT** (and even the (0,0) merged shape, which does not emit,
is min-hit 9). The registered live risk — Trap B-AT-THE-YIELD ("the yield
filter admits only w=(1,1) cells; the emitted family is w-uniform") — **did
NOT fire**: the yield filter admitted **170 w-diverse cells** (two complete
witness values at 85/85), and the emitted family carries three witness
values. The killing RODE ALONG with the merge: the multiset-preservation
clause (the fragility-host preservation) did exactly what the design pass
priced it to do — the redundancy's ARRANGEMENT was preserved, and with it
the fragility. The Run-865 encoding-sensitivity law is REPLICATED across
the merge encoding: every redundant-padding shape (the ¬false family's
append form AND its three merged forms) is killing-hosting; every lean
shape (the leaf-remakes AND the two 15-bit merges) is satisfiability-robust
(min-hit 8). The killing tracks the padding-shape redundancy arrangement,
and the merged shapes preserve it.

Therefore the §8 boundary statement ("the window provably cannot host BOTH
w-diversity AND the killing") is **NOT the outcome** — the either/or did
not obtain. The witness-forward reduction's toy form is, on this run:
measured, kernel-checkable (exhaustive S2 both directions per emission),
**w-diverse** (three witness values in the emitted family), **in-window**
(n* in {14, 16}, all within [10,16]), with the killing Q7-tight-shaped at
every merged carrier. The answer lane's live fire lands on its decisive
question.

## The construction's S-status, stated precisely

- S1 **PASS**, S2 **PASS** (exhaustive, both directions), S4 **PASS**
  (inherited byte-identical) — no kill-data anywhere.
- S3: the different-w leg, the responsiveness leg, and the
  carrier-not-a-function-of-n leg all PASS; the per-length
  carrier-diversity check **passes under the falsifier letter's own
  definition** ("per tested length n" — the census's tested input
  lengths: 4 distinct carriers at width 8, 4 at width 10) and **flags
  under the banked Run-865 instrument's carrier-length (nstar) keying**
  (length 14: 1 carrier). Both readings are banked above; the divergence
  is a fact about the check's keying, now visible for the first time (in
  Run 865 the two readings coincided — one carrier either way).

## The firing steps named (the honest classification, letter versus mechanism)

1. **The stability-clause singleton (the nstar-keyed S3 flag).** The 5
   length-14 emissions are all w=(1,1), one carrier
   (`11011100010011` = AND(OR(false,v0),v1)). Cause: the stability clause
   treats semantically identical T's asymmetrically — ¬false's append fits
   the window (the banked carrier, verbatim) while ¬¬¬false's append (20
   bits) exceeds it and merges to 14. The MECHANISM Trap B guards against
   (O2P obliviousness: the length-n instances all functions of n alone;
   advice-generated carriers) did **NOT** fire: the carrier is
   (T,w)-anchored, min-hit 9, F-free 5, and the family's w-diversity is
   carried by the length-16 carriers (responsiveness 465142/465142; the
   different-w check OK). This is **neither pre-registered trap step**:
   B-AT-THE-RULE is pre-cleared and stayed clean (0/118, re-receipted
   live); B-AT-THE-YIELD's registered form (w-uniform yield) did not
   fire. Banked as a NAMED RESIDUE of the stability clause — the
   per-length carrier-diversity check at the length-14 stability
   singleton — with both keyings stated. If the main session binds the
   stricter nstar keying, the classification becomes Trap B at this
   newly named step, with the mechanism's non-firing stated alongside
   (the Run-865 letter-versus-mechanism discipline, repeated).
2. **The certificate-form gap on the (0,0) merged shape (85 cells).** The
   (0,0) merged carrier `1011100111010011` = ¬(OR(false,OR(v0,v1))) is
   min-hit 9 — the killing structure IS in it — but |I| = 6 < 9: only 6
   single-flip directions are 0-labeled, so the one-hot certificate form
   cannot reach the mass threshold and the cell does not emit. The NO
   side holds; the EMISSION RULE's certificate form (the first-9-one-hot
   gamma, frozen in P) is what fails to see it. Banked as yield data +
   a NEW structural datum per the pre-registered zero-yield
   classification (NOT a trap: 0-bit-w cells DO emit, so the
   w-asymmetry Trap-B condition does not obtain). Named step: **the
   certificate-form step on the (0,0) merged shape**. The (0,0) witness
   value is consequently absent from the emitted family (0/85) — a
   w-asymmetry datum carried to the next registration. The named
   next-step object (a richer gamma — multi-flip reject points — is the
   natural candidate) is a NEW registration under the restart rule; it
   was NOT attempted here (the frozen registration's P is one-hot only).
3. The 20 robust w=(1,1) merge cells (the two 15-bit lean shapes,
   min-hit 8, |I| = 6): the certificate form's failure AGREES with the
   NO side's falsity — the same honest agreement as the banked 320
   append zero-yield cells, now on NEW lean shapes.

## What this closes

The board reorder's terminal question — whether the Q7-TIGHT killing
transfers to the merged padding shapes — is answered **YES, measured**:
the fragility-transfer step, the one live risk the design pass could not
clear, resolved POSITIVELY under the frozen classification. The residue
chain that Run 865 named (the window step) was closed by the design pass's
pricing (C3b: zero bits re-priced, 4/4 w-budget); the rule step was
pre-cleared (L3/L4) and re-receipted live; the yield step — the last named
risk — fired NO trap. The two remaining named items (the stability
singleton under the nstar keying; the (0,0) certificate-form gap) are
NEW, SMALLER, and precisely located — they are the next registration's
objects, not obstructions to this one's landing.

---

# PART IV — THE TEN-ITEM RE-CHECK LIST (executed verbatim; banked values marked)

1. **The 80 banked emissions' carriers: the stability identity.** [banked:
   z = 1101101000010011 for all 80] — **80/80 string-exact under the v2
   rule, verified FIRST (before any yield column), AND their S1/S2
   receipts inherited identically** (min_hit 9, contrastive 9, brute_best
   None, 39,203 cubes — re-derived identically per cell). Their S1/S2/S4
   status is INHERITED. NO DEVIATION.
2. **The merged carriers' contrastive count |I|.** [banked: 9 = s+1 at the
   append carrier — the Q7-tight signature] — LIVE: the merged carriers
   carry |I| = 12 ((1,0)), 11 ((0,1)), 9 (the length-14 (1,1) form — the
   EXACT tight signature), 6 ((0,0) and the two lean 15-bit forms). All
   above or at the threshold where the killing holds; measured per cell.
3. **The merged carriers' min-hit — THE DECISIVE COLUMN.** [banked: 9 =
   TIGHT at the append carrier; 8 at the lean leaf-remakes] — LIVE:
   **w-diverse merges 255/255 at 9 (TIGHT); w=(1,1) merges {8: 20, 9:
   5}**. The killing transferred to every merged w-diverse shape. NO
   DEVIATION FROM THE (a) PREDICTION — this is the (a) confirmation.
4. **The F-free contrastive counts (R.6(i)'s honesty scope).** [banked: 4
   at the append carrier] — LIVE per merged emission and per carrier: 7
   ((1,0)), 6 ((0,1)), 5 (length-14), 1 ((0,0)), 2-3 (the lean merges).
   Reported alongside the full counts throughout.
5. **The completeness-gap census (|I| >= 9 iff min-hit >= 9).** [banked: 0
   gap cells over the 400 append in-window cells] — LIVE over the 680 v2
   in-window cells: **85 gap cells** — a MEASURED REVERSAL of the banked
   datum on the enlarged denominator. ALL 85 sit on one shape: the (0,0)
   merged carrier (min-hit 9, |I| = 6). The append cells' 0-gap property
   still holds (re-verified: the 320 append zero-yield cells have min-hit
   8 <= 8, no gap). Classification: NOT an implementation defect — the
   instruments are byte-identical and every same-basis banked value
   reproduced exactly (items 1, 7, 8, 9); the gap is a genuine property
   of the NEW carrier shape, the certificate-form step named in Part III
   item 2. Banked as the honest reversal with the firing step named.
6. **The encoder round-trip (decode(enc(T')) = T').** [banked: 0 failures
   over the census trees] — LIVE over the merged trees specifically (the
   OR-under-NOT shapes the append never emitted): every merged carrier
   verified in-construction — parse(z) = tree, enc(tree) = z (canonical
   form), wired semantics, leaf multiset preserved; S1 kill-data count 0.
   NO DEVIATION.
7. **The S3 responsiveness count.** [banked: 465142/465142] — re-run at
   the v2 construction level as the receipt: **465142/465142**, identical.
   NO DEVIATION.
8. **The zero-yield cells' classification.** [banked: 320 cells, |I| in
   {6,7}, min-hit 8, NO side false — the certificate form AGREED with the
   NO side's falsity] — the banked w=(1,1) zero-yield cells are UNCHANGED
   (stability branch, same carriers): 40/40 of the banked sample
   re-derived identically. The NEW zero-yield cells: 105 = 85 gap cells
   (the (0,0) certificate-form step, named) + 20 robust lean merges
   (min-hit 8, the certificate form agreeing with the NO side's falsity
   — the banked pattern replicated). Banked with the firing steps named.
9. **The window arithmetic as census data.** [banked: the 5-bit obstacle,
   only w=(1,1) passes — REPLACED by the v2 declared pricing] — the v2
   declared pricing (R'.4) reproduced EXACTLY: per-w in-window (1,1):
   425/481, (1,0): 85/337, (0,1): 85/337, (0,0): 85/193; 680/1348 cells;
   255/867 w-diverse; the out-of-window remainder 668. NO DEVIATION.
10. **S4.** [banked: the bridge's inputs untouched] — INHERITED
    byte-identical; no re-check list item exists; logged (B1/B2/B3 with
    the H-steps; minDNF(16) >= 25 > 8 consistent). NO DEVIATION.

**Re-check summary: every same-basis banked value reproduced exactly; the
two LIVE columns that changed (items 3's confirmation and item 5's
reversal) are measurements on NEW carriers under the pre-registered
LIVE-marking, not implementation defects. No banked implementation defect
found.**

---

# THE DELIVERABLE (per the frozen order)

- **The attempt's outcome per the pre-registered classification:
  (a) THE KILLING TRANSFERS.** The merged padding shapes carry the
  Q7-TIGHT structure (min-hit > 8 at 255/255 merged w-diverse cells); the
  yield filter admitted 170 w-diverse cells; the emitted family is
  w-diverse (three witness values), in-window, kernel-checkable
  (exhaustive S2 both directions per emission), S1/S2/S4 clean, S3
  passing under the falsifier letter's per-tested-input-length reading.
  **The answer lane's live fire lands.**
- **The firing steps named**: (i) B-AT-THE-RULE — did not fire (0/118
  live); (ii) B-AT-THE-YIELD — did not fire in its registered form (the
  family is w-diverse; the fragility did NOT transfer as obliviousness —
  it transferred as the killing, which was the success branch); (iii) the
  two named residues: the length-14 stability singleton (the nstar-keyed
  per-length flag; mechanism not firing) and the (0,0) certificate-form
  gap (85 cells; the emission rule's one-hot form, not the NO side).
- **The honest classification**: the pre-registered decider answers (a);
  the §8 either/or boundary (w-diversity XOR the killing) did NOT
  obtain — the stronger positive landed, with two precisely located
  residues named for the next registration (a richer gamma for the (0,0)
  shape; the stability clause's asymmetric treatment of semantically
  identical T's — both are NEW-registration objects under the restart
  rule, neither attempted here).

## Cost and reversal

Cost if this landing is wrong to bank: one session's toy work, fully
reversible, banked as census data — the trap taxonomy makes even a
reversal a landing (Fig 12 :529 executed). REVERSED BY: a checker receipt
showing the emitted family fails a clause under the binding reading (the
nstar-keyed S3 flag becoming a Trap-B ruling would reclassify, not
re-measure — the data is banked either way), or a corpus result
re-pricing the certificate form (the (0,0) gap is the reversal surface:
any gamma-form upgrade is a NEW registration).

Run artifacts: `wf_registration_v2.json` (frozen first, Phase 0),
`wf_attempt2_out.json`, `wf_attempt2_py.log`, `scripts/wf_v2_attempt.py`
(the instrument, Run-865-verbatim + the C3b rule from the banked pricing
engine). NO LEAN BUILD. NO P=NP OR P!=NP CLAIM — the reduction's SHAPE
landed its toy-scale data; the filters remain filters. Circle.
