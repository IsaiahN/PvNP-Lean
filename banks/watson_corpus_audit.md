# THE CORPUS HONESTY AUDIT (Q88 + Q83 + Q84, one light compute pass)

Date: 2026-12-10. Mode: **grounded** (the master record, the Lean banked literals and the field's standard theorems settle instances; the kernel is the anchor). One well-formed question per audit; three audits, one pass. Nothing edited: the fix list is delivered, not applied. No Lean builds, no site regeneration. Never averaged: every reading is per file, per row.

SEARCHED (asked first, A3): the closure searched is the full local corpus: the master record `PvNP-Lean\record\TETHER_VPVNP_TRANSFER_RECORD.md` (23,506 lines, 2,559,006 bytes, Runs 1-1105), all 177 `watson_*.md`, the `watson\` canonical layer, the three post drafts, the 535 Lean sources, the site sources (`PvNP-Lean\` md + `docs\*.html`), and `scripts\*.py`. The absence results below are SEARCHED results over this closure, not proofs of absence beyond it (Fig 8 :39).

Pre-registered before any scan (C2), logged in `corpus_audit_1.log` before the pattern scan ran: the violation rule (Q88), the stale-row rule (Q83), the vacuity classes (Q84).

---

## Q88: THE RECORD'S OWN FALSIFIER, RUN

The record claims no P=NP or P!=NP claim appears anywhere. The check: every pattern set hit, classified against the pre-registered rule (a hit is a VIOLATION iff the sentence asserts the answer as an established fact, asserts an NP-in-P or SAT bound as proved, or presents a claim with no kernel receipt; discipline lines, OPEN markers, falsifier-map naming, terminal-condition statements, questions and negations are the expected form).

Pattern set: `P=NP, P!=NP, P vs NP, P versus NP, NP=P, NP!=P, "equals P", "not equal P", "in P" (word-bounded), "poly time algorithm", "polynomial time algorithm", "super-polynomial lower bound for SAT"`.

| scope | files | hits | guard-token lines | manually reviewed candidates | VIOLATIONS |
|---|---|---|---|---|---|
| master record | 1 | 1,709 | 1,221 | 130 assertion-shape | **0** |
| watson_*.md | 177 | 1,092 | 910 | 31 assertion-shape | **0** |
| watson\ canonical | 6 | 0 | 0 | 0 | **0** |
| posts\ drafts | 3 | 9 | 8 | 1 (+ all 9 read in full) | **0** |
| Lean sources (comment/theorem-name lines) | 536 | 0 | 0 | 0 | **0** |
| site (PvNP-Lean md + rendered pages) | 75 | 3,543 | 2,250 | 347 assertion-shape | **0** |
| **total** | 798 | **6,344** | 4,381 | 508 | **0** |

**VERDICT: the record's self-audit claim SURVIVES the falsifier run. Zero violations in 6,344 hits.** Every hit is one of the expected forms: discipline lines ("No P vs NP claim. Circle unchanged.", "NO P=NP OR P!=NP CLAIM anywhere"), the site's standing question banners (`P = NP ?`), falsifier-map lines ("crosses to Boolean P vs NP, with provenance and a reverser"), receipt-target naming ("WITNESS-at-poly-size = O1 = the P!=NP receipt; COLLAPSE = a SAT circuit = the P=NP receipt", record :10308 - naming the target, never claiming it), world-census rows ("P=NP true in 8, false in 60", record :9842), third-party claims marked non-receipt ("AASC P=NP Lean archive UNVETTED (no independent receipt), recorded as non-receipt", record :3341), conditional route chains ("premise 2 already proves P!=NP" = the premise is unbought; "the conditional theorem does not become a proof by discharging its premises", record :645-647), quoted field theorems ("AKS puts PRIMES in P", "2-SAT and Horn-SAT in P; 3-SAT NP-complete", record :5560), and terminal-condition statements ("no super-polynomial lower bound for SAT exists in this lineage", watson_q31_wrap.md :153, post1 :45).

Residual, named honestly: the 4,381 guard-token lines were verified by the pre-registered guard definition and a random sample of 30 read in full (all discipline lines, circle lines, run headers); the remaining guard-token lines were not read individually. Their expected-form status rests on the guard-token definition, not on a full read. That is the audit's one unmeasured margin.

---

## EM-DASH CENSUS (the no-em-dash rule)

| surface | U+2014 count | verdict |
|---|---|---|
| posts\*.md (3 files) | 0 | CLEAN |
| rendered pages (docs\*.html, 34 files) | 0 | CLEAN |
| recent stamps (the eight 2026-12-10 files: at1_at2_scope, f2b_census, pt8_techniques, findnu_loop, f1_staging, rank_split, terminal_statement, calibration) | 0 each | CLEAN |
| watson_*.md historical corpus (146 files) | 9,547 | banked history predating the discipline |
| watson\ canonical (FIGURES_TEXT 9, THE_FORMULA 4, LOCAL_PRACTICE 6) | 19 | figure/formula originals + 6 in LOCAL_PRACTICE's own prose (the only WATSON-authored ones in the canonical layer) |
| PvNP-Lean .md (record 405 + census/data files) | 1,061 | record provenance class |
| **total** | **10,627** | |

**VERDICT: the rule holds where it binds** (the public-facing posts, the rendered pages, the recent stamps: all zero). The historical corpus and the record file carry em-dashes and are banked (nothing leaves the library, Fig 5 :52-55); the fix is forward, not retroactive. The 6 em-dashes in `LOCAL_PRACTICE.md`'s own prose are the one canonical-layer item worth a forward fix.

---

## Q83: THE RETRACTION'S DEPENDENCY CLOSURE (Run 1097)

Retracted at Run 1097: PT-8's K4 rank-as-bound column, its sharpest-instrument reading, and the n = 13 floor amendment minDNF(SAT_13) >= 19. Searched across the corpus, the site sources, the Lean modules and the scripts: 123 hits total (record 23, watson 46, site 45, scripts 9, lean 0, posts 0).

**The closure is CLEAN in the record and on the live site page:**
- record :23500 Run 1097 is the retraction itself (the counterexample f = x1x2 OR x3x4, minDNF 2 vs rank 3; the corrected valid form minDNF >= ceil(log2 rank), no meet anywhere; "THE LADDERS OWN FLOOR >= 17 STANDS").
- record :23494 Run 1094 is the pre-retraction stamp, retracted two runs later: CLEAN-HISTORY (append-only).
- `watson_rank_split.md` :159-161 and :201 (row R3) carry the retraction; `scripts\rank_split_verify.py` :20-21, :199-200 bank the retraction constants.
- `watchables.html` :385 (the live page) carries the full retraction-aware state: "CLOSED HONESTLY, THEN STRENGTHENED BY A RETRACTION ... The n = 13 floor amendment (19) RETRACTED; the ladder's own floor 17 stands." No Lean module name or comment resurrects the claim as a bound.
- The "19 at 13"-looking demand lines are a different quantity: demand(9) = 2*s_top(9)+1 = 19 (record :23438 Run 1066, watson_demand_scope.md :28). The standing floor at 13 is 16 (Run 1066) sharpened to 17 (Run 1094) - the 19 is retracted, the 17 stands.
- "K4" is three distinct instruments sharing one name: subagent K4 (the anti-multiplicity premise, record :16144-16409, Runs 443-450), PT-15's design candidate K4 (watson_pt15_portcullis.md :432), and PT-8's K4 (the rank column). None resurrects the retracted rank-as-bound.

### THE STALE-ROW FIX LIST (delivered, not applied)

1. **`watson_pt8_techniques.md` - no in-file retraction pointer.** The run doc's wrap presents the retracted content as standing: :384 "minDNF(SAT_13) >= 19 against the banked floor >= 17"; :407 "The n = 13 increment (minDNF >= 19) is banked as a FLOOR AMENDMENT ROW"; :388 "the ladder is the sharper instrument at every width where it has paid"; :373 the K4 row. The retraction lives only in `watson_rank_split.md` and record Run 1097. FIX: append a dated retraction header at the top of the doc pointing at Run 1097 and R3.
2. **`B5QS2Scan8s2Fast.lean` :41, :46-48 (`scanInner8fast_0`, `scanAll8s2` = true) - inconsistent with the banked literal; UNADJUDICATED-AT-THIS-PRICE.** Over the banked 88804-row literal (`orPairs8s2Lit`, == the `orPairs8s2Full.txt` dump, == the diagonal head set of 154), `scanPred8fast` (compat slots 0..7 vs certLab8s2, fire slot 8) has 1,452 compatible pairs of which 137 are compatible-and-slot-8-silent: the scan verdict over that literal is FALSE. The banked theorem says TRUE. Either the Fast decide ran on a pre-dump `orPairs8s2` value, or the tie-in `BaseCProbe1.lean` :16 (`orPairs8s2_eq_lit_probe`) never landed green. FIX: rebuild `BaseCProbe1` + `B5QS2Scan8s2Fast` in one build; exactly one of the two banks falls; re-point or retract. (My refuter: a transliteration error in my Python census - the count is re-runnable in seconds from the banked literals.)
3. **Record Run 753 narration mischaracterization.** "the Outer's scanAll8s2 ... certify only that a constant-true predicate is constant-true": `scanPred8fast` is NOT constant-true on the banked literal (137 rejections). FIX: append a correction row (the record is append-only).
4. **Run 753's "THE CORRECTED READING IS GENUINE ... NON-VACUITY probe-verified" + `B5QS2Scan8s2Fixed2Thm.lean` :19 "its verdict is informative."** The corrected predicate is genuine (the probe pair rejects), but over the landed domain the verdict is constant-true with ZERO 15-point-compatible pairs: the informative datum is "no 15-point-compatible pair exists in the 8s2 OR-closure", not "dodge = 0 among compatible pairs". FIX: append a compatible-pair-count row (0 at the 8s2 bank; 22 compatible pairs with 0 silent at the 6s2 group level, for contrast).
5. **`B5QS2Scan8s2Chunked.lean` :25-27 - stale chunk bounds.** `rChunkBounds = [0, 430, 860, 1290, 1720]` ("the 1720 rows in 4 chunks") vs the live `restGroups8s2 = orPairs8s2` = 88,804 rows: the bounds slice only the first 1,720 rows of the live def. FIX: reconcile, or mark the module superseded.
6. **`LeanReceipts\TETHER_VPVNP_TRANSFER_RECORD.md` (468 bytes, a Run 711b fragment) - a stray stale copy sharing the master record's filename.** FIX: rename or delete; it is not the master record.
7. **`B5QS2Scan6s3.lean` :82 - the six-slot reading's p-fire is a DEAD SIGNAL.** `pFireS63` reads slot 6 of length-6 rows: constant false. The verdict reduces to "no compatible pair"; the header already calls 63b "the real dodge = 0 datum". FIX: add the dead-signal statement to the module header.
8. **The "K4" name collision** (subagent K4 / PT-15 design K4 / PT-8's K4). FIX: a disambiguation note in the falsifier map so future greps count the right instrument.

---

## Q84: THE VACUOUS-SCAN CENSUS + THE DETECTOR SPEC

All Lean-banked scan predicate definitions enumerated (provenance file:line); transliterated and evaluated over the banked deduped row sets (the Lean all-over-dedup == all-over-raw membership bridges); the universal pair space NOT enumerated (constancy over all pairs only claimed where the slot structure forces it, and labelled as structural).

| predicate | def site | compat slots | fire slot | domain evaluated | verdict |
|---|---|---|---|---|---|
| `scanPred8s2` | B5QS2Scan8s2Fixed.lean:43 (also Chunked:25) | 0..14 (+ length eq) | **8 (inside compat; lab[8] = true)** | 154 x 1,720 banked = 264,880 pairs | **VACUOUS-STRUCTURAL (tautology)**. Constant-true on the domain AND structurally over all pairs. Kernel receipts: `B5QProbe82Tauto.lean` :72, re-banked `Fixed2Thm` :60. This is Run 753's retracted scan. |
| `scanPred8fast` | B5QS2Scan8s2Fast.lean:37 | 0..7 | 8 (disjoint) | same | **NON-CONSTANT (genuine)**: 1,452 compatible pairs, 137 compatible-and-silent; witness hs = FFFFFFFFFFFFFFFF, rs = TFTFTTTTFTFFFFFF. The banked verdict (scanAll8s2 = true) contradicts the literal: stale row 2 above. |
| `scanPred8s2p` | B5QS2Datum8s2Base.lean:48 (Base killed), BaseC :59, Prep :48 | 0..14 | 15 (disjoint) | same | **Predicate genuine, verdict constant-true on the banked domain with ZERO compatible pairs** (0 of 264,880). The verdict's content is "no 15-point-compatible pair exists", not "dodge = 0 among compatible pairs". Stale row 4. |
| `scanPred8s2f2` | B5QS2Scan8s2Fixed2.lean:52 | 0..14 | 15 | same | same as 8s2p (byte-identical slot semantics). Probe banked (`scanPred8s2f2_nonvacuous`, Fixed2Thm :123; reproduced here: false on the probe pair). |
| `scanPred8s3` | B5QS2Scan8s3.lean:47 | 0..7 vs certLab8s3 | 8 (disjoint) | 154 x 5,617 distinct triple-OR rows (raw 298^3 = 26,463,592) | **GENUINE NEGATIVE**: 9,320 compatible pairs, 962 compatible-and-silent; the scan verdict FALSE is a real datum (the record's 8s3 "the negative", Run 754). |
| `compatS`/`pFireS` -> `grpScan6s2` | B5QDataDefs.lean:38, :45 | 0..4 vs certLab6 | 5 (disjoint) | 34 x 57 | **GENUINE dodge = 0**: 22 compatible pairs, 0 compatible-and-silent. The TRUE verdict is informative. |
| `compatS63`/`pFireS63` -> `grpScan6s3` (six-slot reading) | B5QS2Scan6s3.lean:72, :82 | 0..5 (slot 5's label is the out-of-range getD = false) | **6 = DEAD (rows are length 6)** | 34 x 57 distinct triple-OR | **DEAD-SIGNAL**: the fire bit cannot vary; extensionally equal to the corrected reading on length-6 rows; verdict TRUE. Stale row 7. |
| `compatS63b`/`pFireS63b` -> corrected reading | B5QS2Scan6s3.lean:86, :95 | 0..4 | 5 (disjoint) | 34 x 57 | **GENUINE dodge = 0**: 22 compatible pairs, 0 compatible-and-silent. |
| script-side scan family (`comp_scan` in assemblytest*.py, q73, q74, q76b, q81, poseb; `tau_scan` q58/q64/q67; `scan_minlist` q67, sweep_profile) | scripts\*.py | data-dependent ftabs per cell | - | - | **UNCHECKED-AT-THIS-PRICE** (per-cell function-table domains; not the Lean-banked scanPred family; never guessed). |

Vacuity census summary: of 8 Lean-banked scan predicate families evaluated, 1 is structurally vacuous (the retracted one, with kernel receipts), 1 has a dead fire signal, 2 are genuine dodge = 0 data (informative), 1 is a genuine negative, 2 are genuine-predicate-but-constant-true-on-domain (the datum must be restated), 1 is non-constant and mis-banked pending rebuild.

### THE DETECTOR SPEC (named, re-runnable: SCAN-VACUITY)

For every future scan predicate S(hs, rs) = !compat(hs, rs) || fire(hs, rs) over domain D = heads x rests, before any verdict lands:

1. **SLOT-DISJOINTNESS TEST** (structural, free): if the fire read slot k lies INSIDE the compat checked slot set AND lab[k] = true, S is constant-true over EVERY domain. Reject the verdict before landing. (Catches `scanPred8s2`.) Read the EFFECTIVE checked slots: where compat is idxOf-based (cert8s2), the effective slots are the idxOf positions (the 8s2 tautology probe banked them as 0..14).
2. **DEAD-SIGNAL TEST** (structural, free): if the fire read slot k >= row length, the fire bit is constant false; the verdict reduces to "no compatible pair". Flag DEAD-SIGNAL and restate the datum. (Catches the 6s3 six-slot reading.)
3. **COMPATIBLE-PAIR COUNT** (domain, cheap): count pairs in D with compat true. If zero, a landed TRUE verdict is vacuous w.r.t. the fire slot: restate the datum as "no compatible pair exists in D" and never report "dodge = 0 among compatible pairs". (Catches the 8s2p/8s2f2 verdict reading.)
4. **WITNESS BANKING** (domain, cheap): if compatible-and-silent > 0, bank the verdict FALSE with the concrete witness pair; if 0 among a positive compatible count, bank the count and the witness-free TRUE statement.
5. **THE PREDICATE-LEVEL PROBE IS NOT SUFFICIENT**: a non-vacuity probe (the predicate rejects some pair in the universal pair space) does not certify the verdict's informativeness on D. That is exactly the 8s2p/8s2f2 case: probe banked, verdict constant-true on D because D contains no compatible pairs.

**The detector's own falsifier (named):** a domain where the deduped bank is unfaithful to the raw domain (a raw rest element missing from the dedup). The guard is the Lean membership bridge (`all_eraseDups`, `restDedupMemIff63`); any new scan without such a bridge inherits this falsifier. Second falsifier: an idxOf-based compat whose slot mapping is not the identity - the slot-disjointness test must read the effective mapping, and a wrong mapping assumption produces a false all-clear.

---

## RECOMMENDATION

1. Bank this audit: zero P/NP violations in 6,344 hits (the record's self-audit claim survives its own falsifier); the em-dash rule holds at every binding surface; the Run 1097 retraction's dependency closure is clean in the record and on the live site page.
2. Fire the zero-compute fixes first: the `watson_pt8_techniques.md` retraction header (one append), the stray `LeanReceipts\TETHER_VPVNP_TRANSFER_RECORD.md` rename, the K4 disambiguation note, the Chunked bounds comment.
3. Then the one rebuild adjudication (stale row 2): `BaseCProbe1` + `B5QS2Scan8s2Fast` in one build. This is the only place where the banked record may contain a wrong banked theorem; it is the highest-stakes stale row and the only one this pass could not settle.
4. Adopt SCAN-VACUITY as a standing pre-landing rule for every future scan, with its falsifier named.
5. Restate the 8s2 corrected scan's datum ("no 15-point-compatible pair exists"; 0 compatible pairs) before any composition consumes `scanPred8s2p`/`scanPred8s2f2`'s verdict as a dodge = 0 measurement.

What would reverse this audit: (a) one verbatim VIOLATION sentence in the residue I marked clean; (b) a green rebuild of BOTH `BaseCProbe1` and `B5QS2Scan8s2Fast` against the same sources (refutes stale row 2 as a census error on my side); (c) a compatible-pair count > 0 at the 8s2 bank (refutes the 0-count datum; re-runnable in seconds from `orPairs8s2Full.txt` + `rows8s2D.txt` + certLab8s2).

Unknowns named: the 4,381 guard-token lines not individually read (Q88's margin); the script-side scan family's vacuity (Q84, UNCHECKED-AT-THIS-PRICE); the Fast-module rebuild outcome (Q83/Q84, needs a Lean build, outside this pass's price). Logs: `corpus_audit_1.log` (pre-registration + Q88 + em-dash), `corpus_audit_2/6/7.log` (the vacuity passes), `corpus_audit_3.log` (the manual-review candidate dumps), `corpus_audit_4.log` (em-dash samples), `corpus_audit_5.log` (Q83), all in Temp\opencode; raw hit dumps in `corpus_audit_q88_raw.json` and `corpus_audit_q83_raw.json`.

No P=NP or P!=NP claim appears in this audit. The filters remain filters.
