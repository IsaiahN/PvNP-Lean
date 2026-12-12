# THE DOC-SIDE VOCABULARY SWEEP - THE RUN 1312 FOLLOW-ON (the priced doc-side corrections, fired)

Mode: grounded (every count, hash and byte-diff below is checked by script; no
Lean lane touched, so no kernel face is claimed beyond the receipts carried).
The named follow-on from Run 1312's rename pass: WHICH DOC-SIDE FILES REFERENCE
THE OLD IDENTIFIERS, AND WHAT DO THE CORRECTIONS LOOK LIKE.

## THE ONE QUESTION

The Run 1312 identifier pass carried the LEAN lane only and named its own
remainder: "whether any doc-side watson_* file references `Tether.Oracle*` was
NOT surveyed". This loop closes it: the census, the corrections in the
Run 1310 dated-row form, and the verification.

## THE CENSUS (pre-correction, case-sensitive + word-boundary `\bOracle\b`, the decode tree; the .lean files, TETHER_VPVNP_TRANSFER_RECORD.md and the generated site pages excluded)

| file | sites (pre-correction) | classes |
|---|---|---|
| watson_twoanchors.md | 12 (OracleGround 6, OracleAns 2, OracleTM 1, oracleOf2 1, word-Oracle 2) | A module refs (carried by Run 1310's dated row), B identifier spellings in the type-content rows, C the tcslib chapter title, D the Run 1310 row |
| watson_vocabrename.md | 20 (OracleGround 4, OracleTM 3, OracleAns 3, oracleOf2 2, Oracle2 1, OCfg 1, oracleRefuse 2, Tether.Oracle 1, word-Oracle 3) | D the rename receipt quoting the map, C the tcslib keep rows |
| watson_reachfalls.md | 2 | D lane-state stamp + a module reference |
| watson_reachfalls_chain.md | 3 | D two byte-gates + a module reference |
| watson_promotegate.md | 1 | D lane-state stamp |
| watson_db2remainders.md | 1 | D lane-state stamp |
| watson_composition_actions.md | 3 | D module references + the Run 1297 stamp row |
| watson_propermath.md | 3 | C tcslib `Turing.OracleTM` citations - VERBATIM, untouched |
| watson_billcensus.md, watson_outside_catalog.md, watson_pt5_connection.md, watson_route_ph.md | 1+1+2+3 | C external literature titles (Baker-Gill-Solovay, HH, Sipser/Yao, Aaronson-Wigderson) - VERBATIM, untouched |
| twoanchors_out.json | 14 | D landing receipt + Run 1310's own rename fields |
| vocabrename_out.json | 32 | D the rename receipt |
| reachfalls_out.json, reachfalls_chain_out.json, promotegate_out.json, db2remainders_out.json, composition_actions_out.json | 1+1+1+1+3 | D landing receipts |
| propermath_out.json | 4 | C - VERBATIM, untouched |
| theorem_corpus.json | 16 | C external paper titles - VERBATIM, untouched |
| banks\tr26052_fetched\TR26-052_rev1_FETCHED_2026-12-11.txt | 1 | C a fetched external paper - VERBATIM, untouched |
| problem_space_graph.html | 2 | generated site page - excluded, changes through the GENERATORS |
| the PvNP-Lean\banks mirror | 7 md banks, byte-identical to the canonicals; no _out.json receipts there | corrected in lockstep |
| the lean lane (LeanReceipts .lean) | 3 (AnchorGround L66/L77 `Turing.OracleTM` x2; RoleSeparation L21 the Run 1310 historical note) | Run 1312 already carried - untouched |
| TETHER_VPVNP_TRANSFER_RECORD.md (decode root AND PvNP-Lean\record) | present | EXCLUDED - APPEND-ONLY VERBATIM, NEVER EDITED |

## THE PRE-REGISTRATION (C2, frozen before the edits)

- THE DATED-CORRECTION-ROW FORM (the Run 1310 precedent): one dated row per
  affected bank, inserted at the top (before the file's first `## ` heading),
  naming the old identifier -> the new identifier and the authority run
  (1310 for the module name, 1312 for the identifiers), the current
  AnchorGround.olean stamp (489,480 B, 940bcdee7cb71ec3), and the class C/D
  keeps. Newest first in twoanchors (the Run 1312 row above the Run 1310 row).
- THE JSON FORM (the `rename_correction` precedent in twoanchors_out.json): one
  ADDITIVE `docvocab_correction` field appended before the closing brace;
  no existing row of any receipt altered.
- THE NO-SILENT-EDIT LAW: no history row's text altered anywhere - only dated
  rows added (md) and the additive field added (json). Zero in-place edits.
- THE FALSIFIERS: DS-F1 a history row silently rewritten - REFUSED (verified:
  every patched file differs from its reconstructed before-state ONLY by the
  inserted span; all 7 md before-hashes match the pre-patch record);
  DS-F2 a tcslib citation edited - REFUSED (the `Turing.OracleTM` sites and the
  literature titles byte-identical after); DS-F3 a file outside the survey's
  scope touched - REFUSED (the edit list frozen at 7 md banks x 2 locations +
  7 companion _out.json; the record, the .lean files, the fetched texts and the
  generated pages: 0 bytes touched).

## THE CORRECTIONS (byte-level Python only; BOM none, LF preserved)

| file (both at decode\ and PvNP-Lean\banks\ for the md) | correction | count |
|---|---|---|
| watson_twoanchors.md | +1 dated row (the Run 1312 identifier-correction form) | 1 row x2 locations |
| watson_vocabrename.md | +1 dated row (the doc-side closure of the Run 1312 known unknown) | 1 row x2 locations |
| watson_reachfalls.md, watson_reachfalls_chain.md, watson_promotegate.md, watson_db2remainders.md, watson_composition_actions.md | +1 dated row each (the standard identifier-correction form) | 5 rows x2 locations |
| twoanchors_out.json, vocabrename_out.json, reachfalls_out.json, reachfalls_chain_out.json, promotegate_out.json, db2remainders_out.json, composition_actions_out.json | +1 additive `docvocab_correction` field each (canonical only; the mirror carries no receipts) | 7 fields |

TOTAL: 14 dated rows added (7 banks x 2 locations), 7 additive fields, 0
in-place edits, 21 files touched.

## THE VERIFICATION (docvocab_verify_20261212_133607.log, unique, Temp\opencode)

- Before/after sha256-16 per file: twoanchors 644f9b79a2a457e3 -> e9bcf469d5fde476;
  vocabrename 942549ca55a2a40d -> c6c4ad229176868d; reachfalls a40efcf6fc336a61 -> ff998408de5e7e30;
  reachfalls_chain 109218b5184e62ae -> 916406188f1b081c; promotegate 58e4402e6993ddae -> 8176a754b6c36d3e;
  db2remainders be35b2b91ba6aa53 -> e3415d3a819bf3c7; composition_actions 46107a8ca22a5b01 -> 104b21e694d0368e;
  seven receipts before/after recorded in the log (each before-state
  reconstructed by insertion-stripping, valid JSON, +1 key exactly).
- THE MIRRORS: all 7 corrected md banks byte-identical to the canonicals.
- THE JSON INTEGRITY: all 7 patched receipts parse; every existing key intact.
- THE RE-GREP after: the remaining old-identifier sites are exactly the class C
  citations (tcslib provenance, literature titles, the fetched TR26-052 text,
  the corpus titles), the class D history rows and byte-gates, the dated rows
  themselves (which name the old identifiers as the mapping requires), the
  additive fields, and the one generated page (excluded). Zero unclassified
  sites remain.

## THE EXCLUSIONS HELD

TETHER_VPVNP_TRANSFER_RECORD.md (both copies) 0 bytes; all .lean files 0 bytes;
the generated site pages 0 bytes; the fetched external texts 0 bytes; the
vendored cslib-frontier manual (LeanReceipts\.lake\packages) out of scope,
0 bytes. No TETHER_VPVNP_TRANSFER_RECORD.md row written by this sweep (the main
session stamps).

## THE NO-CLAIM CHECK

This sweep is a vocabulary-and-pointers correction across doc-side banks. It
certifies no complexity claim and supports none. Nothing here is, or supports,
a P=NP or P!=NP claim. P VS NP: OPEN.

## THE NEXT MOVE

1. The main session stamps TETHER_VPVNP_TRANSFER_RECORD.md with this sweep's
   row (the doc-side corrections banked; nothing written here).
2. The generators: the top-level .py site generators carry ZERO old-identifier
   references (census clean), so the generated pages' 2 `Oracle` sites are
   literature text, not module pointers - no generator edit priced.
3. Future landings use the renamed vocabulary directly (AnchorAns/Anchor/
   anchorOf2/FrameTM/FrameCfg/anchorRefuse/AnchorGround); the map's single
   source is watson_vocabrename.md. Any future doc-side rename pass repeats
   this sweep's form: census -> dated rows -> verification, never in-place.

## WHAT I DO NOT KNOW (named)

- Whether any doc-side file OUTSIDE the decode tree (the PvNP-Lean\papers\
  drafts, the posts if regenerated elsewhere) references the old identifiers -
  the census covered the decode tree minus the exclusions; the PvNP-Lean repo's
  paper drafts were not in the survey's scope (they are generated-side and
  paper-side, not the banks).
- The generated site pages still carry 2 literature `Oracle` titles - they
  change through the GENERATORS, never by hand; nothing to correct there now.
- Closure searched: the decode tree (md/json/html/jsonl/txt), the LeanReceipts
  .py scripts and probes, the lean lane's .lean files (read-only), both
  TETHER_VPVNP_TRANSFER_RECORD.md locations (excluded, untouched).
