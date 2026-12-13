# THE PROVENANCE-FRESHNESS REBUILD PASS — Run 1344's 9 priced rebuilds + Run 1360's 5 priced rebuilds

**Date:** Sun Dec 13 2026. **Lane:** Tether Lean (`C:\Users\Admin\Desktop\decode\LeanReceipts\`).
**The pass:** the user's directive — "after you finish getting the leans up to date, go run the lake builds too."
The priced rebuilds from the comment-only passes: Run 1344's 9 outside-sentence modules +
Run 1360's 5 maintainer-rename header modules. The union minus overlaps = **14 modules**.
Companion receipt: `rebuild_out.json`. The record itself is NOT written here (the main session stamps).

---

## THE ONE QUESTION (carried verbatim)

DO THE REBUILDS LAND CLEAN WITH UNCHANGED AUDIT FACES — per module: the lake build (exit 0),
the OLEAN refreshed (sha changes = the new provenance), the audit re-run (the face IDENTICAL
to the pre-pass audit — verified, never assumed).

## THE SEARCHED RESULT FIRST

- The union enumerated: Run 1344's 9 (AnchorGround, RoleSeparation, NegActionsFace, TetherCore,
  CompositionRow, ReachFalls, ReachFallsChain, PromoteGate, DB2Remainders) + Run 1360's 5
  (CorridorBridge, Habitat, SeamDonTagM1, SeamDonTagM3, Seats). **Overlap: none. 14 modules.**
- The before-states banked at pass start: all 14 source shas match the Run 1344/1360 after-shas
  exactly; Run 1360's 5 OLEAN shas match the renfollow bank exactly
  (CorridorBridge `d5e559591dcab4f5`, Habitat `74e9d0f26ac719dd`, SeamDonTagM1 `f5278f9241192f3d`,
  SeamDonTagM3 `600278bfd728b043`, Seats `308c2f82c1243915`); OLEAN magic `6f6c6561` x14.
- The lane's state: 0 of 4 leans; everything ran ONE AT A TIME throughout (builds and probes).
- The pre-pass audit faces banked: 7 external `PrintAx*.lean` probes + 6 temp probes carrying the
  in-file `#print axioms` lines verbatim inside their namespace structure + the banked
  `SeamDonTagM1AxCheck.lean` driver. 14/14 probe runs exit 0 against the PRE-rebuild OLEANs.

## THE BUILD TABLE (the Run 1312 precedent's form)

Dependency order, one build at a time, `lake +leanprover/lean4:v4.36.0 build LeanReceipts.<M>`:

| # | Module | Build | src sha16 (unchanged) | OLEAN before → after (sha16) | Audit face |
|---|--------|-------|----------------------|------------------------------|------------|
| 1 | TetherCore | exit 0 | `258f53bf1b9b9539` | `7aa875e2b5f71643` → `cec325cbba092429` | IDENTICAL |
| 2 | AnchorGround | exit 0 | `e832dacbd84df69f` | `940bcdee7cb71ec3` → `3f654fabb7529ed1` | IDENTICAL |
| 3 | RoleSeparation | exit 0 | `9318a5f703e6dd80` | `44310abb4cba9436` → `bdafac154ec0dfa7` | IDENTICAL |
| 4 | NegActionsFace | exit 0 | `b2dd7fc1d88463e1` | `2f9f7243ec60b228` → `e6cc87da4ebc1385` | IDENTICAL |
| 5 | CompositionRow | exit 0 | `afa6c348e5e61fab` | `415caf8c608bb1f5` → `8f6048086881f46e` | IDENTICAL |
| 6 | ReachFalls | exit 0 | `28f12470a875c9a0` | `830d536ba624489f` → `6d8ca7d0b9f2a58d` | IDENTICAL |
| 7 | ReachFallsChain | exit 0 | `35ee52ea97afaf3b` | `c9855a5cc6056319` → `774618c16adacff2` | IDENTICAL |
| 8 | PromoteGate | exit 0 | `b06e7aa93a7e0d25` | `a46f29383f58c5ef` → `ae9bc5b81e87532e` | IDENTICAL |
| 9 | DB2Remainders | exit 0 | `5cd2ca848dec42ba` | `9e89a8102d283b34` → `bd8e97388b486070` | IDENTICAL |
| 10 | Seats | exit 0 | `2e53fd1d254f7fdd` | `308c2f82c1243915` → `2d619171700f1180` | IDENTICAL |
| 11 | Habitat | exit 0 | `3810e98e91c48ad5` | `74e9d0f26ac719dd` → `19469cc1a5b9a196` | IDENTICAL |
| 12 | CorridorBridge | exit 0 | `a47ff13f0f3fa14b` | `d5e559591dcab4f5` → `ecdb261325380d0f` | IDENTICAL |
| 13 | SeamDonTagM1 | exit 0 | `6de2b338ef78ba3f` | `f5278f9241192f3d` → `a1c2084e5bb5e634` | IDENTICAL |
| 14 | SeamDonTagM3 | exit 0 | `5667f1ee6386db51` | `600278bfd728b043` → `1098d29a42525644` | IDENTICAL |

- 14/14 builds exit 0, 0 errors, 0 sorry warnings; the logs' warnings are the pre-existing
  lint/deprecation notes only.
- The audit faces (before = after, byte-identical, per-module face sha16 in the receipt):
  - 12 Tether-lane modules: `[propext]` or `[propext, Quot.sound]` or axiom-free; **0 sorryAx,
    0 Classical.choice** — the corridor standard held.
  - The two seam modules: M1 18 targets (8 with `[propext, Classical.choice, Quot.sound]`), M3
    47 targets (5 with Classical.choice) — the seam lane's own banked norm
    (`SeamDonTagM1AxCheck.lean`'s header), carried IDENTICALLY pre and post. Not this pass's
    scope to tighten; named honestly.
- The identity evidence: the probe faces were re-run against the refreshed OLEANS and compared
  line-for-line with the pre-rebuild faces — **14/14 identical, drift NONE** (RB-F1 verified).

## THE FALSIFIERS (ruled)

- **RB-F1 an audit face drifting — REFUSED:** the probe re-run per module BEFORE and AFTER;
  14/14 byte-identical faces. The comment rows cannot alter elaboration — verified, never assumed.
- **RB-F2 a build touching an UNCHANGED module — REFUSED:** the build targets were exactly the
  14; a whole-lane sweep shows ZERO .lean files modified today. Three TRANSITIVE elaborations
  were forced by the import-hash chain and are named, not hidden: **FoldIns** and **RoundTrip**
  (inside CorridorBridge's build) and **SeamDonTagM2** (inside SeamDonTagM3's build) — their
  SOURCES untouched (shas and mtimes predate this pass), never targets.
- **RB-F3 the provenance face misstated — REFUSED:** the OLEAN shas DID change on all 14 (that
  is the point — provenance refreshed); the audit faces did NOT. Both halves stated separately.

## THE INTEGRITY FACES

- Sources unchanged: all 14 shas identical before/after; nothing in the lane was written.
- Mirrors preserved: `PvNP-Lean\banks\seam\SeamDonTagM1.lean` / `M3.lean` byte-identical to the
  lane copies after (`6de2b338ef78ba3f` / `5667f1ee6386db51`).
- Record untouched: decode-root record sha16 `5b9433e64a1e7228` HELD (matches the Run 1360 bank);
  the PvNP-Lean copy was re-stamped externally by the main session — 0 bytes by this pass.
- OLEAN magic `6f6c6561` verified x14 after; sizes +200/+208 B (the 9) and +464..472 B (the 5)
  reflecting the fresh import-hash chain and the comment bytes in the olean metadata — the
  elaboration content unchanged, evidenced by the byte-identical probe faces, never by the
  size arithmetic alone.

## THE DISCLOSURES (found, named, repaired — the falsifier machinery working on the pass itself)

1. The first temp-probe extraction dropped the module import (the in-file probes carry only the
   source's own imports) — every name read unknown, exit 1 on 6 probes. The corrected extraction
   prepends `import LeanReceipts.<Module>` and preserves namespace/open/end structure. The failed
   attempt banked nothing; the before-faces were re-taken clean.
2. The PowerShell probe logs are UTF-16; the identity check was first computed under a consistent
   mis-decode (still a valid bijective comparison, 14/14 identical), then re-run properly decoded —
   same verdict.
3. The three transitive elaborations named above.

## THE NO-CLAIM CHECK

A rebuild-and-re-audit pass over 14 already-built modules; no theorem statement touched, no
definition touched, no import edited, no source file written. Nothing here is, or supports, a
P=NP or P!=NP claim in either direction. **P VS NP: OPEN.**

## THE NEXT MOVE

The main session stamps the transfer record with this pass's row (this bank and
`rebuild_out.json` are its companions). The refreshed OLEANS are the current before-states for
any future pass. The board's other fronts carry.
