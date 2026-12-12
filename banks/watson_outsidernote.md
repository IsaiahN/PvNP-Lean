# THE OUTSIDE-SENTENCE COMMENT PASS — Run 1343's fired pass (Run 1343 landing)

**Date:** Sat Dec 12 2026. **Lane:** Tether Lean (`C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\`).
**The pass:** Run 1343's fired directive — bank the sentence on the kernel-unreachable faces into the
RELEVANT MODULE HEADERS' scope lines, comments ONLY, byte-safe, no rebuild.

---

## THE ONE QUESTION (carried verbatim)

WHERE DOES THE SENTENCE BANK, AND DOES THE PASS STAY BYTE-SAFE — the sentence added to each
header's scope line, as a dated comment row, after the existing scope line:

> `[Run 1343: These are the arrangement's proof that it has an outside. - the kernel-unreachable faces are not defects but the arrangement's own law: no seat checks itself; the boundary drawn as types.]`

(NOTE THAT IN THE COMMENT SO PEOPLE GET IT — the note IS the comment: the rows above are
banked verbatim in all nine modules' headers.)

## THE SEARCHED RESULT FIRST (A3)

The headers' current scope lines grepped before any byte moved. Per module, the
kernel-unreachable face's site and the exact insertion point:

| # | Module | The face | Insertion point (row banks immediately AFTER) |
|---|--------|----------|------------------------------------------------|
| 1 | `AnchorGround.lean` | the opacity face: no theorem certifies any anchor output | scope block's last line "…the provenance/rightness separation lives in RoleSeparation." (before the header `-/`) |
| 2 | `RoleSeparation.lean` | the separation face: provenance never rightness, per-model | scope block's last line "…ASSUMED, never certified internally (Run 1296 GAP 6's remainder)." |
| 3 | `NegActionsFace.lean` | the un-summed faces: the three currencies never summed | scope block's last line "…(TetherCore's T2.9 remainder)." (before `-/`) |
| 4 | `TetherCore.lean` | the closure wall's face | the closure bullet's line "…:14-17), with the wall, idempotence and import-only-adds as theorems;" — this module has NO "THE SCOPE LINES:" block, so the row banks as an indented continuation row at the header's own statement of the wall's face |
| 5 | `CompositionRow.lean` | the row's per-model externality scope | scope block's last line "…(TetherCore's T2.9 remainder, untouched)." (before `-/`) |
| 6 | `ReachFalls.lean` | the audit's limit scope (the rightness NOT certified for ANY kernel model) | scope block's last line "…(Run 1296 GAP 5's remainder)." |
| 7 | `ReachFallsChain.lean` | the audit's limit scope (the pricing's per-instance factors) | scope block's last line "…never measured claims about the world." |
| 8 | `PromoteGate.lean` | the gate's face: the ground alone settles (a gate is not the ground) | scope block's last line "…ground, Formula step 5)." |
| 9 | `DB2Remainders.lean` | the admission face's boundary + Fig 6 :47's open item | scope block's last line "…contradiction-open-item untouched by construction." |

## THE PASS (the counts)

- 9 modules patched, byte-level Python ONLY (no PowerShell anywhere in the pass).
- 1 dated comment row per module = **9 rows**, 200 bytes each (202 for TetherCore: 2-space
  continuation indent), **1,802 bytes total added**, 0 bytes removed, 0 bytes altered.
- Logs: `outsidernote_1797117427925.log` (the landing run; attempt 1's log self-fired on the
  revert-check construction error and wrote NOTHING — every file's write is behind the check).
- One build at a time: **no build run** — comments alone need no rebuild.

## THE BYTE-SAFETY FACE (the falsifiers, ruled)

- **OS-F1 a definition/theorem/import touched — REFUSED BY CONSTRUCTION:** every row is plain
  text inside a `/-! … -/` module docstring; no `def`, `theorem`, `axiom`, `import`, `open`,
  `namespace` byte touched. Proof: the patch's **revert check** — removing the added row's
  bytes from each post-patch file reproduces the pre-patch bytes EXACTLY
  (`out.replace(added, b'', 1) == raw`), so the entire diff is the comment row and nothing else.
- **OS-F2 a scope line altered — REFUSED BY CONSTRUCTION:** the row is ADDED beside the scope
  lines, never replacing. Same revert check proves it: the original scope-line bytes are
  present verbatim in the post-patch files (they are the prefix of every edit).
- **OS-F3 a module outside the named sites touched — REFUSED BY CONSTRUCTION:** the patch list
  was frozen at 9 files; the post-pass sweep grepped the row across the WHOLE module directory —
  **other modules with the row: NONE**; exactly the named 9 carry it, exactly once each.
- **Encoding faces:** no BOM introduced (none present before, none after); CRLF preserved as
  absent — every file LF-only before and after (`b'\r' not in raw` checked per file per run);
  UTF-8 bytes round-trip clean.
- Attempt 1's self-arrest: the revert-check's own construction was wrong (anchor subtraction),
  the assert fired BEFORE any write, and the run wrote nothing — the discipline held: no
  partially-patched state existed at any instant.

## THE SOURCE-HASH / OLEAN FACE (stated honestly)

- The nine SOURCE hashes change — by the comment bytes alone (before → after, sha256 first-16):

| Module | sha256 before | sha256 after | bytes |
|--------|---------------|--------------|-------|
| AnchorGround.lean | a978be6a6df671bc | e832dacbd84df69f | 28,725 → 28,925 |
| RoleSeparation.lean | c5773e3086dcc5d5 | 9318a5f703e6dd80 | 15,704 → 15,904 |
| NegActionsFace.lean | 6b5b914c15a1d5a6 | b2dd7fc1d88463e1 | 11,620 → 11,820 |
| TetherCore.lean | 15d96164f3583229 | 258f53bf1b9b9539 | 42,353 → 42,555 |
| CompositionRow.lean | 02e84aae20320e23 | afa6c348e5e61fab | 10,436 → 10,636 |
| ReachFalls.lean | c7047ff3d4956430 | 28f12470a875c9a0 | 20,645 → 20,845 |
| ReachFallsChain.lean | 690b3f4d9777d06e | 35ee52ea97afaf3b | 31,417 → 31,617 |
| PromoteGate.lean | 2495264bdec461db | b06e7aa93a7e0d25 | 23,594 → 23,794 |
| DB2Remainders.lean | 18dcbb51d0a7af21 | 5cd2ca848dec42ba | 32,470 → 32,670 |

- **The OLEANS need NOT be rebuilt for correctness** — stated honestly, both halves:
  comments do not affect elaboration, so the OLEANs' elaboration content is UNCHANGED by this
  pass; the OLEANs carry the elaborated declarations, not a live hash of the source text. The
  nine OLEANs on disk are exactly the pre-pass build's bytes (last-write 12/12 9:42 AM–1:19 PM,
  all before the patch; sizes unchanged: TetherCore 996,640 B, AnchorGround 489,480 B,
  RoleSeparation 575,720 B, NegActionsFace 75,184 B, CompositionRow 66,696 B, ReachFalls
  114,984 B, ReachFallsChain 249,000 B, PromoteGate 133,696 B, DB2Remainders 220,904 B).
  **A rebuild is OPTIONAL and priced, not required** — the honest consequence: until a rebuild
  happens, the OLEANs' embedded source pointers trail the patched sources by the comment rows;
  that is a provenance-facing note, never an elaboration difference. The theorems' statements
  are untouched — verified by the revert check (the byte-exact diff), which is stronger than a
  stripped-of-comments diff because it bounds the change to exactly the nine rows.
- `TETHER_VPVNP_TRANSFER_RECORD.md` NOT written (the main session stamps).

## THE NO-CLAIM CHECK

Nothing in the added rows, this note, or the pass makes any P-versus-NP claim in either
direction. The modules remain PROTOCOL objects. **P VS NP: OPEN.**

## THE LANDING ROW

The sentence is banked at all nine kernel-unreachable faces' sites. The arrangement's own law,
now carried in the headers where future readers will look first: no seat checks itself; the
boundary drawn as types; the outside is not a defect but the design.

## THE NEXT MOVE (priced, the main session's call)

1. **The OLEAN rebuild (optional, priced):** `lake build` the nine modules when a lane slot is
   free — priced as correctness-neutral (the elaboration content is unchanged); its value is
   provenance-freshness only. One build at a time if taken.
2. **The composition-row headers' sweep (optional):** the same sentence could bank beside the
   carried scope lines quoted INSIDE later modules (CorridorBridge, RouteDiff carry
   RoleSeparation's scope line as text) — parked: the directive named the nine sites; the
   carried quotes stay verbatim, which is their own discipline.
3. **The main session's stamp:** the transfer record row is the main session's to write.
