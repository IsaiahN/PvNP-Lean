# ROOM GL-4 — row-47 audit-profile build (CryptomaniaChain #print axioms receipt)

```
## ROOM GL-4 - row-47 audit-profile build (CryptomaniaChain #print axioms receipt)

- DECIDES: ONE kernel receipt - build tether-lean `CryptomaniaChain.lean` at public head `16bdc84ccdd7ea5bbb2444b5455d8390e28c33d9` (or a pinned rev named in-room) harvesting the `#print axioms` results (:285-301 in the GL-2-opened body) for the three `not_pEqNP` theorems + `selman_exists_worstCaseOneWay_iff_not_pEqNP` (+ `exists_polyTime_preimage_solver` face if the body prints it). Outcomes named BEFORE search: (a) AUDIT-PROFILE-CONFIRMED - per-theorem profiles `[propext, Quot.sound]` or cleaner, logs quoted; (b) AUDIT-PROFILE-DELTA - choice/other dependence named per theorem; (c) AUDIT-BUILD-NOT-BUILT - priced obstruction (toolchain/import/timeout stage + logs). Gates: G1 distinct (kernel-receipt closure vs GL-2 document closure); G2 outcomes differ; G3 distinct (no body re-read as traction); G4 shadow stated (build receipt presented as premise supply — refused, Rule 10). FENCES: profile receipt supplies provenance only, rows 2-4 stay SPEC-GRADE-HYPOTHESIS; no premise supplied; NOT FOUND never ABSENT; no P/NP claim; route ceiling; clone/build in scratch only, nothing vendored into the repo, decode/LeanReceipts lane read-only (CRLF compare only). HONEST CEILING before search: AUDIT-RECEIPT-ASSESSED-AT-NAMED-REV.
- HOURS: medium-high, build-dependent (priced as NOT-BUILT honestly if the lane does not build in-pass).
- PRIOR CASE: GL-2 1765 V6 audit subclaim NOT SEARCHED ((c) cell registered here), GL-1 row 47, CryptoChainSpec:22-25 audit citation.
- ANALOGUE: running the printed acceptance test instead of reading its command list [actors / currency / anchor = builder / axiom profiles / CryptomaniaChain theorems].
- LIMIT: scratch clone under C:/Users/Admin/Documents/PvNP-thread/gl4/ only; artifact in papers/; no other repo files; no claim (quoted conditional statements only).
- Closure searched: CryptomaniaChain audit profiles alone.
- Atom hoped for: per-theorem profile receipt, never a supplied premise.
- Artifact: `papers/room_gl4_row47_audit_build.md` (build logs in scratch, excerpts quoted in artifact).
- Status: REGISTERED / OPEN / UNBANKED.
```

Scope line (kept intact): NO P=NP OR P!=NP CLAIM; no lower bound against any circuit class attempted or banked (ROUTE CEILING); the two grades are never merged; every conditional premise stays formally open; the kernel is the arbiter — **invoked here, and only here: the scratch build itself is the kernel receipt**. This file writes ONLY its own artifact; it appends to no record, commits nothing, vendors nothing into the repo, and opens no room. Clone, copied packages, and build logs live only under `C:/Users/Admin/Documents/PvNP-thread/gl4/`. The `decode/LeanReceipts` lane was read-only (CRLF compare; prebuilt-package copy OUT, no build inside it).

## 1. QUESTION

GL-2 §6.7 / V6 opened the tether-lean consumption body publicly at head `16bdc84…` and found its axiom-audit tail (`CryptomaniaChain.lean` :283–301) contains only `#print axioms` *commands* — no results in the body — so the audit-profile subclaim in the citation under test stayed NOT SEARCHED. This room runs that printed test: one scratch build of the `CryptomaniaChain` module at that head, harvesting the `#print axioms` output for the three `not_pEqNP` theorems, `selman_exists_worstCaseOneWay_iff_not_pEqNP`, and the `exists_polyTime_preimage_solver` / `chain_bitByBitInverter` faces the body prints.

Citation under test (`PvNP-Lean/lean/CryptoChainSpec.lean`:22–25, verbatim):

> banked (tether-lean's CryptomaniaChain.lean, the record's Run 1266; the
> audit [propext, Quot.sound] or cleaner; the first full barrel build landed
> at the record's Run 1388).

**HONEST CEILING (stated before the search, as registered):** `AUDIT-RECEIPT-ASSESSED-AT-NAMED-REV`. One of outcomes (a)/(b)/(c) above, per theorem. No existence claim beyond the built module; the receipt is provenance only (Rule 10); GL-1 rows 2–4 stay SPEC-GRADE-HYPOTHESIS either way; no premise supplied.

**Route ceiling throughout:** no circuit bound is banked, attempted, or implied; `PEqNP` / one-way-function statements below are quoted upstream conditions, never corridor claims.

**Outcomes named BEFORE search (binding):** (a) AUDIT-PROFILE-CONFIRMED per theorem (`[propext, Quot.sound]` or cleaner, log lines quoted verbatim); (b) AUDIT-PROFILE-DELTA (`Classical.choice` or other dependency named per theorem, quoted); (c) AUDIT-BUILD-NOT-BUILT (priced obstruction: exact stage reached — clone/lakefile/deps fetch/Mathlib build/module compile — with log excerpts + elapsed/size data; never ABSENT).

## 2. A ≠ B CHECK

- **A** = this room: clone tether-lean into scratch at the named head, build the `CryptomaniaChain` module there once, and quote the emitted `#print axioms` lines per theorem (section 8), with the build's own logs as the receipt.
- **B** = GL-2's document read: opening the body and listing its `#print axioms` commands (:285–301) without running them (GL-2 §6.7: "no results are printed inside the opened body"; V6 subclaim NOT SEARCHED, "no build was invoked (fence)"). Re-reading the command list, re-quoting GL-2, or copying a prebuilt `CryptomaniaChain.olean` from another lane without compiling the module in scratch would be B, not A, and is refused here.

Outcomes differ checkably ((a)/(b) per-theorem quoted profiles vs (c) a priced stage receipt), so A ≠ B and the room runs. Rule 11 gates are stated in section 11 (NEXT PIECE); no room is opened here.

## 3. CENSUS — clone rev, targets, commands run

Actors / currency / anchor for the census: actors = scratch clone, copied prebuilt packages, the one build / currency = rev hashes, SHA-256s, byte counts, elapsed seconds, quoted log lines / anchor = tether-lean HEAD `16bdc84…` and the lakefile pins.

### 3.1 Clone (scratch only)

- Command: `git clone https://github.com/IsaiahN/tether-lean.git C:/Users/Admin/Documents/PvNP-thread/gl4/tether-lean` (log: scratch `gl4/clone_log.txt`; elapsed 1.61 s by wall clock in-pass).
- Actual HEAD rev after clone (this pass): `16bdc84ccdd7ea5bbb2444b5455d8390e28c33d9` — identical to the registered head and to GL-2's fetched head. Commit line: `16bdc84ccdd7ea5bbb2444b5455d8390e28c33d9 2026-12-14 07:26:47 -0600 The writing section structured (2026-12-14): …` (scratch `git log -1`).
- Toolchain available in-pass: `elan toolchain list` includes `leanprover/lean4:v4.36.0` (the project's pin); default shell toolchain was `v4.37.1`, so the build must run under the project's own `lean-toolchain` (`leanprover/lean4:v4.36.0`, scratch clone :1) — elan resolves it from the project directory.

### 3.2 Lakefile, targets, pins (scratch clone, this pass)

- `lakefile.toml`:1–17 — `name = "TetherLean"`, `defaultTargets = ["LeanReceipts"]`, one `[[lean_lib]] name = "LeanReceipts"`; requires `mathlib` (`v4.36.0`, `leanprover-community/mathlib4`) and `FormalPapers` (`v4.36.0`, `google-deepmind/formal-papers`). Build target for this room: **`LeanReceipts.CryptomaniaChain`** (module file `LeanReceipts/CryptomaniaChain.lean` in the lib).
- `lake-manifest.json` (scratch clone, SHA-256 `ED049AA1F3CA01DC13E1AA117EB4491A03BB2E186D0C16DD6B0CE923D94AAB78`): `FormalPapers` rev `73c76b4ba5589d4214cc55baeacc7d3984d29c86` (`inputRev v4.36.0`); `mathlib` rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`inputRev v4.36.0`). Both revs are byte-identical to the `decode/LeanReceipts/lake-manifest.json` and `PvNP-Lean/lean/lake-manifest.json` entries read this pass (one witness pool for pins; §4 strain 4).
- Module body identity (CRLF note, GL-2 precedent): scratch-clone `CryptomaniaChain.lean` is 16,074 bytes, SHA-256 `256D4CD55DD8C206CB3399C43E5406B2DB0628A2DA7308BB74E3E8A84FFE4D1E`; the GL-2 public fetch (`gl2/CryptomaniaChain_public.lean`) and the local lane copy (`decode/LeanReceipts/LeanReceipts/CryptomaniaChain.lean`) are each 15,771 bytes, SHA-256 `EB34B2BC0DF0E055492C83120D3C633AFBC75CC1D004F98CDE050C249834F031`. Line-ending-normalized (CRLF→LF) texts are **identical** (checked this pass; the 303-byte delta is git-autocrlf CR bytes on the Windows checkout). Same body, one witness (§4 strain 4); the scratch copy is the one compiled.

### 3.3 Named reuse of prebuilt oleans (precise paths/commands — the only reuse)

A from-scratch Mathlib+FormalPapers build is not the object of this room (the registered atom is the `CryptomaniaChain` module's own axiom profiles, not a dependency rebuild). Prebuilt dependency oleans were therefore reused under this named mechanism, and **only** for dependencies — the `CryptomaniaChain` module itself was compiled fresh in scratch (its prebuilt olean in the source lane was NOT copied):

- Source (read-only, copied OUT): `C:/Users/Admin/Desktop/decode/LeanReceipts/.lake/packages/` — read this pass: `mathlib` rev-identical (`fc4f59e…`, `.lake/build` present), `FormalPapers` rev-identical (`73c76b4…`, `.lake/build` present, incl. `PaperLib/Computability/Complexity/OneWayFunctions/Selman.olean`), plus transitive packages `batteries`, `Qq`, `aesop`, `plausible`, `proofwidgets`, `importGraph`, `LeanSearchClient`, `Cli`, `TauCeti`, `cslib`, `cslib-frontier` as present in that lane's manifest.
- Command: `robocopy "C:\Users\Admin\Desktop\decode\LeanReceipts\.lake\packages" "C:\Users\Admin\Documents\PvNP-thread\gl4\tether-lean\.lake\packages" /E /COPY:DAT /DCOPY:DAT /R:2 /W:2 /NP /NFL /NDL` (log: scratch `gl4/copy_packages_log.txt`; timestamps preserved so Lake traces see the source lane's build state). No `CryptomaniaChain.olean` was copied: the source lane's top-level `.lake/build/lib/lean/LeanReceipts/CryptomaniaChain.olean` (43,200 bytes, read this pass) was deliberately left behind so the scratch build must elaborate `CryptomaniaChain.lean` itself and emit its `#print axioms` lines.
- Rev-match guard (checked before the copy): scratch manifest `mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842` / `FormalPapers 73c76b4ba5589d4214cc55baeacc7d3984d29c86` == source-lane manifest entries (§3.2). Reuse therefore carries no rev delta; if Lake nevertheless decides a dependency trace is stale it will say so in the build log (§6), which is then the honest stage receipt.

### 3.4 Commands run (complete list, in order)

1. Document reads (no commands): `OWF_WORKING_METHOD.md` (GL-2/GL-4 lines, Rules 10/11 discipline), `room_registrations.md` ROOM GL-4 (:2310–2320) + Common Rules 10/11 (:2369–2370), `room_gl2_provenance_selman.md` §6.7 + V6, `CryptoChainSpec.lean`:22–25 and :47–49, `watson/FIGURES_TEXT.md` Figs 2/8/9/10 (quoted §4).
2. Tool census (no build): `git --version` (2.55.0.windows.3), `lake --version`, `lean --version`, `elan toolchain list` (includes `leanprover/lean4:v4.36.0`).
3. Clone: `git clone https://github.com/IsaiahN/tether-lean.git C:/Users/Admin/Documents/PvNP-thread/gl4/tether-lean` → scratch `gl4/clone_log.txt`, elapsed 1.61 s; `git rev-parse HEAD` / `git log -1` (§3.1).
4. Read-only compares (no build): scratch `lakefile.toml` / `lean-toolchain` read; Python SHA-256 + CRLF-normalized equality of the three `CryptomaniaChain.lean` copies (§3.2); Python manifest-rev compare across the three lanes (§3.2).
5. Package census (no build): Python sizes/revs over the source lane's `.lake/packages` and `.lake` olean counts; targeted import-head reads of the Selman-closure modules.
6. Named-reuse copy (transport, not a build): `robocopy "C:\Users\Admin\Desktop\decode\LeanReceipts\.lake\packages" "C:\Users\Admin\Documents\PvNP-thread\gl4\tether-lean\.lake\packages" /E /COPY:DAT /DCOPY:DAT /R:2 /W:2 /NP /NFL /NDL` → scratch `gl4/copy_packages_log.txt`. Result verbatim from that log: `Files : 378184 378184 … Bytes : 14.975 g … FAILED 0 … Times : 1:06:16 1:04:51`; wall elapsed 3978.3980492 s, robocopy exit 1 (= copied, no failures). The source lane's own `CryptomaniaChain.olean` was not in the copy set (§3.3).
7. Pre-build guard checks (no build): `git -C <copied FormalPapers> rev-parse HEAD` = `73c76b4ba5589d4214cc55baeacc7d3984d29c86`; `git -C <copied mathlib> rev-parse HEAD` = `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; scratch own olean absent (`…/gl4/tether-lean/.lake/build/lib/lean/LeanReceipts/CryptomaniaChain.olean`); `lake env lean --version` in the scratch project → `Lean (version 4.36.0, …)` with the one-line warning `warning: FormalPapers: repository has local changes:` (also log line 1 of the build, §6).
8. **THE ONE BUILD**: in `C:/Users/Admin/Documents/PvNP-thread/gl4/tether-lean`, `lake build -v LeanReceipts.CryptomaniaChain` → scratch `gl4/build_log.txt` (UTF-16, 3,550,922 bytes, 10,388 lines). `BUILD_EXIT=0`, wall elapsed 2365.6652307 s; Lake's own job line for the target module: `Built LeanReceipts.CryptomaniaChain (1894s)`. No second `lake build` was run at any point.
9. Post-build read-only verification (no build): Python extraction of the 17 axiom lines, error/`sorryAx` counts, `Built`/`Replayed` counts, and olean size/SHA-256 from the log and scratch tree (§6); `git rev-parse HEAD` still `16bdc84ccdd7ea5bbb2444b5455d8390e28c33d9`; `git status --porcelain` on the scratch clone's tracked `CryptomaniaChain.lean`/`lakefile.toml`/`lake-manifest.json`/`lean-toolchain` empty (sources unmodified by the build).

No build was run inside `C:/Users/Admin/Desktop/decode/LeanReceipts` or `PvNP-Lean/lean` at any point; both lanes were read-only here (reads, compares, and the copy OUT in step 6).

## 4. TETHER — verbatim, BEFORE any verdict (Fig N :line)

- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence."
- **Fig 10 :42-44** — "A verifier that can reconstruct the claim cannot verify it. Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."
- **Fig 2 :40** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

**Rule 11 (verbatim, `papers/room_registrations.md` Common Rule 11):**

> 11. Room gates are Tether criteria, not user whim (Run 1757 correction): a room opens when closure is distinct, DECIDES outcomes differ (A!=B checkable), fifth-failure distinctness stated, shadow stated before search. Keep opening rooms that pass those gates until the queue is exhausted (every route stamped decided/negative/gated-with-reverser). User decision gates only commitments outside corridor discipline (external claims, new habitat census scope beyond opened bodies).

**Rule 10 (verbatim, `papers/room_registrations.md` Common Rule 10):**

> 10. Dependency forcing ≠ supplying; structural exhibition = supplying at its grade (Run 1734 scoped replacement of the blanket Run 1733 form, beside named ≠ paid and spec ≠ receipt). Dependency-forced consequences exhibit necessity, never possession: no audit or synthesis may upgrade a dependency-FORCED edge (limit⇒descent, import⇒fields, crossing⇒atom) to SUPPLIED. But a genuine exhibition (type-instance whose invariants force the outcome, kernel-checked at stated grade with definitions matched) IS supplied at that grade/model and must not be denied supplied status for being "forced". Every room DECIDES declares each outcome stamp DEP-FORCED / SUPPLIED-AT-GRADE / NOT FOUND accordingly.

The OWF working method carries the same Rule 10/11 discipline (`OWF_WORKING_METHOD.md`, Run 1767 addendum: "1992 body -> GL-3, audit -> GL-4" — this room is that named audit piece; its closing discipline line: "Dependency forcing ≠ supplying; structural exhibition = supplying at its grade", with the kernel as arbiter).

### Strain tests

1. **Command-list ≠ results (mandatory strain).** The `#print axioms` lines at `CryptomaniaChain.lean`:285–301 are a *filter* (a printed acceptance test's command list); only lines the kernel actually emits during the scratch build are *witnesses* for a profile. A stamp in §8 therefore requires a quoted build-log line naming the theorem and its axioms. The command list alone — in the body, in GL-2 §6.7, or in GL-2's scratch fetch — stamps nothing here (Fig 9 :60). This strain is the whole difference between GL-2's V6 NOT SEARCHED subcell and this room.
2. **Fig 10 :42-44 applied (the builder cannot author the verdict).** The builder runs Lake; the kernel emits the profiles. Quoted log lines are the kernel's transmission, not the builder's reconstruction: if the log does not contain a theorem's profile line, that theorem is stamped from the log's silence honestly (NOT PRINTED at this build / outcome (c) for that row), never filled in from the command list, from GL-2, or from a copied olean.
3. **Hypothesis-grade strain (Rule 10).** A clean profile (`[propext, Quot.sound]` or cleaner) exhibits the *provenance* of the quoted conditional theorems, never an `f`, never `¬PEqNP` unconditionally. Outcome (a) below therefore upgrades only the audit subclaim of GL-1 row 47 (NOT SEARCHED → receipt at named rev), at the unchanged grade SPEC-GRADE-HYPOTHESIS for rows 2–4. The premise side stays formally open in every statement quoted.
4. **Fig 2 :40 — one pool, not two witnesses.** One pool each, counted once: (a) the scratch-clone body vs the GL-2 public fetch vs the local lane copy (CRLF-normalized identical, §3.2 — same body, one witness); (b) the scratch manifest pins vs the two lane manifests (same revs, §3.2 — one pin witness); (c) copied dependency oleans vs their sources in the source lane (same revs — the copy is a transport, not a corroboration). The build log is the only new witness this room mints, and it witnesses only what it prints.
5. **Fig 8 :39 scope.** If the build does not reach the module compile, outcome (c) names the exact stage reached with log excerpts. NOT BUILT is a budget fact about this pass, never ABSENT for the profiles, and never a metaframe result.
6. **Fig 9 :60 applied.** Rev hashes, byte counts, elapsed seconds, and robocopy tallies are budget/filter objects; the quoted `#print axioms` output lines are the witnesses for the §8 stamps. No tally in §3 hands down a verdict about any theorem's profile.
7. **Fig 6 :21 applied (limited).** This room mints nothing inside the corridor closure: the module, its dependencies, and its profiles are all imported by building across closures (tether-lean lane, upstream lanes). A mint-shaped claim ("the corridor can now take the audit as cleaner than the log says") would violate this strain and is refused in §8 wherever the log is silent.

## 5. GRADE FENCE — kept throughout

**AUDIT-PROFILE-CONFIRMED (kernel receipt at named rev)** ≠ SUPPLIED at any grade beyond provenance ≠ premise discharged. A profile line ≠ a new theorem. Opened-body (GL-2) ≠ kernel receipt (this room); copied dependency oleans ≠ copied verdicts (the module was recompiled in scratch, §3.3).

## 6. WORLD — build log quoted verbatim (per theorem)

Source: scratch `gl4/build_log.txt` (the one `lake build -v LeanReceipts.CryptomaniaChain`, §3.4 step 8), read back this pass (UTF-16 log, 3,550,922 bytes, 10,388 lines). Corroboration is not needed and not claimed: this log is the kernel's transmission and the sole witness for §8 (Fig 10 :42-44 strain §4.2).

Build frame lines (verbatim; the `✔`/`ℹ` job glyphs are ASCII-rendered here, all other characters verbatim):

```
lake : warning: FormalPapers: repository has local changes:
[9612/9613] Built LeanReceipts.CryptomaniaChain (1894s)
Build completed successfully (9613 jobs).
```

Counts over the whole log (read this pass; budget/filter objects, §4 strain 6): `error:` lines **0**; `sorryAx` occurrences **0**; `Classical.choice` occurrences **17** (one per printed profile); `Built LeanReceipts.CryptomaniaChain` lines **1**; `Replayed LeanReceipts.CryptomaniaChain` lines **0** — the target module was compiled in scratch, not replayed from a copied trace. Dependency jobs in the same log are `Replayed`/`Ran …:irArts` (4,799 `Replayed` lines total): their replayed traces carry the source lane's absolute `LEAN_PATH`s (e.g. the Selman replay trace begins `LEAN_PATH=C:\Users\Admin\Desktop\decode\LeanReceipts\.lake\packages\Cli\.lake\build\lib\lean;…`), whereas the target module's own `Built` trace carries scratch paths and the pinned toolchain (excerpt, ends truncated, middle verbatim):

```
trace: .> LEAN_PATH=C:\Users\Admin\Documents\PvNP-thread\gl4\tether-lean\.lake\packages\Cli\.lake\build\lib\lean;…;C:\Users\Admin\Documents\PvNP-thread\gl4\tether-lean\.lake\build\lib\lean c:\Users\Admin\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe C:\Users\Admin\Documents\PvNP-thread\gl4\tether-lean\LeanReceipts\CryptomaniaChain.lean -o C:\Users\Admin\Documents\PvNP-thread\gl4\tether-lean\.lake\build\lib\lean\LeanReceipts\CryptomaniaChain.olean -i C:\Users\Admin\Documents\PvNP-thread\gl4\tether-lean\.lake\build\lib\lean\LeanReceipts\CryptomaniaChain.ilean -c C:\Users\Admin\Documents\PvNP-thread\gl4\tether-lean\.lake\build\ir\LeanReceipts\CryptomaniaChain.c --setup C:\Users\Admin\Documents\PvNP-thread\gl4\tether-lean\.lake\build\ir\LeanReceipts\CryptomaniaChain.setup.json --json
```

Emitted `#print axioms` results — all 17 lines the body prints (:285–301), verbatim, in log order (the :299 and :300 profiles wrap onto two continuation lines in the log; line breaks preserved):

```
info: LeanReceipts/CryptomaniaChain.lean:285:0: 'CryptomaniaChain.chain_owf_not_pEqNP_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:286:0: 'CryptomaniaChain.chain_pEqNP_no_owf_avg' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:287:0: 'CryptomaniaChain.chain_pEqNP_no_owf_worst' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:288:0: 'CryptomaniaChain.chain_pEqNP_no_owf_lengthWorst' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:289:0: 'CryptomaniaChain.chain_selman_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:290:0: 'CryptomaniaChain.chain_avg_to_worst' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:291:0: 'CryptomaniaChain.chain_bitByBitInverter' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:292:0: 'CryptomaniaChain.chain_inversionLanguage_inNP' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:293:0: 'CryptomaniaChain.chain_premise_tfae' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:294:0: 'PaperLib.Computability.exists_polyTime_preimage_solver' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:295:0: 'PaperLib.Computability.inNP_prefixPreimageLang' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:296:0: 'PaperLib.Computability.IsAverageCaseOneWay.not_pEqNP' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:297:0: 'PaperLib.Computability.IsWorstCaseOneWay.not_pEqNP' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:298:0: 'PaperLib.Computability.IsLengthWorstCaseOneWay.not_pEqNP' depends on axioms: [propext, Classical.choice, Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:299:0: 'PaperLib.Computability.IsAverageCaseOneWay.exists_worstCaseOneWay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:300:0: 'PaperLib.Computability.selman_exists_worstCaseOneWay_iff_not_pEqNP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: LeanReceipts/CryptomaniaChain.lean:301:0: 'PaperLib.Computability.Complexity.pEqNP_tfae' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Olean receipt (read this pass): scratch-built `…/gl4/tether-lean/.lake/build/lib/lean/LeanReceipts/CryptomaniaChain.olean` — 43,248 bytes, SHA-256 `047784CB8F6FADD622B0C039ABE4DFB1291B526E375F1C615CBDCC3F54E10F53`. The source lane's prebuilt olean (read-only compare, not copied, §3.3) is 43,200 bytes, SHA-256 `697A7CF9B554E26319F40A31D309D61037BF8E001CA9E75E69A8FDB93495CE63` — a different hash (different setup paths/lane), recorded so no olean-identity claim is made or needed: the receipt is the emitted log lines above, from the scratch `Built` job.

## 7. READING RULE FOR SECTION 8

Section 6 quotes the build log only; section 8 stamps. Any theorem whose profile line does not appear in §6 is stamped NOT PRINTED (with the §6 stage receipt), never averaged across theorems and never filled from the :285–301 command list.

## 8. VERDICT TABLE — per-theorem profile stamps

Stamp key (exactly one per row, outcome letters as named before search in §1): **(a) AUDIT-PROFILE-CONFIRMED** / **(b) AUDIT-PROFILE-DELTA** / **(c) AUDIT-BUILD-NOT-BUILT**. Claimed profile under test (verbatim, `CryptoChainSpec.lean`:23–24): "the audit [propext, Quot.sound] or cleaner". Every printed profile in §6 is `[propext, Classical.choice, Quot.sound]` — the claimed pair **plus** `Classical.choice` — so every row below is (b), never (a): no row is cleaner, none omits choice, none carries `sorryAx`. A-labels are this room's row keys; the log line (§6) is the sole basis for each stamp.

| # | Theorem (printed at) | Profile emitted (§6) | Stamp | Basis |
|---|---|---|---|---|
| A1 | `PaperLib.Computability.IsAverageCaseOneWay.not_pEqNP` (:296) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :296 quoted §6: `Classical.choice` present beyond the claimed `[propext, Quot.sound] or cleaner`. GL-1 row 2's grade theorem: provenance audit DELTA; grade/hypothesis unchanged (§4 strain 3). |
| A2 | `PaperLib.Computability.IsWorstCaseOneWay.not_pEqNP` (:297) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :297 quoted §6. GL-1 row 3: same disposition as A1. |
| A3 | `PaperLib.Computability.IsLengthWorstCaseOneWay.not_pEqNP` (:298) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :298 quoted §6. GL-1 row 4: same disposition as A1. |
| A4 | `PaperLib.Computability.selman_exists_worstCaseOneWay_iff_not_pEqNP` (:300) | `[propext, Classical.choice, Quot.sound]` (wrapped, §6) | **(b) AUDIT-PROFILE-DELTA** | Log :300 + 2 continuation lines quoted §6. |
| A5 | `PaperLib.Computability.exists_polyTime_preimage_solver` (:294) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :294 quoted §6 — the body does print this face, and it carries choice. |
| A6 | `CryptomaniaChain.chain_bitByBitInverter` (:291) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :291 quoted §6 — the consumption face printed by the body, same delta (delegates to A5, §6.7 of GL-2). |
| A7 | `CryptomaniaChain.chain_selman_iff` (:289) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :289 quoted §6 (delegates to A4). |
| A8 | `CryptomaniaChain.chain_owf_not_pEqNP_avg` (:285) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :285 quoted §6. |
| A9 | `CryptomaniaChain.chain_pEqNP_no_owf_avg` (:286) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :286 quoted §6. |
| A10 | `CryptomaniaChain.chain_pEqNP_no_owf_worst` (:287) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :287 quoted §6. |
| A11 | `CryptomaniaChain.chain_pEqNP_no_owf_lengthWorst` (:288) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :288 quoted §6. |
| A12 | `CryptomaniaChain.chain_avg_to_worst` (:290) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :290 quoted §6. |
| A13 | `CryptomaniaChain.chain_inversionLanguage_inNP` (:292) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :292 quoted §6. |
| A14 | `CryptomaniaChain.chain_premise_tfae` (:293) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :293 quoted §6. |
| A15 | `PaperLib.Computability.inNP_prefixPreimageLang` (:295) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :295 quoted §6. |
| A16 | `PaperLib.Computability.IsAverageCaseOneWay.exists_worstCaseOneWay` (:299) | `[propext, Classical.choice, Quot.sound]` (wrapped, §6) | **(b) AUDIT-PROFILE-DELTA** | Log :299 + 2 continuation lines quoted §6. |
| A17 | `PaperLib.Computability.Complexity.pEqNP_tfae` (:301) | `[propext, Classical.choice, Quot.sound]` | **(b) AUDIT-PROFILE-DELTA** | Log :301 quoted §6. |

**Overall stamp: (b) AUDIT-PROFILE-DELTA at rev `16bdc84ccdd7ea5bbb2444b5455d8390e28c33d9`** — all 17 printed theorems carry `Classical.choice` in addition to the claimed `[propext, Quot.sound]`; none is cleaner; `sorryAx` appears in no profile (0 occurrences in the log). Outcome (c) does not occur: the build completed (`BUILD_EXIT=0`, `Build completed successfully (9613 jobs)`), so no stage receipt is owed.

**Effect (main-session stamp actions, not rewritten here):** GL-1 row 47's audit subclaim moves from GL-2's NOT SEARCHED to a kernel receipt at named rev with stamp DELTA. The citation gloss "the audit [propext, Quot.sound] or cleaner" (`CryptoChainSpec.lean`:23–24) is delta'd by exactly one standard-axiom component on every printed theorem; GL-1 row 47 and the 1390 header stay as banked history, the delta is a new scoped fact (branch (b) in §11), under that file's own pre-registered falsifier at :47–49 ("DEFAULT: a kernel-recheck of the upstream audit at tether-lean showing a delta - the correspondence face closes" — quoted §11). A DELTA profile is **not** a refutation of any theorem: the theorems stand kernel-built at this rev with the standard three-axiom allowlist; what closes is only the narrower `[propext, Quot.sound]`-or-cleaner profile claim. Rows 2–4 keep GL-2's body-verified provenance at SPEC-GRADE-HYPOTHESIS (statements unchanged; profiles are provenance metadata, Rule 10 strain §4.3); no premise is supplied in any branch.

## 9. SIX-QUESTION AUDIT

1. **Where did you start, and how far have you come?** Started from GL-2's V6 split (consumption body CONFIRMED-opened; audit-profile subclaim NOT SEARCHED because the body `:285–301` prints commands only) with ceiling `AUDIT-RECEIPT-ASSESSED-AT-NAMED-REV`. Ended with the one scratch build completed at HEAD `16bdc84…` (exit 0, 9,613 jobs, wall 2365.7 s) and all 17 printed profiles quoted from the log: 17/17 **(b) AUDIT-PROFILE-DELTA** (choice present), 0 confirmed, 0 not-built. Description narrowed by one axiom component on every row; reach unchanged (no premise supplied, no P/NP verdict either way, by registration).
2. **What traction held?** Tether quoted verbatim before verdicts (§4: Fig 9 :60, Fig 8 :39, Fig 10 :42-44, Fig 2 :40, Rules 10/11) with the mandatory command-list ≠ results strain (§4.1) and the builder-cannot-author strain (§4.2); census before the world (§3: clone rev, targets, named reuse, full command list); kernel receipt obtained (the scratch `Built` job, trace with gl4 paths + `leanprover--lean4---v4.36.0`). Refused terms with what refused them: "`[propext, Quot.sound]` or cleaner" (log :285–301 every line names `Classical.choice`); "copied olean = receipt" (own olean not copied, §3.3; `Replayed LeanReceipts.CryptomaniaChain` count 0, `Built` count 1); "replayed deps = stale receipt" (replay is dependency transport only; the module's own trace is scratch-pathed, §6); "delta = theorem refuted" (profiles are provenance; statements unchanged, §8); "NOT BUILT possible reading" (`BUILD_EXIT=0` + completion line; outcome (c) refused for every row).
3. **What is still open, and what would close it?** (i) The row-47/`CryptoChainSpec` audit gloss restamp (DELTA at named rev) — closable by a main-session stamp action (§11 branch (b)), no new build. (ii) *Why* `Classical.choice` enters each upstream proof (which constructions consume it) — not decided here; closable only by an upstream proof-body audit at `73c76b4…`, a different closure from this receipt, registration required if opened. Whether choice-free reproofs of the same statements exist is likewise undecided by profiles alone. (iii) GL-3's Selman-1992 body cell — untouched here, its own registered room.
4. **What did the aggregate surface (unbundled)?** The audit tail decomposes into: three upstream grade theorems (A1–A3) at one identical profile; the upstream equivalence (A4) and inverter (A5) at the same profile; the consumption delegations (A6–A14) inheriting it term-for-term; and three further upstream faces (A15–A17) at the same profile. No averaging was performed: each row carries its own quoted log line, and the two wrapped profiles (A4, A16) were read across their continuation lines, not truncated. The uniformity is itself the finding's shape — the delta is systematic (choice via the shared upstream dependencies), not a one-row outlier — stated per row, never as a summed verdict.
5. **Status per item?** MUST-REMAIN-TRUE: HEAD `16bdc84…` and pins as in §3 (measured this pass); `BUILD_EXIT=0` / `Build completed successfully (9613 jobs)`; the 17 quoted profile lines; 0 `error:`/`sorryAx` in the log; Fig 8 :39 / Fig 9 :60 / Fig 10 :42-44 caps; Rules 10/11; hypothesis grade of rows 2–4 unchanged; route ceiling. POSSIBLY TRUE: choice-free versions of some/all of these statements are provable by other proof routes (nothing here excludes them; the receipt covers only the built forms at this rev). EXCLUDED: "`[propext, Quot.sound]` or cleaner" for any of the 17 built forms at this rev; any `sorryAx` dependence in a printed profile; any P=NP / P!=NP claim; ABSENT readings of unprinted cells.
6. **Which is a room?** None is opened by this artifact. The restamp (branch (b)) is a main-session stamp action; the upstream choice-provenance audit is a named candidate piece needing its own registration (distinct closure: proof-body dependence vs build receipt) — named in §11 only. Re-running this build or re-reading the command list would be repetition (five-failures #5).

## 10. FIVE-NAMED-FAILURES CHECK

1. **Renamed closure?** Refused: command list (:285–301) is not results (§4 strain 1; GL-2's closure spent, this room's is the kernel receipt); profile-cleanliness is not statement validity (DELTA rows' theorems stand built, §8); replayed dependency traces are not the module's receipt (`Built` count 1 vs `Replayed` count 0 for the target, §6); a delta in the audit gloss is not a demotion of GL-2's body-verified rows 2–4 (different objects).
2. **Anchor read too narrowly?** Refused: three anchors kept apart — rev pins (HEAD/manifest, §3) for *which* code, the scratch-pathed `Built` trace for *where* the module compiled, the emitted `info:` lines for *what* the kernel printed. No lakefile comment ("revs identical") was accepted as a receipt; no `#print` command was accepted as a profile (Fig 9 :60).
3. **Inert vocabulary?** Refused: "AUDIT-PROFILE-DELTA", "Built-not-Replayed", "named reuse", "SPEC-GRADE-HYPOTHESIS" each change a row's stamp if deleted (deleting DELTA would falsely confirm the `[propext, Quot.sound]` gloss; deleting Built-not-Replayed would hide the copy-out boundary; deleting the hypothesis grade would falsely promote rows 2–4).
4. **Descriptive pricing?** Refused as verdict-pricing: elapsed seconds (clone 1.61 s; robocopy 3978.4 s over 378,184 files / 14.975 GB; build 2365.7 s wall, module job 1894 s), byte sizes, and job counts are budget objects with denominators stated in §3/§6, never summed into a profile verdict (Fig 9 :60). The two currencies (bits: bytes/hashes; actions: seconds/jobs) are reported side by side, never added.
5. **Repetition as traction?** Refused: exactly one build (§3.4 step 8); GL-2's body read is cited as prior closure, not re-run as reach; no theorem re-derived, no row re-stamped by citation alone. The single new objects are the emitted profile lines (§6) and their per-row stamps (§8).

## 11. NEXT PIECE — per branch (named only; no room opened)

Rule 11 gates applied per candidate (quoted §4): **(G1)** closure distinct from banked closures; **(G2)** DECIDES outcomes differ checkably (A≠B); **(G3)** fifth-failure distinctness stated; **(G4)** shadow stated before search. No room is opened by this artifact; each branch below names the main-session stamp action or the gated re-registration it feeds.

- **Branch (a) AUDIT-PROFILE-CONFIRMED (per theorem).** The GL-1 row-47 audit subclaim (GL-2 V6 NOT SEARCHED cell) becomes a kernel receipt at rev `16bdc84…`: main session stamps row 47's audit cell CONFIRMED-AT-NAMED-REV with the §6 quoted lines, grade unchanged (provenance only; rows 2–4 stay SPEC-GRADE-HYPOTHESIS, Rule 10 strain §4.3). No new room: a stamp action on banked rows, like GL-2 §8's effect note. G1/G2/G3 n/a (no opening); G4 shadow held: the receipt is not presented as a premise supply.
- **Branch (b) AUDIT-PROFILE-DELTA (per theorem).** The citation at `CryptoChainSpec.lean`:22–25 ("the audit [propext, Quot.sound] or cleaner") closes as a delta for the named theorem(s), under that file's own pre-registered falsifier (`CryptoChainSpec.lean`:47–49: "DEFAULT: a kernel-recheck of the upstream audit at tether-lean showing a delta - the correspondence face closes"). Main session restamps row 47's audit cell DELTA-AT-NAMED-REV quoting the §6 line (e.g. `Classical.choice` dependence named); history is not rewritten, the restamp is a new scoped note. No premise moves either way. G1 distinct (wording/provenance closure vs inventory closure); G2 outcomes differ (delta lands / delta refused at a cell); G3 distinct (the build log is the new object, not a body re-read); G4 shadow: letting a delta restamp silently demote the GL-2 body-verified rows 2–4 (different objects: profiles vs statements).
- **Branch (c) AUDIT-BUILD-NOT-BUILT.** The audit subclaim stays NOT SEARCHED (never ABSENT, Fig 8 :39) with the §6 stage receipt as its price: exact stage reached (clone / lakefile / deps fetch-copy / Mathlib build / module compile), elapsed and size data, and the reverser that would close it (e.g. a longer-budget rerun, a fresh `lake exe cache get` for Mathlib in scratch, or a machine with the deps already built — each a new build registration under lane discipline: imports first, axiom audit at file bottom is already in-body here, max concurrent leans, OLEAN verification). G1 distinct (kernel-receipt closure still unreached); G2 outcomes differ (built profiles / still-not-built with a later stage); G3 distinct (a rerun at a later stage is not repetition of a reached stage); G4 shadow: presenting NOT-BUILT as a profile delta or as absence of the theorems.
- **No other restamp in any branch:** GL-2 V2–V4/V5a body-verified provenance and V1/V5b cells are untouched by profiles (different objects); GL-3 (Selman 1992 body) remains its own registered room.

## 12. SOURCES GRADED

| Grade | Source (as opened/built) | Used for |
|---|---|---|
| PRIMARY-KERNEL-RECEIPT (this build) | Scratch `lake build -v LeanReceipts.CryptomaniaChain` log `gl4/build_log.txt` (exit 0, 9,613 jobs) + scratch-built `CryptomaniaChain.olean` (43,248 B, SHA-256 §6) | A1–A17 profile stamps (§8); the room's sole new witness |
| PRIMARY-BODY (scratch clone) | `IsaiahN/tether-lean` @ `16bdc84ccdd7ea5bbb2444b5455d8390e28c33d9`: `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `LeanReceipts/CryptomaniaChain.lean` (CRLF-normalized identical to GL-2 fetch, §3.2) | target name, pins, printed-command list (:285–301) |
| NAMED-REUSE (transport only) | Copied `.lake/packages` from `decode/LeanReceipts/.lake/packages` (robocopy, §3.3/§3.4 step 6; revs verified `73c76b4…`/`fc4f59e…` in scratch) | dependency oleans; explicitly NOT the module's own olean or verdict |
| LANE-PIN (read-only) | `decode/LeanReceipts/lake-manifest.json`; `PvNP-Lean/lean/lake-manifest.json` | rev-identity guard for the reuse (§3.2) |
| CORRIDOR-CITATION (under test) | `CryptoChainSpec.lean`:22–25 (audit gloss), :47–49 (DEFAULT falsifier); GL-1 row 47; ROOM GL-4 registration | the claim stamped in §8; not evidence for itself |
| CORRIDOR-PRIOR (closure spent) | `room_gl2_provenance_selman.md` §6.7 + V6 (body opened; audit subclaim NOT SEARCHED) | the starting cell this room receipts; not re-run as traction |
| LOCAL-IDENTICAL-COPY (one pool) | GL-2 public fetch `CryptomaniaChain_public.lean`; local lane body; source-lane prebuilt olean (hash §6) | CRLF identity + copy-boundary compares; never a second witness |

Scratch evidence (outside repo): `C:/Users/Admin/Documents/PvNP-thread/gl4/` — `clone_log.txt`, `copy_packages_log.txt`, `build_log.txt`, `tether-lean/` (clone at `16bdc84…` with copied `.lake/packages` and the scratch-built `.lake/build`). Nothing was vendored into the repo; no `.lean` file in either lane was touched (scratch tracked sources clean, §3.4 step 9); exactly one `lake build` was run, in scratch only.

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED (ROUTE CEILING). NO P=NP / P!=NP CLAIM; NO PREMISE SUPPLIED (HYPOTHESIS GRADE UNCHANGED). TWO GRADES NEVER MERGED. NOT FOUND / NOT SEARCHED / NOT BUILT NEVER ABSENT (Fig 8 :39). KERNEL ARBITER INVOKED (THE SCRATCH BUILD ITSELF: EXIT 0, 9613 JOBS; OUTCOME (b) AUDIT-PROFILE-DELTA ON ALL 17 PRINTED THEOREMS).
