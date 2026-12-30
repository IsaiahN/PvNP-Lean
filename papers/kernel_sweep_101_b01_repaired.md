# ROOM `tierc_102` / TASK 1 — b01 REPAIR (FRESH BUDGET AFTER `refusal_runtime_budget_101_b01`)

```
DECIDES:     Does the single mechanical repair of line 62 in
             lean/FrontierKernelSweep101_b01.lean, copying it to
             lean/FrontierKernelSweep101_b01_repaired.lean with a properly
             typed ℚ ↪ List Bool embedding (toFun q := encProd encIntBin
             encNat (q.num, q.den); inj' via (encProd ...).injective + Rat.ext),
             yield a kernel-grade EXIT=0 receipt with no theorem statement or
             assumption changed? YES — EXIT=0, 74/74 `#print axioms` lines
             strictly within [propext, Classical.choice, Quot.sound],
             0 `sorryAx`, 0 warnings, 0 errors. No 4th compile was spent in
             the previous room's budget; this is a NEW room with its own
             declared 3 × 180 s.
HOURS:       Fixed sliderule [A] declared BEFORE attempt 1: 3 compile attempts
             × 180 s wall-clock per batch file under lean-build-slot.ps1
             -Owner tierc-102; no re-widening. One command-context path error
             (workdir was decode instead of decode\PvNP-Lean, so `cd lean`
             failed before Lake/Lean launched), then 1 real compile EXIT=0 in
             13 s. `refusal_runtime_budget_101_b01` is NOT re-booked here;
             the prior room's booking stands unchanged.
PRIOR CASE:  `papers/kernel_sweep_101_b01.md` (50 candidates; 3/3 EXIT=1 on
             the single `encProd encIntBin encNat` type error at line 62;
             `refusal_runtime_budget_101_b01` booked),
             `lean/FrontierKernelSweep101_b02.lean` :61–66 (same certified
             repair pattern already kernel-receipted in b02),
             `papers/kernel_sweep_101_b02.md` :63–76 (known-good build command
             and axiom audit format).
ANALOGUE:    Import inspection desk (Fig 6 :30): actors = the 50 field-native
             mechanisms of b01; currency = exact integer/rational/order;
             anchor = `#print axioms` receipt. The single mechanical repair
             changes the encoding plumbing only; effects travel, causes do not.
LIMIT:       `ClosureGamma101b01 := FrontierTierC49.ClosureGamma49`, witnessed
             by `closureGamma101b01` (trio-only). Declared as a formal condition
             per room ([D]); the universe outside it is unclosed and a compound
             of ∞. `hAbs` and `hPP` are never inhabited and never used as
             hypotheses of a proved bridge; no unconditional P=NP or P≠NP claim.
```

**Verbatim between-room questions (include verbatim in your papers):**
[A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
[B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
[C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
[D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

---

## Exact single mechanical repair

File copied verbatim from `lean/FrontierKernelSweep101_b01.lean` (1068 lines, 57,163 bytes) to `lean/FrontierKernelSweep101_b01_repaired.lean` (1072 lines, 57,369 bytes). Unified diff against the source — **one hunk, line 62 only**, no theorem statement, no assumption, no candidate `def`, no helper other than `encRat101` changed:

```lean
-def encRat101 : ℚ ↪ List Bool :=
-  encProd encIntBin encNat
+def encRat101 : ℚ ↪ List Bool where
+  toFun q := encProd encIntBin encNat (q.num, q.den)
+  inj' a b h := by
+    have hp : (a.num, a.den) = (b.num, b.den) :=
+      (encProd encIntBin encNat).injective h
+    exact Rat.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)
```

The embedding is properly typed `ℚ ↪ List Bool`: `toFun` pairs the exact numerator (`Int`) and denominator (`Nat`), and `inj'` lifts list-equality through `encProd` injectivity to pair equality, then applies `Rat.ext` to numerator and denominator equality. Sole import remains `FrontierTranslation95` (in-repo); namespace `FrontierKernelSweep101_b01` preserved so all 74 `#print axioms` names are unchanged.

## Exact compile receipts (fixed budget 3 × 180 s, serialized slot `-Owner tierc-102`)

Command (workdir `C:\Users\Admin\Desktop\decode\PvNP-Lean`):

```
powershell -NoProfile -ExecutionPolicy Bypass -File
  "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run
  -Owner tierc-102 -Command
  "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierKernelSweep101_b01_repaired.lean -o FrontierKernelSweep101_b01_repaired.olean"
```

| Attempt | Result | Wall clock | Exact errors / notes |
|---|---|---:|---|
| 1 | `EXIT=1` | 4.1 s | Command-context error only: workdir was `decode`, so `cd lean` reported `Cannot find path 'C:\Users\Admin\Desktop\decode\lean'`; Lake/Lean never opened the file. Log: `build_tierc102_b01_repaired_1.log`. |
| 2 | **`EXIT=0`** | 13 s | 0 errors, 0 warnings. `lean/FrontierKernelSweep101_b01_repaired.olean` = 451,664 bytes; `.lean` = 57,369 bytes. Log: `build_tierc102_b01_repaired_2.log` (UTF-16), `build_tierc102_b01_repaired_2.utf8.log` (UTF-8 transcription for audit). |

Budget used: 1 real Lean compile of the repaired file (attempt 2), attempt 1 was a pre-Launch path-context error; **well within 3 × 180 s**, no tolerance widened ([A]).

## Axiom audit (attempt 2)

**74/74** `#print axioms` lines strictly within `[propext, Classical.choice, Quot.sound]`: **61/74** exactly `[propext, Classical.choice, Quot.sound]`, **13/74** "does not depend on any axioms" (empty set, strict subset of the approved trio). **0 `sorryAx`**, **0 `sorry`/`admit`/`axiom`/`native_decide`**, 0 `error:`, 0 `warning:`. **KERNEL GRADE MET.**

## Ledger

`encRat101` is now kernel-receipted trio-only. `hAbs` and `hPP` remain uninhabited; `REACHABILITY` = 0, `CROSSES` = 0. `refusal_runtime_budget_101_b01` from the previous room is not revoked and no fourth compile was charged to that room's budget; this room books no new refusal.
