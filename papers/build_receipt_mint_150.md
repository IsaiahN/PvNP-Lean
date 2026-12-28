# Build receipt — Tier B mint_150 (`FrontierB3bMint150`)

Command (serialized slot, 180 s per-attempt cap, verified child-`lean` kill):

```
powershell -ExecutionPolicy Bypass -File
C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
-Owner mint-150 -Command "cd lean; Set-Item env:LEAN_PATH .;
lake env lean -R . FrontierB3bMint150.lean -o FrontierB3bMint150.olean"
```

Working directory: `C:\Users\Admin\Desktop\decode\PvNP-Lean`.
Runner: `C:\Users\Admin\AppData\Local\Temp\opencode\mint150_build.ps1`
(external to the repo); logs
`C:\Users\Admin\AppData\Local\Temp\opencode\mint150_attempt{1,2,3}.log`.
On timeout the runner kills every `lean.exe` PID and verifies
`Get-Process lean` is empty; no attempt timed out. (An initial launcher
quoting error aborted in 0.3 s before launching `lean`, so it consumed no
compile attempt.)

| Attempt | Wall time | Result | Notes |
| --- | --- | --- | --- |
| 1 | 16.9 s | `EXIT=1` | `noncomputable` needed for `descPrice150`/`actionPrice150`; `norm_num` recursion depth on large finset; structure vs Prop for `¬ SubcubeGluingBond150`; `Finset.sum_image` pattern mismatch on `Subcube68` subtype |
| 2 | 13.2 s | `EXIT=1` | `Finset.sum_image` named-argument order (`g` = image map, `f` = summand) |
| 3 | 10.4 s | `EXIT=0` | 0 errors, 0 warnings, 23 `#print axioms` lines, trio axioms only |

`VERIFY Get-Process lean count=0` on all three attempts and at session end.
No child-`lean` orphan, no machine overload. 3/3 compile attempts used, within
the fixed sliderule (no fourth compile).

## Kernel grade

**`BUILD-END owner=mint-150 EXIT=0`**, 0 errors, 0 warnings. All 23
`#print axioms` lines report only `[propext, choice, Quot.sound]`;
0 `sorryAx`; no `sorry`, `admit`, `axiom`, or `native_decide` introduced; no
large `decide` blobs. File size 22,051 bytes (< 100 KB target). No
sliderule/tolerance widening, no P=NP/P!=NP claim.
