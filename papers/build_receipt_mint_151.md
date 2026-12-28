# Build receipt — Tier B mint_151 (`FrontierB3bMint151`)

Command (serialized slot, 180 s per-attempt cap, verified child-`lean` kill):

```
powershell -ExecutionPolicy Bypass -File
C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
-Owner mint-151 -Command "cd lean; Set-Item env:LEAN_PATH .;
lake env lean -R . FrontierB3bMint151.lean -o FrontierB3bMint151.olean"
```

Working directory: `C:\Users\Admin\Desktop\decode\PvNP-Lean`.
Runner: `C:\Users\Admin\AppData\Local\Temp\opencode\mint151_build.ps1`
(external to the repo); logs `C:\Users\Admin\AppData\Local\Temp\opencode\mint151_attempt{1,2,3}.log`.
On timeout the runner kills every `lean.exe` PID and verifies `Get-Process lean`
is empty. An initial launcher quoting error aborted in 0.3 s before launching
`lean`, so it consumed no compile attempt.

| Attempt | Wall time | Result | Notes |
| --- | --- | --- | --- |
| 1 | 182.2 s | `TIMEDOUT=True`, `LEAN_PROCS=0` | `lean` PID killed and verified empty; stale `build-1.lock` reclaimed (owner pid dead); import-heavy elaboration exceeded cap |
| 2 | 112.5 s | `EXIT=1`, `LEAN_PROCS=0` | Namespace opens (`Cslib`, `MvPolynomial`), `Mint150.ClosureGamma150`, `bitVal_pow` orientation, `sum_fiberwise_of_maps_to` direction, `MvPolynomial.as_sum` rewrite scope, `adviceToAchoice` signature, universe metavariable in `CTWShapeMatches151` |
| 3 | 12.9 s | `EXIT=1`, `LEAN_PROCS=0` | Three remaining errors: `zmod2_mul_eq_ite_one`, `mvPolyToGate_eval` fiberwise-sum rewrite, `card_filter_comp_equiv` under-annotated `_`; plus 9 unused/style warnings |

3/3 compile attempts used. Final repairs applied with **NO fourth compile**
(Mint149 precedent); `refusal_runtime_budget_151` BOOKED. `VERIFY
Get-Process lean count=0` on every attempt and at session end; no child-`lean`
orphan, no machine overload.

## Kernel grade (honest)

**No `BUILD-END owner=mint-151 EXIT=0` receipt** for the repaired file; no
verified `sorryAx` count and no complete axiom receipt. Partial `#print axioms`
receipts from attempt 3 report only `[propext, choice, Quot.sound]` for:

- `closureGamma151`
- `ctwSourceTheorem151`
- `ctwPartitionMachinery151`
- `mvPolyToGate_degreeBound`
- `dens_filter_eq_card_div_card_real`
- `adviceToAchoice`
- `card_filter_comp_equiv`
- `ctwTarget_ne_oneHotSumBits151`
- `ctwNoDirectOneHotSumBitsIdentification151`

All other attempt-3 `#print axioms` lines report `[propext, sorryAx, choice,
Quot.sound]` solely because of the three unrepaired errors in the same file;
the final repairs remove those errors by construction (uncompiled). No
`sorry`, `admit`, `axiom`, or `native_decide` introduced. File size 28,601 bytes
(< 100 KB target). No sliderule/tolerance widening, no P=NP / P!=NP claim.
