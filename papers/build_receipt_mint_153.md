# Build receipt — mint_153 (`lean/FrontierB3bMint153.lean`)

Wrapper: `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-153 -Command "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierB3bMint153.lean -o FrontierB3bMint153.olean"`.

## Room budget ([A], fixed before the room, not re-widened)

At most 3 compile attempts × 180 s wall-clock, with verified child-`lean` kill on timeout (`Get-Process lean` empty on every exit).

| Attempt | Owner | Wall | Result | Cleanup |
|---|---|---|---|---|
| 1 | `mint-153` | 185.2 s | timeout, `EXIT=1`, no diagnostics emitted | lean PID 5736 killed; `LEAN_PROCS=0` |
| 2 | `mint-153` | 0.6 s | wrapper argument-quoting error (no `lean` launched) | `LEAN_PROCS=0` |
| 3 | `mint-153` | 176.1 s | timeout, `EXIT=1`, no diagnostics emitted | lean PID 11176 killed; `LEAN_PROCS=0` |

3/3 room attempts consumed. Final repairs applied with **NO fourth room compile**; `refusal_runtime_budget_153` BOOKED. No sliderule or tolerance widened.

## Kernel grade (main-session verification, outside the room's fixed sliderule)

`BUILD-END owner=mint-153-verify4 EXIT=0` (11.7 s), followed by final comment-only recheck `BUILD-END owner=mint-153-final EXIT=0` (11.6 s). 0 errors, 0 warnings, 0 `sorryAx`, `Get-Process lean` empty. All 13 `#print axioms` lines report only `[propext, Classical.choice, Quot.sound]`:

- `closureGamma153`
- `instN153_tendsto`
- `instN153_upper`
- `G1WholeCube153`
- `G2Parameter153`
- `G3Degree153`
- `G4Error153`
- `frontierShapeInstantiation153`
- `not_frontierShapeAbsence153`
- `oneHotSUMPointwiseTilde153`
- `ctwUnconditionalFrontierTransfer153`
- `priceSeparationAndDisagreements153`
- `mint153_verdict`

No `sorry`, `admit`, `axiom`, or `native_decide` introduced. Imported cslib CTW machinery brings no extra axioms beyond the trio. File size 20,721 bytes (< 100 KB target).

Verdict: **CLOSED** (G1–G4 discharged unconditionally; `FrontierShapeAbsence153` REFUTED; `Mint152.FrontierLinkRequirement152 ε W0` / `Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0` delivered unconditionally in `closure(Γ)`) + `refusal_runtime_budget_153`. No P=NP / P!=NP claim.
