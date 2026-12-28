# Build receipt — Tier B mint_152 (`FrontierB3bMint152`)

Command (serialized slot, 180 s per-attempt cap, verified child-`lean` kill on timeout):

```
powershell -ExecutionPolicy Bypass -File
C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
-Owner mint-152 -Command "cd lean; Set-Item env:LEAN_PATH .;
lake env lean -R . FrontierB3bMint152.lean -o FrontierB3bMint152.olean"
```

Working directory: `C:\Users\Admin\Desktop\decode\PvNP-Lean`.
Runner: `C:\Users\Admin\AppData\Local\Temp\opencode\mint152_build.ps1`
(external to the repo); logs `C:\Users\Admin\AppData\Local\Temp\opencode\mint152_attempt{1,2,3}.log`.
On timeout the runner kills every `lean.exe` PID and verifies `Get-Process lean`
is empty. Verification runner: `...\mint152_verify.ps1`, log `...\mint152_verify.log`.

| Attempt | Wall time | Result | Notes |
| --- | --- | --- | --- |
| 1 | 57.9 s | `EXIT=1`, `LEAN_PROCS=0` | `Mint27` namespace prefixes on `gateFinSum`/`eval_gateFinSum`/`deg_gateFinSum`; `Finset.sup` codomain ambiguity (`OrderBot ℝ`); stray `n` in `filter_upwards`; `if_neg`/`push_neg` deprecation warnings |
| 2 | 15.2 s | `EXIT=1`, `LEAN_PROCS=0` | `simp only [apply_ite]` no progress on `PolyF2Gate.eval`; `.trans` on `DegreeBound` (∀-Prop); un-unfolded `let D` before `rw`; extra `ring` after `field_simp` |
| 3 | 14.0 s | `EXIT=1`, `LEAN_PROCS=0` | Three elaboration errors: `Finset.sum_filter` pattern under `.eval v`, `hD` needing an extra `k` index for the summed coordinate, `Finset.le_sup` needing explicit `s`/`f` arguments |

3/3 room compile attempts used. Final repairs applied with **NO fourth room compile**
(Mint149/Mint151 precedent); `refusal_runtime_budget_152` BOOKED. `VERIFY
Get-Process lean count=0` on every attempt and at session end; no child-`lean`
orphan, no machine overload.

## Kernel grade (main-session verification, outside the room's fixed sliderule)

`BUILD-END owner=mint-152 EXIT=0` (15.4 s, `LEAN_PROCS=0`), 0 errors, 0 warnings,
0 `sorryAx`. All 12 `#print axioms` lines report only `[propext, choice, Quot.sound]`
(or the `[Quot.sound]` subset):

- `closureGamma152`
- `weight_eq_boolSum`
- `oneHotSumBits_eq_unaryIndicatorSum152`
- `binaryDigitLiftPoly_eval`
- `binaryDigitLiftPoly_degreeBound`
- `ctwBinaryLiftedShape152`
- `ctwBinaryShapeMatches152`
- `ctwBinaryLift_to_1hotSUMPointwiseTilde152`
- `ctwBinaryLift_conditionalFrontierTransfer152`
- `ctwBinaryLift_cannotDeliverRefutedField152`
- `ctwBinaryFrontierLinkAbsence152`
- `mint152_verdict`

No `sorry`, `admit`, `axiom`, or `native_decide` introduced. File size 26,753 bytes
(< 100 KB target). The imported cslib CTW machinery brings no extra axioms beyond
the trio. No sliderule/tolerance widening, no P=NP / P!=NP claim.
