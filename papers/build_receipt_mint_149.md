# Build receipt — Tier B mint_149 (`FrontierB3bMint149`)

Command (serialized slot, 180 s per-attempt cap, verified child-`lean` kill):

```
powershell -ExecutionPolicy Bypass -File
C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
-Owner mint-149 -Command "cd lean; Set-Item env:LEAN_PATH .;
lake env lean -R . FrontierB3bMint149.lean -o FrontierB3bMint149.olean"
```

Working directory: `C:\Users\Admin\Desktop\decode\PvNP-Lean`.
Runner: `C:\Users\Admin\AppData\Local\Temp\opencode\mint149_build.ps1`
(external to the repo); logs
`C:\Users\Admin\AppData\Local\Temp\opencode\mint149_attempt{1,2,3}.log`.
On timeout the runner kills every `lean.exe` PID and verifies
`Get-Process lean` is empty; no attempt timed out.

| Attempt | Wall time | Result | Notes |
| --- | --- | --- | --- |
| 1 | 32.7 s | `EXIT=1` | `Fintype Subcube68` instance missing; `Finset.sum_involution` subgoal order; `ZMod 2` negation vs `a + a = 0`; `hpair` nonneg goal |
| 2 | 20.9 s | `EXIT=1` | `C68` membership projections through `List.Mem`; `∑ j in s` notation (Lean 4 uses `∑ j ∈ s`); `x0_68` distinctness; `ZMod 2` `0 = 2` arithmetic |
| 3 | 35.7 s | `EXIT=1` | Budget arithmetic `change`, `div_pow`/`mul_pow` rewrite order, `sigmaEquiv68` dependent type rewrite, `Finset.card` of filtered `List.finRange 68`, `Finset.single_le_sum` implicit `f`, `rw [hsw]` under cast in `windowGood_subcube68`, pair-sum card simplification |

`VERIFY Get-Process lean count=0` on all three attempts. No child-`lean`
orphan, no machine overload.

## Sliderule closure ([A])

3/3 compile attempts consumed (all well under 180 s). Per the fixed
sliderule, **no fourth compile attempt was run**. The final repairs
(replacing `rw`-dependent casts by definitional `sigma68`/`r68`,
`by decide` on small finite cards/sums, `∑ i ∈ rest` notation, explicit
`Finset.single_le_sum (f := ...)`, `windowDev68_sq_149` separated
rewrite, `Finset.sum_insert`+`sum_singleton` for the pair sum, and
`simpa [Mint73.SampleBad73, Mint65.windowDev]` restatement of the bad
inequalities) were applied without a fourth compile, following the
Mint147 repair-round precedent. `refusal_runtime_budget_149` is BOOKED.

## Kernel grade

**NO `EXIT=0` receipt.** 0 verified `#print axioms` lines, 0 verified
`sorryAx` count, 0 verified warning count. Main-session kernel
verification is required before any discharge claim. No `sorry`,
`admit`, `axiom`, or `native_decide` was introduced; file size 24,544
bytes (< 100 KB target). No P=NP/P!=NP claim.
