# Build receipt — Tier B mint_148 (`FrontierB3bMint148`)

Command (serialized slot, 180 s per-attempt cap via PowerShell job +
`Wait-Job -Timeout 180`, child `lean` killed on timeout):

```
powershell -ExecutionPolicy Bypass -File
C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
-Owner mint-148 -Command "cd lean; Set-Item env:LEAN_PATH .;
lake env lean -R . FrontierB3bMint148.lean -o FrontierB3bMint148.olean"
```

Working directory: `C:\Users\Admin\Desktop\decode\PvNP-Lean`.
Logs: `mint148_build1.log` (attempt 1, `EXIT=1`, 4 errors + 1 warning),
`mint148_build2.log` (attempt 2, `EXIT=0`, 0 errors, 0 warnings).
Budget: 2/3 attempts consumed; no runtime refusal booked.

## Verbatim kernel receipt (`mint148_build2.log`)

```
BUILD-START owner=mint-148 cmd=cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierB3bMint148.lean -o FrontierB3bMint148.olean
'FrontierB3bMint.Mint148.closureGamma148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.sampleInterpCoeffs148_spec' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.deg_sampleWeightSelector148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.eval_sampleWeightSelector148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.windowGood_band148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.parametricWindowGate148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.canonicalWindowGate148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.not_epsilonWindowDegreeObstruction_instance148' depends on axioms: [propext,
 choice,
 Quot.sound]
'FrontierB3bMint.Mint148.no_gate_obstruction_at_instance148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.cost_condition_600_148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.dfunLower_328_600_148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.instance_cost_600_148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.importedPrefix148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.globalPanelAbsence148_iff' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.familiesClause148_of_absence' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.dfunLower148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.panelFractionSum148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.carriedRefutations148' depends on axioms: [propext, choice, Quot.sound]
'FrontierB3bMint.Mint148.mint148_verdict' depends on axioms: [propext, choice, Quot.sound]
BUILD-END owner=mint-148 EXIT=0
RELEASED C:\Users\Admin\AppData\Local\Temp\opencode\lean-build-slot\build-1.lock
MINT148_EXIT=0
```

Grade: `EXIT=0`, 0 errors, 0 warnings, 0 `sorryAx`, trio axioms
`[propext, choice, Quot.sound]` (19 items). No P=NP/P!=NP claim.
