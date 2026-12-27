# Loop note: frontierb3b_mint_140

**Room:** `frontierb3b_mint_140` · **Tier:** B (SETTLEMENT / FRONTIER-LINK)
**Module:** `lean/FrontierB3bMint140.lean` (namespace `FrontierB3bMint.Mint140`)

## Task
Decide whether Mint46's `AW15_RecursiveConstruction` (the AW15 §3
inductive gate-family construction, `M_{n,θ,ε}`) can be **imported**
from the banked library (Mint57/89/46 already give sampling, degree
recursion, interpolation, closed forms), or must be banked as a
genuine absence — and wire the result into the Mint54/Mint89 chain
(OneStep → construction → recursive → sharp → whole-cube assembly /
Tilde / corrected CAPP) by application.

## Verdict: PARTIAL — import REFUTED, genuine absence named

**`RemainingField_Absence_AW15Construction`** (:= Mint89 `OneStep89`,
i.e. Mint72 `OneStep72 Dfun89`) is declared the **genuine absence**:
the single conjunct of `AW15_RecursiveConstruction` not in
closure(Γ). Importing what is banked yields only the prefix; the
`∀ᶠ n` gate-families clause is not derivable from the banked
ingredients.

### Import ledger (every row a discharged application in-file)
| # | Conjunct of `AW15_RecursiveConstruction` | Ledger citation | Status |
|---|------------------------------------------|------------------|--------|
| (i) | AW15 recurrence at (`Dfun89`, `C=2`) | `Mint89.hrec89` | **IMPORTED** (`conjunct_recurrence140`) |
| (ii) | Base bound `≤ (200·C)·√(n·(L+30))`, `n<10` | `Mint89.hbase89` | **IMPORTED** (`conjunct_base140`) |
| (iii) | Degree closed form via Mint57 | `Mint89.degreeClosed89` | **IMPORTED** (`conjunct_closedForm140`) |
| (iv) | Base families for `n<10` (Mint88 engine, `Rr=1`) | `Mint89.baseFam89` | **IMPORTED** (`conjunct_baseFam140`) |
| (v) | Sampling concentration, `10 ∣ n` removed | `Mint89.sampling89` (Mint57 `sampling57_all_n`) | **IMPORTED** (`conjunct_sampling140`) |
| (vi) | **`∀ᶠ n` pointwise gate families** (one-step composition) | — | **MISSING** → `RemainingField_Absence_AW15Construction` |

Rows (i)–(iv) are packaged as `ImportedPrefix140`, discharged
unconditionally (`importedPrefix140`).

### Refutation survey (library search, `lean/FrontierB3bMint*.lean`)
- Every route to (vi) names it as a hypothesis: Mint57
  `AW15_AssemblyThreading_core` (step clause), Mint89 `OneStep89`,
  Mint134 `RestrictedGate134` (= `PerCoinGate134` = `Pointwise126`).
- No unconditional inhabitant exists: Mint46 verdict PARTIAL with
  named sub-fields; Mint57 `mint57_verdict` conditional on the core;
  Mint89 `mint89_verdict` conditional on `OneStep89`; Mint134 leaves
  `RestrictedGate134` open.
- Exact mismatch: banked regimes cover only `j=0`, `j>n`, `n<10`,
  and budgets `n ≤ dfunBound134 n ε`; middle thresholds `1 ≤ j ≤ n`
  at `n ≥ 10` outside the budgets have no banked witness — the
  pointwise threading of sampling tail + NEAR window + exact
  interpolation + error geometric series over the whole cube is the
  missing sub-step.

### Bridges (in-file, discharged)
- `absence_of_restricted140` : Mint134 `RestrictedGate134` →
  `RemainingField_Absence_AW15Construction` — the two named
  residuals coincide from below.
- `familiesClause140_of_absence` : absence → Mint46's `∀ᶠ`
  families clause — i.e. **prefix + absence = full construction**.

### Chain (by application)
`construction140` (→ Mint72 `SharpProbabilisticConstruction72`) →
`recursive140` (→ Mint46 `AW15_RecursiveConstruction`) →
`sharp140` (→ `AW15_ThresholdPolySharp` via Mint54) →
`assembly140` (Mint42 whole-cube), `tilde140` (Mint27 Tilde),
`synthesis140` (Mint32 corrected CAPP `CAPP_ThrThr_depth2_corrected`,
via Mint54) ; plus `sharp140_of_restricted`.

## Files changed
- `lean/FrontierB3bMint140.lean` (NEW) — ledger, absence, bridges, chain.
- `papers/loop_frontierb3b_mint_140.md` (this note).

## Receipt (kernel grade)
- Build: `lake env lean -R . -o FrontierB3bMint140.olean FrontierB3bMint140.lean`
  via `lean-build-slot.ps1` (`-Owner mint-140`) → **EXIT=0**.
- Dependency oleans 130–134 built first (wrapper; 134's olean copied
  into `.lake/build/lib/lean/` for the search path).
- `#print axioms` on all 14 items: only trio `[propext, choice,
  Quot.sound]` — **0 `sorryAx`**.
- No existing `FrontierB3bMint*.lean` file edited.

## Pathmap addendum
- Tier B `AW15_RecursiveConstruction`: **PARTIAL / import refuted** —
  single open field `RemainingField_Absence_AW15Construction`
  (= `OneStep89`; Mint134 residue `RestrictedGate134` implies it).
- Imported prefix (recurrence, base bound, closed form, base
  families, sampling) closed; chain from the absence discharged by
  application. No P=NP / P!=NP claim.
