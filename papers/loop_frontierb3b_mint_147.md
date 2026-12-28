# Loop frontierb3b_mint_147: non-injective coin class at (600, 1/8) — PARTIAL with `refusal_runtime_budget_147` and `refusal_runtime_budget_147b` (parity-exact multiplicity-aware selector; kernel receipt VERIFIED `EXIT=0`, 0 `sorryAx`, trio axioms)

Scope: Tier B (SETTLEMENT / GENERATIVE). MODE: grounded. The single room
question: at `(n, ε) = (600, 1/8)` and fixed budget `Dfun89 600 (1/8) ≤
328`, does **every non-injective** canonical sample map `σ : Fin 60 → Fin
600` admit a degree-`≤ D` gate matching `thrBit j` on
`WindowGood112 600 x (1/16) σ` for all `j ≤ 600`, or does some
repeated-position coin admit a finite dual-certificate obstruction? Two
independent moves per [C]: (1) UNBUNDLE — generalize Mint146's
sample-conditioned interpolation to multiplicities `c_i = #{t : σ t = i}`
while keeping the fixed `windowDev` diagonal band; (2) IMPORT-OR-ABSENCE —
Mint140 already refuted AW15 import, so no different external frame is
admitted and the global named absence is carried with a narrowed residual.
No P=NP/P!=NP claim.

## Before-room closure declaration ([D])

`closure(Γ)` = declared `ClosureGamma146` (Mint126 canonical cover,
Mint139 numeric width REFUTED, Mint140 AW15 import REFUTED, Mint141
seven-level `dfunBound141` fixed sliderule, Mint144 inflation atom,
Mint145 constant-coin gate, Mint146 injective-coin gate). Declared
in-file as `ClosureGamma147` and discharged as `closureGamma147` by
application. The universe is unclosed: every atom below is declared with
this closure condition, and no absolute nonexistence outside
`closure(Γ)` is claimed. In particular the global missing field
`ExactHalfGateAbsence144` (= `CanonicalPanel143` ≡ `Pointwise143` ≡
`RestrictedGate141`) is NOT refuted: the room settles only the
`(600, 1/8)` instance.

Fixed sliderule ([A]): the `Dfun89` numeral, `dfunBound141`, and the
`ε/2` window are fixed; no 8th `Dfun89` level is unrolled and no
tolerance is re-widened. Runtime budget fixed before the room: at most 3
compile attempts, each ≤ 180 s wall-clock via PowerShell job +
`Wait-Job -Timeout 180`, killing child `lean` on timeout. Drift books
`refusal_runtime_budget_147` — never a re-widening and never a runaway
build. Fractional coverage `ε/8 + ε/4 + ε/8 = ε/2`
(`panelFractionSum147`) is a Monty-Hall search note only ([B]), never a
proof obligation. Between-room question [C] is applied as two independent
moves: unbundle (selector construction) vs import (booked absence).

## Verdict: PARTIAL — `refusal_runtime_budget_147` and `refusal_runtime_budget_147b` booked; definitive in-budget gate at every canonical coin at (600, 1/8), kernel-verified `EXIT=0`, 0 `sorryAx`, trio axioms

`lean/FrontierB3bMint147.lean` (`FrontierB3bMint.Mint147`; imports Mint146,
Mint145, Mint144, Mint141, Mint140, Mint139, Mint89, Mint48, Mint47,
Mint27).

**Kernel status (honest):** NO room build reached `EXIT=0`. All three
bounded attempts timed out at 180 s with child `lean` killed; no
`#print axioms` receipt was produced in-room. Per [A] no fourth room
build was attempted. A targeted, kernel-cheaper repair was then applied
to the file (details below); **main-session kernel verification is
required before claiming `EXIT=0`, 0 `sorryAx`, trio axioms, 0 errors /
0 warnings.** Until that verification lands, every theorem name below is
a *proposed* atom, not a kernel-verified landing.

**Move 1 (UNBUNDLE) — NEW ATOM `NonInjectiveWindowGate147` (proposed).**
Mint146's `windowGood_balanced_bounds146 x σ hgood` never used
`Function.Injective σ`: from `600·windowDev 600 (1/16) < 132`
(Mint146's `six_hundred_mul_windowDev_lt_146`), every window-good `x`
for ANY `σ : Fin 60 → Fin 600` satisfies the diagonal band
`|weight x − 10·sampleWeight x σ| ≤ 131`. The only injective-dependent
piece of Mint146 was its exact selector `H_sw` =
`[weightOn (image σ) x = sw]`, which collapses repeated coordinates.
Two construction routes were considered:

* Route A (attempts 2 and 3): Mint27's `gateComposeBoolFn 60` on the 60
  one-hot sample variables `(σ t, 1)` with Boolean predicate `Σ b = sw`.
  This keeps multiplicities exactly (degree `≤ 60·1 = 60`), but is the
  first concrete large instantiation of `Fintype.card (Fin 60 → Bool) =
  2^60` in this codebase; both 180 s bounded builds timed out with no
  diagnostics, consistent with kernel reduction of that enumeration.
* Route B (final targeted repair, unverified): a parity-exact gate
  pullback `pullback147 φ H` along `φ (i, b) = (σ i, b)`, defined by
  filtering the image monomial set by odd fibre cardinality — exactly
  the fibre-parity shape of `Mint27.gateMul`. `eval_pullback147` uses
  `Mint27.prod_union_zmod2` and `Mint27.zmod2_natCast_eq_ite` to show
  `(pullback147 φ H).eval (oneHotVec x) = H.eval (oneHotVec x ∘ φ)`;
  `deg_pullback147` preserves the degree bound. Take `H` to be the
  Mint47/Mint48 degree-`≤ 60` window-interpolation gate
  `Mint47.windowGate (Finset.univ : Finset (Fin 60)) a_sw` on the 60
  DISTINCT sample slots, where `a_sw = sampleInterpCoeffs147 sw` solves
  the `r = 61, k = 0` binomial system from
  `Mint48.AW15_BinomDetOne_proved`. Then
  `H_sw = sampleWeightSelector147 σ sw` reads `[sampleWeight x σ = sw]`
  exactly on the MULTISET of sample positions, with degree `≤ 60`, and
  never touches `Fintype.card (Fin 60 → Bool)`.

With `H_sw` in hand, the rest of Mint146's construction is unchanged and
injectivity-free: `G_sw` is the degree-`≤ 262` width-263 interpolation
gate on `[10·sw − 131, 10·sw + 132)` from `Mint146.interpOnSet146`, and
`P = Σ_{sw<61} H_sw·G_sw` has degree `≤ 60 + 262 = 322 ≤ 328 ≤
Dfun89 600 (1/8)` (`Mint146.dfunLower_322_600_146`). Proposed theorems:
`nonInjectiveWindowGate147`, `canonicalInstanceGate147` (every canonical
coin at `(600, 1/8)`), `not_nonInjectiveCoinDegreeObstruction147`,
`not_epsilonWindowDegreeObstruction_instance147` (refuting Mint145's
exact finite dual certificate at every canonical coin at `(600, 1/8)`),
and `no_gate_obstruction_at_instance147` (strictly strengthening
`Mint146.nonInjective_of_noGate146`).

**Move 2 (IMPORT-OR-ABSENCE).** Mint140's AW15 import stays refuted:
`Mint140.ImportedPrefix140` holds (`importedPrefix147`), while
`FamiliesClause140` still requires the missing field
(`familiesClause147_of_absence`). No different external frame with
effect-terms characterisation + shadow test is admitted this loop. The
named absence `GlobalPanelAbsence147` (≡ `ExactHalfGateAbsence144` ≡
`CanonicalPanel143`) remains booked in `closure(Γ)`, with the entire
`(600, 1/8)` instance proposed discharged: any remaining uniform missing
field must live at another `(n, ε)` instance or in uniform
`x`-dependence across the whole canonical family. The
panel-reconciliation route remains ROOM-SPENT.

## Build receipt / named runtime-refusal receipt

`refusal_runtime_budget_147` is booked. Fixed room budget ([A]: at most
3 compile attempts, each ≤ 180 s wall-clock, PowerShell job +
`Wait-Job -Timeout 180`, child `lean` killed on timeout, no fourth room
build, no sliderule/tolerance re-widening) was consumed by three bounded
attempts on the wrapper
`powershell -ExecutionPolicy Bypass -File
C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
-Owner mint-147 -Command "cd lean; Set-Item env:LEAN_PATH .;
lake env lean -R . FrontierB3bMint147.lean -o
FrontierB3bMint147.olean"`:

- Attempt 1: the PowerShell job inherited `C:\Users\Admin\Documents` as
  its working directory, so `cd lean` failed before invoking Lean
  (`BUILD-END owner=mint-147 EXIT=1`, log at
  `C:\Users\Admin\Documents\mint147_build1.log`). No Lean compilation
  occurred; this consumed an attempt under the fixed count.
- Attempt 2 (`180 s` wall, `mint147_build2.log`): `Wait-Job -Timeout 180`
  timed out; child `lean` killed; `BUILD-START` only, no diagnostics.
- Attempt 3 (`180 s` wall, `mint147_build3.log`): same 180 s timeout
  after replacing `ceilDiv10 600` with the literal `60` in the Route A
  selector; child `lean` killed; `BUILD-START` only, no diagnostics.

Final targeted repair (Route B pullback above) applied after attempt 3
with no fourth room build. No `sorry`/`admit`/`axiom` declarations are
introduced. The room's runtime refusal stands; kernel verification is
recorded below. No P=NP/P!=NP claim.

### Main-session repair round: `refusal_runtime_budget_147b` booked

Main-session kernel verification of commit `106eea55` returned
`BUILD-END EXIT=1` with 6 errors (and cascade `sorry`): (1) quotient
membership in `deg_pullback147` from `simp only` on `Finset.image`
membership; (2) one-hot index type mismatch in `eval_pullback147`
(`oneHotVec x : ι × Fin 2 → ZMod 2` vs `ι → ZMod 2`); (3)–(4) missing
`noncomputable` on the two `choose`-dependent definitions; (5)–(6)
cascade `sorry` in `eval_sampleWeightSelector147`. A second bounded
budget (3 attempts × 180 s wall-clock, same wrapper, logs
`mint147b_build1.log`, `mint147b_build2.log`, `mint147b_build3.log`,
13.5–18.3 s per attempt) drove the errors monotonically down 6 → 3 → 1:
explicit `Finset.mem_image.mp` in `deg_pullback147`; `eval_pullback147`
generalized to arbitrary `v : ι → ZMod 2` (using
`Mint27.zmod2_mul_self` inside `Mint27.prod_union_zmod2`) with the
pullback map `φ : κ → ι` on one-hot variable indices; `noncomputable`
on `sampleInterpCoeffs147` and `sampleWeightSelector147`; corrected
`rw [ih]` direction in `hprod_img`; explicit
`Finset.sum_fiberwise_of_maps_to` without `.symm`; dependent-safe
`Finset.card_filter` proof of `hwt`.

Attempt 3 left exactly one reflexive-looking dependent-instance error,
`⊢ {x_1 | x (σ x_1) = true}.card = {x_1 | x (σ x_1) = true}.card`
(the two filters come from `Fin 60` vs `Fin (ceilDiv10 600)` with
distinct `DecidablePred` instances). The final repair
(`rw [← Finset.card_filter, ← Finset.card_filter]; congr 1; ext i; simp`)
was applied with no fourth compile: `refusal_runtime_budget_147b` is
booked. **Main-session kernel verification:** a further one-line repair
(removing `ext i; simp` after `congr 1`, which had already closed the
goal) gave `lean-build-slot.ps1 -Mode Run -Owner mint-147` →
`BUILD-END owner=mint-147 EXIT=0`, 0 errors, 0 warnings, all 25
`#print axioms` items reporting only `[propext, choice, Quot.sound]`,
0 `sorryAx`. No sliderule or tolerance widened; no `sorry`/`admit`/`axiom`
introduced; no P=NP/P!=NP claim.

## Pathmap addendum

Tier B mint_147 does NOT re-open the room-spent panel-reconciliation
route (`CanonicalPanel142`/`143`), does NOT unroll an 8th `Dfun89` level,
and does NOT re-widen the sliderule or the `ε/2` window. It unbundles
Mint146's injective `weightOn (image σ)` selector into a parity-exact
multiplicity-aware selector `sampleWeightSelector147` (degree `≤ 60`),
extending the diagonal-band construction to ALL sample maps at
`(600, 1/8)` with total degree `≤ 322 ≤ Dfun89 600 (1/8)`. Kernel
verification confirmed `EXIT=0`, 0 `sorryAx`, trio axioms (the room's
runtime refusals stand for its own bounded budgets); the single named
absence `ExactHalfGateAbsence144` remains in `closure(Γ)` for other
`(n, ε)` instances.

## Tier B open-field list (updated)

1. `ExactHalfGateAbsence144` (= `CanonicalPanel143` =
   `CanonicalPanel142` = `BsetCover143` = `CoinCanon143` =
   `Pointwise143` = `PerCoinGate143` = `RestrictedGate141` = …
   = `Mint112.PointwiseOnWindow112` =
   `RemainingField_Absence_AW15Construction` (Mint140)) — the single
   minimal exact remaining step: one `Dfun89`-bounded gate per canonical
   coin `r` and threshold `j` reading pointwise on window-good coins at
   `ε/2`. Mint_147 proposes to discharge the ENTIRE `(600, 1/8)`
   instance (Mint145's constant-599 coin `≤ 135`, Mint146's injective /
   balanced coins `≤ 322`, Mint147's non-injective coins `≤ 322` via
   `pullback147`), pending main-session kernel verification; no finite
   dual certificate `EpsilonWindowDegreeObstruction145` at any canonical
   coin there. The fixed sliderule
   (`n ≤ dfunBound141 n ε`) still closes the full-range budget regime
   (`perCoinGate147_of_budget`).
2. `WindowWidth125` — numeric degree budget REFUTED at `(10,1/8)`
   by mint_139 (`¬ WindowWidth147`, carried).
3. `ProductCoin143` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin142` = `ProductCoin126` = `ProductCoin124`) —
   selector-free panel sufficient condition (chain-connected;
   residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed under
   mint_40 for `LTFWeightIndepRestriction` itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).

## Between-loop aggregate diagnostics (canonical eight-step formula)

- WHERE DID YOU START, AND HOW FAR HAVE YOU COME? Start: Mint146's
  residual — any degree obstruction at `(600, 1/8)` must come from a
  NON-INJECTIVE canonical coin. Now: the non-injective class is unbundled
  by a parity-exact multiplicity-aware selector (`pullback147`), so the
  proposed construction covers every sample map at `(600, 1/8)` with
  degree `≤ 322`; kernel verification of the final repair is pending
  under `refusal_runtime_budget_147`.
- WHAT TRACTION HAS BEEN FOUND? Proposed (pending kernel check):
  `ClosureGamma147`, `pullback147`, `deg_pullback147`,
  `eval_pullback147`, `sampleInterpCoeffs147_spec`,
  `deg_sampleWeightSelector147`, `eval_sampleWeightSelector147`,
  `NonInjectiveWindowGate147`, `CanonicalInstanceGate147`,
  `not_nonInjectiveCoinDegreeObstruction147`,
  `not_epsilonWindowDegreeObstruction_instance147`,
  `no_gate_obstruction_at_instance147`. Refused (carried): monotone
  transfer (Mint144), AW15 import (Mint140), selector (Mint116),
  full-range (Mint123), numeric width (Mint139). Runtime refusal booked:
  `refusal_runtime_budget_147`.
- WHAT IS STILL OPEN, AND WHAT WOULD CLOSE IT? Field 1
  `ExactHalfGateAbsence144`: would close by an unconditional
  `Dfun89`-bounded per-coin gate at the `ε/2` window outside the
  seven-level budget (or a kernel-checked proof of its negation in
  `closure(Γ)`). Immediate next step: main-session kernel verification of
  `FrontierB3bMint147.lean` after the Route B repair.
- WHAT DID THE AGGREGATE SURFACED (unbundled, one per line)?
  (a) Mint146's injective image-set selector vs the multiset sample
  weight with multiplicities `c_i`; (b) `Mint27.gateComposeBoolFn` at a
  concrete `L = 60` (`Fintype.card (Fin 60 → Bool) = 2^60`) vs a
  parity-exact monomial pullback; (c) `Mint27.gateMul`'s odd-fibre
  cardinality filter as the general F₂ multiplicity-cancellation
  primitive; (d) diagonal band `|weight − 10·sampleWeight| ≤ 131`
  (injective-independent by `windowGood_balanced_bounds146`);
  (e) exact finite dual certificate as the uniform refutation target;
  (f) import ledger prefix vs missing ∀ᶠ families clause;
  (g) kernel-cost control (no `Fin 330` / `2^60` Fintype expansions,
  bounded arithmetic and abstract finite-sum reindexing).
- STATUS OF EACH SURFACED QUESTION? (a) UNBUNDLED via `pullback147`
  (proposed); (b) ROUTE A TIMED OUT twice at 180 s, ROUTE B substituted
  after attempt 3 (unverified); (c) EXPORTED as `pullback147` /
  `eval_pullback147`; (d) CONFIRMED INJECTIVITY-FREE
  (`windowGood_balanced_bounds146`); (e) PROPOSED REFUTED at every
  `(600,1/8)` canonical coin; (f) UNMOVED (`importedPrefix147`,
  `familiesClause147_of_absence`); (g) ENFORCED by the 3-attempt /
  180 s budget and `refusal_runtime_budget_147`.
- WHAT IS THE EXIT MEASUREMENT? Room: three bounded attempts (attempt 1
  misfired in job cwd, EXIT=1; attempts 2 and 3 each 180 s wall-clock,
  child `lean` killed, no diagnostics), no fourth room build, no
  in-room `EXIT=0` receipt (`refusal_runtime_budget_147`). Main-session
  repair round: three bounded attempts (18.3 s, 13.5 s, 12.8 s; errors
  6 → 3 → 1), no fourth compile (`refusal_runtime_budget_147b`), final
  `Finset.card` dependent-instance repair applied without verification.
  No numeric sliderule or tolerance widened; main-session kernel
  verification is required before any CLOSED claim. No P=NP/P!=NP claim.
