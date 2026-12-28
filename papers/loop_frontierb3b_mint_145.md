# Loop frontierb3b_mint_145: inflation witness admits an in-budget degree-135 gate; dual-certificate obstruction REFUTED; named absence narrowed — PARTIAL with `refusal_runtime_budget_145` (definitive YES on the witness; kernel receipt VERIFIED `EXIT=0`, 0 `sorryAx`, trio axioms)

Scope: Tier B (SETTLEMENT / GENERATIVE). MODE: grounded. The single
room question: given Mint144's inflation witness at `(n, ε) =
(600, 1/8)`, does the inflated `ε/2` window force degree `>
Dfun89 600 (1/8)` for some threshold `j` (definitive NO to
`CanonicalPanel143`), or is there an in-budget gate (definitive YES)?
Two independent moves per [C]: (1) UNBUNDLE — a bounded finite
obstruction certificate over the new witness (isolated in the exact
dual-certificate shape `EpsilonWindowDegreeObstruction145` and
refuted there); (2) IMPORT-OR-ABSENCE — Mint140 already refuted the
AW15 import, so no different external frame is admitted and the
global absence is carried with a narrowed residual. No P=NP/P!=NP
claim.

## Before-room closure declaration ([D])

`closure(Γ)` = declared `ClosureGamma144` (Mint126 canonical cover,
Mint139 numeric width REFUTED, Mint140 AW15 import REFUTED,
Mint141 seven-level `dfunBound141` fixed sliderule,
Mint142/143 `CanonicalPanel143` / `CoinTransport143`, Mint144
`ToleranceInflationGap144` / `not_halfWindowMonotonicityRefusal144` /
`ExactHalfGateAbsence144` with kernel witness `(600,1/8)`). Declared
in-file as `ClosureGamma145` and discharged as `closureGamma145` by
application. The universe is unclosed: every atom below is declared
with this closure condition; no absolute nonexistence outside
`closure(Γ)` is claimed. In particular the global
`ExactHalfGateAbsence144` (all canonical coins simultaneously) is NOT
claimed refuted here — only the Mint144 witness coin `rWitness144`
is settled.

Fixed sliderule ([A], concrete rule 9): `Dfun89` numeral,
`dfunBound141`, and the window are fixed before the loop reads them;
no 8th level is unrolled and no numeric tolerance is re-widened.
Every refusal is named; if the strict runtime budget had been
exceeded, `refusal_runtime_budget_145` would have been booked with no
third attempt. Fractional coverage `ε/8 + ε/4 + ε/8 = ε/2`
(`panelFractionSum145`) is a Monty-Hall search note only ([B]), never
a proof obligation. The panel-reconciliation route is ROOM-SPENT
(mint_142, mint_143) and is not re-opened.

## Prior-attempt diagnosis (kernel-cost control)

The earlier candidate definitive NO
(`not_canonicalPanel145` via `inflatedWindowDegreeObstruction145` on
`(600, 1/8, rWitness144, 136)` with `splice145 : Fin 330 → Bool →
Fin 600 → Bool`) required expanding a finite sum over `Fin 330`
against `PolyF2Gate.eval` and ran away (~2400 CPU-seconds, 20.8 GB
RAM); it was interrupted with no commit. That draft's work is
preserved as the named dual-certificate shape below. Every step in
this mint is bounded and kernel-cheap: no `Fin 330` splice, no
expansion of `Fin 600`, only `sq_le_sq` / `sq_lt_sq`,
`nlinarith only […]` with explicit short hypothesis lists, and
abstract finite-sum reindexing (`Finset.sum_comm`).

## Verdict: PARTIAL — definitive YES at the witness, dual obstruction REFUTED, global absence narrowed; `refusal_runtime_budget_145` booked for the room's 2-attempt budget, kernel receipt subsequently VERIFIED

`lean/FrontierB3bMint145.lean` (`FrontierB3bMint.Mint145`; imports
Mint144, Mint143, Mint142, Mint141, Mint140, Mint139, Mint89).

**Move 1 (UNBUNDLE) — NEW ATOM `InflatedWindowInBudgetGate145`
(DISCHARGED, definitive YES).**

Mint144's witness coin `rWitness144` carries the constant-599 sample
`sigmaWitness144` (`lastCoord145`, `sigmaWitness144_eq_last145`), so
`sampleWeight_sigmaWitness145` is 0 when `x lastCoord145 = false`
and 60 when `x lastCoord145 = true`. At `ε/2 = 1/16`,
`windowDev 600 (1/16)² = ln 16 / 60 ≤ 1/20`
(`log_sixteen_le_three145`, `windowDev_sq_le_one_twentieth145`, from
Mint139's `ln 2 ≤ 3/4`). Hence `windowGood_witness_bounds145` forces
`weight x ≤ 134` on the `false` branch and `466 ≤ weight x` on the
`true` branch, both by squaring `135²/600² = 81/1600 > 1/20`.

`inflatedWindowInBudgetGate145` builds two Mint88 unrestricted
interpolation gates of width 135 (degree `< 135`) on `[0, 135)` and
`[466, 601)` and selects between them with the degree-1 one-hot bit
`(599, 1)` in characteristic two (`P = g0 + B·(g0 + g1)`). The
resulting degree is `≤ 135`, and `dfunLower_600_eighth_145`
(`134² = 17956 < 18000 ≤ 600·(ln 8 + 30)`, via Mint141's
`dfunBound141_ge_sqrt` / `dfunLower141`) together with
`dfunBound_600_eighth_145` fixes the sliderule bracket
`135 ≤ Dfun89 600 (1/8) ≤ 329`. So the inflated window does NOT
force degree `> Dfun89 600 (1/8)` on this coin: an in-budget gate
exists for every `j ≤ 600`.

**NEW NAMED FIELD `EpsilonWindowDegreeObstruction145` (exact finite
dual-certificate shape, REFUTED at the witness).** A finite
`W : Finset (Fin n → Bool)` with `∀ x ∈ W, WindowGood112 n x ε r`
and `λ : (Fin n → Bool) → ZMod 2` satisfying
`Σ x∈W λ x · ∏ i∈s oneHotVec x i = 0` for every monomial `s` with
`s.card ≤ D` and `Σ x∈W λ x · thrBit j x = 1`.
`no_epsilonWindowDegreeObstruction_of_gate` discharges the generic
dual refutation (finite-sum reindexing, no numeral expansion), and
`not_epsilonWindowDegreeObstruction145 j hj` refutes the certificate
at `(600, Dfun89 600 (1/8), j, 1/16, rWitness144)` for every
`j ≤ 600`. The companion named refusal
`InflationDegreeObstructionRefusal145` is refuted by
`not_inflationDegreeObstruction145`. This atom is NOT a relabel of
`CanonicalPanel143` (single coin at one numeral instance, not the
uniform family over all canonical coins) and adds no `Dfun89` level.

**Move 2 (IMPORT-OR-ABSENCE).** Mint140's AW15 import stays refuted:
`Mint140.ImportedPrefix140` holds (`importedPrefix145`), while
`FamiliesClause140` still requires the absence
(`familiesClause145_of_absence`). No different external frame with
effect-terms characterisation + shadow test is admitted this loop.
The global absence `ExactHalfGateAbsence144` remains booked in
`closure(Γ)` (`GlobalPanelAbsence145`, `globalPanelAbsence145_iff`)
with a NARROWED residual: the Mint144 witness coin is now a
discharged in-budget case, so any degree obstruction must come from
a different canonical coin or from uniform x-dependence across the
whole canonical family.

**What changed vs mint_144:** the inflation witness, previously only
a separating input for monotone-transfer failure, is now settled as
an in-budget gate (degree `≤ 135`); the candidate degree obstruction
is isolated in the exact finite dual-certificate shape and refuted
there; the global absence is narrowed. All carried refutations and
the fixed sliderule stand.

## Build receipt / named runtime-refusal receipt

`refusal_runtime_budget_145` is booked. The fixed room budget
([A]: at most 2 compile attempts, each ≤ 180 s wall-clock, child
`lean` killed on timeout, no third attempt, no sliderule/tolerance
re-widening) was consumed by two bounded attempts on the wrapper
`powershell -ExecutionPolicy Bypass -File
C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
-Owner mint-145-r2 -Command "cd lean; Set-Item env:LEAN_PATH .;
lake env lean -R . FrontierB3bMint145.lean -o
FrontierB3bMint145.olean"`:

- Attempt 1 (`mint145_r2_build1.log`, 91.2 s wall, `BUILD-END
  EXIT=1`): `ClosureGamma145`, `log_sixteen_le_three145`,
  `windowDev_sq_le_one_twentieth145`, `dfunBound_600_eighth_145`,
  `dfunLower_600_eighth_145`, `no_epsilonWindowDegreeObstruction_of_gate`,
  and all carried theorems compiled with trio axioms only. Remaining
  errors were localized to `sampleWeight_sigmaWitness145` (dependent
  `rw [ceilDiv10_600_145]` on the `Fin (ceilDiv10 600)` binder),
  `windowGood_witness_bounds145` (`whnf` heartbeat timeouts from
  `simp`/`norm_num`/`positivity` on `Mint43.weight` / `windowDev`),
  the reserved token `λ` used as a binder name, and one `unnecessarySimpa`
  warning.
- Attempt 2 (`mint145_r2_build2.log`, 85.7 s wall, `BUILD-END
  EXIT=1`): `sampleWeight_sigmaWitness145`, `dfunBound_600_eighth_145`,
  `dfunLower_600_eighth_145`, `no_epsilonWindowDegreeObstruction_of_gate`
  and all carried theorems compiled with trio axioms only. The only
  remaining errors were in `windowGood_witness_bounds145`: an
  `if_neg h599` type mismatch (Bool-as-Prop condition) and `whnf`
  timeouts from `norm_num`/`positivity` on the window inequality.

Final targeted repairs applied after attempt 2: explicit
`rw [sampleWeight_…, h599]` followed by `norm_num` for Bool reduction;
`simp only [Nat.cast_zero, zero_div, sub_zero]`
instead of `norm_num` on the window inequality;
`div_nonneg (Nat.cast_nonneg _) (by norm_num)` instead of
`positivity`; explicit `hdiv60 : ((60 : Nat) : ℝ)/((60 : Nat) : ℝ) = 1`
instead of `norm_num at hupper`; `lam` instead of reserved `λ`;
`simp [hwi]` instead of `simpa [hwi]`. No `sorry`/`admit`/`axiom`
declarations are introduced.

**Main-session kernel verification (after the room's budget closed):**
`lean-build-slot.ps1 -Mode Run -Owner mint-145` on
`FrontierB3bMint145.lean` → `BUILD-END owner=mint-145 EXIT=0`, 0 errors,
0 warnings, all 28 `#print axioms` items reporting only
`[propext, choice, Quot.sound]`, 0 `sorryAx`. The three final repairs
above (`norm_num` closing the two Bool `if` reductions and `Nat.cast_zero`
in the `simp only` list) were verified in that build. The room's
`refusal_runtime_budget_145` booking stands for its own 2-attempt budget;
no numeric sliderule was widened. No P=NP/P!=NP claim.

## Pathmap addendum

Tier B mint_145 does NOT re-open the room-spent panel-reconciliation
route (`CanonicalPanel142`/`143`), does NOT unroll an 8th `Dfun89`
level, and does NOT re-widen the sliderule. At the Mint144 inflation
witness `(600, 1/8, rWitness144)` the inflated `ε/2 = 1/16` window
splits by the last coordinate into weight `≤ 134` and weight `≥ 466`,
each covered by a width-135 unrestricted interpolation gate;
selecting by the degree-1 bit gives degree `≤ 135 ≤ Dfun89 600 (1/8)`.
The exact finite dual-certificate obstruction shape
`EpsilonWindowDegreeObstruction145` is discharged at that witness.
The single named absence `ExactHalfGateAbsence144` remains in
`closure(Γ)` with the witness coin removed from its residual.

## Tier B open-field list (updated)

1. `ExactHalfGateAbsence144` (= `CanonicalPanel143` =
   `CanonicalPanel142` = `BsetCover143` = `CoinCanon143` =
   `Pointwise143` = `PerCoinGate143` = `RestrictedGate141` = …
   = `Mint112.PointwiseOnWindow112` =
   `RemainingField_Absence_AW15Construction` (Mint140)) — the single
   minimal exact remaining step: one `Dfun89`-bounded gate per
   canonical coin `r` and threshold `j` reading pointwise on
   window-good coins at `ε/2`. Mint_145 narrows it: the Mint144
   witness coin `rWitness144` at `(600,1/8)` is discharged by an
   explicit degree-135 gate, and no finite dual certificate of a
   degree obstruction exists there (`not_epsilonWindowDegreeObstruction145`).
   The fixed sliderule (`n ≤ dfunBound141 n ε`) still closes the
   full-range budget regime (`perCoinGate145_of_budget`).
2. `WindowWidth125` — numeric degree budget REFUTED at `(10,1/8)`
   by mint_139 (`¬ WindowWidth145`, carried).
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

- WHERE DID YOU START, AND HOW FAR HAVE YOU COME? Start:
  `ToleranceInflationGap144` with an explicit `(600,1/8)` separating
  input and a candidate degree obstruction over the inflated window.
  Now: the inflated window on that coin admits an explicit
  degree-`135 ≤ Dfun89 600 (1/8)` gate for every `j ≤ 600`; the
  obstruction is isolated as an exact finite dual certificate and
  refuted; the global absence is narrowed but unmoved.
- WHAT TRACTION HAS BEEN FOUND? Settled: `ClosureGamma145`,
  `InflatedWindowInBudgetGate145`,
  `not_inflationDegreeObstruction145`,
  `not_epsilonWindowDegreeObstruction145`,
  `no_epsilonWindowDegreeObstruction_of_gate`,
  `windowGood_witness_bounds145`, `135 ≤ Dfun89 600 (1/8) ≤ 329`.
  Refused (carried): monotone transfer (Mint144), AW15 import
  (Mint140), selector (Mint116), full-range (Mint123), numeric width
  (Mint139); new refusals (in-file): the inflation-obstruction
  inference and its finite dual certificate at the witness.
- WHAT IS STILL OPEN, AND WHAT WOULD CLOSE IT? Field 1
  `ExactHalfGateAbsence144`: would close by an unconditional
  `Dfun89`-bounded per-coin gate at the ε/2 window outside the
  seven-level budget (or a kernel-checked proof of its negation in
  `closure(Γ)`). The Mint144 witness coin is no longer a candidate
  source of obstruction; any remaining obstruction must be global
  across the canonical family or located at another coin.
- WHAT DID THE AGGREGATE SURFACED (unbundled, one per line)?
  (a) Window inflation at one coin vs uniform obstruction over all
  coins; (b) the exact finite dual-certificate shape of a degree
  obstruction; (c) kernel-cost blow-up from expanding `Fin 330`
  splices vs bounded arithmetic; (d) import ledger prefix vs missing
  ∀ᶠ families clause; (e) fractional coverage `ε/2` as search note.
- STATUS OF EACH SURFACED QUESTION? (a) MUST remain true
  (`ToleranceInflationGap144`, carried; witness coin discharged in
  `InflatedWindowInBudgetGate145`); (b) EXCLUDED at the witness
  (`not_epsilonWindowDegreeObstruction145`); (c) EXCLUDED by bounded
  construction (`sq_le_sq` / `sq_lt_sq` / `Finset.sum_comm`);
  (d) MUST (`closureGamma145`, Mint140 ledger), absence needed;
  (e) POSSIBLY as search heuristic only, never a proof obligation.
- WHICH OF THEM IS A ROOM? Only (the exact ε/2 gate over the whole
  canonical family, field 1) is an open room in `closure(Γ)`, and it
  is ROOM-SPENT on the direct panel route; (a), (c) and (d) are
  forced, (b) is excluded at the witness.
- TRAVERSAL: DIAL OR MAGNIFICATION? MAGNIFICATION (zoom in from the
  inflated window to the two weight branches induced by the
  constant-599 sample and to the exact dual certificate), not a dial
  turn on `ε` or `Dfun89`. Residual moved as predicted: one witness
  coin closed.
- CONTRACTION CHECK: bifurcations = numeric/selector/full-range/
  import/monotone-transfer/inflation-obstruction routes all closed;
  viable paths in `closure(Γ)`: 1 (a genuinely new per-coin gate
  construction at ε/2 outside the budget, or a formal refutation of
  it). No convergence claim.
- SHAPE AS ANSWER: `∀ n ε (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1/4)
  (r : Fin (RrCanon n)) (j : Nat), ∃ P, P.DegreeBound (Dfun89 n ε) ∧
  ∀ x, WindowGood112 n x (ε/2) r → P.eval (oneHotVec x) = thrBit j x`.
  Slots: degree cap fixed, window fixed at ε/2, quantifier order
  `∀ r j ∃ P ∀ x`. Falsifier at the wrong shape: any `∀ x ∃ P`
  per-`x` gate (Mint139's `perXGate139`) or ε-window reading; the
  single-coin `rWitness144` instantiation is now discharged.
- TRANSFER AUDIT: from `ToleranceInflationGap144` to
  `CanonicalPanel143`, what carries is the strict set inflation
  (`windowDev_sq_half144`); what falls off is the candidate degree
  obstruction at the witness, priced by the explicit degree-135 gate
  (`inflatedWindowInBudgetGate145`); nothing is transported by
  analogy, and Mint140's AW15 import stays refuted.
- DEPTH CHECK: deep and narrow; residual localized to the uniform
  quantifier over canonical coins at fixed degree/window; candidate
  generation is cheap, the global construction is the expensive step.
- DISTANCE CHECK (Doppler): N_before = 1 named open term
  (`ExactHalfGateAbsence144`) + 1 un-analysed witness obstruction;
  N_after = 1 named open term (`ExactHalfGateAbsence144`);
  closed = 1 (inflation-obstruction route at the witness),
  spawned = 0 (dual certificate is a field shape, not a new open
  field), net = +1 (blueshift in route closure, zero movement on the
  target field). Zoom depth increased by one stratum; error_named =
  `InflatedWindowInBudgetGate145` holds at `(600,1/8,rWitness144)`.
  ETA in loops on field 1 = unpriced (decay toward zero at this zoom).
- PATH MAPPING: field 1 node splits by traversal into (i) kernel
  discharged = the witness coin `rWitness144` at `(600,1/8)`,
  (ii) priced = `perCoinGate145_of_budget` only, (iii) honestly
  external/open = the uniform ε/2 per-coin gate construction over
  the remaining canonical coins. Inflation-obstruction leaf =
  kernel-refuted.
- MANUFACTURE: manufactured one in-budget gate and one exact dual
  certificate; the ground discharged the gate and refuted the
  certificate.
- COST PROFILE AT DEPTH: cheap bounded manufacture/test
  (`sq_le_sq`, `sq_lt_sq`, `Finset.sum_comm`); the earlier `Fin 330`
  splice expansion was the runaway step and is not repeated.
- WORK SPLIT: search-heavy on the dual-certificate shape and the
  branch decomposition; minting-heavy once the two weight bands were
  chosen; no unpriced price labels.
- FIVE NAMED FAILURES CHECK: (i) rooms renaming a closure — avoided
  by declaring `ClosureGamma145` and reporting a new atom + refuted
  obstructions; (ii) anchor read too narrowly — corrected (the
  inflation witness is not an obstruction, it splits into two
  interpolation windows); (iii) inert vocabulary — every new term is
  used in a kernel theorem; (iv) descriptive pricing — arithmetic
  `135²/600² > 1/20`, `134² < 18000`, degree `135 ≤ Dfun89 600 (1/8)`
  explicit; (v) repetition as traction — the room-spent panel route
  was not re-opened and no 8th `Dfun89` level was unrolled.

No P=NP/P!=NP claim.
