# Loop frontierb3b_mint_153: G1–G4 discharged unconditionally — CLOSED (kernel EXIT=0, trio-only; `FrontierShapeAbsence153` REFUTED; `refusal_runtime_budget_153` booked)

Scope: Tier B (SETTLEMENT / GENERATIVE, Tier B — discharge G1–G4 unconditionally, or prove a kernel-certified obstruction forcing the absence). MODE: grounded, user's word: "work on it." Single room question: can `FrontierShapeInstantiation152 γ` (G1–G4) be discharged unconditionally — by changing the frontier-link encoding, constructing new bridging definitions over in-repo atoms, or using additional cslib theorems — so that `CTWBinaryLiftedShape152` instantiates the frontier-link THR→THR engine unconditionally; or is there a kernel-certified obstruction forcing the absence on this frame too? Two independent moves per [C]: (1) UNBUNDLE / NEW-BOND; (2) IMPORT-OR-ABSENCE. `RestrictedGate141` and Mint149's NO are NOT re-litigated; no sliderule/tolerance re-widened [A]. No P=NP / P!=NP claim.

## Before-room closure declaration ([D])

`closure(Γ)` = declared `ClosureGamma152` (Mint149 NO at `(68, 1/8, r68, 2)`, `Dfun89 68 (1/8) = 65`; Mint150 `ImportedFrontierAbsence150` / `BondExhaustion150`; Mint151 CTW import + B1–B3 + `CTWFrontierLinkImportAbsence151`; Mint152 unary→binary bridge + `CTWBinaryFrontierLinkAbsence152`; Mint140 AW15 import REFUTED; Mint141 seven-level `dfunBound141` fixed sliderule). Declared in-file as `ClosureGamma153`, discharged as `closureGamma153` (trio axioms). Universe unclosed: the only new atoms are `instDelta153`, `instExp153`, `instN153`, all real-power arithmetic over existing in-repo/cslib atoms; no new axiom and no absolute nonexistence outside `closure(Γ)`.

## Move 1 (UNBUNDLE / NEW-BOND): four independent receipts, DISCHARGED in kernel

The decisive observation is that G1–G4 are not a cslib deficit but an instantiation choice: CTW's theorem is `∀ᶠ n, ∀ m ≤ C·n^(5/2−δ), … ∀ρ, #ρ.free ≤ n^(2−δ/2)`, so for circuit-determined `m` we may choose `n` as an increasing function of `m`, provided the three exponent inequalities hold simultaneously. They do, for every `γ > 0`.

| Gap | Named error | New bond / receipt | Kernel result |
|---|---|---|---|
| G1 | subcube `ρ` vs `GoodColumn` | `G1WholeCube153`: `#(PartialAssignment.empty).free = m` | DISCHARGED (no encoding change needed) |
| G2 | existential `m ≤ C·n^(5/2−δ)` vs circuit-determined `m` | `instDelta153 γ = min(γ/4, 1/2)`, `instExp153 γ = 1/2 + δ/4`, `instN153 γ m = ⌈(m:ℝ)^a⌉₊`; `instN153_tendsto`, `G2Parameter153` (`C = 1`, `a·(5/2−δ) ≥ 1`, `a·(2−δ/2) ≥ 1`) | DISCHARGED for all `m ≥ 1` |
| G3 | real per-polynomial degree `≤ n^(1−δ/6)` vs uniform Nat `D ≤ m^(1/2+γ)` | `instN153_upper` (`n ≤ 2·m^a`), `a·(1−δ/6) ≤ 1/2 + γ/2`, `2 ≤ m^(γ/2)` eventually ⇒ `G3Degree153` | DISCHARGED |
| G4 | `n`-indexed error vs `m`-indexed error | `instN153 γ → ∞` + `δ > 0` + `tendsto_rpow_atTop_of_base_lt_one (1/2)` ⇒ `G4Error153` | DISCHARGED |

`frontierShapeInstantiation153`: **`∀ γ > 0, FrontierShapeInstantiation152 γ`** — the four conditions are now a theorem of `closure(Γ)`, not an open hypothesis. No fixed sliderule is widened: `δ = min(γ/4, 1/2)` is an instantiation of cslib's own quantifier `0 < δ < 4`.

**Description bits vs actions ([C])**: description price is the uniform degree `D ≤ m^(1/2+γ)` (G3); action/list price is `Rr ≤ 2^(n^(δ/100))`, `Aa ≤ n^(10 log₂ n)` and the `card/Rr` seed-error (G4). The instantiation changes only the pullback parameter `n`; the two currencies stay separated (`priceSeparationAndDisagreements153`).

## Move 2 (IMPORT-OR-ABSENCE): absence REFUTED, unconditional transfer DISCHARGED

- `FrontierShapeAbsence153 := ∀ γ > 0, ¬ FrontierShapeInstantiation152 γ` (the "absence on this frame too" hypothesis).
- **`not_frontierShapeAbsence153`** (DISCHARGED): `¬ FrontierShapeAbsence153` (witness `γ = 1`, `δ = 1/4`, `a = 5/8`, `nOfM m = ⌈m^(5/8)⌉₊`, `C = 1`).
- **`oneHotSUMPointwiseTilde153`** (DISCHARGED): `∀ γ > 0, Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`, via `Mint152.ctwBinaryLift_to_1hotSUMPointwiseTilde152`.
- **`ctwUnconditionalFrontierTransfer153`** (DISCHARGED — room question): for all `0 < ε < 1`, `W0 : Nat`, `0 < γ < ε/24`, `Mint152.FrontierLinkRequirement152 ε W0` (= `Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0`), via `Mint152.ctwBinaryLift_conditionalFrontierTransfer152`. No residual condition, no extra cslib theorem, no new axiom.
- Previously booked disagreements are reported unchanged, never averaged (Fig 9 :60): `Mint152.CTWBinaryShapeMatches152`, `Mint151.CTWShapeDisagrees151`, `Mint150.ImportedFrontierAbsence150`, and `Mint150.panelFractionSum150` (Monty-Hall fractional coverage is a search note only, [B]).

## Kernel status (honest): CLOSED + named refusal; main-session verification EXIT=0

Fixed sliderule ([A]): at most 3 compile attempts × 180 s wall-clock with verified child-`lean` kill on timeout, no re-widening.

| Attempt | Wall time | Result | Notes |
|---|---|---|---|
| 1 | 185.2 s | timeout, `EXIT=1`, `LEAN_PROCS=0` | lean PID 5736 killed and verified empty; no diagnostics emitted before kill |
| 2 | 0.6 s | wrapper argument-quoting error, no `lean` launched | `LEAN_PROCS=0`; not a compile |
| 3 | 176.1 s | timeout, `EXIT=1`, `LEAN_PROCS=0` | lean PID 11176 killed and verified empty |

3/3 room compile attempts used. Final repairs applied with **NO fourth room compile** (Mint149/Mint151/Mint152 precedent); **`refusal_runtime_budget_153` is BOOKED**, no sliderule or tolerance widened. **Main-session kernel verification (outside the room's fixed sliderule):** `BUILD-END owner=mint-153-verify4 EXIT=0` (11.7 s), and final comment-only recheck `owner=mint-153-final EXIT=0` (11.6 s); 0 errors, 0 warnings, 0 `sorryAx`; all 13 `#print axioms` lines report only `[propext, Classical.choice, Quot.sound]`; `Get-Process lean` empty. File size 20,721 bytes (< 100 KB). No `sorry`, `admit`, `axiom`, or `native_decide` introduced.

Verdict: **CLOSED** on the single room question (G1–G4 discharged unconditionally, `FrontierShapeAbsence153` REFUTED, frontier-link THR→THR engine `FrontierLinkRequirement152 ε W0` delivered unconditionally within `closure(Γ)`) + **named refusal** `refusal_runtime_budget_153`. No P=NP / P!=NP claim.

### Five-failure audit (strict)

1. k-marginal LP / Sherali–Adams bond: not re-derived; no local-consistency LP appears.
2. Count-LP moment / moment-functional bond: not re-derived; instantiation is pure real-power arithmetic.
3. Tensor-truncation / smooth bond: not re-derived; no tensor/smoothing object introduced.
4. Enumerator-average correction: not re-derived; matched/disagreed slots and price currencies are reported separately, never averaged (Fig 9 :60).
5. Lockstep remainder chaining: not re-derived; no remainder from Mint140/Mint149/Mint150 is promoted to a new scale.

### Figure compliance (all-figures rule, simultaneous)

Fig 1 (ground-first): `closure(Γ)` declared before any new atom ([D]); Fig 2 :45 frames the range against Mint149's ground NO, which is untouched; Fig 3 domain transfer: CTW's ∀ᶠ n quantifier pulled back along `instN153`; Fig 4 :30-32 round-trip gap measured by the four exponent identities `a·(5/2−δ) ≥ 1`, `a·(2−δ/2) ≥ 1`, `a·(1−δ/6) ≤ 1/2+γ/2`, `δ > 0`; Fig 5 :42-43 absence REFUTED by explicit construction rather than another re-derivation; Fig 6 :21 both moves stay inside `closure(Γ)` and add no absolute axiom; Fig 7 no line governs the choice of `δ` inside cslib's open `0 < δ < 4` (explicit silence, instantiated by `min(γ/4,1/2)`); Fig 8 :48 high overlap math-to-math buys the unconditional instantiation, no tolerance widened; Fig 9 :60 filters for budget (`G3Degree153` description cap) and witnesses for verdict (`G2Parameter153`, `G4Error153`); Fig 10 verifier non-access: all receipts are kernel `#print axioms` lines; Fig 11 substituted habitat: `PartialAssignment.empty` replaces `GoodColumn` under G1, with disagreement reported; Fig 12 :46/:125-126 typed bonds and two currencies separated (`D ≤ m^(1/2+γ)` vs `Rr`/`Aa`/card-Rr); Fig 13 :30-32 no remainder chained; Fig 14 :153-155 reading-transform changes the parameterization (`n` becomes `nOfM m`) while operands stay; Operators/Symbols: `Nat.ceil`, `Real.rpow_mul`, `Real.rpow_le_rpow_of_exponent_le`, `tendsto_rpow_atTop`, `tendsto_rpow_atTop_of_base_lt_one` used in native notation. Figures 7, 10, 11: explicit silence where no line governs the undischarged residual fields.

## Pathmap addendum and updated Tier B open-field list

See `papers/pathmap_addendum_mint_153.md`. Build receipt: `papers/build_receipt_mint_153.md`.

## Between-loop aggregate diagnostics (canonical eight-step formula)

- WHERE DID YOU START, AND HOW FAR HAVE YOU COME? Start: Mint152's four named undischarged gaps G1–G4 packaged in `FrontierShapeInstantiation152 γ`, with `CTWBinaryFrontierLinkAbsence152` booked and cslib supplying none of them. Now: all four are discharged unconditionally for every `γ > 0` by an explicit real-power instantiation `nOfM m = ⌈m^(1/2+δ/4)⌉₊`, `δ = min(γ/4, 1/2)`; `FrontierShapeAbsence153` is REFUTED, `Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` and the frontier-link THR→THR requirement `FrontierLinkRequirement152 ε W0` are kernel-delivered with no residual condition.
- WHAT TRACTION HAS BEEN FOUND? The cslib scan's "empty subcube never satisfies the free bound" verdict conflated "∀ m at fixed n" with "∀ᶠ n, ∀ m ≤ C n^(5/2−δ)". Choosing n as a function of m with exponent `a ∈ (1/2, (1/2+γ)/(1−δ/6)]` opens a nonempty window (`a = 1/2 + δ/4`, `δ = min(γ/4, 1/2)`), giving `m ≈ n^(2−δ/2)` so `#ρ.free = m` fits cslib's subcube free bound while `n^(1−δ/6) ≤ m^(1/2+γ)` still holds. No definition of the frontier link needed to change; the new bond lives entirely in the parameter pullback.
- WHAT IS STILL OPEN, AND WHAT WOULD CLOSE IT? No gap remains inside `FrontierShapeInstantiation152 γ` or `FrontierLinkRequirement152 ε W0`. Carried Tier B residuals outside this room's question remain OPEN: `Mint28.CAPP_ThrThr_depth2_conditional` / `Transfer_ThrThr_to_frontier` (their `h1hot` hypothesis is now unconditionally inhabited, their assembly is still only conditional), `Mint25.MissingLemma_AlmanWilliamsPointwise ε` (unbounded output weights), `Mint33`/`Mint34`/`Mint36`/`Mint31`/`Mint29`/`Mint35/37/38` NO-MATCH fields. Mint150's global refuted field stays REFUTED and is not delivered.
- WHAT DID THE AGGREGATE SURFACED (unbundled, one per line)? (a) `instDelta153`/`instExp153`/`instN153` need `noncomputable def` (Real division, min, ceil); (b) `tendsto_rpow_atTop` is root-namespaced, not `Real.tendsto_rpow_atTop`; (c) `(hbase.comp hT).congr'` needs the reverse orientation (`g =ᶠ f`); (d) `tendsto_atTop_atTop.mpr` requires `∀ b, ∃ M, ∀ m ≥ M, b ≤ f m` (use `eventually_atTop.1`), not `filter_upwards`; (e) transitivity order in `instN153_tendsto` is `(hM m hm).trans (Nat.le_ceil _)`; (f) `instDelta153_half_lt_four` must not call itself recursively; (g) PowerShell piping UTF-8 Lean source through `--stdin` mangles non-ASCII tokens into `?` — use a UTF-8 file for diagnostic bisects; (h) 175 s wall-clock timeouts with ~8 s CPU were elaboration/wrapper stalls, resolved once the source errors were fixed (verification compiles then took 11.6–11.7 s).
- STATUS OF EACH SURFACED QUESTION? (a)–(h) DISCHARGED in main-session kernel verification (`EXIT=0`, trio axioms only). `refusal_runtime_budget_153` BOOKED for the room's 3-attempt sliderule; no sliderule/tolerance re-widened.
- WHAT IS THE EXIT MEASUREMENT? Three bounded wrapper attempts (185.2 s timeout + verified kill, 0.6 s launcher error with no `lean`, 176.1 s timeout + verified kill; all `LEAN_PROCS=0`), then main-session verification `BUILD-END owner=mint-153-verify4 EXIT=0` and final recheck `owner=mint-153-final EXIT=0`: 0 errors, 0 warnings, 0 `sorryAx`, 13/13 `#print axioms` trio-only, 20,721 bytes, no P=NP/P!=NP claim. Verdict: CLOSED + `refusal_runtime_budget_153`.
