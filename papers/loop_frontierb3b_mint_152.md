# Loop frontierb3b_mint_152: unary→binary shape bridge and conditional frontier-link transfer — PARTIAL with named sub-field (bridge kernel-EXIT=0; unconditional shape fit BOOKED absent; `refusal_runtime_budget_152` booked)

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) mint_152, MODE: grounded, user's word: "proceed." Single room question: can CTW's imported unary-indicator engine be bridged to the binary `oneHotSumBits` engine our frontier link consumes, and does the resulting statement match the frontier link's shape? Two independent moves per [C]: (1) UNBUNDLE / SHAPE BRIDGE; (2) QUANTIFIER / FRONTIER-LINK SHAPE CHECK. `RestrictedGate141` and Mint149's NO are NOT re-litigated; no budget/tolerance re-widened [A]. No P=NP / P!=NP claim.

## Before-room closure declaration ([D])

`closure(Γ)` = declared `ClosureGamma151` (Mint149 NO at `(68, 1/8, r68, 2)`, `Dfun89 68 (1/8) = 65`; Mint150 `ImportedFrontierAbsence150` / `BondExhaustion150`; Mint151 CTW import + bridges B1–B3 + `CTWFrontierLinkImportAbsence151`; Mint140 AW15 import REFUTED; Mint139 numeric REFUTED; Mint141 seven-level `dfunBound141` fixed sliderule). Declared in-file as `ClosureGamma152`, discharged as `closureGamma152` (trio axioms). Universe unclosed: every new bridge/object is declared as a formal condition per room; no absolute nonexistence outside `closure(Γ)`.

## Move 1 (UNBUNDLE / SHAPE BRIDGE): DISCHARGED in kernel

### Finite identity (primary receipt)

- `weight_eq_boolSum`: `Cslib.BitString.weight x = ∑ i : Fin m, (if x i then 1 else 0)` (via `weight_eq_sum_toNat`).
- `nat_mod_two_zmod2`: `((a % 2 : Nat) : ZMod 2) = if a % 2 = 1 then 1 else 0`.
- `binaryDigitFilter m k := Finset.univ.filter (fun s : Fin (m+1) => ((s.val / 2^k) % 2) = 1)`.
- **`oneHotSumBits_eq_unaryIndicatorSum152`**:
  `∀ m (x : Fin m → Bool) (k : Fin (m+1)), oneHotSumBits m x k = ∑ s ∈ binaryDigitFilter m k.val, (if weight x = s.val then (1 : ZMod 2) else 0)`.
  Proof: `weight x ≤ m` gives the unique witness `s0 = ⟨weight x, _⟩` in `Fin (m+1)`; `Finset.sum_eq_single_of_mem` (or `sum_eq_zero`) collapses the selector sum to the k-th bit of `weight x`.

### Gate-level lift (degree non-increase verified kernel-wise)

- `binaryDigitLiftPoly Q r a k := Mint27.gateFinSum (fun s : Fin (m+1) => if ((s.val / 2^k.val) % 2 = 1) then Q r a s else Mint27.gateZero)`.
- `binaryDigitLiftPoly_eval` (`Mint27.eval_gateFinSum` + `Finset.sum_filter`) and `binaryDigitLiftPoly_degreeBound` (`Mint27.deg_gateFinSum` + `Mint27.deg_gateZero`): the lifted degree bound is `Dmax r a k = Finset.univ.sup (fun s => Dfun r a s)`, i.e. the supremum of the existing per-coordinate bounds — **no degree increase**, only ≤ m+1 gates in the sum.
- **`CTWBinaryLiftedShape152` / `ctwBinaryLiftedShape152`**: lifts `Mint151.ctwImportedGateShape151` preserving every cslib quantifier verbatim (`0 < δ < 4`, `∀ᶠ n`, `m ≤ C·n^(5/2−δ)`, `Rr ≤ 2^(n^(δ/100))`, `Aa ≤ n^(10 log₂ n)`, degree `(Dfun : ℝ) ≤ n^(1−δ/6)`, `∀ρ` with `#ρ.free ≤ n^(2−δ/2)`, `∃ achoice`, `card/Rr ≤ 2^(−n^(δ/500))`), with target replaced by `oneHotSumBits m x k`. Error inheritance is by subset monotonicity of the bad-seed filter (binary bad seeds ⊆ unary bad seeds), plus `div_le_div_of_nonneg_right` and `Finset.card_le_card`.

## Move 2 (QUANTIFIER / FRONTIER-LINK SHAPE CHECK)

Frontier-link actors/currency/anchor table (shape rule: report disagreement, never average):

| Shape slot | Lifted CTW binary shape | Frontier link | Verdict |
|---|---|---|---|
| Gate algebra / `oneHotVec` / `DegreeBound` | `PolyF2Gate (Fin m × Fin 2)` via `gateFinSum` | same F₂ gate algebra (`PolyF2Gate`, `oneHotVec`) | **MATCH** |
| Target object | `oneHotSumBits m x k` (binary digits) | `oneHotSumBits m x` / `((transform C).poly i)` | **MATCH** (Mint151's `ctwTarget_ne_oneHotSumBits151` obstruction removed by Move 1) |
| Seed/advice/currency | `Fin Rr`, `Fin Aa`, `achoice`, `card/Rr`, description price = degree | `Rr`, `Aa`, `achoice`, `card/Rr`, description price = uniform Nat `D` | **MATCH** on actors/currency separation; **DISAGREE** on uniform Nat `D` |
| Anchor (G1) | `∀ρ : PartialAssignment (Fin m)` with `#ρ.free ≤ n^(2−δ/2)` | `∀(I,w)`, `GoodColumn C I (extendSpec w) (boundBSeq ε n)` | **DISAGREE** unless `#ρ.free = m ≤ n^(2−δ/2)` admits `PartialAssignment.empty` |
| Parameterization (G2) | `m ≤ C·n^(5/2−δ)` existentially tied to `n` | hidden-bit arity `m = 2h` determined by `C` | **DISAGREE** without an instantiation `nOfM → ∞` |
| Degree budget (G3) | real `(Dfun : ℝ) ≤ n^(1−δ/6)` | uniform Nat `D ≤ m^(1/2+γ)` | **DISAGREE** without `n^(1−δ/6) ≤ m^(1/2+γ)` |
| Error index (G4) | `2^(−n^(δ/500))` | `errProb m → 0` | **DISAGREE** without Tendsto of the `nOfM`-composed error |

The four undischarged gaps are packaged as the formal condition `FrontierShapeInstantiation152 γ` (`∃ δ C nOfM`, `0<δ<4`, `Tendsto nOfM atTop atTop`, plus the three eventual inequalities and `Tendsto (fun m => 2^(−(nOfM m)^(δ/500))) atTop (nhds 0)`). They are consistent for small δ and γ>0 (not refuted), but **cslib supplies none of them**.

- **`ctwBinaryLift_to_1hotSUMPointwiseTilde152`** (DISCHARGED): `FrontierShapeInstantiation152 γ → CTWBinaryLiftedShape152 → Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`. With `ρ = PartialAssignment.empty` (`free = univ`, `agrees_empty`), the subcube quantifier becomes whole-cube; `achoice` is then a fixed function of `r`, absorbed into `P' r k := P r (achoice r) k` with no advice slot; uniform Nat `D` is the double supremum over `r` and `k` (attained by `Finset.exists_mem_eq_sup`, hence no `+1` ceiling slack); bad/good filter complementation uses `Finset.card_filter_add_card_filter_not`.
- **`ctwBinaryLift_conditionalFrontierTransfer152`** (DISCHARGED): composes with `Mint27.almanWilliamsPointwiseOutBounded_of_1hotSUMTilde` to give `FrontierLinkRequirement152 ε W0` for `0<ε<1`, `0<γ<ε/24`, whenever `FrontierShapeInstantiation152 γ` holds.
- **`ctwBinaryLift_cannotDeliverRefutedField152`** (DISCHARGED): `¬ (CTWBinaryLiftedShape152 → Mint150.TargetThrThrField150)`; no false identification with the refuted whole-cube field is forced.
- **`CTWBinaryFrontierLinkAbsence152`** (BOOKED in `closure(Γ)`): the lifted import frame fits the frontier link **only conditionally** on the four named shape-fit conditions; unconditionally it does not fit. Frontier-link field stays OPEN (not refuted).

## Kernel status (honest): PARTIAL with named sub-field + named refusal; main-session verification EXIT=0

Fixed sliderule ([A]): at most 3 compile attempts × 180 s wall-clock with verified child-`lean` kill on timeout, no re-widening.

| Attempt | Wall time | Result | Notes |
|---|---|---|---|
| 1 | 57.9 s | `EXIT=1`, `LEAN_PROCS=0` | `Mint27` namespace prefixes missing on `gateFinSum`/`eval_gateFinSum`/`deg_gateFinSum`, `Finset.sup` codomain ambiguity (`OrderBot ℝ`), stray `n` in `filter_upwards`; `if_neg`/`push_neg` deprecation warnings |
| 2 | 15.2 s | `EXIT=1`, `LEAN_PROCS=0` | `simp only [apply_ite]` no progress on `PolyF2Gate.eval`, `.trans` on `DegreeBound` (∀ Prop), un-unfolded `let D` before `rw`, extra `ring` after `field_simp` |
| 3 | 14.0 s | `EXIT=1`, `LEAN_PROCS=0` | Three small elaboration errors: `Finset.sum_filter` pattern under `.eval v`, `hD` needing an extra `k` index for the summed coordinate, `Finset.le_sup` needing explicit `s`/`f` arguments |

3/3 room compile attempts used. Final repairs applied with **NO fourth room compile** (Mint149/Mint151 precedent); `refusal_runtime_budget_152` is BOOKED, no sliderule or tolerance widened. **Main-session kernel verification (after the room's budget closed):** `BUILD-END owner=mint-152 EXIT=0`, 0 errors, 0 warnings, 0 `sorryAx`, all 12 `#print axioms` lines report only `[propext, Classical.choice, Quot.sound]` (or the `[Quot.sound]` subset), `Get-Process lean` empty. File size 26,753 bytes (< 100 KB). No `sorry`, `admit`, `axiom`, or `native_decide` introduced.

Verdict: **PARTIAL with named sub-field** (unary→binary finite identity, gate-level lift with degree non-increase, lifted CTW quantifiers, conditional transfer to `Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde` and `FrontierLinkRequirement152`, and no-refuted-field receipt all kernel-EXIT=0 trio-only) + **named absence booking** `CTWBinaryFrontierLinkAbsence152` for the unconditional lifted import frame (relative to `closure(Γ)`) + **named refusal** `refusal_runtime_budget_152`.

### Five-failure audit (strict)

1. k-marginal LP / Sherali–Adams bond: not re-derived; no local-consistency LP appears.
2. Count-LP moment / moment-functional bond: not re-derived; error transfer uses `card/Rr` subset monotonicity, not a moment functional.
3. Tensor-truncation / smooth bond: not re-derived; the lift is exact F₂ gate algebra (`gateFinSum`, symmetric-difference `gateAdd`).
4. Enumerator-average correction: not re-derived; matched and disagreed shape slots are reported separately, never averaged (Fig 9 :60).
5. Lockstep remainder chaining: not re-derived; no remainder from Mint140/Mint151 is promoted to a new scale.

### Figure compliance (all-figures rule, simultaneous)

Fig 1 (ground-first): `closure(Γ)` declared before the bridge ([D]); Fig 2 :45 frames the range against the ground (`ctwBinaryLift_cannotDeliverRefutedField152`); Fig 3 domain transfer of CTW's unary indicator into our binary gate language via `binaryDigitFilter` + `binaryDigitLiftPoly`; Fig 4 :30-32 round-trip gap measured by the kernel identity `oneHotSumBits_eq_unaryIndicatorSum152` (which CLOSES Mint151's `0` vs `1` target-object gap); Fig 5 :42-43 named absence booked rather than another re-derivation; Fig 6 :21 both moves stay inside `closure(Γ)` and add no absolute axiom; Fig 7 no line governs the choice of `nOfM` (explicit silence, declared as condition (G2)); Fig 8 :48 high overlap math-to-math buys the bridge and conditional transfer, not an unconditional frontier-link discharge; Fig 9 :60 filters for budget (`card/Rr` subset monotonicity), witnesses for verdict (`oneHotSumBits_eq_unaryIndicatorSum152`, `ctwBinaryLift_cannotDeliverRefutedField152`); Fig 10 verifier non-access: all receipts are kernel `#print axioms` lines; Fig 11 substituted habitat: `PartialAssignment.empty` replaces `GoodColumn` only under condition (G1), with disagreement reported; Fig 12 :46/:125-126 typed bonds and two currencies separated (`Dfun`/`D` vs `Rr`/`Aa`); Fig 13 :30-32 no remainder chained; Fig 14 :153-155 reading-transform changes the shape (unary `1[weight x = s]` → binary `oneHotSumBits`, `Mint27.gateFinSum` lift) while operands stay; Operators/Symbols: `open` / `Finset.sum_filter` / `Finset.exists_mem_eq_sup` / `oneHotVec` / `DegreeBound` used in native notation. Figures 7, 10, 11: explicit silence where no line governs the undischarged instantiation.

## Pathmap addendum and updated Tier B open-field list

See `papers/pathmap_addendum_mint_152.md`. Build receipt: `papers/build_receipt_mint_152.md`.

## Between-loop aggregate diagnostics (canonical eight-step formula)

- WHERE DID YOU START, AND HOW FAR HAVE YOU COME? Start: Mint151's kernel-certified target-object disagreement (`1[weight x = s]` vs `oneHotSumBits m x k`, 0 vs 1 at `m=1`), imported CTW shape in our gate language, and four remaining quantifier/anchor gaps. Now: the finite unary→binary identity is kernel-proved, the gate-level lift preserves degree (sup of existing bounds, no `+1` slack) and all cslib quantifiers, and the conditional transfer to the frontier link's whole-cube `Õ(√m)` engine + Mint27's THR→THR requirement is kernel-proved modulo four explicitly named instantiation conditions.
- WHAT TRACTION HAS BEEN FOUND? Mint151's target-object obstruction is genuinely REMOVABLE by an exact finite identity (not by widening anything): `oneHotSumBits_eq_unaryIndicatorSum152` turns CTW's unary list into the binary digit list with ≤ m+1 gate additions and strictly smaller bad-seed set. `PartialAssignment.empty` (`free = univ`, `agrees_empty`) is the exact actor that converts cslib's subcube quantifier into whole-cube coverage once `#free = m ≤ n^(2−δ/2)`; advice collapses into the gate list with no `Aa` slot.
- WHAT IS STILL OPEN, AND WHAT WOULD CLOSE IT? The four named conditions (G1)–(G4) packaged in `FrontierShapeInstantiation152 γ` (an instantiation `nOfM → ∞` satisfying `m ≤ C·n^(5/2−δ)`, `m ≤ n^(2−δ/2)`, `n^(1−δ/6) ≤ m^(1/2+γ)`, and error → 0), plus the frontier-link THR→THR field itself. Nothing in cslib supplies `nOfM`; the bridge must be paired with an independent arithmetic/instantiation construction (or a genuinely different low-degree approximation route) to close the frontier link unconditionally.
- WHAT DID THE AGGREGATE SURFACED (unbundled, one per line)? (a) `Mint27.{gateFinSum,eval_gateFinSum,deg_gateFinSum,gateZero,eval_gateZero,deg_gateZero}` are namespaced under `Mint27`; (b) `Finset.sup` with expected type `ℝ` coerces the function codomain and demands `OrderBot ℝ`, so ascribe the Nat result before casting; (c) `DegreeBound` is a `∀`-Prop, so chain `le` on monomial membership, not `.trans` on `DegreeBound`; (d) a uniform degree bound over a `gateFinSum` requires `hD : ∀ r a s k, Df r a s ≤ D r a k` (the summed coordinate differs from the target digit `k`); (e) `Finset.le_sup` needs explicit `s`/`f` when nested; (f) `Finset.sum_filter` does not rewrite through `PolyF2Gate.eval` on an `if`-gate, so an intermediate `Finset.sum_congr` + `by_cases` is needed; (g) `field_simp` can close a linear field identity completely (no trailing `ring`); (h) `Finset.exists_mem_eq_sup` needs `letI : NeZero Rr` for `Finset.univ_nonempty` on `Fin Rr`; (i) import-heavy elaboration is no longer a timeout risk once `FrontierB3bMint151.olean` is present (first compile 57.9 s).
- STATUS OF EACH SURFACED QUESTION? (a)–(h) DISCHARGED in the main-session verification (`EXIT=0`, trio axioms only); (i) CONFIRMED on all four compiles (< 58 s each, `LEAN_PROCS=0`). `refusal_runtime_budget_152` BOOKED for the room's 3-attempt sliderule.
- WHAT IS THE EXIT MEASUREMENT? Three bounded wrapper attempts (57.9 s, 15.2 s, 14.0 s; all `EXIT=1`, all `LEAN_PROCS=0`, no timeout/kill needed), then main-session verification `BUILD-END owner=mint-152 EXIT=0`, 0 errors, 0 warnings, 0 `sorryAx`, 12/12 `#print axioms` trio-only, 26,753 bytes, no sliderule widening, no P=NP/P!=NP claim. Verdict: PARTIAL with named sub-field + `CTWBinaryFrontierLinkAbsence152` + `refusal_runtime_budget_152`.
