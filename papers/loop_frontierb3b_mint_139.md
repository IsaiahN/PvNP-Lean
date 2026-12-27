# Loop frontierb3b_mint_139: UNBUNDLE the residue — `WindowWidth134` vs `RestrictedGate134`/`Pointwise126` — PARTIAL

Scope: Tier B (SETTLEMENT / FRONTIER-LINK) — the compound
residue over `RestrictedGate134` (≡ `PerCoinGate134` ≡
`Pointwise126`) plus the numeric `WindowWidth113` bound
(`2·delta79(n,eps/2)·n+2 ≤ Dfun89 n eps`, chained as
`WindowWidth115`–`WindowWidth125`).  This mint proves the
two fields assume DIFFERENT structural facts, unbundles
them into two independently named fields with DIFFERENT
`error_named`, and wires each separately into Mint54's
chain.  The numeric lane is REFUTED outright; the
selector/per-coin-gate lane stays PARTIAL with the exact
named sub-field.  No P=NP/P!=NP claim.

## Verdict: PARTIAL with named sub-field `RestrictedGate139`; numeric lane REFUTED (`¬ WindowWidth139`)

`lean/FrontierB3bMint139.lean` (`FrontierB3bMint.Mint139`;
imports `FrontierB3bMint134`; kernel `EXIT=0`, 0
`sorryAx`, trio axioms only: `propext`,
`Classical.choice`, `Quot.sound`; 0 errors, 0 warnings —
see build receipt).

**The two fields as exact non-equivalent statements.**
`WindowWidth139` is `Mint113.WindowWidth113`
(`windowWidth139_eq_113`, by `rfl`):
`∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1/4 →
2 * (delta79 n (ε/2) * n) + 2 ≤ (Dfun89 n ε : ℝ)` —
a closed Π-statement over `Nat`/`ℝ` arithmetic.  It
mentions no gates, no `thrBit`, no `WindowGood`, no
selector.  `RestrictedGate139` is
`Mint134.RestrictedGate134` (`restrictedGate139_eq_134`,
by `rfl`): for `10 ≤ n`, `0 < ε < 1/4`,
`dfunBound134 n ε < n`, every canonical coin `r` and
every `1 ≤ j ≤ n`, there is a gate `P` of degree
`≤ Dfun89 n ε` reading `thrBit j x` on every
window-good `x` — an ∃-over-gates statement.  It
mentions no `delta79`: its degree cap only bounds gates
from above and constrains no lower bound on `Dfun89`.
The two vocabularies are disjoint, and their truth
values differ at one explicit instance
(`instance_separation139`), so neither field implies
the other there: the numeric inequality is FALSE at
`(n,ε) = (10,1/8)` while the per-coin gate conclusion
is TRUE at `(10,1/8)`.

**What was discharged.**

- THE NUMERIC REFUTATION (new, in-file):
  `numericFailure139` — `¬ (2 * (delta79 10 ((1/8)/2)
  * 10) + 2 ≤ (Dfun89 10 (1/8) : ℝ))`.  The instance
  arithmetic is fully computed in-file from Mint89's
  defining equations (`Dfun89_10`: `Dfun89 10 (1/8) =
  3·Dfun89 1 (1/32) + ⌈√(10·(ln8+30))⌉ = 3 + 18 = 21`,
  using `ceil_sqrt_18`: `17 < √(10·(ln8+30)) ≤ 18`)
  plus `Mint79.delta_mul_n79`
  (`delta79(10,1/16)·10 = 10·√(ln16) > 19`, since
  `ln16 > 2`).  The needed elementary log bounds are
  proved in-file, not imported: `log_two_gt_half`
  (`ln 2 > 1/2`, from `ln x < x−1` at `x = 1/2`),
  `log_two_le_threequarters` (`ln 2 ≤ 3/4`, from
  `2 ≤ e^(3/4) = (e^(1/4))^3` with
  `e^(1/4) = (e^(1/8))^2 ≥ (9/8)^2`, so
  `e^(3/4) ≥ (81/64)^3 = 531441/262144 ≥ 2`),
  `log_eight_le`, `log_sixteen_gt`.  Hence
  `not_windowWidth139`: `¬ WindowWidth139` — the
  numeric bound is not merely unproved, it is false
  already at `(10,1/8)`.
- THE SEPARATION INSTANCE (new, in-file):
  `instance_separation139` — the numeric inequality
  fails AND the per-coin gate holds at `(10,1/8)`.
  The gate side is `perCoinGate139_at_instance`, via
  Mint134's `√`-budget regime
  (`perCoinGate134_of_sqrtBudget`: `10 ≤
  ⌈√(10·(ln8+30))⌉ = 18`, so the full-range gate of
  degree `≤ 10` reads `thrBit` on every window-good
  `x`).  This is the "vice versa" witness: the
  per-coin gate conclusion can hold where the numeric
  bound is false — the bound is not necessary for
  the gate at an instance, and the gate's degree cap
  says nothing about `2δn+2`.
- THE NUMERIC LANE'S ONLY DISCHARGED USE:
  `perXGateDegree139` — under the numeric hypothesis,
  the per-`x` gate of degree `< w` (with
  `w < 2·δ·n+2`) is `Dfun89`-bounded (Mint127's
  conditional degree step `perXGateDegree127`, by
  application).  It yields per-`x` gates, never the
  per-coin gate: `perXGate139` (`Mint134.perXGate134`)
  is `∀ x ∃ G`, while `RestrictedGate139` is
  `∃ G ∀ x`; and the window position depends on `x`
  through the sampled mean (`windowWeightBand139`,
  Mint127), so no `x`-independent weight window —
  and no x-uniform gate — follows.  The x-uniformity
  routes stay closed: `mixture_noGo139` (Mint127,
  every x-independent mixture `≤ 1/2`).
- THE TWO NAMED ERRORS (split, not compound):
  `NumericBoundFailure139` — the false inequality at
  `(10,1/8)`, proved (`numericFailure139`); the lane
  closes refuted.  `SelectorGateFailure139` — the
  catalog-route selector is refuted
  (`not_perCoinSelector139`: `¬ PerCoinSelector126`,
  Mint116 via Mint134), the full-range route
  overshoots (`not_fullRange139`, Mint123), and the
  per-coin gate itself remains the open field below.
- THE SELECTOR/PER-COIN-GATE LANE (wired separately):
  `restrictedGate139_iff_perCoinGate139` (exact
  equivalence, Mint134),
  `pointwise139_iff_perCoinGate139`,
  `pointwise139_of_restrictedGate139`,
  `onestep139_of_restrictedGate139`,
  `canonical139_of_pointwise139`,
  `recursive139_of_restrictedGate139`,
  `assembly139_of_restrictedGate139`,
  `sharp139_of_restrictedGate139`,
  `tilde139_of_restrictedGate139`,
  `synthesis139_of_restrictedGate139` — the full
  Mint54 chain (OneStep → Mint72 construction →
  Mint46 recursive → Mint42 assembly / sharp AW15 /
  Mint27 Tilde / Mint32 corrected CAPP), discharged
  as conditionals on `RestrictedGate139` alone.
  The numeric lane feeds nothing beyond
  `perXGateDegree139`.
  `mint139_verdict` bundles the conjunction.

**Named sub-field (not discharged).** `RestrictedGate139`
(= `Mint134.RestrictedGate134` ≡ `PerCoinGate139` ≡
`Pointwise126`): for `10 ≤ n`, `0 < ε < 1/4`,
`dfunBound134 n ε < n`, every canonical coin `r` and
every `1 ≤ j ≤ n`, a gate of degree `≤ Dfun89 n ε`
reading `thrBit j x` on every window-good `x` for that
coin (window at `ε/2`).  Exactly the per-coin field,
no more and no less
(`restrictedGate139_iff_perCoinGate139`).  Discharged:
wherever `n ≤ dfunBound134 n ε` (Mint134), at
`j = 0`, at `j > n`, below `n = 10`, and at the
instance `(10,1/8)` (new, in-file).  What remains is
the middle thresholds at large `n`, outside the
six-level budget, where the window moves with `x`
and the selector/full-range/memory routes are all
refuted or closed by the mixture no-go.  The numeric
lane's refutation changes nothing here except to
remove one false hope: there is no numeric budget
comparison to appeal to.

## Build receipt

- Wrapper: `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1
  -Mode Run -Owner mint-139 -Command "cd lean; lake env
  lean -R . FrontierB3bMint139.lean"` (workdir
  `PvNP-Lean`) — `BUILD-END owner=mint-139 EXIT=0`,
  0 errors, 0 warnings.  (No `sorry`/`admit`/`axiom`
  declarations in the file; the only axiom touches
  are `#print axioms` lines.)
- Dependency oleans: `lean/.lake/build/lib/lean/FrontierB3bMint134.olean`
  was missing; built via the wrapper with
  `lake env lean -R . FrontierB3bMint134.lean` (`EXIT=0`,
  trio axioms, not committed).  All other
  dependencies (mint-133/132/…/89 chains) were
  already built.  Only `lean/FrontierB3bMint139.lean`
  and this paper created; no sister
  `FrontierB3bMint*.lean` files edited (pre-existing
  unrelated untracked/modified files left alone); no
  `.olean` committed.
- `#print axioms` (34 theorems): trio (`propext`,
  `Classical.choice`, `Quot.sound`; printed as
  `choice`); no `sorryAx`.  The in-file proofs with
  real content are `log_two_gt_half`,
  `log_two_le_threequarters`, `log_eight_le`,
  `log_sixteen_gt`, `ceil_sqrt_18`, `Dfun89_10`,
  `numericFailure139`, `not_windowWidth139`,
  `perCoinGate139_at_instance`,
  `instance_separation139`; the rest are
  reducible alias `rfl`s or one-line applications of
  Mint134/Mint127.

## Pathmap addendum

- Tier B open-field list (updated): mint_139
  attempts `RestrictedGate133` (via mint_134's
  `RestrictedGate134`) + `WindowWidth134` and
  unbundles them.  Outcome: the two fields are
  proved structurally different — `WindowWidth139`
  (numeric, no gates) is REFUTED at `(10,1/8)`,
  where the per-coin gate conclusion holds, so the
  compound residue splits into the refuted numeric
  lane (`NumericBoundFailure139`, error: the false
  inequality `2·δ(10,1/16)·10+2 ≤ Dfun89 10 (1/8)`)
  and the open selector/per-coin-gate lane
  (`SelectorGateFailure139`, error: selector route
  `¬ PerCoinSelector126` plus the unproved
  per-coin gate at `1 ≤ j ≤ n`, `n ≥ 10`, outside
  the six-level budget).  The Mint54 composition is
  discharged as a conditional on the restricted
  field alone.  The single remaining step is a
  selector-free `Dfun89`-bounded gate per canonical
  coin reading `thrBit` on every window-good `x` —
  not a numeric budget comparison, not a reduction
  gap.

## Tier B open-field list (updated)

1. `RestrictedGate139` (= `PerCoinGate139` =
   `PerCoinGate134` = `Pointwise139` = `Pointwise134` =
   `Pointwise126` = `Mint112.PointwiseOnWindow112` = …)
   — the minimal exact remaining step: one
   `Dfun89`-bounded gate per canonical coin `r` and
   threshold `j` reading pointwise on window-good
   coins.  Discharged at `j = 0`, at `j > n`, below
   `n = 10`, wherever `n ≤ dfunBound134 n ε`
   (six-level budget), and at the instance
   `(10,1/8)`.  The remaining gate must interpolate
   where the window moves with `x` (mint_127's band)
   at `Dfun89` budget — selector-free and analytic.
   Mint_139 removes the numeric lane from this
   residue: the `WindowWidth` bound it might have
   appealed to is false.
2. `WindowWidth139` (≡ `Mint113.WindowWidth113` =
   `WindowWidth125`) — CLOSED BY REFUTATION
   (mint_139): `2 * delta79(10,1/16) * 10 + 2 > 21 =
   Dfun89 10 (1/8)`, since `delta79(10,1/16)·10 =
   10·√(ln16) > 19`.  Removed from the open list;
   its only discharged use (the conditional per-`x`
   degree step) is recorded, not appealed to.
3. `ProductCoin126` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin124`) — the selector-free panel
   sufficient condition (residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction
   side closed under mint_40 for
   `LTFWeightIndepRestriction` itself.
5. `CorrectedPointwise`/`ChargedPointwise`
   (universal-W0 / charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).
