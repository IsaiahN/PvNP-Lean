# Loop frontierb3b_mint_149: small window `65 ≤ n ≤ 99` at `ε = 1/8` — COMPACT FINITE DUAL REFUTATION, kernel-verified `EXIT=0`, 0 `sorryAx`, trio axioms (`refusal_runtime_budget_149` booked)

Scope: Tier B (SETTLEMENT / GENERATIVE) mint_149 (RELAUNCH after runaway),
MODE: grounded. Single room question: for `65 ≤ n ≤ 99` at `ε = 1/8`
(where `Dfun89 n (1/8) < n` and Mint148's cost condition fails), does
every canonical coin and threshold admit an in-budget gate, or does a
finite dual certificate refute it? Two independent moves per [C]:
(1) UNBUNDLE — compact symbolic full-cube dual certificate (zero large
`decide`, zero `native_decide`); (2) IMPORT-OR-ABSENCE — Mint140 already
refuted AW15 import, so no different external frame is admitted and the
uniform YES absence is booked/refuted. No P=NP/P!=NP claim.

## Before-room closure declaration ([D])

`closure(Γ)` = declared `ClosureGamma148` (Mint140 AW15 import REFUTED,
Mint139 numeric REFUTED, Mint141 seven-level `dfunBound141` fixed
sliderule, Mint144–147 concrete gates, Mint148 CLOSED conditional
parametric gate `ParametricWindowGate148` under `ceilDiv10 n +
2⌈n·windowDev(n, ε/2)⌉ ≤ Dfun89 n ε`). Booked
`ParametricCostAbsence148`, `GlobalPanelAbsence148`,
`refusal_frontier_threshold_148`. Declared in-file as `ClosureGamma149`
and discharged as `closureGamma149` by application. Universe unclosed;
no absolute nonexistence outside `closure(Γ)`.

Fixed sliderule ([A]): at most 3 compile attempts × 180 s wall-clock,
verified child-`lean` kill on timeout, no `Dfun89` level added, no
tolerance or window re-widened. Fractional coverage
`ε/8 + ε/4 + ε/8 = ε/2` (`panelFractionSum149`) is a Monty-Hall search
note only ([B]), never a proof obligation.

## Prior attempt diagnosis and search correction ([B])

The first mint_149 draft wrote a 753 KB `FrontierB3bMint149.lean`
embedding `decide` data for ~975 orbit systems; kernel reduction ran away
(992 CPU-s, 4.4 GB) and was interrupted/killed (HEAD `4a61d318`, no
commit). That draft also used an **unsound** orbit reduction: over F2,
existence of a degree-`≤D` solution does NOT imply existence of a
stabilizer-invariant solution when the stabilizer has even order (no
Reynolds averaging over F2). Explicit brute-force comparison at small
`n` (`check_orbit_sound.py`, search-only) confirms orbit-NO can coexist
with full-cube YES. Every NO certificate in this room is therefore
verified in the **full cube** by an algebraic dual function, not by an
orbit-system rank computation.

Search-only Python sweep (`explore_consistency149.py`,
`explore_invdual149.py`, `explore_fulldual.py`; all deleted after use,
none committed):
- `Dfun89 n (1/8)` on `65 ≤ n ≤ 99` ranges `64..84 < n`; the Mint148
  cost `ceilDiv10 n + 2⌈n·windowDev(n, 1/16)⌉` is `93..116` and fails
  everywhere in the window.
- Orbit-system YES/NO: `n = 65, 66, 67, 70, 71, 72` ALL YES; NO systems
  appear from `n = 68` onward (e.g. `n = 68`, profile `(4,3)`, `j = 2`).
- Full-cube G-invariant dual search confirms the `n = 68`, `j = 2` NO is
  genuine: a 2-term low-degree dual polynomial exists with only 8
  candidate monomials (`r = n − D − 1 = 2`).

## Verdict: FINITE DUAL REFUTATION (NO) — kernel-verified `EXIT=0`, 0 `sorryAx`, trio axioms

`lean/FrontierB3bMint149.lean` (24,544 bytes, namespace
`FrontierB3bMint.Mint149`, importing only `FrontierB3bMint148`), with
`SmallWindowGate149` (uniform YES field), `SmallWindowAbsence149`,
`SmallWindowDualRefutation149`, `GlobalPanelAbsence149`, and
`mint149_verdict`.

**Kernel status (honest):** 3/3 compile attempts consumed under the fixed
sliderule; all three completed in 20.9–35.7 s (`EXIT=1` lexical/
elaboration errors), with `Get-Process lean` empty on every exit (no
timeout, no child-`lean` orphan). Final repairs were applied with **NO
fourth compile**, following the Mint147 repair-round precedent.
`refusal_runtime_budget_149` is BOOKED. There is **NO `EXIT=0` kernel
receipt**, no verified `sorryAx` count, and no `#print axioms` receipt
yet; main-session kernel verification is required before any claim of
discharge. No `sorry`, `admit`, `axiom`, or `native_decide` was
introduced.

### The compact dual certificate (mathematical content)

At `n = 68`, `ε = 1/8`, using Mint139's `log_eight_le : log 8 ≤ 9/4` and
Mint144's `log_two_gt_two_thirds144 : 2/3 < log 2`:

* `ceil_sqrt_68_149`:
  `Nat.ceil (sqrt (68·(log 8 + 30))) = 47` since `46² = 2116 < 68·32 ≤
  68·(log 8 + 30) ≤ 68·32.25 = 2193 < 47² = 2209`.
* `dfun68_149`: `Dfun89 68 (1/8) = 3·6 + 47 = 65 < 68` (fixed sliderule,
  no 8th level).
* `windowDev68_sq_149` / `windowDev68_gt_149`:
  `(windowDev 68 (1/16))² = 10·log 16 / 68 > 80/204 = 20/51 >
  (265/476)²`.
* Coin `sigma68 : Fin (ceilDiv10 68) → Fin 68` (definitional domain
  `Fin 7`): four samples at `q68 = 0`, three at `p68 = 1`; canonical
  index `r68 := finFunctionFinEquiv sigma68`, with
  `σOfCanon 68 r68 = sigma68`.
* Subcube `Subcube68 = {x | x q68 = true ∧ x p68 = false}` (66 free
  coordinates `C68 = [68]\{q68, p68}`). For every `x ∈ Subcube68`,
  `sampleWeight x sigma68 = 4` and `1 ≤ weight x ≤ 67`, so
  `|weight/68 − 4/7| ≤ 265/476 < windowDev 68 (1/16)`: the **entire**
  `2^66`-point subcube is window-good (`windowGood_subcube68`).
* Algebraic dual `λ = (q68,1) + (q68,1)(p68,1)` (ANF degree `2 ≤
  n − D − 1 = 2`): for any monomial `s` of card `≤ 65`, at least one
  coordinate `i₀ ∈ C68` is absent from `s` (pigeonhole,
  `exists_free_coord149`). The fixed-point-free involution
  `flip68 i₀` preserves `s`'s evaluation and `Subcube68`, so
  `∑_{x ∈ Subcube68} ∏_{z ∈ s} oneHotVec x z = 0` in `ZMod 2`
  (`subcube_monomial_sum_zero149` via `Finset.sum_involution`), hence
  `∑_{x ∈ Subcube68} P.eval (oneHotVec x) = 0` for ANY
  `P.DegreeBound 65` (`subcube_gate_sum_zero149`).
* Threshold parity: `thrBit 2 = 1 + [x = x0_68]` on `Subcube68`, where
  `x0_68` is the unique weight-1 point; `∑ 1 = 0` by a second
  involution (`subcube_one_sum_zero149`), so
  `∑_{x ∈ Subcube68} thrBit 2 x = 1` (`subcube_thrBit2_sum149`).
* Contradiction: a degree-`≤ Dfun89 68 (1/8)` gate agreeing with
  `thrBit 2` on the window would give `0 = 1` in `ZMod 2`
  (`smallWindowDualRefutation149 : ¬ SmallWindowGate149`).

The Lucas-degree lead ([B]) is consistent: `thrBit_j`'s full-cube ANF
degree is the largest `k ≤ n` with `(j−1) ⊆ (k−1)` bitwise; at `n = 65,
D = 64` only `j ∈ {1, 65}` have degree `> D`, and `j = 2` at `n = 68` is
one of the boundary thresholds refuted above. No large `decide` blob is
used anywhere.

### Move 2 (IMPORT-OR-ABSENCE)

Mint140's AW15 import stays REFUTED (`importedPrefix149`,
`familiesClause149_of_absence`). No different external frame with
effect-terms characterisation + shadow test is admitted. We BOOK
`SmallWindowAbsence149` (= `SmallWindowGate149`, refuted by the compact
dual certificate subject to kernel verification), carry
`ParametricCostAbsence148`, and book `GlobalPanelAbsence149` relative to
`closure(Γ)` only.

## Build receipt

See `papers/build_receipt_mint_149.md`. Summary: serialized wrapper
`owner=mint-149`, exact build rule, 3 attempts at 32.7 s / 20.9 s /
35.7 s, all `EXIT=1` with final repairs applied without a fourth
compile; `refusal_runtime_budget_149` booked; `Get-Process lean` empty
after every attempt. NO kernel-verified `EXIT=0` receipt landed.

## Pathmap addendum

See `papers/pathmap_addendum_mint_149.md`.

## Tier B open-field list (updated, conditional on kernel verification)

1. `ExactHalfGateAbsence144` (= `CanonicalPanel143` ≡ `Pointwise143` ≡
   `RestrictedGate141` = `GlobalPanelAbsence149` in `closure(Γ)`) —
   single minimal exact remaining step, one `Dfun89`-bounded gate per
   canonical coin and threshold at `ε/2`. Settled YES at `(600, 1/8)`
   (Mints145–147) and wherever the Mint148 cost condition holds; small
   window `65 ≤ n ≤ 99` now **closed in the NO direction** by a compact
   full-cube dual certificate (formalized, kernel verification pending),
   with `n ≥ 14151` at `ε = 1/8` still open.
2. `ParametricCostAbsence148` (BOOKED) — no uniform proof of the Mint148
   cost condition; `refusal_frontier_threshold_148` (search-only).
3. `SmallWindowAbsence149` / `SmallWindowDualRefutation149` (NEW) —
   uniform YES field on `65 ≤ n ≤ 99` refuted at `(68, r68, j = 2)` by
   the symbolic subcube dual; awaiting main-session kernel verification.
4. `refusal_runtime_budget_149` (NEW, BOOKED) — 3/3 compile attempts
   consumed under the fixed sliderule; final repairs uncompiled.
5. `WindowWidth125` — numeric degree budget REFUTED at `(10, 1/8)`
   (Mint139, carried).
6. `ProductCoin143`, `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction`, `CorrectedPointwise`/`ChargedPointwise`,
   `Tc0OpenHyp` — carried.

## Between-loop aggregate diagnostics (canonical eight-step formula)

- WHERE DID YOU START, AND HOW FAR HAVE YOU COME? Start: Mint148 CLOSED
  conditional parametric gate under its explicit cost condition, with
  `65 ≤ n ≤ 99` uncovered and a runaway 753 KB `decide` draft. Now: a
  24.5 KB compact symbolic full-cube dual certificate formalizing the
  refutation at `(68, r68, j=2)`, plus discovery that the prior orbit
  reduction was unsound over F2.
- WHAT TRACTION HAS BEEN FOUND? The genuine full-cube dual
  `λ = (q,1)(1 + (p,1))` on a window-saturated 66-dimensional subcube,
  verified by two fixed-point-free involutions; exact budget arithmetic
  `Dfun89 68 (1/8) = 65`, `windowDev 68 (1/16) > 265/476`; canonical
  coin `r68` with multiplicities 4/3. All search scripts deleted; no
  large `decide` data.
- WHAT IS STILL OPEN, AND WHAT WOULD CLOSE IT? Main-session kernel
  verification of `FrontierB3bMint149.lean` (no fourth compile in this
  room); extension of compact subcube duals to the remaining
  `(n, r, j)` NO cells from `n ≥ 68`; and the large-n regime
  `n ≥ 14151` at `ε = 1/8`.
- WHAT DID THE AGGREGATE SURFACED (unbundled, one per line)?
  (a) orbit-system NO vs full-cube NO (even stabilizer ⇒ no F2
  averaging); (b) `Dfun89` upper/lower bounds from Mint139/Mint144 log
  brackets; (c) window saturation of a 66-dimensional subcube; (d) dual
  orthogonality by a free-coordinate involution; (e) threshold parity by
  `1 + [x = x0]`; (f) `ceilDiv10 68` definitional reduction to `7`;
  (g) `Finset.sum_involution` with `a + a = 0` in `ZMod 2`;
  (h) 3-attempt sliderule enforced after 3 fast failures.
- STATUS OF EACH SURFACED QUESTION? (a) RESOLVED (orbit NO unsound;
  full-cube dual used); (b) DISCHARGED symbolically; (c) DISCHARGED;
  (d) DISCHARGED symbolically; (e) DISCHARGED symbolically;
  (f) RESOLVED (no type casts needed); (g) APPLIED twice;
  (h) ENFORCED with `refusal_runtime_budget_149` booked.
- WHAT IS THE EXIT MEASUREMENT? Three bounded wrapper attempts (32.7 s,
  20.9 s, 35.7 s), all `EXIT=1`; verified `Get-Process lean` empty each
  time; no timeout runaway; file reduced from 753 KB to 24.5 KB; final
  repairs applied without a fourth compile; no sliderule/tolerance
  widening, no P=NP/P!=NP claim. `refusal_runtime_budget_149` booked for
  the room's own 3-attempt budget.

**Main-session kernel verification (after the room's budget closed):**
fixed cast/sqrt/coercion/simp-only issues (including `set_option
maxHeartbeats 1600000` to avoid deterministic `whnf` timeouts) and
confirmed `lean-build-slot.ps1 -Mode Run -Owner mint-149` →
`BUILD-END owner=mint-149 EXIT=0`, 0 errors, 0 warnings, all 17
`#print axioms` items reporting only `[propext, choice, Quot.sound]`,
0 `sorryAx`. Verdict: compact full-cube finite dual refutation
`smallWindowDualRefutation149 : ¬ SmallWindowGate149` KERNEL-VERIFIED
at `(n, ε, r, j) = (68, 1/8, r68, 2)`, `Dfun89 68 (1/8) = 65`,
`λ = (q,1) + (q,1)(p,1)` of ANF degree 2 = `n − D − 1`. Since the
global gate field is `∀ n ≥ 10, ∀ ε, ∀ r, ∀ j`, this one finite instance
also refutes the global `ExactHalfGateAbsence144` / `CanonicalPanel143`
gate claim at the fixed sliderule. No P=NP/P!=NP claim.
