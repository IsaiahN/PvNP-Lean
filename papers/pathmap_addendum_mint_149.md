# Pathmap addendum — Tier B mint_149 (`FrontierB3bMint149`)

Room: `frontierb3b_mint_149` (SETTLEMENT / GENERATIVE, grounded, relaunch
after runaway). Landing: `lean/FrontierB3bMint149.lean` (24,544 bytes),
namespace `FrontierB3bMint.Mint149`, importing only
`FrontierB3bMint148`. Full record:
`papers/loop_frontierb3b_mint_149.md`; build receipt:
`papers/build_receipt_mint_149.md`.

Change to the Tier B map (no route re-opened, no sliderule widened):

- Small window `65 ≤ n ≤ 99` at `ε = 1/8`: compact symbolic **full-cube
  finite dual refutation** of `SmallWindowGate149` (uniform in-budget
  YES field) at `n = 68`, canonical coin `r68` (sample multiplicities 4
  at `q68 = 0`, 3 at `p68 = 1`), `j = 2`, where
  `Dfun89 68 (1/8) = 65` (`dfun68_149`). The dual
  `λ = (q68,1) + (q68,1)(p68,1)` annihilates all degree-`≤ 65`
  monomials on the window-saturated 66-dimensional subcube
  `{x | x q68 = true ∧ x p68 = false}` by a fixed-point-free coordinate
  involution, while `⟨λ, thrBit 2⟩ = 1`.
- The first mint_149 draft's orbit-system reduction is diagnosed UNSOUND
  over F2 (even stabilizer order ⇒ no Reynolds averaging; orbit NO does
  not imply full-cube NO). No orbit `decide` blob is carried forward.
- `SmallWindowAbsence149` (= `SmallWindowGate149`) is BOOKED and refuted
  by `smallWindowDualRefutation149`; `GlobalPanelAbsence149` carries
  `Mint148.GlobalPanelAbsence148` relative to `closure(Γ)` only.
- `refusal_runtime_budget_149` (NEW, BOOKED): 3/3 compile attempts
  consumed at 32.7 s / 20.9 s / 35.7 s with verified child-`lean`
  cleanup; final repairs applied with no fourth compile. **Kernel
  verification pending (main session required):** no `EXIT=0`, no
  verified `sorryAx`/axiom receipt.
- Mint140 AW15 import remains REFUTED (`importedPrefix149`,
  `familiesClause149_of_absence`); Mint139 numeric, Mint144 monotone
  transfer, Mint116 selector, Mint123 full-range refutations carried;
  `ParametricCostAbsence148` and `refusal_frontier_threshold_148` carried.

Verdict: compact dual refutation FORMALIZED pending kernel verification;
`refusal_runtime_budget_149` booked. No P=NP/P!=NP claim.
