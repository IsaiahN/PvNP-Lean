import LeanReceipts.Block0

/-!
# B1 — THE UNIT-EXTENSION LEMMA, the mechanical half (run 334)
## B1a proven; B1b's open mechanism isolated as the named hypothesis

Per the run-332 correction: the NAIVE extension is falsified (0/65 on the
record's selections) — the mechanism is the RE-SOLVE, and the constructive
rule is the open work. The honest decomposition:

- **B1a (THIS BLOCK, proven):** the conditional form — IF the old dual is
  feasible AND the slack condition holds (every non-erring cube covering `p`
  carries load ≤ cap − wp under the old dual), THEN the extended dual
  `extendW wps p wp` is feasible AND the mass gains exactly `wp`.
- **B1b (the named obligation, NOT proven):** the slack condition's
  GUARANTEE from the selection structure — the LP-structure work. The
  empirical side: the Δν* census (+1.00 at every integral step, 0 misses).

**No P vs NP claim.**
-/

set_option maxHeartbeats 100000000

namespace Dual

/-- THE SLACK CONDITION (B1b's isolated hypothesis): every non-erring pattern
covering `p` has load ≤ cap − wp under the old dual. -/
def slackCond (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (wp : Nat) (patterns : List (List Lit)) : Prop :=
  ∀ t ∈ patterns, (errsOn t off = false) →
    (covers t p = true) → loadW t wps + wp ≤ cap

/-- The old dual's feasibility, in the Prop form the case analysis consumes. -/
def OldFeasible (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (patterns : List (List Lit)) : Prop :=
  ∀ t ∈ patterns, errsOn t off = true ∨ loadW t wps ≤ cap

/-- The extended dual's feasibility, in the same Prop form. -/
def NewFeasible (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (wp : Nat) (patterns : List (List Lit)) : Prop :=
  ∀ t ∈ patterns, errsOn t off = true ∨
    loadW t (extendW wps p wp) ≤ cap

/-- The load over the extended assignment: it gains exactly `wp` on the
patterns covering `p`, and is unchanged on the rest. -/
theorem loadW_extend (t : List Lit) (wps : List (List Bool × Nat))
    (p : List Bool) (wp : Nat) :
    loadW t (extendW wps p wp) =
      loadW t wps + (if covers t p then wp else 0) := by
  unfold extendW loadW covers
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

/-- **B1a** — the conditional unit-extension's feasibility half. -/
theorem B1a_feasibility (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool) (wp : Nat)
    (patterns : List (List Lit))
    (hfeas : OldFeasible off wps cap patterns)
    (hslack : slackCond off wps cap p wp patterns) :
    NewFeasible off wps cap p wp patterns := by
  intro t ht
  by_cases h_err : errsOn t off = true
  · exact Or.inl h_err
  · have h_not_err : errsOn t off = false := by
      cases hb : errsOn t off with
      | true => exact absurd hb h_err
      | false => exact rfl
    by_cases h_cov : covers t p = true
    · exact Or.inr (by
        rw [loadW_extend t wps p wp]
        simp [h_cov]
        exact hslack t ht h_not_err h_cov)
    · have h_cov' : covers t p = false := by
        cases hb : covers t p with
        | true => exact absurd hb h_cov
        | false => exact rfl
      exact Or.inr (by
        have hf := hfeas t ht
        have hld := loadW_extend t wps p wp
        rw [h_cov'] at hld
        simp at hld
        rcases hf with h1 | h2
        · exact absurd h1 h_err  -- unreachable: h_err has errsOn = false
        · rw [hld]
          exact h2)

/-- **B1a** — the pair: feasibility + the exact mass gain. -/
theorem B1a_extension (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat) (p : List Bool) (wp : Nat)
    (patterns : List (List Lit))
    (hfeas : OldFeasible off wps cap patterns)
    (hslack : slackCond off wps cap p wp patterns) :
    NewFeasible off wps cap p wp patterns ∧
    dualMass (extendW wps p wp) = dualMass wps + wp :=
  ⟨B1a_feasibility off wps cap p wp patterns hfeas hslack,
   extendW_mass wps p wp⟩

end Dual
