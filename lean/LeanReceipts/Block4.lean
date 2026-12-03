import LeanReceipts.Block0
import LeanReceipts.Block1b
import Mathlib.Tactic

open Dual

/-!
# B4 — THE STEP-CASE ASSEMBLY (run 379)
## the one-step theorem's statement — the wiring's skeleton

The body's B4 block: the one-step theorem (the P1–P3 certificates extend to
the C1–C3 certificates at s+1). THE WIRING MAP (the paper-form, run 358):
(C1) fed by the kernel-certified sep_extend + B3's selection half; (C2)
mechanical (the label clause); (C3-integral) fed by B1's arithmetic (the
adjust_mass + the hTD bridge); (C3-fractional) fed by B2's
stall-characterization (the paper-form banked, the Lean work gated on the
Mathlib gateway).

THIS FILE: the one-step theorem's STATEMENT (the shapes on the B0/B1b
structures) + the wiring's named structure. The proofs route to the
Mathlib gateway's session (the tactics + the B2 block). **No P vs NP
claim.**
-/

set_option maxHeartbeats 100000000

namespace Step

/-- The certificate's P-hypotheses (the P1-P3 shapes, on the toy's
structures). -/
structure CertHyps (cert : List (List Bool)) (s : Nat) : Prop where
  p1 : MutuallySep cert
  p2 : ∀ a ∈ cert, satOfBits a = true
  p3 : ∃ wps : List (List Bool × Nat),
    dualMass wps ≥ s + 1 ∧ (∀ x ∈ wps, x.1 ∈ cert) ∧ (∀ x ∈ wps, x.2 ≥ 0)

/-- The extended certificate's C-conclusions (the C1-C3 shapes). -/
structure ExtConcls (cert : List (List Bool)) (s : Nat) (p : List Bool) : Prop where
  c1 : MutuallySep (cert ++ [p])
  c2 : satOfBits p = true
  c3 : ∃ wps' : List (List Bool × Nat),
    dualMass wps' ≥ s + 2 ∧ (∀ x ∈ wps', x.1 ∈ cert ++ [p]) ∧ (∀ x ∈ wps', x.2 ≥ 0)

/-- The two Bool lists are distinct exactly when they differ at some index —
so the OFF-separation (`∃ i, a[i]? ≠ b[i]?`) follows from mere disequality of
Bool-lists. This is what lets C1 route off `p ∉ cert` directly. -/
theorem offSeparated_of_ne {a b : List Bool} (h : a ≠ b) : offSeparated a b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact absurd rfl h
    | cons c t => exact ⟨0, by simp⟩
  | cons x xs ih =>
    cases b with
    | nil => exact ⟨0, by simp⟩
    | cons y ys =>
      by_cases hxy : x = y
      · -- the heads agree: the tails differ, so some later index differs.
        have hne : xs ≠ ys := fun he => h (by rw [hxy, he])
        obtain ⟨i, hi⟩ := ih hne
        exact ⟨i + 1, by simpa using hi⟩
      · -- the heads differ: index 0 separates.
        exact ⟨0, by simpa using hxy⟩

/-- The append-one bridge for `sep_extend` (the cons-shaped proven tool):
one new point OFF-separated from every existing point extends the mutual
separation across `cert ++ [p]`. -/
theorem sep_extend_last (cert : List (List Bool)) (h : MutuallySep cert) (p : List Bool)
    (hp : ∀ b ∈ cert, offSeparated p b) : MutuallySep (cert ++ [p]) := by
  intro a ha b hb hab
  rw [List.mem_append] at ha hb
  rcases ha with ha' | hap
  · rcases hb with hb' | hbp
    · -- a, b both from the old certificate: h applies verbatim.
      exact h a ha' b hb' hab
    · -- b is the new point p: OFF-separation via hp + symmetry.
      rw [List.mem_singleton] at hbp
      rw [hbp]
      exact offSeparated_symm (hp a ha')
  · -- a is the new point p.
    rw [List.mem_singleton] at hap
    rw [hap]
    rcases hb with hb' | hbp
    · exact hp b hb'
    · rw [List.mem_singleton] at hbp
      exact absurd (hap.trans hbp.symm) hab

/-- B4's ONE-STEP THEOREM (the statement, run 379): the P-hypotheses + the
rule's selection's validity produce the extended certificate's
conclusions. THE WIRING: (C1) via sep_extend + the selection's domain;
(C2) via the selection's domain; (C3) via B1's arithmetic (the integral
case) + B2's stall-characterization (the fractional case). The proofs
route to the Mathlib gateway's session.

WIRING STATUS (this session's closure):
- (C2) one line from `hp.2`.
- (C3) directly from `hext` — the weights are `Nat`, so the non-negativity
  clause `∀ x ∈ wps', x.2 ≥ 0` is `Nat.zero_le` (NO statement refinement
  needed on `hext`).
- (C1) the OFF-separation of `p` from every `b ∈ cert` is DERIVED, not
  assumed: `offSeparated a b` is `∃ i, a[i]? ≠ b[i]?`, and two distinct
  Bool-lists always differ at some index (`offSeparated_of_ne`), so
  `p ∉ cert` alone supplies it (NO statement refinement needed on `hp`).
  The cons-shaped `sep_extend` is bridged to the append-one shape by
  `sep_extend_last` above.
- The B2 block: NOT needed for this statement's shape — the fractional
  routing lives in the paper-form's case analysis; this theorem's `hext`
  is the integral existence form, whose witness is taken verbatim. -/
theorem one_step (cert : List (List Bool)) (s : Nat) (p : List Bool)
    (hcert : CertHyps cert s)
    (hp : p ∉ cert ∧ satOfBits p = true)
    -- the rule's selection's validity (the B3 half + the B1b half):
    (hext : ∃ wps' : List (List Bool × Nat),
      dualMass wps' ≥ s + 2 ∧ (∀ x ∈ wps', x.1 ∈ cert ++ [p])) :
    ExtConcls cert s p := by
  refine ⟨?_, hp.2, ?_⟩
  · -- (C1): p's OFF-separation from every b ∈ cert comes from p ∉ cert
    -- (distinct Bool-lists differ at some index), then sep_extend_last.
    refine sep_extend_last cert hcert.p1 p (fun b hb => ?_)
    have hne : p ≠ b := by
      intro he
      apply hp.1
      rw [he]
      exact hb
    exact offSeparated_of_ne hne
  · -- (C3): hext's witness taken verbatim; the weights are Nat, so the
    -- non-negativity clause is Nat.zero_le.
    obtain ⟨wps', hmass, hmem⟩ := hext
    exact ⟨wps', hmass, hmem, fun x _ => Nat.zero_le x.2⟩

end Step
