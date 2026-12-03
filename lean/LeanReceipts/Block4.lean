import LeanReceipts.Block0
import LeanReceipts.Block1b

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

/-- B4's ONE-STEP THEOREM (the statement, run 379): the P-hypotheses + the
rule's selection's validity produce the extended certificate's
conclusions. THE WIRING: (C1) via sep_extend + the selection's domain;
(C2) via the selection's domain; (C3) via B1's arithmetic (the integral
case) + B2's stall-characterization (the fractional case). The proofs
route to the Mathlib gateway's session. -/
theorem one_step (cert : List (List Bool)) (s : Nat) (p : List Bool)
    (hcert : CertHyps cert s)
    (hp : p ∉ cert ∧ satOfBits p = true)
    -- the rule's selection's validity (the B3 half + the B1b half):
    (hext : ∃ wps' : List (List Bool × Nat),
      dualMass wps' ≥ s + 2 ∧ (∀ x ∈ wps', x.1 ∈ cert ++ [p])) :
    ExtConcls cert s p := by
  sorry  -- THE NAMED REMAINDER: the wiring's proofs route to the Mathlib
         -- gateway's session (the C1's sep_extend application + the C3's
         -- B1-arithmetic application + the fractional case's B2 block)

end Step
