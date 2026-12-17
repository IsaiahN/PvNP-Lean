import Mathlib.Tactic

/-!
# VerifierSeatToy — the non-producing verifier seat, at finite grade

ROOM BA (the user's "build the verifier-seat receipt"). Room AZ (Run 1573) extracted
the Atserias-Muller distinguisher/fingerprint as an ISOMER for the bridge-side
NON-PRODUCING-VERIFIER slot. Under the corrected standard (a facsimile that passes
the kernel is a landing, grade stamped), this file instantiates that shape at finite
grade:

  - a CANDIDATE space (bit strings of length 8);
  - a FINGERPRINT / distinguisher map compressing to length 4 (image 2^4 = 16 <
    2^8 = 256, so the map is many-to-one);
  - a VERIFIER that CHECKS a claimed (candidate, fingerprint) pair by equality and
    has NO operation that AUTHORS a candidate from a fingerprint.

The "non-producing" content is made concrete by kernel facts:
  1. verifier_accepts     - a consistent pair is accepted (soundness);
  2. verifier_rejects     - an inconsistent pair is rejected;
  3. fingerprint_collision - two distinct candidates share a fingerprint, so the
     fingerprint does NOT determine the candidate: checking cannot author it;
  4. far_apart_differ     - maximally far candidates (complements) have different
     fingerprints (the distinguisher property retained).

GRADE: TOY / finite model, stamped. NOT the general-grade audit atom, NOT slot (ii),
NOT a P vs NP / P != NP claim, NOT a circuit lower bound. The kernel is the arbiter.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.defProp false

namespace VerifierSeatToy

/-! ### 0. The finite spaces -/

/-- A candidate: a bit string of length 8. -/
abbrev Cand := Fin 8 → Bool

/-- A fingerprint: a bit string of length 4 (the compressed image). -/
abbrev Fp := Fin 4 → Bool

/-! ### 1. The distinguisher (fingerprint) -/

/-- The fingerprint keeps the first 4 positions (one retained coordinate per output
    row): a sparse 0/1 distinguisher compressing 256 candidates into 16 prints. -/
@[reducible] def fingerprint (x : Cand) : Fp :=
  fun i => x (Fin.castLE (by omega) i)

/-! ### 2. The non-producing verifier -/

/-- The verifier CHECKS a claimed pair by equality. Its only move is comparison;
    there is no constructor mapping a fingerprint back to a candidate. -/
@[reducible] def verify (x : Cand) (fp : Fp) : Bool :=
  decide (fingerprint x = fp)

/-- Soundness: a consistent pair is accepted. -/
theorem verifier_accepts : ∀ x : Cand, verify x (fingerprint x) = true := by
  intro x
  simp [verify]

/-- An inconsistent pair is rejected. -/
theorem verifier_rejects : ∀ x y : Cand, fingerprint x ≠ fingerprint y → verify x (fingerprint y) = false := by
  intro x y h
  simp [verify, h]

/-! ### 3. NON-PRODUCING + DISTINGUISHER (structural, no enumeration) -/

/-- NON-PRODUCING: two distinct candidates share a fingerprint. Take x = all-false
    and y = all-false except position 4 (an unretained position, since the
    fingerprint keeps only positions 0..3). They differ at position 4 but their
    fingerprints agree - so the fingerprint does not determine the candidate and
    checking cannot recover/author it. -/
theorem fingerprint_collision : ∃ x y : Cand, x ≠ y ∧ fingerprint x = fingerprint y := by
  let x : Cand := fun _ => false
  let y : Cand := fun i => if i = (4 : Fin 8) then true else false
  refine ⟨x, y, ?_, ?_⟩
  · intro hxy
    have h4 := congrFun hxy (4 : Fin 8)
    simp [x, y] at h4
  · funext i
    dsimp [fingerprint, x, y]
    have hj : (Fin.castLE (by omega : 4 ≤ 8) i : Fin 8) ≠ (4 : Fin 8) := by
      intro h
      have hv : i.val = 4 := by simpa using congrArg Fin.val h
      omega
    simp [hj]

/-- DISTINGUISHER PROPERTY: maximally far candidates (pointwise complements on all
    8 bits) have different fingerprints - the retained coordinate 0 separates them. -/
theorem far_apart_differ : ∀ x y : Cand, (∀ i : Fin 8, y i = !x i) → fingerprint x ≠ fingerprint y := by
  intro x y hcomp hfp
  have h0 := congrFun hfp (0 : Fin 4)
  have hy0 := hcomp (0 : Fin 8)
  simp [fingerprint, hy0] at h0

/-! ### 4. CAPSTONE - the verifier-seat receipt, grade stamped -/

theorem verifierSeatReceipt :
    (∀ x : Cand, verify x (fingerprint x) = true) ∧
    (∃ x y : Cand, x ≠ y ∧ fingerprint x = fingerprint y) ∧
    (∀ x y : Cand, (∀ i : Fin 8, y i = !x i) → fingerprint x ≠ fingerprint y) := by
  exact ⟨verifier_accepts, fingerprint_collision, far_apart_differ⟩

/-! ### THE AXIOM AUDIT -/

#print axioms VerifierSeatToy.verifier_accepts
#print axioms VerifierSeatToy.verifier_rejects
#print axioms VerifierSeatToy.fingerprint_collision
#print axioms VerifierSeatToy.far_apart_differ
#print axioms VerifierSeatToy.verifierSeatReceipt

#check VerifierSeatToy.verifierSeatReceipt

end VerifierSeatToy
