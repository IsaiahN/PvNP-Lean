import LeanReceipts.ApexInstances2
import LeanReceipts.Rung4Assembly

/-!
# ApexInstances4 — the ledger binding: the s=4 scan receipt enters ApexRemaining

The s=4 stratum's scan receipt (Rung4Assembly.no_correct_4_dnf — the family's
second per-s member) bound into the apex reduction's ledger:

- `wcert4`: the s=4 WCert (the mass-only member).
- `wcert_instance_s4`: the instance in wcert_instance_s12's exact shape.
- `packingcert_s4`: the 10-point certificate meets the 2*(4+1) = 10
  size bound, so the s=4 stratum closes on the PackingCert side.
- `apex_family_s4`: TrackInvB 4 ∨ PackingCert 4 — ApexRemaining holds at s=4.

Ground truth (gen_scan_stratum_map.py 4): scan_fails = 0 over all 6,561 patterns,
max admissible load 1, total 5 > 4 * 1. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE s=4 WCERT (the mass-only member, the landed s=2 receipt's mirror). -/
theorem wcert4 : WCert 4 := by
  refine ⟨8, onPts4, onWts4, offPts4, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts4.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts4.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on4_sat
  · exact off4_unsat
  · intro t htl hoff
    have hrfl : loadG onPts4 onWts4 t = load4 t := rfl
    rw [hrfl]
    exact load4_le_1 t htl hoff
  · have hsum : wtSumG onPts4 onWts4 = 5 := rfl
    rw [hsum]
    omega

/-- THE s=4 INSTANCE (wcert_instance_s12's exact shape). -/
theorem wcert_instance_s4 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = 4 → (∀ t ∈ terms, t.length = 8) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨8, A7w, ?_, ?_⟩
  · intro a ha
    have hall : A7w.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_4_dnf terms hcount hlen hall

/-- THE PACKINGCERT MEMBER AT s=4: the 10-point certificate is within the
2*(4+1) = 10 size bound, the per-term load bound comes from the scan, and
the strict mass bound 4 * 1 < 5 holds. -/
theorem packingcert_s4 : PackingCert 4 := by
  refine ⟨8, onPts4, onWts4, offPts4, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts4.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts4.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on4_sat
  · exact off4_unsat
  · have hlon : onPts4.length = 5 := rfl
    have hloff : offPts4.length = 5 := rfl
    omega
  · intro t htl hoff
    have hrfl : loadG onPts4 onWts4 t = load4 t := rfl
    rw [hrfl]
    exact load4_le_1 t htl hoff
  · have hsum : wtSumG onPts4 onWts4 = 5 := rfl
    rw [hsum]
    omega

/-- THE APEX FAMILY AT s=4: ApexRemaining's per-s disjunction holds at the s=4
stratum (the PackingCert side). -/
theorem apex_family_s4 : TrackInvB 4 ∨ PackingCert 4 := Or.inr packingcert_s4

/-- The s=4 UniformLadder instance (packing_instance 4, the landed kit): the
family's second full stratum closure — n = 8, 10 points ≤ 10, every
4-term DNF killed. -/
theorem uniformladder_instance_s4 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * (4 + 1) ∧
      (∀ terms : List (List Lit), terms.length = 4 →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) :=
  packing_instance 4 packingcert_s4
