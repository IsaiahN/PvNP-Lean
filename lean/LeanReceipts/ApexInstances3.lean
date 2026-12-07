import LeanReceipts.ApexInstances2
import LeanReceipts.Rung3Assembly

/-!
# ApexInstances3 — the ledger binding: the s=3 scan receipt enters ApexRemaining

The s=3 stratum's scan receipt (Rung3Assembly.no_correct_3_dnf — the family's
second per-s member) bound into the apex reduction's ledger:

- `wcert3`: the s=3 WCert (the mass-only member).
- `wcert_instance_s3`: the instance in wcert_instance_s12's exact shape.
- `packingcert_s3`: the 6-point certificate meets the 2*(3+1) = 8
  size bound, so the s=3 stratum closes on the PackingCert side.
- `apex_family_s3`: TrackInvB 3 ∨ PackingCert 3 — ApexRemaining holds at s=3.

Ground truth (gen_scan_stratum_map.py 3): scan_fails = 0 over all 6,561 patterns,
max admissible load 1, total 4 > 3 * 1. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE s=3 WCERT (the mass-only member, the landed s=2 receipt's mirror). -/
theorem wcert3 : WCert 3 := by
  refine ⟨8, onPts3, onWts3, offPts3, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts3.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts3.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on3_sat
  · exact off3_unsat
  · intro t htl hoff
    have hrfl : loadG onPts3 onWts3 t = load3 t := rfl
    rw [hrfl]
    exact load3_le_1 t htl hoff
  · have hsum : wtSumG onPts3 onWts3 = 4 := rfl
    rw [hsum]
    omega

/-- THE s=3 INSTANCE (wcert_instance_s12's exact shape). -/
theorem wcert_instance_s3 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = 3 → (∀ t ∈ terms, t.length = 8) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨8, A6w, ?_, ?_⟩
  · intro a ha
    have hall : A6w.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_3_dnf terms hcount hlen hall

/-- THE PACKINGCERT MEMBER AT s=3: the 6-point certificate is within the
2*(3+1) = 8 size bound, the per-term load bound comes from the scan, and
the strict mass bound 3 * 1 < 4 holds. -/
theorem packingcert_s3 : PackingCert 3 := by
  refine ⟨8, onPts3, onWts3, offPts3, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts3.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts3.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on3_sat
  · exact off3_unsat
  · have hlon : onPts3.length = 4 := rfl
    have hloff : offPts3.length = 2 := rfl
    omega
  · intro t htl hoff
    have hrfl : loadG onPts3 onWts3 t = load3 t := rfl
    rw [hrfl]
    exact load3_le_1 t htl hoff
  · have hsum : wtSumG onPts3 onWts3 = 4 := rfl
    rw [hsum]
    omega

/-- THE APEX FAMILY AT s=3: ApexRemaining's per-s disjunction holds at the s=3
stratum (the PackingCert side). -/
theorem apex_family_s3 : TrackInvB 3 ∨ PackingCert 3 := Or.inr packingcert_s3

/-- The s=3 UniformLadder instance (packing_instance 3, the landed kit): the
family's second full stratum closure — n = 8, 6 points ≤ 8, every
3-term DNF killed. -/
theorem uniformladder_instance_s3 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * (3 + 1) ∧
      (∀ terms : List (List Lit), terms.length = 3 →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) :=
  packing_instance 3 packingcert_s3
