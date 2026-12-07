import LeanReceipts.ApexInstances2
import LeanReceipts.Rung5Assembly

/-!
# ApexInstances5 — the ledger binding: the s=5 scan receipt enters ApexRemaining

The s=5 stratum's scan receipt (Rung5Assembly.no_correct_5_dnf — the family's
second per-s member) bound into the apex reduction's ledger:

- `wcert5`: the s=5 WCert (the mass-only member).
- `wcert_instance_s5`: the instance in wcert_instance_s12's exact shape.
- `packingcert_s5`: the 10-point certificate meets the 2*(5+1) = 12
  size bound, so the s=5 stratum closes on the PackingCert side.
- `apex_family_s5`: TrackInvB 5 ∨ PackingCert 5 — ApexRemaining holds at s=5.

Ground truth (gen_scan_stratum_map.py 5): scan_fails = 0 over all 6,561 patterns,
max admissible load 1, total 6 > 5 * 1. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE s=5 WCERT (the mass-only member, the landed s=2 receipt's mirror). -/
theorem wcert5 : WCert 5 := by
  refine ⟨8, onPts5, onWts5, offPts5, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts5.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts5.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on5_sat
  · exact off5_unsat
  · intro t htl hoff
    have hrfl : loadG onPts5 onWts5 t = load5 t := rfl
    rw [hrfl]
    exact load5_le_1 t htl hoff
  · have hsum : wtSumG onPts5 onWts5 = 6 := rfl
    rw [hsum]
    omega

/-- THE s=5 INSTANCE (wcert_instance_s12's exact shape). -/
theorem wcert_instance_s5 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = 5 → (∀ t ∈ terms, t.length = 8) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨8, Cert5w, ?_, ?_⟩
  · intro a ha
    have hall : Cert5w.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_5_dnf terms hcount hlen hall

/-- THE PACKINGCERT MEMBER AT s=5: the 10-point certificate is within the
2*(5+1) = 12 size bound, the per-term load bound comes from the scan, and
the strict mass bound 5 * 1 < 6 holds. -/
theorem packingcert_s5 : PackingCert 5 := by
  refine ⟨8, onPts5, onWts5, offPts5, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts5.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts5.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on5_sat
  · exact off5_unsat
  · have hlon : onPts5.length = 6 := rfl
    have hloff : offPts5.length = 4 := rfl
    omega
  · intro t htl hoff
    have hrfl : loadG onPts5 onWts5 t = load5 t := rfl
    rw [hrfl]
    exact load5_le_1 t htl hoff
  · have hsum : wtSumG onPts5 onWts5 = 6 := rfl
    rw [hsum]
    omega

/-- THE APEX FAMILY AT s=5: ApexRemaining's per-s disjunction holds at the s=5
stratum (the PackingCert side). -/
theorem apex_family_s5 : TrackInvB 5 ∨ PackingCert 5 := Or.inr packingcert_s5

/-- The s=5 UniformLadder instance (packing_instance 5, the landed kit): the
family's second full stratum closure — n = 8, 10 points ≤ 12, every
5-term DNF killed. -/
theorem uniformladder_instance_s5 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * (5 + 1) ∧
      (∀ terms : List (List Lit), terms.length = 5 →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) :=
  packing_instance 5 packingcert_s5
