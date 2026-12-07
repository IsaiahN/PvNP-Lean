import LeanReceipts.ApexInstances
import LeanReceipts.Rung2Assembly

/-!
# ApexInstances2 — the ledger binding: the first per-s scan receipt enters ApexRemaining

The s=2 stratum's scan receipt (Rung2Assembly.no_correct_2_dnf, the first of the
per-s family) bound into the apex reduction's ledger (ApexInstances.ApexRemaining):

- `wcert2`: the s=2 WCert (the mass-only member).
- `wcert_instance_s2`: the instance in wcert_instance_s12's exact shape.
- `packingcert_s2`: THE FIRST PACKINGCERT MEMBER — the 5-point certificate meets the
  2*(2+1) = 6 size bound, so the s=2 stratum closes on the PackingCert side
  (the Stratum-I-form side of the strata-union).
- `apex_family_s2`: TrackInvB 2 ∨ PackingCert 2 — ApexRemaining holds at s=2.

The remaining strata (the decide-cost map, gen_scan_s2_map.py): s=3, 4, 5 at n=8
(the same 4-chunk shape, leaf weight 0.10-0.16x the s=12 chunk); s=6..11 at n=10
(the 59,049-pattern scans, 29 chunks of 2048 each, ~8 files each); s=13+ is the
strata recursions' open content. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-- THE s=2 WCERT (the mass-only member, the landed s=12 datum's s=2 mirror). -/
theorem wcert2 : WCert 2 := by
  refine ⟨8, onPts2, onWts2, offPts2, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts2.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts2.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on2_sat
  · exact off2_unsat
  · intro t htl hoff
    have hrfl : loadG onPts2 onWts2 t = load2 t := rfl
    rw [hrfl]
    exact load2_le_1 t htl hoff
  · have hsum : wtSumG onPts2 onWts2 = 3 := rfl
    rw [hsum]
    omega

/-- THE s=2 INSTANCE (wcert_instance_s12's exact shape). -/
theorem wcert_instance_s2 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = 2 → (∀ t ∈ terms, t.length = 8) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨8, A5w, ?_, ?_⟩
  · intro a ha
    have hall : A5w.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_2_dnf terms hcount hlen hall

/-- THE FIRST PACKINGCERT MEMBER: the s=2 stratum closes on the PackingCert side —
the 5-point certificate is within the 2*(2+1) = 6 size bound, the per-term load
bound comes from the scan, and the strict mass bound 2 * 1 < 3 holds. -/
theorem packingcert_s2 : PackingCert 2 := by
  refine ⟨8, onPts2, onWts2, offPts2, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts2.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts2.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on2_sat
  · exact off2_unsat
  · have hl3 : onPts2.length = 3 := rfl
    have hl2 : offPts2.length = 2 := rfl
    rw [List.length_append, hl3, hl2]
    omega
  · intro t htl hoff
    have hrfl : loadG onPts2 onWts2 t = load2 t := rfl
    rw [hrfl]
    exact load2_le_1 t htl hoff
  · have hsum : wtSumG onPts2 onWts2 = 3 := rfl
    rw [hsum]
    omega

/-- THE APEX FAMILY AT s=2: ApexRemaining's per-s disjunction holds at the first
stratum (the PackingCert side). -/
theorem apex_family_s2 : TrackInvB 2 ∨ PackingCert 2 := Or.inr packingcert_s2

/-- The s=2 UniformLadder instance (packing_instance 2, the landed kit): a NEW
stratum closure for the ledger — n = 8, 5 points <= 6, every 2-term DNF killed. -/
theorem uniformladder_instance_s2 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * (2 + 1) ∧
      (∀ terms : List (List Lit), terms.length = 2 →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) :=
  packing_instance 2 packingcert_s2
