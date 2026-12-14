import LeanReceipts.ApexPacking
import LeanReceipts.Rung9wAsm

/-!
# Rung9wBind — the s=9 stratum's MASS-ONLY bindings (the s=12 shape)

The s=9 stratum's scan receipt bound into the WCert layer (ApexPacking's mass-only
members — the landed wcert_instance_s12's exact shape):

- `wcert9`: the s=9 WCert (the mass-only member: the 10-point separated set,
  uniform weight 1, total 10 > 9 * 1).
- `wcert_instance_s9`: the instance in wcert_instance_s12's exact shape.

THE HONEST STATUS (the record's residual (i), run 194): the 34-point
receipt certificate EXCEEDS the 2*(9+1) = 20 size bound — the stratum is
a WCert MASS-ONLY member, NOT a PackingCert member — so NO packingcert_s9 /
apex_family_s9 bindings are emitted (the s=12 shape; the size residual is the
apex's own named gap, not this receipt's).

Ground truth (n10_strata10_maps.json, the BOOL-semantics re-verification):
scan_fails = 0 over all 3^10 = 59,049 patterns, max admissible load
1, total 10 > 9 * 1. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s=9 WCERT (the mass-only member, the landed wcert_instance_s12's layer). -/
theorem wcert9 : WCert 9 := by
  refine ⟨10, onPts9, onWts9, offPts9, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts9.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts9.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on9_sat
  · exact off9_unsat
  · intro t htl hoff
    have hrfl : loadG onPts9 onWts9 t = load9 t := rfl
    rw [hrfl]
    exact load9_le_1 t htl hoff
  · have hsum : wtSumG onPts9 onWts9 = 10 := rfl
    rw [hsum]
    omega

/-- THE s=9 INSTANCE (wcert_instance_s12's exact shape). -/
theorem wcert_instance_s9 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = 9 → (∀ t ∈ terms, t.length = 10) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨10, Cert9w, ?_, ?_⟩
  · intro a ha
    have hall : Cert9w.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_9_dnf terms hcount hlen hall
