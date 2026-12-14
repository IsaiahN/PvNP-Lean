import LeanReceipts.ApexPacking
import LeanReceipts.Rung6wAsm

/-!
# Rung6wBind — the s=6 stratum's MASS-ONLY bindings (the s=12 shape)

The s=6 stratum's scan receipt bound into the WCert layer (ApexPacking's mass-only
members — the landed wcert_instance_s12's exact shape):

- `wcert6`: the s=6 WCert (the mass-only member: the 7-point separated set,
  uniform weight 1, total 7 > 6 * 1).
- `wcert_instance_s6`: the instance in wcert_instance_s12's exact shape.

THE HONEST STATUS (the record's residual (i), run 194): the 20-point
receipt certificate EXCEEDS the 2*(6+1) = 14 size bound — the stratum is
a WCert MASS-ONLY member, NOT a PackingCert member — so NO packingcert_s6 /
apex_family_s6 bindings are emitted (the s=12 shape; the size residual is the
apex's own named gap, not this receipt's).

Ground truth (n10_strata10_maps.json, the BOOL-semantics re-verification):
scan_fails = 0 over all 3^10 = 59,049 patterns, max admissible load
1, total 7 > 6 * 1. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s=6 WCERT (the mass-only member, the landed wcert_instance_s12's layer). -/
theorem wcert6 : WCert 6 := by
  refine ⟨10, onPts6, onWts6, offPts6, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts6.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts6.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on6_sat
  · exact off6_unsat
  · intro t htl hoff
    have hrfl : loadG onPts6 onWts6 t = load6 t := rfl
    rw [hrfl]
    exact load6_le_1 t htl hoff
  · have hsum : wtSumG onPts6 onWts6 = 7 := rfl
    rw [hsum]
    omega

/-- THE s=6 INSTANCE (wcert_instance_s12's exact shape). -/
theorem wcert_instance_s6 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = 6 → (∀ t ∈ terms, t.length = 10) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨10, Cert6w, ?_, ?_⟩
  · intro a ha
    have hall : Cert6w.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_6_dnf terms hcount hlen hall
