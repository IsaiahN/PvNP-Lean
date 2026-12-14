import LeanReceipts.ApexPacking
import LeanReceipts.Rung10wAsm

/-!
# Rung10wBind — the s=10 stratum's MASS-ONLY bindings (the s=12 shape)

The s=10 stratum's scan receipt bound into the WCert layer (ApexPacking's mass-only
members — the landed wcert_instance_s12's exact shape):

- `wcert10`: the s=10 WCert (the mass-only member: the 11-point separated set,
  uniform weight 1, total 11 > 10 * 1).
- `wcert_instance_s10`: the instance in wcert_instance_s12's exact shape.

THE HONEST STATUS (the record's residual (i), run 194): the 38-point
receipt certificate EXCEEDS the 2*(10+1) = 22 size bound — the stratum is
a WCert MASS-ONLY member, NOT a PackingCert member — so NO packingcert_s10 /
apex_family_s10 bindings are emitted (the s=12 shape; the size residual is the
apex's own named gap, not this receipt's).

Ground truth (n10_strata10_maps.json, the BOOL-semantics re-verification):
scan_fails = 0 over all 3^10 = 59,049 patterns, max admissible load
1, total 11 > 10 * 1. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s=10 WCERT (the mass-only member, the landed wcert_instance_s12's layer). -/
theorem wcert10 : WCert 10 := by
  refine ⟨10, onPts10, onWts10, offPts10, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts10.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts10.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on10_sat
  · exact off10_unsat
  · intro t htl hoff
    have hrfl : loadG onPts10 onWts10 t = load10 t := rfl
    rw [hrfl]
    exact load10_le_1 t htl hoff
  · have hsum : wtSumG onPts10 onWts10 = 11 := rfl
    rw [hsum]
    omega

/-- THE s=10 INSTANCE (wcert_instance_s12's exact shape). -/
theorem wcert_instance_s10 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = 10 → (∀ t ∈ terms, t.length = 10) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨10, Cert10w, ?_, ?_⟩
  · intro a ha
    have hall : Cert10w.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_10_dnf terms hcount hlen hall
