import LeanReceipts.ApexPacking
import LeanReceipts.Rung11wAsm

/-!
# Rung11wBind — the s=11 stratum's MASS-ONLY bindings (the s=12 shape)

The s=11 stratum's scan receipt bound into the WCert layer (ApexPacking's mass-only
members — the landed wcert_instance_s12's exact shape):

- `wcert11`: the s=11 WCert (the mass-only member: the 12-point separated set,
  uniform weight 1, total 12 > 11 * 1).
- `wcert_instance_s11`: the instance in wcert_instance_s12's exact shape.

THE HONEST STATUS (the record's residual (i), run 194): the 43-point
receipt certificate EXCEEDS the 2*(11+1) = 24 size bound — the stratum is
a WCert MASS-ONLY member, NOT a PackingCert member — so NO packingcert_s11 /
apex_family_s11 bindings are emitted (the s=12 shape; the size residual is the
apex's own named gap, not this receipt's).

Ground truth (n10_strata10_maps.json, the BOOL-semantics re-verification):
scan_fails = 0 over all 3^10 = 59,049 patterns, max admissible load
1, total 12 > 11 * 1. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s=11 WCERT (the mass-only member, the landed wcert_instance_s12's layer). -/
theorem wcert11 : WCert 11 := by
  refine ⟨10, onPts11, onWts11, offPts11, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts11.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts11.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on11_sat
  · exact off11_unsat
  · intro t htl hoff
    have hrfl : loadG onPts11 onWts11 t = load11 t := rfl
    rw [hrfl]
    exact load11_le_1 t htl hoff
  · have hsum : wtSumG onPts11 onWts11 = 12 := rfl
    rw [hsum]
    omega

/-- THE s=11 INSTANCE (wcert_instance_s12's exact shape). -/
theorem wcert_instance_s11 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = 11 → (∀ t ∈ terms, t.length = 10) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨10, Cert11w, ?_, ?_⟩
  · intro a ha
    have hall : Cert11w.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_11_dnf terms hcount hlen hall
