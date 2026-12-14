import LeanReceipts.ApexPacking
import LeanReceipts.Rung7wAsm

/-!
# Rung7wBind — the s=7 stratum's MASS-ONLY bindings (the s=12 shape)

The s=7 stratum's scan receipt bound into the WCert layer (ApexPacking's mass-only
members — the landed wcert_instance_s12's exact shape):

- `wcert7`: the s=7 WCert (the mass-only member: the 8-point separated set,
  uniform weight 1, total 8 > 7 * 1).
- `wcert_instance_s7`: the instance in wcert_instance_s12's exact shape.

THE HONEST STATUS (the record's residual (i), run 194): the 23-point
receipt certificate EXCEEDS the 2*(7+1) = 16 size bound — the stratum is
a WCert MASS-ONLY member, NOT a PackingCert member — so NO packingcert_s7 /
apex_family_s7 bindings are emitted (the s=12 shape; the size residual is the
apex's own named gap, not this receipt's).

Ground truth (n10_strata10_maps.json, the BOOL-semantics re-verification):
scan_fails = 0 over all 3^10 = 59,049 patterns, max admissible load
1, total 8 > 7 * 1. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE s=7 WCERT (the mass-only member, the landed wcert_instance_s12's layer). -/
theorem wcert7 : WCert 7 := by
  refine ⟨10, onPts7, onWts7, offPts7, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hall : onPts7.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall p hp
    simpa using h
  · intro o ho
    have hall : offPts7.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall o ho
    simpa using h
  · exact on7_sat
  · exact off7_unsat
  · intro t htl hoff
    have hrfl : loadG onPts7 onWts7 t = load7 t := rfl
    rw [hrfl]
    exact load7_le_1 t htl hoff
  · have hsum : wtSumG onPts7 onWts7 = 8 := rfl
    rw [hsum]
    omega

/-- THE s=7 INSTANCE (wcert_instance_s12's exact shape). -/
theorem wcert_instance_s7 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = 7 → (∀ t ∈ terms, t.length = 10) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨10, Cert7w, ?_, ?_⟩
  · intro a ha
    have hall : Cert7w.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_7_dnf terms hcount hlen hall
