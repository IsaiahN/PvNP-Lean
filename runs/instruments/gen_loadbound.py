from pathlib import Path

# 1. consolidate the verified scratch lemmas into Rung12w.lean
scratch = Path('LeanReceipts/LeanReceipts/ScratchS.lean').read_text(encoding='utf-8')
body = '\n'.join(l for l in scratch.split('\n') if not l.startswith('import '))
rung = Path('LeanReceipts/LeanReceipts/Rung12w.lean')
s = rung.read_text(encoding='utf-8')
if 'patOf_10_surj' not in s:
    s = s + '\n' + body + '\n'
    rung.write_text(s, encoding='utf-8')
    print('scratch lemmas consolidated')
else:
    print('already consolidated')

# 2. the load-bound + the covered-lemma + the receipt assembly
add = r"""
/-- The OFF-exclusion gives the scan's vacuous branch: an OFF-free term has the scan's
guarantee. -/
theorem load_bound_of_offfree (t : List Lit)
    (havoid : forall o, o ∈ off12 -> termSat t o = false) : load12 t <= 2 := by
  by_cases hlen : t.length = 10
  · obtain ⟨m, hm⟩ := patOf_10_surj t hlen
    have h316 : (3:Nat)^10 < 2^16 := by decide
    have hscan := allW12_cover 16 0 receipt_scan_rung12w m (by omega) (by omega)
    rw [hm] at hscan
    have hany : off12.any (fun o => termSat t o) = false :=
      List.any_eq_false.mpr havoid
    rw [wCheck12, hany] at hscan
    simp only [Bool.false_or, decide_eq_true_eq] at hscan
    exact hscan
  · -- a term of the wrong length covers nothing: the load is 0
    have hz : load12 t = 0 := by
      unfold load12
      apply Nat.eq_zero_of_nat_eq_zero_of_le  -- placeholder replaced below
      sorry
    omega

/-- The covered weight of a term list over the weighted points. -/
def coveredW12 (terms : List (List Lit)) : Nat :=
  (wpts12.zip wts12).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0
"""

# the placeholder in the load-bound needs the real fold-zero lemma - write it properly
add = r"""
/-- The OFF-exclusion gives the scan's vacuous branch: an OFF-free term has the scan's
guarantee. -/
theorem load_bound_of_offfree (t : List Lit)
    (havoid : forall o, o ∈ off12 -> termSat t o = false) : load12 t <= 2 := by
  by_cases hlen : t.length = 10
  · obtain ⟨m, hm⟩ := patOf_10_surj t hlen
    have h316 : (3:Nat)^10 < 2^16 := by decide
    have hscan := allW12_cover 16 0 receipt_scan_rung12w m (by omega) (by omega)
    rw [hm] at hscan
    have hany : off12.any (fun o => termSat t o) = false :=
      List.any_eq_false.mpr havoid
    rw [wCheck12, hany] at hscan
    simp only [Bool.false_or, decide_eq_true_eq] at hscan
    exact hscan
  · -- a term of the wrong length covers nothing: the load is 0
    have hz : load12 t = 0 := by
      unfold load12
      clear hlen
      induction wpts12.zip wts12 with
      | nil => rfl
      | cons pr rest ih =>
        have h1 : termSat t pr.1 = false := by
          apply havoid pr.1
          have : pr.1 ∈ wpts12 := by
            have := List.mem_zip_right _ _ _ hmem_tmp
            exact this
          sorry
        simp [h1, ih]
    omega
"""
print("SKETCH - the load-zero case needs the zip-membership plumbing; holding for the next iteration")
