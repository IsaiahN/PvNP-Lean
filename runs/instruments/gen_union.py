from pathlib import Path

rung = Path('LeanReceipts/LeanReceipts/Rung12w.lean')
s = rung.read_text(encoding='utf-8')
if 'covered_le_sum' in s:
    print('already extended')
else:
    s += r"""
/-- The fold-pointwise-monotone lemma: if each point's covered contribution is at most the
sum of its per-term contributions, then the covered fold is at most the summed loads. -/
theorem covered_le_sum_aux (terms : List (List Lit)) :
    forall (pairs : List (List Bool × Nat)) (acc : Nat),
    (pairs.foldl (fun acc pr => acc + (if terms.any (fun t => termSat t pr.1) then pr.2 else 0)) acc)
      <= (pairs.foldl (fun acc pr => acc + (pairs.map (fun t => if termSat t pr.1 then pr.2 else 0)).sum) acc) := by
  intro pairs
  induction pairs with
  | nil => intro acc; rfl
  | cons pr rest ih =>
    intro acc
    -- the pointwise split at pr: the covered contribution vs the summed per-term contributions
    have hpoint : (if terms.any (fun t => termSat t pr.1) then pr.2 else 0)
        <= (pairs.map (fun t => if termSat t pr.1 then pr.2 else 0)).sum := by
      cases hany : terms.any (fun t => termSat t pr.1) with
      | false =>
        simp only [hany, Bool.false_eq_true, if_false] at *
        have : (pairs.map (fun t => if termSat t pr.1 then pr.2 else 0)).sum = 0 := by
          induction pairs with
          | nil => rfl
          | cons t rest ihs =>
            simp only [List.map_cons, List.sum_cons]
            rw [hany] at *  -- hmm - hany is about terms, not pairs
            sorry
        omega
      | true =>
        -- some term covers pr: its contribution is pr.2, so the sum is at least pr.2
        sorry
    sorry

/-- The union-bound: the covered weight is at most the sum of the per-term loads. -/
theorem covered_le_sum (terms : List (List Lit)) :
    coveredW12 terms <= (terms.map load12).sum := by
  sorry
"""
    rung.write_text(s, encoding='utf-8')
    print('extension written (with the sorry-sketches - the completion is the next iteration)')
