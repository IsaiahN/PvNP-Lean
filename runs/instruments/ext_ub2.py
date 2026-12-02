from pathlib import Path

p = Path('LeanReceipts/LeanReceipts/ScratchS.lean')
s = p.read_text(encoding='utf-8')
s += """
/-- The fold-add: the foldl over the pointwise sum is the sum of the folds (from 0). -/
theorem foldl_add (f g : List (List Bool × Nat) -> Nat) :
    forall (l : List (List Bool × Nat)),
    (l.foldl (fun a pr => a + (f pr + g pr)) 0)
      = (l.foldl (fun a pr => a + f pr) 0) + (l.foldl (fun a pr => a + g pr) 0) := by
  intro l
  induction l with
  | nil => simp
  | cons pr rest ih =>
    simp only [List.foldl_cons]
    simp [ih]

/-- The pointwise OR-split: a point covered by (t :: rest)'s disjunction contributes at most
its weight to t's load plus its weight to the rest's covered load. -/
theorem or_split (t : List Lit) (rest : List (List Lit)) (pr : List Bool × Nat) :
    (if (termSat t pr.1 || rest.any (fun x => termSat x pr.1)) then pr.2 else 0)
      <= (if termSat t pr.1 then pr.2 else 0)
       + (if rest.any (fun x => termSat x pr.1) then pr.2 else 0) := by
  by_cases h1 : termSat t pr.1
  · by_cases h2 : rest.any (fun x => termSat x pr.1)
    · simp [h1, h2]
    · simp [h1, h2]
  · by_cases h2 : rest.any (fun x => termSat x pr.1)
    · simp [h1, h2]
    · simp [h1, h2]

/-- The covered weight of (t :: rest) is at most load12 t plus the covered weight of rest.
The fold-pointwise argument: the OR-split at each point, lifted through the fold. -/
theorem covered_split (t : List Lit) (rest : List (List Lit)) :
    coveredW12 (t :: rest) <= load12 t + coveredW12 rest := by
  unfold coveredW12 load12
  have hpoint : forall (pr : List Bool × Nat),
      (if (termSat t pr.1 || rest.any (fun x => termSat x pr.1)) then pr.2 else 0)
        <= (if termSat t pr.1 then pr.2 else 0)
         + (if rest.any (fun x => termSat x pr.1) then pr.2 else 0) := by
    intro pr
    by_cases h1 : termSat t pr.1
    · by_cases h2 : rest.any (fun x => termSat x pr.1)
      · simp [h1, h2]
      · simp [h1, h2]
    · by_cases h2 : rest.any (fun x => termSat x pr.1)
      · simp [h1, h2]
      · simp [h1, h2]
  have hfold := foldl_le_of_pointwise
    (fun pr => (if (termSat t pr.1 || rest.any (fun x => termSat x pr.1)) then pr.2 else 0))
    (fun pr => ((if termSat t pr.1 then pr.2 else 0) + (if rest.any (fun x => termSat x pr.1) then pr.2 else 0)))
    (wpts12.zip wts12) 0 (fun pr hpr => hpoint pr)
  have hadd := foldl_add (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun x => termSat x pr.1) then pr.2 else 0)) (wpts12.zip wts12)
  simp only [List.any_cons] at hfold
  linarith [hfold, hadd]

/-- THE UNION-BOUND by the terms-induction: the covered weight of any term list is at most
the sum of the per-term loads. -/
theorem covered_le_sum (terms : List (List Lit)) :
    coveredW12 terms <= (terms.map load12).sum := by
  induction terms with
  | nil => simp [coveredW12]
  | cons t rest ih =>
    have hsplit := covered_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega
"""
p.write_text(s, encoding='utf-8')
print('union-bound pieces appended')
