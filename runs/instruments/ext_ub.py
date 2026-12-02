from pathlib import Path

p = Path('LeanReceipts/LeanReceipts/ScratchS.lean')
s = p.read_text(encoding='utf-8')
s += """
/-- The foldl monotone in the accumulator (the non-negative increments). -/
theorem foldl_acc_mono (f g : List (List Bool × Nat) -> Nat) :
    forall (l : List (List Bool × Nat)) (acc acc2 : Nat),
    acc <= acc2 -> (l.foldl (fun a pr => a + f pr) acc) <= (l.foldl (fun a pr => a + g pr) acc2) := by
  intro l
  induction l with
  | nil => intro acc acc2 _; omega
  | cons pr rest ih =>
    intro acc acc2 hle
    simp only [List.foldl_cons]
    exact ih (acc + f pr) (acc2 + g pr) (by omega)

/-- The pointwise domination lifts to the fold. -/
theorem foldl_le_of_pointwise (f g : List (List Bool × Nat) -> Nat) :
    forall (l : List (List Bool × Nat)) (acc : Nat),
    (forall pr, pr ∈ l -> f pr <= g pr) ->
    (l.foldl (fun a pr => a + f pr) acc) <= (l.foldl (fun a pr => a + g pr) acc) := by
  intro l
  induction l with
  | nil => intro acc _; simp
  | cons pr rest ih =>
    intro acc h
    have hpr := h pr (List.mem_cons_self _ _)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.foldl_cons]
    -- the same-accumulator dominance, then the accumulator shift
    have hcross := foldl_acc_mono f g rest (acc + f pr) (acc + g pr) (by omega)
    exact hcross
"""
p.write_text(s, encoding='utf-8')
print('union-bound pieces appended')
