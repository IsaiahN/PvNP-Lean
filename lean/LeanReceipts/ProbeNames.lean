#check @List.filter_cons
#check @List.filter_cons_of_pos
#check @List.filter_cons_of_neg
#check @List.filter_eq_nil_iff
#check @List.length_eq_zero
#check @List.mem_cons_self
#check @Nat.lt_succ_iff_lt_or_eq
#check @List.length_cons
#check @List.any_eq_false
#check @List.any_eq_true
example (p : Nat → Bool) (a : Nat) (as : List Nat) :
    (a :: as).filter p = if p a then a :: as.filter p else as.filter p := by
  simp [List.filter_cons]
