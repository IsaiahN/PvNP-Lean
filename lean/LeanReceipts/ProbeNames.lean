#check @List.filter_filter

example (p : Nat → Bool) (a : Nat) (as : List Nat) :
    (a :: as).filter p = if p a = true then a :: as.filter p else as.filter p := rfl
