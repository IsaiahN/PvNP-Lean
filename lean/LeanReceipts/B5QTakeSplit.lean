import LeanReceipts.B5QDataDefsAll

-- B5QTakeSplit: the take-composition lemma (the head/tail split for
-- take-form threads). Fresh module - no invalidation cascade into the
-- landed oleans.
namespace B5Q

/-- THE TAKE-SPLIT: taking (m + n) after dropping nothing equals taking m
then taking n of the remainder. -/
theorem take_drop_take {α : Type} (l : List α) (m n : Nat) :
    l.take (m + n) = l.take m ++ (l.drop m).take n := by
  induction m generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      have h1 : (x :: xs).take (k + 1 + n) = x :: xs.take (k + n) := by
        have hsucc : k + 1 + n = k + n + 1 := by omega
        rw [hsucc]
        rfl
      have h2 : (x :: xs).take (k + 1) = x :: xs.take k := rfl
      have h3 : (x :: xs).drop (k + 1) = xs.drop k := rfl
      rw [h1, h2, h3, ih xs, List.cons_append]

/-- THE TAKE-THREAD STEP (the self-contained segment composition):
from the chunk at a and the rest of the segment's take, the whole
segment's take. -/
theorem take_thread_step {α : Type} (P : α → Bool) (l : List α) (a c d : Nat)
    (h1 : ((l.drop a).take c).all P = true)
    (h2 : ((l.drop (a + c)).take d).all P = true) :
    ((l.drop a).take (c + d)).all P = true := by
  have hid : (l.drop a).take (c + d) = ((l.drop a).take c) ++ (((l.drop a).drop c).take d) :=
    take_drop_take (l.drop a) c d
  have hdd : ((l.drop a).drop c) = l.drop (a + c) := by
    rw [List.drop_drop]
  rw [hid, hdd, all_append_true' P, h1, h2]
  rfl

end B5Q
