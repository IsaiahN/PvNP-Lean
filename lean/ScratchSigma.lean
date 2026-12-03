import Mathlib.Tactic

set_option maxHeartbeats 100000000

namespace Dual

/-- copies from Block1b -/
def demotedW (wps : List (List Bool × Nat)) (q : List Bool) : Nat :=
  match wps.lookup q with | some w => w | none => 0

def demotedPart (demote : List (List Bool)) (l : List (List Bool × Nat)) : Int :=
  l.foldl (fun acc x => acc + (if demote.contains x.1 then (x.snd : Int) else 0)) 0

theorem foldl_gen {α : Type} (k : α → Nat) (l : List α) (a : Nat) :
    List.foldl (fun acc x => acc + k x) a l =
      a + List.foldl (fun acc x => acc + k x) 0 l := by
  induction l generalizing a with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + k x)]
    rw [ih (k x)]
    omega

theorem foldl_int_gen {α : Type} (w : α → Int) (l : List α) (a : Int) :
    List.foldl (fun acc x => acc + w x) a l =
      a + List.foldl (fun acc x => acc + w x) 0 l := by
  induction l generalizing a with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (a + w hd), ih (0 + w hd)]
    omega

/-! ### probes -/

example {α} [BEq α] (a : α) (as : List α) :
    (a :: as).eraseDups = a :: (as.filter (fun b => !(b == a))).eraseDups := List.eraseDups_cons

example {α} [BEq α] (p : α → Bool) (l : List α) (h : ∀ a ∈ l, p a = true) : l.filter p = l :=
  (List.filter_eq_self).mpr h

/-! ### the new block -/

/-- The dedup never grows the list (induction on a length bound `n`,
because the recursion `eraseDups (a :: as) = a :: (as.filter _).eraseDups`
re-enters on a filtered — structurally smaller but not syntactic — tail). -/
theorem length_eraseDups_le {α : Type} [BEq α] :
    ∀ (n : Nat) (l : List α), l.length ≤ n → l.eraseDups.length ≤ l.length := by
  intro n
  induction n with
  | zero =>
    intro l h
    have h0 : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst h0
    simp
  | succ n ih =>
    intro l h
    match l with
    | [] => simp
    | a :: as =>
      simp only [List.length_cons] at h
      rw [List.eraseDups_cons]
      simp only [List.length_cons]
      have h1 := List.length_filter_le (fun b => !(b == a)) as
      have h2 : (as.filter (fun b => !(b == a))).length ≤ n := by omega
      have h3 := ih _ h2
      omega

/-- The eraseDups-length form and the `List.Nodup` form of distinctness
coincide: a list whose dedup keeps its length has no duplicates. -/
theorem nodup_of_eraseDups_length {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.eraseDups.length = l.length → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a as ih =>
    intro h
    rw [List.eraseDups_cons] at h
    simp only [List.length_cons] at h
    -- h : (as.filter (fun b => !(b == a))).eraseDups.length + 1 = as.length + 1
    have h3 := List.length_filter_le (fun b => !(b == a)) as
    have h2 : (as.filter (fun b => !(b == a))).eraseDups.length
        ≤ (as.filter (fun b => !(b == a))).length :=
      length_eraseDups_le as.length _ h3
    have hlen : (as.filter (fun b => !(b == a))).eraseDups.length = as.length := by omega
    have hall : ∀ b ∈ as, (!(b == a)) = true := by
      rw [← List.length_filter_eq_length_iff]
      omega
    have hamem : a ∉ as := by
      intro hm
      have hbad := hall a hm
      simp at hbad
    have hFeq : as.filter (fun b => !(b == a)) = as := (List.filter_eq_self).mpr hall
    rw [hFeq] at hlen
    rw [List.nodup_cons]
    exact ⟨hamem, ih hlen⟩

/-- The demoted weight's cons-recursion (the lookup's first-match structure). -/
theorem demotedW_cons (x : List Bool × Nat) (tl : List (List Bool × Nat)) (q : List Bool) :
    demotedW (x :: tl) q = if x.1 = q then x.snd else demotedW tl q := by
  unfold demotedW
  rw [List.lookup_cons]
  cases hb : (q == x.1) with
  | true =>
    have h : x.1 = q := (beq_iff_eq.mp hb).symm
    simp [h]
  | false =>
    have h : x.1 ≠ q := by
      intro h'
      rw [h'] at hb
      simp at hb
    simp [h]

/-- The demoted weight of an absent key is 0. -/
theorem demotedW_none (wps : List (List Bool × Nat)) (q : List Bool)
    (h : q ∉ wps.map Prod.fst) : demotedW wps q = 0 := by
  induction wps with
  | nil => simp [demotedW]
  | cons x tl ih =>
    rw [List.map_cons] at h
    rw [demotedW_cons]
    have hx : x.1 ≠ q := by
      intro h'
      exact h (by rw [h']; exact List.mem_cons_self)
    rw [if_neg hx]
    refine ih ?_
    intro h'
    exact h (List.mem_cons_of_mem _ h')

/-- THE Q-MATCH LEMMA (the demote-side bridge's core): the foldl over wps
with the q-match's weight-sum equals the lookup's weight — the
no-duplicate-projections form makes the q-match unique. -/
theorem qMatch_sum (wps : List (List Bool × Nat)) (q : List Bool)
    (hnd : (wps.map Prod.fst).Nodup) :
    (wps.foldl (fun acc x => acc + (if x.1 = q then x.snd else 0)) 0)
      = demotedW wps q := by
  induction wps with
  | nil => simp [demotedW]
  | cons x tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hxmem, hnd'⟩ := hnd
    simp only [List.foldl_cons, Nat.zero_add]
    rw [demotedW_cons]
    by_cases hxq : x.1 = q
    · rw [if_pos hxq, if_pos hxq,
        foldl_gen (fun z => if z.1 = q then z.snd else 0) tl x.snd, ih hnd']
      have hzero : q ∉ tl.map Prod.fst := by rw [← hxq]; exact hxmem
      rw [demotedW_none tl q hzero]
      simp
    · rw [if_neg hxq, if_neg hxq]
      exact ih hnd'

/-- The q-match lemma, Int-typed (the demote-side bridge's consumption). -/
theorem qMatch_sumInt (wps : List (List Bool × Nat)) (q : List Bool)
    (hnd : (wps.map Prod.fst).Nodup) :
    (wps.foldl (fun acc x => acc + (if x.1 = q then (x.snd : Int) else 0)) (0 : Int))
      = ((demotedW wps q : Nat) : Int) := by
  induction wps with
  | nil => simp [demotedW]
  | cons x tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hxmem, hnd'⟩ := hnd
    simp only [List.foldl_cons, Int.zero_add]
    rw [demotedW_cons]
    by_cases hxq : x.1 = q
    · rw [if_pos hxq, if_pos hxq,
        foldl_int_gen (fun z => if z.1 = q then (z.snd : Int) else 0) tl x.snd, ih hnd']
      have hzero : q ∉ tl.map Prod.fst := by rw [← hxq]; exact hxmem
      rw [demotedW_none tl q hzero]
      simp
    · rw [if_neg hxq, if_neg hxq]
      exact ih hnd'

/-- The demoted part's cons-recursion. -/
theorem demotedPart_cons (demote : List (List Bool)) (y : List Bool × Nat)
    (tl : List (List Bool × Nat)) :
    demotedPart demote (y :: tl)
      = (if demote.contains y.1 then (y.snd : Int) else 0) + demotedPart demote tl := by
  unfold demotedPart
  simp only [List.foldl_cons, Int.zero_add]
  rw [foldl_int_gen (fun z => if demote.contains z.1 then (z.snd : Int) else 0) tl
    (if demote.contains y.1 then (y.snd : Int) else 0)]

/-- The demoted part over an empty demote-list is 0. -/
theorem demotedPart_nil (wps : List (List Bool × Nat)) :
    demotedPart ([] : List (List Bool)) wps = 0 := by
  induction wps with
  | nil => rfl
  | cons y tl ih =>
    rw [demotedPart_cons]
    simp [ih]

/-- The demoted part's cons-split: adjoining `q` to the demote-list adds
exactly the q-match's weight-sum (Int-form), provided `q` is not already
in the demote-tail (the per-element pointwise split + the ih compose). -/
theorem demotedPart_cons_split (wps : List (List Bool × Nat)) (q : List Bool)
    (ds : List (List Bool)) (hq : q ∉ ds) :
    demotedPart (q :: ds) wps
      = demotedPart ds wps
        + (wps.foldl (fun acc x => acc + (if x.1 = q then (x.snd : Int) else 0)) (0 : Int)) := by
  induction wps with
  | nil => simp [demotedPart]
  | cons y tl ih =>
    have hsplit : (if (q :: ds).contains y.1 then (y.snd : Int) else 0)
        = (if ds.contains y.1 then (y.snd : Int) else 0)
          + (if y.1 = q then (y.snd : Int) else 0) := by
      by_cases h1 : ds.contains y.1 = true
      · by_cases h2 : y.1 = q
        · -- both matches fire: y.1 = q and y.1 ∈ ds → q ∈ ds, contra hq
          have hm : y.1 ∈ ds := List.contains_iff_mem.mp h1
          subst h2
          exact absurd hm hq
        · -- the ds-match fires, the q-match doesn't: y.snd = y.snd + 0
          have hc : (q :: ds).contains y.1 = true :=
            List.contains_iff_mem.mpr
              (List.mem_cons.mpr (Or.inr (List.contains_iff_mem.mp h1)))
          rw [if_pos hc, if_pos h1, if_neg h2]
          ring
      · by_cases h2 : y.1 = q
        · -- the q-match fires (via the head): y.snd = 0 + y.snd
          have hc : (q :: ds).contains y.1 = true :=
            List.contains_iff_mem.mpr (List.mem_cons.mpr (Or.inl h2))
          rw [if_pos hc, if_neg h1, if_pos h2]
          ring
        · -- neither fires: 0 = 0 + 0
          have hc : ¬((q :: ds).contains y.1 = true) := by
            intro hc'
            rcases List.mem_cons.mp (List.contains_iff_mem.mp hc') with hmeq | hmem
            · exact h2 hmeq
            · exact h1 (List.contains_iff_mem.mpr hmem)
          rw [if_neg hc, if_neg h1, if_neg h2]
          ring
    unfold demotedPart at ih ⊢
    simp only [List.foldl_cons, Int.zero_add] at ih ⊢
    rw [hsplit]
    have hA : List.foldl (fun acc z => acc + (if (q :: ds).contains z.1 then (z.snd : Int) else 0))
        ((if ds.contains y.1 then (y.snd : Int) else 0) + (if y.1 = q then (y.snd : Int) else 0)) tl
      = ((if ds.contains y.1 then (y.snd : Int) else 0) + (if y.1 = q then (y.snd : Int) else 0))
        + List.foldl (fun acc z => acc + (if (q :: ds).contains z.1 then (z.snd : Int) else 0)) 0 tl :=
      foldl_int_gen _ _ _
    have hB : List.foldl (fun acc z => acc + (if ds.contains z.1 then (z.snd : Int) else 0))
        (if ds.contains y.1 then (y.snd : Int) else 0) tl
      = (if ds.contains y.1 then (y.snd : Int) else 0)
        + List.foldl (fun acc z => acc + (if ds.contains z.1 then (z.snd : Int) else 0)) 0 tl :=
      foldl_int_gen _ _ _
    have hC : List.foldl (fun acc z => acc + (if z.1 = q then (z.snd : Int) else 0))
        (if y.1 = q then (y.snd : Int) else 0) tl
      = (if y.1 = q then (y.snd : Int) else 0)
        + List.foldl (fun acc z => acc + (if z.1 = q then (z.snd : Int) else 0)) 0 tl :=
      foldl_int_gen _ _ _
    omega

/-- THE DEMOTE-SIDE BRIDGE: the demoted part equals the demote-list's
weight-sum — the induction over demote consumes the cons-split (the
pointwise per-element split) and the q-match lemma (Int-form); the
demote-list's own distinctness (the banked eraseDups-length form, via
nodup_of_eraseDups_length) gives the head-not-in-tail disjointness. -/
theorem demotedPart_bridge (wps : List (List Bool × Nat))
    (demote : List (List Bool))
    (hwdist : (wps.map Prod.fst).eraseDups.length = wps.length)
    (hddist : demote.eraseDups.length = demote.length) :
    (demotedPart demote wps : Int)
      = ((demote.foldl (fun acc q => acc + demotedW wps q) 0 : Nat) : Int) := by
  have hnodupW : (wps.map Prod.fst).Nodup :=
    nodup_of_eraseDups_length (l := wps.map Prod.fst)
      (by rw [List.length_map]; exact hwdist)
  induction demote with
  | nil => simp [demotedPart_nil]
  | cons q ds ih =>
    have hnodupD : (q :: ds).Nodup :=
      nodup_of_eraseDups_length (l := q :: ds) hddist
    have hq : q ∉ ds := (List.nodup_cons.mp hnodupD).1
    -- the tail inherits the eraseDups-length condition (the head is fresh):
    have hqne : ∀ b ∈ ds, (!(b == q)) = true := by
      intro b hb
      by_cases hbq : b = q
      · exact absurd (by rw [← hbq]; exact hb) hq
      · have hbne : (b == q) = false := beq_false_of_ne hbq
        rw [hbne, Bool.not_false]
    have hFeq : ds.filter (fun b => !(b == q)) = ds := (List.filter_eq_self).mpr hqne
    have hddist' : ds.eraseDups.length = ds.length := by
      rw [List.eraseDups_cons] at hddist
      simp only [List.length_cons] at hddist
      rw [hFeq] at hddist
      omega
    rw [demotedPart_cons_split wps q ds hq, qMatch_sumInt wps q hnodupW]
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_gen (fun q' => demotedW wps q') ds (demotedW wps q), ih hddist']
    push_cast
    omega

/-- O1' — THE EXCHANGE-SET'S EXISTENCE: given the promotion-candidates'
family with the validity predicate and the counting bound (strictly
fewer invalid than total), a valid promotion-set EXISTS — exch := the
valid-filter; every member passes V by List.mem_filter, and the length
never exceeds the candidates'. -/
theorem O1_exchange_existence (candidates : List (List Bool × Nat))
    (V : (List Bool × Nat) → Bool)
    (hbound : (candidates.filter (fun x => !V x)).length < candidates.length) :
    ∃ exch : List (List Bool × Nat),
      (∀ x ∈ exch, V x = true) ∧ (exch.length ≤ candidates.length) := by
  refine ⟨candidates.filter (fun x => V x), fun x hx => (List.mem_filter.mp hx).2,
    List.length_filter_le (fun x => V x) candidates⟩

end Dual
