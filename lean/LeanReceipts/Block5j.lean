import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5c
import LeanReceipts.Block5f
import Mathlib.Tactic

/-!
# B5J — THE CONSTRUCTIVE SELECTION AT S2: the errs point as the WITNESS

THE TASK (the WATSON verdict's action): formalize the S2-side's selection as
the CONSTRUCTIVE route. The entering point is the antichecker loop's errs
point — the FIRST input where the cover's prediction disagrees with
`satOfBits` — imported from the loop's errs frame, whose closure differs
(Fig 9 :17-19: "the witness is always imported"; Fig 8 :32 prices the
closed-form filters out). The placement-based transfer (one certified head
locking every (F)-pair's gates, the head-agreement carrying the pair's
firing on the ON tip over to the entering point) is FALSIFIED at all
sampled S2 windows — the head's own form: distinct points cannot agree on
all 8 bits (`fresh_not_full_agree` below), so at the full-width head the
transfer's agreement hypothesis collapses to `p = a` and a FRESH entering
point cannot carry it. The constructive route EXHIBITS the witness instead
of filtering for it: the errs point is COMPUTED over the finite input space
(all `2 ^ n` points as a List), not filtered-for by a closed form.

WHAT BANKS HERE (zero sorries; nothing existing touched — this is a NEW
file):

1. THE BITS-DECOMPOSITION: `valOf` inverts Statement.lean's MSB-first
   `bitsOf` (`bitsOf_valOf`), so the enumeration `inputsList n` (all
   `2 ^ n` width-`n` points, in increasing `valOf` order) is COMPLETE
   (`mem_inputsList`) and UNIFORM (`inputsList_uniform`).
2. THE ERRS COMPUTATION'S FINITE FORM: `errB` / `errsIdx` / `errsFilter` /
   `firstErrIdx` / `firstErr` — all computable Bool/List functions over the
   finite enumeration (decidable at the toy scale; no Prop-level choice is
   consumed anywhere). `errsFilter_eq_filter` pins the index form to the
   literal errs filter over `inputsList`; `firstErr_eq_head_filter` pins
   the witness to the filter's head (the loop's `errs[0]`).
3. THE ERRS-POINT WITNESS (the core): `first_err_exists` — given the
   nonemptiness of the cover's errs-set on the FULL input space, the first
   err EXISTS and is COMPUTED (`firstErr n cover` itself), with the
   firstness clause: every enumerated err has index ≥ the first err's
   index (the head of a filtered `List.range` is the minimal index).
   `errs_point_witness` packages it with the freshness DERIVED from the
   cover's correctness on cert (`errs_not_in_cert` — the freshness half is
   PROVEN, never assumed); `errs_point_witness_off` banks the OFF-only
   gloss form (correctness on cert's OFF points yields: the errs point is
   not an OFF point of cert — the weaker freshness, named as weaker).
4. THE STEP'S PRESERVATION: `constructive_step_shape` — the combined
   obligation's shape: the construction DELIVERS `p ∉ cert` and
   `p.length = n` at the computed point, and NAMES what the data must
   supply: `MisclassAt cert s n cover` (exactly `B5F.certInvAC0_extend`'s
   `hF` load at `p := firstErr n cover`, which is exactly `B5F.SelAC0`'s
   third clause at that point). `step_from_constructive` closes the loop's
   step from the union; `trackInvAC0_step_constructive` states it in
   `TrackInvAC0`'s own terms.
5. THE HONEST GAP, STATED PRECISELY: the errs computation does NOT deliver
   the misclassification half. The errs point errs THE COVER, not every
   (F)-pair; deriving per-pair misclassification from the errs point needs
   the transfer argument the placement forms carried
   (`B5F.misclassR_of_pairLock` rides the pair head-lock), and that
   placement datum is FALSIFIED at all sampled S2 windows (the B5F/B5I
   banks; the head's own form above). So the constructive selection closes
   the freshness half and hands the misclassification half to the pair-data
   form — the COMBINED form is `constructive_step_shape` itself: the
   constructive freshness + the per-pair misclassification datum (S2REFORM's
   banked machinery, B5I).
6. THE B5I CONNECTION (local mirror — B5I is NOT imported here, per the
   receipt's import list, so the mirror is banked locally):
   `BatchNewS2J` / `defPairF3BatchJ` mirror `B5I.BatchNewS2` /
   `B5I.defPairF3Batch` verbatim (the same filter text over the same
   receipts); `singletonBatch_of_constructive` shows the constructive
   selection's delivered point yields the singleton batch form — the
   direction `B5I.selAC0Batch_of_selAC0` RUNS. The reverse does NOT run
   (B5I's named non-reversal): B5I's per-pair data form
   (`B5I.PairwiseDataS2` → `B5I.batchF3_of_pairwiseData`) supplies the
   batch (F)-condition with the erring point VARYING per pair, so it does
   not give the one-point `MisclassAt` at the computed errs point — the gap
   SURVIVES the batch escape.

THE HONESTY RULES: the misclassification half is NOT claimed from the
construction (the gap is named above, precisely); the freshness half is
PROVEN from the cover's correctness; the witness route's status: the errs
point is the loop's exhibit (the WITNESS, not the filter — Fig 9's
discipline: the witness is always imported, here imported from the loop's
errs frame). Every theorem is kernel-checked; every definition is a FILTER
on the receipts, never a claim about SAT or circuits. **There is NO P = NP
claim and NO P != NP claim of any kind here or downstream. NO P vs NP claim
anywhere.**
-/

set_option maxHeartbeats 100000000

namespace B5J

open B5F Step

/-! ### 1. THE BITS-DECOMPOSITION: `valOf` inverts `bitsOf` -/

/-- The MSB-first value of a bit list — the decomposition inverse to
Statement.lean's `bitsOf` rendering. -/
def valOf : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + valOf bs

/-- The value of a bit list is a valid row of its own width. -/
theorem valOf_lt : ∀ (p : List Bool), valOf p < 2 ^ p.length := by
  intro p
  induction p with
  | nil => simp [valOf]
  | cons b bs ih =>
    show (if b then 1 else 0) * 2 ^ bs.length + valOf bs < 2 ^ (bs.length + 1)
    have hb : (if b then 1 else 0) * 2 ^ bs.length ≤ 2 ^ bs.length := by
      cases b <;> simp
    rw [Nat.pow_succ]
    calc (if b then 1 else 0) * 2 ^ bs.length + valOf bs
        ≤ 2 ^ bs.length + valOf bs := Nat.add_le_add_right hb (valOf bs)
      _ < 2 ^ bs.length + 2 ^ bs.length := Nat.add_lt_add_left ih (2 ^ bs.length)
      _ = 2 ^ bs.length * 2 := by ring

/-- THE EXTENSIONALITY READER: equal length + pointwise `atIdx` equality
forces list equality. -/
theorem ext_atIdx {α : Type} [Inhabited α] : ∀ {l l' : List α},
    l.length = l'.length →
    (∀ j : Nat, j < l.length → atIdx l j = atIdx l' j) → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' hlen hpt
    cases l' with
    | nil => rfl
    | cons x xs =>
      exfalso
      have h1 : ([] : List α).length = (x :: xs).length := hlen
      simp only [List.length_nil, List.length_cons] at h1
      omega
  | cons x xs ih =>
    intro l' hlen hpt
    cases l' with
    | nil =>
      exfalso
      have h1 : (x :: xs).length = ([] : List α).length := hlen
      simp only [List.length_nil, List.length_cons] at h1
      omega
    | cons y ys =>
      have hxy : x = y := hpt 0 (by simp only [List.length_cons]; omega)
      have hxs : xs = ys := by
        refine ih ?_ ?_
        · simp only [List.length_cons] at hlen
          omega
        · intro j hj
          have hj2 : j + 1 < (x :: xs).length := by
            simp only [List.length_cons]
            omega
          rw [← atIdx_succ x xs j, ← atIdx_succ y ys j]
          exact hpt (j + 1) hj2
      rw [hxy, hxs]

/-- The pointwise reader of `bitsOf`: the `j`-th bit of the width-`w`
rendering of `k` is the `(w - 1 - j)`-th binary digit. -/
theorem bitsOf_at (w k j : Nat) (hj : j < w) :
    atIdx (bitsOf w k) j = ((k / 2 ^ (w - 1 - j)) % 2 == 1) := by
  unfold bitsOf
  rw [atIdx_map (fun i => (k / 2 ^ (w - 1 - i)) % 2 == 1) (List.range w) j
    (by rw [List.length_range]; exact hj), atIdx_range w j hj]

theorem bitsOf_length (w k : Nat) : (bitsOf w k).length = w := by
  simp [bitsOf]

/-- **THE BITS-DECOMPOSITION (PROVEN):** `valOf` inverts `bitsOf` — every
bit list is the width-`p.length` rendering of its own value. -/
theorem bitsOf_valOf : ∀ (p : List Bool), bitsOf p.length (valOf p) = p := by
  intro p
  induction p with
  | nil => rfl
  | cons b bs ih =>
    have hv : valOf bs < 2 ^ bs.length := valOf_lt bs
    have kdef : valOf (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + valOf bs := rfl
    show bitsOf (bs.length + 1) (valOf (b :: bs)) = b :: bs
    refine ext_atIdx ?_ ?_
    · rw [bitsOf_length, List.length_cons]
    · intro j hj
      rw [bitsOf_length] at hj
      rw [bitsOf_at (bs.length + 1) (valOf (b :: bs)) j hj, kdef,
        show bs.length + 1 - 1 - j = bs.length - j from by omega]
      cases j with
      | zero =>
        rw [Nat.sub_zero,
          div_add_pow (if b then 1 else 0) (valOf bs) bs.length bs.length hv
            (Nat.le_refl bs.length),
          Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.div_eq_of_lt hv,
          Nat.add_zero, atIdx_zero]
        cases hb : b <;> simp
      | succ j' =>
        have hj' : j' < bs.length := by omega
        have hm : bs.length - 1 - j' ≤ bs.length := by omega
        rw [show bs.length - (j' + 1) = bs.length - 1 - j' from by omega,
          div_add_pow (if b then 1 else 0) (valOf bs) (bs.length - 1 - j')
            bs.length hv hm]
        have hshift : bs.length - (bs.length - 1 - j') = j' + 1 := by omega
        have hmul : (if b then 1 else 0) * (2 ^ j' * 2)
            = (if b then 1 else 0) * 2 ^ j' * 2 := by ring
        rw [hshift, Nat.pow_succ, hmul,
          Nat.add_comm ((if b then 1 else 0) * 2 ^ j' * 2)
            (valOf bs / 2 ^ (bs.length - 1 - j')),
          Nat.add_mul_mod_self_right]
        have hR : atIdx (b :: bs) (j' + 1)
            = ((valOf bs / 2 ^ (bs.length - 1 - j')) % 2 == 1) := by
          rw [atIdx_succ]
          conv_lhs => rw [← ih]
          rw [bitsOf_at bs.length (valOf bs) j' hj']
        rw [hR]

/-! ### 2. THE FINITE ENUMERATION (the input space as a List) -/

/-- **THE INPUTS' ENUMERATION** (FILTERS, computable): all `2 ^ n` inputs of
width `n`, MSB-first, in increasing `valOf` order — the finite input space
the errs computation runs over. -/
def inputsList (n : Nat) : List (List Bool) := (List.range (2 ^ n)).map (bitsOf n)

theorem inputsList_length (n : Nat) : (inputsList n).length = 2 ^ n := by
  simp [inputsList]

theorem inputsList_uniform (n : Nat) : ∀ a ∈ inputsList n, a.length = n := by
  intro a ha
  obtain ⟨k, _, hk⟩ := List.mem_map.mp ha
  rw [← hk, bitsOf_length]

/-- **THE ENUMERATION'S COMPLETENESS (PROVEN):** every width-`n` point is in
the enumeration — via the bits-decomposition (`valOf` inverts `bitsOf`). -/
theorem mem_inputsList (n : Nat) (p : List Bool) (hplen : p.length = n) :
    p ∈ inputsList n := by
  rw [inputsList, List.mem_map]
  refine ⟨valOf p, ?_, ?_⟩
  · rw [List.mem_range, ← hplen]
    exact valOf_lt p
  · rw [← hplen]
    exact bitsOf_valOf p

/-! ### 3. THE ERRS COMPUTATION'S FINITE FORM (all computable) -/

/-- The err predicate at enumeration index `k` (Bool form, COMPUTABLE —
decidable at the toy scale). -/
def errB (n : Nat) (cover : Ac0Rich) (k : Nat) : Bool :=
  !(evalRich cover (bitsOf n k) == satOfBits (bitsOf n k))

/-- Bool disequality from the negated-beq form. -/
theorem bool_bne {x y : Bool} (h : (!(x == y)) = true) : x ≠ y := by
  cases x <;> cases y <;> simp at h ⊢

/-- The negated-beq form from Bool disequality. -/
theorem bool_bne_true {x y : Bool} (h : x ≠ y) : (!(x == y)) = true := by
  cases x <;> cases y <;> simp [h]

/-- **THE ERRS INDICES** (FILTERS, computable): the enumeration indices whose
point errs the cover's prediction — the errs filter over the FULL input
space, in index form. -/
def errsIdx (n : Nat) (cover : Ac0Rich) : List Nat :=
  (List.range (2 ^ n)).filter (errB n cover)

/-- **THE ERRS FILTER** (FILTERS, computable): the enumerated points that err
the cover — `errsIdx` rendered through `bitsOf`. -/
def errsFilter (n : Nat) (cover : Ac0Rich) : List (List Bool) :=
  (errsIdx n cover).map (bitsOf n)

/-- The first err's enumeration index — the head of the errs filter's index
form (`0` past the end; guarded at every use by nonemptiness). -/
def firstErrIdx (n : Nat) (cover : Ac0Rich) : Nat := (errsIdx n cover).headD 0

/-- **THE FIRST ERR, COMPUTED** (the witness route's exhibit — the loop's
`errs[0]`): the head of the errs filter over the enumeration of all
`2 ^ n` inputs. Exhibited, not filtered-for. -/
def firstErr (n : Nat) (cover : Ac0Rich) : List Bool := bitsOf n (firstErrIdx n cover)

/-- The filter/map commutation (the small lemma pinning the two errs-filter
forms together). -/
theorem filter_map_comm {α β : Type} (f : α → β) (p : β → Bool) :
    ∀ (l : List α), (l.map f).filter p = (l.filter (fun x => p (f x))).map f := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : p (f x) <;> simp [List.map_cons, ih, h]

/-- **THE TWO ERRS-FILTER FORMS AGREE (PROVEN):** the index-form errs list
rendered through `bitsOf` IS the literal errs filter over the enumeration. -/
theorem errsFilter_eq_filter (n : Nat) (cover : Ac0Rich) :
    errsFilter n cover =
      (inputsList n).filter (fun a => !(evalRich cover a == satOfBits a)) := by
  unfold errsFilter errsIdx inputsList
  rw [filter_map_comm (bitsOf n)
    (fun a => !(evalRich cover a == satOfBits a)) (List.range (2 ^ n))]
  rfl

/-- **THE WITNESS IS THE FILTER'S HEAD (PROVEN):** `firstErr` IS `errs[0]`
— the head of the errs filter over the enumeration (at a nonempty errs
index list). -/
theorem firstErr_eq_head_filter (n : Nat) (cover : Ac0Rich)
    (hne : errsIdx n cover ≠ []) :
    firstErr n cover = (errsFilter n cover).headD [] := by
  unfold firstErr errsFilter firstErrIdx
  cases hL : errsIdx n cover with
  | nil => exact absurd hL hne
  | cons k ks => rfl

theorem errB_true {n : Nat} {cover : Ac0Rich} {k : Nat}
    (herr : evalRich cover (bitsOf n k) ≠ satOfBits (bitsOf n k)) :
    errB n cover k = true := bool_bne_true herr

theorem err_true_of_errB {n : Nat} {cover : Ac0Rich} {k : Nat}
    (h : errB n cover k = true) :
    evalRich cover (bitsOf n k) ≠ satOfBits (bitsOf n k) := bool_bne h

theorem mem_errsIdx_of_err (n : Nat) (cover : Ac0Rich) (k : Nat)
    (hk : k < 2 ^ n) (herr : evalRich cover (bitsOf n k) ≠ satOfBits (bitsOf n k)) :
    k ∈ errsIdx n cover :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hk, errB_true herr⟩

theorem errsIdx_nonempty_of_err (n : Nat) (cover : Ac0Rich) (k : Nat)
    (hk : k < 2 ^ n) (herr : evalRich cover (bitsOf n k) ≠ satOfBits (bitsOf n k)) :
    errsIdx n cover ≠ [] := by
  have hmem := mem_errsIdx_of_err n cover k hk herr
  intro hnil
  rw [hnil] at hmem
  simp at hmem

theorem headD_mem_of_ne {l : List Nat} (hne : l ≠ []) : l.headD 0 ∈ l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a as => exact List.mem_cons.mpr (Or.inl rfl)

theorem firstErrIdx_mem (n : Nat) (cover : Ac0Rich) (hne : errsIdx n cover ≠ []) :
    firstErrIdx n cover ∈ errsIdx n cover := headD_mem_of_ne hne

theorem firstErrIdx_lt (n : Nat) (cover : Ac0Rich) (hne : errsIdx n cover ≠ []) :
    firstErrIdx n cover < 2 ^ n := by
  have hmem := firstErrIdx_mem n cover hne
  exact List.mem_range.mp (List.mem_filter.mp hmem).1

theorem headD_append_ne {a b : List Nat} (hne : a ≠ []) :
    (a ++ b).headD 0 = a.headD 0 := by
  cases a with
  | nil => exact absurd rfl hne
  | cons x xs => rfl

/-- The firstness engine: the head of a filtered `List.range` sits at or
below every member — the head IS the minimal index. -/
theorem filter_headD_le_range : ∀ (m : Nat) (f : Nat → Bool) (j : Nat),
    j ∈ (List.range m).filter f → ((List.range m).filter f).headD 0 ≤ j := by
  intro m
  induction m with
  | zero => intro f j hj; simp at hj
  | succ k ih =>
    intro f j hj
    have hgs : (List.range (k + 1)).filter f
        = (List.range k).filter f ++ [k].filter f := by
      rw [List.range_succ, List.filter_append]
    rw [hgs] at hj ⊢
    have hsingle : ([k] : List Nat).filter f = if f k then [k] else [] := by
      simp only [List.filter_cons, List.filter_nil]
    rw [hsingle] at hj ⊢
    by_cases hne : (List.range k).filter f = []
    · rw [hne, List.nil_append] at hj ⊢
      cases hf : f k with
      | false =>
        rw [if_neg (by simp [hf])] at hj
        exact absurd hj (by simp)
      | true =>
        rw [if_pos hf] at hj
        rw [List.mem_singleton] at hj
        rw [hj]
        exact Nat.le_refl k
    · rw [headD_append_ne hne]
      rw [List.mem_append] at hj
      rcases hj with hj | hj
      · exact ih f j hj
      · cases hf : f k with
        | false =>
          rw [if_neg (by simp [hf])] at hj
          exact absurd hj (by simp)
        | true =>
          rw [if_pos hf] at hj
          rw [List.mem_singleton] at hj
          rw [hj]
          have hmem := headD_mem_of_ne hne
          obtain ⟨hr, _⟩ := List.mem_filter.mp hmem
          have hlt := List.mem_range.mp hr
          omega

/-! ### 4. THE FIRST-ERR WITNESS (the computed errs point) -/

/-- **THE FIRST ERR'S ERR (PROVEN):** when the cover's errs-set on the FULL
input space is nonempty, the computed first err errs the cover. -/
theorem firstErr_errs (n : Nat) (cover : Ac0Rich)
    (hnonempty : ∃ a : List Bool, a.length = n ∧ evalRich cover a ≠ satOfBits a) :
    evalRich cover (firstErr n cover) ≠ satOfBits (firstErr n cover) := by
  obtain ⟨a, halen, herr⟩ := hnonempty
  have hba : bitsOf n (valOf a) = a := by rw [← halen]; exact bitsOf_valOf a
  have herr' : evalRich cover (bitsOf n (valOf a)) ≠ satOfBits (bitsOf n (valOf a)) := by
    rw [hba]
    exact herr
  have hmem := mem_errsIdx_of_err n cover (valOf a)
    (by rw [← halen]; exact valOf_lt a) herr'
  have hne : errsIdx n cover ≠ [] := by
    intro hnil; rw [hnil] at hmem; simp at hmem
  have hmem2 := firstErrIdx_mem n cover hne
  obtain ⟨_, hb⟩ := List.mem_filter.mp hmem2
  show evalRich cover (bitsOf n (firstErrIdx n cover))
      ≠ satOfBits (bitsOf n (firstErrIdx n cover))
  exact err_true_of_errB hb

/-- **THE FIRST ERR EXISTS, COMPUTED (the witness route's core, PROVEN):**
given the cover's errs-set on the FULL input space nonempty, the first err
exists and is COMPUTED — the witness is `firstErr n cover` itself (the head
of the errs filter over the enumeration of all `2 ^ n` inputs), with the
firstness clause: every enumerated err has index ≥ the first err's index
(the head of a filtered `List.range` is the minimal index). The witness is
EXHIBITED, not filtered-for: the errs point is computed by the decidable
Bool/List machinery — no classical choice anywhere. -/
theorem first_err_exists (n : Nat) (cover : Ac0Rich)
    (hnonempty : ∃ a : List Bool, a.length = n ∧ evalRich cover a ≠ satOfBits a) :
    ∃ p : List Bool, p.length = n ∧ evalRich cover p ≠ satOfBits p ∧
      firstErr n cover = p ∧
      ∀ k : Nat, k < 2 ^ n → evalRich cover (bitsOf n k) ≠ satOfBits (bitsOf n k) →
        firstErrIdx n cover ≤ k := by
  obtain ⟨a, halen, herr⟩ := hnonempty
  have hba : bitsOf n (valOf a) = a := by rw [← halen]; exact bitsOf_valOf a
  have herr' : evalRich cover (bitsOf n (valOf a)) ≠ satOfBits (bitsOf n (valOf a)) := by
    rw [hba]
    exact herr
  have hmem := mem_errsIdx_of_err n cover (valOf a)
    (by rw [← halen]; exact valOf_lt a) herr'
  have hne : errsIdx n cover ≠ [] := by
    intro hnil; rw [hnil] at hmem; simp at hmem
  have hmem2 := firstErrIdx_mem n cover hne
  obtain ⟨_, hb⟩ := List.mem_filter.mp hmem2
  refine ⟨firstErr n cover, bitsOf_length n (firstErrIdx n cover), ?_, rfl, ?_⟩
  · show evalRich cover (bitsOf n (firstErrIdx n cover))
        ≠ satOfBits (bitsOf n (firstErrIdx n cover))
    exact err_true_of_errB hb
  · intro k hk herrk
    exact filter_headD_le_range (2 ^ n) (errB n cover) k
      (mem_errsIdx_of_err n cover k hk herrk)

/-- **THE ERRS-POINT WITNESS (the S2 selection's honest form, PROVEN):** the
cover PREDICTS on every input; the errs = the inputs where the prediction
disagrees with `satOfBits`; the loop's entering point is the FIRST err.
Given the cover correct on ALL of cert (every cert point correctly
predicted) and the errs-set on the full input space nonempty, the errs
point exists CONSTRUCTIVELY, is COMPUTED (`firstErr n cover`), errs the
cover, is FRESH (`p ∉ cert` — DERIVED from the cover's correctness via
`errs_not_in_cert`, never assumed), and has length n (by construction). -/
theorem errs_point_witness (cert : List (List Bool)) (n : Nat) (cover : Ac0Rich)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hnonempty : ∃ a : List Bool, a.length = n ∧ evalRich cover a ≠ satOfBits a) :
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧
      evalRich cover p ≠ satOfBits p ∧
      firstErr n cover = p ∧
      ∀ k : Nat, k < 2 ^ n → evalRich cover (bitsOf n k) ≠ satOfBits (bitsOf n k) →
        firstErrIdx n cover ≤ k := by
  obtain ⟨p, hplen, herr, hfe, hmin⟩ := first_err_exists n cover hnonempty
  refine ⟨p, ?_, hplen, herr, hfe, hmin⟩
  intro hpc
  exact herr (hcorrect p hpc)

/-- **THE ERRS-POINT WITNESS, OFF-ONLY GLOSS (PROVEN):** the weaker
correctness datum — the cover correct on cert's OFF points — yields the
weaker freshness: the errs point is not an OFF point of cert. (Full
freshness `p ∉ cert` needs the cover correct on ALL of cert —
`errs_point_witness`; the difference is named, not papered over.) -/
theorem errs_point_witness_off (cert : List (List Bool)) (n : Nat) (cover : Ac0Rich)
    (hcorrect_off : ∀ a ∈ cert, satOfBits a = false → evalRich cover a = satOfBits a)
    (hnonempty : ∃ a : List Bool, a.length = n ∧ evalRich cover a ≠ satOfBits a) :
    ∃ p : List Bool, p.length = n ∧ evalRich cover p ≠ satOfBits p ∧
      (∀ a ∈ cert, satOfBits a = false → a ≠ p) ∧
      firstErr n cover = p ∧
      ∀ k : Nat, k < 2 ^ n → evalRich cover (bitsOf n k) ≠ satOfBits (bitsOf n k) →
        firstErrIdx n cover ≤ k := by
  obtain ⟨p, hplen, herr, hfe, hmin⟩ := first_err_exists n cover hnonempty
  refine ⟨p, hplen, herr, ?_, hfe, hmin⟩
  intro a ha hoff hae
  rw [← hae] at herr
  exact herr (hcorrect_off a ha hoff)

/-! ### 5. THE FRESHNESS DERIVATION + THE HEAD'S OWN FORM -/

/-- **THE FRESHNESS DERIVATION (PROVEN):** the cover correct on all of cert
→ the errs point CANNOT be a cert point. The entering point's freshness is
DERIVED from the cover's correctness on the certificate, not assumed. -/
theorem errs_not_in_cert {cert : List (List Bool)} {cover : Ac0Rich} {p : List Bool}
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (herr : evalRich cover p ≠ satOfBits p) : p ∉ cert := by
  intro hpc
  exact herr (hcorrect p hpc)

/-- The `getD`/`atIdx` bridge (in bounds). -/
theorem getD_eq_atIdx {α : Type} [Inhabited α] (l : List α) (d : α) (i : Nat)
    (hi : i < l.length) : l.getD i d = atIdx l i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      rw [List.getD_cons_succ, atIdx_succ]
      exact ih i' (by simp only [List.length_cons] at hi; omega)

/-- **THE HEAD'S OWN FORM (PROVEN):** two width-`n` points agreeing on ALL
`n` bits are EQUAL — distinct points cannot agree on all 8 bits. This is
why the placement-based misclassification transfer is falsified at every
sampled S2 window: at the full-width head the transfer's agreement
hypothesis collapses to `p = a` (the entering point would have to BE the
ON tip), and a FRESH entering point cannot carry it. -/
theorem agree_all_of_len (n : Nat) {p a : List Bool} (hplen : p.length = n)
    (halen : a.length = n)
    (hagree : ∀ i : Nat, i < n → p.getD i false = a.getD i false) :
    p = a := by
  refine ext_atIdx (by rw [hplen, halen]) ?_
  intro i hi
  have hin : i < n := by rw [← hplen]; exact hi
  have hia : i < a.length := by rw [halen]; exact hin
  rw [← getD_eq_atIdx p false i hi, ← getD_eq_atIdx a false i hia]
  exact hagree i hin

/-- **THE FRESHNESS vs THE FULL-WIDTH HEAD (PROVEN):** a point distinct from
a width-`n` point differs from it at SOME bit below `n` — the head's own
form, the reason the placement transfer dies at S2 and the constructive
route exhibits the errs point instead. -/
theorem fresh_not_full_agree (p a : List Bool) (n : Nat)
    (hplen : p.length = n) (halen : a.length = n) (hpa : p ≠ a) :
    ∃ i : Nat, i < n ∧ p.getD i false ≠ a.getD i false := by
  by_contra hall
  push_neg at hall
  exact hpa (agree_all_of_len n hplen halen hall)

/-! ### 6. THE COMBINED STEP-SHAPE: what the construction DELIVERS + the
named data obligation -/

/-- **THE MISCLASSIFICATION OBLIGATION AT THE COMPUTED POINT** (the NAMED
data obligation — exactly `B5F.certInvAC0_extend`'s `hF` load at
`p := firstErr n cover`, which is exactly `B5F.SelAC0`'s third clause at
that point). The constructive errs computation does NOT close this half:
the errs point errs THE COVER, not every (F)-pair; the placement forms that
carried the transfer are falsified at all sampled S2 windows. -/
def MisclassAt (cert : List (List Bool)) (s n : Nat) (cover : Ac0Rich) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s → defPairF3 cert s g rest →
    evalRich (pairCirc g rest) (firstErr n cover) ≠ satOfBits (firstErr n cover)

/-- The packaging pin: `MisclassAt` is EXACTLY `certInvAC0_extend`'s `hF`
load at the computed point (definitional). -/
theorem misclassAt_iff_hF (cert : List (List Bool)) (s n : Nat) (cover : Ac0Rich) :
    MisclassAt cert s n cover ↔
      ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
        defPairF3 cert s g rest →
        evalRich (pairCirc g rest) (firstErr n cover) ≠ satOfBits (firstErr n cover) :=
  Iff.rfl

set_option linter.unusedVariables false in
/-- **THE COMBINED STEP-SHAPE (PROVEN):** the constructive selection's
obligation, packaged: FRESHNESS ✓ derived (`errs_not_in_cert`, from the
cover's correctness on cert) + LENGTH ✓ by construction + the
MISCLASSIFICATION HALF handed to the pair-data form as the named
hypothesis `hF` (exactly `MisclassAt` — the form `B5F.certInvAC0_extend`
consumes). The conclusion is EXACTLY the instance of `B5F.SelAC0`'s
obligation at `(s, w, n, cert)` with the witness pinned to the computed
errs point. THE HONEST GAP (stated precisely): the construction delivers
the first two conjuncts and NOTHING of the third — the per-(F)-pair
misclassification is the datum the pair-data form (S2REFORM's banked
machinery, B5I) must supply. -/
theorem constructive_step_shape (cert : List (List Bool)) (s w n : Nat) (cover : Ac0Rich)
    (hcert : B5F.CertInvAC0 s w n cert)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hnonempty : ∃ a : List Bool, a.length = n ∧ evalRich cover a ≠ satOfBits a)
    (hF : MisclassAt cert s n cover) :
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧
      ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
        defPairF3 cert s g rest → evalRich (pairCirc g rest) p ≠ satOfBits p := by
  obtain ⟨p, hplen, herr, hfe, _hmin⟩ := first_err_exists n cover hnonempty
  refine ⟨p, errs_not_in_cert hcorrect herr, hplen, fun g rest hs hpf => ?_⟩
  rw [← hfe]
  exact hF g rest hs hpf

/-- **THE LOOP'S STEP, CLOSED FROM THE UNION (PROVEN):** the antichecker
loop's step: the S2 certificate at rung s + the computed errs point + the
named data obligation ⟹ the extended certificate `cert ++ [firstErr n
cover]` carries the S2 invariant at rung s + 1. Freshness and length come
from the CONSTRUCTION (`first_err_exists` + `errs_not_in_cert`); the
misclassification comes from the DATA (`hF`). -/
theorem step_from_constructive (cert : List (List Bool)) (s w n : Nat) (cover : Ac0Rich)
    (hcert : B5F.CertInvAC0 s w n cert)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hnonempty : ∃ a : List Bool, a.length = n ∧ evalRich cover a ≠ satOfBits a)
    (hF : MisclassAt cert s n cover) :
    B5F.CertInvAC0 (s + 1) w n (cert ++ [firstErr n cover]) :=
  certInvAC0_extend cert s w n (firstErr n cover) hcert
    (errs_not_in_cert hcorrect (firstErr_errs n cover hnonempty))
    (bitsOf_length n (firstErrIdx n cover)) hF

/-- The step in `TrackInvAC0`'s own terms — the constructive route's
conditional closure, one step of the loop. -/
theorem trackInvAC0_step_constructive (cert : List (List Bool)) (s w n : Nat)
    (cover : Ac0Rich)
    (hcert : B5F.CertInvAC0 s w n cert)
    (hcorrect : ∀ a ∈ cert, evalRich cover a = satOfBits a)
    (hnonempty : ∃ a : List Bool, a.length = n ∧ evalRich cover a ≠ satOfBits a)
    (hF : MisclassAt cert s n cover) : TrackInvAC0 (s + 1) :=
  ⟨w, n, cert ++ [firstErr n cover],
    step_from_constructive cert s w n cover hcert hcorrect hnonempty hF⟩

/-! ### 7. THE B5I CONNECTION: the singleton batch (the local mirror) -/

/-- **THE S2 BATCH CONDITION, B5I-MIRROR** — `B5I.BatchNewS2` verbatim (the
same filter text over the same receipts; B5I is not in this receipt's
import list, so the mirror is banked locally). -/
def BatchNewS2J (cert : List (List Bool)) (n : Nat) (batch : List (List Bool)) : Prop :=
  (∀ p ∈ batch, p.length = n ∧ p ∉ cert) ∧
  (∀ p ∈ batch, ∀ q ∈ batch, p ≠ q → offSeparated p q) ∧
  (∀ p ∈ batch, ∀ b ∈ cert, offSeparated p b)

/-- **THE BATCH (F)-CONDITION, B5I-MIRROR** — `B5I.defPairF3Batch` verbatim:
for every (F)-pair, SOME batch point errs on `g :::: rest` (the
point-existential INSIDE the per-pair quantifier). -/
def defPairF3BatchJ (cert : List (List Bool)) (s : Nat) (batch : List (List Bool)) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s → defPairF3 cert s g rest →
    ∃ p ∈ batch, evalRich (pairCirc g rest) p ≠ satOfBits p

/-- **THE SINGLETON BATCH FROM FRESHNESS (PROVEN):** a fresh length-`n`
point forms a singleton batch satisfying `BatchNewS2J` (the length/
freshness clause direct; internal separation vacuous; cross-separation via
`Step.offSeparated_of_ne`) — B5I's `selAC0Batch_of_selAC0` singleton
construction, at the delivered point. -/
theorem batchNewS2J_of_fresh (cert : List (List Bool)) (n : Nat) (p : List Bool)
    (hplen : p.length = n) (hp : p ∉ cert) : BatchNewS2J cert n [p] := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rw [List.mem_singleton] at hq
    rw [hq]
    exact ⟨hplen, hp⟩
  · intro p1 hp1 p2 hp2 hne
    rw [List.mem_singleton] at hp1 hp2
    rw [hp1, hp2] at hne
    exact absurd rfl hne
  · intro q hq b hb
    rw [List.mem_singleton] at hq
    rw [hq]
    exact Step.offSeparated_of_ne (fun he => hp (by rw [he]; exact hb))

/-- **THE SINGLETON BATCH FROM THE CONSTRUCTIVE SELECTION (PROVEN):** the
delivered package (freshness + length at the computed errs point) + the
named data obligation `hF` yield the singleton batch form — the direction
`B5I.selAC0Batch_of_selAC0` RUNS. THE HONEST NOTE (B5I's named
non-reversal, mirrored): the reverse does NOT run — B5I's per-pair data
form (`B5I.PairwiseDataS2`, bridged by `B5I.batchF3_of_pairwiseData`)
supplies the batch (F)-condition with the erring point VARYING per pair,
so it does not give the one-point `MisclassAt` at the computed errs point:
the hard half of the gap SURVIVES the batch escape. -/
theorem singletonBatch_of_constructive (cert : List (List Bool)) (s n : Nat)
    (_cover : Ac0Rich) (p : List Bool) (hplen : p.length = n) (hp : p ∉ cert)
    (hF : ∀ (g : MidRich) (rest : Ac0Rich), richSize rest = s →
      defPairF3 cert s g rest → evalRich (pairCirc g rest) p ≠ satOfBits p) :
    BatchNewS2J cert n [p] ∧ defPairF3BatchJ cert s [p] :=
  ⟨batchNewS2J_of_fresh cert n p hplen hp, fun g rest hsize hpair =>
    ⟨p, List.mem_singleton.mpr rfl, hF g rest hsize hpair⟩⟩

/-! ### 8. THE HONESTY LEDGER (what closed, the gap's exact shape, the
B5I connection) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**
- the bits-decomposition: `valOf` (the MSB-first value), `valOf_lt`,
  the extensionality reader `ext_atIdx`, the `getD`/`atIdx` bridge
  `getD_eq_atIdx`, the pointwise reader `bitsOf_at`, `bitsOf_length`, and
  the inversion `bitsOf_valOf` (`valOf` inverts Statement.lean's `bitsOf`);
- the finite enumeration: `inputsList` with `inputsList_length`,
  `inputsList_uniform`, and completeness `mem_inputsList` (every width-`n`
  point is enumerated, via the bits-decomposition);
- the errs computation's finite form: `errB` / `errsIdx` / `errsFilter` /
  `firstErrIdx` / `firstErr` (all computable Bool/List functions — the
  errs computation is DECIDABLE at the toy scale; no Prop-level choice
  consumed), with the pins `errsFilter_eq_filter` (the index form IS the
  literal errs filter over `inputsList`) and `firstErr_eq_head_filter`
  (the witness IS the filter's head, the loop's `errs[0]`);
- the first-err witness: `firstErr_errs`, `first_err_exists` (the witness
  computed, with the firstness clause — every enumerated err has index ≥
  the first err's index), `errs_point_witness` (the freshness DERIVED
  from the cover's correctness on cert), `errs_point_witness_off` (the
  OFF-only gloss form, weaker freshness named as weaker);
- the freshness derivation: `errs_not_in_cert` (the cover correct on all
  of cert + the point errs the cover ⟹ the point is fresh), and the
  head's own form `agree_all_of_len` / `fresh_not_full_agree` (distinct
  points cannot agree on all n bits — the reason the placement transfer
  is falsified at every sampled S2 window);
- the combined step-shape: `MisclassAt` (the named data obligation,
  exactly `certInvAC0_extend`'s `hF` load at the computed point, pinned
  definitional by `misclassAt_iff_hF`), `constructive_step_shape` (the
  construction delivers freshness + length; the data supplies the
  misclassification), `step_from_constructive` (the loop's step closed
  from the union), `trackInvAC0_step_constructive`;
- the B5I connection: `BatchNewS2J` / `defPairF3BatchJ` (the local
  mirrors), `batchNewS2J_of_fresh`, `singletonBatch_of_constructive`.

**THE GAP'S EXACT SHAPE (named, not claimed):** the errs computation
delivers (i) the witness `p := firstErr n cover` COMPUTED over the finite
enumeration (exhibited, not filtered-for — the witness is always imported,
here imported from the loop's errs frame); (ii) freshness `p ∉ cert`
DERIVED from the cover's correctness on cert (`errs_not_in_cert`); (iii)
`p.length = n` by construction. It does NOT deliver the per-(F)-pair
misclassification: the errs point errs THE COVER, not every (F)-pair.
Deriving the misclassification from the errs point needs the transfer
argument the placement forms carried (`B5F.misclassR_of_pairLock` rides
the pair head-lock), and that placement datum is FALSIFIED at all sampled
S2 windows — the head's own form (`fresh_not_full_agree`): distinct
points cannot agree on all 8 bits, so at the full-width head the
agreement hypothesis collapses to `p = a` and a fresh entering point
cannot carry it. Hence the COMBINED obligation
(`constructive_step_shape`): constructive freshness + the per-pair
misclassification datum as the named hypothesis `hF` — exactly
`certInvAC0_extend`'s load, exactly `SelAC0`'s third clause at the
computed point.

**THE B5I CONNECTION:** `singletonBatch_of_constructive` banks the
direction that runs — the constructive selection's delivered point
(freshness + length) + `hF` give the singleton batch
(`BatchNewS2J` + `defPairF3BatchJ`), B5I's `selAC0Batch_of_selAC0`
direction at the computed point. The reverse does NOT run (B5I's named
non-reversal): B5I's per-pair data form (`B5I.PairwiseDataS2`, bridged by
the proven `B5I.batchF3_of_pairwiseData`) supplies the batch
(F)-condition with the erring point VARYING per pair, so it does not
assemble the one-point `MisclassAt` at the computed errs point — the gap
survives the batch escape, and the one-point misclassification datum at
the computed errs point remains the open load of the loop's step
(`step_from_constructive` names it exactly).

**The circle is unchanged. Toy-and-filter work only; every schema,
measure, predicate and datum above is a FILTER on the receipts, never a
claim about SAT or circuits. A rung that fails is a banked negative.
There is NO P = NP claim and NO P != NP claim of any kind here or
downstream. NO P vs NP claim anywhere.**
-/

end B5J
