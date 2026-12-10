import LeanReceipts.Statement
import Mathlib.Tactic

/-!
# SeamCoverage — Run 935: THE SEAM FORMALIZATION CAMPAIGN (#3 of Run 932's schedule:
"the print chain's supply-side row closes with it; the pipeline's FIRST HEAVY LIFT;
the empty-seam standard's first serious test")

THE CAMPAIGN (Run 924's coverage law, verdict (c) MIXED): the scaled regime's
k-attainers (20/21/22/24) are completely kit-covered (11/11), but the 9..23 SEAM
ceiling-makers are NOT — the gap is exactly Q61 §7's named Lean seam: the coverage
case analysis + the propagation layer (P-or / P-not / idempotence) + the 693
root-level shifts. Run 904 banked the kit as 8 lemmas verified over 359,363
instances, 0 exceptions, with the residual {exact fit AND root ∈ {or,not} AND
var-count ≠ 1 AND NOT an odd ¬-chain over F} = 1,837 carriers (0.68% of the
census), carried by the measured propagation layer (1,144) + the shifts (693).

THE SCOPE, STATED HONESTLY (the campaign's own check fired): the KIT'S LEAN FORM
DOES NOT EXIST — Run 904's kit was Python-verified only. THIS CAMPAIGN LANDS BOTH:
(§3) the kit's own Lean landing — the 8 accept-preservation lemmas as PROVEN
general theorems over the landed toy grammar `LeanReceipts.Statement` — and (§4)
the seam: the propagation lemmas (P-or, P-not) and the shift family's two general
representatives, plus the idempotence/renaming/tower form lemmas (§2). The
capstone (§6): `coverage_full` — the general implication (the carry ⟹ the cap),
proven for EVERY n; the carry discharged IN LEAN at the enumerated window 5..9
(`full_coverage_window`: the full census, kernel-`decide`-checked over all
2^5..2^9 strings — 731 accepted carriers, 0 violations), with the corrected
form's boundary witnesses (n = 3: `010`/`011`, |I| = 2 = n−1; n = 4: `1000`,
|I| = 4 = n) decided as the boundary. The seam ceiling-maker `111100000` (the
base case, |I| = 7 = maxI(9), n_at_maxI = 1) is carried IN LEAN by the general
lemmas: U6 at position 0, the shift lemma `shift_or_to_not` at position 1, with
its residual classification (`residualPred`) decided.

THE PYTHON GROUND TRUTH FIRST: `scripts/seamcov_ground.py` ->
`seamcov_ground_out.json` (41 checks, 41 pass): the census rows 3..9 reproduced
byte-equal against the banked `q61_cap_out.json`; the residual's sub-classes
(1,837 = 864 P-or + 280 P-not + 693 shift-only); the (root | vars) configuration
table over the residual at 9..18 (odd-chain configurations: NONE — the odd
¬-chains are kit-covered by U5chain, exactly as the coverage law says); each of
the 13 lemma statements below verified 0-exceptions over ALL strings of its
declared lengths; the window census mirrored; the base case's NC positions
named with their carrying lemmas.

THE HONEST RESIDUE (named, not papered over): the GENERAL carry — every accepted
carrier at EVERY n ≥ 5 has ≥ 2 non-contrastive positions — is NOT discharged in
Lean; it is stated as `SeamObligation` (a definition, not a theorem). Landed
toward it: the general implication (`coverage_full`), the head-case trichotomy of
accepted strings, the per-class carries (and-root CLOSED by U6+U10; var-root
CLOSED by U2s+U1; the odd ¬-chains CLOSED by U5chain+U3; the ¬-root and or-root
first witnesses by U3/U4/U8/U6), and the seam's step lemmas (P-or, P-not,
idempotence, the two shift lemmas). The staged route is Q61 §7 item 4's
strengthened structural induction with exactly these as the step lemmas. The
693 shifts' per-carrier enumeration at 9..18 stays Python-side (the
configuration table in `seamcov_ground_out.json`); the Lean-side enumeration
form is the shift-lemma family + the window decide + the residual predicate.
The scaled-regime row (the k-attainers at 20/21/22/24, all kit-covered) is
Python-banked (Run 924); its Lean side would need the same general carry — the
same staged obligation, one row of it.

THE CRASH GUARD HONORED: one lean build (this module), no other lean/lake
processes live at build time (checked). NO P=NP OR P!=NP CLAIM of any kind here
or downstream — the cap is about the TOY's hypergraph composition through the
banked f; s = 8 is a CONSTANT; the filters remain filters. No
TETHER_VPVNP_TRANSFER_RECORD.md stamp (the main session stamps). Circle.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace SeamCov

/-! ### §0 The flip and the list helpers -/

/-- The one-bit flip at position `p` (the census's single-bit edit). -/
def flipAt : List Bool → Nat → List Bool
  | [], _ => []
  | b :: xs, 0 => (!b) :: xs
  | b :: xs, p + 1 => b :: flipAt xs p

theorem flipAt_length (s : List Bool) (p : Nat) : (flipAt s p).length = s.length := by
  induction s generalizing p with
  | nil => cases p <;> rfl
  | cons b xs ih =>
      cases p with
      | zero => rfl
      | succ p => simp [flipAt, ih]

/-- The flip's decomposition: inside the string, the flip is exactly the take /
flipped bit / drop split. -/
theorem flipAt_decomp (s : List Bool) (p : Nat) (hp : p < s.length) :
    flipAt s p = s.take p ++ [!(s[p]!)] ++ s.drop (p + 1) := by
  induction s generalizing p with
  | nil => exact absurd hp (by simp)
  | cons b xs ih =>
      cases p with
      | zero => simp [flipAt, List.take, List.drop]
      | succ p =>
          rw [flipAt, ih p (by simp only [List.length_cons] at hp; omega)]
          rw [List.take_cons (by omega), List.drop_cons (by omega)]
          simp

/-- Peeling a cons off a take. -/
theorem take_cons_inv {α : Type} {l : List α} {x : α} {m : Nat} {t : List α}
    (h : l.take (m + 1) = x :: t) : ∃ l', l = x :: l' ∧ l'.take m = t := by
  cases l with
  | nil => rw [List.take_nil] at h; exact absurd h (by simp [parseLenF])
  | cons y l' =>
      rw [List.take_cons (by omega)] at h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl, ht⟩ := h
      exact ⟨l', rfl, ht⟩

/-- Dropping past the left segment of an append. -/
theorem drop_append_of_le {α : Type} (l m : List α) (k : Nat) (hk : k ≤ l.length) :
    (l ++ m).drop k = l.drop k ++ m := by
  induction l generalizing k with
  | nil =>
      have : k = 0 := by have := hk; simp at this; omega
      simp [this]
  | cons x xs ih =>
      simp only [List.length_cons] at hk
      cases k with
      | zero => simp
      | succ k' =>
          have h0 : 0 < k' + 1 := by omega
          have h1 : k' ≤ xs.length := by have := hk; omega
          simp [List.drop_cons h0, ih k' h1]

/-- The take/drop exchange (via the core `List.take_drop`). -/
theorem take_drop_take {α : Type} (l : List α) (n k : Nat) (hk : k ≤ n) :
    (l.take n).drop k = (l.drop k).take (n - k) := by
  rw [List.take_drop, show k + (n - k) = n from by omega]

/-- The take keeps at least k elements when k ≤ n and k ≤ the length. -/
theorem length_take_ge {α : Type} {l : List α} (n k : Nat) (h1 : k ≤ n) (h2 : k ≤ l.length) :
    k ≤ (l.take n).length := by
  induction l generalizing n k with
  | nil =>
      have hk : k = 0 := by have := h2; simp at this; omega
      subst hk
      simp
  | cons x xs ih =>
      cases n with
      | zero =>
          have hk : k = 0 := by have := h1; simp at this; omega
          subst hk
          simp
      | succ n' =>
          cases k with
          | zero => simp
          | succ k' =>
              have ha : 0 < n' + 1 := by omega
              simp only [List.take_cons ha, List.length_cons, Nat.add_sub_cancel]
              have h1' : k' ≤ n' := by omega
              have h2' : k' ≤ xs.length := by
                have := h2; simp only [List.length_cons] at h2; omega
              have hi := ih n' k' h1' h2'
              omega

/-- List.range membership from `<`. -/
theorem mem_range_list : ∀ {n m : Nat}, m < n → m ∈ List.range n := by
  intro n
  induction n with
  | zero => intro m h; omega
  | succ n ih =>
      intro m h
      simp only [List.range_succ, List.mem_append, List.mem_singleton]
      rcases Nat.lt_or_ge m n with h1 | h1
      · exact Or.inl (ih h1)
      · omega

/-! ### §1 The parse machinery: fuel monotonicity + take/append stability -/

/-- THE PARSE'S FUEL MONOTONICITY: a successful greedy parse is unchanged by
more fuel — the recursion is head-driven, the fuel only bounds the depth. -/
theorem parseLenF_mono {fuel : Nat} : ∀ {s : List Bool} {o : Form × Nat},
    parseLenF fuel s = some o → ∀ {fuel' : Nat}, fuel ≤ fuel' → parseLenF fuel' s = some o := by
  induction fuel with
  | zero => intro s o h; simp only [parseLenF] at h; exact absurd h (by simp [parseLenF])
  | succ n ih =>
      intro s o h fuel' hle
      cases fuel' with
      | zero => exact absurd hle (by omega)
      | succ n' =>
          cases s with
          | nil => simp only [parseLenF] at h; exact absurd h (by simp [parseLenF])
          | cons a l =>
              cases a with
              | false =>
                  cases l with
                  | nil => simp only [parseLenF] at h; exact absurd h (by simp [parseLenF])
                  | cons b l2 =>
                      cases b with
                      | false =>
                          simp only [parseLenF] at h
                          cases h
                          rfl
                      | true =>
                          cases l2 with
                          | nil => simp only [parseLenF] at h; exact absurd h (by simp [parseLenF])
                          | cons c l3 =>
                              cases c with
                              | false =>
                                  simp only [parseLenF] at h
                                  cases h
                                  rfl
                              | true =>
                                  simp only [parseLenF] at h
                                  cases h
                                  rfl
              | true =>
                  cases l with
                  | nil => simp only [parseLenF] at h; exact absurd h (by simp [parseLenF])
                  | cons b l2 =>
                      cases b with
                      | false =>
                          simp only [parseLenF] at h
                          cases hc : parseLenF n l2 with
                          | none => simp only [hc] at h; exact absurd h (by simp [parseLenF])
                          | some q =>
                              obtain ⟨f0, k0⟩ := q
                              simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
                              obtain ⟨rfl, rfl⟩ := h
                              simp only [parseLenF, ih hc (fuel' := n') (by omega)]
                      | true =>
                          cases l2 with
                          | nil => simp only [parseLenF] at h; exact absurd h (by simp [parseLenF])
                          | cons c l3 =>
                              cases c with
                              | false =>
                                  simp only [parseLenF] at h
                                  cases hc : parseLenF n l3 with
                                  | none => simp only [hc] at h; exact absurd h (by simp [parseLenF])
                                  | some q =>
                                      obtain ⟨f1, k1⟩ := q
                                      simp only [hc, Option.some.injEq] at h
                                      cases hc2 : parseLenF n (l3.drop k1) with
                                      | none => simp only [hc2] at h; exact absurd h (by simp [parseLenF])
                                      | some q2 =>
                                          obtain ⟨f2, k2⟩ := q2
                                          simp only [hc2, Option.some.injEq,
                                            Prod.mk.injEq] at h
                                          obtain ⟨rfl, rfl⟩ := h
                                          simp only [parseLenF, ih hc (fuel' := n') (by omega),
                                            ih hc2 (fuel' := n') (by omega)]
                              | true =>
                                  simp only [parseLenF] at h
                                  cases hc : parseLenF n l3 with
                                  | none => simp only [hc] at h; exact absurd h (by simp [parseLenF])
                                  | some q =>
                                      obtain ⟨f1, k1⟩ := q
                                      simp only [hc, Option.some.injEq] at h
                                      cases hc2 : parseLenF n (l3.drop k1) with
                                      | none => simp only [hc2] at h; exact absurd h (by simp [parseLenF])
                                      | some q2 =>
                                          obtain ⟨f2, k2⟩ := q2
                                          simp only [hc2, Option.some.injEq,
                                            Prod.mk.injEq] at h
                                          obtain ⟨rfl, rfl⟩ := h
                                          simp only [parseLenF, ih hc (fuel' := n') (by omega),
                                            ih hc2 (fuel' := n') (by omega)]

/-- The parse consumes at most the string's length. -/
theorem parseLenF_consumed_le : ∀ {fuel : Nat} {s : List Bool} {f : Form} {j : Nat},
    parseLenF fuel s = some (f, j) → j ≤ s.length := by
  intro fuel
  induction fuel with
  | zero => intro s f j h; exact absurd h (by simp [parseLenF])
  | succ n ih =>
      intro s f j h
      cases s with
      | nil => simp only [parseLenF] at h; exact absurd h (by simp)
      | cons a l =>
          cases a with
          | false =>
              cases l with
              | nil => simp only [parseLenF] at h; exact absurd h (by simp)
              | cons b l2 =>
                  cases b with
                  | false =>
                      simp only [parseLenF, Option.some.injEq, Prod.mk.injEq] at h
                      obtain ⟨rfl, rfl⟩ := h
                      simp only [List.length_cons]
                      omega
                  | true =>
                      cases l2 with
                      | nil => simp only [parseLenF] at h; exact absurd h (by simp [parseLenF])
                      | cons c l3 =>
                          cases c with
                          | false =>
                              simp only [parseLenF, Option.some.injEq, Prod.mk.injEq] at h
                              obtain ⟨rfl, rfl⟩ := h
                              simp only [List.length_cons]
                              omega
                          | true =>
                              simp only [parseLenF, Option.some.injEq, Prod.mk.injEq] at h
                              obtain ⟨rfl, rfl⟩ := h
                              simp only [List.length_cons]
                              omega
          | true =>
              cases l with
              | nil => simp only [parseLenF] at h; exact absurd h (by simp)
              | cons b l2 =>
                  cases b with
                  | false =>
                      simp only [parseLenF] at h
                      cases hc : parseLenF n l2 with
                      | none => simp only [hc] at h; exact absurd h (by simp)
                      | some q =>
                          obtain ⟨f0, k0⟩ := q
                          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
                          obtain ⟨rfl, rfl⟩ := h
                          have := ih hc
                          simp only [List.length_cons]
                          omega
                  | true =>
                      cases l2 with
                      | nil => simp only [parseLenF] at h; exact absurd h (by simp)
                      | cons c l3 =>
                          cases c with
                          | false =>
                              simp only [parseLenF] at h
                              cases hc : parseLenF n l3 with
                              | none => simp only [hc] at h; exact absurd h (by simp)
                              | some q =>
                                  obtain ⟨f1, k1⟩ := q
                                  simp only [hc, Option.some.injEq] at h
                                  cases hc2 : parseLenF n (l3.drop k1) with
                                  | none => simp only [hc2] at h; exact absurd h (by simp)
                                  | some q2 =>
                                      obtain ⟨f2, k2⟩ := q2
                                      simp only [hc2, Option.some.injEq, Prod.mk.injEq] at h
                                      obtain ⟨rfl, rfl⟩ := h
                                      have h1 := ih hc
                                      have h2 := ih hc2
                                      have h3 : (l3.drop k1).length + k1 = l3.length := by
                                        rw [List.length_drop]
                                        exact Nat.sub_add_cancel h1
                                      simp only [List.length_cons]
                                      omega
                          | true =>
                              simp only [parseLenF] at h
                              cases hc : parseLenF n l3 with
                              | none => simp only [hc] at h; exact absurd h (by simp)
                              | some q =>
                                  obtain ⟨f1, k1⟩ := q
                                  simp only [hc, Option.some.injEq] at h
                                  cases hc2 : parseLenF n (l3.drop k1) with
                                  | none => simp only [hc2] at h; exact absurd h (by simp)
                                  | some q2 =>
                                      obtain ⟨f2, k2⟩ := q2
                                      simp only [hc2, Option.some.injEq, Prod.mk.injEq] at h
                                      obtain ⟨rfl, rfl⟩ := h
                                      have h1 := ih hc
                                      have h2 := ih hc2
                                      have h3 : (l3.drop k1).length + k1 = l3.length := by
                                        rw [List.length_drop]
                                        exact Nat.sub_add_cancel h1
                                      simp only [List.length_cons]
                                      omega

/-- THE PARSE'S TAKE/APPEND STABILITY: taking at or beyond the consumed length
and appending trailing bits never changes a successful parse — the parse reads
only its consumed span. (U1's substrate; the append-stability special case is
`p = s.length`.) -/
theorem parseLenF_take_append_stable {fuel : Nat} :
    ∀ {s : List Bool} {f : Form} {L : Nat}, parseLenF fuel s = some (f, L) →
      ∀ {p : Nat}, L ≤ p → ∀ (x : List Bool),
        parseLenF fuel (s.take p ++ x) = some (f, L) := by
  induction fuel with
  | zero => intro s f L h; exact absurd h (by simp [parseLenF])
  | succ n ih =>
      intro s f L h p hp x
      cases s with
      | nil => simp only [parseLenF] at h; exact absurd h (by simp [parseLenF])
      | cons a l =>
          cases a with
          | false =>
              cases l with
              | nil => simp only [parseLenF] at h; exact absurd h (by simp [parseLenF])
              | cons b l2 =>
                  cases b with
                  | false =>
                      simp only [parseLenF] at h
                      cases h
                      cases p with
                      | zero => omega
                      | succ p' =>
                          cases p' with
                          | zero => omega
                          | succ p'' =>
                              have h1 : 0 < p'' + 2 := by omega
                              have h2 : 0 < p'' + 1 := by omega
                              simp only [List.take_cons h1, List.take_cons h2,
                                List.cons_append]
                              rfl
                  | true =>
                      cases l2 with
                      | nil => simp only [parseLenF] at h; exact absurd h (by simp [parseLenF])
                      | cons c l3 =>
                          cases c with
                          | false =>
                              simp only [parseLenF] at h
                              cases h
                              cases p with
                              | zero => omega
                              | succ p' =>
                                  cases p' with
                                  | zero => omega
                                  | succ p'' =>
                                      cases p'' with
                                      | zero => omega
                                      | succ p''' =>
                                          have h1 : 0 < p''' + 3 := by omega
                                          have h2 : 0 < p''' + 2 := by omega
                                          have h3 : 0 < p''' + 1 := by omega
                                          simp only [List.take_cons h1, List.take_cons h2,
                                            List.take_cons h3, List.cons_append]
                                          rfl
                          | true =>
                              simp only [parseLenF] at h
                              cases h
                              cases p with
                              | zero => omega
                              | succ p' =>
                                  cases p' with
                                  | zero => omega
                                  | succ p'' =>
                                      cases p'' with
                                      | zero => omega
                                      | succ p''' =>
                                          have h1 : 0 < p''' + 3 := by omega
                                          have h2 : 0 < p''' + 2 := by omega
                                          have h3 : 0 < p''' + 1 := by omega
                                          simp only [List.take_cons h1, List.take_cons h2,
                                            List.take_cons h3, List.cons_append]
                                          rfl
          | true =>
              cases l with
              | nil => simp only [parseLenF] at h; exact absurd h (by simp [parseLenF])
              | cons b l2 =>
                  cases b with
                  | false =>
                      simp only [parseLenF] at h
                      cases hc : parseLenF n l2 with
                      | none => simp only [hc] at h; exact absurd h (by simp [parseLenF])
                      | some q =>
                          obtain ⟨f0, k0⟩ := q
                          simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
                          obtain ⟨rfl, rfl⟩ := h
                          cases p with
                          | zero => omega
                          | succ p' =>
                              have h1 : 0 < p' + 1 := by omega
                              have h2c : 0 < p' := by omega
                              simp only [List.take_cons h1, List.take_cons h2c,
                                List.cons_append, Nat.add_sub_cancel]
                              simp only [parseLenF, ih hc (p := p' - 1) (by omega) x]
                  | true =>
                      cases l2 with
                      | nil => simp only [parseLenF] at h; exact absurd h (by simp [parseLenF])
                      | cons c l3 =>
                          cases c with
                          | false =>
                              simp only [parseLenF] at h
                              cases hc : parseLenF n l3 with
                              | none => simp only [hc] at h; exact absurd h (by simp [parseLenF])
                              | some q =>
                                  obtain ⟨f1, k1⟩ := q
                                  simp only [hc, Option.some.injEq] at h
                                  cases hc2 : parseLenF n (l3.drop k1) with
                                  | none => simp only [hc2] at h; exact absurd h (by simp [parseLenF])
                                  | some q2 =>
                                      obtain ⟨f2, k2⟩ := q2
                                      simp only [hc2, Option.some.injEq, Prod.mk.injEq] at h
                                      obtain ⟨rfl, rfl⟩ := h
                                      cases p with
                                      | zero => omega
                                      | succ p' =>
                                          cases p' with
                                          | zero => omega
                                          | succ p'' =>
                                              cases p'' with
                                              | zero => omega
                                              | succ p''' =>
                                                  have hA : 0 < p''' + 3 := by omega
                                                  have hB : 0 < p''' + 2 := by omega
                                                  have hC : 0 < p''' + 1 := by omega
                                                  have hk1p : k1 ≤ p''' := by
                                                    have := hp; omega
                                                  have hk1l : k1 ≤ l3.length :=
                                                    parseLenF_consumed_le hc
                                                  rw [List.take_cons hA, List.cons_append]
                                                  rw [show p''' + 3 - 1 = p''' + 2 from rfl]
                                                  rw [List.take_cons hB, List.cons_append]
                                                  rw [show p''' + 2 - 1 = p''' + 1 from rfl]
                                                  rw [List.take_cons hC, List.cons_append]
                                                  rw [show p''' + 1 - 1 = p''' from rfl]
                                                  have hK : k2 ≤ p''' - k1 := by
                                                    rw [Nat.le_sub_iff_add_le hk1p]
                                                    have := hp; omega
                                                  have hT := length_take_ge (l := l3)
                                                    (n := p''') (k := k1) hk1p hk1l
                                                  simp only [parseLenF,
                                                    ih hc (p := p''') hk1p x,
                                                    drop_append_of_le (l3.take p''') x k1
                                                      hT,
                                                    take_drop_take l3 p''' k1 hk1p,
                                                    ih hc2 (p := p''' - k1) hK x]
                          | true =>
                              simp only [parseLenF] at h
                              cases hc : parseLenF n l3 with
                              | none => simp only [hc] at h; exact absurd h (by simp [parseLenF])
                              | some q =>
                                  obtain ⟨f1, k1⟩ := q
                                  simp only [hc, Option.some.injEq] at h
                                  cases hc2 : parseLenF n (l3.drop k1) with
                                  | none => simp only [hc2] at h; exact absurd h (by simp [parseLenF])
                                  | some q2 =>
                                      obtain ⟨f2, k2⟩ := q2
                                      simp only [hc2, Option.some.injEq, Prod.mk.injEq] at h
                                      obtain ⟨rfl, rfl⟩ := h
                                      cases p with
                                      | zero => omega
                                      | succ p' =>
                                          cases p' with
                                          | zero => omega
                                          | succ p'' =>
                                              cases p'' with
                                              | zero => omega
                                              | succ p''' =>
                                                  have hA : 0 < p''' + 3 := by omega
                                                  have hB : 0 < p''' + 2 := by omega
                                                  have hC : 0 < p''' + 1 := by omega
                                                  have hk1p : k1 ≤ p''' := by
                                                    have := hp; omega
                                                  have hk1l : k1 ≤ l3.length :=
                                                    parseLenF_consumed_le hc
                                                  rw [List.take_cons hA, List.cons_append]
                                                  rw [show p''' + 3 - 1 = p''' + 2 from rfl]
                                                  rw [List.take_cons hB, List.cons_append]
                                                  rw [show p''' + 2 - 1 = p''' + 1 from rfl]
                                                  rw [List.take_cons hC, List.cons_append]
                                                  rw [show p''' + 1 - 1 = p''' from rfl]
                                                  have hK : k2 ≤ p''' - k1 := by
                                                    rw [Nat.le_sub_iff_add_le hk1p]
                                                    have := hp; omega
                                                  have hT := length_take_ge (l := l3)
                                                    (n := p''') (k := k1) hk1p hk1l
                                                  simp only [parseLenF,
                                                    ih hc (p := p''') hk1p x,
                                                    drop_append_of_le (l3.take p''') x k1
                                                      hT,
                                                    take_drop_take l3 p''' k1 hk1p,
                                                    ih hc2 (p := p''' - k1) hK x]

/-- The parse of an appended string is the parsed prefix's parse. -/
theorem parseLen_append (p : List Bool) (f : Form) (L : Nat)
    (h : parseLen p = some (f, L)) (rest : List Bool) :
    parseLen (p ++ rest) = some (f, L) := by
  show parseLenF (p ++ rest).length (p ++ rest) = _
  have h0 : parseLenF (p.length + rest.length) p = some (f, L) :=
    parseLenF_mono (by rw [parseLen] at h; exact h) (by omega)
  rw [show (p ++ rest).length = p.length + rest.length from by simp]
  have hle : L ≤ p.length := parseLenF_consumed_le (by rw [parseLen] at h; exact h)
  have hh := parseLenF_take_append_stable h0 hle rest
  rw [List.take_length] at hh
  exact hh

/-! ### §1' The commit lemmas (the greedy parse's head behavior, packaged) -/

theorem parseLen_commit_fls (rest : List Bool) :
    parseLen (false :: false :: rest) = some (Form.fls, 2) := by rfl

theorem parseLen_commit_va (rest : List Bool) :
    parseLen (false :: true :: false :: rest) = some (Form.va, 3) := by rfl

theorem parseLen_commit_vb (rest : List Bool) :
    parseLen (false :: true :: true :: rest) = some (Form.vb, 3) := by rfl

/-- THE NEG COMMIT: a `10`-headed string whose tail parses to `(f, k)` parses
to `¬f` at `k + 2` — the rest of the string trails. -/
theorem parseLen_commit_neg (w : List Bool) (f : Form) (k : Nat)
    (h : parseLen w = some (f, k)) :
    parseLen (true :: false :: w) = some (Form.neg f, k + 2) := by
  rw [parseLen]
  simp only [List.length_cons]
  rw [show w.length + 1 + 1 = w.length + 2 from rfl]
  have hw : parseLenF (w.length + 1) w = some (f, k) :=
    parseLenF_mono (by rw [parseLen] at h; exact h) (by omega)
  simp only [parseLenF, hw]

/-- THE CONJ COMMIT (the flat form): a `110`-headed string whose tail parses to
`(f, k)` and whose tail's remainder after `k` parses to `(g, m)` parses to
`f ∧ g` at `k + m + 3`. -/
theorem parseLen_commit_conj_drop (w : List Bool) (f g : Form) (k m : Nat)
    (h1 : parseLen w = some (f, k)) (h2 : parseLen (w.drop k) = some (g, m)) :
    parseLen (true :: true :: false :: w) = some (Form.conj f g, k + m + 3) := by
  rw [parseLen]
  simp only [List.length_cons]
  rw [show (w.length + 1 + 1) + 1 = w.length + 3 from rfl]
  have hk : k ≤ w.length := parseLenF_consumed_le (by rw [parseLen] at h1; exact h1)
  have hdl : (w.drop k).length + k = w.length := by
    rw [List.length_drop]; exact Nat.sub_add_cancel hk
  have hw1 : parseLenF (w.length + 2) w = some (f, k) :=
    parseLenF_mono (by rw [parseLen] at h1; exact h1) (by omega)
  have hw2 : parseLenF (w.length + 2) (w.drop k) = some (g, m) :=
    parseLenF_mono (by rw [parseLen] at h2; exact h2) (by have := hdl; omega)
  simp only [parseLenF, hw1, hw2]

/-- THE DISJ COMMIT (the flat form): the or-root's form. -/
theorem parseLen_commit_disj_drop (w : List Bool) (f g : Form) (k m : Nat)
    (h1 : parseLen w = some (f, k)) (h2 : parseLen (w.drop k) = some (g, m)) :
    parseLen (true :: true :: true :: w) = some (Form.disj f g, k + m + 3) := by
  rw [parseLen]
  simp only [List.length_cons]
  rw [show (w.length + 1 + 1) + 1 = w.length + 3 from rfl]
  have hk : k ≤ w.length := parseLenF_consumed_le (by rw [parseLen] at h1; exact h1)
  have hdl : (w.drop k).length + k = w.length := by
    rw [List.length_drop]; exact Nat.sub_add_cancel hk
  have hw1 : parseLenF (w.length + 2) w = some (f, k) :=
    parseLenF_mono (by rw [parseLen] at h1; exact h1) (by omega)
  have hw2 : parseLenF (w.length + 2) (w.drop k) = some (g, m) :=
    parseLenF_mono (by rw [parseLen] at h2; exact h2) (by have := hdl; omega)
  simp only [parseLenF, hw1, hw2]

theorem satOfBits_eq_satF (s : List Bool) (f : Form) (L : Nat)
    (h : parseLen s = some (f, L)) : satOfBits s = satF f := by
  rw [satOfBits, h]

/-- The SAT-witness extraction and introduction (the satF quantifier's two
directions, the renaming lemma's engine). -/
theorem satF_true_witness {f : Form} (h : satF f = true) : ∃ x y : Bool, evalF f x y = true := by
  rw [satF, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · rcases h1 with h1 | h1
    · rcases h1 with h1 | h1
      · exact ⟨false, false, h1⟩
      · exact ⟨false, true, h1⟩
    · exact ⟨true, false, h1⟩
  · exact ⟨true, true, h2⟩

theorem satF_true_intro {f : Form} {x y : Bool} (h : evalF f x y = true) : satF f = true := by
  cases x <;> cases y <;> simp only [satF, h, Bool.or_true, Bool.true_or]

theorem evalF_disj_left (f g : Form) (x y : Bool) (h : evalF f x y = true) :
    evalF (Form.disj f g) x y = true := by
  show evalF f x y || evalF g x y = true
  rw [h]
  simp

theorem evalF_disj_right (f g : Form) (x y : Bool) (h : evalF g x y = true) :
    evalF (Form.disj f g) x y = true := by
  show evalF f x y || evalF g x y = true
  rw [h]
  simp

theorem satF_disj_of_left (f g : Form) (h : satF f = true) : satF (Form.disj f g) = true := by
  obtain ⟨x, y, hx⟩ := satF_true_witness h
  exact satF_true_intro (evalF_disj_left f g x y hx)

theorem satF_disj_of_right (f g : Form) (h : satF g = true) : satF (Form.disj f g) = true := by
  obtain ⟨x, y, hx⟩ := satF_true_witness h
  exact satF_true_intro (evalF_disj_right f g x y hx)

/-- The `¬`-over-`F` head is SAT whatever trails. -/
theorem satOfBits_100F (r : List Bool) :
    satOfBits (true :: false :: false :: (false :: r)) = true := by rfl

/-- The `¬`-over-var head is SAT whatever trails. -/
theorem satOfBits_100V (b : Bool) (r : List Bool) :
    satOfBits (true :: false :: false :: (true :: b :: r)) = true := by
  cases b <;> rfl

/-! ### §2 The table layer: the seam's propagation lemmas at the FORM level -/

/-- The truth-table equality of two toy formulas (all four assignments). -/
def tableEq (f g : Form) : Prop := ∀ x y : Bool, evalF f x y = evalF g x y

theorem tableEq_refl (f : Form) : tableEq f f := fun _ _ => rfl

theorem tableEq_symm {f g : Form} (h : tableEq f g) : tableEq g f :=
  fun x y => (h x y).symm

theorem tableEq_trans {f g h' : Form} (h1 : tableEq f g) (h2 : tableEq g h') : tableEq f h' :=
  fun x y => (h1 x y).trans (h2 x y)

theorem tableEq_neg {f g : Form} (h : tableEq f g) : tableEq (Form.neg f) (Form.neg g) :=
  fun x y => by rw [evalF, evalF, h x y]

theorem satF_of_tableEq {f g : Form} (h : tableEq f g) : satF f = satF g := by
  simp only [satF]
  rw [h false false, h false true, h true false, h true true]

/-- P-NOT (the form level): table-equal formulas have equal satisfiability under
the negation — "the not's value is unchanged" (Run 904 §4's measured layer,
airtight). -/
theorem satF_neg_of_tableEq {f g : Form} (h : tableEq f g) :
    satF (Form.neg f) = satF (Form.neg g) := satF_of_tableEq (tableEq_neg h)

/-- The ¬-of-an-UNSAT formula is SAT (the shift lemma's engine: `satF f = false`
means f is false at ALL four assignments, so ¬f is true at all four). -/
theorem satF_neg_of_false {f : Form} (h : satF f = false) : satF (Form.neg f) = true := by
  simp only [satF, evalF] at h ⊢
  cases h1 : evalF f false false <;> cases h2 : evalF f false true <;>
    cases h3 : evalF f true false <;> cases h4 : evalF f true true
  · simp [h1, h2, h3, h4]
  all_goals
    rw [h1, h2, h3, h4] at h
    simp at h

/-- THE IDEMPOTENCE LEMMA (the seam's third uniform mechanism, at the form
level): identical children make ∧ and ∨ table-identical to the child itself —
`(f∧f) ≡ f ≡ (f∨f)` — the measured dominant P-not instance's engine. -/
theorem tableEq_conj_self (f : Form) : tableEq (Form.conj f f) f := fun x y => by
  rw [evalF]; cases hx : evalF f x y <;> rfl

theorem tableEq_disj_self (f : Form) : tableEq (Form.disj f f) f := fun x y => by
  rw [evalF]; cases hx : evalF f x y <;> rfl

theorem tableEq_conj_disj_self (f : Form) : tableEq (Form.conj f f) (Form.disj f f) :=
  tableEq_trans (tableEq_conj_self f) (tableEq_symm (tableEq_disj_self f))

/-- THE DOUBLE-NEGATION COLLAPSE: ¬¬f ≡ f (the even towers never enter as new
families — the record's banked parity law, at the table level). -/
theorem tableEq_neg_neg (f : Form) : tableEq (Form.neg (Form.neg f)) f := fun x y => by
  rw [evalF, evalF]; cases hx : evalF f x y <;> rfl

/-- The x0↔x1 renaming (the toy's two var atoms are interchangeable — U2s's
deep engine: the SAT quantifier is renaming-invariant). -/
def swapV : Form → Form
  | .fls => .fls
  | .va => .vb
  | .vb => .va
  | .neg f => .neg (swapV f)
  | .conj f g => .conj (swapV f) (swapV g)
  | .disj f g => .disj (swapV f) (swapV g)

theorem evalF_swapV (f : Form) (x y : Bool) : evalF (swapV f) x y = evalF f y x := by
  induction f with
  | fls => rfl
  | va => cases x <;> cases y <;> rfl
  | vb => cases x <;> cases y <;> rfl
  | neg g ih => rw [swapV, evalF, evalF, ih]
  | conj g h igh ihh => rw [swapV, evalF, evalF, igh, ihh]
  | disj g h igh ihh => rw [swapV, evalF, evalF, igh, ihh]

theorem satF_swapV (f : Form) : satF (swapV f) = satF f := by
  simp only [satF, evalF_swapV]
  cases h1 : evalF f false false <;> cases h2 : evalF f false true <;>
    cases h3 : evalF f true false <;> cases h4 : evalF f true true <;>
    simp [h1, h2, h3, h4]

/-- The ¬-tower: k iterated negations. -/
def tower : Nat → Form → Form
  | 0, f => f
  | n + 1, f => .neg (tower n f)

theorem evalF_tower_parity (n : Nat) (f : Form) (x y : Bool) :
    evalF (tower n f) x y = (if n % 2 = 0 then evalF f x y else !(evalF f x y)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [tower, evalF, ih]
      rcases Nat.mod_two_eq_zero_or_one n with hn | hn
      · have hp : (n + 1) % 2 = 1 := by omega
        rw [hn, hp]
        simp
      · have hp : (n + 1) % 2 = 0 := by omega
        rw [hn, hp]
        simp

/-- THE ODD ¬-CHAIN OVER F IS SAT (the U5chain engine's form): ¬^kF with k odd
evaluates to true at every assignment. -/
theorem evalF_tower_fls_odd (n : Nat) (hn : n % 2 = 1) (x y : Bool) :
    evalF (tower n Form.fls) x y = true := by
  rw [evalF_tower_parity, if_neg (by omega : ¬(n % 2 = 0))]
  rfl

theorem satF_tower_fls_odd (n : Nat) (hn : n % 2 = 1) : satF (tower n Form.fls) = true :=
  satF_true_intro (evalF_tower_fls_odd n hn false false)

/-! ### §3 THE KIT'S LEAN LANDING: the 8 accept-preservation lemmas

Each kit lemma is landed as a GENERAL theorem over the toy grammar in the form
the cap consumes: the detector's local pattern ⟹ the flipped string is ACCEPTED
(the position is non-contrastive). The Python ground truth verified each
statement 0-exceptions over ALL strings of its declared lengths
(`seamcov_ground_out.json`, checks `lemma_u6_flip0` ... `lemma_u1_trailing`).
-/

/-- The first three bits' shape, from the length and the `getElem!` hypotheses. -/
theorem shape3 {s : List Bool} {b0 b1 b2 : Bool} (hlen : 3 ≤ s.length)
    (h0 : s[0]! = b0) (h1 : s[1]! = b1) (h2 : s[2]! = b2) : ∃ r, s = b0 :: b1 :: b2 :: r := by
  cases s with
  | nil => simp at hlen
  | cons a l =>
      cases l with
      | nil => simp at hlen
      | cons c l2 =>
          cases l2 with
          | nil => simp at hlen
          | cons d l3 =>
              have e0 : (a :: c :: d :: l3)[0]! = a := rfl
              have e1 : (a :: c :: d :: l3)[1]! = c := rfl
              have e2 : (a :: c :: d :: l3)[2]! = d := rfl
              rw [e0] at h0
              rw [e1] at h1
              rw [e2] at h2
              subst h0; subst h1; subst h2
              exact ⟨l3, rfl⟩

/-- The first two bits' shape with a free third bit. -/
theorem shape3free {s : List Bool} {b0 b1 : Bool} (hlen : 3 ≤ s.length)
    (h0 : s[0]! = b0) (h1 : s[1]! = b1) : ∃ b r, s = b0 :: b1 :: b :: r := by
  cases s with
  | nil => simp at hlen
  | cons a l =>
      cases l with
      | nil => simp at hlen
      | cons c l2 =>
          cases l2 with
          | nil => simp at hlen
          | cons d l3 =>
              have e0 : (a :: c :: d :: l3)[0]! = a := rfl
              have e1 : (a :: c :: d :: l3)[1]! = c := rfl
              rw [e0] at h0
              rw [e1] at h1
              subst h0; subst h1
              exact ⟨d, l3, rfl⟩

/-- The first four bits' shape, from the length and the `getElem!` hypotheses. -/
theorem shape4 {s : List Bool} {b0 b1 b2 b3 : Bool} (hlen : 4 ≤ s.length)
    (h0 : s[0]! = b0) (h1 : s[1]! = b1) (h2 : s[2]! = b2) (h3 : s[3]! = b3) :
    ∃ r, s = b0 :: b1 :: b2 :: b3 :: r := by
  cases s with
  | nil => simp at hlen
  | cons a l =>
      cases l with
      | nil => simp at hlen
      | cons c l2 =>
          cases l2 with
          | nil => simp at hlen
          | cons d l3 =>
              cases l3 with
              | nil => simp at hlen
              | cons e l4 =>
                  have e0 : (a :: c :: d :: e :: l4)[0]! = a := rfl
                  have e1 : (a :: c :: d :: e :: l4)[1]! = c := rfl
                  have e2 : (a :: c :: d :: e :: l4)[2]! = d := rfl
                  have e3 : (a :: c :: d :: e :: l4)[3]! = e := rfl
                  rw [e0] at h0
                  rw [e1] at h1
                  rw [e2] at h2
                  rw [e3] at h3
                  subst h0; subst h1; subst h2; subst h3
                  exact ⟨l4, rfl⟩

/-- **U1 trailing-blind**: the parse reads only `s[:L]`; any trailing position
`p ≥ L` flips nothing the parse reads, so the value is unchanged. (Ground
truth: 3,368 instances, 0 exceptions.) -/
theorem u1_trailing (s : List Bool) (f : Form) (L p : Nat)
    (h : parseLen s = some (f, L)) (hp : p < s.length) (hL : L ≤ p) :
    satOfBits (flipAt s p) = satOfBits s := by
  have hdec := flipAt_decomp s p hp
  have hlen : (s.take p ++ [!(s[p]!)] ++ s.drop (p + 1)).length = s.length := by
    rw [List.length_append, List.length_append, List.length_singleton,
      List.length_take, List.length_drop]
    omega
  have e : parseLenF s.length ((s.take p ++ [!(s[p]!)] ++ s.drop (p + 1)))
      = some (f, L) := by
    rw [List.append_assoc]
    exact parseLenF_take_append_stable (by rw [parseLen] at h; exact h) hL
      ([!(s[p]!)] ++ s.drop (p + 1))
  have h2 : parseLenF s.length s = some (f, L) := by rw [parseLen] at h; exact h
  rw [hdec, satOfBits, parseLen, hlen]
  rw [e]
  rw [satOfBits, parseLen, h2]

/-- **U2s single-var exchange** (the head form): a string headed by a var atom
flips its third bit into the twin var — both atoms SAT. (Ground truth: 254
instances, 0 exceptions; the deep form's engine is `satF_swapV`.) -/
theorem u2s_flip2 (s : List Bool) (h2 : 3 ≤ s.length)
    (h0 : s[0]! = false) (h1 : s[1]! = true) : satOfBits (flipAt s 2) = true := by
  obtain ⟨b, r, rfl⟩ := shape3free h2 h0 h1
  cases b <;> rfl

/-- **U3 root-not truncation** (the general form): a `10`-headed string whose
child starts `1` flips the child's first bit into a `00`/`01`-head — the child
re-parses to F or a var, both SAT under the ¬. (Ground truth: 124 instances,
0 exceptions.) -/
theorem u3_flip2 (s : List Bool) (h5 : 5 ≤ s.length)
    (h0 : s[0]! = true) (h1 : s[1]! = false) (h2 : s[2]! = true) :
    satOfBits (flipAt s 2) = true := by
  obtain ⟨r, rfl⟩ := shape3 (by have := h5; omega) h0 h1 h2
  have hlen : 2 ≤ r.length := by
    have := h5
    simp only [List.length_cons] at this
    omega
  cases r with
  | nil => simp at hlen
  | cons c r' =>
      cases c with
      | false => simp [flipAt]; exact satOfBits_100F r'
      | true =>
          cases r' with
          | nil => simp at hlen
          | cons b r'' => simp [flipAt]; exact satOfBits_100V b r''

/-- **U4 root-not var-trunc**: a `1001`-headed string flips the var's middle
bit into `00` = F — ¬F, SAT. (Ground truth: 63 instances, 0 exceptions.) -/
theorem u4_flip3 (s : List Bool) (h4 : 4 ≤ s.length)
    (h0 : s[0]! = true) (h1 : s[1]! = false) (h2 : s[2]! = false) (h3 : s[3]! = true) :
    satOfBits (flipAt s 3) = true := by
  obtain ⟨r, rfl⟩ := shape4 h4 h0 h1 h2 h3
  simp [flipAt]; exact satOfBits_100F r

/-- **U8 F-leaf var-coalesce**: a `1000`-headed string (¬F) at length ≥ 5 flips
the F leaf's second bit into `01`+pad = a var atom — ¬x, SAT. (Ground truth:
62 instances, 0 exceptions; the n = 4 unconditioned form is the banked
refutation, decided as the boundary below.) -/
theorem u8_flip3 (s : List Bool) (h5 : 5 ≤ s.length)
    (h0 : s[0]! = true) (h1 : s[1]! = false) (h2 : s[2]! = false) (h3 : s[3]! = false) :
    satOfBits (flipAt s 3) = true := by
  obtain ⟨r, rfl⟩ := shape4 (by have := h5; omega) h0 h1 h2 h3
  cases r with
  | nil => exact absurd h5 (by simp)
  | cons b r' => simp [flipAt]; exact satOfBits_100V b r'

/-- **U6 root kind-swap** (the general form): a string whose head is `11?`
(and- or or-rooted) flips bit 0 into `01?` = a var atom — SAT. (Ground truth:
254 instances, 0 exceptions.) -/
theorem u6_flip0 (s : List Bool) (h3 : 3 ≤ s.length)
    (h0 : s[0]! = true) (h1 : s[1]! = true) : satOfBits (flipAt s 0) = true := by
  obtain ⟨b, r, rfl⟩ := shape3free h3 h0 h1
  cases b <;> rfl

/-- **U10 and-root 2nd-bit** (the general form): an and-rooted string (`110`
head) at length ≥ 5 flips bit 1 into `100` — the child re-parses to F or a var,
both SAT under the ¬. (Ground truth: 124 instances, 0 exceptions.) -/
theorem u10_flip1 (s : List Bool) (h5 : 5 ≤ s.length)
    (h0 : s[0]! = true) (h1 : s[1]! = true) (h2 : s[2]! = false) :
    satOfBits (flipAt s 1) = true := by
  obtain ⟨r, rfl⟩ := shape3 (by have := h5; omega) h0 h1 h2
  have hlen : 2 ≤ r.length := by
    have := h5
    simp only [List.length_cons] at this
    omega
  cases r with
  | nil => simp at hlen
  | cons c r' =>
      cases c with
      | false => simp [flipAt]; exact satOfBits_100F r'
      | true =>
          cases r' with
          | nil => simp at hlen
          | cons b r'' => simp [flipAt]; exact satOfBits_100V b r''

/-- **U5chain odd ¬-chain phase swap** (the general form): a string headed
`101010` (three `10` phases = the odd ¬-chain's front) whose tail after 6 bits
parses flips bit 1 into `111` — the root re-phases into an or whose first child
is the var atom `010` and whose second child is the tail's own parse — SAT (the
var child). (Ground truth: 5 instances, 0 exceptions.) -/
theorem u5chain_flip1 (s : List Bool)
    (h6 : s.take 6 = [true, false, true, false, true, false])
    (hp : ∃ g m, parseLen (s.drop 6) = some (g, m)) :
    satOfBits (flipAt s 1) = true := by
  obtain ⟨s1, rfl, ht1⟩ := take_cons_inv h6
  obtain ⟨s2, rfl, ht2⟩ := take_cons_inv ht1
  obtain ⟨s3, rfl, ht3⟩ := take_cons_inv ht2
  obtain ⟨s4, rfl, ht4⟩ := take_cons_inv ht3
  obtain ⟨s5, rfl, ht5⟩ := take_cons_inv ht4
  obtain ⟨r, rfl, ht6⟩ := take_cons_inv ht5
  obtain ⟨g, m, hgm⟩ := hp
  have hgm' : parseLen r = some (g, m) := hgm
  rw [show
    (flipAt (true :: false :: true :: false :: true :: false :: r) 1 : List Bool)
      = true :: true :: true :: (([false, true, false] : List Bool) ++ r) from rfl,
    satOfBits,
    parseLen_commit_disj_drop (([false, true, false] : List Bool) ++ r) Form.va g 3 m
      (by rfl) hgm']
  exact satF_disj_of_left _ _ (by rfl)

/-! ### §4 THE SEAM: the propagation layer + the shift family (general lemmas) -/

/-- **P-or, the string level** (the seam's propagation lemma through ∨): an
or-rooted carrier whose first child is an exact-fit formula — a flip inside the
child's span that preserves the child's exact-fit parse propagates: the flipped
parent is still accepted whenever a child is SAT. (Ground truth:
`lemma_por_flip`, 0 exceptions.) -/
theorem por_flip (w1 w2 : List Bool) (j : Nat) (f' g : Form) (k m : Nat)
    (h1' : parseLen (flipAt w1 j) = some (f', k)) (hk' : k = (flipAt w1 j).length)
    (h2 : parseLen w2 = some (g, m)) (hsat : satF f' = true ∨ satF g = true) :
    satOfBits (([true, true, true] : List Bool) ++ flipAt w1 j ++ w2) = true := by
  have hw : parseLen (flipAt w1 j ++ w2) = some (f', k) := parseLen_append _ _ _ h1' w2
  have hdrop : ((flipAt w1 j ++ w2).drop k) = w2 := by
    rw [hk', drop_append_of_le _ _ _ (by omega), List.drop_length, List.nil_append]
  have h2' : parseLen ((flipAt w1 j ++ w2).drop k) = some (g, m) := by rw [← hdrop] at h2; exact h2
  have e := parseLen_commit_disj_drop (flipAt w1 j ++ w2) f' g k m hw h2'
  rw [show
    ((([true, true, true] : List Bool) ++ flipAt w1 j ++ w2 : List Bool))
      = true :: true :: true :: (flipAt w1 j ++ w2) from rfl,
    satOfBits, e]
  rcases hsat with h | h
  · exact satF_disj_of_left _ _ h
  · exact satF_disj_of_right _ _ h

/-- **P-not, the string level** (the seam's propagation lemma through ¬): a
¬-rooted carrier whose child's flip preserves the child's truth TABLE keeps the
carrier's value — the not's value is unchanged (length-free: the flip may
change the child's consumed length; the rest trails). (Ground truth:
`lemma_pnot_flip`, 0 exceptions.) -/
theorem pnot_flip (w w' rest : List Bool) (f f' : Form) (k k' : Nat)
    (h : parseLen w = some (f, k)) (h' : parseLen w' = some (f', k'))
    (htab : tableEq f f') :
    satOfBits (([true, false] : List Bool) ++ w' ++ rest)
      = satOfBits (([true, false] : List Bool) ++ w ++ rest) := by
  have e1 : parseLen (true :: false :: (w' ++ rest)) = some (Form.neg f', k' + 2) :=
    parseLen_commit_neg _ _ _ (parseLen_append _ _ _ h' rest)
  have e2 : parseLen (true :: false :: (w ++ rest)) = some (Form.neg f, k + 2) :=
    parseLen_commit_neg _ _ _ (parseLen_append _ _ _ h rest)
  rw [show
    ((([true, false] : List Bool) ++ w' ++ rest : List Bool))
      = true :: false :: (w' ++ rest) from rfl,
    show
    ((([true, false] : List Bool) ++ w ++ rest : List Bool))
      = true :: false :: (w ++ rest) from rfl,
    satOfBits, satOfBits, e1, e2]
  exact satF_of_tableEq (tableEq_symm (tableEq_neg htab))

/-- **THE SHIFT FAMILY's representative 1 — the or→¬ root re-composition**: a
`11`-headed string whose tail after 2 bits parses to an UNSAT formula flips bit
1 into `10` — the root re-composes into ¬ over the same span, SAT because the
re-composed child is UNSAT. This is the base case `111100000`'s second witness
(`O(¬F,F) → ¬A(F,F)`, the banked shift_same). (Ground truth:
`lemma_shift_or_to_not`, 68 instances, 0 exceptions.) -/
theorem shift_or_to_not (s : List Bool) (f : Form) (k : Nat)
    (h0 : s[0]! = true) (h1 : s[1]! = true)
    (hp : parseLen (s.drop 2) = some (f, k)) (hu : satF f = false) :
    satOfBits (flipAt s 1) = true := by
  obtain ⟨r, rfl⟩ : ∃ r, s = true :: true :: r := by
    cases s with
    | nil => exact absurd h0 (by simp)
    | cons a l =>
        cases a with
        | false => exact absurd h0 (by simp)
        | true =>
            cases l with
            | nil => exact absurd h1 (by simp)
            | cons b l2 =>
                cases b with
                | false => exact absurd h1 (by simp)
                | true => exact ⟨l2, rfl⟩
  have hdrop : (true :: true :: r).drop 2 = r := rfl
  rw [hdrop] at hp
  rw [show
    (flipAt (true :: true :: r) 1 : List Bool) = true :: false :: r from rfl,
    satOfBits, parseLen_commit_neg r f k hp]
  exact satF_neg_of_false hu

/-- **THE SHIFT FAMILY's representative 2 — the ¬→∧ root re-composition**: a
`100`-headed string whose tail after 3 bits splits into two children sharing a
satisfying assignment flips bit 1 into `110` — the root re-composes into ∧ over
the same spans, SAT at the shared witness. (Ground truth:
`lemma_shift_not_to_and`, 0 exceptions.) -/
theorem shift_not_to_and (s : List Bool) (f g : Form) (k m : Nat)
    (h0 : s[0]! = true) (h1 : s[1]! = false) (h2 : s[2]! = false)
    (hp1 : parseLen (s.drop 3) = some (f, k))
    (hp2 : parseLen ((s.drop 3).drop k) = some (g, m))
    (hwit : ∃ x y : Bool, evalF f x y = true ∧ evalF g x y = true) :
    satOfBits (flipAt s 1) = true := by
  have h3len : 3 ≤ s.length := by
    have hc : ¬(s.length ≤ 3) := by
      intro hc
      rw [List.drop_eq_nil_iff.mpr hc] at hp1
      exact absurd hp1 (by simp [parseLen, parseLenF])
    omega
  obtain ⟨r, rfl⟩ := shape3 h3len h0 h1 h2
  have hdrop : (true :: false :: false :: r).drop 3 = r := rfl
  rw [hdrop] at hp1 hp2
  rw [show
    (flipAt (true :: false :: false :: r) 1 : List Bool)
      = true :: true :: false :: r from rfl,
    satOfBits, parseLen_commit_conj_drop r f g k m hp1 hp2]
  obtain ⟨x, y, hx, hy⟩ := hwit
  exact satF_true_intro (by rw [evalF, hx, hy]; rfl)

/-! ### §5 THE COVERAGE MACHINERY: the counting and the cap -/

/-- A position is CONTRASTIVE for `s` iff its one-bit flip rejects (the banked
keying, verbatim). -/
def contrastiveAt (s : List Bool) (p : Nat) : Bool := !satOfBits (flipAt s p)

/-- The contrastive count |I(s)| (the banked census's per-carrier quantity). -/
def contrastiveCount (s : List Bool) : Nat :=
  ((Finset.range s.length).filter (fun p : Nat => contrastiveAt s p = true)).card

/-- THE COUNTING LEMMA (the cap's arithmetic core): two distinct
non-contrastive positions force |I(s)| + 2 ≤ n. -/
theorem count_le_of_two_nc (s : List Bool) (p q : Nat) (hp : p < s.length)
    (hq : q < s.length) (hne : p ≠ q) (hncp : contrastiveAt s p = false)
    (hncq : contrastiveAt s q = false) :
    contrastiveCount s + 2 ≤ s.length := by
  have hpart := Finset.card_filter_add_card_filter_not
    (p := fun x : Nat => contrastiveAt s x = true) (s := Finset.range s.length)
  beta_reduce at hpart
  have hmem : 2 ≤ ((Finset.range s.length).filter
      (fun x : Nat => ¬(contrastiveAt s x = true))).card := by
    have hsub : {p, q} ⊆ (Finset.range s.length).filter
        (fun x : Nat => ¬(contrastiveAt s x = true)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_range] at hx ⊢
      rcases hx with rfl | rfl
      · simp [hncp, hp]
      · simp [hncq, hq]
    have h2card : Finset.card ({p, q} : Finset Nat) = 2 := Finset.card_pair_eq_two_iff.mpr hne
    have hc2 : 2 ≤ ((Finset.range s.length).filter
        (fun x : Nat => ¬(contrastiveAt s x = true))).card := by
      have h1c := Finset.card_le_card hsub
      rw [h2card] at h1c
      exact h1c
    exact hc2
  have hr : ((Finset.range s.length).filter
      (fun x : Nat => contrastiveAt s x = true)).card = contrastiveCount s := rfl
  have hcr : (Finset.range s.length).card = s.length := by simp
  omega

/-- THE CARRY PREDICATE: a string is carried when two distinct positions are
non-contrastive — the kit-or-seam carry's conclusion. -/
def Carried (s : List Bool) : Prop :=
  ∃ p q : Nat, p < s.length ∧ q < s.length ∧ p ≠ q ∧
    contrastiveAt s p = false ∧ contrastiveAt s q = false

/-- THE CAP, per width: maxI(n) ≤ n − 2 in its per-carrier form. -/
def capHolds (n : Nat) : Prop :=
  ∀ s : List Bool, s.length = n → satOfBits s = true → contrastiveCount s + 2 ≤ s.length

/-- **THE FULL COVERAGE IMPLICATION (the capstone's general form)**: if every
accepted carrier of width n is carried by the kit-or-seam layer (the carry
hypothesis — discharged IN LEAN at the window below, and by the per-class
general carries above), then the cap holds at n: maxI(n) ≤ n − 2. This is the
theorem for EVERY n; the carry is the coverage content. -/
theorem coverage_full (n : Nat)
    (hcarry : ∀ s : List Bool, s.length = n → satOfBits s = true → Carried s) :
    capHolds n := by
  intro s hlen hacc
  obtain ⟨p, q, hp, hq, hne, h1, h2⟩ := hcarry s hlen hacc
  exact count_le_of_two_nc s p q hp hq hne h1 h2

/-- The general form over all n ≥ 5. -/
theorem coverage_full_general
    (hcarry : ∀ (n : Nat) (s : List Bool), 5 ≤ n → s.length = n → satOfBits s = true →
      Carried s) :
    ∀ n : Nat, 5 ≤ n → capHolds n := fun n hn => coverage_full n (fun s h1 h2 => hcarry n s hn h1 h2)

/-! ### §5' The head-case trichotomy and the per-class general carries

The coverage case analysis's PROVEN half: every accepted string's head is one of
four classes; each class's kit witnesses are derived generally. The two classes
the kit closes to two witnesses (and-root, var-root) and the odd ¬-chains are
CLOSED; the or/not-rooted composites' second witness is the seam's staged
obligation (`SeamObligation`). -/

/-- Every accepted string's head is a var atom, a ¬-root, an and-root, or an
or-root — the head-case trichotomy (the case table's first cut; the `00` head
parses to F and rejects). -/
theorem accepted_head_cases (s : List Bool) (h : satOfBits s = true) :
    (∃ r : List Bool, s = false :: true :: r)
    ∨ (∃ r : List Bool, s = true :: false :: r)
    ∨ (∃ r : List Bool, s = true :: true :: false :: r)
    ∨ (∃ r : List Bool, s = true :: true :: true :: r) := by
  cases s with
  | nil => simp [satOfBits, parseLen, parseLenF] at h
  | cons a l =>
      cases a with
      | false =>
          cases l with
          | nil => simp [satOfBits, parseLen, parseLenF] at h
          | cons b l2 =>
              cases b with
              | false =>
                  rw [satOfBits, parseLen_commit_fls] at h
                  simp [satF, evalF] at h
              | true => exact Or.inl ⟨l2, rfl⟩
      | true =>
          cases l with
          | nil => simp [satOfBits, parseLen, parseLenF] at h
          | cons b l2 =>
              cases b with
              | false => exact Or.inr (Or.inl ⟨l2, rfl⟩)
              | true =>
                  cases l2 with
                  | nil => simp [satOfBits, parseLen, parseLenF] at h
                  | cons c l3 =>
                      cases c with
                      | false => exact Or.inr (Or.inr (Or.inl ⟨l3, rfl⟩))
                      | true => exact Or.inr (Or.inr (Or.inr ⟨l3, rfl⟩))

/-- The and-root class is CLOSED by the kit's pair: U6 at bit 0 and U10 at bit
1 — two independent, position-disjoint witnesses (the kit's own territory, the
scaled regime's ceiling-makers' class). -/
theorem carry_and_root (s : List Bool) (h5 : 5 ≤ s.length)
    (h0 : s[0]! = true) (h1 : s[1]! = true) (h2 : s[2]! = false) : Carried s := by
  refine ⟨0, 1, ?_, ?_, ?_, ?_, ?_⟩
  · have := h5; omega
  · have := h5; omega
  · intro hh; omega
  · have hw := u6_flip0 s (by have := h5; omega) h0 h1
    simp only [contrastiveAt, hw, Bool.not_true]
  · have hw := u10_flip1 s (by have := h5; omega) h0 h1 h2
    simp only [contrastiveAt, hw, Bool.not_true]

/-- The var-root class is CLOSED: U2s at bit 2 plus the trailing witnesses
(the var atom consumes 3; a var-rooted carrier at n ≥ 5 has ≥ 2 trailing
positions, each U1-slack). -/
theorem carry_var_root (s : List Bool) (h5 : 5 ≤ s.length)
    (h0 : s[0]! = false) (h1 : s[1]! = true) : Carried s := by
  obtain ⟨b, r, rfl⟩ := shape3free (by have := h5; omega) h0 h1
  have hval : satOfBits (false :: true :: b :: r) = true := by cases b <;> rfl
  refine ⟨2, 3, ?_, ?_, ?_, ?_, ?_⟩
  · have := h5; omega
  · have := h5; omega
  · intro hh; omega
  · have hw := u2s_flip2 (false :: true :: b :: r) (by omega) rfl rfl
    simp only [contrastiveAt, hw, Bool.not_true]
  · have hparse : parseLen (false :: true :: b :: r)
        = some ((if b then Form.vb else Form.va), 3) := by cases b <;> rfl
    have hval2 : satOfBits (flipAt (false :: true :: b :: r) 3) = true := by
      have h2 := u1_trailing (false :: true :: b :: r)
        (if b then Form.vb else Form.va) 3 3 hparse
        (by have := h5; omega) (by omega)
      rw [hval] at h2
      exact h2
    simp only [contrastiveAt, hval2, hval, Bool.not_true]

/-- The odd ¬-chain class is CLOSED: U5chain at bit 1 plus U3 at bit 2 (the
chain's phase front is exactly the `101010` head). -/
theorem carry_not_odd_chain (s : List Bool) (h8 : 8 ≤ s.length)
    (h6 : s.take 6 = [true, false, true, false, true, false])
    (hp : ∃ g m, parseLen (s.drop 6) = some (g, m)) : Carried s := by
  obtain ⟨s1, rfl, ht1⟩ := take_cons_inv h6
  obtain ⟨s2, rfl, ht2⟩ := take_cons_inv ht1
  obtain ⟨s3, rfl, ht3⟩ := take_cons_inv ht2
  obtain ⟨s4, rfl, ht4⟩ := take_cons_inv ht3
  obtain ⟨s5, rfl, ht5⟩ := take_cons_inv ht4
  obtain ⟨r, rfl, ht6⟩ := take_cons_inv ht5
  refine ⟨1, 2, ?_, ?_, ?_, ?_, ?_⟩
  · have := h8; omega
  · have := h8; omega
  · intro hh; omega
  · have hw := u5chain_flip1 (true :: false :: true :: false :: true :: false :: r)
      rfl hp
    simp only [contrastiveAt, hw, Bool.not_true]
  · have hw := u3_flip2 (true :: false :: true :: false :: true :: false :: r)
      (by have := h8; omega) rfl rfl rfl
    simp only [contrastiveAt, hw, Bool.not_true]

/-- The ¬-root's first witness (the kit's U3 detector: child starts `1`) — the
second witness for the composite children is the seam's obligation. -/
theorem nc_not_root_first (s : List Bool) (h5 : 5 ≤ s.length)
    (h0 : s[0]! = true) (h1 : s[1]! = false) (h2 : s[2]! = true) :
    contrastiveAt s 2 = false := by
  have hw := u3_flip2 s h5 h0 h1 h2
  simp only [contrastiveAt, hw, Bool.not_true]

/-- The ¬-root's F-leaf witnesses (U4 / U8's detectors). -/
theorem nc_not_f_var (s : List Bool) (h4 : 4 ≤ s.length)
    (h0 : s[0]! = true) (h1 : s[1]! = false) (h2 : s[2]! = false) (h3 : s[3]! = true) :
    contrastiveAt s 3 = false := by
  have hw := u4_flip3 s h4 h0 h1 h2 h3
  simp only [contrastiveAt, hw, Bool.not_true]

theorem nc_not_f_coalesce (s : List Bool) (h5 : 5 ≤ s.length)
    (h0 : s[0]! = true) (h1 : s[1]! = false) (h2 : s[2]! = false) (h3 : s[3]! = false) :
    contrastiveAt s 3 = false := by
  have hw := u8_flip3 s h5 h0 h1 h2 h3
  simp only [contrastiveAt, hw, Bool.not_true]

/-- The or-root's first witness (U6's detector). -/
theorem nc_or_root_first (s : List Bool) (h3 : 3 ≤ s.length)
    (h0 : s[0]! = true) (h1 : s[1]! = true) : contrastiveAt s 0 = false := by
  have hw := u6_flip0 s h3 h0 h1
  simp only [contrastiveAt, hw, Bool.not_true]

/-! ### §6 THE WINDOW CAPSTONE: the full census at 5..9, decided -/

/-- All bit strings of length n (the census's population, enumerated). -/
def allBitstr : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBitstr n).flatMap (fun t => [true :: t, false :: t])

theorem mem_allBitstr : ∀ {n : Nat} {s : List Bool}, s ∈ allBitstr n ↔ s.length = n := by
  intro n
  induction n with
  | zero => intro s; simp [allBitstr]
  | succ n ih =>
      intro s
      simp only [allBitstr, List.mem_flatMap, ih, List.mem_cons, List.length_cons,
        Nat.succ_eq_add_one]
      constructor
      · rintro ⟨t, ht, hmem⟩
        rcases hmem with hmem | hmem
        · rw [hmem]; simp [ht]
        · rcases hmem with hmem | hmem
          · rw [hmem]; simp [ht]
          · simp at hmem
      · intro h
        cases s with
        | nil => simp at h
        | cons a l =>
            have hl : l.length = n := by simpa using h
            exact ⟨l, hl, by cases a <;> simp⟩

/-- The window check: no accepted string of width n violates the cap (the
census's per-width verdict as a Bool, kernel-evaluable). -/
def windowCheck (n : Nat) : Bool :=
  (allBitstr n).all
    (fun s => decide (satOfBits s = true → contrastiveCount s + 2 ≤ s.length))

theorem capHolds_of_windowCheck {n : Nat} (h : windowCheck n = true) : capHolds n := by
  intro s hlen hacc
  have hmem : s ∈ allBitstr n := mem_allBitstr.mpr hlen
  have hall := List.all_eq_true.mp h s hmem
  rw [decide_eq_true_iff] at hall
  exact hall hacc

/-- THE WINDOW: the full census at 5..9 — every accepted carrier has ≥ 2
non-contrastive positions (the cap holds), kernel-decided over all 2^5..2^9
strings. This is the FULL COVERAGE THEOREM at the supply's 5..9 band: the kit's
carriers and the seam's residual carriers (8 at n = 9) alike. -/
theorem windowCheck_5 : windowCheck 5 = true := by decide
theorem windowCheck_6 : windowCheck 6 = true := by decide
theorem windowCheck_7 : windowCheck 7 = true := by decide
theorem windowCheck_8 : windowCheck 8 = true := by decide
theorem windowCheck_9 : windowCheck 9 = true := by decide

/-- THE FULL COVERAGE THEOREM (the window form): the cap holds at every banked
window width 5..9 — the coverage law's gap CLOSED at the band where the seam
ceiling-makers live (the base case `111100000` at 9 is inside this theorem,
carried by the general lemmas' instances plus the census). -/
theorem full_coverage_window :
    capHolds 5 ∧ capHolds 6 ∧ capHolds 7 ∧ capHolds 8 ∧ capHolds 9 :=
  ⟨capHolds_of_windowCheck windowCheck_5, capHolds_of_windowCheck windowCheck_6,
    capHolds_of_windowCheck windowCheck_7, capHolds_of_windowCheck windowCheck_8,
    capHolds_of_windowCheck windowCheck_9⟩

/-- THE BOUNDARY (the corrected form's refuter, decided): the unqualified cap
dies at 3 and 4 — `010`/`011` carry |I| = 2 = n−1 at 3 and `1000` carries
|I| = 4 = n at 4, the named boundary witnesses (Q61 §1's falsifiers). -/
theorem windowCheck_3 : windowCheck 3 = false := by decide
theorem windowCheck_4 : windowCheck 4 = false := by decide

def z3a : List Bool := [false, true, false]
def z3b : List Bool := [false, true, true]
def z4 : List Bool := [true, false, false, false]

theorem boundary_3 : contrastiveCount z3a = 2 ∧ z3a.length = 3 ∧ satOfBits z3a = true
    ∧ contrastiveCount z3b = 2 ∧ z3b.length = 3 ∧ satOfBits z3b = true := by
  refine ⟨?_, rfl, rfl, ?_, rfl, rfl⟩ <;> rfl

theorem boundary_4 : contrastiveCount z4 = 4 ∧ z4.length = 4 ∧ satOfBits z4 = true := by
  refine ⟨?_, rfl, rfl⟩ <;> rfl

theorem boundary_not_capHolds_3 : ¬ capHolds 3 := by
  intro hcap
  have h := hcap z3a rfl (by rfl)
  have hI : contrastiveCount z3a = 2 := by rfl
  have hL : z3a.length = 3 := rfl
  omega

theorem boundary_not_capHolds_4 : ¬ capHolds 4 := by
  intro hcap
  have h := hcap z4 rfl (by rfl)
  have hI : contrastiveCount z4 = 4 := by rfl
  have hL : z4.length = 4 := rfl
  omega

/-! ### §6' The residual predicate and the seam ceiling-maker's named instance -/

/-- The var count of a toy formula. -/
def varCount : Form → Nat
  | .fls => 0
  | .va => 1
  | .vb => 1
  | .neg f => varCount f
  | .conj f g => varCount f + varCount g
  | .disj f g => varCount f + varCount g

/-- The ¬-tower depth over F (none if the formula is not a ¬-chain over F). -/
def negTowerDepth : Form → Option Nat
  | .fls => some 0
  | .neg f => (negTowerDepth f).map (· + 1)
  | _ => none

/-- The odd ¬-chain over F with k odd ≥ 3 (the kit's U5chain territory). -/
def oddFChain (f : Form) : Bool :=
  match negTowerDepth f with
  | some k => decide (k % 2 = 1 ∧ 3 ≤ k)
  | none => false

/-- The residual's tree shape: root in {or, not}, var-count ≠ 1, no odd ¬-chain
(Run 904's exact coverage-law predicate, tree side). -/
def residualTree (f : Form) : Bool :=
  (match f with
    | .disj _ _ => true
    | .neg _ => true
    | _ => false)
    && decide (varCount f ≠ 1) && !oddFChain f

/-- The residual's carrier predicate: exact fit AND the tree shape (Run 904's
coverage law's excluded class, as a string predicate). -/
def residualPred (s : List Bool) : Bool :=
  match parseLen s with
  | some (f, L) => decide (L = s.length) && residualTree f
  | none => false

/-- THE SEAM CEILING-MAKER (the base case, the theorem's tightness frontier):
`111100000` = O(¬F, F), exact fit at 9, |I| = 7 = maxI(9), the census's only
max carrier at 9 (n_at_maxI = 1). -/
def seamZ : List Bool := [true, true, true, true, false, false, false, false, false]

theorem seamZ_parse : parseLen seamZ = some (Form.disj (Form.neg Form.fls) Form.fls, 9) := by
  rfl

theorem seamZ_accepted : satOfBits seamZ = true := by rfl

theorem seamZ_residual : residualPred seamZ = true := by rfl

theorem seamZ_count : contrastiveCount seamZ = 7 := by rfl

/-- The seam ceiling-maker's FIRST witness, by the general U6 (the kit's own
territory: the root kind-swap at bit 0 → `011` = x1). -/
theorem seamZ_witness0 : satOfBits (flipAt seamZ 0) = true :=
  u6_flip0 seamZ (by decide) rfl rfl

theorem seamZ_first_nc : contrastiveAt seamZ 0 = false := by
  simp only [contrastiveAt, seamZ_witness0, Bool.not_true]

/-- The seam ceiling-maker's SECOND witness, by the general shift lemma (the
root re-composition `O(¬F,F) → ¬A(F,F)`: the tail after 2 bits parses to
A(F, F), unsat; the flip turns the or-root into ¬ over it). This is the 693
shifts' named base-case instance, derived from the GENERAL lemma. -/
theorem seamZ_drop2 : parseLen (seamZ.drop 2) = some (Form.conj Form.fls Form.fls, 7) := by
  rfl

theorem seamZ_witness1 : satOfBits (flipAt seamZ 1) = true :=
  shift_or_to_not seamZ (Form.conj Form.fls Form.fls) 7 rfl rfl seamZ_drop2 (by rfl)

theorem seamZ_second_nc : contrastiveAt seamZ 1 = false := by
  simp only [contrastiveAt, seamZ_witness1, Bool.not_true]

/-- The base case carried by the general lemmas: two distinct non-contrastive
positions (U6's and the shift lemma's) — the ceiling-maker's |I| = 7 = n − 2
exactly. -/
theorem seamZ_carried : Carried seamZ :=
  ⟨0, 1, by decide, by decide, by omega, seamZ_first_nc, seamZ_second_nc⟩

/-- The residual band at the window: exactly 8 accepted carriers at n = 9 are
residual-classified (Run 904's per-width residual count, decided) — the census's
`111100000` among them. -/
theorem residual9_count :
    (allBitstr 9).countP
      (fun s => decide (satOfBits s = true && residualPred s = true)) = 8 := by
  decide

/-- Every residual-classified carrier at the window still satisfies the cap —
the seam carries the second witness (decided; the general propagation lemmas
are the mechanism layer behind these instances). -/
theorem residual9_carried :
    (allBitstr 9).all (fun s =>
      decide (satOfBits s = true && residualPred s = true →
        contrastiveCount s + 2 ≤ s.length)) = true := by
  decide

/-! ### §7 THE SEAM OBLIGATION (named, not discharged in general) -/

/-- **THE SEAM OBLIGATION** — the print chain's supply-side row's remaining
general content: every accepted carrier at EVERY n ≥ 5 is carried. Landed
toward it (this module): the general implication `coverage_full`, the
head-case trichotomy, the closed classes (`carry_and_root`, `carry_var_root`,
`carry_not_odd_chain`), the single-witness lemmas, and the seam's step lemmas
(P-or, P-not, idempotence, the two shift lemmas). THE STAGED ROUTE (Q61 §7
item 4): the strengthened structural induction — "every accepted encoding of
width ≥ 5 has ≥ 2 non-contrastive positions AND ≥ 1 length-preserving one" —
closed on the tree with P-or (SAT-child propagation through ∨, length-
preserving), P-not (table-preserving propagation through ¬), the and-root kit
pair as the step lemmas, and the base cases n = 5..9 (landed here as the
decided window; the base case `111100000` additionally carried by the general
shift lemma). This definition STATES the obligation; nothing here discharges
it. -/
def SeamObligation : Prop :=
  ∀ (n : Nat) (s : List Bool), 5 ≤ n → s.length = n → satOfBits s = true → Carried s

/-- The obligation's consumption (the general capstone, one line): with the
obligation discharged, the cap is a theorem at every n ≥ 5. -/
theorem cap_of_seamObligation (h : SeamObligation) : ∀ n : Nat, 5 ≤ n → capHolds n :=
  fun n hn => coverage_full n (fun s h1 h2 => h n s hn h1 h2)

end SeamCov
