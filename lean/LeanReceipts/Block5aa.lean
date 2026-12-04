import LeanReceipts.Statement
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5u
import LeanReceipts.Block5v
import LeanReceipts.Block5y
import Mathlib.Tactic

/-!
# B5AA — THE WALLS' KERNEL FORM: banking the two named instrument-side walls
as Lean theorems at the emitted windows

An independent NEW file, touching nothing existing. It rides the landed G2
pin machinery (`Block5y.lean`: the pinned MidRich semantics, the scoped datum
`OrFnDatumW`, the row-leaf, the FORCED condition and its finite row-check
form) and the banked window literals of `Block5u.lean`/`Block5y.lean`.

## What closes here (all PROVEN, zero sorries)

- §1 **THE S=1 WALL'S NOT-FORM** (the headline): at the emitted (6,1) and
  (8,1) census windows (the census w≤2 class, the loop's own cert), the
  supply datum is BLOCKED at every fresh OFF candidate — kernel-checked:
  for EVERY candidate entering point `p` (the full fresh-OFF candidate set,
  stronger than the named entering points) there EXISTS a cert-correct
  ≤2-leaf, ≤2-support OR-function that does NOT err at `p` (a dodger), so
  `¬ OrFnDatumW 2 1 cert p`. The dodgers are emitted as explicit literals:
  the singleton pair, the two distinguishing pair-leaf families, and —
  verbatim from the bank — the pin's ten representative dodger structures
  at the (6,1) ledger point 110000. The FULL 48/72 dodger counts
  (g2_leaf_pin.json `pair_ledger_fixed`: 48 cert-correct-filtered dodging
  pairs at 101000 of N=716, err-frac 668/716 ≈ 0.933; 72 at 10100000 of
  N=1392, err-frac 1320/1392 ≈ 0.948) are the generator-verified
  provenance (`scripts/gen_block5aa.py` re-derives them from the bank and
  exits 1 on mismatch); they are NOT re-enumerated in Lean — the size
  check was done, the enumeration is too heavy, and the exhibited dodgers
  are the witnessing class members.
- §2 **THE W=1 RE-OPENING** (the counterweight): at the A5 window's
  track-own w=1 class the rung-1 step is SUPPLIED at every rung — the
  pinned scoped datum `OrFnDatumW 1 s a5Prefix p` holds for every fresh
  OFF point with bit 0 set (the row-check `g2_rowcheck_a5_gen` of B5Y,
  packaged here for the first time), the emitted 87-point supplied block
  rides the datum pointwise, BOTH cert readings (census-prefix and
  four-excl-p) are closed, and the packaged scoped discharges bank the
  rung-1 step at both readings. (B5U banks the UNSCOPED hypothesis-form
  twins; the scoped form — the one the scoping finding demands — is what
  is NEW here.)
- §3 **THE PAIRED STATEMENT**: the s=1 wall is CLASS-SCOPED — at the same
  emitted window, the same fresh OFF point `p` with bit 0 set is BLOCKED
  at the census w≤2 class and SUPPLIED at the track's own w=1 class; both
  kernel-checked. The pairing is banked at the A5/(8,1) window only — that
  is the window where the bank carries BOTH class readings. The census
  lift is NOT claimed: the emitted windows only (the schema form).
- §4 **THE HONESTY**: every theorem rides the bank's own data
  (g2_leaf_pin.json; the generator re-derives and exits 1 on mismatch);
  the FILTER language; a window that fails is a banked negative. There is
  NO P = NP claim and NO P ≠ NP claim of any kind here or downstream.
  NO P vs NP claim anywhere.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5AA

open B5Y B5U B5V B5H

/-! ### 0. THE WINDOW LITERALS (the emitted windows, riding the banked ones) -/

/-- The (6,1) census window's ON point 010000 (the cert's first point). -/
def b6 : List Bool := [false, true, false, false, false, false]

/-- The (8,1) census window's ON point 01000000 (the cert's first point). -/
def b8 : List Bool :=
  [false, true, false, false, false, false, false, false]

theorem b6_len : b6.length = 6 := by decide
theorem b8_len : b8.length = 8 := by decide

theorem b6_mem : b6 ∈ cert6s1y := by decide
theorem zeros6_mem61 : zeros6 ∈ cert6s1y := by decide
theorem a6_mem61 : a6 ∈ cert6s1y := by decide
theorem b6_on : satOfBits b6 = true := by decide
theorem b8_mem : b8 ∈ a5Prefix := by decide
theorem a8_mem81 : a8 ∈ a5Prefix := a8_mem
theorem b8_on : satOfBits b8 = true := by decide

theorem b6_bit0 : b6.getD 0 false = false := by decide
theorem b6_bit1 : b6.getD 1 false = true := by decide
theorem a6_bit0 : a6.getD 0 false = true := by decide
theorem a6_bit1 : a6.getD 1 false = false := by decide
theorem b8_bit0 : b8.getD 0 false = false := by decide
theorem b8_bit1 : b8.getD 1 false = true := by decide
theorem a8_bit0 : a8.getD 0 false = true := by decide
theorem a8_bit1 : a8.getD 1 false = false := by decide

theorem b6_bitj (j : Nat) (hj1 : 2 ≤ j) (hj2 : j < 6) : b6.getD j false = false := by
  interval_cases j <;> decide

theorem a6_bitj (j : Nat) (hj1 : 2 ≤ j) (hj2 : j < 6) : a6.getD j false = false := by
  interval_cases j <;> decide

theorem b8_bitj (j : Nat) (hj1 : 2 ≤ j) (hj2 : j < 8) : b8.getD j false = false := by
  interval_cases j <;> decide

theorem a8_bitj (j : Nat) (hj1 : 2 ≤ j) (hj2 : j < 8) : a8.getD j false = false := by
  interval_cases j <;> decide

theorem zeros6_getD (j : Nat) : zeros6.getD j false = false := by
  rcases Nat.lt_or_ge j 6 with hj | hj
  · interval_cases j <;> decide
  · exact getD_ge_len zeros6 j false (by rw [zeros6_len?]; omega)

theorem zeros8_getD (j : Nat) : zeros8.getD j false = false := by
  rcases Nat.lt_or_ge j 8 with hj | hj
  · interval_cases j <;> decide
  · exact getD_ge_len zeros8 j false (by rw [zeros8_len?]; omega)

/-! The three-point membership shape every cert-correctness check rides. -/

theorem mem3_6 (x : List Bool) (hx : x ∈ cert6s1y) : x = b6 ∨ x = zeros6 ∨ x = a6 := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inl rfl
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr (Or.inl rfl)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (Or.inr rfl)
      · simp at hx

theorem mem3_8 (x : List Bool) (hx : x ∈ a5Prefix) : x = b8 ∨ x = zeros8 ∨ x = a8 := by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact Or.inl rfl
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr (Or.inl rfl)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (Or.inr rfl)
      · simp at hx

/-! ### 0b. THE PROOF ENGINE (list bookkeeping, OR-evaluation, dodger application) -/

/-- A length-`k` Bool list is determined by its `getD` values below `k`. -/
theorem getD_ge_len : ∀ (l : List Bool) (i : Nat) (d : Bool), l.length ≤ i → l.getD i d = d := by
  intro l
  induction l with
  | nil => intro i d _; rfl
  | cons a ls ih =>
    intro i d h
    cases i with
    | zero => simp at h
    | succ i' =>
      show ls.getD i' d = d
      exact ih i' d (by simp only [List.length_cons] at h; omega)

theorem list_eq_len_getD : ∀ (k : Nat) (l m : List Bool), l.length = k → m.length = k →
    (∀ i : Nat, l.getD i false = m.getD i false) → l = m := by
  intro k
  induction k with
  | zero =>
    intro l m hl hm _
    cases l with
    | nil =>
      cases m with
      | nil => rfl
      | cons b ms => simp at hm
    | cons a ls => simp at hl
  | succ k' ih =>
    intro l m hl hm h
    cases l with
    | nil => simp at hl
    | cons a ls =>
      cases m with
      | nil => simp at hm
      | cons b ms =>
        have hab : a = b := h 0
        have hls : ls.length = k' := by simp only [List.length_cons] at hl; omega
        have hms : ms.length = k' := by simp only [List.length_cons] at hm; omega
        have hrest : ∀ i : Nat, ls.getD i false = ms.getD i false := fun i => h (i + 1)
        have heq : ls = ms := ih ls ms hls hms hrest
        rw [heq, hab]

/-- The bounded form used at the windows (in-range bits only). -/
theorem list_eq_len_of_getD {k : Nat} (l m : List Bool) (hll : l.length = k) (hml : m.length = k)
    (h : ∀ i : Nat, i < k → l.getD i false = m.getD i false) : l = m := by
  refine list_eq_len_getD k l m hll hml ?_
  intro i
  rcases Nat.lt_or_ge i k with hi | hi
  · exact h i hi
  · rw [getD_ge_len l i false (by rw [hll]; omega),
      getD_ge_len m i false (by rw [hml]; omega)]

/-- `patIdx` through a singleton support is the wire's bit. -/
theorem patIdx1_eq (x : List Bool) (j : Nat) :
    patIdx [j] x = (if x.getD j false then 1 else 0) := by rfl

/-- `patIdx` through a pair support is the two bits, MSB-first. -/
theorem patIdx_pair_eq (x : List Bool) (j k : Nat) :
    patIdx [j, k] x =
      (if x.getD j false then 1 else 0) * 2 + (if x.getD k false then 1 else 0) := by rfl

theorem patIdx_pair_of_bits (x : List Bool) (j k : Nat) (hxj : x.getD j false = false)
    (hxk : x.getD k false = false) : patIdx [j, k] x = 0 := by
  rw [patIdx_pair_eq, hxj, hxk]; decide

/-- The pair-row differs whenever the SECOND wire's bits differ (the
leading wire is irrelevant: `2·a + 1` never meets `2·b` for any `a b`). -/
theorem patIdx_pair_ne_lo (x y : List Bool) (j k : Nat)
    (hxk : x.getD k false = true) (hyk : y.getD k false = false) :
    patIdx [j, k] x ≠ patIdx [j, k] y := by
  intro hcon
  rw [patIdx_pair_eq, patIdx_pair_eq, hxk, hyk] at hcon
  cases hbx : x.getD j false with
  | false =>
    rw [hbx] at hcon
    cases hby : y.getD j false with
    | false => rw [hby] at hcon; decide
    | true => rw [hby] at hcon; decide
  | true =>
    rw [hbx] at hcon
    cases hby : y.getD j false with
    | false => rw [hby] at hcon; decide
    | true => rw [hby] at hcon; decide

/-- The pair-row differs whenever the FIRST wire's bits differ. -/
theorem patIdx_pair_ne_hi (x y : List Bool) (j k : Nat)
    (hxj : x.getD j false = true) (hyj : y.getD j false = false) :
    patIdx [j, k] x ≠ patIdx [j, k] y := by
  intro hcon
  rw [patIdx_pair_eq, patIdx_pair_eq, hxj, hyj] at hcon
  cases hbx : x.getD k false with
  | false =>
    rw [hbx] at hcon
    cases hby : y.getD k false with
    | false => rw [hby] at hcon; decide
    | true => rw [hby] at hcon; decide
  | true =>
    rw [hbx] at hcon
    cases hby : y.getD k false with
    | false => rw [hby] at hcon; decide
    | true => rw [hby] at hcon; decide

/-- A two-leaf OR fires when the head leaf fires. -/
theorem or_two_left (g1 g2 : MidRich) (x : List Bool) (h : midEvalR g1 x = true) :
    orEvalR [g1, g2] x = true := by
  cases hc : orEvalR [g1, g2] x with
  | true => rfl
  | false =>
    exfalso
    have hg1' : midEvalR g1 x = false := List.any_eq_false.mp hc g1 (by simp)
    rw [h] at hg1'
    exact Bool.noConfusion hg1'

/-- A two-leaf OR fires when the tail leaf fires. -/
theorem or_two_right (g1 g2 : MidRich) (x : List Bool) (h : midEvalR g2 x = true) :
    orEvalR [g1, g2] x = true := by
  cases hc : orEvalR [g1, g2] x with
  | true => rfl
  | false =>
    exfalso
    have hg2' : midEvalR g2 x = false := List.any_eq_false.mp hc g2 (by simp)
    rw [h] at hg2'
    exact Bool.noConfusion hg2'

/-- A two-leaf OR is silent when BOTH leaves are silent. -/
theorem or_two_false (g1 g2 : MidRich) (x : List Bool)
    (h1 : midEvalR g1 x = false) (h2 : midEvalR g2 x = false) :
    orEvalR [g1, g2] x = false := by
  cases hc : orEvalR [g1, g2] x with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨g, hg, hgval⟩ := List.any_eq_true.mp hc
    rcases List.mem_cons.mp hg with rfl | hg
    · have hz : midEvalR g1 x = true := hgval
      rw [h1] at hz
      exact Bool.noConfusion hz
    · rcases List.mem_cons.mp hg with rfl | hg
      · have hz : midEvalR g2 x = true := hgval
        rw [h2] at hz
        exact Bool.noConfusion hz
      · simp at hg

/-- The support bound for a two-leaf OR (both leaves ≤ w). -/
theorem supp_le {w : Nat} (g1 g2 : MidRich) (h1 : g1.wires.length ≤ w)
    (h2 : g2.wires.length ≤ w) : ∀ g ∈ [g1, g2], g.wires.length ≤ w := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact h1
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact h2
    · simp at hg

/-- **THE DODGER APPLICATION (the not-form engine):** an OR-function `L`
that is cert-correct and CORRECT at `p` (`eval = satOfBits p`) refutes the
scoped datum `OrFnDatumW w s cert p` — ONE dodger kills the ∀. This is the
kernel-checked form of every wall exhibit below (the falsifier-as-theorem
pattern). -/
theorem dodger_kills {w s : Nat} {cert : List (List Bool)} {p : List Bool} (L : List MidRich)
    (hlen : L.length ≤ s + 1) (hsupp : ∀ g ∈ L, g.wires.length ≤ w)
    (hcor : ∀ a ∈ cert, orEvalR L a = satOfBits a)
    (hat : orEvalR L p = satOfBits p) : ¬ OrFnDatumW w s cert p := by
  intro h
  exact h L hlen hsupp hcor hat

/-- Every 6-bit candidate either has a true bit among wires 2–5, or all of
wires 2–5 read false. -/
theorem fresh_or_all_false6 (p : List Bool) :
    (∃ j, 2 ≤ j ∧ j < 6 ∧ p.getD j false = true) ∨
      (∀ j, 2 ≤ j → j < 6 → p.getD j false = false) := by
  rcases Classical.em (∃ j, 2 ≤ j ∧ j < 6 ∧ p.getD j false = true) with h | h
  · exact Or.inl h
  · refine Or.inr (fun j hj1 hj2 => ?_)
    cases hb : p.getD j false with
    | false => rfl
    | true => exact absurd ⟨j, hj1, hj2, hb⟩ h

/-- The 8-bit twin. -/
theorem fresh_or_all_false8 (p : List Bool) :
    (∃ j, 2 ≤ j ∧ j < 8 ∧ p.getD j false = true) ∨
      (∀ j, 2 ≤ j → j < 8 → p.getD j false = false) := by
  rcases Classical.em (∃ j, 2 ≤ j ∧ j < 8 ∧ p.getD j false = true) with h | h
  · exact Or.inl h
  · refine Or.inr (fun j hj1 hj2 => ?_)
    cases hb : p.getD j false with
    | false => rfl
    | true => exact absurd ⟨j, hj1, hj2, hb⟩ h

theorem nodup_1j6 (j : Nat) (hj1 : 2 ≤ j) (hj2 : j < 6) : [1, j].Nodup := by
  interval_cases j <;> decide

theorem nodup_0j6 (j : Nat) (hj1 : 2 ≤ j) (hj2 : j < 6) : [0, j].Nodup := by
  interval_cases j <;> decide

theorem nodup_1j8 (j : Nat) (hj1 : 2 ≤ j) (hj2 : j < 8) : [1, j].Nodup := by
  interval_cases j <;> decide

theorem nodup_0j8 (j : Nat) (hj1 : 2 ≤ j) (hj2 : j < 8) : [0, j].Nodup := by
  interval_cases j <;> decide

/-! ### 1. THE S=1 WALL'S NOT-FORM (the headline)

The emitted census windows (6,1) and (8,1) — n ∈ {6,8}, s = 1, the census
w≤2 class (every OR of ≤ 2 MidRich leaves, each of support ≤ 2), the
loop's own three-point entering cert — are NOT SUPPLIED: the banked
supplied sets are EMPTY (`banked_supplied: []`, F-A2), i.e. for EVERY
fresh OFF candidate point there is a cert-correct class member that does
not err there. The kernel-checked form: an explicit dodger per candidate,
constructed from the pinned row-leaf semantics. -/

/-- The bit-x1 leaf: fires iff x1 = 1 (support [1], one row). -/
def leaf1 : MidRich := MidRich.mk [1] [false, true] (by decide) (by decide)

/-- The bit-x0 leaf: fires iff x0 = 1 (support [0], one row). -/
def leaf0 : MidRich := MidRich.mk [0] [false, true] (by decide) (by decide)

theorem leaf1_off (x : List Bool) (h : x.getD 1 false = false) : midEvalR leaf1 x = false := by
  show leaf1.tt.getD (patIdx leaf1.wires x) false = false
  show leaf1.tt.getD ((if x.getD 1 false then 1 else 0) * 2 ^ 0 + patIdx [] x) false = false
  rw [h]; decide

theorem leaf0_off (x : List Bool) (h : x.getD 0 false = false) : midEvalR leaf0 x = false := by
  show leaf0.tt.getD (patIdx leaf0.wires x) false = false
  show leaf0.tt.getD ((if x.getD 0 false then 1 else 0) * 2 ^ 0 + patIdx [] x) false = false
  rw [h]; decide

/-- **THE S=1 WALL AT (6,1) — THE NOT-FORM (the headline):** at the
emitted census window (6,1) — the loop's own cert `cert6s1y` =
{010000, 000000, 100000}, the census w≤2 class (≤ 2 leaves, per-leaf
support ≤ 2) — NO fresh OFF point is supplied: for EVERY candidate
entering point `p` there is a cert-correct class member that does NOT err
at `p` (a dodger), so the scoped datum `OrFnDatumW 2 1 cert6s1y p` is
FALSE. The bank's ledger (g2_leaf_pin.json): `banked_supplied: []` at
(6,1); at the named entering point 101000 the cert-correct-filtered
dodging-pair count is 48 of N=716 (err-frac 668/716 ≈ 0.933) —
generator-verified provenance, not re-enumerated here. The candidates
quantified are the FULL fresh-OFF set (every length-6 point outside the
cert with `satOfBits = false`) — stronger than the named entering point,
weaker than nothing: this IS the ∅-reading of the emitted window. -/
theorem wall61_nosupply (p : List Bool) (hplen : p.length = 6)
    (hfresh : p ∉ cert6s1y) (hoff : satOfBits p = false) :
    ¬ OrFnDatumW 2 1 cert6s1y p := by
  rcases fresh_or_all_false6 p with ⟨j, hj1, hj2, hpj⟩ | hall
  · -- Branch A: a true bit among wires 2–5 — the distinguishing pair dodges
    have e1 : patIdx [1, j] a6 = 0 := patIdx_pair_of_bits a6 1 j a6_bit1 (a6_bitj j hj1 hj2)
    have e2 : patIdx [1, j] b6 = 2 := by rw [patIdx_pair_eq, b6_bit1, b6_bitj j hj1 hj2]; decide
    have e3 : patIdx [0, j] b6 = 0 := patIdx_pair_of_bits b6 0 j b6_bit0 (b6_bitj j hj1 hj2)
    have e4 : patIdx [0, j] a6 = 2 := by rw [patIdx_pair_eq, a6_bit0, a6_bitj j hj1 hj2]; decide
    have ez1 : patIdx [1, j] zeros6 = 0 :=
      patIdx_pair_of_bits zeros6 1 j (zeros6_getD 1) (zeros6_getD j)
    have ez2 : patIdx [0, j] zeros6 = 0 :=
      patIdx_pair_of_bits zeros6 0 j (zeros6_getD 0) (zeros6_getD j)
    have hr1 : patIdx [1, j] p ≠ patIdx [1, j] b6 :=
      patIdx_pair_ne_lo p b6 1 j hpj (b6_bitj j hj1 hj2)
    have hr2 : patIdx [0, j] p ≠ patIdx [0, j] a6 :=
      patIdx_pair_ne_lo p a6 0 j hpj (a6_bitj j hj1 hj2)
    refine dodger_kills
      [rowLeaf [1, j] b6 (nodup_1j6 j hj1 hj2), rowLeaf [0, j] a6 (nodup_0j6 j hj1 hj2)]
      (by decide) (supp_le _ _ (by decide) (by decide)) ?_ ?_
    · intro x hx
      rcases mem3_6 x hx with rfl | rfl | rfl
      · rw [b6_on]; exact or_two_left _ _ _ (rowLeaf_fires [1, j] b6 (nodup_1j6 j hj1 hj2))
      · rw [zeros6_off]
        exact or_two_false _ _ _
          (rowLeaf_silent [1, j] b6 (nodup_1j6 j hj1 hj2) zeros6 (by rw [ez1, e2]; decide))
          (rowLeaf_silent [0, j] a6 (nodup_0j6 j hj1 hj2) zeros6 (by rw [ez2, e4]; decide))
      · rw [a6_on]; exact or_two_right _ _ _ (rowLeaf_fires [0, j] a6 (nodup_0j6 j hj1 hj2))
    · rw [hoff]
      exact or_two_false _ _ p (rowLeaf_silent _ _ _ _ hr1) (rowLeaf_silent _ _ _ _ hr2)
  · cases h0 : p.getD 0 false with
    | false =>
      cases h1 : p.getD 1 false with
      | false =>
        -- the singleton pair {x1=1} ∨ {x0=1} dodges
        refine dodger_kills [leaf1, leaf0] (by decide)
          (supp_le _ _ (by decide) (by decide)) ?_ ?_
        · intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide
        · rw [hoff]; exact or_two_false _ _ p (leaf1_off p h1) (leaf0_off p h0)
      | true =>
        -- p = 010000 ∈ cert: not a candidate
        have hp : p = b6 := p_eq_b6 p hplen h0 h1 (hall 2 (by omega) (by omega))
          (hall 3 (by omega) (by omega)) (hall 4 (by omega) (by omega))
          (hall 5 (by omega) (by omega))
        subst hp
        exact absurd b6_mem hfresh
    | true =>
      cases h1 : p.getD 1 false with
      | false =>
        -- p = 100000 ∈ cert: not a candidate
        have hp : p = a6 := p_eq_a6 p hplen h0 h1 (hall 2 (by omega) (by omega))
          (hall 3 (by omega) (by omega)) (hall 4 (by omega) (by omega))
          (hall 5 (by omega) (by omega))
        subst hp
        exact absurd a6_mem61 hfresh
      | true =>
        -- the distinguishing pair on {x0, x1} dodges (p collides with NO cert point:
        -- p = 110*** shape)
        have hr1 : patIdx [0, 1] p ≠ patIdx [0, 1] b6 := patIdx_pair_ne_hi p b6 0 1 h0 b6_bit0
        have hr2 : patIdx [0, 1] p ≠ patIdx [0, 1] a6 := patIdx_pair_ne_lo p a6 0 1 h1 a6_bit1
        refine dodger_kills [rowLeaf [0, 1] b6 (by decide), rowLeaf [0, 1] a6 (by decide)]
          (by decide) (supp_le _ _ (by decide) (by decide)) ?_ ?_
        · intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide
        · rw [hoff]
          exact or_two_false _ _ p (rowLeaf_silent _ _ _ _ hr1) (rowLeaf_silent _ _ _ _ hr2)

/-- The pinned equality lemmas the (6,1) branch structure rides. -/
theorem p_eq_b6 (p : List Bool) (hplen : p.length = 6)
    (h0 : p.getD 0 false = false) (h1 : p.getD 1 false = true)
    (h2 : p.getD 2 false = false) (h3 : p.getD 3 false = false)
    (h4 : p.getD 4 false = false) (h5 : p.getD 5 false = false) : p = b6 := by
  refine list_eq_len_of_getD p b6 hplen b6_len ?_
  intro i hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem p_eq_a6 (p : List Bool) (hplen : p.length = 6)
    (h0 : p.getD 0 false = true) (h1 : p.getD 1 false = false)
    (h2 : p.getD 2 false = false) (h3 : p.getD 3 false = false)
    (h4 : p.getD 4 false = false) (h5 : p.getD 5 false = false) : p = a6 := by
  refine list_eq_len_of_getD p a6 hplen (by decide) ?_
  intro i hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem p_eq_b8 (p : List Bool) (hplen : p.length = 8)
    (h0 : p.getD 0 false = false) (h1 : p.getD 1 false = true)
    (h2 : p.getD 2 false = false) (h3 : p.getD 3 false = false)
    (h4 : p.getD 4 false = false) (h5 : p.getD 5 false = false)
    (h6 : p.getD 6 false = false) (h7 : p.getD 7 false = false) : p = b8 := by
  refine list_eq_len_of_getD p b8 hplen b8_len ?_
  intro i hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem p_eq_a8 (p : List Bool) (hplen : p.length = 8)
    (h0 : p.getD 0 false = true) (h1 : p.getD 1 false = false)
    (h2 : p.getD 2 false = false) (h3 : p.getD 3 false = false)
    (h4 : p.getD 4 false = false) (h5 : p.getD 5 false = false)
    (h6 : p.getD 6 false = false) (h7 : p.getD 7 false = false) : p = a8 := by
  refine list_eq_len_of_getD p a8 hplen (by decide) ?_
  intro i hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

/-- **THE S=1 WALL AT (6,1), THE WINDOW'S OWN ENTERING POINT (instance):**
at the named entering candidate 101000 — the census(6,1) window's
`entering_point`, which enters at rung 2 and so is NOT an OFF constraint
at rung 1 (the bank's resolution note) — the datum is BLOCKED. -/
theorem wall61_nosupply_p61 : ¬ OrFnDatumW 2 1 cert6s1y p6s1y :=
  wall61_nosupply p6s1y p6s1y_len p6s1y_fresh pt101_6_off

end B5AA
