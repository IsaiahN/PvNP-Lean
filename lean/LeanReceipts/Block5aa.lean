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
pin machinery (`Block5y.lean`: the pinned MidRich semantics, the scoped
datum `OrFnDatumW`, the row-leaf, the FORCED condition and its finite
row-check form) and the banked window literals of `Block5u.lean` /
`Block5y.lean`.

## What closes here (all PROVEN, zero sorries)

- §1 **THE S=1 WALL'S NOT-FORM** (the headline): at the emitted (6,1) and
  (8,1) census windows (the census w≤2 class — every OR of ≤ 2 MidRich
  leaves, each of per-leaf support ≤ 2 — over the loop's own three-point
  entering cert), the supply datum is BLOCKED at every fresh OFF
  candidate: for EVERY candidate entering point `p` there EXISTS a
  cert-correct ≤2-leaf ≤2-support OR-function that does NOT err at `p`
  (a dodger), so `¬ OrFnDatumW 2 1 cert p` — kernel-checked over the
  pinned leaf semantics, with the dodgers emitted as explicit literals.
  The bank's OWN ten representative dodger structures at the (6,1)
  ledger point 110000 (g2_leaf_pin.json `d61_diagnostics`
  `representative_dodger_structures`, verbatim) are exhibited as
  literals and kernel-checked. The FULL 48/72 cert-correct-filtered
  dodger counts (48 at 101000 of N=716, err-frac 668/716 ≈ 0.933; 72 at
  10100000 of N=1392, err-frac 1320/1392 ≈ 0.948) are the
  generator-verified provenance (`scripts/gen_block5aa.py` re-derives
  them from the bank and exits 1 on mismatch); the size check was done
  and the full enumeration is NOT re-emitted in Lean — the exhibited
  dodgers are the witnessing class members, never a silent truncation.
- §2 **THE W=1 RE-OPENING** (the counterweight): at the A5 window's
  track-own w=1 class the rung-1 step is SUPPLIED at every rung — the
  pinned scoped datum `OrFnDatumW 1 s a5Prefix p` holds for every fresh
  OFF point with bit 0 set (B5Y's closed row-check `g2_rowcheck_a5_gen`,
  packaged here for the first time), the emitted 87-point supplied block
  rides the datum pointwise, BOTH cert readings (census-prefix and
  four-excl-p) are closed at the row-check level, and the packaged
  SCOPED discharges bank the rung-1 step at both readings. (B5U banks
  the UNSCOPED hypothesis-form twins; the scoped form — the one the
  scoping finding F-G2c demands — is what is NEW here.)
- §3 **THE PAIRED STATEMENT**: the s=1 wall is CLASS-SCOPED — at the same
  emitted window, the same fresh OFF point `p` with bit 0 set is BLOCKED
  at the census w≤2 class and SUPPLIED at the track's own w=1 class;
  both kernel-checked. The pairing is banked at the A5/(8,1) window
  only — that is the window where the bank carries BOTH class readings
  (the (6,1) window's cert carries no banked w=1-class datum; none is
  invented). THE SCOPE: the emitted windows only (the schema form); the
  census-class lift is NOT claimed anywhere.
- §4 **THE HONESTY**: every theorem rides the bank's own data
  (record/data/g2_leaf_pin.json); the generator re-derives the cited
  verdicts and exits 1 on mismatch; the FILTER language; a window that
  fails is a banked negative. There is NO P = NP claim and NO P ≠ NP
  claim of any kind here or downstream. NO P vs NP claim anywhere.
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
theorem b8_on : satOfBits b8 = true := by decide
theorem p6_fresh61 : p6 ∉ cert6s1y := by decide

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

/-! ### 0b. THE PROOF ENGINE (list bookkeeping, patIdx algebra, OR-evaluation,
the dodger application, the candidate dichotomy) -/

/-- A Bool list past its end reads the default. -/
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

theorem zeros6_getD (j : Nat) : zeros6.getD j false = false := by
  rcases Nat.lt_or_ge j 6 with hj | hj
  · interval_cases j <;> decide
  · exact getD_ge_len zeros6 j false (by have hz : zeros6.length = 6 := by decide; omega)

theorem zeros8_getD (j : Nat) : zeros8.getD j false = false := by
  rcases Nat.lt_or_ge j 8 with hj | hj
  · interval_cases j <;> decide
  · exact getD_ge_len zeros8 j false (by have hz : zeros8.length = 8 := by decide; omega)

/-- A length-6 point with known bits IS the named point. -/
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

/-- A length-6 point with known bits IS the named point. -/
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

/-- A length-8 point with known bits IS the named point. -/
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

/-- A length-8 point with known bits IS the named point. -/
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

/-- `patIdx` through a singleton support is the wire's bit. -/
theorem patIdx1_eq (x : List Bool) (j : Nat) :
    patIdx [j] x = (if x.getD j false then 1 else 0) := by
  show (if x.getD j false then 1 else 0) * 2 ^ ([]).length + patIdx [] x =
      (if x.getD j false then 1 else 0)
  cases hb : x.getD j false with
  | false => rw [hb]; decide
  | true => rw [hb]; decide

/-- `patIdx` through a pair support is the two bits, MSB-first. -/
theorem patIdx_pair_eq (x : List Bool) (j k : Nat) :
    patIdx [j, k] x =
      (if x.getD j false then 1 else 0) * 2 + (if x.getD k false then 1 else 0) := by
  simp only [patIdx]
  rw [patIdx1_eq]
  cases hbj : x.getD j false <;> rw [hbj] <;>
    cases hbk : x.getD k false <;> rw [hbk] <;> decide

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
w≤2 class, the loop's own three-point entering cert — are NOT SUPPLIED:
the banked supplied sets are EMPTY (`banked_supplied: []`, F-A2), i.e.
for EVERY fresh OFF candidate point there is a cert-correct class member
that does not err there. The kernel-checked form: an explicit dodger per
candidate, constructed from the pinned row-leaf semantics. -/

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
dodging-pair count is 48 of N=716 (err-frac 668/716 ≈ 0.933), and at the
ledger point 110000 it is 109 of N=716 (err-frac 607/716 ≈ 0.848) —
generator-verified provenance, not re-enumerated here. The candidates
quantified are the FULL fresh-OFF set (every length-6 point outside the
cert with `satOfBits = false`) — this IS the ∅-reading of the emitted
window. THE DODGERS: the singleton pair {x1=1}∨{x0=1}, the pair-leaf
family {x1∧¬xj}∨{x0∧¬xj} on the distinguishing wire j, and the pair
{x0∧x1}∨{x0∧¬x1} — every candidate branch carries its explicit exhibit. -/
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
        -- the distinguishing pair on {x0, x1} dodges (p fresh: p ≠ any cert point)
        have hr1 : patIdx [0, 1] p ≠ patIdx [0, 1] b6 := patIdx_pair_ne_hi p b6 0 1 h0 b6_bit0
        have hr2 : patIdx [0, 1] p ≠ patIdx [0, 1] a6 := patIdx_pair_ne_lo p a6 0 1 h1 a6_bit1
        refine dodger_kills [rowLeaf [0, 1] b6 (by decide), rowLeaf [0, 1] a6 (by decide)]
          (by decide) (supp_le _ _ (by decide) (by decide)) ?_ ?_
        · intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide
        · rw [hoff]
          exact or_two_false _ _ p (rowLeaf_silent _ _ _ _ hr1) (rowLeaf_silent _ _ _ _ hr2)

/-- **THE S=1 WALL AT (6,1), THE WINDOW'S OWN ENTERING POINT (instance):**
at the named entering candidate 101000 — the census(6,1) window's
`entering_point`, which enters at rung 2 and so is NOT an OFF constraint
at rung 1 (the bank's resolution note) — the datum is BLOCKED. -/
theorem wall61_nosupply_p61 : ¬ OrFnDatumW 2 1 cert6s1y p6s1y :=
  wall61_nosupply p6s1y p6s1y_len p6s1y_fresh pt101_6_off

/-- **THE S=1 WALL AT (6,1), THE LEDGER'S SECOND POINT (instance):** at
110000 — the d61-diagnostics ledger point (err-frac 0.847765, 109
dodging pairs of N=716) — the datum is BLOCKED. -/
theorem wall61_nosupply_p110 : ¬ OrFnDatumW 2 1 cert6s1y p6 :=
  wall61_nosupply p6 p6_len6 p6_fresh61 p6_off

/-! #### 1b. THE BANK'S OWN REPRESENTATIVE DODGER STRUCTURES AT 110000
(g2_leaf_pin.json `d61_diagnostics.representative_dodger_structures`,
verbatim as literals — the (6,1) ledger's witnessing exhibits,
kernel-checked). -/

/-- Structure 1's head: the empty-support constant-0 leaf. -/
def d61head1 : MidRich := MidRich.mk [] [false] (by decide) (by decide)
/-- Structures 2–5's heads: `x0 ∧ ¬xj` on [0, j] for j = 5, 4, 3, 2. -/
def d61head2 : MidRich := MidRich.mk [0, 5] [false, true, false, false] (by decide) (by decide)
def d61head3 : MidRich := MidRich.mk [0, 4] [false, true, false, false] (by decide) (by decide)
def d61head4 : MidRich := MidRich.mk [0, 3] [false, true, false, false] (by decide) (by decide)
def d61head5 : MidRich := MidRich.mk [0, 2] [false, true, false, false] (by decide) (by decide)
/-- Structures 6–7's head: `x0 ∧ x1` on [0, 1]. -/
def d61head6 : MidRich := MidRich.mk [0, 1] [false, true, false, false] (by decide) (by decide)
/-- Structures 8–10's heads: `x1 ∧ ¬xj` on [1, j] for j = 5, 4, 3. -/
def d61head8 : MidRich := MidRich.mk [1, 5] [false, true, false, false] (by decide) (by decide)
def d61head9 : MidRich := MidRich.mk [1, 4] [false, true, false, false] (by decide) (by decide)
def d61head10 : MidRich := MidRich.mk [1, 3] [false, true, false, false] (by decide) (by decide)
/-- The XOR rest leaf (structures 1–5, 7–10). -/
def d61restXOR : MidRich := MidRich.mk [0, 1] [false, true, true, false] (by decide) (by decide)
/-- The half rest leaf (structure 6). -/
def d61restHalf : MidRich := MidRich.mk [0, 1] [false, false, true, false] (by decide) (by decide)

/-- Structure 1: const-0 head + XOR — the pin's "one effective leaf"
dodger (`one_effective_leaf_dodgers_rest_const0 = 1`). -/
theorem d61_struct1_dodges : ¬ OrFnDatumW 2 1 cert6s1y p6 :=
  dodger_kills [d61head1, d61restXOR] (by decide) (supp_le _ _ (by decide) (by decide))
    (by intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide)
    (by decide)

theorem d61_struct2_dodges : ¬ OrFnDatumW 2 1 cert6s1y p6 :=
  dodger_kills [d61head2, d61restXOR] (by decide) (supp_le _ _ (by decide) (by decide))
    (by intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide)
    (by decide)

theorem d61_struct3_dodges : ¬ OrFnDatumW 2 1 cert6s1y p6 :=
  dodger_kills [d61head3, d61restXOR] (by decide) (supp_le _ _ (by decide) (by decide))
    (by intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide)
    (by decide)

theorem d61_struct4_dodges : ¬ OrFnDatumW 2 1 cert6s1y p6 :=
  dodger_kills [d61head4, d61restXOR] (by decide) (supp_le _ _ (by decide) (by decide))
    (by intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide)
    (by decide)

theorem d61_struct5_dodges : ¬ OrFnDatumW 2 1 cert6s1y p6 :=
  dodger_kills [d61head5, d61restXOR] (by decide) (supp_le _ _ (by decide) (by decide))
    (by intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide)
    (by decide)

theorem d61_struct6_dodges : ¬ OrFnDatumW 2 1 cert6s1y p6 :=
  dodger_kills [d61head6, d61restHalf] (by decide) (supp_le _ _ (by decide) (by decide))
    (by intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide)
    (by decide)

theorem d61_struct7_dodges : ¬ OrFnDatumW 2 1 cert6s1y p6 :=
  dodger_kills [d61head6, d61restXOR] (by decide) (supp_le _ _ (by decide) (by decide))
    (by intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide)
    (by decide)

theorem d61_struct8_dodges : ¬ OrFnDatumW 2 1 cert6s1y p6 :=
  dodger_kills [d61head8, d61restXOR] (by decide) (supp_le _ _ (by decide) (by decide))
    (by intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide)
    (by decide)

theorem d61_struct9_dodges : ¬ OrFnDatumW 2 1 cert6s1y p6 :=
  dodger_kills [d61head9, d61restXOR] (by decide) (supp_le _ _ (by decide) (by decide))
    (by intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide)
    (by decide)

theorem d61_struct10_dodges : ¬ OrFnDatumW 2 1 cert6s1y p6 :=
  dodger_kills [d61head10, d61restXOR] (by decide) (supp_le _ _ (by decide) (by decide))
    (by intro x hx; rcases mem3_6 x hx with rfl | rfl | rfl <;> decide)
    (by decide)

/-- **THE BANK'S TEN REPRESENTATIVE STRUCTURES, PACKAGED (all
kernel-checked):** every representative dodger structure the pin emits at
the (6,1) ledger point 110000 is cert-correct and dodges — the exhibited
witnesses inside the 109-dodger ledger class. -/
theorem d61_structures_all_dodge :
    ¬ OrFnDatumW 2 1 cert6s1y p6 ∧ ¬ OrFnDatumW 2 1 cert6s1y p6 ∧
    ¬ OrFnDatumW 2 1 cert6s1y p6 ∧ ¬ OrFnDatumW 2 1 cert6s1y p6 ∧
    ¬ OrFnDatumW 2 1 cert6s1y p6 ∧ ¬ OrFnDatumW 2 1 cert6s1y p6 ∧
    ¬ OrFnDatumW 2 1 cert6s1y p6 ∧ ¬ OrFnDatumW 2 1 cert6s1y p6 ∧
    ¬ OrFnDatumW 2 1 cert6s1y p6 ∧ ¬ OrFnDatumW 2 1 cert6s1y p6 :=
  ⟨d61_struct1_dodges, d61_struct2_dodges, d61_struct3_dodges, d61_struct4_dodges,
    d61_struct5_dodges, d61_struct6_dodges, d61_struct7_dodges, d61_struct8_dodges,
    d61_struct9_dodges, d61_struct10_dodges⟩

/-! #### 1c. THE S=1 WALL AT (8,1) — THE NOT-FORM

The census(8,1) window: the SAME cert as the A5 window's census-prefix
reading (`a5Prefix` = {01000000, 00000000, 10000000}), the census w≤2
class at s = 1. The bank's ledger: `banked_supplied: []`; at the named
entering point 10100000 the cert-correct-filtered dodging-pair count is
72 of N=1392 (err-frac 1320/1392 ≈ 0.948) — generator-verified
provenance. -/

/-- **THE S=1 WALL AT (8,1) — THE NOT-FORM:** for EVERY fresh OFF
candidate point `p` there is a cert-correct w≤2-class member that does
NOT err at `p`, so `OrFnDatumW 2 1 a5Prefix p` is FALSE — the ∅-reading
of the emitted window. -/
theorem wall81_nosupply (p : List Bool) (hplen : p.length = 8)
    (hfresh : p ∉ a5Prefix) (hoff : satOfBits p = false) :
    ¬ OrFnDatumW 2 1 a5Prefix p := by
  rcases fresh_or_all_false8 p with ⟨j, hj1, hj2, hpj⟩ | hall
  · -- Branch A: a true bit among wires 2–7 — the distinguishing pair dodges
    have e1 : patIdx [1, j] a8 = 0 := patIdx_pair_of_bits a8 1 j a8_bit1 (a8_bitj j hj1 hj2)
    have e2 : patIdx [1, j] b8 = 2 := by rw [patIdx_pair_eq, b8_bit1, b8_bitj j hj1 hj2]; decide
    have e3 : patIdx [0, j] b8 = 0 := patIdx_pair_of_bits b8 0 j b8_bit0 (b8_bitj j hj1 hj2)
    have e4 : patIdx [0, j] a8 = 2 := by rw [patIdx_pair_eq, a8_bit0, a8_bitj j hj1 hj2]; decide
    have ez1 : patIdx [1, j] zeros8 = 0 :=
      patIdx_pair_of_bits zeros8 1 j (zeros8_getD 1) (zeros8_getD j)
    have ez2 : patIdx [0, j] zeros8 = 0 :=
      patIdx_pair_of_bits zeros8 0 j (zeros8_getD 0) (zeros8_getD j)
    have hr1 : patIdx [1, j] p ≠ patIdx [1, j] b8 :=
      patIdx_pair_ne_lo p b8 1 j hpj (b8_bitj j hj1 hj2)
    have hr2 : patIdx [0, j] p ≠ patIdx [0, j] a8 :=
      patIdx_pair_ne_lo p a8 0 j hpj (a8_bitj j hj1 hj2)
    refine dodger_kills
      [rowLeaf [1, j] b8 (nodup_1j8 j hj1 hj2), rowLeaf [0, j] a8 (nodup_0j8 j hj1 hj2)]
      (by decide) (supp_le _ _ (by decide) (by decide)) ?_ ?_
    · intro x hx
      rcases mem3_8 x hx with rfl | rfl | rfl
      · rw [b8_on]; exact or_two_left _ _ _ (rowLeaf_fires [1, j] b8 (nodup_1j8 j hj1 hj2))
      · rw [zeros8_off]
        exact or_two_false _ _ _
          (rowLeaf_silent [1, j] b8 (nodup_1j8 j hj1 hj2) zeros8 (by rw [ez1, e2]; decide))
          (rowLeaf_silent [0, j] a8 (nodup_0j8 j hj1 hj2) zeros8 (by rw [ez2, e4]; decide))
      · rw [a8_on]; exact or_two_right _ _ _ (rowLeaf_fires [0, j] a8 (nodup_0j8 j hj1 hj2))
    · rw [hoff]
      exact or_two_false _ _ p (rowLeaf_silent _ _ _ _ hr1) (rowLeaf_silent _ _ _ _ hr2)
  · cases h0 : p.getD 0 false with
    | false =>
      cases h1 : p.getD 1 false with
      | false =>
        -- the singleton pair {x1=1} ∨ {x0=1} dodges
        refine dodger_kills [leaf1, leaf0] (by decide)
          (supp_le _ _ (by decide) (by decide)) ?_ ?_
        · intro x hx; rcases mem3_8 x hx with rfl | rfl | rfl <;> decide
        · rw [hoff]; exact or_two_false _ _ p (leaf1_off p h1) (leaf0_off p h0)
      | true =>
        -- p = 01000000 ∈ cert: not a candidate
        have hp : p = b8 := p_eq_b8 p hplen h0 h1 (hall 2 (by omega) (by omega))
          (hall 3 (by omega) (by omega)) (hall 4 (by omega) (by omega))
          (hall 5 (by omega) (by omega)) (hall 6 (by omega) (by omega))
          (hall 7 (by omega) (by omega))
        subst hp
        exact absurd b8_mem hfresh
    | true =>
      cases h1 : p.getD 1 false with
      | false =>
        -- p = 10000000 ∈ cert: not a candidate
        have hp : p = a8 := p_eq_a8 p hplen h0 h1 (hall 2 (by omega) (by omega))
          (hall 3 (by omega) (by omega)) (hall 4 (by omega) (by omega))
          (hall 5 (by omega) (by omega)) (hall 6 (by omega) (by omega))
          (hall 7 (by omega) (by omega))
        subst hp
        exact absurd a8_mem hfresh
      | true =>
        -- the distinguishing pair on {x0, x1} dodges (p fresh: p ≠ any cert point)
        have hr1 : patIdx [0, 1] p ≠ patIdx [0, 1] b8 := patIdx_pair_ne_hi p b8 0 1 h0 b8_bit0
        have hr2 : patIdx [0, 1] p ≠ patIdx [0, 1] a8 := patIdx_pair_ne_lo p a8 0 1 h1 a8_bit1
        refine dodger_kills [rowLeaf [0, 1] b8 (by decide), rowLeaf [0, 1] a8 (by decide)]
          (by decide) (supp_le _ _ (by decide) (by decide)) ?_ ?_
        · intro x hx; rcases mem3_8 x hx with rfl | rfl | rfl <;> decide
        · rw [hoff]
          exact or_two_false _ _ p (rowLeaf_silent _ _ _ _ hr1) (rowLeaf_silent _ _ _ _ hr2)

/-- **THE S=1 WALL AT (8,1), THE WINDOW'S OWN ENTERING POINT (instance):**
at the named entering candidate 10100000 — the census(8,1) window's
`entering_point` (72 cert-correct-filtered dodging pairs of N=1392,
err-frac ≈ 0.948 in the bank's ledger) — the datum is BLOCKED. -/
theorem wall81_nosupply_p81 : ¬ OrFnDatumW 2 1 a5Prefix pA5 :=
  wall81_nosupply pA5 pA5_len8 pA5_fresh pA5_off

/-! ### 2. THE W=1 RE-OPENING (the counterweight)

At the A5 window's track-own w=1 class (≤ 2 leaves, per-leaf support
≤ 1) the rung-1 step is SUPPLIED at every rung. B5Y's closed row-check
`g2_rowcheck_a5_gen` (with witness `a8` = 10000000) is packaged here for
the first time into the pinned scoped datum. -/

/-- **THE W=1 RE-OPENING, THE ∀-OVER-s FORM (PROVEN):** every fresh OFF
8-point with bit 0 set carries the scoped datum at the track's own w=1
class at EVERY rung s — the banked err-frac 1.000 / dodge 0 verdicts
(N = 2 cert-correct pairs at s=1, 25 at s=2, 109 at s=3, dodging 0 at
every rung and BOTH cert readings, per the bank's `pair_ledger_fixed`
rows `a5-A5-CENSUS-PREFIX-s1/s2/s3` and `a5-A5-FOUR-EXCL-P-s1/s2/s3`)
kernel-checked in their scoped form. -/
theorem reopening_a5_w1_all_rungs (s : Nat) (p : List Bool) (hplen : p.length = 8)
    (hp0 : p.getD 0 false = true) (hoff : satOfBits p = false) :
    OrFnDatumW 1 s a5Prefix p :=
  g2_forced_leaf_supply a5Prefix a8 p s 1 a8_mem a8_on hoff
    (g2_forced_iff_rowcheck.mp (g2_rowcheck_a5_gen p hplen hp0))

/-- The A5 window's entering candidate 10100000: SUPPLIED at the track's
own w=1 class at every rung (the counterweight instance). -/
theorem reopening_a5_w1_pA5 (s : Nat) : OrFnDatumW 1 s a5Prefix pA5 :=
  reopening_a5_w1_all_rungs s pA5 pA5_len8 pA5_bit0 pA5_off

/-! #### 2b. THE EMITTED SUPPLIED BLOCK, POINTWISE (the 87-point literal
of B5Y, riding the datum) -/

/-- Every point of the banked A5 w=1 supplied block has bit 0 set
(the 87-point literal's shared shape, kernel-checked branchwise). -/
theorem supplied_a5_w1_bit0 (p : List Bool) (hp : p ∈ supplied_a5_w1) :
    p.getD 0 false = true := by
  rcases List.mem_cons.mp hp with rfl | hp
  · decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  rcases List.mem_cons.mp hp with rfl | hp
  Â· decide
  · simp at hp

/-- **THE EMITTED SUPPLIED BLOCK, FULLY SUPPLIED (PROVEN):** EVERY point
of the banked 87-point supplied block carries the scoped w=1 datum at
EVERY rung — the emitted supplied block IS the datum's satisfiability
region at the A5 window. THE HONEST SCOPE: this is the one direction
(supplied-block members are supplied); the reverse inclusion (no OTHER
fresh OFF point is supplied) is exactly the wall's paired census-class
statement at w = 2, never claimed at w = 1 here. -/
theorem supplied_a5_w1_supplied (s : Nat) (p : List Bool) (hp : p ∈ supplied_a5_w1)
    (hplen : p.length = 8) (hoff : satOfBits p = false) :
    OrFnDatumW 1 s a5Prefix p :=
  reopening_a5_w1_all_rungs s p hplen (supplied_a5_w1_bit0 p hp) hoff

/-! #### 2c. THE SECOND CERT READING (the four-excl-p reading, closed at
the row-check level — the class-dependence is not a reading artifact) -/

theorem zeros8_mem_a5ExclP : zeros8 ∈ a5ExclP := by decide
theorem a8_mem_a5ExclP : a8 ∈ a5ExclP := by decide

/-- **THE FOUR-EXCL-P READING'S ROW-CHECK, FULLY CLOSED (B5Y's
`g2_rowcheck_a5_gen` mirror at the second cert reading):** with witness
`a8` = 10000000, every ≤1 support either collides with the all-zeros OFF
anchor or — at wire 0, OFF-disjoint — forces p0 = 1. -/
theorem g2_rowcheck_a5_exclp_gen (p : List Bool) (hplen : p.length = 8)
    (hp0 : p.getD 0 false = true) : G2RowCheck a5ExclP 1 a8 p := by
  intro S hS hlen hoff
  rcases S with _ | ⟨j, S'⟩
  · exact absurd rfl (hoff zeros8 zeros8_mem_a5ExclP zeros8_off)
  · rcases S' with _ | ⟨k, S''⟩
    · rcases Nat.lt_or_ge j 8 with hj | hj
      · interval_cases j
        · simp only [patIdx]; rw [hp0]; decide
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5ExclP zeros8_off)
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5ExclP zeros8_off)
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5ExclP zeros8_off)
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5ExclP zeros8_off)
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5ExclP zeros8_off)
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5ExclP zeros8_off)
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5ExclP zeros8_off)
      · exfalso
        have h0 : patIdx [j] zeros8 = 0 :=
          patIdx_all_ge_zero zeros8 8 (by decide) [j] (ge_singleton_mem j 8 hj)
        have h1 : patIdx [j] a8 = 0 :=
          patIdx_all_ge_zero a8 8 (by decide) [j] (ge_singleton_mem j 8 hj)
        exact absurd (h0.trans h1.symm) (hoff zeros8 zeros8_mem_a5ExclP zeros8_off)
    · simp at hlen; omega

/-- **THE FOUR-EXCL-P READING'S ∀-OVER-s FORM (PROVEN):** the same scoped
datum at the second cert reading — BOTH readings agree, the
class-dependence is not a reading artifact (the bank's
`a5-A5-FOUR-EXCL-P-s1/s2/s3` rows: N = 2/25/109, dodge 0 at every rung). -/
theorem reopening_a5_exclp_all_rungs (s : Nat) (p : List Bool) (hplen : p.length = 8)
    (hp0 : p.getD 0 false = true) (hoff : satOfBits p = false) :
    OrFnDatumW 1 s a5ExclP p :=
  g2_forced_leaf_supply a5ExclP a8 p s 1 a8_mem_a5ExclP a8_on hoff
    (g2_forced_iff_rowcheck.mp (g2_rowcheck_a5_exclp_gen p hplen hp0))

/-! #### 2d. THE PACKAGED SCOPED DISCHARGES (the rung-1 step at the
track's own w=1 class, BOTH readings — the SCOPED forms; B5U's twins
carry the UNSCOPED `SelDagOne` hypotheses, which the scoping finding
F-G2c shows unsatisfiable-as-quantified whenever a cert-correct class
exists, so the scoped form is what is NEW and load-bearing here) -/

/-- **THE RUNG-1 STEP, SCOPED, CENSUS-PREFIX READING (PROVEN):** the A5
window's invariant at rung 1 plus the w=1 scoped datum at the entering
candidate 10100000 (err-frac 1.000, dodge 0, brute-force exact in the
bank) yield the extended cert's invariant at rung 2. -/
theorem trackInvDag_window_8_1_w1_scoped (hinv : CertInvDag 1 1 8 a5Prefix)
    (hdata : OrFnDatumW 1 1 a5Prefix pA5) :
    CertInvDag 2 1 8 (a5Prefix ++ [pA5]) :=
  certInvDag_extend_oneW a5Prefix 1 1 8 pA5 hinv pA5_fresh pA5_len
    (selDagOneW_of_orFnDatumW 1 1 8 a5Prefix pA5 hdata)

/-- **THE RUNG-1 STEP, SCOPED, FOUR-EXCL-P READING (PROVEN):** the same
at the reading whose extension IS the track's rung-1 cert. -/
theorem trackInvDag_window_8_1_w1_scoped_exclP (hinv : CertInvDag 1 1 8 a5ExclP)
    (hdata : OrFnDatumW 1 1 a5ExclP pA5) :
    CertInvDag 2 1 8 (a5ExclP ++ [pA5]) :=
  certInvDag_extend_oneW a5ExclP 1 1 8 pA5 hinv pA5_fresh_exclP pA5_len
    (selDagOneW_of_orFnDatumW 1 1 8 a5ExclP pA5 hdata)

/-- **THE W=1 RE-OPENING, PACKAGED (PROVEN — the schema form):** the
scoped rung-1 discharges at both readings, conjunction-form. -/
theorem trackInvDag_window_8_1_w1_scoped_both
    (hinv1 : CertInvDag 1 1 8 a5Prefix) (hdata1 : OrFnDatumW 1 1 a5Prefix pA5)
    (hinv2 : CertInvDag 1 1 8 a5ExclP) (hdata2 : OrFnDatumW 1 1 a5ExclP pA5) :
    CertInvDag 2 1 8 (a5Prefix ++ [pA5]) ∧ CertInvDag 2 1 8 (a5ExclP ++ [pA5]) :=
  ⟨trackInvDag_window_8_1_w1_scoped hinv1 hdata1,
    trackInvDag_window_8_1_w1_scoped_exclP hinv2 hdata2⟩

/-! ### 3. THE PAIRED STATEMENT (the s=1 wall is CLASS-SCOPED)

At the SAME emitted window (the A5 / census-(8,1) cert, the loop's own
three-point entering cert), the SAME fresh OFF point `p` with bit 0 set
is BLOCKED at the census w≤2 class and SUPPLIED at the track's own w=1
class — both kernel-checked. THE SCOPE: the emitted windows only (the
schema form); the census-class lift is NOT claimed. The pairing is
banked at the A5/(8,1) window only — the (6,1) window's cert carries no
banked w=1-class datum, and none is invented. -/

/-- **THE PAIRED STATEMENT (PROVEN):** at the A5/(8,1) window, for every
fresh OFF candidate `p` with bit 0 set: the rung-1 step is BLOCKED at
the census w≤2 class (`¬ OrFnDatumW 2 1`) and SUPPLIED at the track's
own w=1 class (`OrFnDatumW 1 1`) — the s=1 wall's class-dependence,
both halves kernel-checked at the emitted window. -/
theorem s1_wall_paired_8 (p : List Bool) (hplen : p.length = 8) (hfresh : p ∉ a5Prefix)
    (hoff : satOfBits p = false) (hp0 : p.getD 0 false = true) :
    ¬ OrFnDatumW 2 1 a5Prefix p ∧ OrFnDatumW 1 1 a5Prefix p :=
  ⟨wall81_nosupply p hplen hfresh hoff, reopening_a5_w1_all_rungs 1 p hplen hp0 hoff⟩

/-- **THE PAIRED STATEMENT AT THE WINDOW'S OWN ENTERING CANDIDATE
(instance, closed):** at 10100000 — the census(8,1) window's entering
point and the A5 track's rung-1 candidate — BLOCKED at the census w≤2
class (72 cert-correct-filtered dodgers of N=1392 in the bank's ledger),
SUPPLIED at the track's own w=1 class (err-frac 1.000, dodge 0, N=2) —
both kernel-checked. -/
theorem s1_wall_paired_pA5 :
    ¬ OrFnDatumW 2 1 a5Prefix pA5 ∧ OrFnDatumW 1 1 a5Prefix pA5 :=
  ⟨wall81_nosupply pA5 pA5_len8 pA5_fresh pA5_off,
    reopening_a5_w1_all_rungs 1 pA5 pA5_len8 pA5_bit0 pA5_off⟩

/-! ### 4. THE HONESTY LEDGER (what closed, what is named, what stays open) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- THE S=1 WALL'S NOT-FORM at BOTH emitted windows: `wall61_nosupply`
  (the headline; every fresh OFF length-6 candidate dodged,
  `cert6s1y`-scoped, w≤2 class at s=1) and `wall81_nosupply` (the 8-bit
  twin, `a5Prefix`-scoped); the window's-own-entering-point instances
  (`wall61_nosupply_p61` at 101000, `wall61_nosupply_p110` at 110000,
  `wall81_nosupply_p81` at 10100000); and the bank's OWN ten
  representative dodger structures at 110000, emitted as literals and
  kernel-checked (`d61_struct1..10_dodges`, packaged in
  `d61_structures_all_dodge`);
- THE W=1 RE-OPENING: `reopening_a5_w1_all_rungs` (the ∀-over-s scoped
  datum at the track's own w=1 class, from B5Y's closed row-check),
  `reopening_a5_w1_pA5`, the emitted 87-point supplied block riding the
  datum pointwise (`supplied_a5_w1_bit0`, `supplied_a5_w1_supplied`),
  the second cert reading closed (`g2_rowcheck_a5_exclp_gen`,
  `reopening_a5_exclp_all_rungs`), and the packaged SCOPED rung-1
  discharges at both readings (`trackInvDag_window_8_1_w1_scoped`,
  `..._exclP`, `..._both`) — the scoped forms the scoping finding
  demands (B5U's twins carry the unsupportable unscoped hypotheses);
- THE PAIRED STATEMENT: `s1_wall_paired_8` and the closed instance
  `s1_wall_paired_pA5` — the s=1 wall is CLASS-SCOPED, both halves
  kernel-checked at the emitted window.

**WHAT IS PROVENANCE, NOT LEAN (named, never truncated silently):**

- THE FULL 48/72 DODGER COUNTS: 48 cert-correct-filtered dodging pairs
  at 101000 of N=716 cert-correct pairs (err-frac 668/716 ≈ 0.933) and
  72 at 10100000 of N=1392 (err-frac 1320/1392 ≈ 0.948), plus the
  110000-ledger row (109 of 716, err-frac 607/716 ≈ 0.847765) and the
  w=1 pair rows (N = 2/25/109 at s = 1/2/3, dodge 0, both readings) —
  the bank's enumeration (g2_leaf_pin.json `pair_ledger_fixed`,
  `dodge_matches_banked: true` throughout), re-derived by
  `scripts/gen_block5aa.py` with exit 1 on mismatch. The size check was
  done: the full 48/72 enumeration is NOT re-emitted as Lean literals —
  the exhibited dodgers above are the witnessing class members.
- THE CLASS-IDENTITY LIFT (the enumerated census class to Lean's ∀ over
  all leaf representations): the dodger exhibits here are DIRECT (no
  lift consumed); the census's own 0-mismatch cross-checks remain
  Python-side data.

**WHAT STAYS OPEN (carried, never claimed):**

- THE (6,1) WINDOW'S W=1-CLASS READING: the bank carries no w=1-class
  datum at `cert6s1y`; none is invented and none is claimed.
- THE CENSUS-CLASS LIFT of the paired statement beyond the emitted
  windows: the schema form's standing (B5U's), untouched.
- U_CERT (the cert-shape universal): G4's territory, untouched.

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:**
every definition, theorem and datum above is a FILTER on the receipts
and the rows, never a claim about SAT or circuits. A window that fails
is a banked negative; the walls are banked as walls, the re-opening as
a re-opening.
-/

end B5AA
