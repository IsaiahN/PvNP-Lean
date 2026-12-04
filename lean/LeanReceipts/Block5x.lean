import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import LeanReceipts.Block5o
import LeanReceipts.Block5j
import LeanReceipts.Block5v
import LeanReceipts.Block5u
import Mathlib.Tactic

/-!
# B5X / THE DAG-CENSUS-EXT RECEIPTS' LEAN CONSUMPTION (pieces 2-4)

The frontier's receipts' Lean consumption: the DAG-census-extension's
empirical verdicts (record/data/dag_census_ext.json, 254 KB, 28 rungs)
turned into kernel-checked theorems at the emitted windows. An INDEPENDENT
new file, touching nothing existing. The bank, riding the banked encodings
(B5H's `DagGate` = leaf | ref; B5O's `DagGateN` = leaf | ref | notref) and
B5V's class-exact machinery (`dag_function_identity`, `padding_closure`,
`orEvalR`, `reachLeafList`):

- **THE DEPTH RECEIPTS (piece 2):** at the emitted depth windows
  (n=4/5, s=4,5): the no-admissible-circuit WITNESS as a Lean theorem —
  the emitted class data (the leaf spaces `leafSpace4`/`leafSpace5`, the
  banked ≤2-wire leaf spaces, deduped by fired-set: 70/112 leaves, the
  closure census's own order) + the hard ON point's uncoverability
  kernel-checked (`decide` over the finite leaf class): NO circuit built
  from the emitted leaf space whose fired-set misses every OFF cert point
  fires at the hard ON point (the instrument's "admissible" = silent at
  the OFF points; "covers" = fires). THE HONEST SCOPE: the emitted class
  (the ≤2-wire leaf space; the enumeration scope stated in the ledger;
  the closure construction is data-side). The instrument-faithful
  corollary: at the emitted certs the class's cert-correct set is EMPTY
  (the hard ON point cannot join the cert as an err) — banked as a
  VACUITY datum, never as a supply datum (the F-A3 rule).
- **THE NOTREF ABSORPTION (piece 3):** at the emitted (n=4, s≤3) and
  (n=5, s≤3) windows: the DagGateN class's word set EQUALS the DagGate
  class's word set — kernel-checked by the finite enumeration (the two
  emitted sorted word lists are `decide`-equal: 3,178 = 3,178 at n=4;
  23,564 = 23,564 at n=5; zero notref-in-minrep, zero notref-only words,
  per the JSON). The structural reading is banked AS THEOREMS: the flip
  lemma (`flipLeaf_eval` — the notref's content beyond the ref is exactly
  `Bool.not`), the canonical-form absorption (`canonN_absorbed` — every
  notref-including canonical form's function is realized by a
  positive-only leaf list of the same support), and the embedding
  (`pos_embeds_N` — every DagGate circuit embeds into Ac0DagN with the
  same function). THE HONEST SCOPE: the class-level absorption at the
  emitted windows — the lift from arbitrary Ac0DagN circuits to the
  canonical forms (the ref/notref-chain collapse) is data-side, named in
  the ledger, NOT claimed as a general lemma.
- **THE W=3 COLLAPSE EXHIBIT (piece 4's banked negative):** the
  falsifier-as-theorem pattern (the `dichotomy_half_dies` precedent): the
  emitted exhibit — the support-3 leaf (wires [0,1,2], tt rows {2,3,4}
  true) realizing a FULL-CORRECT SAT_5 circuit at ONE gate — as Lean
  literals with the correctness+coverage kernel-checked over all 32
  inputs (`ex5_full`, `ex5_correct`, `ex5_no_errs` — the errs set is
  empty: the falsifier kills the errs datum at THIS window). THE HONEST
  SCOPE: THIS window (n=5), the counterexample banked; the transport
  boundary's w-dependence kernel-checked on the other sides (the n=4 w=3
  uncoverability witness at the s≥2 rung cert; the n=5 w=2 side = the
  depth receipts themselves), and the s=1 rows' solver-trusted packing
  verdicts flagged OUT of the kernel scope in the ledger.
- **THE PACKAGING:** per-window theorems + the packaged conjunction
  (`block5x_packaged`) + the honest-scope ledger (mirroring B5U's shape).

## §A. THE REDUCTION (the leaf-level form of the WITNESS)

Under the banked encoding a `ref` is a pure alias (B5H `dagGateVal_ref`),
so a circuit's function is the flat OR of its reachable leaves' MidRich
evals (B5V `dag_function_identity`). The OR's silence at a point is the
CONJUNCTION of the leaves' silences; the OR's firing is the DISJUNCTION
of the firings. Hence, for ANY leaf space:

  (a circuit exists that is silent at all OFF points and fires at ON)
    ⟺ (a SINGLE leaf exists that is silent at all OFF points and fires
       at ON — a "clean leaf").

The instrument's WITNESS ("no admissible circuit covers ON point p") is
therefore a LEAF-SPACE datum, and the Lean check is `decide` over the
emitted leaf list (`leafSpace4_notclean` / `leafSpace5_notclean` /
`leafSpace4w3_notclean`), consumed by the class-level theorems below at
both the OR-function level (`no_clean_datum`) and the circuit level
(`class_witness`), per window and per emitted budget. The check is
budget-independent (the proof never uses the gate bound) — the emitted
rungs' budgets (s=4,5 / s=2,3) ride the statements for parity with the
bank; the stronger budget-free reading is packaged too.

## §B. THE HONESTY

Every definition below is a FILTER on the receipts and the rows, never a
claim about SAT or circuits. There is NO P = NP claim and NO P != NP
claim of any kind here or downstream. NO P vs NP claim anywhere. A
negative datum (the w=3 collapse) is banked AS the counterexample it is;
a vacuous cell (the empty cert-correct class at the depth certs) is
banked VACUOUS, never as a supply datum. The remaining fills are named
in the ledger (§F at the file's end).
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5X

open B5H B5O B5V B5U B5J

/-! ### 0. THE HELPERS (the leaf-literal constructors, the flip, the mask) -/

/-- **THE EMPTY-SUPPORT LEAF** (the constant-`b₀` truth-table gate; the
B5Q `G0c` pattern, owned here — B5Q is not in this file's imports). -/
def G0c (b₀ : Bool) : MidRich := MidRich.mk [] [b₀] rfl List.nodup_nil

/-- **THE SINGLE-WIRE LEAF** (tt [b0, b1]; the row = the wire's bit; the
B5Q `G1` pattern, owned here). -/
def G1 (w : Nat) (b0 b1 : Bool) : MidRich :=
  MidRich.mk [w] [b0, b1] rfl (List.nodup_singleton w)

/-- **THE TWO-WIRE LEAF** (tt of length 4, MSB-first over [w1, w2]; the
B5Q `G2` pattern, owned here). -/
def G2 (w1 w2 : Nat) (hne : w1 ≠ w2) (b0 b1 b2 b3 : Bool) : MidRich :=
  MidRich.mk [w1, w2] [b0, b1, b2, b3] rfl
    (List.nodup_cons.mpr ⟨fun hmem => hne (List.mem_singleton.mp hmem),
      List.nodup_singleton w2⟩)

/-- **THE THREE-WIRE GATE** (the w=3 fragment's literal constructor; tt of
length 8, MSB-first over [w1, w2, w3] — the banked midEvalR/patIdx row
convention, the G2 pattern extended). -/
def G3 (w1 w2 w3 : Nat) (h12 : w1 ≠ w2) (h13 : w1 ≠ w3) (h23 : w2 ≠ w3)
    (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : MidRich :=
  MidRich.mk [w1, w2, w3] [b0, b1, b2, b3, b4, b5, b6, b7] rfl
    (List.nodup_cons.mpr ⟨fun hmem => by
        rcases List.mem_cons.mp hmem with h | h
        · exact h12 h
        · rcases List.mem_cons.mp h with h' | h'
          · exact h13 h'
          · exact absurd h' List.not_mem_nil,
      List.nodup_cons.mpr ⟨fun hmem => h23 (List.mem_singleton.mp hmem),
        List.nodup_singleton w3⟩⟩)

/-- The truth-table flip's row transfer (in-range only — the fallback row
is NOT negated, and `patIdx` stays in range by `patIdx_lt` + `hlen`). -/
theorem getD_map_not : ∀ (l : List Bool) (n : Nat), n < l.length →
    (l.map not).getD n false = !(l.getD n false) := by
  intro l
  induction l with
  | nil => intro n h; exact absurd h (Nat.not_lt_zero n)
  | cons x xs ih =>
    intro n h
    cases n with
    | zero => rfl
    | succ n' =>
      rw [List.map_cons, List.getD_cons_succ, List.getD_cons_succ]
      refine ih n' ?_
      have hz : n' + 1 < (x :: xs).length := h
      simp [List.length_cons] at hz
      omega

/-- **THE FLIPPED LEAF** (the notref's content beyond the ref, in leaf
form): the same wires, the truth table mapped through `Bool.not` — the
support is UNCHANGED (the structural nucleus of the notref absorption:
within the banked leaf space, the complement of a ≤w-wire function is a
≤w-wire function). -/
def flipLeaf (g : MidRich) : MidRich :=
  ⟨g.wires, g.tt.map not, by rw [List.length_map]; exact g.hlen, g.hnodup⟩

/-- **THE FLIP LEMMA (the notref's zero-bit price, in leaf form):** the
flipped leaf's value at `a` is exactly the negation of the leaf's value —
`Bool.not` is the notref's entire content beyond the ref
(B5O `notref_val_flip`'s leaf-space mirror). -/
theorem flipLeaf_eval (g : MidRich) (a : List Bool) :
    midEvalR (flipLeaf g) a = !(midEvalR g a) := by
  show (g.tt.map not).getD (patIdx g.wires a) false
      = !(g.tt.getD (patIdx g.wires a) false)
  refine getD_map_not _ _ ?_
  have h1 : patIdx g.wires a < 2 ^ g.wires.length := patIdx_lt g.wires a
  rw [← g.hlen] at h1
  exact h1

/-- **THE MASK** of a gate over the width-`n` window (bit `k` = the gate
fires at `bitsOf n k` — the instrument's mask convention, MSB-first). -/
def maskOf (n : Nat) (g : MidRich) : Nat :=
  (List.range (2 ^ n)).foldl
    (fun acc k => if midEvalR g (bitsOf n k) then acc + 2 ^ k else acc) 0

/-- The 16-bit complement (the n=4 window's atom complement). -/
def comp16 (m : Nat) : Nat := 65535 ^^^ m

/-- The 32-bit complement (the n=5 window's atom complement). -/
def comp32 (m : Nat) : Nat := 4294967295 ^^^ m

/-! ### 0b. THE LIST HELPERS (all/any extraction, the atIdx bridge) -/

/-- The conjunction-of-true extraction (own form, no Mathlib name risk). -/
theorem andP_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases ha : a with
  | false => rw [ha] at h; simp at h
  | true =>
    refine ⟨rfl, ?_⟩
    cases hb : b with
    | false => rw [ha, hb] at h; simp at h
    | true => rfl

/-- The all-check's extraction (own form). -/
theorem allP_mem {α : Type} {p : α → Bool} :
    ∀ (l : List α) (g : α), l.all p = true → g ∈ l → p g = true := by
  intro l
  induction l with
  | nil => intro g _ hmem; exact absurd hmem List.not_mem_nil
  | cons x xs ih =>
    intro g h hmem
    rw [List.all_cons] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact (andP_true h).1
    · exact ih g (andP_true h).2 hmem'

/-- The all-check's members-transfer form (the per-leaf datum). -/
theorem allP_forall {α : Type} {p : α → Bool} {l : List α}
    (h : l.all p = true) : ∀ g ∈ l, p g = true :=
  fun g hg => allP_mem l g h hg

/-- The any-check's witness extraction (own form). -/
theorem anyP_ex {α : Type} {p : α → Bool} {l : List α} (h : l.any p = true) :
    ∃ x, x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rw [List.any_cons] at h
    cases hb : p x with
    | true => exact ⟨x, List.mem_cons_self .., hb⟩
    | false =>
      rw [hb] at h
      simp only [Bool.false_or] at h
      obtain ⟨y, hy, hpy⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, hpy⟩

/-- The any-congruence over a common list (pointwise, membership-scoped). -/
theorem any_congr_mem {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.any_cons, List.any_cons, h x (List.mem_cons_self ..)]
    exact congrArg (fun b => q x || b)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- The any-congruence across a map (the mapped list's any vs the source
list's any, pointwise). -/
theorem any_map_congr {α β : Type} (f : α → β) (l : List α) (p : β → Bool)
    (q : α → Bool) (h : ∀ x ∈ l, p (f x) = q x) :
    (l.map f).any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.any_cons, List.any_cons,
        h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- The in-range `getD` membership bridge. -/
theorem getD_mem_of_lt {α : Type} [Inhabited α] (l : List α) (d : α) :
    ∀ n : Nat, n < l.length → l.getD n d ∈ l := by
  induction l with
  | nil => intro n h; exact absurd h (Nat.not_lt_zero n)
  | cons x xs ih =>
    intro n h
    cases n with
    | zero => exact List.mem_cons_self ..
    | succ n' =>
      refine List.mem_cons_of_mem _ (ih n' ?_)
      have hz : n' + 1 < (x :: xs).length := h
      simp [List.length_cons] at hz
      exact hz

/-- The `atIdx`-membership bridge (the `atIdx` accessor's in-range
membership — the B5V statements' `atIdx` form bridged to plain `∈`). -/
theorem atIdx_mem_bridge {α : Type} [Inhabited α] :
    ∀ (l : List α) (k : Nat), k < l.length → atIdx l k ∈ l := by
  intro l
  induction l with
  | nil => intro k h; exact absurd h (Nat.not_lt_zero k)
  | cons x xs ih =>
    intro k h
    cases k with
    | zero => exact List.mem_cons_self ..
    | succ k' =>
      refine List.mem_cons_of_mem _ (ih k' ?_)
      have hz : k' + 1 < (x :: xs).length := h
      simp [List.length_cons] at hz
      exact hz

/-- The `atIdx`-map transfer (in-range). -/
theorem atIdx_mapP {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) :
    ∀ (l : List α) (i : Nat), i < l.length →
      atIdx (l.map f) i = f (atIdx l i) := by
  intro l
  induction l with
  | nil => intro i h; exact absurd h (Nat.not_lt_zero i)
  | cons x xs ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i' =>
      rw [List.map_cons,
          show atIdx (f x :: xs.map f) (i' + 1) = atIdx (xs.map f) i' from rfl,
          show atIdx (x :: xs) (i' + 1) = atIdx xs i' from rfl]
      refine ih i' ?_
      have hz : i' + 1 < (x :: xs).length := h
      simp [List.length_cons] at hz
      omega

/-- The any-over-map transfer (own form). -/
theorem any_mapP {α β : Type} (f : α → β) (q : β → Bool) :
    ∀ l : List α, (l.map f).any q = l.any (fun x => q (f x)) := by
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.any_cons, List.any_cons, ih]

/-! ### 0c. THE CLASS-LEVEL FORMS (the WITNESS's two levels) -/

/-- **THE GATE MEMBERSHIP** (the emitted-class form for circuits): every
gate of `c` is a leaf whose MidRich lies in the emitted leaf list — the
class-exact hypothesis (the emitted class IS the leaf space's circuits;
the closure construction's word-set coverage is data-side, per the
ledger). -/
def GatesIn (ls : List MidRich) (c : Ac0Dag) : Prop :=
  ∀ G ∈ c.gates, ∃ g, G = DagGate.leaf g ∧ g ∈ ls

/-- The reachable leaves of a gate-member circuit all lie in the emitted
space (the reduction's membership leg; used three times below). -/
theorem reachLeaf_gates_mem (c : Ac0Dag) (ls : List MidRich)
    (hleaf : GatesIn ls c) : ∀ g ∈ reachLeafList c, g ∈ ls := by
  intro g hg
  obtain ⟨k, hklt, hkR, hkG⟩ := reachLeafList_mem c hg
  have hmem' : atIdx c.gates k ∈ c.gates := atIdx_mem_bridge c.gates k hklt
  rw [hkG] at hmem'
  rcases hleaf _ hmem' with ⟨g', hGr, hgl⟩
  rw [DagGate.leaf.inj hGr]
  exact hgl

/-- **THE NO-CLEAN-LEAF DATUM (the OR-function level, general form):** if
the emitted leaf list has NO clean leaf (kernel-checked per window), then
every leaf-list over the emitted space that is silent at all OFF points
is silent at the hard ON point — the instrument's "no admissible circuit
covers ON point p" at the OR-function level. -/
theorem no_clean_datum (ls : List MidRich) (offs : List (List Bool))
    (onp : List Bool)
    (hcheck : (ls.all (fun g => offs.any (fun a => midEvalR g a)
                            || !(midEvalR g onp))) = true)
    (L : List MidRich) (hsub : ∀ g ∈ L, g ∈ ls)
    (hsil : ∀ a ∈ offs, orEvalR L a = false) : orEvalR L onp = false := by
  cases hb : orEvalR L onp with
  | false => rfl
  | true =>
    exfalso
    have hb' : L.any (fun g => midEvalR g onp) = true := hb
    obtain ⟨g, hg, hge⟩ := List.any_eq_true.mp hb'
    have hgone : ∀ a ∈ offs, midEvalR g a = false := by
      intro a ha
      cases hb2 : midEvalR g a with
      | false => rfl
      | true =>
        have hpa := hsil a ha
        have h2 : orEvalR L a = true := List.any_eq_true.mpr ⟨g, hg, hb2⟩
        rw [h2] at hpa
        exact Bool.noConfusion hpa
    have hall := allP_forall hcheck g (hsub g hg)
    have hany : offs.any (fun a => midEvalR g a) = false := by
      cases hb3 : offs.any (fun a => midEvalR g a) with
      | true =>
        obtain ⟨a, ha, hfa⟩ := List.any_eq_true.mp hb3
        rw [hgone a ha] at hfa
        exact Bool.noConfusion hfa
      | false => rfl
    rw [hany] at hall
    simp only [Bool.false_or] at hall
    rw [hge] at hall
    simp at hall

/-- **THE CLASS WITNESS (the circuit level, general form — the DEPTH
receipts' consumption):** if the emitted leaf list has NO clean leaf,
then NO circuit built from the emitted leaf space is silent at all OFF
points and fires at the hard ON point — the no-admissible-circuit
WITNESS, kernel-checked (`decide` over the finite class) and consumed at
the emitted windows. THE REDUCTION: the firing lifts to a REACHABLE leaf
that fires (`dag_function_identity`'s both directions), silence
descends to that leaf, and the leaf lies in the emitted space (the gate
membership) — the clean-leaf check kills it. -/
theorem class_witness (ls : List MidRich) (offs : List (List Bool))
    (onp : List Bool)
    (hcheck : (ls.all (fun g => offs.any (fun a => midEvalR g a)
                            || !(midEvalR g onp))) = true)
    (c : Ac0Dag) (hleaf : GatesIn ls c)
    (hsil : ∀ a ∈ offs, evalDag c a = false) : evalDag c onp = false := by
  cases hb : evalDag c onp with
  | false => rfl
  | true =>
    exfalso
    have hfireR : orEvalR (reachLeafList c) onp = true := by
      rw [← dag_function_identity c onp]
      exact hb
    have hsilR : ∀ a ∈ offs, orEvalR (reachLeafList c) a = false := by
      intro a ha
      rw [← dag_function_identity c a]
      exact hsil a ha
    have hsub := reachLeaf_gates_mem c ls hleaf
    rw [no_clean_datum ls offs onp hcheck (reachLeafList c) hsub hsilR]
      at hfireR
    exact Bool.noConfusion hfireR

/-- **THE VACUITY COROLLARY (the F-A3 rule's form):** at a cert that
contains all the OFF points plus the hard ON point, the class's
cert-correct set is EMPTY — the hard ON point cannot join the cert as an
err (no circuit can be correct on the cert). Banked VACUOUS, never as a
supply datum. -/
theorem class_dead (ls : List MidRich) (offs : List (List Bool))
    (onp : List Bool) (cert : List (List Bool))
    (hcheck : (ls.all (fun g => offs.any (fun a => midEvalR g a)
                            || !(midEvalR g onp))) = true)
    (c : Ac0Dag) (hleaf : GatesIn ls c)
    (hcor : ∀ a ∈ cert, evalDag c a = satOfBits a)
    (hoff : ∀ a ∈ offs, a ∈ cert) (honp : onp ∈ cert)
    (hsat_off : ∀ a ∈ offs, satOfBits a = false)
    (hsat_on : satOfBits onp = true) : False := by
  have hsil : ∀ a ∈ offs, evalDag c a = false := by
    intro a ha
    rw [hcor a (hoff a ha)]
    exact hsat_off a ha
  have h1 : evalDag c onp = false := class_witness ls offs onp hcheck c hleaf hsil
  have h2 : evalDag c onp = satOfBits onp := hcor onp honp
  rw [h1, hsat_on] at h2
  exact Bool.noConfusion h2


/-! ### 1. THE EMITTED POINTS AND THE SAT PINS (the window T-table's
statuses, kernel-checked) -/

/-- The point `0100` (MSB-first; window n=4). -/
def pA4_0100 : List Bool := [false, true, false, false]
/-- The point `0000` (MSB-first; window n=4). -/
def pA4_0000 : List Bool := [false, false, false, false]
/-- The point `1000` (MSB-first; window n=4). -/
def pA4_1000 : List Bool := [true, false, false, false]
/-- The point `1001` (MSB-first; window n=4). -/
def pA4_1001 : List Bool := [true, false, false, true]
/-- The point `0101` (MSB-first; window n=4). -/
def pA4_0101 : List Bool := [false, true, false, true]
/-- The point `1010` (MSB-first; window n=4). -/
def pA4_1010 : List Bool := [true, false, true, false]
/-- The point `0110` (MSB-first; window n=4). -/
def pA4_0110 : List Bool := [false, true, true, false]
/-- The point `0001` (MSB-first; window n=4). -/
def pA4_0001 : List Bool := [false, false, false, true]
/-- The point `0010` (MSB-first; window n=4). -/
def pA4_0010 : List Bool := [false, false, true, false]
/-- The point `1100` (MSB-first; window n=4). -/
def pA4_1100 : List Bool := [true, true, false, false]

/-- The point `01000` (MSB-first; window n=5). -/
def pA5_01000 : List Bool := [false, true, false, false, false]
/-- The point `00000` (MSB-first; window n=5). -/
def pA5_00000 : List Bool := [false, false, false, false, false]
/-- The point `10000` (MSB-first; window n=5). -/
def pA5_10000 : List Bool := [true, false, false, false, false]
/-- The point `10100` (MSB-first; window n=5). -/
def pA5_10100 : List Bool := [true, false, true, false, false]
/-- The point `01100` (MSB-first; window n=5). -/
def pA5_01100 : List Bool := [false, true, true, false, false]
/-- The point `11000` (MSB-first; window n=5). -/
def pA5_11000 : List Bool := [true, true, false, false, false]

theorem pA4_0100_len : pA4_0100.length = 4 := rfl
theorem pA4_0000_len : pA4_0000.length = 4 := rfl
theorem pA4_1000_len : pA4_1000.length = 4 := rfl
theorem pA4_1001_len : pA4_1001.length = 4 := rfl
theorem pA4_0101_len : pA4_0101.length = 4 := rfl
theorem pA4_1010_len : pA4_1010.length = 4 := rfl
theorem pA4_0110_len : pA4_0110.length = 4 := rfl
theorem pA4_0001_len : pA4_0001.length = 4 := rfl
theorem pA4_0010_len : pA4_0010.length = 4 := rfl
theorem pA4_1100_len : pA4_1100.length = 4 := rfl

theorem pA5_01000_len : pA5_01000.length = 5 := rfl
theorem pA5_00000_len : pA5_00000.length = 5 := rfl
theorem pA5_10000_len : pA5_10000.length = 5 := rfl
theorem pA5_10100_len : pA5_10100.length = 5 := rfl
theorem pA5_01100_len : pA5_01100.length = 5 := rfl
theorem pA5_11000_len : pA5_11000.length = 5 := rfl

/-- The sat pins: the emitted cert points' `satOfBits`
values (the window T-table's statuses, kernel-checked). -/
theorem sat4_0100 : satOfBits pA4_0100 = true := by decide
theorem sat4_0000 : satOfBits pA4_0000 = false := by decide
theorem sat4_1000 : satOfBits pA4_1000 = true := by decide
theorem sat4_1001 : satOfBits pA4_1001 = false := by decide
theorem sat4_0101 : satOfBits pA4_0101 = true := by decide
theorem sat4_1010 : satOfBits pA4_1010 = false := by decide
theorem sat4_0110 : satOfBits pA4_0110 = true := by decide
theorem sat4_0001 : satOfBits pA4_0001 = false := by decide
theorem sat4_0010 : satOfBits pA4_0010 = false := by decide
theorem sat4_1100 : satOfBits pA4_1100 = false := by decide

theorem sat5_01000 : satOfBits pA5_01000 = true := by decide
theorem sat5_00000 : satOfBits pA5_00000 = false := by decide
theorem sat5_10000 : satOfBits pA5_10000 = true := by decide
theorem sat5_10100 : satOfBits pA5_10100 = false := by decide
theorem sat5_01100 : satOfBits pA5_01100 = true := by decide
theorem sat5_11000 : satOfBits pA5_11000 = false := by decide

/-! ### 1b. THE EMITTED CERTS (verbatim from the JSON's rows) -/

/-- The emitted DEPTH cert at n=4 (six points, verbatim from
dag_census_ext.json's depth rows; the loop's append order). -/
def cert4 : List (List Bool) :=
    [pA4_0100, pA4_0000, pA4_1000, pA4_1001, pA4_0101, pA4_1010]

/-- The emitted DEPTH cert's OFF points at n=4 (three). -/
def offCert4 : List (List Bool) :=
    [pA4_0000, pA4_1001, pA4_1010]

/-- The hard ON point at n=4 (the DEPTH rows' uncovered point). -/
def on4 : List Bool := pA4_1000

/-- The emitted DEPTH cert at n=5 (six points, verbatim). -/
def cert5 : List (List Bool) :=
    [pA5_01000, pA5_00000, pA5_10000, pA5_10100, pA5_01100, pA5_11000]

/-- The emitted DEPTH cert's OFF points at n=5 (three). -/
def offCert5 : List (List Bool) :=
    [pA5_00000, pA5_10100, pA5_11000]

/-- The hard ON point at n=5 (the DEPTH rows' uncovered point). -/
def on5 : List Bool := pA5_10000

/-- The SUPPORT-w3 rung cert at n=5 (five points, verbatim —
the COLLAPSE rows' cert: the w=3 loop grew A independently). -/
def cert5w3 : List (List Bool) :=
    [pA5_01000, pA5_00000, pA5_10000, pA5_10100, pA5_01100]

/-- The SUPPORT-w3 s>=2 rung cert's OFF points at n=4 (six —
the w=3 loop's cert at the s=2,3 rungs, verbatim; its hard ON
point is on4 again). -/
def offCert4w3 : List (List Bool) :=
    [pA4_0000, pA4_1001, pA4_1010, pA4_0001, pA4_0010, pA4_1100]

/-- The DEPTH OFF certs' members are cert members (the DEPTH
cert contains its own OFF points — the vacuity bridge). -/
theorem offCert4_mem_cert4 : ∀ a ∈ offCert4, a ∈ cert4 := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact List.mem_cons.mpr (Or.inr (Or.inl ((rfl : pA4_0000 = pA4_0000))))
  rcases List.mem_cons.mp ha with rfl | ha
  · exact List.mem_cons.mpr (Or.inr (Or.inr (Or.inr (Or.inl ((rfl : pA4_1001 = pA4_1001))))))
  rcases List.mem_cons.mp ha with rfl | ha
  · exact List.mem_cons.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((rfl : pA4_1010 = pA4_1010))))))))
  · simp at ha

theorem offCert5_mem_cert5 : ∀ a ∈ offCert5, a ∈ cert5 := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact List.mem_cons.mpr (Or.inr (Or.inl ((rfl : pA5_00000 = pA5_00000))))
  rcases List.mem_cons.mp ha with rfl | ha
  · exact List.mem_cons.mpr (Or.inr (Or.inr (Or.inr (Or.inl ((rfl : pA5_10100 = pA5_10100))))))
  rcases List.mem_cons.mp ha with rfl | ha
  · exact List.mem_cons.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((rfl : pA5_11000 = pA5_11000))))))))
  · simp at ha

/-- The hard ON points are cert members. -/
theorem on4_mem_cert4 : on4 ∈ cert4 :=
  List.mem_cons.mpr (Or.inr (Or.inr (Or.inl ((rfl : on4 = pA4_1000)))))

theorem on5_mem_cert5 : on5 ∈ cert5 :=
  List.mem_cons.mpr (Or.inr (Or.inr (Or.inl ((rfl : on5 = pA5_10000)))))

/-- The OFF points' sat pins, packaged (the vacuity bridge's
consumed form). -/
theorem hsat_off4 : ∀ a ∈ offCert4, satOfBits a = false := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact sat4_0000
  rcases List.mem_cons.mp ha with rfl | ha
  · exact sat4_1001
  rcases List.mem_cons.mp ha with rfl | ha
  · exact sat4_1010
  · simp at ha

theorem hsat_off5 : ∀ a ∈ offCert5, satOfBits a = false := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact sat5_00000
  rcases List.mem_cons.mp ha with rfl | ha
  · exact sat5_10100
  rcases List.mem_cons.mp ha with rfl | ha
  · exact sat5_11000
  · simp at ha


/-! ### 2. THE EMITTED LEAF SPACES (the banked class data: the ≤2-wire
leaf spaces at n=4/5, deduped by fired-set, the closure census's own
order — the constant-false rep heads each list, so
`cutEx_false ∈ leafSpace4/5` holds by the cons) -/

def leafSpace4 : List MidRich :=
    cutEx_false :: [
    G0c true, G1 0 false true, G1 0 true false, G1 1 false true, G1 1 true false, 
    G1 2 false true, G1 2 true false, G1 3 false true, G1 3 true false, 
    G2 0 1 (by omega) false false false true, G2 0 1 (by omega) false false true false, 
    G2 0 1 (by omega) false true false false, G2 0 1 (by omega) false true true false, 
    G2 0 1 (by omega) false true true true, G2 0 1 (by omega) true false false false, 
    G2 0 1 (by omega) true false false true, G2 0 1 (by omega) true false true true, 
    G2 0 1 (by omega) true true false true, G2 0 1 (by omega) true true true false, 
    G2 0 2 (by omega) false false false true, G2 0 2 (by omega) false false true false, 
    G2 0 2 (by omega) false true false false, G2 0 2 (by omega) false true true false, 
    G2 0 2 (by omega) false true true true, G2 0 2 (by omega) true false false false, 
    G2 0 2 (by omega) true false false true, G2 0 2 (by omega) true false true true, 
    G2 0 2 (by omega) true true false true, G2 0 2 (by omega) true true true false, 
    G2 0 3 (by omega) false false false true, G2 0 3 (by omega) false false true false, 
    G2 0 3 (by omega) false true false false, G2 0 3 (by omega) false true true false, 
    G2 0 3 (by omega) false true true true, G2 0 3 (by omega) true false false false, 
    G2 0 3 (by omega) true false false true, G2 0 3 (by omega) true false true true, 
    G2 0 3 (by omega) true true false true, G2 0 3 (by omega) true true true false, 
    G2 1 2 (by omega) false false false true, G2 1 2 (by omega) false false true false, 
    G2 1 2 (by omega) false true false false, G2 1 2 (by omega) false true true false, 
    G2 1 2 (by omega) false true true true, G2 1 2 (by omega) true false false false, 
    G2 1 2 (by omega) true false false true, G2 1 2 (by omega) true false true true, 
    G2 1 2 (by omega) true true false true, G2 1 2 (by omega) true true true false, 
    G2 1 3 (by omega) false false false true, G2 1 3 (by omega) false false true false, 
    G2 1 3 (by omega) false true false false, G2 1 3 (by omega) false true true false, 
    G2 1 3 (by omega) false true true true, G2 1 3 (by omega) true false false false, 
    G2 1 3 (by omega) true false false true, G2 1 3 (by omega) true false true true, 
    G2 1 3 (by omega) true true false true, G2 1 3 (by omega) true true true false, 
    G2 2 3 (by omega) false false false true, G2 2 3 (by omega) false false true false, 
    G2 2 3 (by omega) false true false false, G2 2 3 (by omega) false true true false, 
    G2 2 3 (by omega) false true true true, G2 2 3 (by omega) true false false false, 
    G2 2 3 (by omega) true false false true, G2 2 3 (by omega) true false true true, 
    G2 2 3 (by omega) true true false true, G2 2 3 (by omega) true true true false]

def leafSpace5 : List MidRich :=
    cutEx_false :: [
    G0c true, G1 0 false true, G1 0 true false, G1 1 false true, G1 1 true false, 
    G1 2 false true, G1 2 true false, G1 3 false true, G1 3 true false, G1 4 false true, 
    G1 4 true false, G2 0 1 (by omega) false false false true, 
    G2 0 1 (by omega) false false true false, G2 0 1 (by omega) false true false false, 
    G2 0 1 (by omega) false true true false, G2 0 1 (by omega) false true true true, 
    G2 0 1 (by omega) true false false false, G2 0 1 (by omega) true false false true, 
    G2 0 1 (by omega) true false true true, G2 0 1 (by omega) true true false true, 
    G2 0 1 (by omega) true true true false, G2 0 2 (by omega) false false false true, 
    G2 0 2 (by omega) false false true false, G2 0 2 (by omega) false true false false, 
    G2 0 2 (by omega) false true true false, G2 0 2 (by omega) false true true true, 
    G2 0 2 (by omega) true false false false, G2 0 2 (by omega) true false false true, 
    G2 0 2 (by omega) true false true true, G2 0 2 (by omega) true true false true, 
    G2 0 2 (by omega) true true true false, G2 0 3 (by omega) false false false true, 
    G2 0 3 (by omega) false false true false, G2 0 3 (by omega) false true false false, 
    G2 0 3 (by omega) false true true false, G2 0 3 (by omega) false true true true, 
    G2 0 3 (by omega) true false false false, G2 0 3 (by omega) true false false true, 
    G2 0 3 (by omega) true false true true, G2 0 3 (by omega) true true false true, 
    G2 0 3 (by omega) true true true false, G2 0 4 (by omega) false false false true, 
    G2 0 4 (by omega) false false true false, G2 0 4 (by omega) false true false false, 
    G2 0 4 (by omega) false true true false, G2 0 4 (by omega) false true true true, 
    G2 0 4 (by omega) true false false false, G2 0 4 (by omega) true false false true, 
    G2 0 4 (by omega) true false true true, G2 0 4 (by omega) true true false true, 
    G2 0 4 (by omega) true true true false, G2 1 2 (by omega) false false false true, 
    G2 1 2 (by omega) false false true false, G2 1 2 (by omega) false true false false, 
    G2 1 2 (by omega) false true true false, G2 1 2 (by omega) false true true true, 
    G2 1 2 (by omega) true false false false, G2 1 2 (by omega) true false false true, 
    G2 1 2 (by omega) true false true true, G2 1 2 (by omega) true true false true, 
    G2 1 2 (by omega) true true true false, G2 1 3 (by omega) false false false true, 
    G2 1 3 (by omega) false false true false, G2 1 3 (by omega) false true false false, 
    G2 1 3 (by omega) false true true false, G2 1 3 (by omega) false true true true, 
    G2 1 3 (by omega) true false false false, G2 1 3 (by omega) true false false true, 
    G2 1 3 (by omega) true false true true, G2 1 3 (by omega) true true false true, 
    G2 1 3 (by omega) true true true false, G2 1 4 (by omega) false false false true, 
    G2 1 4 (by omega) false false true false, G2 1 4 (by omega) false true false false, 
    G2 1 4 (by omega) false true true false, G2 1 4 (by omega) false true true true, 
    G2 1 4 (by omega) true false false false, G2 1 4 (by omega) true false false true, 
    G2 1 4 (by omega) true false true true, G2 1 4 (by omega) true true false true, 
    G2 1 4 (by omega) true true true false, G2 2 3 (by omega) false false false true, 
    G2 2 3 (by omega) false false true false, G2 2 3 (by omega) false true false false, 
    G2 2 3 (by omega) false true true false, G2 2 3 (by omega) false true true true, 
    G2 2 3 (by omega) true false false false, G2 2 3 (by omega) true false false true, 
    G2 2 3 (by omega) true false true true, G2 2 3 (by omega) true true false true, 
    G2 2 3 (by omega) true true true false, G2 2 4 (by omega) false false false true, 
    G2 2 4 (by omega) false false true false, G2 2 4 (by omega) false true false false, 
    G2 2 4 (by omega) false true true false, G2 2 4 (by omega) false true true true, 
    G2 2 4 (by omega) true false false false, G2 2 4 (by omega) true false false true, 
    G2 2 4 (by omega) true false true true, G2 2 4 (by omega) true true false true, 
    G2 2 4 (by omega) true true true false, G2 3 4 (by omega) false false false true, 
    G2 3 4 (by omega) false false true false, G2 3 4 (by omega) false true false false, 
    G2 3 4 (by omega) false true true false, G2 3 4 (by omega) false true true true, 
    G2 3 4 (by omega) true false false false, G2 3 4 (by omega) true false false true, 
    G2 3 4 (by omega) true false true true, G2 3 4 (by omega) true true false true, 
    G2 3 4 (by omega) true true true false]

/-- The emitted leaf counts (the closure census's level-1 strata:
leaves_distinct 70 at n=4, 112 at n=5 — verbatim from the JSON's
class_builds). -/
theorem leafSpace4_len : leafSpace4.length = 70 := by decide

theorem leafSpace5_len : leafSpace5.length = 112 := by decide

/-- The head pins: the emitted lists' first leaf IS the banked
constant-false rep (the padding closure's dead leaf lives in the emitted
space — the class-exact correspondence's ⇐ direction consumes this). -/
theorem cutEx_false_mem4 : cutEx_false ∈ leafSpace4 :=
  List.mem_cons.mpr (Or.inl rfl)

theorem cutEx_false_mem5 : cutEx_false ∈ leafSpace5 :=
  List.mem_cons.mpr (Or.inl rfl)

/-- **THE NO-CLEAN-LEAF CHECKS (the hard ON points' uncoverability,
kernel-checked over the emitted leaf class):** at n=4 (70 leaves) and
n=5 (112 leaves), against the DEPTH certs' three OFF points — NO leaf is
silent at all three OFF points and fires at the hard ON point. THE
INSTRUMENT'S WITNESS at the leaf level (the JSON's
"hard_on_points_no_clean_leaf: [1000]/[10000]" datum; the WITNESS
verdicts of the depth/w2 rows' uncoverability breaks). -/
theorem leafSpace4_notclean :
    (leafSpace4.all (fun g => offCert4.any (fun a => midEvalR g a)
                            || !(midEvalR g on4))) = true := by decide

theorem leafSpace5_notclean :
    (leafSpace5.all (fun g => offCert5.any (fun a => midEvalR g a)
                            || !(midEvalR g on5))) = true := by decide


/-! ### 3. THE DEPTH RECEIPTS' CONSUMPTION (the emitted depth windows:
n=4 and n=5, s=4 and s=5 — the per-window theorems) -/

/-- **THE WINDOW (n=4, s=4) — THE NO-ADMISSIBLE-CIRCUIT WITNESS (PROVEN):
** no ≤4-gate circuit built from the emitted n=4 leaf space is silent at
all three OFF cert points and fires at the hard ON point 1000 — the
emitted class data (`leafSpace4`, 70 leaves) + the hard ON point's
uncoverability, kernel-checked (`leafSpace4_notclean`'s decide). THE
HONEST SCOPE: the emitted class (the ≤2-wire leaf space); the proof is
budget-independent (the gate bound rides for parity with the emitted
rung). -/
theorem depth_witness_4_4 (c : Ac0Dag) (_hsize : dagSize c ≤ 4)
    (hleaf : GatesIn leafSpace4 c)
    (hsil : ∀ a ∈ offCert4, evalDag c a = false) : evalDag c on4 = false :=
  class_witness leafSpace4 offCert4 on4 leafSpace4_notclean c hleaf hsil

/-- **THE WINDOW (n=4, s=5):** the same witness at the ≤5-gate budget —
the emitted rung s=5 (the closure census's 4154-word class; the strata
70/748/2360/880/96 are data-side, cross-checked against the JSON). -/
theorem depth_witness_4_5 (c : Ac0Dag) (_hsize : dagSize c ≤ 5)
    (hleaf : GatesIn leafSpace4 c)
    (hsil : ∀ a ∈ offCert4, evalDag c a = false) : evalDag c on4 = false :=
  class_witness leafSpace4 offCert4 on4 leafSpace4_notclean c hleaf hsil

/-- **THE WINDOW (n=5, s=4):** the witness at the n=5 window's ≤4-gate
budget — the hard ON point 10000, the OFF cert {00000, 10100, 11000}. -/
theorem depth_witness_5_4 (c : Ac0Dag) (_hsize : dagSize c ≤ 4)
    (hleaf : GatesIn leafSpace5 c)
    (hsil : ∀ a ∈ offCert5, evalDag c a = false) : evalDag c on5 = false :=
  class_witness leafSpace5 offCert5 on5 leafSpace5_notclean c hleaf hsil

/-- **THE WINDOW (n=5, s=5):** the witness at the n=5 window's ≤5-gate
budget (the closure census's 181724-word class; the DEPTH levels at n=5
are all exact per the JSON's class_builds, so this rung's class is
class-exact). -/
theorem depth_witness_5_5 (c : Ac0Dag) (_hsize : dagSize c ≤ 5)
    (hleaf : GatesIn leafSpace5 c)
    (hsil : ∀ a ∈ offCert5, evalDag c a = false) : evalDag c on5 = false :=
  class_witness leafSpace5 offCert5 on5 leafSpace5_notclean c hleaf hsil

/-- **THE OR-FUNCTION FORMS (the class-exact level, budget-free):** the
same datum for any leaf-list over the emitted spaces — B5V's
`OrFnDatum`-shape at the emitted leaf space (no budget bound at all:
the datum is the leaf space's, not the budget's). -/
theorem depth_datum_4 (L : List MidRich) (hsub : ∀ g ∈ L, g ∈ leafSpace4)
    (hsil : ∀ a ∈ offCert4, orEvalR L a = false) : orEvalR L on4 = false :=
  no_clean_datum leafSpace4 offCert4 on4 leafSpace4_notclean L hsub hsil

theorem depth_datum_5 (L : List MidRich) (hsub : ∀ g ∈ L, g ∈ leafSpace5)
    (hsil : ∀ a ∈ offCert5, orEvalR L a = false) : orEvalR L on5 = false :=
  no_clean_datum leafSpace5 offCert5 on5 leafSpace5_notclean L hsub hsil

/-- **THE VACUITY COROLLARIES (instrument-faithful, the F-A3 rule):** at
the emitted DEPTH certs, the class's cert-correct set is EMPTY — no
≤4-gate (resp. ≤5-gate) circuit built from the emitted leaf space is
correct on all six cert points. The hard ON point cannot join the cert
as an err. Banked VACUOUS, never as a supply datum. -/
theorem depth_dead_4_4 (c : Ac0Dag) (_hsize : dagSize c ≤ 4)
    (hleaf : GatesIn leafSpace4 c)
    (hcor : ∀ a ∈ cert4, evalDag c a = satOfBits a) : False :=
  class_dead leafSpace4 offCert4 on4 cert4 leafSpace4_notclean c hleaf hcor
    offCert4_mem_cert4 on4_mem_cert4 hsat_off4 sat4_1000

theorem depth_dead_4_5 (c : Ac0Dag) (_hsize : dagSize c ≤ 5)
    (hleaf : GatesIn leafSpace4 c)
    (hcor : ∀ a ∈ cert4, evalDag c a = satOfBits a) : False :=
  class_dead leafSpace4 offCert4 on4 cert4 leafSpace4_notclean c hleaf hcor
    offCert4_mem_cert4 on4_mem_cert4 hsat_off4 sat4_1000

theorem depth_dead_5_4 (c : Ac0Dag) (_hsize : dagSize c ≤ 4)
    (hleaf : GatesIn leafSpace5 c)
    (hcor : ∀ a ∈ cert5, evalDag c a = satOfBits a) : False :=
  class_dead leafSpace5 offCert5 on5 cert5 leafSpace5_notclean c hleaf hcor
    offCert5_mem_cert5 on5_mem_cert5 hsat_off5 sat5_10000

theorem depth_dead_5_5 (c : Ac0Dag) (_hsize : dagSize c ≤ 5)
    (hleaf : GatesIn leafSpace5 c)
    (hcor : ∀ a ∈ cert5, evalDag c a = satOfBits a) : False :=
  class_dead leafSpace5 offCert5 on5 cert5 leafSpace5_notclean c hleaf hcor
    offCert5_mem_cert5 on5_mem_cert5 hsat_off5 sat5_10000

/-! ### 3b. THE CLASS-EXACT CORRESPONDENCE (B5V's `dag_fn_class_exact`
shape, at the emitted leaf space and the ≤5 budget) -/

/-- The padded tail's membership (every gate of a `padTail` block IS the
block's gate). -/
theorem padTail_mem (g : DagGate) : ∀ (k : Nat) (G : DagGate),
    G ∈ padTail g k → G = g := by
  intro k
  induction k with
  | zero => intro G hG; simp [padTail] at hG
  | succ m ih =>
    intro G hG
    have hG' : G ∈ g :: padTail g m := hG
    rcases List.mem_cons.mp hG' with rfl | hG'
    · rfl
    · exact ih G hG'

/-- The padded gates' membership (the real leaves from `L`; the dead
leaves are `cutEx_false`-shaped, and the banked constant-false rep heads
the emitted lists). -/
theorem padGates_gates_mem (ls : List MidRich) (L : List MidRich) (s : Nat)
    (hsub : ∀ g ∈ L, g ∈ ls) (hdead : cutEx_false ∈ ls) :
    ∀ G ∈ padGates L s, ∃ g, G = DagGate.leaf g ∧ g ∈ ls := by
  intro G hG
  rcases List.mem_append.mp hG with hG | hG
  · obtain ⟨g, hgl, hGe⟩ := List.mem_map.mp hG
    exact ⟨g, hGe.symm, hsub g hgl⟩
  · have hEq : G = DagGate.leaf cutEx_false := padTail_mem _ _ _ hG
    exact ⟨cutEx_false, hEq, hdead⟩

/-- **THE CLASS-EXACT CORRESPONDENCE AT n=4 (PROVEN — the both-directions
form):** the silent-at-OFF-firing-at-ON circuits over the emitted leaf
space (≤5 gates) ARE EXACTLY the silent-at-OFF-firing-at-ON leaf-lists
over the emitted space (≤5 leaves): (⇒) the function identity + the
reachable-leaf count bound; (⇐) the padding closure (the dead leaves are
the banked constant-false rep, IN the emitted space). -/
theorem depth_fn_exact4 :
    (∃ c : Ac0Dag, dagSize c ≤ 5 ∧ GatesIn leafSpace4 c ∧
      (∀ a ∈ offCert4, evalDag c a = false) ∧ evalDag c on4 = true) ↔
    (∃ L : List MidRich, L.length ≤ 5 ∧ (∀ g ∈ L, g ∈ leafSpace4) ∧
      (∀ a ∈ offCert4, orEvalR L a = false) ∧ orEvalR L on4 = true) := by
  constructor
  · rintro ⟨c, hsize, hleaf, hsil, hfire⟩
    have hsub := reachLeaf_gates_mem c leafSpace4 hleaf
    have hgl : c.gates.length ≤ 5 := hsize
    refine ⟨reachLeafList c, ?_, hsub, ?_, ?_⟩
    · have h1 := reachLeafList_length c
      omega
    · intro a ha
      rw [← dag_function_identity c a]
      exact hsil a ha
    · rw [← dag_function_identity c on4]
      exact hfire
  · rintro ⟨L, hL, hsub, hsil, hfire⟩
    have hsize5 : dagSize (padDag L 4 hL) = 5 := padGates_length L 4 hL
    refine ⟨padDag L 4 hL, by have := hsize5; omega,
      padGates_gates_mem leafSpace4 L 4 hsub cutEx_false_mem4, ?_, ?_⟩
    · intro a ha
      rw [padDag_eval L 4 hL a]
      exact hsil a ha
    · rw [padDag_eval L 4 hL on4]
      exact hfire

/-- **THE CLASS-EXACT CORRESPONDENCE AT n=5** (the same form at the
emitted n=5 leaf space). -/
theorem depth_fn_exact5 :
    (∃ c : Ac0Dag, dagSize c ≤ 5 ∧ GatesIn leafSpace5 c ∧
      (∀ a ∈ offCert5, evalDag c a = false) ∧ evalDag c on5 = true) ↔
    (∃ L : List MidRich, L.length ≤ 5 ∧ (∀ g ∈ L, g ∈ leafSpace5) ∧
      (∀ a ∈ offCert5, orEvalR L a = false) ∧ orEvalR L on5 = true) := by
  constructor
  · rintro ⟨c, hsize, hleaf, hsil, hfire⟩
    have hsub := reachLeaf_gates_mem c leafSpace5 hleaf
    have hgl : c.gates.length ≤ 5 := hsize
    refine ⟨reachLeafList c, ?_, hsub, ?_, ?_⟩
    · have h1 := reachLeafList_length c
      omega
    · intro a ha
      rw [← dag_function_identity c a]
      exact hsil a ha
    · rw [← dag_function_identity c on5]
      exact hfire
  · rintro ⟨L, hL, hsub, hsil, hfire⟩
    have hsize5 : dagSize (padDag L 4 hL) = 5 := padGates_length L 4 hL
    refine ⟨padDag L 4 hL, by have := hsize5; omega,
      padGates_gates_mem leafSpace5 L 4 hsub cutEx_false_mem5, ?_, ?_⟩
    · intro a ha
      rw [padDag_eval L 4 hL a]
      exact hsil a ha
    · rw [padDag_eval L 4 hL on5]
      exact hfire

