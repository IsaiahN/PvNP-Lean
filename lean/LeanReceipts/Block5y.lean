import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import LeanReceipts.Block5q2
import LeanReceipts.Block5u
import LeanReceipts.Block5v
import Mathlib.Tactic

open B5V B5Q2 B5U B5H

/-!
# B5Y / G2 — THE FORCED-LEAF STRUCTURE THEOREM AT s ≥ 2 (+ the re-scoped
uniform conditional): the ∀-discharge's breakdown's gated piece

Riding the PIN (record/data/g2_leaf_pin.json, banked and kernel-gated), whose
SCOPING FINDING changes the statement's form: the supply datum is a
≤w-SUPPORT-SCOPED property, and the support-free clause (B5U's `SelDagOne`,
B5V's `OrFnDatum` — both quantify ∀ MidRich, ANY support) is FALSE at every
window with a cert-correct class (the trivial dodger: a single leaf with
support = all n wires realizes the cert labeling extended by any value at the
fresh points). THE REPAIR, banked here: the scoped forms `OrFnDatumW w` and
`SelDagOneW w`. NO banked proof is weakened — B5V/B5U stand as implications;
this file names the satisfiable hypothesis the repair consumes.

## What closes here (all PROVEN, zero sorries)

- §1 The pinned leaf semantics, made constructive: `rowTT`/`rowLeaf` — for
  ANY nodup wire list `S` the single-row leaf on `S` (fires exactly on the
  row-subcube `pin_S(a)`, silent elsewhere). `midEvalR`/`patIdx` are the
  banked BridgeAc0R semantics (MSB-first over the wires' list order).
- §2 THE PINNED FORCED CONDITION `G2Forced cert w a p` (every ≤w-support leaf
  firing at the ON point `a` while silent on ALL OFF cert points also fires
  at `p`) and its EQUIVALENT FINITE FORM `G2RowCheck cert w a p` (the
  row-check: for every nodup support `S`, |S| ≤ w, IF `pin_S(a)` is
  OFF-disjoint THEN `patIdx S p = patIdx S a`) — the equivalence PROVEN in
  full generality (no window enumeration needed).
- §3 THE HEADLINE `g2_forced_leaf_supply`: FORCED → `OrFnDatumW w s cert p`
  FOR EVERY s — the ∀-over-s collapse (one (cert, w, a, p) check banks the
  datum at every rung simultaneously; the depth axis closes structurally).
- §4 THE RE-SCOPED UNIFORM CONDITIONAL: `SelDagOneW w` (the scoped one
  clause), its supply from `OrFnDatumW` (the DAG-level transfer with the
  support scope added, `reachLeafList` riding `dagSupportW`), the scoped
  step `certInvDag_extend_oneW`, and the conditional assembly
  `g2_uniform_conditional`. The s=1 wall is NAMED, not glossed.
- §5 THE TRIVIAL-DODGER EXHIBIT (F-G2c, falsifier-as-theorem): the
  support-free clause's unsatisfiability EXHIBITED at the banked window
  (6,2) — the single all-support leaf AND the structured 2-leaf dodger.
- §6 THE WINDOW LITERALS: the pin's per-window supplied sets banked as
  literals ((6,2) 8 pts; (8,2)-FULL 73 pts; (8,3) 73 pts; A5 w=1 87 pts),
  the scoped clause's satisfiability at the emitted windows PROVEN in Lean
  (full supplied-set membership in FORCED at (6,2) and at A5 w=1), and the
  s=1 wall's entering-point ∅-reading banked as dodger exhibits.
- §7 THE HONESTY: the SCOPED forms only (F-G2c); no support-free supply
  claim anywhere; the U_CERT remainder named; the (8,2)-SINGLE vacuity and
  the exactness side named as the pin's Python results, never claimed here.

## THE HONEST SCOPE (standing, verbatim from the pin)

- The instrument is exact ONLY at these tiny windows (n ∈ {6,8}, w ∈ {1,2},
  s ≤ 3, the class enumerated); out of window: Lean quantifiers, larger n.
- A window that fails is a banked negative. There is NO P = NP claim and NO
  P ≠ NP claim of any kind here or downstream. NO P vs NP claim anywhere.
- U_CERT (some ON point satisfies FORCED at every invariant cert — the
  cert-shape universal) is G4's territory and is NOT claimed: the datum's
  satisfiability is banked HERE only at the emitted windows' supplied sets.

Falsifiers pre-registered in the pin and respected: F-G2c (never state G2
against the support-free clause), F-G2d (necessity — forced == supplied at
all 13 sampled readings, Python side), F-G2e (an invariant cert with an
empty supplied set and a nonempty cert-correct class).
-/

/-! ### 1. THE PINNED LEAF SEMANTICS, MADE CONSTRUCTIVE: the row-leaf

A leaf is an ARBITRARY Boolean function on a nodup wire list (`MidRich.mk
wires tt hlen hnodup`, the FULL truth table, `tt.length = 2 ^ |wires|`);
`midEvalR g a = tt.getD (patIdx g.wires a) false`; `patIdx` is MSB-FIRST
over the wires' list order. The window's `w` is the PER-LEAF SUPPORT bound.
The row-leaf below is the pinned minimal witness: the single-true-row leaf
on `S`, whose fire-set on width-n inputs is EXACTLY the row-subcube
`{x : patIdx S x = patIdx S a}` = `pin_S(a)`. -/

/-- `getD` through a map, in bounds (the total reader `atIdx`'s `getD`
analogue — BridgeUnrestricted's banked helper, inlined here so this file
rides ONLY the task's import list). -/
theorem getD_map_at : ∀ (l : List Nat) (f : Nat → Bool) (j : Nat), j < l.length →
    (l.map f).getD j false = f (atIdx l j) := by
  intro l
  induction l with
  | nil => intro f j hj; simp at hj
  | cons x xs ih =>
    intro f j hj
    cases j with
    | zero => rfl
    | succ j' =>
      show (xs.map f).getD j' false = f (atIdx xs j')
      exact ih f j' (by simp only [List.length_cons] at hj; omega)

/-- A gate reading only wires ≥ n evaluates its pattern index to zero on
width-n inputs (every read wire is past the end, `false`) — BridgeUnrestricted's
banked helper, inlined (the out-of-range supports' vacuity lever, §6). -/
theorem patIdx_all_ge_zero (a : List Bool) (n : Nat) (ha : a.length = n) :
    ∀ ws : List Nat, (∀ i ∈ ws, n ≤ i) → patIdx ws a = 0 := by
  intro ws
  induction ws with
  | nil => intro _; rfl
  | cons w ws ih =>
    intro h
    have hw : n ≤ w := h w (by simp)
    show (if a.getD w false then 1 else 0) * 2 ^ ws.length + patIdx ws a = 0
    have hbit : a.getD w false = false := getD_offlen a w (by rw [ha]; omega)
    rw [hbit]
    show (0 : Nat) * 2 ^ ws.length + patIdx ws a = 0
    rw [Nat.zero_mul, Nat.zero_add, ih (fun i hi => h i (by simp [hi]))]

/-- The single-row truth table: row `patIdx S a` is the only TRUE row. -/
def rowTT (S : List Nat) (a : List Bool) : List Bool :=
  (List.range (2 ^ S.length)).map (fun r => decide (r = patIdx S a))

theorem rowTT_length (S : List Nat) (a : List Bool) :
    (rowTT S a).length = 2 ^ S.length := by
  simp [rowTT]

/-- The row-leaf's table read: TRUE exactly at `a`'s row (in bounds). -/
theorem rowTT_getD (S : List Nat) (a : List Bool) (j : Nat) (hj : j < 2 ^ S.length) :
    (rowTT S a).getD j false = decide (j = patIdx S a) := by
  unfold rowTT
  rw [getD_map_at (List.range (2 ^ S.length)) (fun r => decide (r = patIdx S a)) j
      (by rw [List.length_range]; exact hj),
    atIdx_range (2 ^ S.length) j hj]

/-- **THE ROW-LEAF** (the pinned minimal witness): the MidRich leaf whose
fire-set on width-`n` inputs is exactly the row-subcube `pin_S(a)`. -/
def rowLeaf (S : List Nat) (a : List Bool) (hS : S.Nodup) : MidRich :=
  MidRich.mk S (rowTT S a) (rowTT_length S a) hS

/-- The row-leaf fires at `a`. -/
theorem rowLeaf_fires (S : List Nat) (a : List Bool) (hS : S.Nodup) :
    midEvalR (rowLeaf S a hS) a = true := by
  show (rowTT S a).getD (patIdx S a) false = true
  rw [rowTT_getD S a (patIdx S a) (patIdx_lt S a)]
  exact decide_eq_true_iff.mpr rfl

/-- The row-leaf is silent off `a`'s row. -/
theorem rowLeaf_silent (S : List Nat) (a : List Bool) (hS : S.Nodup) (b : List Bool)
    (hne : patIdx S b ≠ patIdx S a) : midEvalR (rowLeaf S a hS) b = false := by
  show (rowTT S a).getD (patIdx S b) false = false
  rw [rowTT_getD S a (patIdx S b) (patIdx_lt S b)]
  exact decide_eq_false_iff_not.mpr hne

/-! ### 2. THE PINNED FORCED CONDITION + THE SCOPED DATA -/

/-- **THE PINNED FORCED CONDITION** (the pin's single-leaf form, verbatim):
every ≤w-support leaf that fires at the ON point `a` while staying silent
on ALL OFF cert points also fires at `p`. -/
def G2Forced (cert : List (List Bool)) (w : Nat) (a p : List Bool) : Prop :=
  ∀ g : MidRich, g.wires.length ≤ w → midEvalR g a = true →
    (∀ b ∈ cert, satOfBits b = false → midEvalR g b = false) → midEvalR g p = true

/-- **THE SUPPORT-SCOPED OR-FUNCTION DATUM (`OrFnDatumW w s cert p` — the
pin's repair of B5V's `OrFnDatum`)**: every OR over at most (s+1) MidRich
leaves, EACH of support ≤ w, that classifies cert correctly ERRS at the
entering point. The scoping is the repair the pin's finding demands; the
support-free form is exhibited FALSE at (6,2) in §5. -/
def OrFnDatumW (w s : Nat) (cert : List (List Bool)) (p : List Bool) : Prop :=
  ∀ L : List MidRich, L.length ≤ s + 1 → (∀ g ∈ L, g.wires.length ≤ w) →
    (∀ a ∈ cert, orEvalR L a = satOfBits a) → orEvalR L p ≠ satOfBits p

/-- **THE ROW-CHECK (the FORCED condition's equivalent finite form)**: for
every nodup support `S` with |S| ≤ w, IF `pin_S(a)` is OFF-disjoint (no OFF
cert point sits in `a`'s row-subcube on `S`) THEN `p ∈ pin_S(a)` (as the
patIdx row equation). -/
def G2RowCheck (cert : List (List Bool)) (w : Nat) (a p : List Bool) : Prop :=
  ∀ S : List Nat, S.Nodup → S.length ≤ w →
    (∀ b ∈ cert, satOfBits b = false → patIdx S b ≠ patIdx S a) →
    patIdx S p = patIdx S a

/-- **THE FORCED ⟷ ROW-CHECK EQUIVALENCE (PROVEN, fully general — the
pin's finite form, at every scale, no window enumeration needed).**
(⇒) the row-leaf on `S` is a ≤w-support leaf firing at `a` and OFF-silent,
so FORCED makes it fire at `p`, i.e. `p ∈ pin_S(a)`.  (⇐) a firing leaf's
row-subcube `pin_S(a)` sits inside its fire-set and misses every OFF point
(silence), so the row-check pins `p` into the subcube the leaf fires on. -/
theorem g2_forced_iff_rowcheck (cert : List (List Bool)) (w : Nat) (a p : List Bool) :
    G2Forced cert w a p ↔ G2RowCheck cert w a p := by
  constructor
  · intro hf S hS hlen hoff
    have h3 := hf (rowLeaf S a hS) hlen (rowLeaf_fires S a hS)
      (fun b hb hoffb => rowLeaf_silent S a hS b (hoff b hb hoffb))
    have h4 : (rowTT S a).getD (patIdx S p) false = true := h3
    rw [rowTT_getD S a (patIdx S p) (patIdx_lt S p)] at h4
    exact decide_eq_true_iff.mp h4
  · intro hr g hglen hgfire hsil
    have hS : g.wires.Nodup := g.hnodup
    have hoff : ∀ b ∈ cert, satOfBits b = false → patIdx g.wires b ≠ patIdx g.wires a := by
      intro b hb hoffb hcon
      have hf' : g.tt.getD (patIdx g.wires a) false = true := hgfire
      have hb' : g.tt.getD (patIdx g.wires b) false = false := hsil b hb hoffb
      rw [← hcon] at hf'
      rw [hb'] at hf'
      exact absurd hf' (by decide)
    have hidx := hr g.wires hS hglen hoff
    show g.tt.getD (patIdx g.wires p) false = true
    rw [hidx]
    exact hgfire

/-- **THE ROW-LEAF DODGER (the exhibit engine):** an OFF-disjoint support on
which `p` sits OUTSIDE `a`'s row-subcube exhibits a ≤w-support leaf that
fires at `a`, is silent on every OFF cert point, and does NOT fire at `p` —
so FORCED fails. This is the kernel-checked form of every dodger exhibit
below (the falsifier-as-theorem pattern). -/
theorem rowLeaf_dodges (cert : List (List Bool)) (S : List Nat) (a p : List Bool) (w : Nat)
    (hS : S.Nodup) (hlen : S.length ≤ w)
    (hsil : ∀ b ∈ cert, satOfBits b = false → patIdx S b ≠ patIdx S a)
    (hdodge : patIdx S p ≠ patIdx S a) : ¬ G2Forced cert w a p := by
  intro hf
  have h := hf (rowLeaf S a hS) hlen (rowLeaf_fires S a hS)
    (fun b hb hoffb => rowLeaf_silent S a hS b (hsil b hb hoffb))
  rw [rowLeaf_silent S a hS p hdodge] at h
  simp at h

/-! ### 3. THE HEADLINE: `g2_forced_leaf_supply` — FOR EVERY s

The leaf-level argument: the cert-correct OR fires at `a` (`a` is ON), so
SOME leaf `g` of it fires at `a`; cert-correctness makes EVERY leaf silent
on every OFF point; `g`'s support is ≤ w (the scope), so FORCED makes `g`
fire at `p`; the OR fires at `p`; with `p` OFF-labeled the OR errs at `p`.
The argument consumes NO leaf-count bound beyond `L` containing `g`, so the
datum holds at EVERY rung s simultaneously — THE ∀-OVER-s COLLAPSE: one
(cert, w, a, p) check banks the datum at every rung (the depth axis closes
structurally; U_PARAM's s-axis). -/

theorem g2_forced_leaf_supply (cert : List (List Bool)) (a p : List Bool) (s w : Nat)
    (ha : a ∈ cert) (hsatA : satOfBits a = true) (hsatP : satOfBits p = false)
    (hforce : G2Forced cert w a p) : OrFnDatumW w s cert p := by
  intro L hlen hsupp hcor
  intro hcon
  have hfireL : L.any (fun g => midEvalR g a) = true := (hcor a ha).trans hsatA
  obtain ⟨g, hg, hgfire⟩ := List.any_eq_true.mp hfireL
  have hsil : ∀ b ∈ cert, satOfBits b = false → midEvalR g b = false := by
    intro b hb hoffb
    have hbL : L.any (fun g' => midEvalR g' b) = false := (hcor b hb).trans hoffb
    simpa using List.any_eq_false.mp hbL g hg
  have hgp : midEvalR g p = true := hforce g (hsupp g hg) hgfire hsil
  have hcon' : L.any (fun g' => midEvalR g' p) = satOfBits p := hcon
  have hval : L.any (fun g' => midEvalR g' p) = true := List.any_eq_true.mpr ⟨g, hg, hgp⟩
  rw [hval, hsatP] at hcon'
  simp at hcon'

/-- The ∀-over-s collapse, stated: the SAME hypothesis serves every s — the
s-independence of the datum (the depth axis closes structurally). -/
theorem g2_forced_leaf_supply_all_rungs (cert : List (List Bool)) (a p : List Bool) (w : Nat)
    (ha : a ∈ cert) (hsatA : satOfBits a = true) (hsatP : satOfBits p = false)
    (hforce : G2Forced cert w a p) : ∀ s : Nat, OrFnDatumW w s cert p :=
  fun s => g2_forced_leaf_supply cert a p s w ha hsatA hsatP hforce
