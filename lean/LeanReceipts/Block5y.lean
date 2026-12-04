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
  intro L hlen hsupp hcor hcon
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

/-! ### 4. THE RE-SCOPED UNIFORM CONDITIONAL

THE PIN'S REPAIR AT THE DAG LEVEL: B5U's `SelDagOne` quantifies support-FREE
(every (s+1)-gate DAG, any support) — exactly the clause the scoping finding
shows FALSE whenever a cert-correct class exists (§5 exhibits it). The
scoped one clause adds the support hypothesis the resistance clause's own
quantifier ALREADY carries (`ResistsDag` quantifies `dagSupportW c w`), so
the scoped datum drives the SAME step at the SAME strength — no banked proof
is weakened, the hypothesis is named. -/

/-- **THE SCOPED ONE CLAUSE (`SelDagOneW w` — the repair's form):** every
cert-correct (s+1)-gate DAG circuit WITH SUPPORT ≤ w errs at the entering
point. -/
def SelDagOneW (w s _n : Nat) (cert : List (List Bool)) (p : List Bool) : Prop :=
  ∀ c : Ac0Dag, dagSize c = s + 1 → dagSupportW c w →
    defeatsDag cert c → evalDag c p ≠ satOfBits p

/-- A support-bounded DAG's reachable-leaf pool rides the scope: every
reachable leaf's wire-support is ≤ w (`reachLeafList_mem` + `atIdx_mem` —
the reachable leaves ARE the DAG's gates). -/
theorem reachLeafList_supportW (c : Ac0Dag) (w : Nat) (hsupp : dagSupportW c w) :
    ∀ g ∈ reachLeafList c, g.wires.length ≤ w := by
  intro g hg
  obtain ⟨k, hk, _, hkG⟩ := reachLeafList_mem c hg
  have h0 : atIdx c.gates k ∈ c.gates := atIdx_mem c.gates k hk
  rw [hkG] at h0
  exact hsupp (DagGate.leaf g) h0

/-- **THE SCOPED CLASS-EXACT TRANSFER (PROVEN):** the scoped OR-function
datum supplies the scoped one clause — the DAG-level transfer with the
support scope added (`dag_function_identity` + the leaf-count bound + the
scope lemma above), the mirror of B5V's `misclass_class_exact`. -/
theorem selDagOneW_of_orFnDatumW (s w _n : Nat) (cert : List (List Bool)) (p : List Bool)
    (hor : OrFnDatumW w s cert p) : SelDagOneW w s _n cert p := by
  intro c hsize hsupp hcor
  have hcor' : ∀ a ∈ cert, orEvalR (reachLeafList c) a = satOfBits a :=
    fun a ha => (dag_function_identity c a).symm.trans (hcor a ha)
  have hne := hor (reachLeafList c) (reachLeafList_length_le c s hsize)
    (reachLeafList_supportW c w hsupp) hcor'
  rw [dag_function_identity c p]
  exact hne

/-- **THE SCOPED STEP (PROVEN — `certInvDag_extend_one`'s mirror with the
support scope carried):** the ONE scoped clause alone (plus freshness and
length) closes the step `CertInvDag s w n cert → CertInvDag (s+1) w n
(cert ++ [p])`. The dichotomy (`defeatsDag_or_errsOnDag`) is
class-independent; in the cert-correct half the quantified circuit's
`dagSupportW` hypothesis is exactly what the scoped clause consumes. -/
theorem certInvDag_extend_oneW (cert : List (List Bool)) (s w n : Nat) (p : List Bool)
    (hcert : CertInvDag s w n cert) (hp : p ∉ cert) (hplen : p.length = n)
    (hdata : SelDagOneW w s n cert p) :
    CertInvDag (s + 1) w n (cert ++ [p]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hcert.1 a ha
    · rw [List.mem_singleton] at ha
      rw [ha]
      exact hplen
  · refine Step.sep_extend_last cert hcert.2.1 p (fun b hb => ?_)
    refine Step.offSeparated_of_ne (fun he => ?_)
    apply hp
    rw [he]
    exact hb
  · unfold ResistsDag
    intro c hsize hsupp hwidth
    rcases defeatsDag_or_errsOnDag cert c with hcor | ⟨a, ha, hne⟩
    · exact ⟨p, by simp, hdata c hsize hsupp hcor⟩
    · exact ⟨a, List.mem_append.mpr (Or.inl ha), hne⟩

/-- **THE RE-SCOPED UNIFORM CONDITIONAL (the assembly, PROVEN):** if the
FORCED datum holds at a (cert, w) family member — an ON point `a` of the
invariant cert forcing the fresh OFF point `p` — the uniform discharge
follows AT EVERY RUNG s (the conditional composes §3's ∀-over-s collapse
with the scoped transfer and the scoped step).

THE s=1 WALL, NAMED (the honest boundary, exactly as the ledger says): the
hypothesis is DATA — at the emitted windows it is SUPPLIED at the
cert-correct rungs (§6 banks it at (6,2) and at the A5 w=1 windows) and it
READS EMPTY at the (6,1)/(8,1) w=2 walls (§6 banks the entering-point
∅-reading as dodger exhibits). The conditional is never claimed as a
uniform supply: the U_CERT remainder (some ON point satisfies FORCED at
every invariant cert — the cert-shape universal) is G4's territory, NOT
claimed here. -/
theorem g2_uniform_conditional (cert : List (List Bool)) (s w n : Nat) (p : List Bool)
    (hcert : CertInvDag s w n cert) (hp : p ∉ cert) (hplen : p.length = n)
    (hsatP : satOfBits p = false)
    (hsup : ∃ a ∈ cert, satOfBits a = true ∧ G2Forced cert w a p) :
    CertInvDag (s + 1) w n (cert ++ [p]) := by
  obtain ⟨a, ha, hsatA, hf⟩ := hsup
  exact certInvDag_extend_oneW cert s w n p hcert hp hplen
    (selDagOneW_of_orFnDatumW s w n cert p
      (g2_forced_leaf_supply cert a p s w ha hsatA hsatP hf))

/-! ### 5. THE TRIVIAL-DODGER EXHIBIT (F-G2c, the falsifier-as-theorem)

THE SCOPING FINDING, kernel-checked at the banked window (6,2): the
support-FREE clause (`B5V.OrFnDatum` as written) is UNSATISFIABLE-as-
quantified there — exhibited twice, with the pin's two dodgers:
1. the TRIVIAL dodger: a single leaf with support = ALL 6 wires realizes
   the cert labeling extended by any value at the fresh points;
2. the STRUCTURED 2-leaf dodger (supports {0,1,2} and {0,1}): its head
   leaf's support is 3 > w = 2, so it ESCAPES the scoped class — the reason
   the support-scope repair is the correct shape. -/

/-- The trivial dodger leaf at (6,2): support = all 6 wires; the table
fires exactly on the three ON cert points' rows (16 = 010000, 24 = 011000,
32 = 100000) — silent on the OFF points (0 = 000000, 40 = 101000) and on
the entering point (48 = 110000). The pin's exhibit, verbatim. -/
def dodgerLeaf6 : MidRich :=
  MidRich.mk [0, 1, 2, 3, 4, 5]
    [false, false, false, false, false, false, false, false,
     false, false, false, false, false, false, false, false,
     true, false, false, false, false, false, false, false,
     true, false, false, false, false, false, false, false,
     true, false, false, false, false, false, false, false,
     false, false, false, false, false, false, false, false,
     false, false, false, false, false, false, false, false,
     false, false, false, false, false, false, false, false]
    (by decide) (by decide)

theorem dodgerLeaf6_cert_correct : ∀ a ∈ cert6, orEvalR [dodgerLeaf6] a = satOfBits a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  · rcases List.mem_cons.mp ha with rfl | ha
    · decide
    · rcases List.mem_cons.mp ha with rfl | ha
      · decide
      · rcases List.mem_cons.mp ha with rfl | ha
        · decide
        · rcases List.mem_cons.mp ha with rfl | ha
          · decide
          · simp at ha

theorem dodgerLeaf6_at_p6 : orEvalR [dodgerLeaf6] p6 = satOfBits p6 := by decide

/-- **F-G2c EXHIBITED (the support-free clause's unsatisfiability at (6,2),
the trivial case):** the all-support leaf is cert-correct and CORRECT at
the entering point, so B5V's support-free `OrFnDatum 2 cert6 p6` is FALSE —
exactly as the pin's scoping finding states. -/
theorem support_free_OrFnDatum_fails_6_2 : ¬ OrFnDatum 2 cert6 p6 := by
  intro h
  exact absurd dodgerLeaf6_at_p6 (h [dodgerLeaf6] (by decide) dodgerLeaf6_cert_correct)

/-- The structured 2-leaf dodger's head leaf at (6,2): on {0,1,2} it fires
the row-subcube {x0=1, x1=0, x2=0} (row 4) — support 3 > w = 2. -/
def dodgerHead6 : MidRich :=
  MidRich.mk [0, 1, 2] [false, false, false, false, true, false, false, false]
    (by decide) (by decide)

/-- The structured 2-leaf dodger's tail leaf at (6,2): on {0,1} it fires
{x0=0, x1=1} (row 1). -/
def dodgerTail6 : MidRich :=
  MidRich.mk [0, 1] [false, true, false, false] (by decide) (by decide)

theorem dodgerPair6_cert_correct :
    ∀ a ∈ cert6, orEvalR [dodgerHead6, dodgerTail6] a = satOfBits a := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  · rcases List.mem_cons.mp ha with rfl | ha
    · decide
    · rcases List.mem_cons.mp ha with rfl | ha
      · decide
      · rcases List.mem_cons.mp ha with rfl | ha
        · decide
        · rcases List.mem_cons.mp ha with rfl | ha
          · decide
          · simp at ha

theorem dodgerPair6_at_p6 : orEvalR [dodgerHead6, dodgerTail6] p6 = satOfBits p6 := by
  decide

/-- **F-G2c's structured case:** the 2-leaf dodger is cert-correct and
correct at 110000 while its head support is 3 — it kills the support-free
clause yet escapes the w = 2 scope (the scope is load-bearing, not
cosmetic). -/
theorem support_free_OrFnDatum_fails_6_2_structured : ¬ OrFnDatum 2 cert6 p6 := by
  intro h
  exact absurd dodgerPair6_at_p6
    (h [dodgerHead6, dodgerTail6] (by decide) dodgerPair6_cert_correct)

/-! ### 6. THE WINDOW LITERALS + THE SATISFIABILITY AT THE EMITTED WINDOWS

The pin's per-window supplied sets banked AS LITERALS (kernel-checked data:
(6,2) 8 pts at 110***; (8,2) FULL 73 pts; (8,3) 73 pts; the A5 w=1 87 pts at
every rung), the patIdx bookkeeping the row-check's case analysis rides, and
THE SCOPED CLAUSE'S SATISFIABILITY PROVEN IN LEAN: at (6,2) and at the A5
w=1 windows the ENTIRE banked supplied set rides FORCED — one (cert, w, a,
p) check per point, and the datum holds at EVERY rung s. -/

/-- The (n=6, s=1) census window's entering certificate: A6's first three
points (010000, 000000, 100000) — the ledger's cert = A[:-1] at rung 1. -/
def cert6s1y : List (List Bool) :=
  [[false, true, false, false, false, false],
   [false, false, false, false, false, false],
   [true, false, false, false, false, false]]

/-- The (6,1) window's entering point: 101000 — it ENTERS at rung 2, so at
rung 1 it is NOT an OFF constraint (the ledger's resolution note); the
(6,2) cert's second OFF point, reused here as the rung-1 entering point. -/
def p6s1y : List Bool := [true, false, true, false, false, false]

/-- The (6,2) row-check's ON witness: 100000 (the cert's third point). -/
def a6 : List Bool := [true, false, false, false, false, false]

/-- The A5 window's ON witness: 10000000 (the cert's third point). -/
def a8 : List Bool := [true, false, false, false, false, false, false, false]

/-- The all-zeros 6-point (the OFF anchor of every 6-window). -/
def zeros6 : List Bool := [false, false, false, false, false, false]

/-- The all-zeros 8-point (the OFF anchor of every 8-window). -/
def zeros8 : List Bool :=
  [false, false, false, false, false, false, false, false]

theorem zeros6_mem_cert6 : zeros6 ∈ cert6 := by decide
theorem zeros6_off : satOfBits zeros6 = false := by decide
theorem pt101_6_mem_cert6 : p6s1y ∈ cert6 := by decide
theorem pt101_6_off : satOfBits p6s1y = false := by decide
theorem zeros8_mem_a5Prefix : zeros8 ∈ a5Prefix := by decide
theorem zeros8_off : satOfBits zeros8 = false := by decide
theorem a6_mem : a6 ∈ cert6 := by decide
theorem a6_on : satOfBits a6 = true := by decide
theorem a8_mem : a8 ∈ a5Prefix := by decide
theorem a8_on : satOfBits a8 = true := by decide
theorem p6_off : satOfBits p6 = false := by decide
theorem pA5_off : satOfBits pA5 = false := by decide
theorem p6_len6 : p6.length = 6 := by decide
theorem p6_bit0 : p6.getD 0 false = true := by decide
theorem p6_bit2 : p6.getD 2 false = false := by decide
theorem pA5_len8 : pA5.length = 8 := by decide
theorem pA5_bit0 : pA5.getD 0 false = true := by decide

/-- **THE PIN'S BANKED SUPPLIED SET, window (6,2)**: 8 points at 110***
(the ledger's banked_supplied, verbatim). -/
def supplied_6_2 : List (List Bool) :=
  [[true, true, false, false, false, false],
   [true, true, false, false, false, true],
   [true, true, false, false, true, false],
   [true, true, false, false, true, true],
   [true, true, false, true, false, false],
   [true, true, false, true, false, true],
   [true, true, false, true, true, false],
   [true, true, false, true, true, true]]

/-- **THE PIN'S BANKED SUPPLIED SET, window (8,2) FULL reading**: 73 points
(the ledger's banked_supplied, verbatim; the (8,2)-SINGLE pair-class cell is
VACUOUS under the banked F-A3 rule — never a datum — and is NOT banked as a
set here). -/
def supplied_8_2_full : List (List Bool) :=
  [[true, false, true, false, true, false, false, true],
   [true, false, true, false, true, false, true, false],
   [true, false, true, false, true, false, true, true],
   [true, false, true, false, true, true, false, false],
   [true, false, true, false, true, true, false, true],
   [true, false, true, false, true, true, true, false],
   [true, false, true, false, true, true, true, true],
   [true, false, true, true, false, true, false, false],
   [true, false, true, true, false, true, false, true],
   [true, false, true, true, false, true, true, false],
   [true, false, true, true, false, true, true, true],
   [true, false, true, true, true, false, false, false],
   [true, false, true, true, true, false, false, true],
   [true, false, true, true, true, false, true, false],
   [true, false, true, true, true, false, true, true],
   [true, false, true, true, true, true, false, false],
   [true, false, true, true, true, true, false, true],
   [true, false, true, true, true, true, true, false],
   [true, false, true, true, true, true, true, true],
   [true, true, false, false, false, false, false, false],
   [true, true, false, false, false, false, false, true],
   [true, true, false, false, false, false, true, false],
   [true, true, false, false, false, false, true, true],
   [true, true, false, false, false, true, false, false],
   [true, true, false, false, false, true, false, true],
   [true, true, false, false, false, true, true, false],
   [true, true, false, false, false, true, true, true],
   [true, true, false, false, true, false, false, false],
   [true, true, false, false, true, false, false, true],
   [true, true, false, false, true, false, true, false],
   [true, true, false, false, true, false, true, true],
   [true, true, false, false, true, true, false, false],
   [true, true, false, false, true, true, false, true],
   [true, true, false, false, true, true, true, false],
   [true, true, false, false, true, true, true, true],
   [true, true, false, true, false, false, false, false],
   [true, true, false, true, false, false, false, true],
   [true, true, false, true, false, false, true, false],
   [true, true, false, true, false, false, true, true],
   [true, true, false, true, false, true, false, false],
   [true, true, false, true, false, true, false, true],
   [true, true, false, true, false, true, true, false],
   [true, true, false, true, false, true, true, true],
   [true, true, false, true, true, false, false, false],
   [true, true, false, true, true, false, false, true],
   [true, true, false, true, true, false, true, false],
   [true, true, false, true, true, false, true, true],
   [true, true, false, true, true, true, false, false],
   [true, true, false, true, true, true, false, true],
   [true, true, false, true, true, true, true, false],
   [true, true, false, true, true, true, true, true],
   [true, true, true, false, false, true, false, false],
   [true, true, true, false, false, true, false, true],
   [true, true, true, false, false, true, true, false],
   [true, true, true, false, false, true, true, true],
   [true, true, true, false, true, false, false, true],
   [true, true, true, false, true, false, true, false],
   [true, true, true, false, true, false, true, true],
   [true, true, true, false, true, true, false, true],
   [true, true, true, false, true, true, true, false],
   [true, true, true, false, true, true, true, true],
   [true, true, true, true, false, true, false, false],
   [true, true, true, true, false, true, false, true],
   [true, true, true, true, false, true, true, false],
   [true, true, true, true, false, true, true, true],
   [true, true, true, true, true, false, false, false],
   [true, true, true, true, true, false, false, true],
   [true, true, true, true, true, false, true, false],
   [true, true, true, true, true, false, true, true],
   [true, true, true, true, true, true, false, false],
   [true, true, true, true, true, true, false, true],
   [true, true, true, true, true, true, true, false],
   [true, true, true, true, true, true, true, true]]

/-- **THE PIN'S BANKED SUPPLIED SET, window (8,3)**: 73 points (the
ledger's banked_supplied, verbatim). -/
def supplied_8_3 : List (List Bool) :=
  [[true, false, true, false, true, false, false, true],
   [true, false, true, false, true, false, true, false],
   [true, false, true, false, true, false, true, true],
   [true, false, true, false, true, true, false, false],
   [true, false, true, false, true, true, false, true],
   [true, false, true, false, true, true, true, false],
   [true, false, true, false, true, true, true, true],
   [true, false, true, true, false, true, false, false],
   [true, false, true, true, false, true, false, true],
   [true, false, true, true, false, true, true, false],
   [true, false, true, true, false, true, true, true],
   [true, false, true, true, true, false, false, false],
   [true, false, true, true, true, false, false, true],
   [true, false, true, true, true, false, true, false],
   [true, false, true, true, true, false, true, true],
   [true, false, true, true, true, true, false, false],
   [true, false, true, true, true, true, false, true],
   [true, false, true, true, true, true, true, false],
   [true, false, true, true, true, true, true, true],
   [true, true, false, false, false, false, false, false],
   [true, true, false, false, false, false, false, true],
   [true, true, false, false, false, false, true, false],
   [true, true, false, false, false, false, true, true],
   [true, true, false, false, false, true, false, false],
   [true, true, false, false, false, true, false, true],
   [true, true, false, false, false, true, true, false],
   [true, true, false, false, false, true, true, true],
   [true, true, false, false, true, false, false, false],
   [true, true, false, false, true, false, false, true],
   [true, true, false, false, true, false, true, false],
   [true, true, false, false, true, false, true, true],
   [true, true, false, false, true, true, false, false],
   [true, true, false, false, true, true, false, true],
   [true, true, false, false, true, true, true, false],
   [true, true, false, false, true, true, true, true],
   [true, true, false, true, false, false, false, false],
   [true, true, false, true, false, false, false, true],
   [true, true, false, true, false, false, true, false],
   [true, true, false, true, false, false, true, true],
   [true, true, false, true, false, true, false, false],
   [true, true, false, true, false, true, false, true],
   [true, true, false, true, false, true, true, false],
   [true, true, false, true, false, true, true, true],
   [true, true, false, true, true, false, false, false],
   [true, true, false, true, true, false, false, true],
   [true, true, false, true, true, false, true, false],
   [true, true, false, true, true, false, true, true],
   [true, true, false, true, true, true, false, false],
   [true, true, false, true, true, true, false, true],
   [true, true, false, true, true, true, true, false],
   [true, true, false, true, true, true, true, true],
   [true, true, true, false, false, true, false, false],
   [true, true, true, false, false, true, false, true],
   [true, true, true, false, false, true, true, false],
   [true, true, true, false, false, true, true, true],
   [true, true, true, false, true, false, false, true],
   [true, true, true, false, true, false, true, false],
   [true, true, true, false, true, false, true, true],
   [true, true, true, false, true, true, false, true],
   [true, true, true, false, true, true, true, false],
   [true, true, true, false, true, true, true, true],
   [true, true, true, true, false, true, false, false],
   [true, true, true, true, false, true, false, true],
   [true, true, true, true, false, true, true, false],
   [true, true, true, true, false, true, true, true],
   [true, true, true, true, true, false, false, false],
   [true, true, true, true, true, false, false, true],
   [true, true, true, true, true, false, true, false],
   [true, true, true, true, true, false, true, true],
   [true, true, true, true, true, true, false, false],
   [true, true, true, true, true, true, false, true],
   [true, true, true, true, true, true, true, false],
   [true, true, true, true, true, true, true, true]]

/-- **THE PIN'S BANKED SUPPLIED SET, the A5 w=1 windows (at EVERY rung
s1/s2/s3, both cert readings)**: 87 points (the ledger's banked_supplied,
verbatim). -/
def supplied_a5_w1 : List (List Bool) :=
  [[true, false, true, false, false, false, false, false],
   [true, false, true, false, false, false, false, true],
   [true, false, true, false, false, false, true, false],
   [true, false, true, false, false, false, true, true],
   [true, false, true, false, true, false, false, true],
   [true, false, true, false, true, false, true, false],
   [true, false, true, false, true, false, true, true],
   [true, false, true, false, true, true, false, false],
   [true, false, true, false, true, true, false, true],
   [true, false, true, false, true, true, true, false],
   [true, false, true, false, true, true, true, true],
   [true, false, true, true, false, false, false, false],
   [true, false, true, true, false, false, false, true],
   [true, false, true, true, false, false, true, false],
   [true, false, true, true, false, false, true, true],
   [true, false, true, true, false, true, false, false],
   [true, false, true, true, false, true, false, true],
   [true, false, true, true, false, true, true, false],
   [true, false, true, true, false, true, true, true],
   [true, false, true, true, true, false, false, false],
   [true, false, true, true, true, false, false, true],
   [true, false, true, true, true, false, true, false],
   [true, false, true, true, true, false, true, true],
   [true, false, true, true, true, true, false, false],
   [true, false, true, true, true, true, false, true],
   [true, false, true, true, true, true, true, false],
   [true, false, true, true, true, true, true, true],
   [true, true, false, false, false, false, false, false],
   [true, true, false, false, false, false, false, true],
   [true, true, false, false, false, false, true, false],
   [true, true, false, false, false, false, true, true],
   [true, true, false, false, false, true, false, false],
   [true, true, false, false, false, true, false, true],
   [true, true, false, false, false, true, true, false],
   [true, true, false, false, false, true, true, true],
   [true, true, false, false, true, false, false, false],
   [true, true, false, false, true, false, false, true],
   [true, true, false, false, true, false, true, false],
   [true, true, false, false, true, false, true, true],
   [true, true, false, false, true, true, false, false],
   [true, true, false, false, true, true, false, true],
   [true, true, false, false, true, true, true, false],
   [true, true, false, false, true, true, true, true],
   [true, true, false, true, false, false, false, false],
   [true, true, false, true, false, false, false, true],
   [true, true, false, true, false, false, true, false],
   [true, true, false, true, false, false, true, true],
   [true, true, false, true, false, true, false, false],
   [true, true, false, true, false, true, false, true],
   [true, true, false, true, false, true, true, false],
   [true, true, false, true, false, true, true, true],
   [true, true, false, true, true, false, false, false],
   [true, true, false, true, true, false, false, true],
   [true, true, false, true, true, false, true, false],
   [true, true, false, true, true, false, true, true],
   [true, true, false, true, true, true, false, false],
   [true, true, false, true, true, true, false, true],
   [true, true, false, true, true, true, true, false],
   [true, true, false, true, true, true, true, true],
   [true, true, true, false, false, false, false, false],
   [true, true, true, false, false, false, false, true],
   [true, true, true, false, false, true, false, false],
   [true, true, true, false, false, true, false, true],
   [true, true, true, false, false, true, true, false],
   [true, true, true, false, false, true, true, true],
   [true, true, true, false, true, false, false, true],
   [true, true, true, false, true, false, true, false],
   [true, true, true, false, true, false, true, true],
   [true, true, true, false, true, true, false, true],
   [true, true, true, false, true, true, true, false],
   [true, true, true, false, true, true, true, true],
   [true, true, true, true, false, false, false, false],
   [true, true, true, true, false, false, false, true],
   [true, true, true, true, false, false, true, false],
   [true, true, true, true, false, false, true, true],
   [true, true, true, true, false, true, false, false],
   [true, true, true, true, false, true, false, true],
   [true, true, true, true, false, true, true, false],
   [true, true, true, true, false, true, true, true],
   [true, true, true, true, true, false, false, false],
   [true, true, true, true, true, false, false, true],
   [true, true, true, true, true, false, true, false],
   [true, true, true, true, true, false, true, true],
   [true, true, true, true, true, true, false, false],
   [true, true, true, true, true, true, false, true],
   [true, true, true, true, true, true, true, false],
   [true, true, true, true, true, true, true, true]]

/-- The supplied sets' cardinalities (the ledger's counts, kernel-checked). -/
theorem supplied_6_2_len : supplied_6_2.length = 8 := by decide
theorem supplied_8_2_full_len : supplied_8_2_full.length = 73 := by decide
theorem supplied_8_3_len : supplied_8_3.length = 73 := by decide
theorem supplied_a5_w1_len : supplied_a5_w1.length = 87 := by decide

theorem p6s1y_len : p6s1y.length = 6 := by decide
theorem p6s1y_fresh : p6s1y ∉ cert6s1y := by decide

/-! #### 6a. THE patIdx BOOKKEEPING the row-check's case analysis rides -/

/-- `patIdx` through an out-of-range head wire: the head's bit reads
`false` on every width-n input, so the head contributes nothing. -/
theorem patIdx_ge_cons (w : Nat) (ws : List Nat) (x : List Bool) (n : Nat)
    (hx : x.length = n) (hw : n ≤ w) : patIdx (w :: ws) x = patIdx ws x := by
  show (if x.getD w false then 1 else 0) * 2 ^ ws.length + patIdx ws x = patIdx ws x
  rw [getD_offlen x w (by rw [hx]; omega)]
  simp

/-- A trailing out-of-range wire zeroes its own bit and keeps the leading
wire's doubled weight: the pair [j, k] with k ≥ n behaves as [j]. -/
theorem patIdx_snoc_ge (j k : Nat) (x : List Bool) (n : Nat) (hx : x.length = n)
    (hk : n ≤ k) : patIdx [j, k] x = 2 * patIdx [j] x := by
  show (if x.getD j false then 1 else 0) * 2 ^ 1
      + ((if x.getD k false then 1 else 0) * 2 ^ 0 + 0) = 2 * patIdx [j] x
  rw [getD_offlen x k (by rw [hx]; omega)]
  have hd : (if false then 1 else 0) * 2 ^ 0 + 0 = 0 := by decide
  rw [hd, Nat.add_zero]
  have hj' : patIdx [j] x = (if x.getD j false then 1 else 0) := by
    show (if x.getD j false then 1 else 0) * 2 ^ 0 + patIdx [] x
        = (if x.getD j false then 1 else 0)
    simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, patIdx]
  rw [hj']
  cases _hb : x.getD j false <;> decide

/-- A singleton's membership bound. -/
theorem ge_singleton_mem (j m : Nat) (hj : m ≤ j) : ∀ i ∈ [j], m ≤ i := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  subst hi
  exact hj

theorem cert6_len : ∀ b ∈ cert6, b.length = 6 := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · decide
  · rcases List.mem_cons.mp hb with rfl | hb
    · decide
    · rcases List.mem_cons.mp hb with rfl | hb
      · decide
      · rcases List.mem_cons.mp hb with rfl | hb
        · decide
        · rcases List.mem_cons.mp hb with rfl | hb
          · decide
          · simp at hb

/-- **THE SINGLETON ROW-CHECK AT (6,2), closed:** with witness `a6` =
100000, EVERY singleton support is either vacuous (the OFF anchors collide:
`zeros6` shares `a6`'s 0-row on wires ≥ 1; 101000 shares the wire-0 row) or
— at wire 0, OFF-disjoint — forces `p`'s bit 0 to `a6`'s. -/
theorem g2_singleton_rowcheck_6 (p : List Bool) (j : Nat)
    (hoff1 : ∀ b ∈ cert6, satOfBits b = false → patIdx [j] b ≠ patIdx [j] a6) :
    patIdx [j] p = patIdx [j] a6 := by
  rcases Nat.lt_or_ge j 6 with hj | hj
  · interval_cases j
    · exact absurd rfl (hoff1 p6s1y pt101_6_mem_cert6 pt101_6_off)
    · exact absurd rfl (hoff1 zeros6 zeros6_mem_cert6 zeros6_off)
    · exact absurd rfl (hoff1 zeros6 zeros6_mem_cert6 zeros6_off)
    · exact absurd rfl (hoff1 zeros6 zeros6_mem_cert6 zeros6_off)
    · exact absurd rfl (hoff1 zeros6 zeros6_mem_cert6 zeros6_off)
    · exact absurd rfl (hoff1 zeros6 zeros6_mem_cert6 zeros6_off)
  · exfalso
    have h0 : patIdx [j] zeros6 = 0 :=
      patIdx_all_ge_zero zeros6 6 (by decide) [j] (ge_singleton_mem j 6 hj)
    have h1 : patIdx [j] a6 = 0 :=
      patIdx_all_ge_zero a6 6 (by decide) [j] (ge_singleton_mem j 6 hj)
    exact absurd (h0.trans h1.symm) (hoff1 zeros6 zeros6_mem_cert6 zeros6_off)

/-- **THE ROW-CHECK AT (6,2), FULLY CLOSED (arbitrary supports):** with
witness `a6` = 100000, EVERY nodup support of size ≤ 2 either collides with
an OFF anchor (the empty support, every singleton ≥ 1, every pair without
wire 0, every pair containing an out-of-range wire), collides with 101000
(every pair containing wire 0 but not wire 2), or is OFF-disjoint exactly
at {0,2}/{2,0} — where the conclusion is `p`'s bits: p0 = 1, p2 = 0. So
`G2RowCheck cert6 2 a6 p` holds for EVERY 6-bit p with p0 = 1, p2 = 0. -/
theorem g2_rowcheck_6_2_gen (p : List Bool) (hplen : p.length = 6)
    (hp0 : p.getD 0 false = true) (hp2 : p.getD 2 false = false) :
    G2RowCheck cert6 2 a6 p := by
  intro S hS hlen hoff
  rcases S with _ | ⟨j, S'⟩
  · exact absurd rfl (hoff zeros6 zeros6_mem_cert6 zeros6_off)
  · rcases S' with _ | ⟨k, S''⟩
    · exact g2_singleton_rowcheck_6 p j hoff
    · rcases S'' with _ | ⟨m, S'''⟩
      · rcases Nat.lt_or_ge j 6 with hj | hj
        · rcases Nat.lt_or_ge k 6 with hk | hk
          · -- both live: enumerate the 36 ordered pairs
            interval_cases j <;> interval_cases k <;>
              first
                | exact absurd rfl (hoff zeros6 zeros6_mem_cert6 zeros6_off)
                | exact absurd rfl (hoff p6s1y pt101_6_mem_cert6 pt101_6_off)
                | (simp only [patIdx]; rw [hp0, hp2]; decide)
          · -- k ≥ 6: the pair behaves as the singleton [j]
            have h2 : ∀ x : List Bool, x.length = 6 → patIdx [j, k] x = 2 * patIdx [j] x :=
              fun x hx => patIdx_snoc_ge j k x 6 hx hk
            have hoff1 : ∀ b ∈ cert6, satOfBits b = false → patIdx [j] b ≠ patIdx [j] a6 := by
              intro b hb hoffb hcon
              apply hoff b hb hoffb
              rw [h2 b (cert6_len b hb), h2 a6 rfl, hcon]
            rw [h2 p hplen, h2 a6 rfl, g2_singleton_rowcheck_6 p j hoff1]
        · -- j ≥ 6: the pair behaves as the singleton [k]
          have h2 : ∀ x : List Bool, x.length = 6 → patIdx [j, k] x = patIdx [k] x := by
            intro x hx
            show (if x.getD j false then 1 else 0) * 2 + patIdx [k] x = patIdx [k] x
            rw [getD_offlen x j (by rw [hx]; omega)]
            simp
          have hoff1 : ∀ b ∈ cert6, satOfBits b = false → patIdx [k] b ≠ patIdx [k] a6 := by
            intro b hb hoffb hcon
            apply hoff b hb hoffb
            rw [h2 b (cert6_len b hb), h2 a6 rfl, hcon]
          rw [h2 p hplen, h2 a6 rfl, g2_singleton_rowcheck_6 p k hoff1]
      · simp at hlen

/-- **THE SINGLETON ROW-CHECK AT THE A5 w=1 WINDOW, closed:** with witness
`a8` = 10000000, the empty support and every singleton ≥ 1 (in or out of
range) collide with the all-zeros OFF anchor; the wire-0 singleton is
OFF-disjoint and forces p0 = 1. -/
theorem g2_rowcheck_a5_gen (p : List Bool) (_hplen : p.length = 8)
    (hp0 : p.getD 0 false = true) : G2RowCheck a5Prefix 1 a8 p := by
  intro S hS hlen hoff
  rcases S with _ | ⟨j, S'⟩
  · exact absurd rfl (hoff zeros8 zeros8_mem_a5Prefix zeros8_off)
  · rcases S' with _ | ⟨k, S''⟩
    · rcases Nat.lt_or_ge j 8 with hj | hj
      · interval_cases j
        · simp only [patIdx]; rw [hp0]; decide
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5Prefix zeros8_off)
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5Prefix zeros8_off)
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5Prefix zeros8_off)
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5Prefix zeros8_off)
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5Prefix zeros8_off)
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5Prefix zeros8_off)
        · exact absurd rfl (hoff zeros8 zeros8_mem_a5Prefix zeros8_off)
      · exfalso
        have h0 : patIdx [j] zeros8 = 0 :=
          patIdx_all_ge_zero zeros8 8 (by decide) [j] (ge_singleton_mem j 8 hj)
        have h1 : patIdx [j] a8 = 0 :=
          patIdx_all_ge_zero a8 8 (by decide) [j] (ge_singleton_mem j 8 hj)
        exact absurd (h0.trans h1.symm) (hoff zeros8 zeros8_mem_a5Prefix zeros8_off)
    · simp at hlen

/-! #### 6b. THE SATISFIABILITY AT THE EMITTED WINDOWS (PROVEN IN LEAN)

The banked supplied sets' per-point properties (kernel-checked by `decide`
over the literal lists), then the FULL supplied-set membership in FORCED at
(6,2) and at the A5 w=1 windows — the scoped clause is SATISFIABLE at the
emitted windows, from the banked family members. The (8,2)-FULL and (8,3)
sets are banked as literals with their per-point properties; their
per-point FORCED memberships are the pin's Python exactness (F-G2d's
necessity side), consumed per window as hypotheses via §4's conditional,
NOT claimed here. -/

theorem supplied_6_2_props (p : List Bool) (hp : p ∈ supplied_6_2) :
    p.length = 6 ∧ p.getD 0 false = true ∧ p.getD 2 false = false ∧ satOfBits p = false := by
  have h : (supplied_6_2.all fun q => decide (q.length = 6 ∧ q.getD 0 false = true ∧
      q.getD 2 false = false ∧ satOfBits q = false)) = true := by decide
  exact decide_eq_true_iff.mp (List.all_eq_true.mp h p hp)

theorem supplied_a5_w1_props (p : List Bool) (hp : p ∈ supplied_a5_w1) :
    p.length = 8 ∧ p.getD 0 false = true ∧ satOfBits p = false := by
  have h : (supplied_a5_w1.all fun q => decide (q.length = 8 ∧ q.getD 0 false = true ∧
      satOfBits q = false)) = true := by decide
  exact decide_eq_true_iff.mp (List.all_eq_true.mp h p hp)

/-- The (8,2)-FULL supplied set's per-point properties (the set banked as
literals; NO membership-in-FORCED claim is made here — see the honesty
notes: the per-point memberships ride §4's conditional as hypotheses). -/
theorem supplied_8_2_full_props (p : List Bool) (hp : p ∈ supplied_8_2_full) :
    p.length = 8 ∧ p.getD 0 false = true ∧ satOfBits p = false := by
  have h : (supplied_8_2_full.all fun q => decide (q.length = 8 ∧ q.getD 0 false = true ∧
      satOfBits q = false)) = true := by decide
  exact decide_eq_true_iff.mp (List.all_eq_true.mp h p hp)

/-- The (8,3) supplied set's per-point properties (same honest scoping). -/
theorem supplied_8_3_props (p : List Bool) (hp : p ∈ supplied_8_3) :
    p.length = 8 ∧ p.getD 0 false = true ∧ satOfBits p = false := by
  have h : (supplied_8_3.all fun q => decide (q.length = 8 ∧ q.getD 0 false = true ∧
      satOfBits q = false)) = true := by decide
  exact decide_eq_true_iff.mp (List.all_eq_true.mp h p hp)

theorem p6_mem_supplied : p6 ∈ supplied_6_2 := by decide
theorem pA5_mem_supplied : pA5 ∈ supplied_a5_w1 := by decide

/-- **THE FORCED MEMBERSHIP AT (6,2), FULL SET:** every one of the 8 banked
supplied points rides FORCED at the (cert6, 2) family member `a6` = 100000. -/
theorem supplied_6_2_forced : ∀ p ∈ supplied_6_2, G2Forced cert6 2 a6 p := by
  intro p hp
  obtain ⟨h1, h2, h3, _⟩ := supplied_6_2_props p hp
  exact (g2_forced_iff_rowcheck cert6 2 a6 p).mpr (g2_rowcheck_6_2_gen p h1 h2 h3)

/-- **THE FORCED MEMBERSHIP AT THE A5 w=1 WINDOWS, FULL SET:** every one of
the 87 banked supplied points rides FORCED at the (a5Prefix, 1) family
member `a8` = 10000000. -/
theorem supplied_a5_w1_forced : ∀ p ∈ supplied_a5_w1, G2Forced a5Prefix 1 a8 p := by
  intro p hp
  obtain ⟨h1, h2, _⟩ := supplied_a5_w1_props p hp
  exact (g2_forced_iff_rowcheck a5Prefix 1 a8 p).mpr (g2_rowcheck_a5_gen p h1 h2)

/-- **THE SCOPED CLAUSE'S SATISFIABILITY AT (6,2) — at EVERY rung s:** each
supplied point's datum holds for all s (the ∀-over-s collapse consumed). -/
theorem supplied_6_2_supply (p : List Bool) (hp : p ∈ supplied_6_2) (s : Nat) :
    OrFnDatumW 2 s cert6 p := by
  obtain ⟨_, _, _, h4⟩ := supplied_6_2_props p hp
  exact g2_forced_leaf_supply cert6 a6 p s 2 a6_mem a6_on h4 (supplied_6_2_forced p hp)

/-- **THE SCOPED CLAUSE'S SATISFIABILITY AT THE A5 w=1 WINDOWS — at every
rung s. -/
theorem supplied_a5_w1_supply (p : List Bool) (hp : p ∈ supplied_a5_w1) (s : Nat) :
    OrFnDatumW 1 s a5Prefix p := by
  obtain ⟨_, _, h3⟩ := supplied_a5_w1_props p hp
  exact g2_forced_leaf_supply a5Prefix a8 p s 1 a8_mem a8_on h3 (supplied_a5_w1_forced p hp)

/-- The (6,2) entering point's instance (110000, the first supplied point). -/
theorem window_6_2_supply_entering (s : Nat) : OrFnDatumW 2 s cert6 p6 :=
  supplied_6_2_supply p6 p6_mem_supplied s

/-- The A5 entering point's instance (10100000, the first supplied point). -/
theorem window_a5_w1_supply_entering (s : Nat) : OrFnDatumW 1 s a5Prefix pA5 :=
  supplied_a5_w1_supply pA5 pA5_mem_supplied s

/-- The scoped one clause at (6,2), every rung. -/
theorem selDagOneW_6_2 (s : Nat) : SelDagOneW 2 s 6 cert6 p6 :=
  selDagOneW_of_orFnDatumW s 2 6 cert6 p6 (window_6_2_supply_entering s)

/-- The scoped one clause at the A5 w=1 windows, every rung. -/
theorem selDagOneW_a5_w1 (s : Nat) : SelDagOneW 1 s 8 a5Prefix pA5 :=
  selDagOneW_of_orFnDatumW s 1 8 a5Prefix pA5 (window_a5_w1_supply_entering s)

/-- **THE RE-SCOPED UNIFORM CONDITIONAL AT (6,2):** the rung-2 invariant
plus the pinned FORCED datum close the rung-3 step — the datum itself is
the banked §6b membership (no further hypothesis), the scoped counterpart
of B5V's `window_6_2_class_exact`. -/
theorem window_6_2_uniform (hcert : CertInvDag 2 2 6 cert6) (hp : p6 ∉ cert6) :
    CertInvDag 3 2 6 (cert6 ++ [p6]) :=
  g2_uniform_conditional cert6 2 2 6 p6 hcert hp p6_len6 p6_off
    ⟨a6, a6_mem, a6_on, supplied_6_2_forced p6 p6_mem_supplied⟩

/-- **THE RE-SCOPED UNIFORM CONDITIONAL AT THE A5 w=1 WINDOWS:** the
rung-1 invariant plus the pinned FORCED datum close the rung-2 step — the
scoped counterpart of B5V's `window_8_1_w1_class_exact`. -/
theorem window_a5_w1_uniform (hcert : CertInvDag 1 1 8 a5Prefix) (hp : pA5 ∉ a5Prefix) :
    CertInvDag 2 1 8 (a5Prefix ++ [pA5]) :=
  g2_uniform_conditional a5Prefix 1 1 8 pA5 hcert hp pA5_len8 pA5_off
    ⟨a8, a8_mem, a8_on, supplied_a5_w1_forced pA5 pA5_mem_supplied⟩

/-! #### 6c. THE s=1 WALL, NAMED (the honest boundary)

At (6,1)/(8,1) — the w = 2 census class at rung 1 — the condition READS
EMPTY at the entering points: NO ON cert point forces the entering point,
because EVERY ON point admits a ≤2-support dodging leaf (the ledger's
supplied sets at those windows are empty; the pin's resolution note: at
rung 1 the entering point is NOT an OFF constraint, so the per-window OFF
set is {zeros} only — and the dodgers below are exactly the pinned
single-row leaves on {1,2}/{0,2} that fire at the ON point, stay silent on
zeros, and miss the entering point). -/

theorem off_silent_6_1_a1 (b : List Bool) (hb : b ∈ cert6s1y)
    (hoffb : satOfBits b = false) :
    patIdx [1, 2] b ≠ patIdx [1, 2] [false, true, false, false, false, false] := by
  rcases List.mem_cons.mp hb with rfl | hb
  · exact absurd hoffb (by decide)
  · rcases List.mem_cons.mp hb with rfl | hb
    · decide
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hoffb (by decide)
      · simp at hb

theorem off_silent_6_1_a2 (b : List Bool) (hb : b ∈ cert6s1y)
    (hoffb : satOfBits b = false) :
    patIdx [0, 2] b ≠ patIdx [0, 2] [true, false, false, false, false, false] := by
  rcases List.mem_cons.mp hb with rfl | hb
  · decide
  · rcases List.mem_cons.mp hb with rfl | hb
    · decide
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hoffb (by decide)
      · simp at hb

/-- **THE (6,1) WALL, ENTERING-POINT ∅-READING:** no ON point of the (6,1)
cert forces the entering point 101000 at the w = 2 class. -/
theorem g2_s1_wall_6_1 :
    ¬ ∃ a : List Bool, a ∈ cert6s1y ∧ satOfBits a = true ∧ G2Forced cert6s1y 2 a p6s1y := by
  rintro ⟨a, ha, hsat, hf⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact rowLeaf_dodges cert6s1y [1, 2] [false, true, false, false, false, false] p6s1y 2
      (by decide) (by decide) off_silent_6_1_a1 (by decide) hf
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact absurd hsat (by decide)
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact rowLeaf_dodges cert6s1y [0, 2] [true, false, false, false, false, false] p6s1y 2
          (by decide) (by decide) off_silent_6_1_a2 (by decide) hf
      · simp at ha

theorem off_silent_8_1_a1 (b : List Bool) (hb : b ∈ a5Prefix)
    (hoffb : satOfBits b = false) :
    patIdx [1, 2] b ≠ patIdx [1, 2] [false, true, false, false, false, false, false, false] := by
  rcases List.mem_cons.mp hb with rfl | hb
  · exact absurd hoffb (by decide)
  · rcases List.mem_cons.mp hb with rfl | hb
    · decide
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hoffb (by decide)
      · simp at hb

theorem off_silent_8_1_a2 (b : List Bool) (hb : b ∈ a5Prefix)
    (hoffb : satOfBits b = false) :
    patIdx [0, 2] b ≠ patIdx [0, 2] [true, false, false, false, false, false, false, false] := by
  rcases List.mem_cons.mp hb with rfl | hb
  · decide
  · rcases List.mem_cons.mp hb with rfl | hb
    · decide
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd hoffb (by decide)
      · simp at hb

/-- **THE (8,1) WALL, ENTERING-POINT ∅-READING:** no ON point of the A5
prefix cert forces the entering point 10100000 at the w = 2 class. -/
theorem g2_s1_wall_8_1 :
    ¬ ∃ a : List Bool, a ∈ a5Prefix ∧ satOfBits a = true ∧ G2Forced a5Prefix 2 a pA5 := by
  rintro ⟨a, ha, hsat, hf⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact rowLeaf_dodges a5Prefix [1, 2] [false, true, false, false, false, false, false, false]
      pA5 2 (by decide) (by decide) off_silent_8_1_a1 (by decide) hf
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact absurd hsat (by decide)
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact rowLeaf_dodges a5Prefix [0, 2] [true, false, false, false, false, false, false, false]
          pA5 2 (by decide) (by decide) off_silent_8_1_a2 (by decide) hf
      · simp at ha

/-! ### 7. THE HONESTY (the standing scope, with the machine-checked witness)

- **F-G2c RESPECTED**: every supply statement in this file is SCOPED
  (`OrFnDatumW` / `SelDagOneW`); the support-free clause is exhibited FALSE
  at (6,2) twice (§5), never claimed. The two readings DIVERGE at the
  banked window — kernel-checked below (`scoped_and_support_free_diverge`):
  the scoped clause HOLDS at (6,2) while the support-free clause FAILS, so
  the scoping repair is load-bearing, not cosmetic.
- **F-G2d NAMED, NOT CLAIMED IN LEAN**: the necessity direction (nothing
  beyond the banked supplied sets is forced — forced == supplied at all 13
  sampled readings) is the pin's Python cross-check; this file banks the
  SUFFICIENCY direction only (FORCED → supply, fully general).
- **F-G2e STANDING**: an invariant cert at the tracked parameters (s ≥ 2)
  with an empty supplied set and a NONEMPTY cert-correct class would kill
  even the re-scoped uniform push; no such cert is claimed absent here.
- **U_CERT NAMED, NOT CLAIMED**: the cert-shape universal (some ON point
  satisfies FORCED at every invariant cert) is G4's territory. §4's
  conditional consumes it AS A HYPOTHESIS; §6b banks it ONLY at the emitted
  windows' supplied sets, from the banked family members (a6 at (6,2), a8
  at the A5 w=1 windows).
- **THE s=1 WALL NAMED**: at (6,1)/(8,1) (w = 2) the condition reads EMPTY
  at the entering points (dodger exhibits, banked); the w = 1 A5 windows
  SUPPLY (banked). Supply is a (cert, w)-level property — F-A1's finding,
  now with the pinned mechanism; the cert GROWS with the rung (cert =
  A[:-1]), which is exactly how (6,1) differs from (6,2).
- **(8,2)-SINGLE**: the pair-class cell is VACUOUS (no cert-correct ≤3-leaf
  OR-function exists — the banked F-A3 rule: never a datum); named in the
  comments at §6's literals, not formalized here.
- **THE LEAF-SEMANTICS PIN RESPECTED**: leaves are arbitrary Boolean
  functions on nodup wire lists (the FULL truth table, `midEvalR`/`patIdx`
  MSB-first over the list order — BridgeAc0R's banked encoding, never
  re-invented); the truth-table class is strictly richer than the
  literal-subcube reading (F-G2b does not fire: the forced-leaf form was
  re-derived on the pinned class and §6's row-checks close on it).
- **SCOPE OF EXACTNESS**: the window literals are exact ONLY at these tiny
  windows (n ∈ {6,8}, w ∈ {1,2}, s ≤ 3, the class enumerated); out of
  window: Lean quantifiers, larger n.
- **NO P = NP claim and NO P ≠ NP claim of any kind is made in this file
  or downstream. NO P vs NP claim anywhere.** -/

/-- **THE MACHINE-CHECKED DIVERGENCE (F-G2c's witness, packaged):** at the
banked window (6,2) the SCOPED datum HOLDS (the entering point's supply at
rung 2, from §6b) while the SUPPORT-FREE datum FAILS (§5's trivial-dodger
exhibit) — the scoping repair is exactly what separates a satisfiable
hypothesis from an unsatisfiable-as-quantified one. -/
theorem scoped_and_support_free_diverge :
    OrFnDatumW 2 2 cert6 p6 ∧ ¬ OrFnDatum 2 cert6 p6 :=
  ⟨window_6_2_supply_entering 2, support_free_OrFnDatum_fails_6_2⟩
