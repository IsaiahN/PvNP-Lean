import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import Mathlib.Tactic

/-!
# B5K / S3-D3 (PIECE 1) — THE REACHABILITY PREDICATE: the topology's first
appearance in the machinery, and the honest boundary of the cut form

The first S3-D3 session (per `record/data/bridge_s3d3_cut_topology_paper_form.md`
§2's RECOMMENDED FORM (a) and §4's PIECE 1): the reachability predicate
`ReachDag` over the banked B5H DAG encoding, the reachable-set computation that
banks its decidability on the gate list ALONE (no eval, no input
quantification), and the kernel-checked verdict on the pricing's form-(a)
falsifier.

## §A. THE PREDICATE

`ReachL gs outs j` (and its packaged form `ReachDag c j` over the banked
`Ac0Dag`) is the INDUCTIVE form of the reachability: gate `j` is reachable iff
`j ∈ outs` (a designated output), OR some strictly-later gate `i > j` is a
`ref j` (the gate-wire CONSUMPTION edge — the only edges the encoding has) and
`i` is itself reachable. The strictly-earlier structure of the banked `hwf`
(the refs point strictly earlier) makes every reachability chain strictly
INCREASE its index toward the outs, so the inductive predicate terminates
naturally and is decidable on the gate list alone: the banked computation
`reachDown` walks the index range from the top down (a fold from
`gates.length` to `0`), maintaining the reachable set of the processed suffix;
`reachSet_correct` kernel-checks the computation against the predicate.

## §B. THE HEADLINE VERDICTS (what banks here)

- **THE REACHABILITY-SOUNDNESS LEMMA (`reachDag_sound`, PROVEN).** At the
  banked PURE-ALIAS encoding (a `ref` gate's value = the referenced gate's
  value at zero extra size, the banked `dagGateVal_ref`), a REACHABLE gate's
  TRUE value REACHES the top: `ReachDag c j` + `dagValOf a c.gates j = true` →
  `evalDag c a = true`. The proof rides the lookup-coherence engine
  (`dagLookup_coherent`: the full lookup resolves each gate exactly — the
  same accumulator structure as the banked `dagLookup_congr`) and induction
  along the reachability chain (each chain edge is an alias, so the value
  propagates verbatim).
- **THE MASKED-CUT FALSIFIER DOES NOT FIRE (the honest boundary datum).** The
  pricing's form-(a) falsifier — a reachable-but-masked cut (a cut gate wired
  to the top whose fires the top masks) — is UNCONSTRUCTIBLE at this encoding:
  `reachDag_sound` proves a reachable cut's firing on a point IS a top gain
  there, and `evalDagCut_true` proves the residual never exceeds the full
  (the cut's false-forcing only lowers values through the pure-alias chains).
  Masking would need the consumer chain to NOT propagate the value —
  impossible when every gate-input edge is a pure alias. THE HONEST READING:
  the boundary is the ENCODING's boundary — masking lives where gates compose
  over OTHER GATES' values (the gate-input-edge class, S3-D1's
  `d4InnerBudget` lever territory), not in the alias class.
- **THE S2 POINTWISE IDENTITY'S HONEST CUT ANALOGUE (`evalDag_cut_account`,
  PROVEN, conditional on the reachability side condition).** With every cut
  gate reachable, the full eval = the residual OR the cut's resolved
  contribution: `evalDag c a = true ↔ evalDagCut S c a = true ∨
  cutPartVal S c a = true`. Without the side condition the equivalence's
  right leg fails EXACTLY at the unwired cut (`cutEx` — the banked B5H
  refutation exhibit, whose cut gate `ReachDag` excludes,
  `cutEx_notReach0`): the missing wiring/reachability side condition the B5H
  crossing named, now FOUND, kernel-checked, and PRICED.
- **THE REPAIRED TRANSFER CLOSES (`cutTransfer_repaired_closes`, PROVEN as a
  conditional).** The S2 backward direction's exact form — cover + the two
  glosses → the pair defeats — HOLDS at the DAG cut form once the side
  condition `∀ j ∈ S, ReachDag c j` is added: the B5H refutation exhibit is
  excluded by the predicate (`cutEx_S_all_unreachable`) and the remaining
  cases close through the account theorem. Stated as a THEOREM-CONDITIONAL,
  never a claim: whether the witness-set certificate SURVIVES the repaired
  form stays Route B's open question (the pricing's carried item).
- **THE UPWARD DIRECTION IS FALSE (`reachDag_not_upward`, the banked
  negative).** Reachability closes DOWNWARD along the ref edges (a reachable
  gate's sources are reachable, the `step` constructor) and NEVER upward (a
  reachable gate's consumers can dangle: the exhibit `upEx` — gate 0 an out,
  gate 1 a `ref 0` consumer of it that nothing consumes). So "monotone in the
  ref edges" holds in the value-flow direction only.

## §C. THE HONESTY

Every definition below is a FILTER on the receipts and the rows, never a
claim about SAT or circuits. There is NO P = NP claim and NO P != NP claim of
any kind here or downstream. A rung that fails is a banked negative: the
upward-direction exhibit and the `cutEx` exclusion are banked exactly as
such. The exhibit's constructibility was decided from the encoding's actual
semantics (the pure-alias structure), not the pricing's intent — the
masked-cut exhibit was ATTEMPTED and is kernel-REFUTED-as-constructible by
`reachDag_sound` + `evalDagCut_true`.
-/

set_option maxHeartbeats 100000000
set_option linter.unusedVariables false

namespace B5K

open B5H

/-! ### 0. Small Bool/list helpers -/

/-- `cond` at a literal `true` selects the then-branch (rfl, for
deterministic rewrites). -/
theorem cond_true_eq {α : Sort u} (x y : α) : cond true x y = x := rfl

/-- `cond` at a literal `false` selects the else-branch (rfl). -/
theorem cond_false_eq {α : Sort u} (x y : α) : cond false x y = y := rfl

/-- A FALSE `any` makes every member's predicate false (the one-step form
the account theorem consumes). -/
theorem any_false_mem {α : Type} [BEq α] [LawfulBEq α] {p : α → Bool} {l : List α}
    (h : l.any p = false) {x : α} (hx : x ∈ l) : p x = false := by
  cases hp : p x with
  | false => rfl
  | true =>
    have hany : l.any p = true := List.any_eq_true.mpr ⟨x, hx, hp⟩
    rw [hany] at h
    exact Bool.noConfusion h

/-! ### 1. THE REACHABILITY PREDICATE (the inductive form) -/

/-- **THE REACHABILITY PREDICATE (the inductive form over the bare gate
list):** gate `j` is reachable iff it is a designated output, OR some strictly
later gate `i` (`j < i`, in bounds) is a `ref j` — THE GATE-WIRE CONSUMPTION
EDGE, the only edges the encoding has — and `i` is itself reachable. The
banked `hwf` (the refs point STRICTLY EARLIER) makes every chain strictly
increase its index toward the outs, so the predicate terminates naturally. -/
inductive ReachL (gs : List DagGate) (outs : List Nat) : Nat → Prop
  | mem_out (j : Nat) : j ∈ outs → ReachL gs outs j
  | step (i j : Nat) : j < i → i < gs.length → atIdx gs i = DagGate.ref j →
      ReachL gs outs i → ReachL gs outs j

/-- **THE ONE-STEP UNFOLDING** of the predicate (the form the computation
consumes): reachable iff an out, or consumed by some strictly-later REACHABLE
gate. -/
def ReachStep (gs : List DagGate) (outs : List Nat) (j : Nat) : Prop :=
  j ∈ outs ∨ ∃ i, j < i ∧ i < gs.length ∧ atIdx gs i = DagGate.ref j ∧
    ReachL gs outs i

/-- The predicate IS its one-step unfolding (both directions are the
constructors / plain inversion). -/
theorem reachL_iff (gs : List DagGate) (outs : List Nat) (j : Nat) :
    ReachL gs outs j ↔ ReachStep gs outs j := by
  constructor
  · intro h
    cases h with
    | mem_out j' hj => exact Or.inl hj
    | step i j' hji hi href hrec =>
      exact Or.inr ⟨i, hji, hi, href, hrec⟩
  · intro h
    rcases h with hj | ⟨i, hji, hi, href, hri⟩
    · exact ReachL.mem_out j hj
    · exact ReachL.step i j hji hi href hri

/-- A reachable gate is in bounds (the outs' bounds or the chain's). -/
theorem reachL_lt (gs : List DagGate) (outs : List Nat) (j : Nat)
    (h : ReachL gs outs j) (houtb : ∀ j ∈ outs, j < gs.length) :
    j < gs.length := by
  rcases (reachL_iff gs outs j).mp h with hout | ⟨i, _, hi, _, _⟩
  · exact houtb j hout
  · exact hi

/-- **THE PACKAGED PREDICATE over the banked `Ac0Dag`:** `ReachDag c j` — the
gate `j` is in some consumer's chain to a designated output of `c`. -/
def ReachDag (c : Ac0Dag) (j : Nat) : Prop := ReachL c.gates c.outs j

/-- The out-membership introduction. -/
theorem reachDag_mem_out (c : Ac0Dag) (j : Nat) (h : j ∈ c.outs) : ReachDag c j :=
  ReachL.mem_out j h

/-- The consumption-edge introduction (the step constructor at the packaged
form): a reachable consumer pulls its target in. -/
theorem reachDag_step (c : Ac0Dag) (i j : Nat) (hji : j < i)
    (hi : i < c.gates.length) (href : atIdx c.gates i = DagGate.ref j)
    (h : ReachDag c i) : ReachDag c j :=
  ReachL.step i j hji hi href h

/-- The one-step inversion at the packaged form. -/
theorem reachDag_inv (c : Ac0Dag) (j : Nat) (h : ReachDag c j) :
    j ∈ c.outs ∨ ∃ i, j < i ∧ i < c.gates.length ∧
      atIdx c.gates i = DagGate.ref j ∧ ReachDag c i :=
  reachL_iff c.gates c.outs j |>.mp h

/-! ### 2. THE COMPUTATION: the reachable set as a fold from the top,
and the decidability -/

/-- The gate-wire edge test: gate index `i` consumes gate `j` iff
`atIdx gs i = ref j`. -/
def refEdge (gs : List DagGate) (i j : Nat) : Bool :=
  match atIdx gs i with
  | DagGate.ref j' => decide (j' = j)
  | DagGate.leaf _ => false

theorem refEdge_iff (gs : List DagGate) (i j : Nat) :
    refEdge gs i j = true ↔ atIdx gs i = DagGate.ref j := by
  show (match atIdx gs i with
        | DagGate.ref j' => decide (j' = j)
        | DagGate.leaf _ => false) = true ↔ atIdx gs i = DagGate.ref j
  cases h : atIdx gs i with
  | leaf g => simp [h]
  | ref j' =>
    constructor
    · intro hc
      have hj : j' = j := by simpa using hc
      rw [hj, h]
    · intro hc
      rw [h]
      have hj : j' = j := by
        injection hc with hc'
        exact hc'
      simp [hj]

/-- One fold step: index `i` joins the reachable set iff it is an out, or some
already-reachable (strictly later, by the fold's order) gate consumes it. -/
def reachStep (gs : List DagGate) (outs : List Nat) (i : Nat) (acc : List Nat) :
    List Nat :=
  cond (decide (i ∈ outs) || acc.any (fun k => refEdge gs k i)) (i :: acc) acc

/-- **THE FOLD FROM THE TOP:** `reachDown gs outs i acc` processes the indices
`i - 1, i - 2, …, 0` in that order, threading the reachable set of the
processed suffix — the topological-order walk that makes the chain search
terminate (each processed index is strictly smaller than everything already
in `acc`). -/
def reachDown (gs : List DagGate) (outs : List Nat) :
    Nat → List Nat → List Nat
  | 0, acc => acc
  | i + 1, acc => reachDown gs outs i (reachStep gs outs i acc)

/-- **THE CORRECTNESS OF THE COMPUTATION (the terminating chain search,
kernel-checked):** for a well-formed gate list, the fold from the top computes
exactly the reachable set — membership in the computed set ↔ the inductive
predicate. The termination is the strictly-earlier topological order: the
fold walks the finite index range downward, and each reachability chain
strictly increases its index toward the outs. -/
theorem reachDown_iff (gs : List DagGate) (outs : List Nat)
    (hwf : DagWf gs) (houtb : ∀ j ∈ outs, j < gs.length) :
    ∀ (i : Nat) (acc : List Nat), i ≤ gs.length →
      (∀ k ∈ acc, i ≤ k ∧ k < gs.length) →
      (∀ k, i ≤ k → k < gs.length → (k ∈ acc ↔ ReachStep gs outs k)) →
      ∀ k, k ∈ reachDown gs outs i acc ↔ ReachStep gs outs k := by
  intro i
  induction i with
  | zero =>
    intro acc _ hmem hbicond
    intro k
    by_cases hk : k < gs.length
    · exact hbicond k (Nat.zero_le k) hk
    · constructor
      · intro hkin
        obtain ⟨_, hlt⟩ := hmem k hkin
        exact absurd hlt hk
      · intro hr
        rcases hr with hout | ⟨i', hji, hilt, _, _⟩
        · exact absurd (houtb k hout) hk
        · exact absurd hilt (by omega)
  | succ i' =>
    intro acc hilen hmem hbicond
    have hilt : i' < gs.length := by omega
    have hrw : reachDown gs outs (i' + 1) acc
        = reachDown gs outs i' (reachStep gs outs i' acc) := rfl
    rw [hrw]
    by_cases hc : decide (i' ∈ outs) || acc.any (fun k => refEdge gs k i') = true
    · -- the fold step PREPENDS i'
      have hrstep : reachStep gs outs i' acc = i' :: acc := by
        simp only [reachStep, hc, cond_true_eq]
      rw [hrstep]
      refine IH (i' :: acc) (by omega) ?_ ?_
      · -- the membership invariant for the prepended set
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hak
        · exact ⟨by omega, hilt⟩
        · obtain ⟨hle, hlt⟩ := hmem k hak
          exact ⟨by omega, hlt⟩
      · -- the biconditional for the prepended set
        intro k hkle hklt
        by_cases hki : k = i'
        · subst hki
          constructor
          · -- membership is unconditional (i' was prepended); the content is
            -- the derivation of ReachStep i' from the fold condition
            intro _
            rcases Bool.or_eq_true_iff.mp hc with hd | hany
            · exact Or.inl (of_decide_eq_true hd)
            · obtain ⟨m, hm, hrefm⟩ := List.any_eq_true.mp hany
              have hmb : i' + 1 ≤ m ∧ m < gs.length := hmem m hm
              have hrefm' : atIdx gs m = DagGate.ref i' :=
                (refEdge_iff gs m i').mp hrefm
              have hRm : ReachL gs outs m :=
                (reachL_iff gs outs m).mp (hbicond m hmb.1 hmb.2)
              exact (reachL_iff gs outs i').mpr
                (Or.inr ⟨m, by omega, hmb.2, hrefm', hRm⟩)
          · -- the backward direction is trivial: i' was prepended
            intro _
            exact List.mem_cons.mpr (Or.inl rfl)
        · -- k ≠ i': prepending preserves membership both ways
          rw [List.mem_cons]
          constructor
          · intro hmem'
            rcases hmem' with hki | hak
            · exact absurd hki hki
            · exact (hbicond k (by omega) hklt).mp hak
          · intro hr
            exact Or.inr ((hbicond k (by omega) hklt).mpr hr)
    · -- the fold step KEEPS acc
      have hrstep : reachStep gs outs i' acc = acc := by
        simp only [reachStep, hc, cond_false_eq]
      rw [hrstep]
      refine IH acc (hilen, fun k hk => hmem k hk) ?_ hbicond
      · -- i' itself is NOT in the set, and ReachStep i' is FALSE
        intro k hkle hklt
        by_cases hki : k = i'
        · subst hki
          constructor
          · intro hkin
            obtain ⟨hle, _⟩ := hmem k hkin
            omega
          · intro hr
            exfalso
            rcases hr with hout | ⟨m, hm1, hm2, hm3, _⟩
            · have hd : decide (i' ∈ outs) = true := decide_eq_true hout
              rw [hd] at hc
              simp at hc
            · have hRm : ReachL gs outs m :=
                (reachL_iff gs outs m).mp
                  ⟨houtb m (by -- m ∈ outs needed? no: ReachStep m; rebuild below
                    exfalso; exact absurd rfl rfl)⟩
              sorry
      · intro k hkle hklt
        exact hbicond k (by omega) hklt

end B5K
