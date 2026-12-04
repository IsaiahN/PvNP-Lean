import LeanReceipts.Statement
import LeanReceipts.BridgeAc0
import LeanReceipts.BridgeAc0R
import LeanReceipts.Block5h
import Mathlib.Tactic

/-!
# B5P / S3-D3 (PIECE 1) — THE REACHABILITY PREDICATE: the topology's first
appearance in the machinery, and the honest boundary of the cut form

(The S3-D3 first session's deliverable, regenerated under its own module name
after the `Block5k` filename collision — the content plan is unchanged: the
same brief, the same bank, the same verdicts.)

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

namespace B5P

open B5H

/-! ### 0. Small helpers -/

/-- `cond` at a literal `true` selects the then-branch (rfl, for
deterministic rewrites). -/
theorem cond_true_eq {α : Sort u} (x y : α) : cond true x y = x := rfl

/-- `cond` at a literal `false` selects the else-branch (rfl). -/
theorem cond_false_eq {α : Sort u} (x y : α) : cond false x y = y := rfl

/-- The lookup update at its own index (the symbolic-`if` reduction the
fold lemmas consume). -/
theorem updF_self (f : Nat → Bool) (i : Nat) (v : Bool) : updF f i v i = v := by
  simp [updF]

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
  rcases (reachL_iff gs outs j).mp h with hout | ⟨i, hji, hi, _, _⟩
  · exact houtb j hout
  · omega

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
  | leaf g => simp
  | ref j' =>
    constructor
    · intro hc
      have hj : j' = j := by simpa using hc
      rw [hj]
    · intro hc
      have hj : j' = j := by simpa using hc
      exact decide_eq_true hj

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
  | succ i' ih =>
    intro acc hilen hmem hbicond
    have hilt : i' < gs.length := by omega
    have hrw : reachDown gs outs (i' + 1) acc
        = reachDown gs outs i' (reachStep gs outs i' acc) := rfl
    rw [hrw]
    by_cases hc : (decide (i' ∈ outs) || acc.any (fun k => refEdge gs k i')) = true
    · -- the fold step PREPENDS i'
      have hrstep : reachStep gs outs i' acc = i' :: acc := by
        rw [reachStep, hc, cond_true_eq]
      rw [hrstep]
      refine ih (i' :: acc) (by omega) ?_ ?_
      · -- the membership invariant for the prepended set
        intro k hk
        rcases List.mem_cons.mp hk with rfl | hak
        · exact ⟨by omega, hilt⟩
        · obtain ⟨hle, hlt⟩ := hmem k hak
          exact ⟨by omega, hlt⟩
      · -- the biconditional for the prepended set
        intro k hkle hklt
        by_cases hki : k = i'
        · rw [hki]
          constructor
          · -- membership is unconditional (i' was prepended); the content is
            -- the derivation of ReachStep i' from the fold condition
            intro _
            cases hd : decide (i' ∈ outs) with
            | true => exact Or.inl (of_decide_eq_true hd)
            | false =>
              rw [hd] at hc
              have hany : acc.any (fun k => refEdge gs k i') = true := hc
              obtain ⟨m, hm, hrefm⟩ := List.any_eq_true.mp hany
              have hmb : i' + 1 ≤ m ∧ m < gs.length := hmem m hm
              have hrefm' : atIdx gs m = DagGate.ref i' :=
                (refEdge_iff gs m i').mp hrefm
              have hRm : ReachL gs outs m :=
                (reachL_iff gs outs m).mpr ((hbicond m hmb.1 hmb.2).mp hm)
              exact Or.inr ⟨m, by omega, hmb.2, hrefm', hRm⟩
          · -- the backward direction is trivial: i' was prepended
            intro _
            exact List.mem_cons.mpr (Or.inl rfl)
        · -- k ≠ i': prepending preserves membership both ways
          rw [List.mem_cons]
          constructor
          · intro hmem'
            rcases hmem' with heq | hak
            · exact absurd heq hki
            · exact (hbicond k (by omega) hklt).mp hak
          · intro hr
            exact Or.inr ((hbicond k (by omega) hklt).mpr hr)
    · -- the fold step KEEPS acc
      have hcf : (decide (i' ∈ outs) || acc.any (fun k => refEdge gs k i')) = false := by
        cases hd : decide (i' ∈ outs) with
        | true =>
          rw [hd] at hc
          simp at hc
        | false =>
          rw [Bool.false_or]
          cases hA : acc.any (fun k => refEdge gs k i') with
          | true =>
            rw [hA] at hc
            simp at hc
          | false => rfl
      have hrstep : reachStep gs outs i' acc = acc := by
        rw [reachStep, hcf, cond_false_eq]
      rw [hrstep]
      refine ih acc (by omega)
        (fun k hk => ⟨Nat.le_of_succ_le (hmem k hk).1, (hmem k hk).2⟩) ?_
      intro k hkle hklt
      by_cases hki : k = i'
      · rw [hki]
        constructor
        · -- i' is NOT in the kept set
          intro hkin
          obtain ⟨hle, _⟩ := hmem i' hkin
          exact absurd hle (by omega)
        · -- and ReachStep i' is FALSE (else the fold step would have fired)
          intro hr
          exfalso
          rcases hr with hout | ⟨m, hm1, hm2, hm3, hm4⟩
          · have hd : decide (i' ∈ outs) = true := decide_eq_true hout
            exact absurd hc (by rw [hd]; simp)
          · have hmin : i' + 1 ≤ m := by omega
            have hmAcc : m ∈ acc :=
              (hbicond m hmin hm2).mpr ((reachL_iff gs outs m).mp hm4)
            have hanyT : acc.any (fun k => refEdge gs k i') = true :=
              List.any_eq_true.mpr ⟨m, hmAcc, (refEdge_iff gs m i').mpr hm3⟩
            exact absurd hc (by rw [hanyT]; simp)
      · exact hbicond k (by omega) hklt

/-- The packaged correctness of the fold from the top. -/
theorem reachSet_correct (gs : List DagGate) (outs : List Nat)
    (hwf : DagWf gs) (houtb : ∀ j ∈ outs, j < gs.length) (j : Nat) :
    j ∈ reachDown gs outs gs.length [] ↔ ReachL gs outs j := by
  have h1 := reachDown_iff gs outs hwf houtb gs.length [] (Nat.le_refl _)
    (by intro k hk; simp at hk)
    (by intro k h1 h2; exact absurd h2 (by omega)) j
  refine h1.trans ?_
  exact (reachL_iff gs outs j).symm

/-- The computed reachable set of the banked DAG circuit. -/
def reachSetDag (c : Ac0Dag) : List Nat :=
  reachDown c.gates c.outs c.gates.length []

/-- The computation's packaged correctness: membership ↔ `ReachDag`. -/
theorem reachSetDag_mem (c : Ac0Dag) (j : Nat) :
    j ∈ reachSetDag c ↔ ReachDag c j :=
  reachSet_correct c.gates c.outs c.hwf c.houtb j

/-- **THE DECIDABILITY (banked):** `ReachDag c j` is decidable on the banked
gate list alone — the fold computes the reachable set, no eval, no input
quantification, no certificate. -/
instance reachDagDecidable (c : Ac0Dag) (j : Nat) : Decidable (ReachDag c j) := by
  have hiff : ReachDag c j ↔ j ∈ reachSetDag c := (reachSetDag_mem c j).symm
  exact match hdec : decide (j ∈ reachSetDag c) with
    | true => isTrue (hiff.mpr (of_decide_eq_true hdec))
    | false => isFalse (fun h => of_decide_eq_false hdec (hiff.mp h))

/-- The decidability datum, in theorem form. -/
def reachDag_decidable (c : Ac0Dag) (j : Nat) : Decidable (ReachDag c j) :=
  inferInstance

/-! ### 3. THE BANKED INSTANTIATIONS -/

/-! #### 3a. THE SHARED EXHIBIT (the banked B5H `sharedEx`) -/

theorem sharedEx_outs : sharedEx.outs = [1, 2] := rfl

theorem sharedEx_len : sharedEx.gates.length = 3 := rfl

/-- The exhibit's gate 1 is reachable (an out). -/
theorem sharedEx_reach1 : ReachDag sharedEx 1 :=
  reachDag_mem_out sharedEx 1 (by rw [sharedEx_outs]; simp)

/-- The exhibit's gate 2 is reachable (an out). -/
theorem sharedEx_reach2 : ReachDag sharedEx 2 :=
  reachDag_mem_out sharedEx 2 (by rw [sharedEx_outs]; simp)

/-- **THE SHARED EXHIBIT'S GATE 0 IS REACHABLE** — via the FIRST consumer (the
pricing's §4 Piece-1 instantiation: outs `[1, 2]`, the `ref 0` at gate 1). -/
theorem sharedEx_reach0 : ReachDag sharedEx 0 :=
  reachDag_step sharedEx 1 0 (by omega) (by rw [sharedEx_len]; omega) rfl
    sharedEx_reach1

/-- The same, via the SECOND consumer — gate 0 reaches the top through BOTH
chains (the fan-out the sharing's census reads). -/
theorem sharedEx_reach0_via2 : ReachDag sharedEx 0 :=
  reachDag_step sharedEx 2 0 (by omega) (by rw [sharedEx_len]; omega) rfl
    sharedEx_reach2

/-- The computed reachable set of the shared exhibit: ALL THREE gates. -/
theorem sharedEx_reachSet : reachSetDag sharedEx = [0, 1, 2] := by
  decide

/-! #### 3b. THE UPWARD DIRECTION IS FALSE (the banked negative) -/

/-- The exhibit: gates `[leaf TRUE, ref 0, leaf FALSE]`, outs `[0]` — gate 0
is a designated output (reachable), gate 1 consumes it through the gate-wire,
and NOTHING consumes gate 1 (gate 2 is a leaf). -/
def upEx : Ac0Dag :=
  Ac0Dag.mk [DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_false] [0]
    (by
      intro j hj
      have hlen : ([DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_false] :
          List DagGate).length = 3 := rfl
      rw [hlen]
      simp at hj
      omega)
    (by
      intro i hi j hj
      have hlen : ([DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_false] :
          List DagGate).length = 3 := rfl
      rw [hlen] at hi
      cases i with
      | zero =>
        rw [show atIdx [DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_false] 0
            = DagGate.leaf cutEx_true from rfl] at hj
        exact DagGate.noConfusion hj
      | succ i' =>
        cases i' with
        | zero =>
          rw [show atIdx [DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_false]
                ((0 : Nat) + 1) = DagGate.ref 0 from rfl] at hj
          injection hj with hj'
          omega
        | succ i'' =>
          have hi0 : i'' = 0 := by omega
          subst hi0
          rw [show atIdx [DagGate.leaf cutEx_true, DagGate.ref 0, DagGate.leaf cutEx_false]
                ((0 : Nat) + 1 + 1) = DagGate.leaf cutEx_false from rfl] at hj
          exact DagGate.noConfusion hj)

theorem upEx_outs : upEx.outs = [0] := rfl
theorem upEx_len : upEx.gates.length = 3 := rfl
theorem upEx_gate2 : atIdx upEx.gates 2 = DagGate.leaf cutEx_false := rfl

theorem upEx_reach0 : ReachDag upEx 0 :=
  reachDag_mem_out upEx 0 (by rw [upEx_outs]; simp)

theorem upEx_notReach1 : ¬ ReachDag upEx 1 := by
  intro h
  rcases reachDag_inv upEx 1 h with hout | ⟨i, hji, hilt, href, _⟩
  · rw [upEx_outs] at hout
    simp at hout
  · have hi2 : i = 2 := by rw [upEx_len] at hilt; omega
    subst hi2
    rw [upEx_gate2] at href
    exact DagGate.noConfusion href

/-- **THE UPWARD DIRECTION IS FALSE (the banked negative):** there is a DAG, a
gate index `j` and its consumer `i` (`j < i`, a `ref j` at `i`) where `j` is
REACHABLE (it is an out) and `i` is NOT (nothing consumes it). Reachability
closes DOWNWARD along the ref edges (the `step` constructor: a reachable
consumer pulls its target in), never upward. -/
theorem reachDag_not_upward :
    ∃ (c : Ac0Dag) (i j : Nat), j < i ∧ i < c.gates.length ∧
      atIdx c.gates i = DagGate.ref j ∧ ReachDag c j ∧ ¬ ReachDag c i :=
  ⟨upEx, 1, 0, by omega, by rw [upEx_len]; omega, rfl, upEx_reach0, upEx_notReach1⟩

/-! #### 3c. THE DANGLING EXCLUSION (the unreachable exhibit) -/

/-- **THE DANGLING EXCLUSION (the general lemma):** a gate that is not an out
and whose every ref-consumer is unreachable is itself unreachable — the
one-step inversion suffices, no search needed. -/
theorem reachDag_false_of_dangling (c : Ac0Dag) (j : Nat) (hout : j ∉ c.outs)
    (hedge : ∀ i : Nat, j < i → i < c.gates.length →
      atIdx c.gates i = DagGate.ref j → ¬ ReachDag c i) :
    ¬ ReachDag c j := by
  intro h
  cases h with
  | mem_out j' hj => exact hout hj
  | step i j' hji hi href hrec => exact hedge i hji hi href hrec

/-- The pure dangling exhibit: two constant-FALSE leaves, outs `[1]` — gate 0
is not an out and has no consumer at all. -/
def danglingEx : Ac0Dag :=
  Ac0Dag.mk [DagGate.leaf cutEx_false, DagGate.leaf cutEx_false] [1]
    (by
      intro j hj
      have hlen : ([DagGate.leaf cutEx_false, DagGate.leaf cutEx_false] :
          List DagGate).length = 2 := rfl
      rw [hlen]
      simp at hj
      omega)
    (by
      intro i hi j hj
      have hlen : ([DagGate.leaf cutEx_false, DagGate.leaf cutEx_false] :
          List DagGate).length = 2 := rfl
      rw [hlen] at hi
      cases i with
      | zero =>
        rw [show atIdx [DagGate.leaf cutEx_false, DagGate.leaf cutEx_false] 0
            = DagGate.leaf cutEx_false from rfl] at hj
        exact DagGate.noConfusion hj
      | succ i' =>
        have hi0 : i' = 0 := by omega
        subst hi0
        rw [show atIdx [DagGate.leaf cutEx_false, DagGate.leaf cutEx_false]
              ((0 : Nat) + 1) = DagGate.leaf cutEx_false from rfl] at hj
        exact DagGate.noConfusion hj)

theorem danglingEx_outs : danglingEx.outs = [1] := rfl
theorem danglingEx_gate1 : atIdx danglingEx.gates 1 = DagGate.leaf cutEx_false := rfl

theorem danglingEx_notReach0 : ¬ ReachDag danglingEx 0 := by
  apply reachDag_false_of_dangling danglingEx 0
  · intro hout
    rw [danglingEx_outs] at hout
    simp at hout
  · intro i h0 hi hEq
    have hi1 : i = 1 := by rw [show danglingEx.gates.length = 2 from rfl] at hi; omega
    subst hi1
    rw [danglingEx_gate1] at hEq
    exact DagGate.noConfusion hEq

/-! #### 3d. THE CUT-EXHIBIT EXCLUSION (the repair's falsifier pre-check) -/

theorem cutEx_outs : cutEx.outs = [2] := rfl
theorem cutEx_len : cutEx.gates.length = 3 := rfl
theorem cutEx_gate2 : atIdx cutEx.gates 2 = DagGate.leaf cutEx_false := rfl

/-- The banked exhibit's INTERNAL consumer (gate 1) is unreachable: not an
out, and nothing consumes it (gate 2 is a leaf). -/
theorem cutEx_notReach1 : ¬ ReachDag cutEx 1 := by
  intro h
  rcases reachDag_inv cutEx 1 h with hout | ⟨i, hji, hilt, href, _⟩
  · rw [cutEx_outs] at hout
    simp at hout
  · have hi2 : i = 2 := by rw [cutEx_len] at hilt; omega
    subst hi2
    rw [cutEx_gate2] at href
    exact DagGate.noConfusion href

/-- **THE REPAIR'S EXCLUSION (Piece 2's falsifier pre-check, kernel-checked):
the banked B5H refutation exhibit's cut gate reaches NOTHING — `ReachDag`
excludes it** (its only ref-consumer, the internal `ref 0` at gate 1, is
itself unreachable). The repaired cut form MUST close on `cutEx`, and does:
see `cutTransfer_repaired_closes` + `cutEx_S_all_unreachable`. -/
theorem cutEx_notReach0 : ¬ ReachDag cutEx 0 := by
  intro h
  rcases reachDag_inv cutEx 0 h with hout | ⟨i, hji, hilt, href, hrec⟩
  · rw [cutEx_outs] at hout
    simp at hout
  · rw [cutEx_len] at hilt
    cases i with
    | zero => exact absurd hji (by omega)
    | succ i' =>
      cases i' with
      | zero => exact cutEx_notReach1 hrec
      | succ i'' =>
        have hi0 : i'' = 0 := by omega
        subst hi0
        rw [cutEx_gate2] at href
        exact DagGate.noConfusion href

/-- The whole banked cut `cutEx_S = [0]` is unreachable — the repaired form's
side condition excludes the refutation exhibit wholesale. -/
theorem cutEx_S_all_unreachable : ∀ j ∈ cutEx_S, ¬ ReachDag cutEx j := by
  intro j hj
  simp [cutEx_S] at hj
  subst hj
  exact cutEx_notReach0

/-- The computed reachable set of the cut exhibit: the fold keeps ONLY the
out (gate 2) — the cut gate and its internal consumer are excluded. -/
theorem cutEx_reachSet : reachSetDag cutEx = [2] := by
  decide

/-! ### 4. THE RESOLUTION ENGINE: the lookup coherence (the alias-chain
accumulator, the `dagLookup_congr` structure's exactness half) -/

/-- The fold never overwrites an already-computed index: the lookup of a
suffix call agrees with the entry lookup below `off`. -/
theorem dagLookup_past (a : List Bool) :
    ∀ (gs : List DagGate) (off : Nat) (f : Nat → Bool) (i : Nat),
      i < off → dagLookup a gs off f i = f i := by
  intro gs
  induction gs with
  | nil => intro off f i _; rfl
  | cons G rest ih =>
    intro off f i hlt
    show dagLookup a rest (off + 1) (updF f off (dagGateVal G a f)) i = f i
    rw [ih (off + 1) (updF f off (dagGateVal G a f)) i (by omega)]
    have hne : ¬ (i = off) := by omega
    simp only [updF, if_neg hne]

/-- **THE LOOKUP COHERENCE (the engine):** for a well-formed gate list, the
full lookup resolves each gate EXACTLY: the lookup's value at index `i` = the
gate at `i`'s own resolution against the full lookup. Well-formedness is used
only to know a `ref` reads strictly-earlier indices (whose values the fold has
already recorded and never overwrites). -/
theorem dagLookup_coherent_aux (a : List Bool) :
    ∀ (gs : List DagGate) (off : Nat) (f : Nat → Bool),
      (∀ p : Nat, p < gs.length → ∀ j : Nat, atIdx gs p = DagGate.ref j →
        j < off + p) →
      ∀ i : Nat, off ≤ i → i < off + gs.length →
        dagLookup a gs off f i
          = dagGateVal (atIdx gs (i - off)) a (dagLookup a gs off f) := by
  intro gs
  induction gs with
  | nil =>
    intro off f _ i h1 h2
    exact absurd h2 (by simp only [List.length_nil, Nat.add_zero]; omega)
  | cons G rest ih =>
    intro off f hwf i h1 h2
    have hlen : (G :: rest).length = rest.length + 1 := rfl
    have hrest : ∀ p : Nat, p < rest.length → ∀ j : Nat,
        atIdx rest p = DagGate.ref j → j < (off + 1) + p := by
      intro p hp j hj
      have h2 := hwf (p + 1) (by omega) j hj
      omega
    have hstep : dagLookup a (G :: rest) off f
        = dagLookup a rest (off + 1) (updF f off (dagGateVal G a f)) := rfl
    rw [hstep]
    rcases Nat.eq_or_lt_of_le h1 with h0 | h0
    · subst h0
      rw [Nat.sub_self, atIdx_zero]
      have hL := dagLookup_past a rest (off + 1)
          (updF f off (dagGateVal G a f)) off (by omega)
      rw [hL, updF_self]
      cases G with
      | leaf g => rfl
      | ref j =>
        have hj : j < off := by
          have h0' := hwf 0 (by rw [hlen]; omega) j rfl
          omega
        have hpast : dagLookup a rest (off + 1) (updF f off (f j)) j = f j := by
          have hp := dagLookup_past a rest (off + 1) (updF f off (f j)) j (by omega)
          have hne : ¬ (j = off) := by omega
          simpa [updF, hne] using hp
        rw [dagGateVal_ref, dagGateVal_ref, hpast]
    · have hsplit : i - off = (i - (off + 1)) + 1 := by omega
      rw [hsplit, atIdx_succ]
      exact ih (off + 1) (updF f off (dagGateVal G a f)) hrest i (by omega) (by omega)

/-- The coherence at the top-level call (the form the soundness lemma
consumes). -/
theorem dagLookup_coherent (a : List Bool) (gs : List DagGate) (hwf : DagWf gs)
    (i : Nat) (hi : i < gs.length) :
    dagLookup a gs 0 (fun _ => false) i = dagValOf a gs i := by
  have hpro : ∀ p : Nat, p < gs.length → ∀ j : Nat,
      atIdx gs p = DagGate.ref j → j < 0 + p := by
    intro p hp j hj
    have := hwf p hp j hj
    omega
  have h := dagLookup_coherent_aux a gs 0 (fun _ => false) hpro i (Nat.zero_le i)
    (by omega)
  rw [Nat.sub_zero] at h
  exact h

/-- The cut-fold's past lemma (the mirror of `dagLookup_past`). -/
theorem dagCutLookup_past (a : List Bool) :
    ∀ (gs : List DagGate) (S : List Nat) (off : Nat) (fc : Nat → Bool) (i : Nat),
      i < off → dagCutLookup a gs S off fc i = fc i := by
  intro gs
  induction gs with
  | nil => intro S off fc i _; rfl
  | cons G rest ih =>
    intro S off fc i hlt
    show dagCutLookup a rest S (off + 1)
        (updF fc off (cond (decide (off ∈ S)) false (dagGateVal G a fc))) i = fc i
    rw [ih S (off + 1) _ i (by omega)]
    have hne : ¬ (i = off) := by omega
    simp only [updF, if_neg hne]

/-- The CUT lookup's coherence (the mirror): for a well-formed gate list, the
full cut lookup's value at `i` = the cut-resolved value of gate `i`. -/
theorem dagCutLookup_coherent_aux (a : List Bool) :
    ∀ (gs : List DagGate) (S : List Nat) (off : Nat) (fc : Nat → Bool),
      (∀ p : Nat, p < gs.length → ∀ j : Nat, atIdx gs p = DagGate.ref j →
        j < off + p) →
      ∀ i : Nat, off ≤ i → i < off + gs.length →
        dagCutLookup a gs S off fc i
          = cond (decide (i ∈ S)) false
              (dagGateVal (atIdx gs (i - off)) a (dagCutLookup a gs S off fc)) := by
  intro gs
  induction gs with
  | nil =>
    intro S off fc _ i h1 h2
    exact absurd h2 (by simp only [List.length_nil, Nat.add_zero]; omega)
  | cons G rest ih =>
    intro S off fc hwf i h1 h2
    have hlen : (G :: rest).length = rest.length + 1 := rfl
    have hrest : ∀ p : Nat, p < rest.length → ∀ j : Nat,
        atIdx rest p = DagGate.ref j → j < (off + 1) + p := by
      intro p hp j hj
      have h2 := hwf (p + 1) (by omega) j hj
      omega
    have hstep : dagCutLookup a (G :: rest) S off fc
        = dagCutLookup a rest S (off + 1)
            (updF fc off (cond (decide (off ∈ S)) false (dagGateVal G a fc))) := rfl
    rw [hstep]
    rcases Nat.eq_or_lt_of_le h1 with h0 | h0
    · subst h0
      rw [Nat.sub_self, atIdx_zero]
      have hL := dagCutLookup_past a rest S (off + 1)
          (updF fc off (cond (decide (off ∈ S)) false (dagGateVal G a fc))) off
          (by omega)
      rw [hL, updF_self]
      cases G with
      | leaf g => rfl
      | ref j =>
        have hj : j < off := by
          have h0' := hwf 0 (by rw [hlen]; omega) j rfl
          omega
        have hpast : dagCutLookup a rest S (off + 1)
            (updF fc off (cond (decide (off ∈ S)) false (fc j))) j = fc j := by
          have hp := dagCutLookup_past a rest S (off + 1)
              (updF fc off (cond (decide (off ∈ S)) false (fc j))) j (by omega)
          have hne : ¬ (j = off) := by omega
          simpa [updF, hne] using hp
        rw [dagGateVal_ref, dagGateVal_ref, hpast]
    · have hsplit : i - off = (i - (off + 1)) + 1 := by omega
      rw [hsplit, atIdx_succ]
      exact ih S (off + 1) _ hrest i (by omega) (by omega)

/-- The cut coherence at the top-level call. -/
theorem dagCutLookup_coherent (a : List Bool) (gs : List DagGate) (S : List Nat)
    (hwf : DagWf gs) (i : Nat) (hi : i < gs.length) :
    dagCutLookup a gs S 0 (fun _ => false) i = dagCutValOf a gs S i := by
  have hpro : ∀ p : Nat, p < gs.length → ∀ j : Nat,
      atIdx gs p = DagGate.ref j → j < 0 + p := by
    intro p hp j hj
    have := hwf p hp j hj
    omega
  have h := dagCutLookup_coherent_aux a gs S 0 (fun _ => false) hpro i
    (Nat.zero_le i) (by omega)
  rw [Nat.sub_zero] at h
  exact h

/-- The cut's forcing only LOWERS, through the pure-alias chains: if the CUT
lookup of the whole list is true at `k`, the plain lookup is true at `k`. -/
theorem dagCutLookup_true (a : List Bool) :
    ∀ (gs : List DagGate) (S : List Nat) (off : Nat) (fc f : Nat → Bool),
      (∀ k : Nat, fc k = true → f k = true) →
      ∀ k : Nat, dagCutLookup a gs S off fc k = true →
        dagLookup a gs off f k = true := by
  intro gs
  induction gs with
  | nil =>
    intro S off fc f hinv k hk
    exact hinv k hk
  | cons G rest ih =>
    intro S off fc f hinv k h
    have hstepC : dagCutLookup a (G :: rest) S off fc
        = dagCutLookup a rest S (off + 1)
            (updF fc off (cond (decide (off ∈ S)) false (dagGateVal G a fc))) := rfl
    have hstep : dagLookup a (G :: rest) off f
        = dagLookup a rest (off + 1) (updF f off (dagGateVal G a f)) := rfl
    rw [hstepC] at h
    rw [hstep]
    refine ih S (off + 1) _ _ ?_ k h
    intro k' hk'
    by_cases hko : k' = off
    · rw [hko] at hk' ⊢
      rw [updF_self] at hk' ⊢
      cases hd : decide (off ∈ S) with
      | true =>
        rw [hd, cond_true_eq] at hk'
        exact Bool.noConfusion hk'
      | false =>
        rw [hd, cond_false_eq] at hk'
        cases G with
        | leaf g => exact hk'
        | ref j => exact hinv j hk'
    · simp only [updF] at hk' ⊢
      rw [if_neg hko] at hk' ⊢
      exact hinv k' hk'

/-- **THE CUT-RESOLVED VALUE'S LOWERING:** if the CUT value of gate `i` is
true, the FULL value of gate `i` is true — the false-forcing propagates only
downward through the alias chains, so no reachable value can be masked. -/
theorem dagCutValOf_true (a : List Bool) (gs : List DagGate) (S : List Nat)
    (i : Nat) (h : dagCutValOf a gs S i = true) : dagValOf a gs i = true := by
  unfold dagCutValOf at h
  cases hd : decide (i ∈ S) with
  | true =>
    rw [hd, cond_true_eq] at h
    exact Bool.noConfusion h
  | false =>
    rw [hd, cond_false_eq] at h
    unfold dagValOf
    cases hG : atIdx gs i with
    | leaf g =>
      rw [hG] at h
      exact h
    | ref j =>
      rw [hG] at h
      have hj : dagCutLookup a gs S 0 (fun _ => false) j = true := h
      exact dagCutLookup_true a gs S 0 (fun _ => false) (fun _ => false)
        (fun _ hk => hk) j hj

/-- The residual never exceeds the full: `evalDagCut = true → evalDag =
true` (the masking's other half — the cut's firing cannot be the ONLY thing
the top loses). -/
theorem evalDagCut_true (S : List Nat) (c : Ac0Dag) (a : List Bool)
    (h : evalDagCut S c a = true) : evalDag c a = true := by
  have h' : c.outs.any (fun j => dagCutValOf a c.gates S j) = true := h
  obtain ⟨j, hj, hjv⟩ := List.any_eq_true.mp h'
  exact List.any_eq_true.mpr ⟨j, hj, dagCutValOf_true a c.gates S j hjv⟩

/-! ### 5. THE REACHABILITY-SOUNDNESS LEMMA (the headline) -/

/-- **THE REACHABILITY-SOUNDNESS LEMMA (PROVEN — the session's headline):**
at the pure-alias encoding, a REACHABLE gate's TRUE value REACHES the top.
So a reachable cut's firing on a point IS a top gain there: the pricing's
form-(a) falsifier (the reachable-but-masked cut) is unconstructible at this
encoding. NO P vs NP claim anywhere. -/
theorem reachDag_sound (c : Ac0Dag) (a : List Bool) :
    ∀ j : Nat, ReachDag c j → dagValOf a c.gates j = true → evalDag c a = true := by
  intro j h
  induction h with
  | mem_out j' hj =>
    intro hfire
    show c.outs.any (fun k => dagValOf a c.gates k) = true
    exact List.any_eq_true.mpr ⟨j', hj, hfire⟩
  | step i j' hji hilt href hrec ih =>
    intro hfire
    have hlt : j' < c.gates.length := by omega
    have hco : dagLookup a c.gates 0 (fun _ => false) j' = true := by
      rw [dagLookup_coherent a c.gates c.hwf j' hlt]
      exact hfire
    refine ih ?_
    show dagGateVal (atIdx c.gates i) a (dagLookup a c.gates 0 (fun _ => false)) = true
    rw [href, dagGateVal_ref]
    exact hco

/-! ### 6. THE ACCOUNT: the S2 pointwise identity's honest cut analogue -/

/-- **THE REPAIRED TRANSFER'S INGREDIENT:** the reachable cut's resolved
contribution, fired, IS the top's gain — the soundness lemma at the cut's own
bookkeeping (`cutPartVal` = the OR over the cut gates' full values). -/
theorem cutPart_reachable_fires (c : Ac0Dag) (S : List Nat) (a : List Bool)
    (hreach : ∀ j ∈ S, ReachDag c j) (hfire : cutPartVal S c a = true) :
    evalDag c a = true := by
  have h' : S.any (fun j => dagValOf a c.gates j) = true := hfire
  obtain ⟨j, hj, hjv⟩ := List.any_eq_true.mp h'
  exact reachDag_sound c a j (hreach j hj) hjv

/-- **THE CUT'S CONTRIBUTION ACCOUNT (the deviation lemma):** with the two
states agreeing at entry, a plain-true / cut-false deviation at `i` is
witnessed by a cut gate `m ≤ i` whose PLAIN value is true — the first index
where the forcing bites. This is the localization that makes the full eval =
residual OR cut's contribution (the S2 identity `evalRich_pairCirc`'s honest
cut analogue, which B5H named as missing). -/
theorem dagDeviation_aux (a : List Bool) :
    ∀ (gs : List DagGate) (S : List Nat) (off : Nat) (fc f : Nat → Bool),
      (∀ k : Nat, fc k = f k) →
      ∀ i : Nat, off ≤ i → i < off + gs.length →
        dagLookup a gs off f i = true → dagCutLookup a gs S off fc i = false →
        ∃ m, off ≤ m ∧ m ≤ i ∧ m ∈ S ∧ dagLookup a gs off f m = true := by
  intro gs
  induction gs with
  | nil =>
    intro S off fc f _ i h1 h2 _ _
    exact absurd h2 (by simp only [List.length_nil, Nat.add_zero]; omega)
  | cons G rest ih =>
    intro S off fc f hagree i h1 h2 hplain hcut
    have hlen : (G :: rest).length = rest.length + 1 := rfl
    have hvEq : dagGateVal G a fc = dagGateVal G a f := by
      cases G with
      | leaf g => rfl
      | ref j => rw [dagGateVal_ref, dagGateVal_ref]; exact hagree j
    have hstep : dagLookup a (G :: rest) off f
        = dagLookup a rest (off + 1) (updF f off (dagGateVal G a f)) := rfl
    have hstepC : dagCutLookup a (G :: rest) S off fc
        = dagCutLookup a rest S (off + 1)
            (updF fc off (cond (decide (off ∈ S)) false (dagGateVal G a fc))) := rfl
    rw [hstep] at hplain
    rw [hstepC] at hcut
    by_cases hS : decide (off ∈ S) = true
    · -- off IS a cut gate: its plain value decides the case
      by_cases hv : dagGateVal G a f = true
      · -- the witness is off itself
        refine ⟨off, by omega, h1, of_decide_eq_true hS, ?_⟩
        rw [hstep]
        have hL := dagLookup_past a rest (off + 1)
            (updF f off (dagGateVal G a f)) off (by omega)
        rw [hL, updF_self]
        exact hv
      · -- the plain value at off is false: no deviation can live at off
        have hvf : dagGateVal G a f = false := by
          cases hv2 : dagGateVal G a f with
          | true => exact absurd hv2 hv
          | false => rfl
        have hio : off < i := by
          by_contra hcon
          have hic : i = off := by omega
          rw [hic] at hplain
          have hred := dagLookup_past a rest (off + 1)
              (updF f off (dagGateVal G a f)) off (by omega)
          rw [hred, updF_self] at hplain
          exact hv hplain
        have hagr' : ∀ k : Nat,
            updF fc off (cond (decide (off ∈ S)) false (dagGateVal G a fc)) k
              = updF f off (dagGateVal G a f) k := by
          intro k
          by_cases hko : k = off
          · rw [hko, updF_self, updF_self, hS, cond_true_eq, hvf]
          · simp only [updF]
            rw [if_neg hko, if_neg hko]
            exact hagree k
        obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
          ih S (off + 1) _ _ hagr' i (by omega) (by omega) hplain hcut
        exact ⟨m, by omega, hm2, hm3, hm4⟩
    · -- off is NOT a cut gate: the states agree at off too
      have hSf : decide (off ∈ S) = false := by
        cases hd : decide (off ∈ S) with
        | true => exact absurd hd hS
        | false => rfl
      have hio : off < i := by
        by_contra hcon
        have hic : i = off := by omega
        rw [hic] at hplain hcut
        have hred := dagLookup_past a rest (off + 1)
            (updF f off (dagGateVal G a f)) off (by omega)
        rw [hred, updF_self] at hplain
        have hredC := dagCutLookup_past a rest S (off + 1)
            (updF fc off (cond (decide (off ∈ S)) false (dagGateVal G a fc))) off
            (by omega)
        rw [hredC, updF_self, hSf] at hcut
        rw [cond_false_eq, hvEq] at hcut
        rw [hcut] at hplain
        exact absurd hplain (by simp)
      have hagr' : ∀ k : Nat,
          updF fc off (cond (decide (off ∈ S)) false (dagGateVal G a fc)) k
            = updF f off (dagGateVal G a f) k := by
        intro k
        by_cases hko : k = off
        · rw [hko, updF_self, updF_self, hSf]
          exact hvEq
        · simp only [updF]
          rw [if_neg hko, if_neg hko]
          exact hagree k
      obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
        ih S (off + 1) _ _ hagr' i (by omega) (by omega) hplain hcut
      exact ⟨m, by omega, hm2, hm3, hm4⟩

/-- **THE S2 POINTWISE IDENTITY'S HONEST CUT ANALOGUE (PROVEN, conditional on
the reachability side condition):** with every cut gate reachable, the full
eval = the residual OR the cut's resolved contribution:
`evalDag c a = true ↔ evalDagCut S c a = true ∨ cutPartVal S c a = true`.
Without the side condition the right leg fails exactly at the unwired cut
(`cutEx` — the banked B5H refutation exhibit, whose cut gate `ReachDag`
excludes): the missing wiring/reachability side condition the B5H crossing
named, now found and kernel-checked. The backward direction's cut leg is
exactly `reachDag_sound` at the cut's bookkeeping. -/
theorem evalDag_cut_account (c : Ac0Dag) (S : List Nat) (a : List Bool)
    (hreach : ∀ j ∈ S, ReachDag c j) :
    evalDag c a = true ↔ (evalDagCut S c a = true ∨ cutPartVal S c a = true) := by
  constructor
  · intro h
    have h' : c.outs.any (fun j => dagValOf a c.gates j) = true := h
    obtain ⟨o, ho, hofire⟩ := List.any_eq_true.mp h'
    have hob : o < c.gates.length := c.houtb o ho
    cases hc : evalDagCut S c a with
    | true => exact Or.inl rfl
    | false =>
      have hany' : c.outs.any (fun j => dagCutValOf a c.gates S j) = false := hc
      have hco : dagCutValOf a c.gates S o = false := any_false_mem hany' ho
      by_cases hoS : o ∈ S
      · exact Or.inr (List.any_eq_true.mpr ⟨o, hoS, hofire⟩)
      · have hCo : dagCutLookup a c.gates S 0 (fun _ => false) o = false := by
          rw [dagCutLookup_coherent a c.gates S c.hwf o hob]
          exact hco
        have hL : dagLookup a c.gates 0 (fun _ => false) o = true := by
          rw [dagLookup_coherent a c.gates c.hwf o hob]
          exact hofire
        obtain ⟨m, hm1, hm2, hm3, hm4⟩ :=
          dagDeviation_aux a c.gates S 0 (fun _ => false) (fun _ => false)
            (fun k => rfl) o (Nat.zero_le o) (by omega) hL hCo
        refine Or.inr (List.any_eq_true.mpr ⟨m, hm3, ?_⟩)
        rw [← dagLookup_coherent a c.gates c.hwf m (by omega)]
        exact hm4
  · intro h
    rcases h with h1 | h2
    · exact evalDagCut_true S c a h1
    · exact cutPart_reachable_fires c S a hreach h2

/-! ### 7. THE REPAIRED TRANSFER (the conditional closure) -/

/-- **THE REPAIRED TRANSFER CLOSES (PROVEN as a conditional — the S2 backward
direction's exact form at the DAG cut form):** cover + the two glosses + the
reachability side condition on the cut → the pair defeats cert. The banked
B5H refutation exhibit is excluded by the predicate (its cut gate is the
whole of `cutEx_S` and is unreachable, `cutEx_S_all_unreachable`), and the
remaining cases close through the account theorem. STATED AS A CONDITIONAL,
never a claim: whether the witness-set certificate SURVIVES this repaired
form is Route B's open question (the pricing's carried item, untouched
here). -/
theorem cutTransfer_repaired_closes (c : Ac0Dag) (S : List Nat)
    (cert : List (List Bool)) (hreach : ∀ j ∈ S, ReachDag c j)
    (hcover : coversEdag S c cert)
    (hnoOver : ∀ a ∈ cert, satOfBits a = false → evalDagCut S c a = false →
      cutPartVal S c a = false)
    (hhun : ∀ a ∈ errsSetDagCut S c cert, satOfBits a = true) :
    ∀ a ∈ cert, evalDag c a = satOfBits a := by
  intro a ha
  cases hlab : satOfBits a with
  | false =>
    cases hb : evalDag c a with
    | false => rfl
    | true =>
      exfalso
      have hacc := (evalDag_cut_account c S a hreach).mp hb
      rcases hacc with h1 | h2
      · have hmem : a ∈ errsSetDagCut S c cert :=
          mem_errsSetDagCut ha (by rw [h1, hlab]; simp)
        exact absurd (hhun a hmem) (by rw [hlab]; simp)
      · cases hc : evalDagCut S c a with
        | true =>
          have hmem : a ∈ errsSetDagCut S c cert :=
            mem_errsSetDagCut ha (by rw [hc, hlab]; simp)
          exact absurd (hhun a hmem) (by rw [hlab]; simp)
        | false =>
          rw [hnoOver a ha hlab hc] at h2
          exact Bool.noConfusion h2
  | true =>
    cases hb : evalDag c a with
    | true => rfl
    | false =>
      exfalso
      cases hc : evalDagCut S c a with
      | true => exact absurd (evalDagCut_true S c a hc) (by rw [hb]; simp)
      | false =>
        have hmem : a ∈ errsSetDagCut S c cert :=
          mem_errsSetDagCut ha (by rw [hc, hlab]; simp)
        have hcp : cutPartVal S c a = true := by rw [hcover a hmem, hlab]
        exact absurd (cutPart_reachable_fires c S a hreach hcp) (by rw [hb]; simp)

/-- The repaired condition-F candidate's sufficiency datum (the pricing's
"`defPairFdag` + `ReachDag` + the pointed wiring gloss, stated, never
claimed" — here STATED and PROVEN as a conditional): the repaired transfer
closes the defeats clause, so with the size bookkeeping the cut-form
condition F holds. -/
theorem defPairFdag_of_repairedTransfer (c : Ac0Dag) (S : List Nat)
    (cert : List (List Bool)) (s : Nat) (hreach : ∀ j ∈ S, ReachDag c j)
    (hcover : coversEdag S c cert)
    (hnoOver : ∀ a ∈ cert, satOfBits a = false → evalDagCut S c a = false →
      cutPartVal S c a = false)
    (hhun : ∀ a ∈ errsSetDagCut S c cert, satOfBits a = true)
    (hsize : cutRestSize S c = s) :
    defPairFdag cert s S c :=
  ⟨hsize, cutTransfer_repaired_closes c S cert hreach hcover hnoOver hhun⟩

/-! ### 8. THE HONESTY LEDGER (what closed, what is named, what stays open) -/

/-!
**WHAT CLOSED (all PROVEN, zero sorries in this file):**

- THE REACHABILITY PREDICATE (`ReachL`/`ReachDag`, the inductive form over
  the strictly-earlier structure, with the one-step unfolding `ReachStep` and
  its exactness `reachL_iff`);
- THE COMPUTATION AND ITS DECIDABILITY (`refEdge`/`reachStep`/`reachDown`,
  `reachDown_iff`/`reachSet_correct` — the fold from the top, terminating by
  the strictly-earlier topological order — and the instance
  `reachDagDecidable`: decidable on the banked gate list ALONE, no eval, no
  input quantification);
- THE INSTANTIATIONS: the shared exhibit's gate 0 reachable through BOTH
  consumers (`sharedEx_reach0`, `sharedEx_reach0_via2`, and the computed
  `sharedEx_reachSet = [0, 1, 2]`); the UNREACHABLE exhibits
  (`reachDag_false_of_dangling`, `danglingEx_notReach0`, and the computed
  `cutEx_reachSet = [2]`);
- THE RESOLUTION ENGINE (`dagLookup_past`, `dagLookup_coherent` and its cut
  mirror `dagCutLookup_coherent`): the full lookup resolves each gate
  exactly, the alias-chain accumulator's exactness half;
- THE REACHABILITY-SOUNDNESS LEMMA (`reachDag_sound`): a reachable gate's
  TRUE value reaches the top — the alias-encoding's reachability is SOUND as
  stated;
- THE MASKING HALF (`dagCutLookup_true`, `dagCutValOf_true`,
  `evalDagCut_true`): the cut's false-forcing only lowers — the residual
  never exceeds the full;
- THE ACCOUNT (`dagDeviation_aux`, `evalDag_cut_account`): with the
  reachability side condition, the full eval = residual OR cut's resolved
  contribution — the S2 pointwise identity's honest cut analogue, the very
  identity B5H named as missing;
- THE REPAIRED TRANSFER (`cutTransfer_repaired_closes`,
  `defPairFdag_of_repairedTransfer`): the S2 backward direction's exact form
  closes at the DAG cut form, conditional on `∀ j ∈ S, ReachDag c j`.

**THE BANKED NEGATIVES:**

- THE UPWARD DIRECTION IS FALSE (`reachDag_not_upward`, exhibit `upEx`):
  reachability closes downward along the ref edges, never upward — a
  reachable gate's consumers can dangle;
- THE MASKED-CUT FALSIFIER DOES NOT FIRE: the pricing's form-(a) falsifier
  (a reachable-but-masked cut) is UNCONSTRUCTIBLE at the pure-alias encoding
  — `reachDag_sound` + `evalDagCut_true` kernel-refute its constructibility.
  THE HONEST BOUNDARY: the boundary is the ENCODING's boundary — masking
  lives where gates compose over OTHER GATES' values (the gate-input-edge
  class, S3-D1's `d4InnerBudget` lever territory), not in the alias class.
  The reachability side condition ALONE (no pointed wiring gloss needed)
  carries the S2 backward direction at this encoding — a real
  simplification for Piece 2.

**WHAT STAYS OPEN (carried, never claimed):**

- THE RESISTANCE SIDE (the pricing's named open question): whether the
  witness-set certificate survives the REPAIRED cut form — this session
  banks the repaired form's CLOSURE as a conditional, not the certificate's
  survival;
- PIECE 2's falsifier test passes its pre-check: `cutEx`'s cut gate is
  excluded by `ReachDag` (`cutEx_notReach0`, `cutEx_S_all_unreachable`) and
  the repaired form closes on it — the full re-fire of `cutTransfer_breaks`
  through the repaired form is Piece 2's work;
- the dichotomy half at the every-gate-shared DAG (Piece 3's falsifier
  shape) awaits the DAG-class step machinery.

**NO STATEMENT WAS WEAKENED, AND NO P vs NP CLAIM IS MADE ANYWHERE:** every
schema, measure, predicate and datum above is a FILTER on the receipts and
the rows, never a claim about SAT or circuits. A rung that fails is a banked
negative.
-/

end B5P
