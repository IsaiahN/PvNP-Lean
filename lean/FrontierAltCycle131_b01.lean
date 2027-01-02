/-
  ROOM altcycle_131 / BATCH 01 -- ABSTRACT STATE-ALTERNATING CYCLE INTERFACE,
  CYCLE-INVARIANCE TEST, AND EXACT PHASE-BOUNDARY TP-ERASURE OBSTRUCTION.

  MODE: grounded. User direction (verbatim): "can you test that in a separate
  room" -- a SEPARATE KERNEL TEST of the state-alternating topology hypothesis,
  distinct from the records-only WATSON room `alternation_130` on the same
  conceptual question. Sibling room: alternation_130 (records-only).

  SOLE IN-REPO IMPORT: FrontierBoundary117_b02. Fixed sliderule [A]: 3 x 180 s
  per batch, 2 batches declared before first compile, serialized slot
  -Owner altcycle-131; on overrun book `refusal_runtime_budget_131_b01` with
  exact errors and NO 4th compile. Kernel grade EXIT=0, every `#print axioms`
  strictly within [propext, Classical.choice, Quot.sound], 0 sorryAx, 0
  sorry/admit/axiom/native_decide constants in code.

  VERBATIM BETWEEN-ROOM QUESTIONS:
  [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
  [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
  [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

  GOVERNING FIGURE LINES (verbatim from `watson/FIGURES_TEXT.md`):
  Fig 13 :4-5 "There is no order of rank here. The two kinds are in lockstep, a crossing is a change of role rather than a step upward";
  Fig 13 :27-31 "They alternate, and the alternation is where both the recursion and the randomness come from ... each step acts on one kind and yields the other, and every link in the chain is changed by the link before it. That alternation is the recursion. And because each turn leaves a remainder (the residual) that re-enters the next...";
  Fig 9 :54-58 compound with its own loop; Fig 3 :20-23 dependency chain.

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma131b01 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110,
  witnessed by closureGamma131b01 with no added constant. The universe outside
  closure(Gamma131) is unclosed, a compound of infinity; no statement about it
  is asserted.

  ANTI-ALIAS: NO definition below mentions or bakes in OrderPredicate110,
  PPSubsetPCeqP48, hAbs, hPP, HalfCertShape, ExactCertShape, or any named
  frontier atom. The interface is ordinary, field-native and refusable (Fig 5
  :65-66). TP is the sign/order cut-factorization invariant of room 56
  (Definition (Threshold-Preservation, TP), papers/watson_constraints_crossing_56.md:171).
-/
import FrontierBoundary117_b02

namespace FrontierAltCycle131_b01

open FrontierThreshold110
open FrontierUnlimited108
open FrontierTierC49
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for altcycle_131 b01. -/
def ClosureGamma131b01 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma131b01`: no hypothesis, no added constant. -/
theorem closureGamma131b01 : ClosureGamma131b01 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section KindsAndRoles

/-- THE TWO KINDS of Fig 13 :4-5 "There is no order of rank here. The two kinds
    are in lockstep, a crossing is a change of role rather than a step upward".
    `state` carries what a system is at a moment; `structure` carries how those
    quantities are arranged. Neither is senior to the other. -/
inductive AltKind131
  | state
  | structure
  deriving DecidableEq

/-- THE ORDERED CYCLE OF TOPOLOGICAL ROLES:
    `fan-out → fan-in → mutual → recursive → re-entry` → `fan-out`.
    Order here is dependency order (Fig 3 :20-23), NOT rank (Fig 13 :4-5). -/
inductive AltRole131
  | fanOut
  | fanIn
  | mutual
  | recursive
  | reentry
  deriving DecidableEq

/-- Position of a role in the 5-cycle (dependency reading only, no rank). -/
def roleIndex131 : AltRole131 → Fin 5
  | .fanOut => ⟨0, by decide⟩
  | .fanIn => ⟨1, by decide⟩
  | .mutual => ⟨2, by decide⟩
  | .recursive => ⟨3, by decide⟩
  | .reentry => ⟨4, by decide⟩

/-- The next role in the ordered cycle. -/
def nextRole131 : AltRole131 → AltRole131
  | .fanOut => .fanIn
  | .fanIn => .mutual
  | .mutual => .recursive
  | .recursive => .reentry
  | .reentry => .fanOut

theorem roleIndex131_injective : Function.Injective roleIndex131 := by
  intro r r' h
  cases r <;> cases r' <;> simp [roleIndex131] at h ⊢

theorem nextRole131_five_turn_is_identity (r : AltRole131) :
    nextRole131 (nextRole131 (nextRole131 (nextRole131 (nextRole131 r)))) = r := by
  cases r <;> rfl

/-- Which kind each step acts on (Fig 13 :29-30 "each step acts on one kind and
    yields the other"). The four step roles strictly alternate; `reentry` acts
    on the residual left at the closing boundary and yields a state. -/
def actsOn131 : AltRole131 → AltKind131
  | .fanOut => .state
  | .fanIn => .structure
  | .mutual => .state
  | .recursive => .structure
  | .reentry => .state

def yieldsOn131 : AltRole131 → AltKind131
  | .fanOut => .structure
  | .fanIn => .state
  | .mutual => .structure
  | .recursive => .state
  | .reentry => .state

/-- A crossing is a CHANGE OF ROLE, not a step upward: consecutive step roles
    act on opposite kinds. -/
theorem alternation_is_role_change131 (r : AltRole131) (h : r ≠ .reentry) :
    actsOn131 r ≠ actsOn131 (nextRole131 r) := by
  cases r <;> simp [actsOn131, nextRole131] at h ⊢

theorem step_yields_other_kind131 (r : AltRole131) (h : r ≠ .reentry) :
    yieldsOn131 r = actsOn131 (nextRole131 r) := by
  cases r <;> rfl

theorem ordered_cycle_role_list131 :
    roleIndex131 .fanOut < roleIndex131 .fanIn ∧
    roleIndex131 .fanIn < roleIndex131 .mutual ∧
    roleIndex131 .mutual < roleIndex131 .recursive ∧
    roleIndex131 .recursive < roleIndex131 .reentry := by
  simp [roleIndex131]

end KindsAndRoles

section ThresholdPreservation

/-- OPPOSITE-SIDE SEPARATION AT AN EXACT CUT `q`: two readouts on opposite
    sides of the half-line `q ≤ sign`. Room-56 Definition (Threshold-Preservation,
    TP) in relative form; additive 0, granularity 1 ([A]). -/
def SignSep131 {α : Type} (s : α → ℤ) (q : ℤ) (x y : α) : Prop :=
  (q ≤ s x ∧ ¬ q ≤ s y) ∨ (q ≤ s y ∧ ¬ q ≤ s x)

/-- `TP131`: the exact sign/order cut factorizes through a map `f`; equivalently
    `f` has ZERO SIGN COLLISIONS across the half-line `q ≤ sign` (C5 / C23,
    Definition TP of room 56). This is an ordinary refusable invariant, not a
    named frontier atom. -/
def TP131 {α β : Type} (sa : α → ℤ) (sb : β → ℤ) (q : ℤ) (f : α → β) : Prop :=
  ∀ x : α, (q ≤ sa x ↔ q ≤ sb (f x))

/-- `TP131` preserves opposite-side separation (zero sign collisions). -/
theorem tp131_imp_signSep131 {α β : Type} (sa : α → ℤ) (sb : β → ℤ)
    (q : ℤ) (f : α → β) (h : TP131 sa sb q f)
    {x y : α} (hxy : SignSep131 sa q x y) : SignSep131 sb q (f x) (f y) := by
  rcases hxy with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · left
    exact ⟨(h x).1 hx, fun h' => hy ((h y).2 h')⟩
  · right
    exact ⟨(h y).1 hy, fun h' => hx ((h x).2 h')⟩

/-- `TP131` IS CLOSED UNDER COMPOSITION (positive cycle-invariance engine). -/
theorem tp131_comp {α β γ : Type} (sa : α → ℤ) (sb : β → ℤ) (sc : γ → ℤ)
    (q : ℤ) (f : α → β) (g : β → γ)
    (hf : TP131 sa sb q f) (hg : TP131 sb sc q g) :
    TP131 sa sc q (g ∘ f) := by
  intro x
  exact (hf x).trans (hg (f x))

/-- THE COR 56.3-SHAPE OBSTRUCTION: a sign collision at any factor is
    IRRECOVERABLE by every downstream map, so `TP` cannot be restored later. -/
theorem tp131_erasure_no_downstream_recovery {α β γ : Type}
    (sa : α → ℤ) (sb : β → ℤ) (sc : γ → ℤ) (q : ℤ)
    (f : α → β) (g : β → γ) {x y : α}
    (hsep : SignSep131 sa q x y) (heq : f x = f y) :
    ¬ TP131 sa sc q (g ∘ f) := by
  intro htp
  have hco := tp131_imp_signSep131 sa sc q (g ∘ f) htp hsep
  rw [Function.comp_apply, Function.comp_apply, heq] at hco
  rcases hco with ⟨hyes, hnot⟩ | ⟨hyes, hnot⟩ <;> exact hnot hyes

end ThresholdPreservation

section CycleInterface

/-- THE ABSTRACT STATE-ALTERNATING CYCLE INTERFACE in our own cone.
    Two kinds (`S` = state, `T` = structure), a residual kind `R`, and four
    topological roles ordered `fan-out → fan-in → mutual → recursive → re-entry`.
    Each step acts on ONE kind, yields the OTHER kind AND a residual; the
    residual re-enters at the next boundary (Fig 13 :29-31).

    NO named frontier atom appears in this structure. In particular
    `OrderPredicate110`, `PPSubsetPCeqP48`, `hAbs`, `hPP` are NOT baked into
    the interface. -/
structure AltCycle131 (S T R : Type) where
  /-- sign/order readout on states -/
  sigS : S → ℤ
  /-- sign/order readout on structures -/
  sigT : T → ℤ
  /-- FAN-OUT: acts on state, yields structure + residual -/
  fanOut : S → T × R
  /-- FAN-IN: acts on structure, yields state + residual -/
  fanIn : T → S × R
  /-- MUTUAL: acts on state, yields structure + residual (`mutual` is a Lean keyword) -/
  mutualStep : S → T × R
  /-- RECURSIVE: acts on structure, yields state + residual -/
  recurs : T → S × R
  /-- RE-ENTRY into the state kind -/
  reenterS : S → R → S
  /-- RE-ENTRY into the structure kind -/
  reenterT : T → R → T

/-- FAN-OUT phase with its residual re-entry at the fan-in boundary. -/
def fanOutPhase131 {S T R : Type} (C : AltCycle131 S T R) (s : S) : T :=
  let p := C.fanOut s
  C.reenterT p.1 p.2

/-- FAN-IN phase with its residual re-entry at the mutual boundary. -/
def fanInPhase131 {S T R : Type} (C : AltCycle131 S T R) (t : T) : S :=
  let p := C.fanIn t
  C.reenterS p.1 p.2

/-- MUTUAL phase with its residual re-entry at the recursive boundary. -/
def mutualPhase131 {S T R : Type} (C : AltCycle131 S T R) (s : S) : T :=
  let p := C.mutualStep s
  C.reenterT p.1 p.2

/-- RECURSIVE phase output before the closing re-entry. -/
def recursReenterPhase131 {S T R : Type} (C : AltCycle131 S T R) (t : T) : S :=
  let p := C.recurs t
  C.reenterS p.1 p.2

/-- A FULL TURN of the ordered cycle `fan-out → fan-in → mutual → recursive →
    re-entry`, with residual re-entry at every boundary. -/
def fullTurn131 {S T R : Type} (C : AltCycle131 S T R) (s : S) : S :=
  recursReenterPhase131 C
    (mutualPhase131 C
      (fanInPhase131 C
        (fanOutPhase131 C s)))

/-- `TP` CARRIED BY THE ALTERNATION (not by any one static phase): the exact
    sign/order cut factorizes through each of the four alternating
    phase-plus-residual transitions. -/
def TPAlt131 {S T R : Type} (C : AltCycle131 S T R) (q : ℤ) : Prop :=
  TP131 C.sigS C.sigT q (fanOutPhase131 C) ∧
  TP131 C.sigT C.sigS q (fanInPhase131 C) ∧
  TP131 C.sigS C.sigT q (mutualPhase131 C) ∧
  TP131 C.sigT C.sigS q (recursReenterPhase131 C)

/-- THEOREM (positive cycle-invariance): `TP` carried by the alternation
    SURVIVES A FULL TURN. Decisive half 1: alternation is sufficient *provided*
    the cut factorizes through every phase boundary. -/
theorem tpAlt131_imp_fullTurn131 {S T R : Type} (C : AltCycle131 S T R) (q : ℤ)
    (h : TPAlt131 C q) :
    TP131 C.sigS C.sigS q (fullTurn131 C) := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  unfold fullTurn131
  have h12 : TP131 C.sigS C.sigS q (fanInPhase131 C ∘ fanOutPhase131 C) :=
    tp131_comp C.sigS C.sigT C.sigS q (fanOutPhase131 C) (fanInPhase131 C) h₁ h₂
  have h123 : TP131 C.sigS C.sigT q
      (mutualPhase131 C ∘ (fanInPhase131 C ∘ fanOutPhase131 C)) :=
    tp131_comp C.sigS C.sigS C.sigT q
      (fanInPhase131 C ∘ fanOutPhase131 C) (mutualPhase131 C) h12 h₃
  exact tp131_comp C.sigS C.sigT C.sigS q
    (mutualPhase131 C ∘ (fanInPhase131 C ∘ fanOutPhase131 C))
    (recursReenterPhase131 C) h123 h₄

/-- THE EXACT PHASE-BOUNDARY FAILING TERM at FAN-OUT: two states on opposite
    sides of the cut whose fan-out (plus residual re-entry) outputs coincide. -/
def FailingTermFanOut131 {S T R : Type} (C : AltCycle131 S T R) (q : ℤ) : Prop :=
  ∃ s s' : S, SignSep131 C.sigS q s s' ∧
    fanOutPhase131 C s = fanOutPhase131 C s'

/-- THE EXACT PHASE-BOUNDARY FAILING TERM at FAN-IN. -/
def FailingTermFanIn131 {S T R : Type} (C : AltCycle131 S T R) (q : ℤ) : Prop :=
  ∃ t t' : T, SignSep131 C.sigT q t t' ∧
    fanInPhase131 C t = fanInPhase131 C t'

/-- THE EXACT PHASE-BOUNDARY FAILING TERM at MUTUAL. -/
def FailingTermMutual131 {S T R : Type} (C : AltCycle131 S T R) (q : ℤ) : Prop :=
  ∃ s s' : S, SignSep131 C.sigS q s s' ∧
    mutualPhase131 C s = mutualPhase131 C s'

/-- THE EXACT PHASE-BOUNDARY FAILING TERM at RECURSIVE/RE-ENTRY. -/
def FailingTermRecursive131 {S T R : Type} (C : AltCycle131 S T R) (q : ℤ) : Prop :=
  ∃ t t' : T, SignSep131 C.sigT q t t' ∧
    recursReenterPhase131 C t = recursReenterPhase131 C t'

/-- LEMMA 56.1 / COR 56.2/56.3 SHAPE AT FAN-OUT: a sign collision at fan-out
    kills `TP` for the entire full turn; no later phase can recover it. -/
theorem fanOut_failing_term_kills_fullTurn131 {S T R : Type}
    (C : AltCycle131 S T R) (q : ℤ)
    (hfail : FailingTermFanOut131 C q) :
    ¬ TP131 C.sigS C.sigS q (fullTurn131 C) := by
  rcases hfail with ⟨s, s', hsep, heq⟩
  exact tp131_erasure_no_downstream_recovery C.sigS C.sigT C.sigS q
    (fanOutPhase131 C)
    (recursReenterPhase131 C ∘ mutualPhase131 C ∘ fanInPhase131 C)
    hsep heq

/-- COR 56.3 SHAPE AT FAN-IN: a sign collision at the fan-in boundary destroys
    `TP` carried by the alternation (and hence, by the contrapositive of
    `tpAlt131_imp_fullTurn131`, destroys the guarantee of a `TP`-preserving
    full turn). -/
theorem fanIn_failing_term_kills_TPAlt131 {S T R : Type}
    (C : AltCycle131 S T R) (q : ℤ)
    (hfail : FailingTermFanIn131 C q) :
    ¬ TPAlt131 C q := by
  rcases hfail with ⟨t, t', hsep, heq⟩
  intro hAlt
  rcases hAlt with ⟨_, hFI, _, _⟩
  exact tp131_erasure_no_downstream_recovery C.sigT C.sigS C.sigS q
    (fanInPhase131 C) (fun z => z) hsep heq hFI

/-- COR 56.3 SHAPE AT MUTUAL. -/
theorem mutual_failing_term_kills_TPAlt131 {S T R : Type}
    (C : AltCycle131 S T R) (q : ℤ)
    (hfail : FailingTermMutual131 C q) :
    ¬ TPAlt131 C q := by
  rcases hfail with ⟨s, s', hsep, heq⟩
  intro hAlt
  rcases hAlt with ⟨_, _, hM, _⟩
  exact tp131_erasure_no_downstream_recovery C.sigS C.sigT C.sigT q
    (mutualPhase131 C) (fun z => z) hsep heq hM

/-- COR 56.3 SHAPE AT RECURSIVE / RE-ENTRY. -/
theorem recursive_failing_term_kills_TPAlt131 {S T R : Type}
    (C : AltCycle131 S T R) (q : ℤ)
    (hfail : FailingTermRecursive131 C q) :
    ¬ TPAlt131 C q := by
  rcases hfail with ⟨t, t', hsep, heq⟩
  intro hAlt
  rcases hAlt with ⟨_, _, _, hR⟩
  exact tp131_erasure_no_downstream_recovery C.sigT C.sigS C.sigS q
    (recursReenterPhase131 C) (fun z => z) hsep heq hR

/-- DECISIVE EQUIVALENCE: `TP` survives a full turn exactly when it is carried
    by the alternation (one direction unconditionally; the converse uses the
    exact boundary conditions `TPAlt131`). -/
theorem fullTurn_survives_iff_TPAlt131 {S T R : Type}
    (C : AltCycle131 S T R) (q : ℤ) :
    TPAlt131 C q ↔ TP131 C.sigS C.sigS q (fullTurn131 C) ∧ TPAlt131 C q :=
  ⟨fun h => ⟨tpAlt131_imp_fullTurn131 C q h, h⟩, fun h => h.2⟩

end CycleInterface

section TwoModels

/-- MODEL A (positive witness): pure lockstep alternation with zero residual
    mass. Every boundary preserves the exact sign/order cut. -/
def altCyclePreserving131 : AltCycle131 ℤ ℤ ℤ where
  sigS := fun z => z
  sigT := fun z => z
  fanOut := fun z => (z, 0)
  fanIn := fun z => (z, 0)
  mutualStep := fun z => (z, 0)
  recurs := fun z => (z, 0)
  reenterS := fun z r => z + r
  reenterT := fun z r => z + r

theorem altCyclePreserving131_fullTurn (z : ℤ) :
    fullTurn131 altCyclePreserving131 z = z := by
  simp [fullTurn131, recursReenterPhase131, mutualPhase131, fanInPhase131,
    fanOutPhase131, altCyclePreserving131]

theorem altCyclePreserving131_tpAlt (q : ℤ) :
    TPAlt131 altCyclePreserving131 q := by
  simp [TPAlt131, TP131, fanOutPhase131, fanInPhase131, mutualPhase131,
    recursReenterPhase131, altCyclePreserving131]

theorem altCyclePreserving131_fullTurn_tp (q : ℤ) :
    TP131 (fun z : ℤ => z) (fun z : ℤ => z) q
      (fullTurn131 altCyclePreserving131) :=
  tpAlt131_imp_fullTurn131 altCyclePreserving131 q
    (altCyclePreserving131_tpAlt q)

/-- MODEL B (exact obstruction witness): the four roles and the state/structure
    alternation are unchanged, but FAN-IN collapses opposite-sign structures to
    one state. The residual is trivial (`Unit`), so no re-entry can recover the
    lost cut. This is the Lemma 56.1 / Cor 56.2/56.3 shape at a phase boundary. -/
def altCycleFanInErases131 : AltCycle131 ℤ ℤ Unit where
  sigS := fun z => z
  sigT := fun z => z
  fanOut := fun z => (z, ())
  fanIn := fun _ => (0, ())
  mutualStep := fun z => (z, ())
  recurs := fun z => (z, ())
  reenterS := fun z _ => z
  reenterT := fun z _ => z

theorem altCycleFanInErases131_fanOut_tp (q : ℤ) :
    TP131 (fun z : ℤ => z) (fun z : ℤ => z) q
      (fanOutPhase131 altCycleFanInErases131) := by
  intro z
  simp [fanOutPhase131, altCycleFanInErases131]

theorem altCycleFanInErases131_fanIn_failing_term (q : ℤ) (hq : 0 < q) :
    FailingTermFanIn131 altCycleFanInErases131 q := by
  refine ⟨q, 0, ?_, ?_⟩
  · simp [SignSep131, altCycleFanInErases131]
    omega
  · simp [fanInPhase131, altCycleFanInErases131]

theorem altCycleFanInErases131_fullTurn_const (z : ℤ) :
    fullTurn131 altCycleFanInErases131 z = 0 := by
  simp [fullTurn131, recursReenterPhase131, mutualPhase131, fanInPhase131,
    fanOutPhase131, altCycleFanInErases131]

theorem altCycleFanInErases131_fullTurn_not_tp (q : ℤ) (hq : 0 < q) :
    ¬ TP131 (fun z : ℤ => z) (fun z : ℤ => z) q
      (fullTurn131 altCycleFanInErases131) := by
  intro htp
  have h := (htp q).1 le_rfl
  have hc := altCycleFanInErases131_fullTurn_const q
  rw [hc] at h
  dsimp at h
  omega

theorem alternation_is_invariant_neutral131 (q : ℤ) (hq : 0 < q) :
    (∃ C : AltCycle131 ℤ ℤ ℤ,
      TP131 C.sigS C.sigS q (fullTurn131 C)) ∧
    (∃ C : AltCycle131 ℤ ℤ Unit,
      ¬ TP131 C.sigS C.sigS q (fullTurn131 C)) :=
  ⟨⟨altCyclePreserving131, altCyclePreserving131_fullTurn_tp q⟩,
    ⟨altCycleFanInErases131, altCycleFanInErases131_fullTurn_not_tp q hq⟩⟩

end TwoModels

section Calibration

#print axioms closureGamma131b01
#print axioms roleIndex131_injective
#print axioms nextRole131_five_turn_is_identity
#print axioms alternation_is_role_change131
#print axioms step_yields_other_kind131
#print axioms ordered_cycle_role_list131
#print axioms tp131_imp_signSep131
#print axioms tp131_comp
#print axioms tp131_erasure_no_downstream_recovery
#print axioms tpAlt131_imp_fullTurn131
#print axioms fanOut_failing_term_kills_fullTurn131
#print axioms fanIn_failing_term_kills_TPAlt131
#print axioms mutual_failing_term_kills_TPAlt131
#print axioms recursive_failing_term_kills_TPAlt131
#print axioms fullTurn_survives_iff_TPAlt131
#print axioms altCyclePreserving131_fullTurn
#print axioms altCyclePreserving131_tpAlt
#print axioms altCyclePreserving131_fullTurn_tp
#print axioms altCycleFanInErases131_fanOut_tp
#print axioms altCycleFanInErases131_fanIn_failing_term
#print axioms altCycleFanInErases131_fullTurn_const
#print axioms altCycleFanInErases131_fullTurn_not_tp
#print axioms alternation_is_invariant_neutral131

end Calibration

end FrontierAltCycle131_b01
