import SlotIIAtom

/-!
# Item 1 candidate shadow (CONDITIONAL / DESIGN ONLY)

Room: papers/candidates_item1/. This file is NOT a filler exhibit and
claims no existence of any filler, no P vs NP result, and no circuit
lower bound. It kernel-checks two design facts about the fixed form
in SlotIIAtom.lean:

1. `no_tmBarrierSlot`: there is no `TMBarrierSlot` at all. At fuel >= 1
   the pair-of-queries pump codes attain every cost `(fuel, q)` at the
   empty oracle, so `universalProofTM` forces `Qb (fuel, q) = true` for
   every `q`, contradicting `breakRel`. At fuel 0 every cost is `(0,0)`,
   contradicting `cost_nonconstant`. Hence every candidate below is
   killed at TM grade by this one lemma, whatever its flavour.

2. `codeBarrierSlot_engineered_behavior`: `CodeBarrierSlot` (free
   behaviour functions, no `tm_consistent`) is inhabited by an explicit
   engineered behaviour. This is a stipulated toy behaviour, NOT a
   filler: its `oracleCost` is not computed by any machine. It shows
   the behaviour grade alone is too weak to be the intended target.
-/

namespace CandidateShadowItem1

open SlotIIAtom

/-- Pump code: `q` executed queries, unconditional, on input 0. -/
def pumpCode : Nat → OCode
  | 0 => .zero
  | n + 1 => .pair .query (pumpCode n)

theorem pump_eval :
    ∀ (k n : Nat), ∃ y,
      OEvalnQ (fun _ => false) (k + 1) (pumpCode n) 0 = some (y, n) := by
  intro k n
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [pumpCode, OEvalnQ]
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨Nat.pair 0 y, ?_⟩
    simp [pumpCode, OEvalnQ, hy]
    omega

theorem pump_tmCost (k q : Nat) :
    tmCost (fun _ => false) (k + 1) (pumpCode q) 0 = (k + 1, q) := by
  obtain ⟨y, hy⟩ := pump_eval k q
  simp [tmCost, hy]

theorem tmCost_zero (O : Nat → Bool) (c : OCode) (x : Nat) :
    tmCost O 0 c x = (0, 0) := by
  simp [tmCost, OEvalnQ]

/-- Every TM cost has the fixed bits coordinate `fuel`. -/
theorem tmCost_mem (O : Nat → Bool) (fuel : Nat) (c : OCode) (x : Nat) :
    ∃ q, tmCost O fuel c x = (fuel, q) := by
  unfold tmCost
  cases h : OEvalnQ O fuel c x with
  | none => exact ⟨0, by simp⟩
  | some p => exact ⟨p.2, by simp⟩

/-- Design fact 1: the TM-grade slot is empty (see header). -/
theorem no_tmBarrierSlot : ¬ Nonempty TMBarrierSlot := by
  rintro ⟨C⟩
  cases hfuel : C.fuel with
  | zero =>
    obtain ⟨p, q, hpq⟩ := C.cost_nonconstant
    apply hpq
    have hp : C.oracleCost (fun _ => false) p = (0, 0) := by
      rw [C.tm_consistent]
      simp [hfuel, tmCost_zero]
    have hq : C.oracleCost (fun _ => false) q = (0, 0) := by
      rw [C.tm_consistent]
      simp [hfuel, tmCost_zero]
    rw [hp, hq]
  | succ k =>
    obtain ⟨O, p, hbreak⟩ := C.breakRel
    -- Name the query count of the breaking evaluation.
    obtain ⟨q', hq'⟩ := tmCost_mem (fun n => O (OCode.query, n)) (k + 1) p.1 p.2
    have hcost : C.oracleCost O p = (k + 1, q') := by
      rw [C.tm_consistent]
      simp [hfuel, hq']
    have huniv := C.universalProofTM (pumpCode q', 0)
    have hemp : C.oracleCost (fun _ => false) (pumpCode q', 0) = (k + 1, q') := by
      rw [C.tm_consistent]
      simp [hfuel, pump_tmCost k q']
    rw [hemp] at huniv
    rw [hcost] at hbreak
    rw [huniv] at hbreak
    exact Bool.noConfusion hbreak

/-! ## Design fact 2: engineered behaviour-grade inhabitant (toy, not a filler) -/

def engQb : Cost → Bool :=
  fun c => if c = (1, 0) ∨ c = (2, 2) then false else true

def engOracleCost : ((Nat.Partrec.Code × Nat) → Bool) →
    (Nat.Partrec.Code × Nat) → Cost :=
  fun O p => if O p then (2, 2)
    else if p.2 % 2 = 0 then (2, 0) else (2, 1)

def engAlgCost : ((Nat.Partrec.Code × Nat) → Int) →
    (Nat.Partrec.Code × Nat) → Cost :=
  fun At p => if At p = 2 then (2, 2)
    else if At p = 1 then (2, 2)
    else if p.2 % 2 = 0 then (2, 0) else (2, 1)

theorem engQb_true_of_ne {c : Cost} (h1 : c ≠ (1, 0)) (h2 : c ≠ (2, 2)) :
    engQb c = true := by
  simp [engQb, h1, h2]

/-- CONDITIONAL/SHADOW ONLY: explicit stipulated behaviour inhabiting
`CodeBarrierSlot`. Labelled toy: `engOracleCost` is stipulated, not
machine-computed, so this is not a filler and not `GAP_REAL_PPT`
evidence beyond exposing the weakness of the behaviour grade. -/
def engineeredCodeBarrierSlot : CodeBarrierSlot where
  oracleCost := engOracleCost
  algCost := engAlgCost
  Qb := engQb
  f := (1, 0)
  universalProofCode := by
    intro p
    show engQb (engOracleCost (fun _ => false) p) = true
    by_cases hpar : p.2 % 2 = 0 <;>
      simp [engOracleCost, hpar, engQb_true_of_ne]
  hf_notQ := by simp [engQb]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨(.zero, 0), (.succ, 0), by simp⟩
  cost_nonconstant := by
    refine ⟨(.zero, 0), (.zero, 1), ?_⟩
    simp [engOracleCost]
  costA_bool := by
    intro O p
    show engAlgCost (fun a => if O a then (1 : Int) else 0) p
      = engOracleCost O p
    by_cases hO : O p = true <;>
      by_cases hpar : p.2 % 2 = 0 <;>
      simp [engAlgCost, engOracleCost, hO, hpar]
  breakRel := by
    refine ⟨fun _ => true, (.zero, 0), ?_⟩
    simp [engOracleCost, engQb]
  breakAlg := by
    refine ⟨fun _ => 2, (.zero, 0), ?_, ?_⟩
    · intro a ha
      rcases ha with h | h <;> norm_num at h
    · simp [engAlgCost, engQb]
  boundedViolators := by
    refine ⟨5, ?_⟩
    intro c hc
    by_cases h1 : c = (1, 0)
    · subst h1; simp [bits, actions] at hc
    · by_cases h2 : c = (2, 2)
      · subst h2; simp [bits, actions] at hc
      · exact engQb_true_of_ne h1 h2

#print axioms pump_eval
#print axioms pump_tmCost
#print axioms no_tmBarrierSlot
#print axioms engineeredCodeBarrierSlot

end CandidateShadowItem1
