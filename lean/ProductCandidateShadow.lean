import SlotIIAtom

/-!
# Product-clock candidate shadow (loop prodcandidate_01, design/shadow only)

Candidate at the product clock `kappa(p) = size(p) * (x + 1)`
(`CombinedClockShadow.clockProd`, loop combinedclock_01), as a
`TMBetaBarrierSlot` instance in the sense of `SlotIIAtom` section 36:
`beta := prodClock`, `oracleCost` computed by `tmCost` at `beta p`
(`tm_consistent_beta` by `rfl`), `algCost` via `AEvalnQ` at `beta p`,
`Qb` with finite false-set `{(0, 1), (4, 4)}`, `f := (0, 1)`,
bounded violators at `N = 9`.

Attribution (replay, read-only sources): the product-clock gap points
`(4, 4)` and `(5, 4)`, the delta-at-0 oracle witnesses, and the
not-attainable-breaking verdict for `clockProd` are from
`lean/CombinedClockShadow.lean` (loop_combinedclock_01); its
`prodK4_table` empty-spectrum chunk there is disclosed `native_decide`.
Here the empty-unattainability of `(4, 4)` at the product clock is
reproved kernel-side by representation case split
(`s * (x + 1) = 4`: `(s, x) in {(1, 3), (2, 1), (4, 0)}`): size 4 at
input 0 reuses `SlotIIAtom.size4_empty_ne` (kernel, section 37), and
sizes 1 and 2 are tiny kernel `decide +kernel` checks over
`exactList 1` / `exactList 2`. The structure form, `AEvalnQ` machinery
with `AEvalnQ_bool_embed`, `AtStar`, and `AEvalnQ_atStar_size4` are
from `SlotIIAtom` sections 36-37 (candidateN2Beta / candidateN3Beta);
the field-proof pattern follows `CandidateAttainShadow.candidateN2`
(loop item1_17). No native code anywhere in this file.

Label: FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-prod* premise, where
P-prod* admits `kappa = s * (x + 1)`), exactly as the labelling room
labelled N2/N3/N4. The RUN 1607-original label is unchanged and is
not claimed here. No claim about P vs NP, and no circuit lower bound.
-/

namespace ProductCandidateShadow

open SlotIIAtom

/-- Product clock: `size * (input + 1)` (replayed from
`CombinedClockShadow.clockProd`). -/
def prodClock : OCode × Nat → Nat := fun p => codeSize p.1 * (p.2 + 1)

/-- Finite false-set predicate: false exactly at `(0, 1)` and `(4, 4)`. -/
def prodQb : Cost → Bool :=
  fun c => !(c = (0, 1) || c = (4, 4))

theorem prodQb_true_of_ne {c : Cost} (h1 : c ≠ (0, 1)) (h4 : c ≠ (4, 4)) :
    prodQb c = true := by
  simp [prodQb, h1, h4]

/-- Algebraic cost at the product clock, via `AEvalnQ` (tmCost shape). -/
def algCostProd (At : (OCode × Nat) → Int) (p : OCode × Nat) : Cost :=
  match AEvalnQ (fun n => At (OCode.query, n)) (prodClock p) p.1 p.2 with
  | some (_y, q) => (prodClock p, q)
  | none => (prodClock p, 0)

theorem algCostProd_bool (O : (OCode × Nat) → Bool) (p : OCode × Nat) :
    algCostProd (fun a => if O a then (1 : Int) else 0) p
      = tmCost (fun n => O (OCode.query, n)) (prodClock p) p.1 p.2 := by
  unfold algCostProd tmCost
  rw [AEvalnQ_bool_embed]
  rfl

/-! ## Empty-unattainability of `(4, 4)` at the product clock (kernel)

Replayed from `CombinedClockShadow` (`prod_cases4`, `prodK4_empty_ne`),
with the disclosed native table chunk replaced by the size split below:
size 4 reuses `SlotIIAtom.size4_empty_ne`; sizes 1 and 2 are kernel
`decide +kernel` over `exactList`. -/

theorem prod_cases4 {s x : Nat} (h : s * (x + 1) = 4) :
    (s = 1 ∧ x = 3) ∨ (s = 2 ∧ x = 1) ∨ (s = 4 ∧ x = 0) := by
  have hsle : s ≤ 4 := Nat.le_of_dvd (by norm_num) ⟨x + 1, h.symm⟩
  interval_cases s <;> omega

set_option maxRecDepth 100000 in
/-- Kernel empty spectrum at size 1, input 3, fuel 4: no leaf attains
`(4, 4)` at the empty oracle. -/
theorem prodSize1_ok :
    (exactList 1).all (fun c => costB (fun _ => false) 4 c 3 != (4, 4))
      = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel empty spectrum at size 2, input 1, fuel 4: no size-2 code
attains `(4, 4)` at the empty oracle. -/
theorem prodSize2_ok :
    (exactList 2).all (fun c => costB (fun _ => false) 4 c 1 != (4, 4))
      = true := by
  decide +kernel

theorem prodSize1_empty_ne {c : OCode} (hc : codeSize c = 1) :
    costB (fun _ => false) 4 c 3 ≠ (4, 4) := by
  have hmem : c ∈ exactList 1 := by
    have h := mem_exactList c
    rwa [hc] at h
  have hall := List.all_eq_true.mp prodSize1_ok c hmem
  simpa using hall

theorem prodSize2_empty_ne {c : OCode} (hc : codeSize c = 2) :
    costB (fun _ => false) 4 c 1 ≠ (4, 4) := by
  have hmem : c ∈ exactList 2 := by
    have h := mem_exactList c
    rwa [hc] at h
  have hall := List.all_eq_true.mp prodSize2_ok c hmem
  simpa using hall

/-- `(4, 4)` is empty-unattainable at the product clock: no code/input
with `size * (x + 1) = 4` attains 4 empty queries at fuel 4. -/
theorem prodK4_empty_ne {c : OCode} {x : Nat} (h : prodClock (c, x) = 4) :
    tmCost (fun _ => false) 4 c x ≠ (4, 4) := by
  have hcases := prod_cases4 (s := codeSize c) (x := x) h
  intro hh
  have hcost : costB (fun _ => false) 4 c x = (4, 4) := by
    rw [costB_eq_tmCost]; exact hh
  rcases hcases with ⟨hs, hx⟩ | ⟨hs, hx⟩ | ⟨hs, hx⟩
  · subst hx
    exact prodSize1_empty_ne hs hcost
  · subst hx
    exact prodSize2_empty_ne hs hcost
  · subst hx
    exact size4_empty_ne hs (by norm_num) hcost

/-! ## Breaking witnesses at `(4, 4)` -/

/-- Delta-at-0 oracle witness (replayed from `CombinedClockShadow`
`prodK4_oracle`): `rfind' (pair query query)` (size 4) at input 0,
fuel 4, attains 4 queries. Kernel decide. -/
theorem prodK4_oracle :
    tmCost (fun n => Nat.testBit 1 n) 4
      (.rfind' (.pair .query .query)) 0 = (4, 4) := by
  rw [← costB_eq_tmCost]
  decide

/-- Algebraic witness: `SlotIIAtom.AtStar` (value 2 at `(query, 0)`,
else 0) on the same code at the product clock `4 * (0 + 1) = 4`,
via `SlotIIAtom.AEvalnQ_atStar_size4`. -/
theorem algCostProd_atStar :
    algCostProd AtStar (.rfind' (.pair .query .query), 0) = (4, 4) := by
  unfold algCostProd
  have hclock : prodClock (.rfind' (.pair .query .query), 0) = 4 := rfl
  rw [hclock]
  simp [AEvalnQ_atStar_size4]

/-! ## The candidate instance -/

/-- CANDIDATE-COMPLETE (product-clock variant): every
`TMBetaBarrierSlot` field kernel-green in one instance at
`beta p = size(p) * (x + 1)`. Labelled FILLER-UNDER-EXTENDED-SPEC
(EXT-G + P-prod* premise `kappa = s * (x + 1)`) only; no RUN 1607
label is claimed. No P=NP / P!=NP claim, no circuit lower bound. -/
def productCandidate : TMBetaBarrierSlot where
  beta := prodClock
  oracleCost := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (prodClock p) p.1 p.2
  algCost := algCostProd
  Qb := prodQb
  f := (0, 1)
  tm_consistent_beta := fun _ _ => rfl
  universalProofTM := by
    intro p
    obtain ⟨c, x⟩ := p
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (prodClock (c, x)) c x
    show prodQb (tmCost (fun _ => false) (prodClock (c, x)) c x) = true
    rw [hq]
    apply prodQb_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      have hpos : 0 < prodClock (c, x) :=
        Nat.mul_pos (codeSize_pos c) (Nat.succ_pos x)
      omega
    · intro hcon
      have hclock : prodClock (c, x) = 4 := congrArg Prod.fst hcon
      have hq4 : q = 4 := congrArg Prod.snd hcon
      have hcost : tmCost (fun _ => false) 4 c x = (4, 4) := by
        have htmp := hq
        rw [hclock, hq4] at htmp
        exact htmp
      exact prodK4_empty_ne hclock hcost
  hf_notQ := by simp [prodQb]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨(.rfind' (.pair .query .query), 0), (.zero, 0), by decide⟩
  cost_nonconstant := by
    refine ⟨(.zero, 1), (.query, 1), ?_⟩
    have h1 : prodClock (OCode.zero, 1) = 2 := rfl
    have h2 : prodClock (OCode.query, 1) = 2 := rfl
    show tmCost (fun _ => false) (prodClock (OCode.zero, 1)) OCode.zero 1
      ≠ tmCost (fun _ => false) (prodClock (OCode.query, 1)) OCode.query 1
    rw [h1, h2]
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    show algCostProd (fun a => if O a then (1 : Int) else 0) p = _
    exact algCostProd_bool O p
  breakRel := by
    refine ⟨fun a => Nat.testBit 1 a.2, (.rfind' (.pair .query .query), 0), ?_⟩
    show prodQb (tmCost (fun n => Nat.testBit 1 n)
      (prodClock (.rfind' (.pair .query .query), 0))
      (.rfind' (.pair .query .query)) 0) = false
    have h1 : prodClock (.rfind' (.pair .query .query), 0) = 4 := rfl
    rw [h1, prodK4_oracle]
    simp [prodQb]
  breakAlg := by
    refine ⟨AtStar, (.rfind' (.pair .query .query), 0), ?_, ?_⟩
    · intro a ha
      by_cases h : a = (OCode.query, 0)
      · subst h
        simp [AtStar] at ha
      · simp [AtStar, h]
    · show prodQb (algCostProd AtStar (.rfind' (.pair .query .query), 0)) = false
      rw [algCostProd_atStar]
      simp [prodQb]
  boundedViolators := by
    refine ⟨9, ?_⟩
    intro c hc
    by_cases h1 : c = (0, 1)
    · subst h1; simp [bits, actions] at hc
    · by_cases h4 : c = (4, 4)
      · subst h4; simp [bits, actions] at hc
      · exact prodQb_true_of_ne h1 h4

#print axioms prod_cases4
#print axioms prodSize1_ok
#print axioms prodSize2_ok
#print axioms prodK4_empty_ne
#print axioms prodK4_oracle
#print axioms algCostProd_bool
#print axioms algCostProd_atStar
#print axioms productCandidate

end ProductCandidateShadow
