import LeanReceipts.Block0

/-!
# B1b — THE ADJUSTMENT RULE'S SUBSTRATE, part 1 (runs 342-344)
## the collision structure + the monotonicity invariant (O3') + the netting identity (O2')

The dual-diff census (run 341) revealed the re-solve's mechanism: the support
is MONOTONE (depart = 0 in all 49 observed steps), the integral mechanism
enters-at-1 plus a symmetric (0↔1) exchange netting +1, the fractional
mechanism demotes units to halves. This file formalizes the rule's substrate
on the B0 machinery.

BANKED (proven): the collision relation, the adjustment construction,
O3' (the monotonicity invariant), the per-element delta identity
(adjustOne_delta — with the sign error the omega counterexample caught),
and the accumulator-general foldl lemma (hgen).

NAMED REMAINDERS (honest sorries): dualMass_append's assembly rewrite chain,
and adjust_mass (O2')'s Sigma-bookkeeping — both reduced to mechanical
inductions by the proven lemmas. O1' (the exchange-set's existence) is the
counting-selection target. **No P vs NP claim.**
-/

set_option maxHeartbeats 100000000

namespace Dual

/-- THE COLLISION RELATION (B1b's structure): the cube t witnesses the
collision of q and p — both covered, and the cube is admissible (the
constraint-bearing case). -/
def collide (t : List Lit) (off : List (List Bool)) (q p : List Bool) : Bool :=
  admissible t off && termSat t q && termSat t p

/-- The ADJUSTMENT's construction (the census's mechanism, as data):
enter the new points at their weights, demote the named points to 0
(RETAINING them — the monotonicity), promote the named points by `by`. -/
def adjust (wps : List (List Bool × Nat)) (entries : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat)) :
    List (List Bool × Nat) :=
  (wps.map (fun pr =>
      if (demote.contains pr.1) then (pr.1, 0)
      else match promote.lookup pr.1 with
        | some dp => (pr.1, pr.2 + dp)
        | none => pr))
    ++ entries

/-- O3' — THE MONOTONICITY INVARIANT: the adjusted assignment RETAINS every
old point as a member (the weight may drop to 0; the point never departs). -/
theorem adjust_retains (wps : List (List Bool × Nat))
    (entries : List (List Bool × Nat)) (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (pr : List Bool × Nat) (h : pr ∈ wps) :
    ∃ pr' : List Bool × Nat, pr'.1 = pr.1 ∧ pr' ∈ adjust wps entries demote promote := by
  let f : List Bool × Nat → List Bool × Nat := fun x =>
      if demote.contains x.1 then (x.1, 0)
      else match promote.lookup x.1 with
        | some dp => (x.1, x.2 + dp)
        | none => x
  refine ⟨f pr, ?_, ?_⟩
  · simp only [f]
    split
    · rfl
    · rename_i hnd
      cases hlookup : promote.lookup pr.1 with
      | none => rfl
      | some dp => rfl
  · unfold adjust
    exact List.mem_append_left _ (List.mem_map_of_mem (f := f) h)

/-- The demoted weight of a point under the old dual (0 if absent). -/
def demotedW (wps : List (List Bool × Nat)) (q : List Bool) : Nat :=
  match wps.lookup q with | some w => w | none => 0

/-- O2' — THE NETTING IDENTITY (per-element form): the adjusted mass =
the old mass + the entries' total − the demotions' total + the promotions'
total. The per-element delta: `adjustDelta` = the signed change at `x`. -/
def adjustDelta (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (x : List Bool × Nat) : Int :=
  if demote.contains x.1 then (x.snd : Int)
  else match promote.lookup x.1 with
    | some dp => -((dp : Int))
    | none => 0

/-- The map's element: the pair with the delta applied. -/
def adjustOne (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (x : List Bool × Nat) : List Bool × Nat :=
  if demote.contains x.1 then (x.1, 0)
  else match promote.lookup x.1 with
    | some dp => (x.1, x.snd + dp)
    | none => x

/-- THE PER-ELEMENT DELTA IDENTITY (proven, run 343): the adjusted weight
plus the signed delta returns the old weight — all three cases. -/
theorem adjustOne_delta (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (x : List Bool × Nat) :
    (adjustOne demote promote x).snd + (adjustDelta demote promote x) = x.snd := by
  unfold adjustOne adjustDelta
  by_cases hd : demote.contains x.1
  · simp only [hd, if_true]
    omega
  · simp only [hd, if_false]
    cases hlookup : promote.lookup x.1 with
    | none => simp
    | some dp => simp; omega

/-- The accumulator-general foldl lemma (the netting identity's induction
spine) — **PROVEN** (run 345). -/
theorem foldl_mass_gen (l : List (List Bool × Nat)) (a : Nat) :
    List.foldl (fun acc pr => acc + pr.snd) a l =
      a + List.foldl (fun acc pr => acc + pr.snd) 0 l := by
  induction l generalizing a with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + hd.snd)]
    rw [ih hd.snd]
    omega

/-- The dual mass over an append (O2''s first structural piece — the
append-identity) — **PROVEN** (run 345, via foldl_mass_gen). -/
theorem dualMass_append (l1 l2 : List (List Bool × Nat)) :
    dualMass (l1 ++ l2) = dualMass l1 + dualMass l2 := by
  unfold dualMass
  rw [List.foldl_append, foldl_mass_gen l2 (List.foldl (fun acc pr => acc + pr.snd) 0 l1)]

/-- O2' — THE NETTING IDENTITY (the assembly). -/
theorem adjust_mass (wps : List (List Bool × Nat))
    (entries : List (List Bool × Nat)) (demote : List (List Bool))
    (promote : List (List Bool × Nat))
    (hdemote_disjoint : demote.eraseDups.length = demote.length)
    (hpromote_fresh : ∀ q ∈ promote, ¬ demote.contains q.1) :
    dualMass (adjust wps entries demote promote) =
      dualMass wps + dualMass entries
        - (demote.foldl (fun acc q => acc + demotedW wps q) 0)
        + (promote.foldl (fun acc pr => acc + pr.2) 0) := by
  -- THE NAMED REMAINDER: the map-part's bookkeeping (each demoted point's
  -- delta via adjustOne_delta; the Sigma-over-membership arithmetic with the
  -- disjoint classes). Reduced by the proven lemmas (dualMass_append,
  -- foldl_mass_gen, adjustOne_delta) to the membership induction.
  sorry

end Dual
