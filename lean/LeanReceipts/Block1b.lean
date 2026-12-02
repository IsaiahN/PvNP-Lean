import LeanReceipts.Block0

/-!
# B1b — THE ADJUSTMENT RULE'S SUBSTRATE, part 1 (run 342)
## the collision structure + the monotonicity invariant (O3') + the netting identity (O2')

The dual-diff census (run 341) revealed the re-solve's mechanism: the support
is MONOTONE (depart = 0 in all 49 observed steps), the integral mechanism
enters-at-1 plus a symmetric (0↔1) exchange netting +1, the fractional
mechanism demotes units to halves. This file formalizes the rule's substrate
on the B0 machinery:

- the COLLISION relation (two points sharing an admissible cube — the demote
  trigger's structure);
- the ADJUSTMENT operation (the enter/demote/promote construction as explicit
  list transformations);
- O3' (the monotonicity invariant): the construction retains every old point
  as a member — the support never departs;
- O2' (the netting identity): the construction's mass = the old mass + the
  entries' gain − the demotions' loss + the promotions' gain.

The EXCHANGE-SET's existence (O1') is the open half — the counting-selection
machinery's target (the Lupanov form). **No P vs NP claim.**
-/

set_option maxHeartbeats 100000000

namespace Dual

/-- THE COLLISION RELATION (B1b's structure): the cube t witnesses the
collision of q and p — both covered, and the cube is admissible (the
constraint-bearing case: such a cube's load must stay under the cap). -/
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
total. The per-element structure: each demoted point contributes 0 (loss =
its old weight, `demotedW`), each promoted point gains `dp`, the untouched
carry over. The per-element delta:

`adjustDelta wps demote promote x` = the signed change at `x`. -/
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

theorem adjustOne_delta (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (x : List Bool × Nat) :
    (adjustOne demote promote x).snd + (adjustDelta demote promote x) = x.snd := by
  unfold adjustOne adjustDelta
  by_cases hd : demote.contains x.1
  · simp only [hd, if_true]
    omega
  · simp only [hd]
    simp
    cases hlookup : promote.lookup x.1 with
    | none => simp
    | some dp => simp; omega

theorem adjust_mass (wps : List (List Bool × Nat))
    (entries : List (List Bool × Nat)) (demote : List (List Bool))
    (promote : List (List Bool × Nat))
    (hdemote_disjoint : demote.eraseDups.length = demote.length)
    (hpromote_fresh : ∀ q ∈ promote, ¬ demote.contains q.1) :
    dualMass (adjust wps entries demote promote) =
      dualMass wps + dualMass entries
        - (demote.foldl (fun acc q => acc + demotedW wps q) 0)
        + (promote.foldl (fun acc pr => acc + pr.2) 0) := by
  sorry  -- THE NAMED REMAINDER: the per-element delta structure above reduces
         -- this to the demote/promote bookkeeping (the Σ-over-membership
         -- arithmetic); the induction is this session's continuation

end Dual
