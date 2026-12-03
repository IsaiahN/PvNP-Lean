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

/-- The total delta over a list (the Σ in O2''s bookkeeping). -/
def totalDelta (demote : List (List Bool)) (promote : List (List Bool × Nat)) :
    List (List Bool × Nat) → Int :=
  fun l => l.foldl (fun acc x => acc + adjustDelta demote promote x) 0

/-- THE DELTA'S DECOMPOSITION (run 351, the totalDelta-bridge's first piece):
under the demote/promote DISJOINTNESS (a point is never both), the delta
splits additively into the demoted-part (+x.snd) and the promoted-part
(-dp). THE DISJOINTNESS IS THE CENSUS'S OWN STRUCTURE (the rule never
demotes AND promotes the same point). -/
theorem adjustDelta_decomp (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (x : List Bool × Nat)
    (hdisj : ¬ (demote.contains x.1 ∧ ∃ dp, promote.lookup x.1 = some dp)) :
    adjustDelta demote promote x
      = (if demote.contains x.1 then (x.snd : Int) else 0)
        + (match promote.lookup x.1 with
            | some dp => -((dp : Int))
            | none => 0) := by
  unfold adjustDelta
  by_cases hd : demote.contains x.1
  · simp only [hd, if_true]
    -- the demoted case: the disjointness kills the promotion
    have hprom : promote.lookup x.1 = none := by
      cases hlookup : promote.lookup x.1 with
      | none => rfl
      | some dp =>
        exact absurd ⟨hd, ⟨dp, hlookup⟩⟩ hdisj
    rw [hprom]
    simp
  · simp only [hd, if_false]
    cases hlookup : promote.lookup x.1 with
    | none => simp [hlookup]
    | some dp => simp [hlookup]
/-- The Int-typed accumulator-general foldl (the totalDelta's arithmetic) -
PROVEN (run 346): both accumulator instances' ih rewrites. -/
theorem foldl_int_gen {α : Type} (w : α → Int) (l : List α) (a : Int) :
    List.foldl (fun acc x => acc + w x) a l =
      a + List.foldl (fun acc x => acc + w x) 0 l := by
  induction l generalizing a with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (a + w hd), ih (0 + w hd)]
    omega

theorem dualMass_map_adjustOne (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (l : List (List Bool × Nat)) :
    ((dualMass (l.map (adjustOne demote promote))) : Int)
      + totalDelta demote promote l = (dualMass l : Int) := by
  induction l with
  | nil => simp [dualMass, totalDelta]
  | cons x tl ih =>
    simp only [dualMass, List.map_cons, List.foldl_append, List.foldl_cons,
      totalDelta, Nat.zero_add, Int.zero_add] at *
    have hc := foldl_mass_gen tl x.snd
    have hd2 := foldl_mass_gen (tl.map (adjustOne demote promote))
      (adjustOne demote promote x).snd
    have he := foldl_int_gen (fun x => adjustDelta demote promote x) tl
      (adjustDelta demote promote x)
    -- THE EXPLICIT BRIDGES (the linear chain, hand-verified):
    have k1 : (((adjustOne demote promote x).snd : Nat) : Int)
        + (adjustDelta demote promote x : Int) = (x.snd : Int) :=
      by exact_mod_cast adjustOne_delta demote promote x
    have k2 : (((List.foldl (fun acc pr => acc + pr.snd)
          (adjustOne demote promote x).snd
          (List.map (adjustOne demote promote) tl)) : Nat) : Int)
        = (((adjustOne demote promote x).snd : Nat) : Int)
          + (((List.foldl (fun acc pr => acc + pr.snd) 0
          (List.map (adjustOne demote promote) tl)) : Nat) : Int) :=
      by exact_mod_cast hd2
    have k3 : ((List.foldl (fun acc x => acc + adjustDelta demote promote x)
          (adjustDelta demote promote x) tl) : Int)
        = (adjustDelta demote promote x : Int)
          + ((List.foldl (fun acc x => acc + adjustDelta demote promote x) 0 tl) : Int) :=
      by exact_mod_cast he
    have k4 : (((List.foldl (fun acc pr => acc + pr.snd) 0
          (List.map (adjustOne demote promote) tl)) : Nat) : Int)
        + ((List.foldl (fun acc x => acc + adjustDelta demote promote x) 0 tl) : Int)
        = (((dualMass tl) : Nat) : Int) := by
      exact_mod_cast ih
    omega

/-- THE TOTALDELTA'S SPLIT (run 352, the bridge's second piece): under the
per-element disjointness, the total delta over the list splits additively
into the demoted-part's fold and the promoted-part's fold. -/
def demotedPart (demote : List (List Bool)) (l : List (List Bool × Nat)) : Int :=
  l.foldl (fun acc x => acc + (if demote.contains x.1 then (x.snd : Int) else 0)) 0

def promotedPart (promote : List (List Bool × Nat)) (l : List (List Bool × Nat)) : Int :=
  l.foldl (fun acc x => acc + (match promote.lookup x.1 with
    | some dp => -((dp : Int))
    | none => 0)) 0

theorem totalDelta_split (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (l : List (List Bool × Nat))
    (hdisj : ∀ x ∈ l, ¬ (demote.contains x.1 ∧ ∃ dp, promote.lookup x.1 = some dp)) :
    totalDelta demote promote l = demotedPart demote l + promotedPart promote l := by
  induction l with
  | nil => simp [totalDelta, demotedPart, promotedPart]
  | cons x tl ih =>
    have h1 : totalDelta demote promote (x :: tl)
        = adjustDelta demote promote x + totalDelta demote promote tl := by
      simp only [totalDelta, List.foldl_cons, Int.zero_add]
      exact foldl_int_gen (fun x => adjustDelta demote promote x) tl
        (adjustDelta demote promote x)
    have h2 : demotedPart demote (x :: tl)
        = (if demote.contains x.1 then (x.snd : Int) else 0) + demotedPart demote tl := by
      simp only [demotedPart, List.foldl_cons, Int.zero_add]
      exact foldl_int_gen (fun x => (if demote.contains x.1 then (x.snd : Int) else 0)) tl
        ((if demote.contains x.1 then (x.snd : Int) else 0))
    have h3 : promotedPart promote (x :: tl)
        = (match promote.lookup x.1 with
            | some dp => -((dp : Int))
            | none => 0) + promotedPart promote tl := by
      simp only [promotedPart, List.foldl_cons, Int.zero_add]
      exact foldl_int_gen (fun x => (match promote.lookup x.1 with
        | some dp => -((dp : Int))
        | none => 0)) tl
        ((match promote.lookup x.1 with
        | some dp => -((dp : Int))
        | none => 0))
    rw [h1, h2, h3]
    rw [adjustDelta_decomp demote promote x (hdisj x (by simp))]
    rw [ih (fun y hy => hdisj y (List.mem_cons_of_mem _ hy))]
    omega


/-- THE ADJUST_MASS IDENTITY (run 350, the ADDITIVE form - no Nat-sub
truncation): the adjusted mass plus the demote-list's sum equals the old
mass plus the entries plus the promote-list's sum. THE HONEST
DECOMPOSITION: the PROVEN half is dualMass_append + dualMass_map_adjustOne
(kernel-checked); the hypothesis hTD IS the Sigma-bookkeeping block
(totalDelta wps + the promote-sum = the demote-sum, under the distinctness
+ promote-in-wps hypotheses) - the named remainder. THE COMPOSITION: the
map-identity + hTD = the goal, in two lines. -/
theorem adjust_mass (wps : List (List Bool × Nat))
    (entries : List (List Bool × Nat)) (demote : List (List Bool))
    (promote : List (List Bool × Nat))
    (hTD : (totalDelta demote promote wps : Int)
      + ((promote.foldl (fun acc pr => acc + pr.2) 0 : Nat) : Int)
      = ((demote.foldl (fun acc q => acc + demotedW wps q) 0 : Nat) : Int)) :
    ((dualMass (adjust wps entries demote promote) : Nat) : Int)
      + ((demote.foldl (fun acc q => acc + demotedW wps q) 0 : Nat) : Int)
      = ((dualMass wps : Nat) : Int) + ((dualMass entries : Nat) : Int)
        + ((promote.foldl (fun acc pr => acc + pr.2) 0 : Nat) : Int) := by
  show (((dualMass ((wps.map (adjustOne demote promote)) ++ entries) : Nat) : Int)
      + ((demote.foldl (fun acc q => acc + demotedW wps q) 0 : Nat) : Int)
      = ((dualMass wps : Nat) : Int) + ((dualMass entries : Nat) : Int)
        + ((promote.foldl (fun acc pr => acc + pr.2) 0 : Nat) : Int))
  rw [dualMass_append]
  have hmap : ((dualMass (wps.map (adjustOne demote promote)) : Nat) : Int)
      + (totalDelta demote promote wps : Int) = (dualMass wps : Int) :=
    by exact_mod_cast dualMass_map_adjustOne demote promote wps
  omega


/-- THE TOTALDELTA-BRIDGE (run 363): the totalDelta-to-lists identity - the
hTD bridge's own statement, assembled from the PROVEN pieces
(adjustDelta_decomp + totalDelta_split) via the membership bookkeeping.
THE HYPOTHESES (the toy's cert invariants, all honest): the wps points'
.1-distinctness; the demote-list's distinctness; the demote/promote
disjointness per element; the promote-points within wps. THE NAMED
REMAINDERS: the demote-side bridge (the filter-sum decomposition's
induction) and the promote-side bridge (symmetric) - the identity's
skeleton is stated; the two bridges are the mechanical inductions. -/
theorem totalDelta_bridge (wps : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (hwdist : (wps.map Prod.fst).eraseDups.length = wps.length)
    (hddist : demote.eraseDups.length = demote.length)
    (hdisj : ∀ x, x ∈ wps →
      ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (hpin : ∀ pr, pr ∈ promote → pr.1 ∈ (wps.map Prod.fst)) :
    (totalDelta demote promote wps : Int)
      + ((promote.foldl (fun acc pr => acc + pr.2) 0 : Nat) : Int)
      = ((demote.foldl (fun acc q => acc + demotedW wps q) 0 : Nat) : Int) := by
  -- THE NAMED REMAINDERS (run 363): the two membership bridges -
  -- (the demote-side) demotedPart demote wps = the demote-list's sum:
  --   the induction over demote with the filter-sum decomposition
  --   (the q-match's sum + the demote'-membership's sum); the
  --   wps-distinctness makes the q-match unique (= the lookup's weight).
  -- (the promote-side) symmetric via promotedPart.
  -- totalDelta_split then assembles: totalDelta = demotedPart + promotedPart.
  sorry

end Dual
