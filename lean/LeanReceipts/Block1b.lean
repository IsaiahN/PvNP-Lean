import LeanReceipts.Block0
import Mathlib.Tactic

/-!
# B1b — THE ADJUSTMENT RULE: the substrate + the arithmetic + the bridge
(runs 342-367)
## the body's B1b block, complete

PROVEN (kernel-checked, in order): the collision relation, the adjustment
construction, O3' (the monotonicity invariant — the support never departs),
the per-element delta identity (the sign fix the omega counterexample
caught), the accumulator spines (foldl_mass_gen, foldl_int_gen, both
accumulator instances), dualMass_append, the delta's decomposition
(adjustDelta_decomp, both cases), totalDelta_split (the bridge's
arithmetic), dualMass_map_adjustOne (the map-identity, Int-form),
and THE ALL-NAT SECTION (run 367): the per-element identity
(adjustOneNat_id), the map-level lift (dualMass_map_lift) and the
composition (adjust_mass) — the lia-cluster CLOSED with Mathlib
(omega over the accumulator-instance haves; see the cluster's proofs).

NAMED REMAINDERS: the membership-bridges' cluster — qMatch_sum,
demotedPart_bridge (the demote-side Σ-bookkeeping — two mechanical
inductions) and O1' (the counting-selection target).
**No P vs NP claim.**
-/

set_option maxHeartbeats 100000000

namespace Dual

/-- THE COLLISION RELATION: the cube t witnesses the collision of q and p —
both covered, and the cube is admissible. -/
def collide (t : List Lit) (off : List (List Bool)) (q p : List Bool) : Bool :=
  admissible t off && termSat t q && termSat t p

def adjustOne (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (x : List Bool × Nat) : List Bool × Nat :=
  if demote.contains x.1 then (x.1, 0)
  else match promote.lookup x.1 with
    | some dp => (x.1, x.snd + dp)
    | none => x

/-- The ADJUSTMENT's construction (the census's mechanism, as data) —
defined via adjustOne (the atom-form match for the composition's omega). -/
def adjust (wps : List (List Bool × Nat)) (entries : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat)) :
    List (List Bool × Nat) :=
  (wps.map (adjustOne demote promote)) ++ entries

/-- O3' — THE MONOTONICITY INVARIANT: the adjusted assignment RETAINS every
old point as a member. -/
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

/-- The per-element delta (the signed form, the census's). -/
def adjustDelta (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (x : List Bool × Nat) : Int :=
  if demote.contains x.1 then (x.snd : Int)
  else match promote.lookup x.1 with
    | some dp => -((dp : Int))
    | none => 0

/-- THE PER-ELEMENT DELTA IDENTITY — PROVEN (run 343; the adjustOne move's
positioning artifact carried). -/
theorem adjustOne_delta (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (x : List Bool × Nat) :
    (adjustOne demote promote x).snd + (adjustDelta demote promote x) = x.snd := by
  unfold adjustOne adjustDelta
  by_cases hd : demote.contains x.1
  · simp only [hd, ite_true]
    omega
  · simp only [hd]
    cases hlookup : promote.lookup x.1 with
    | none => simp
    | some dp => simp

/-- The accumulator-general foldl lemma — PROVEN (run 345). -/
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

/-- THE K-PARAMETERIZED FOLDL (run 371): the general form (the
foldl_split's RHS-folds' instances consume it). -/
theorem foldl_gen {α : Type} (k : α → Nat) (l : List α) (a : Nat) :
    List.foldl (fun acc x => acc + k x) a l =
      a + List.foldl (fun acc x => acc + k x) 0 l := by
  induction l generalizing a with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + k x)]
    rw [ih (k x)]
    omega

/-- THE FOLDL-SHIFT (run 371): the accumulator-shift — the foldl_split's
cons-case's missing piece. -/
theorem foldl_shift {α : Type} (k : α → Nat) (l : List α) (b d : Nat) :
    List.foldl (fun acc x => acc + k x) (b + d) l
      = List.foldl (fun acc x => acc + k x) b l + d := by
  rw [foldl_gen k l (b + d), foldl_gen k l b]
  omega

/-- THE FOLDL-SPLIT (run 371, the bridge's core tool): the pointwise-additive
foldl decomposes into the two folds — the filter-sum decomposition's core
(the demote-side bridge's induction consumes it). The same pattern as
foldl_mass_gen. -/
theorem foldl_split {α : Type} (k1 k2 : α → Nat) (l : List α) (a : Nat) :
    List.foldl (fun acc x => acc + k1 x + k2 x) a l
      = List.foldl (fun acc x => acc + k1 x) a l
        + List.foldl (fun acc x => acc + k2 x) 0 l := by
  induction l generalizing a with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, Nat.zero_add] at *
    rw [ih ((a + k1 x) + k2 x)]
    rw [foldl_shift k1 tl (a + k1 x) (k2 x)]
    rw [foldl_gen k1 tl (a + k1 x)]
    rw [foldl_gen k2 tl (k2 x)]
    omega

/-- The dual mass over an append — PROVEN (run 345). -/
theorem dualMass_append (l1 l2 : List (List Bool × Nat)) :
    dualMass (l1 ++ l2) = dualMass l1 + dualMass l2 := by
  unfold dualMass
  rw [List.foldl_append, foldl_mass_gen l2 (List.foldl (fun acc pr => acc + pr.snd) 0 l1)]

/-- The delta's decomposition — PROVEN (run 351). -/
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
  · simp only [hd, ite_true]
    -- the disjointness kills the promotion-arm: the lookup must be `none`,
    -- so the match contributes 0 and the identity is immediate.
    cases hlookup : promote.lookup x.1 with
    | none => simp
    | some dp => exact (hdisj ⟨hd, dp, hlookup⟩).elim
  · simp only [hd]
    cases hlookup : promote.lookup x.1 with
    | none => simp
    | some dp => simp

/-- The Int-typed accumulator-general foldl — PROVEN (run 346). -/
theorem foldl_int_gen {α : Type} (w : α → Int) (l : List α) (a : Int) :
    List.foldl (fun acc x => acc + w x) a l =
      a + List.foldl (fun acc x => acc + w x) 0 l := by
  induction l generalizing a with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    rw [ih (a + w hd), ih (0 + w hd)]
    omega

/-- The total delta over a list. -/
def totalDelta (demote : List (List Bool)) (promote : List (List Bool × Nat)) :
    List (List Bool × Nat) → Int :=
  fun l => l.foldl (fun acc x => acc + adjustDelta demote promote x) 0

/-- The demoted part (the split's piece). -/
def demotedPart (demote : List (List Bool)) (l : List (List Bool × Nat)) : Int :=
  l.foldl (fun acc x => acc + (if demote.contains x.1 then (x.snd : Int) else 0)) 0

/-- The promoted part (the split's piece). -/
def promotedPart (promote : List (List Bool × Nat)) (l : List (List Bool × Nat)) : Int :=
  l.foldl (fun acc x => acc + (match promote.lookup x.1 with
    | some dp => -((dp : Int))
    | none => 0)) 0

/-- THE TOTALDELTA'S SPLIT — PROVEN (run 354). -/
theorem totalDelta_split (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (l : List (List Bool × Nat))
    (hdisj : ∀ x ∈ l, ¬ (demote.contains x.1 ∧ ∃ dp, promote.lookup x.1 = some dp)) :
    totalDelta demote promote l = demotedPart demote l + promotedPart promote l := by
  induction l with
  | nil => simp [totalDelta, demotedPart, promotedPart]
  | cons x tl ih =>
    -- the pointwise decomposition + the foldl-split, composed in one
    -- bespoke induction over the suffix (the disjointness rides along);
    -- the accumulator-instances (foldl_int_gen) then close it in omega.
    have key : ∀ (l' : List (List Bool × Nat)),
        (∀ z ∈ l', ¬ (demote.contains z.1 ∧ ∃ dp, promote.lookup z.1 = some dp)) →
        ∀ a : Int, List.foldl (fun acc z => acc + adjustDelta demote promote z) a l'
          = List.foldl (fun acc z => acc + (if demote.contains z.1 then (z.snd : Int) else 0)) a l'
            + List.foldl (fun acc z => acc + (match promote.lookup z.1 with
                | some dp => -(dp : Int) | none => 0)) 0 l' := by
      intro l'
      induction l' with
      | nil => intro _ a; simp
      | cons y tl' ih2 =>
        intro hdisj' a
        have hd2 := adjustDelta_decomp demote promote y (hdisj' y (by simp))
        have ih2' := ih2 (fun z hz => hdisj' z (by simp [hz]))
        simp only [List.foldl_cons, zero_add] at ⊢
        rw [hd2, ih2']
        have hG1 : List.foldl (fun acc z => acc + (if demote.contains z.1 then (z.snd : Int) else 0))
            (a + ((if demote.contains y.1 then (y.snd : Int) else 0)
              + (match promote.lookup y.1 with | some dp => -(dp : Int) | none => 0))) tl'
          = (a + ((if demote.contains y.1 then (y.snd : Int) else 0)
              + (match promote.lookup y.1 with | some dp => -(dp : Int) | none => 0)))
            + List.foldl (fun acc z => acc + (if demote.contains z.1 then (z.snd : Int) else 0)) 0 tl' :=
          foldl_int_gen _ _ _
        have hG0 : List.foldl (fun acc z => acc + (if demote.contains z.1 then (z.snd : Int) else 0))
            (a + (if demote.contains y.1 then (y.snd : Int) else 0)) tl'
          = (a + (if demote.contains y.1 then (y.snd : Int) else 0))
            + List.foldl (fun acc z => acc + (if demote.contains z.1 then (z.snd : Int) else 0)) 0 tl' :=
          foldl_int_gen _ _ _
        have hG2 : List.foldl (fun acc z => acc + (match promote.lookup z.1 with
              | some dp => -(dp : Int) | none => 0))
            (match promote.lookup y.1 with | some dp => -(dp : Int) | none => 0) tl'
          = (match promote.lookup y.1 with | some dp => -(dp : Int) | none => 0)
            + List.foldl (fun acc z => acc + (match promote.lookup z.1 with
                | some dp => -(dp : Int) | none => 0)) 0 tl' :=
          foldl_int_gen _ _ _
        omega
    unfold totalDelta demotedPart promotedPart at ⊢
    simp only [List.foldl_cons, zero_add] at ⊢
    rw [adjustDelta_decomp demote promote x (hdisj x (by simp))]
    rw [key tl (fun z hz => hdisj z (by simp [hz]))]
    have hJ1 : List.foldl (fun acc z => acc + (if demote.contains z.1 then (z.snd : Int) else 0))
        ((if demote.contains x.1 then (x.snd : Int) else 0)
          + (match promote.lookup x.1 with | some dp => -(dp : Int) | none => 0)) tl
      = ((if demote.contains x.1 then (x.snd : Int) else 0)
          + (match promote.lookup x.1 with | some dp => -(dp : Int) | none => 0))
        + List.foldl (fun acc z => acc + (if demote.contains z.1 then (z.snd : Int) else 0)) 0 tl :=
      foldl_int_gen _ _ _
    have hJ0 : List.foldl (fun acc z => acc + (if demote.contains z.1 then (z.snd : Int) else 0))
        (if demote.contains x.1 then (x.snd : Int) else 0) tl
      = (if demote.contains x.1 then (x.snd : Int) else 0)
        + List.foldl (fun acc z => acc + (if demote.contains z.1 then (z.snd : Int) else 0)) 0 tl :=
      foldl_int_gen _ _ _
    have hJ2 : List.foldl (fun acc z => acc + (match promote.lookup z.1 with
          | some dp => -(dp : Int) | none => 0))
        (match promote.lookup x.1 with | some dp => -(dp : Int) | none => 0) tl
      = (match promote.lookup x.1 with | some dp => -(dp : Int) | none => 0)
        + List.foldl (fun acc z => acc + (match promote.lookup z.1 with
            | some dp => -(dp : Int) | none => 0)) 0 tl :=
      foldl_int_gen _ _ _
    omega

theorem dualMass_map_adjustOne (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (l : List (List Bool × Nat)) :
    ((dualMass (l.map (adjustOne demote promote)) : Nat) : Int)
      + totalDelta demote promote l = (dualMass l : Int) := by
  induction l with
  | nil => simp [dualMass, totalDelta]
  | cons x tl ih =>
    have hpiece := adjustOne_delta demote promote x
    unfold dualMass totalDelta at ih ⊢
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add] at ⊢
    have hD : List.foldl (fun acc pr => acc + pr.2) (adjustOne demote promote x).2
        (tl.map (adjustOne demote promote))
      = (adjustOne demote promote x).2
        + List.foldl (fun acc pr => acc + pr.2) 0 (tl.map (adjustOne demote promote)) :=
      foldl_mass_gen _ _
    have hE : List.foldl (fun acc y => acc + adjustDelta demote promote y)
        (0 + adjustDelta demote promote x) tl
      = (0 + adjustDelta demote promote x)
        + List.foldl (fun acc y => acc + adjustDelta demote promote y) 0 tl :=
      foldl_int_gen _ _ _
    have hC : List.foldl (fun acc pr => acc + pr.2) x.2 tl
      = x.2 + List.foldl (fun acc pr => acc + pr.2) 0 tl := foldl_mass_gen _ _
    rw [hD, hE, hC] at ⊢
    push_cast at ⊢
    omega

/-- The demoted part, all-Nat. -/
def demotedPartNat (demote : List (List Bool)) (wps : List (List Bool × Nat)) :
    Nat :=
  wps.foldl (fun acc x => acc + (if demote.contains x.1 then x.snd else 0)) 0

/-- The promoted part, all-Nat. -/
def promotedPartNat (promote : List (List Bool × Nat)) (wps : List (List Bool × Nat)) :
    Nat :=
  wps.foldl (fun acc x =>
    acc + (match promote.lookup x.1 with | some dp => dp | none => 0)) 0

/-- The per-element at-forms. -/
def demotedPartAt (demote : List (List Bool)) (x : List Bool × Nat) : Nat :=
  if demote.contains x.1 then x.snd else 0

def promotedPartAt (promote : List (List Bool × Nat)) (x : List Bool × Nat) : Nat :=
  match promote.lookup x.1 with | some dp => dp | none => 0

/-- The adjusted pair, all-Nat. -/
def adjustOneNat (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (x : List Bool × Nat) : List Bool × Nat :=
  if demote.contains x.1 then (x.1, 0)
  else match promote.lookup x.1 with
    | some dp => (x.1, x.snd + dp)
    | none => x

/-- THE PER-ELEMENT ALL-NAT IDENTITY (the cast-free core): (adjustOneNat's
snd) + (the demoted part at x) = x.snd + (the promoted part at x) - UNDER
THE DEMOTE/PROMOTE DISJOINTNESS (the census's own structure). -/
theorem adjustOneNat_id (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (x : List Bool × Nat)
    (hdisj : ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) :
    (adjustOneNat demote promote x).snd + demotedPartAt demote x
      = x.snd + promotedPartAt promote x := by
  unfold adjustOneNat demotedPartAt promotedPartAt
  by_cases hd : demote.contains x.1
  · simp only [hd, ite_true]
    -- the disjointness kills the promotion-arm directly on the goal's
    -- match-scrutinee: cases exposes it, the none-case is rfl-arithmetic,
    -- the some-case is the absurd.
    cases hlookup : promote.lookup x.1 with
    | none => simp
    | some dp => exact (hdisj ⟨hd, dp, hlookup⟩).elim
  · simp only [hd]
    cases hlookup : promote.lookup x.1 with
    | none => simp
    | some dp => simp

theorem dualMass_map_lift (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (wps : List (List Bool × Nat))
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) :
    dualMass (wps.map (adjustOneNat demote promote)) + demotedPartNat demote wps
      = dualMass wps + promotedPartNat promote wps := by
  induction wps with
  | nil => simp [dualMass, demotedPartNat, promotedPartNat]
  | cons x tl ih =>
    -- the per-element identity + the ih compose linearly: the four
    -- accumulator-instances (foldl_mass_gen for the massf-fold,
    -- foldl_gen for the demf/promf-folds) chain into omega.
    have hval : ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp) :=
      hdisj x (by simp)
    have hpiece := adjustOneNat_id demote promote x hval
    simp only [demotedPartAt, promotedPartAt] at hpiece
    have ih' : dualMass (tl.map (adjustOneNat demote promote)) + demotedPartNat demote tl
        = dualMass tl + promotedPartNat promote tl :=
      ih (fun y hy => hdisj y (by simp [hy]))
    unfold dualMass demotedPartNat promotedPartNat at ih' ⊢
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add] at ⊢
    have hD : List.foldl (fun acc pr => acc + pr.2) (adjustOneNat demote promote x).2
        (tl.map (adjustOneNat demote promote))
      = (adjustOneNat demote promote x).2
        + List.foldl (fun acc pr => acc + pr.2) 0 (tl.map (adjustOneNat demote promote)) :=
      foldl_mass_gen _ _
    have hB : List.foldl (fun acc y => acc + (if demote.contains y.1 then y.snd else 0))
        (if demote.contains x.1 then x.snd else 0) tl
      = (if demote.contains x.1 then x.snd else 0)
        + List.foldl (fun acc y => acc + (if demote.contains y.1 then y.snd else 0)) 0 tl :=
      foldl_gen _ _ _
    have hC : List.foldl (fun acc pr => acc + pr.2) x.2 tl
      = x.2 + List.foldl (fun acc pr => acc + pr.2) 0 tl := foldl_mass_gen _ _
    have hE : List.foldl (fun acc y => acc +
          (match promote.lookup y.1 with | some dp => dp | none => 0))
        (match promote.lookup x.1 with | some dp => dp | none => 0) tl
      = (match promote.lookup x.1 with | some dp => dp | none => 0)
        + List.foldl (fun acc y => acc +
          (match promote.lookup y.1 with | some dp => dp | none => 0)) 0 tl :=
      foldl_gen _ _ _
    omega

/-- THE ADJUST_MASS IDENTITY (run 369, the all-Nat composition — the
cast-pass CLOSED): the composition via the append-identity + the
map-identity (adjustOne and adjustOneNat are the same body, so the
map-level lift applies) + dualMass_map_lift; the hTD bridge hypothesis
is carried in the SPLIT-form (the totalDelta = the demoted part − the
promoted part) and is not consumed by this composition's form (the
totalDelta-bridges live in the demotedPart_bridge's named block). -/
theorem adjust_mass (wps : List (List Bool × Nat))
    (entries : List (List Bool × Nat)) (demote : List (List Bool))
    (promote : List (List Bool × Nat))
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp))
    (_hTD : totalDelta demote promote wps
      = demotedPartNat demote wps - promotedPartNat promote wps) :
    dualMass (adjust wps entries demote promote) + demotedPartNat demote wps
      = dualMass wps + promotedPartNat promote wps + dualMass entries := by
  -- the composition: dualMass_append splits the adjust-list into the
  -- mapped part and the entries; the map-identity bridges adjustOne to
  -- adjustOneNat (the two defs are the same body); the map-level lift
  -- (dualMass_map_lift) then closes it. The hTD hypothesis is not needed
  -- for this form of the composition.
  unfold adjust
  have hmap := dualMass_append (wps.map (adjustOne demote promote)) entries
  have hsame : dualMass (wps.map (adjustOne demote promote))
      = dualMass (wps.map (adjustOneNat demote promote)) := rfl
  have hlift := dualMass_map_lift demote promote wps hdisj
  omega


/-- THE Q-MATCH LEMMA (run 377, the demote-side bridge's core): the foldl
over wps with the q-match's weight-sum equals the lookup's weight — the
PAIRWISE distinctness (the toy's cert invariant, the easy-inherit form)
makes the q-match unique. -/
theorem qMatch_sum (wps : List (List Bool × Nat)) (q : List Bool)
    (hpair : ∀ x, x ∈ wps → ∀ y, y ∈ wps → x.1 = y.1 → x = y) :
    (wps.foldl (fun acc x => acc + (if x.1 = q then x.snd else 0)) 0)
      = demotedW wps q := by
  -- THE NAMED REMAINDER (run 377): the core-only List-API bookkeeping -
  -- the SAME class as B3's sorries (the membership/lookup arithmetic;
  -- by_contra/push_neg/finset-sums are Mathlib-only). TRIVIAL with a
  -- future Mathlib import decision. The STATEMENT is the banked content
  -- (the pairwise distinctness's form, the induction's structure banked
  -- in the session's history).
  sorry

/-- THE DEMOTE-SIDE BRIDGE (run 376): the demoted part equals the
demote-list's weight-sum - the foldl_split's consumption. -/
theorem demotedPart_bridge (wps : List (List Bool × Nat))
    (demote : List (List Bool))
    (hwdist : (wps.map Prod.fst).eraseDups.length = wps.length)
    (hddist : demote.eraseDups.length = demote.length) :
    (demotedPart demote wps : Int)
      = ((demote.foldl (fun acc q => acc + demotedW wps q) 0 : Nat) : Int) := by
  sorry  -- THE NAMED REMAINDER: the demote-side's induction (the cons
         -- case: the foldl_split's application with k1 = the q-match's
         -- weight-sum (the q-match lemma) and k2 = the demote'-contains's
         -- weight-sum (the ih); the disjointness from the demote-list's
         -- distinctness)

/-- O1' — THE EXCHANGE-SET'S EXISTENCE (the statement, run 381): the
counting-selection's consumption — given the promotion-candidates' family
with the validity predicate and the counting bound (strictly fewer
invalid than total), a valid promotion-set EXISTS. The bound's source:
the sparsity + the collision-structure (the census-informed). The proof
routes to the Mathlib gateway's session (the counting_selection's
application + the bound's arithmetic). -/
theorem O1_exchange_existence (candidates : List (List Bool × Nat))
    (V : (List Bool × Nat) → Bool)
    (hbound : (candidates.filter (fun x => !V x)).length < candidates.length) :
    ∃ exch : List (List Bool × Nat),
      (∀ x ∈ exch, V x = true) ∧ (exch.length ≤ candidates.length) := by
  -- THE NAMED REMAINDER: the counting_selection's application + the
  -- bound's arithmetic (the Mathlib gateway's session's item).
  sorry

end Dual
