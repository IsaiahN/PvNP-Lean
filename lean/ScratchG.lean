import LeanReceipts.Block2
import Mathlib.Tactic

open Dual

namespace Dual

/-- The adjustOne/adjustOneNat body-identity (the same construction). -/
theorem adjustOne_eq_adjustOneNat (demote : List (List Bool))
    (promote : List (List Bool × Nat)) (x : List Bool × Nat) :
    adjustOne demote promote x = adjustOneNat demote promote x := rfl

theorem adjustOne_point (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (x : List Bool × Nat) : (adjustOne demote promote x).1 = x.1 := by
  unfold adjustOne
  split
  · rfl
  · cases h : promote.lookup x.1 with
    | none => rfl
    | some dp => rfl

/-- The demoted mass landing on cube `t`: the summed weights of the
support entries `t` covers whose point is demoted (the budget argument's
per-cube demotion bookkeeping). -/
def demotedLoadOn (demote : List (List Bool)) (t : List Lit)
    (wps : List (List Bool × Nat)) : Nat :=
  wps.foldl (fun acc x => acc + (if termSat t x.1 && demote.contains x.1 then x.2 else 0)) 0

/-- The promoted mass landing on cube `t`: the summed promotion amounts of
the support entries `t` covers (the budget argument's per-cube promotion
bookkeeping). -/
def promotedLoadOn (promote : List (List Bool × Nat)) (t : List Lit)
    (wps : List (List Bool × Nat)) : Nat :=
  wps.foldl (fun acc x =>
    acc + (if termSat t x.1 then promotedPartAt promote x else 0)) 0

/-- The fold's cons-step for `loadW`. -/
theorem loadW_cons (t : List Lit) (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    loadW t (x :: tl) = (if termSat t x.1 then x.2 else 0) + loadW t tl := by
  unfold loadW
  rw [List.foldl_cons,
    foldl_gen (fun pr => (if termSat t pr.1 then pr.2 else 0)) tl
      (0 + (if termSat t x.1 then x.2 else 0))]
  simp

/-- The fold's cons-step over a mapped list. -/
theorem loadW_map_cons (t : List Lit) (f : List Bool × Nat → List Bool × Nat)
    (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    loadW t ((x :: tl).map f) = (if termSat t (f x).1 then (f x).2 else 0) + loadW t (tl.map f) := by
  simp only [List.map_cons]
  exact loadW_cons t (f x) (tl.map f)

/-- The fold's cons-step for `demotedLoadOn`. -/
theorem demotedLoadOn_cons (demote : List (List Bool)) (t : List Lit)
    (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    demotedLoadOn demote t (x :: tl)
      = (if termSat t x.1 && demote.contains x.1 then x.2 else 0)
        + demotedLoadOn demote t tl := by
  unfold demotedLoadOn
  rw [List.foldl_cons,
    foldl_gen (fun pr => (if termSat t pr.1 && demote.contains pr.1 then pr.2 else 0)) tl
      (0 + (if termSat t x.1 && demote.contains x.1 then x.2 else 0))]
  simp

/-- The fold's cons-step for `promotedLoadOn`. -/
theorem promotedLoadOn_cons (promote : List (List Bool × Nat)) (t : List Lit)
    (x : List Bool × Nat) (tl : List (List Bool × Nat)) :
    promotedLoadOn promote t (x :: tl)
      = (if termSat t x.1 then promotedPartAt promote x else 0)
        + promotedLoadOn promote t tl := by
  unfold promotedLoadOn
  rw [List.foldl_cons,
    foldl_gen (fun pr => (if termSat t pr.1 then promotedPartAt promote pr else 0)) tl
      (0 + (if termSat t x.1 then promotedPartAt promote x else 0))]
  simp

/-- **THE PER-CUBE LOAD-CHANGE IDENTITY** (the budget argument's sub-lemma (a)):
under the demote/promote disjointness, the adjusted units-free load plus the
demoted mass landing on `t` equals the old load plus the promoted mass landing
on `t` — the exact per-cube bookkeeping (each covered entry's weight drop is
the demotion, each rise is the promotion). -/
theorem loadW_adjust_parts (t : List Lit) (wps : List (List Bool × Nat))
    (demote : List (List Bool)) (promote : List (List Bool × Nat))
    (hdisj : ∀ x ∈ wps, ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp)) :
    loadW t (adjust wps [] demote promote) + demotedLoadOn demote t wps
      = loadW t wps + promotedLoadOn promote t wps := by
  have hmap : adjust wps [] demote promote = wps.map (adjustOne demote promote) := by
    unfold adjust; simp
  rw [hmap]
  induction wps with
  | nil => rfl
  | cons x tl ih =>
    have ih' : loadW t (tl.map (adjustOne demote promote)) + demotedLoadOn demote t tl
        = loadW t tl + promotedLoadOn promote t tl :=
      ih (fun y hy => hdisj y (by simp [hy])) (by unfold adjust; simp)
    have hval : ¬ (demote.contains x.1 = true ∧ ∃ dp, promote.lookup x.1 = some dp) :=
      hdisj x (by simp)
    have hpt := adjustOne_point demote promote x
    have hid := adjustOneNat_id demote promote x hval
    have hstep : (if termSat t (adjustOne demote promote x).1 then (adjustOne demote promote x).2 else 0)
        + (if termSat t x.1 && demote.contains x.1 then x.2 else 0)
        = (if termSat t x.1 then x.2 else 0)
          + (if termSat t x.1 then promotedPartAt promote x else 0) := by
      cases hs : termSat t x.1 with
      | false =>
        rw [hpt, hs]
        simp
      | true =>
        rw [hpt, hs]
        simp only [Bool.true_and]
        have hid' : (adjustOne demote promote x).2 + demotedPartAt demote x
            = x.2 + promotedPartAt promote x := by
          rw [adjustOne_eq_adjustOneNat]; exact hid
        show (adjustOne demote promote x).2 + demotedPartAt demote x
          = x.2 + promotedPartAt promote x
        exact hid'
    rw [loadW_map_cons t (adjustOne demote promote) x tl,
        demotedLoadOn_cons demote t x tl,
        loadW_cons t x tl,
        promotedLoadOn_cons promote t x tl]
    omega

end Dual
