import LeanReceipts.Block5qBase

/-!
# B5QW2Gate62 — THE w = 2 PROJECTION KERNEL (the transfer's first exercise, gate half)

The window-lift transfer's first exercise, decided ON PAPER FIRST (the same
route that decided the w = 3 probe on paper before it ran): a brute force over
the FULL syntactic domain of support-<=2 gates at n = 6 (all 266 `(wires, tt)`
entries, every 2^|ws| truth table) shows ZERO gates that fire at `pt6_2` while
staying silent at `pt6_1`, `pt6_3`, `p6`. The collision table (BIT level, the
level `midEvalR_congr` consumes): `pt6_2` = [true, false, false, ...] agrees
with `pt6_3` = [true, false, true, ...] on wires {0,1} and {0,3..5}, with
`p6` = [true, true, false, ...] on wires {0,2}, and with `pt6_1` (all-false
prefix) on every wire set not containing 0 — so every <=2-wire gate firing at
`pt6_2` fires at some OFF point too. Exactly why the w = 3 falsifier could
fire: a 3-wire head separates all six projections; impossible at w = 2.

Honest scope: NO WindowLift consumed, NO census class, NO product datum. The
transfer to the unbounded fragment quantifier stays precisely named elsewhere;
this file is the kernel-checked per-gate projection lemma the w = 2 datum
consumes. NO P VS NP CLAIM — the width-boundary map only.
-/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The pair-circuit's silence splits into per-gate silence (Bool cases, no
`iff`-lemma-name risk; axiom-free). -/
theorem pairSilent (g : MidRich) (rest : Ac0Rich) (a : List Bool)
    (h : (midEvalR g a || evalRich rest a) = false) :
    midEvalR g a = false ∧ evalRich rest a = false := by
  cases hx : midEvalR g a with
  | false =>
    cases hy : evalRich rest a with
    | false => exact ⟨rfl, rfl⟩
    | true => rw [hx, hy] at h; exact Bool.noConfusion h
  | true => rw [hx] at h; simp at h

/-- The pair-circuit's firing splits into a per-gate disjunction. -/
theorem pairFires (g : MidRich) (rest : Ac0Rich) (a : List Bool)
    (h : (midEvalR g a || evalRich rest a) = true) :
    midEvalR g a = true ∨ evalRich rest a = true := by
  cases hx : midEvalR g a with
  | true => exact Or.inl rfl
  | false =>
    cases hy : evalRich rest a with
    | true => exact Or.inr rfl
    | false => rw [hx, hy] at h; exact Bool.noConfusion h

/-- The any-false extraction in the value form (v4.36's `any_eq_false` gives
the negation-of-true form; this converts, axiom-free). -/
theorem anyFalse_val {α : Type} (f : α → Bool) (l : List α)
    (h : l.any f = false) (x : α) (hx : x ∈ l) : f x = false := by
  cases hb : f x with
  | false => exact rfl
  | true => exact absurd (show f x = true from rfl) (List.any_eq_false.mp h x hx)

/-- **THE KILL (the collision step):** if some OFF point `b` agrees with
`pt6_2` on every wire of `g`, then the gate cannot fire at `pt6_2` while
silent at `b` — the row consulted is the same (`midEvalR_congr`), so one row
would read both `true` and `false`. -/
theorem gate62_kill (g : MidRich) (b : List Bool)
    (hag : ∀ i ∈ g.wires, pt6_2.getD i false = b.getD i false)
    (hsil : midEvalR g b = false)
    (hfire : midEvalR g pt6_2 = true) : False := by
  have hcongr := midEvalR_congr g pt6_2 b hag
  rw [hcongr, hsil] at hfire
  exact Bool.noConfusion hfire

/-! #### the bit-level collision table (the paper-verified collider choice) -/

/-- The one-wire collider: `pt6_3` for wire 0 (both bits true there), else
`pt6_1` (both false). -/
def coll61 (w : Nat) : List Bool := if w = 0 then pt6_3 else pt6_1

theorem coll61_eq (w : Nat) (hw : w < 6) :
    coll61 w = pt6_1 ∨ coll61 w = pt6_3 := by
  interval_cases w <;> decide

theorem coll61_agree (w : Nat) (hw : w < 6) :
    pt6_2.getD w false = (coll61 w).getD w false := by
  interval_cases w <;> decide

/-- The two-wire collider (BIT-level, order-independent — it depends only on
the wire SET): {0,2} → `p6`; {0, anything else} → `pt6_3`; everything without
wire 0 → `pt6_1`. The duplicate-wire diagonals are covered too (the congruence
reads the wire values, and the agreement holds at the single distinct wire). -/
def coll62 (w1 w2 : Nat) : List Bool :=
  if w1 = 0 then (if w2 = 2 then p6 else pt6_3)
  else if w1 = 1 then (if w2 = 0 then pt6_3 else pt6_1)
  else if w1 = 2 then (if w2 = 0 then p6 else pt6_1)
  else (if w2 = 0 then pt6_3 else pt6_1)

theorem coll62_eq (w1 w2 : Nat) (hw1 : w1 < 6) (hw2 : w2 < 6) :
    coll62 w1 w2 = pt6_1 ∨ coll62 w1 w2 = pt6_3 ∨ coll62 w1 w2 = p6 := by
  interval_cases w1 <;> interval_cases w2 <;> decide

theorem coll62_agree (w1 w2 : Nat) (hw1 : w1 < 6) (hw2 : w2 < 6) :
    pt6_2.getD w1 false = (coll62 w1 w2).getD w1 false ∧
    pt6_2.getD w2 false = (coll62 w1 w2).getD w2 false := by
  interval_cases w1 <;> interval_cases w2 <;> decide

/-! #### the kill lemmas -/

/-- The one-wire kill: the row is the wire's bit, and every wire value < 6
collides with an OFF point's bit at `pt6_2`. -/
theorem gate62_kill1 (g : MidRich) (w : Nat) (hw : g.wires = [w]) (hw6 : w < 6)
    (hfire : midEvalR g pt6_2 = true)
    (hs3 : midEvalR g pt6_3 = false) (hs1 : midEvalR g pt6_1 = false) : False := by
  have ha := coll61_agree w hw6
  rcases coll61_eq w hw6 with hpt1 | hpt3
  · rw [hpt1] at ha
    exact gate62_kill g pt6_1 (fun i hi => by
      rw [hw] at hi
      rcases List.mem_singleton.mp hi with rfl
      exact ha) hs1 hfire
  · rw [hpt3] at ha
    exact gate62_kill g pt6_3 (fun i hi => by
      rw [hw] at hi
      rcases List.mem_singleton.mp hi with rfl
      exact ha) hs3 hfire

/-- The two-wire kill: the row is 2·b_{w1} + b_{w2} (MSB-first over the list
order); the bit-level collider (wire-SET determined) agrees with `pt6_2` on
both wires, so the congruence kills — for every one of the 36 value pairs,
duplicates included. -/
theorem gate62_kill2 (g : MidRich) (w1 w2 : Nat) (hw : g.wires = [w1, w2])
    (hw1 : w1 < 6) (hw2 : w2 < 6)
    (hfire : midEvalR g pt6_2 = true)
    (hs3 : midEvalR g pt6_3 = false) (hs1 : midEvalR g pt6_1 = false)
    (hsp : midEvalR g p6 = false) : False := by
  have ha := coll62_agree w1 w2 hw1 hw2
  rcases coll62_eq w1 w2 hw1 hw2 with hpt1 | hpt3 | hp6c
  · rw [hpt1] at ha
    exact gate62_kill g pt6_1 (fun i hi => by
      rw [hw] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ha.1
      · rcases List.mem_singleton.mp hi with rfl
        exact ha.2) hs1 hfire
  · rw [hpt3] at ha
    exact gate62_kill g pt6_3 (fun i hi => by
      rw [hw] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ha.1
      · rcases List.mem_singleton.mp hi with rfl
        exact ha.2) hs3 hfire
  · rw [hp6c] at ha
    exact gate62_kill g p6 (fun i hi => by
      rw [hw] at hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ha.1
      · rcases List.mem_singleton.mp hi with rfl
        exact ha.2) hsp hfire

/-- **THE w = 2 PROJECTION KERNEL (PROVEN, axiom-free):** no rich middle gate
with at most two wires (all wires < 6) fires at `pt6_2` while staying silent
at `pt6_1`, `pt6_3`, `p6`. The case analysis walks the wire-list shapes
(0 / 1 / 2 wires; >= 3 contradicts the support bound) and dispatches to the
kill lemmas. -/
theorem gate62_off (g : MidRich)
    (hlen : g.wires.length ≤ 2)
    (hwid : ∀ i ∈ g.wires, i < 6)
    (hfire : midEvalR g pt6_2 = true)
    (ho1 : midEvalR g pt6_1 = false)
    (ho3 : midEvalR g pt6_3 = false)
    (hop : midEvalR g p6 = false) : False := by
  obtain ⟨ws, tt, htab, hnd⟩ := g
  cases ws with
  | nil =>
    -- zero wires: every point reads row 0 — pt6_1 collides
    refine gate62_kill ⟨[], tt, htab, hnd⟩ pt6_1 ?_ ho1 hfire
    intro i hi
    exact absurd hi List.not_mem_nil
  | cons w ws' =>
    cases ws' with
    | nil =>
      have hw : (MidRich.mk [w] tt htab hnd).wires = [w] := rfl
      exact gate62_kill1 (MidRich.mk [w] tt htab hnd) w hw
        (hwid w (by rw [hw]; exact List.mem_cons_self))
        hfire ho3 ho1
    | cons w2 ws2 =>
      cases ws2 with
      | nil =>
        have hw : (MidRich.mk [w, w2] tt htab hnd).wires = [w, w2] := rfl
        exact gate62_kill2 (MidRich.mk [w, w2] tt htab hnd) w w2 hw
          (hwid w (by rw [hw]; exact List.mem_cons_self))
          (hwid w2 (by rw [hw]; exact List.mem_cons_of_mem _ List.mem_cons_self))
          hfire ho3 ho1 hop
      | cons w3 ws3 =>
        -- three or more wires: contradicts the support bound
        have hbig : 3 ≤ (w :: w2 :: w3 :: ws3).length := by
          simp only [List.length_cons]; omega
        rw [show (MidRich.mk (w :: w2 :: w3 :: ws3) tt htab hnd).wires
          = (w :: w2 :: w3 :: ws3) from rfl] at hlen
        simp only [List.length_cons] at hlen
        omega

end B5Q
