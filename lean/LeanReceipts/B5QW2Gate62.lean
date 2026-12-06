import LeanReceipts.Block5qBase

/-!
# B5QW2Gate62 — THE w = 2 PROJECTION KERNEL (the transfer's first exercise, gate half)

The window-lift transfer's first exercise, decided ON PAPER FIRST (the same
route that decided the w = 3 probe on paper before it ran): a brute force over
the FULL syntactic domain of support-<=2 gates at n = 6 (all 266 `(wires, tt)`
entries, every 2^|ws| truth table) shows ZERO gates that fire at `pt6_2` while
staying silent at `pt6_1`, `pt6_3`, `p6`. The collision table: `pt6_2` shares
its `(b0,b1)` row with `pt6_3`, its `(b0,b2)` row with `p6`, its `(b1,b2)` row
with `pt6_1`, and with only one relevant wire it shares the bit with `pt6_1`
or `pt6_3` directly — exactly why the w = 3 falsifier could fire (a 3-wire
head separates all six projections; impossible at w = 2).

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

/-- **THE KILL (the collision step):** if some OFF point `b` agrees with
`pt6_2` on every wire of `g`, then the gate cannot fire at `pt6_2` while
silent at `b` — the row consulted is the same (`midEvalR_congr`), so one row
would read both `true` and `false`. -/
theorem gate62_kill (g : MidRich) (b : List Bool)
    (hag : ∀ i ∈ g.wires, pt6_2.getD i false = b.getD i false)
    (hsil : midEvalR g b = false)
    (hfire : midEvalR g pt6_2 = true) : False := by
  have hcongr := midEvalR_congr g pt6_2 b hag
  rw [hcongr] at hfire
  exact Bool.noConfusion (hfire.trans hsil.symm)

/-- **THE w = 2 PROJECTION KERNEL (PROVEN, axiom-free):** no rich middle gate
with at most two wires (all wires < 6) fires at `pt6_2` while staying silent
at `pt6_1`, `pt6_3`, `p6`. The case analysis walks the wire-list shapes
(0 / 1 / 2 wires; >= 3 contradicts the support bound); in every shape the
`first` chain finds a colliding OFF point whose bit agrees with `pt6_2` on
the whole wire set (the paper-verified collision table), and `gate62_kill`
closes. -/
theorem gate62_off (g : MidRich)
    (hlen : g.wires.length ≤ 2)
    (hwid : ∀ i ∈ g.wires, i < 6)
    (hfire : midEvalR g pt6_2 = true)
    (ho1 : midEvalR g pt6_1 = false)
    (ho3 : midEvalR g pt6_3 = false)
    (hop : midEvalR g p6 = false) : False := by
  obtain ⟨ws, tt, hlt, hnd⟩ := g
  cases ws with
  | nil =>
    -- zero wires: every point reads row 0 — pt6_1 collides
    refine gate62_kill ⟨[], tt, hlt, hnd⟩ pt6_1 ?_ ho1 hfire
    intro i hi
    exact absurd hi List.not_mem_nil
  | cons w ws' =>
    cases ws' with
    | nil =>
      -- one wire: the row is the wire's bit; interval_cases walks w < 6
      have hw : w < 6 :=
        hwid w (by rw [show (MidRich.mk [w] tt hlt hnd).wires = [w] from rfl]
          exact List.mem_cons_self ..)
      interval_cases w
      all_goals
        first
          | exact gate62_kill ⟨[w], tt, hlt, hnd⟩ pt6_3
              (fun i hi => by
                rw [show (MidRich.mk [w] tt hlt hnd).wires = [w] from rfl] at hi
                rcases List.mem_singleton.mp hi with rfl
                rfl)
              ho3 hfire
          | exact gate62_kill ⟨[w], tt, hlt, hnd⟩ pt6_1
              (fun i hi => by
                rw [show (MidRich.mk [w] tt hlt hnd).wires = [w] from rfl] at hi
                rcases List.mem_singleton.mp hi with rfl
                rfl)
              ho1 hfire
    | cons w2 ws2 =>
      cases ws2 with
      | nil =>
        -- two wires: the row is 2·b_{w1} + b_{w2} (MSB-first over the list)
        have hw1 : w1?? 0 < 6 := hwid w1?? 0 (by
          rw [show (MidRich.mk ws tt hlt hnd).wires = ws from rfl]
          exact List.mem_cons_self ..)
        all_goals skip
      | cons w3 ws3 =>
        -- three or more wires: contradicts the support bound
        have hbig : 3 ≤ (MidRich.mk ws tt hlt hnd).wires.length := by
          simp only [MidRich.wires, List.length_cons]
          cases ws3 with
          | nil => omega
          | cons w4 ws4 => omega
        omega

end B5Q
