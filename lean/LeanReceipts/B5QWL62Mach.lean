import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

/-!
# B5QWL62Mach — THE WINDOW-LIFT TRANSFER'S FIRST EXERCISE, MACHINERY

The gate half of the window lift at the (6,2) window, made UNCONDITIONAL for
arbitrary fragment gates: every support-<=2 width-6 rich gate is functionally
equal (on ALL width-6 inputs) to some census member — the banked
`census6_fun_complete` carried from the instrument's syntactic domain to the
unbounded gate quantifier via (a) the syntactic-domain membership helpers for
symbolic truth tables and (b) the two-wire order-swap (`patIdx_swap2`): a gate
with descending wires reads the same rows through the swapped table.

HONEST SCOPE: the gate half only. The rest half of the transfer (the OR-pair
coverage) is staged in B5QWL62RestCov at the SIX signature points; the full
64-input OR-pair coverage (the ~2·10^10-step decide) is NOT staged — nothing
banked consumes it (named, not glossed). NO P VS NP CLAIM.
-/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The syntactic-domain membership at zero wires (any length-1 table). -/
theorem syntDom6_mem0 (b : List Bool) (hb : b.length = 1) : ([], b) ∈ syntDom6 := by
  cases b with
  | nil => simp only [List.length_nil] at hb; omega
  | cons b0 bs =>
    cases bs with
    | nil => cases b0 <;> first | decide | simp [syntDom6]
    | cons b1 bs2 => simp only [List.length_cons] at hb; omega

/-- The syntactic-domain membership at one wire (w < 6, any length-2 table). -/
theorem syntDom6_mem1 (w : Nat) (hw : w < 6) (b : List Bool) (hb : b.length = 2) :
    ([w], b) ∈ syntDom6 := by
  interval_cases w
  all_goals
    cases b with
    | nil => simp only [List.length_nil] at hb; omega
    | cons b0 bs =>
      cases bs with
      | nil => simp only [List.length_cons, List.length_nil] at hb; omega
      | cons b1 bs2 =>
        cases bs2 with
        | nil => cases b0 <;> cases b1 <;> first | decide | simp [syntDom6]
        | cons b2 bs3 => simp only [List.length_cons] at hb; omega

/-- The syntactic-domain membership at two ASCENDING wires (w1 < w2 < 6, any
length-4 table — the symbolic table cases are discharged by `decide` against
the literal domain). -/
theorem syntDom6_mem2 (w1 w2 : Nat) (h12 : w1 < w2) (h26 : w2 < 6)
    (b : List Bool) (hb : b.length = 4) : ([w1, w2], b) ∈ syntDom6 := by
  interval_cases w2 <;> interval_cases w1 <;> first
    | omega
    | cases b with
      | nil => simp only [List.length_nil] at hb; omega
      | cons b0 bs =>
        cases bs with
        | nil => simp only [List.length_cons, List.length_nil] at hb; omega
        | cons b1 bs2 =>
          cases bs2 with
          | nil => simp only [List.length_cons, List.length_nil] at hb; omega
          | cons b2 bs3 =>
            cases bs3 with
            | nil => simp only [List.length_cons, List.length_nil] at hb; omega
            | cons b3 bs4 =>
              cases bs4 with
              | nil =>
                cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
                  first | decide | simp [syntDom6]
              | cons b4 bs5 => simp only [List.length_cons] at hb; omega

/-- The two-wire truth-table swap: the row a gate with wires `[w1, w2]`
consults at input `a` is the same row the swapped gate (wires `[w2, w1]`,
table `swapTT4 tt`) consults — the MSB-first row convention's order-invariance
(4 rfl-level cases, no decides). -/
def swapTT4 (tt : List Bool) : List Bool :=
  [tt.getD 0 false, tt.getD 2 false, tt.getD 1 false, tt.getD 3 false]

theorem patIdx_swap2 (w1 w2 : Nat) (tt : List Bool) (a : List Bool) :
    tt.getD (patIdx [w1, w2] a) false = (swapTT4 tt).getD (patIdx [w2, w1] a) false := by
  simp only [patIdx, swapTT4]
  cases hb1 : a.getD w1 false <;> cases hb2 : a.getD w2 false <;> simp [hb1, hb2]

theorem rawEval_swap2 (w1 w2 : Nat) (tt : List Bool) (a : List Bool) :
    rawEval [w1, w2] tt a = rawEval [w2, w1] (swapTT4 tt) a := by
  exact patIdx_swap2 w1 w2 tt a

/-- The witness builder: a syntactic-domain entry → its census index (the
domain-entry gate's function IS some census member's, on all width-6 inputs). -/
theorem censRep6 (ws : List Nat) (tt : List Bool) (hdom : (ws, tt) ∈ syntDom6) :
    ∃ h, h < censusClass6.length ∧
      ∀ a : List Bool, a.length = 6 → rawEval ws tt a = midEvalR (atG censusClass6 h) a := by
  obtain ⟨h, hhmem, hfun⟩ := census6_fun_complete ws tt hdom
  obtain ⟨idx, hidx, hget⟩ := mem_getD (d := G0) hhmem
  refine ⟨idx, hidx, ?_⟩
  have hget' : atG censusClass6 idx = h := by rw [atG]; exact hget
  intro a halen
  rw [hget']
  exact hfun a halen

/-- The one-wire witness (the interval_cases isolated inside the helper). -/
theorem censRep6_one (w : Nat) (hw : w < 6) (b : List Bool) (hb : b.length = 2) :
    ∃ h, h < censusClass6.length ∧
      ∀ a : List Bool, a.length = 6 → rawEval [w] b a = midEvalR (atG censusClass6 h) a :=
  censRep6 [w] b (syntDom6_mem1 w hw b hb)

/-- The two-ascending-wires witness (the interval_cases isolated inside). -/
theorem censRep6_two (w1 w2 : Nat) (h12 : w1 < w2) (hw2 : w2 < 6) (b : List Bool)
    (hb : b.length = 4) :
    ∃ h, h < censusClass6.length ∧
      ∀ a : List Bool, a.length = 6 → rawEval [w1, w2] b a = midEvalR (atG censusClass6 h) a :=
  censRep6 [w1, w2] b (syntDom6_mem2 w1 w2 h12 hw2 b hb)

/-- **THE GATE HALF OF THE WINDOW LIFT, UNCONDITIONAL (PROVEN):** every rich
middle gate with at most two wires (all wires < 6) is functionally equal to
some census member ON ALL WIDTH-6 INPUTS — `census6_fun_complete` carried from
the instrument's syntactic domain to the unbounded gate quantifier (the
membership helpers discharge the domain side-condition; `rawEval_swap2`
discharges the wire-order side-condition). This is the kernel-checked half the
`WindowLift` doc names; the fragment quantifier's GATE side is closed here. -/
theorem gateSig6_complete (g : MidRich)
    (hsupp : g.wires.length ≤ 2)
    (hwid : ∀ i ∈ g.wires, i < 6) :
    ∃ h, h < censusClass6.length ∧
      ∀ a : List Bool, a.length = 6 → midEvalR g a = midEvalR (atG censusClass6 h) a := by
  obtain ⟨ws, tt, htab, hnd⟩ := g
  cases ws with
  | nil =>
    -- zero wires: tt.length = 1
    rw [show (2 : Nat) ^ ([] : List Nat).length = 1 from rfl] at htab
    -- htab : tt.length = 1
    cases tt with
    | nil => simp only [List.length_nil] at htab; omega
    | cons b0 tt1 =>
      cases tt1 with
      | nil =>
        obtain ⟨h, hhl, hfun⟩ :=
          censRep6 [] [b0] (by cases b0 <;> first | decide | simp [syntDom6])
        refine ⟨h, hhl, ?_⟩
        intro a halen
        rw [show midEvalR (MidRich.mk ([] : List Nat) [b0] htab hnd) a
          = rawEval [] [b0] a from rfl]
        exact hfun a halen
      | cons b1 tt2 => simp only [List.length_cons] at htab; omega
  | cons w ws' =>
    cases ws' with
    | nil =>
      -- one wire: tt.length = 2
      rw [show (2 : Nat) ^ ([w] : List Nat).length = 2 from rfl] at htab
      have hw6 : w < 6 :=
        hwid w (by
          rw [show (MidRich.mk [w] tt htab hnd).wires = [w] from rfl]
          exact List.mem_cons_self)
      cases tt with
      | nil => simp only [List.length_nil] at htab; omega
      | cons b0 tt1 =>
        cases tt1 with
        | nil => simp only [List.length_cons, List.length_nil] at htab; omega
        | cons b1 tt2 =>
          cases tt2 with
          | nil =>
            obtain ⟨h, hhl, hfun⟩ := censRep6_one w hw6 [b0, b1] rfl
            refine ⟨h, hhl, ?_⟩
            intro a halen
            rw [show midEvalR (MidRich.mk [w] [b0, b1] htab hnd) a
              = rawEval [w] [b0, b1] a from rfl]
            exact hfun a halen
          | cons b2 tt3 => simp only [List.length_cons] at htab; omega
    | cons w2 ws2 =>
      cases ws2 with
      | nil =>
        -- two wires: tt.length = 4
        rw [show (2 : Nat) ^ ([w, w2] : List Nat).length = 4 from rfl] at htab
        have hw6 : w < 6 :=
          hwid w (by
            rw [show (MidRich.mk [w, w2] tt htab hnd).wires = [w, w2] from rfl]
            exact List.mem_cons_self)
        have hw62 : w2 < 6 :=
          hwid w2 (by
            rw [show (MidRich.mk [w, w2] tt htab hnd).wires = [w, w2] from rfl]
            exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hne : w ≠ w2 := by
          intro he
          rw [he] at hnd
          exact (List.nodup_cons.mp hnd).1 (List.mem_singleton.mpr rfl)
        cases tt with
        | nil => simp only [List.length_nil] at htab; omega
        | cons b0 tt1 =>
          cases tt1 with
          | nil => simp only [List.length_cons, List.length_nil] at htab; omega
          | cons b1 tt2 =>
            cases tt2 with
            | nil => simp only [List.length_cons, List.length_nil] at htab; omega
            | cons b2 tt3 =>
              cases tt3 with
              | nil => simp only [List.length_cons, List.length_nil] at htab; omega
              | cons b3 tt4 =>
                cases tt4 with
                | nil =>
                  first
                    | exact absurd rfl hne
                    | rcases Nat.lt_or_ge w w2 with hlt12 | hge
                      · -- ascending: the domain entry is already sorted
                        obtain ⟨h, hhl, hfun⟩ :=
                          censRep6_two w w2 hlt12 hw62 [b0, b1, b2, b3] rfl
                        refine ⟨h, hhl, ?_⟩
                        intro a halen
                        rw [show midEvalR (MidRich.mk [w, w2] [b0, b1, b2, b3] htab hnd) a
                          = rawEval [w, w2] [b0, b1, b2, b3] a from rfl]
                        exact hfun a halen
                      · -- descending: the swap carries the gate to the sorted entry
                        have hswap : w2 < w := by omega
                        obtain ⟨h, hhl, hfun⟩ :=
                          censRep6_two w2 w hswap hw6
                            (swapTT4 [b0, b1, b2, b3]) rfl
                        refine ⟨h, hhl, ?_⟩
                        intro a halen
                        rw [show midEvalR (MidRich.mk [w, w2] [b0, b1, b2, b3] htab hnd) a
                          = rawEval [w, w2] [b0, b1, b2, b3] a from rfl,
                          rawEval_swap2 w w2 [b0, b1, b2, b3] a]
                        exact hfun a halen
                | cons b4 tt5 => simp only [List.length_cons] at htab; omega
      | cons w3 ws3 =>
        -- three or more wires: contradicts the support bound
        have hbig : 3 ≤ (w :: w2 :: w3 :: ws3).length := by
          simp only [List.length_cons]; omega
        rw [show (MidRich.mk (w :: w2 :: w3 :: ws3) tt htab hnd).wires
          = (w :: w2 :: w3 :: ws3) from rfl] at hsupp
        simp only [List.length_cons] at hsupp
        omega

end B5Q