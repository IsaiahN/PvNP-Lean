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
      | nil => cases b0 <;> first | decide | simp [syntDom6]
      | cons b1 bs2 => simp only [List.length_cons] at hb; omega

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
        | nil => simp only [List.length_cons] at hb; omega
        | cons b1 bs2 =>
          cases bs2 with
          | nil => simp only [List.length_cons] at hb; omega
          | cons b2 bs3 =>
            cases bs3 with
            | nil =>
              cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
                first | decide | simp [syntDom6]
            | cons b4 bs4 => simp only [List.length_cons] at hb; omega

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
  have hwires : (MidRich.mk ws tt htab hnd).wires = ws := rfl
  have htt : (MidRich.mk ws tt htab hnd).tt = tt := rfl
  rw [hwires, htt] at htab
  -- the witness builder: a syntactic-domain entry → its census index
  have hbuild : ∀ (ws : List Nat) (tt : List Bool), (ws, tt) ∈ syntDom6 →
      ∃ h, h < censusClass6.length ∧
        ∀ a : List Bool, a.length = 6 → rawEval ws tt a = midEvalR (atG censusClass6 h) a := by
    intro ws tt hdom
    obtain ⟨h, hhmem, hfun⟩ := census6_fun_complete ws tt hdom
    obtain ⟨idx, hidx, hget⟩ := mem_getD (d := G0) hhmem
    refine ⟨idx, hidx, ?_⟩
    have hget' : atG censusClass6 idx = h := by rw [atG]; exact hget
    intro a halen
    rw [hget']
    exact hfun a halen
  cases ws with
  | nil =>
    cases tt with
    | nil =>
      rw [show tt.length = 0 from rfl,
        show (2 : Nat) ^ ([] : List Nat).length = 1 from rfl] at htab
      omega
    | cons b0 tt1 =>
      cases tt1 with
      | nil =>
        obtain ⟨h, hhl, hfun⟩ :=
          hbuild [] [b0] (by cases b0 <;> first | decide | simp [syntDom6])
        refine ⟨h, hhl, ?_⟩
        intro a halen
        rw [show midEvalR (MidRich.mk ws tt htab hnd) a = rawEval ws tt a from rfl]
        exact hfun a halen
      | cons b1 tt2 =>
        rw [show tt.length = 2 from rfl,
          show (2 : Nat) ^ ([] : List Nat).length = 1 from rfl] at htab
        omega
  | cons w ws' =>
    cases ws' with
    | nil =>
      have hw : w < 6 :=
        hwid w (by rw [show (MidRich.mk [w] tt htab hnd).wires = [w] from rfl]
          exact List.mem_cons_self ..)
      interval_cases w
      all_goals
        cases tt with
        | nil =>
          rw [show tt.length = 0 from rfl,
            show (2 : Nat) ^ ([w] : List Nat).length = 2 from rfl] at htab
          omega
        | cons b0 tt1 =>
          cases tt1 with
          | nil =>
            rw [show tt.length = 1 from rfl,
              show (2 : Nat) ^ ([w] : List Nat).length = 2 from rfl] at htab
            omega
          | cons b1 tt2 =>
            cases tt2 with
            | nil =>
              obtain ⟨h, hhl, hfun⟩ :=
                hbuild [w] [b0, b1] (syntDom6_mem1 w hw [b0, b1] rfl)
              refine ⟨h, hhl, ?_⟩
              intro a halen
              rw [show midEvalR (MidRich.mk ws tt htab hnd) a = rawEval ws tt a from rfl]
              exact hfun a halen
            | cons b2 tt3 =>
              rw [show tt.length = 3 from rfl,
                show (2 : Nat) ^ ([w] : List Nat).length = 2 from rfl] at htab
              omega
    | cons w2 ws2 =>
      cases ws2 with
      | nil =>
        have hw : w < 6 :=
          hwid w (by rw [show (MidRich.mk [w, w2] tt htab hnd).wires = [w, w2] from rfl]
            exact List.mem_cons_self ..)
        have hw2 : w2 < 6 :=
          hwid w2 (by
            rw [show (MidRich.mk [w, w2] tt htab hnd).wires = [w, w2] from rfl]
            exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [show (MidRich.mk [w, w2] tt htab hnd).wires = [w, w2] from rfl] at hnd
        have hne : w ≠ w2 := by
          intro he
          rw [he] at hnd
          exact (List.nodup_cons.mp hnd).1 (List.mem_singleton.mpr rfl)
        interval_cases w <;> interval_cases w2
        all_goals
          cases tt with
          | nil =>
            rw [show tt.length = 0 from rfl,
              show (2 : Nat) ^ ([w, w2] : List Nat).length = 4 from rfl] at htab
            omega
          | cons b0 tt1 =>
            cases tt1 with
            | nil =>
              rw [show tt.length = 1 from rfl,
                show (2 : Nat) ^ ([w, w2] : List Nat).length = 4 from rfl] at htab
              omega
            | cons b1 tt2 =>
              cases tt2 with
              | nil =>
                rw [show tt.length = 2 from rfl,
                  show (2 : Nat) ^ ([w, w2] : List Nat).length = 4 from rfl] at htab
                omega
              | cons b2 tt3 =>
                cases tt3 with
                | nil =>
                  rw [show tt.length = 3 from rfl,
                    show (2 : Nat) ^ ([w, w2] : List Nat).length = 4 from rfl] at htab
                  omega
                | cons b3 tt4 =>
                  cases tt4 with
                  | nil =>
                    first
                      | exact absurd rfl hne
                      | rcases Nat.lt_or_ge w w2 with hlt12 | hge
                        · -- ascending: the domain entry is already sorted
                          obtain ⟨h, hhl, hfun⟩ :=
                            hbuild [w, w2] [b0, b1, b2, b3]
                              (syntDom6_mem2 w w2 hlt12 hw2 [b0, b1, b2, b3] rfl)
                          refine ⟨h, hhl, ?_⟩
                          intro a halen
                          rw [show midEvalR (MidRich.mk ws tt htab hnd) a
                            = rawEval ws tt a from rfl]
                          exact hfun a halen
                        · -- descending: the swap carries the gate to the sorted entry
                          have hswap : w2 < w := by omega
                          obtain ⟨h, hhl, hfun⟩ :=
                            hbuild [w2, w] (swapTT4 [b0, b1, b2, b3])
                              (by
                                unfold swapTT4
                                exact syntDom6_mem2 w2 w hswap hw [b0, b2, b1, b3] rfl)
                          refine ⟨h, hhl, ?_⟩
                          intro a halen
                          rw [show midEvalR (MidRich.mk ws tt htab hnd) a
                            = rawEval ws tt a from rfl,
                            rawEval_swap2 w w2 tt a]
                          exact hfun a halen
                  | cons b4 tt5 =>
                    rw [show tt.length = 5 from rfl,
                      show (2 : Nat) ^ ([w, w2] : List Nat).length = 4 from rfl] at htab
                    omega
      | cons w3 ws3 =>
        -- three or more wires: contradicts the support bound
        rw [show (MidRich.mk ws tt htab hnd).wires = ws from rfl] at hlen
        simp only [List.length_cons] at hlen
        have hp : 1 ≤ (w3 :: ws3).length := by
          cases ws3 with
          | nil => simp only [List.length_cons, List.length_nil]; omega
          | cons w4 ws4 => simp only [List.length_cons]; omega
        omega

end B5Q
