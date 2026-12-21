import SlotIIAtom

/-!
# TM2-grade finite table checker (shadow, design only)

Closes the two missing lemmas named in `papers/loop_fintable_01.md`
(D6) for the TM2 grade, over the same table representation as
`lean/FiniteTableCheckerShadow.lean` (a finite table is data,
`T : List Cost`; that file is not a lake library, so nothing is
imported from it and only the representation is replayed here):

* (M1) `tmTable T`: a uniform-in-`T` construction of a
  `Turing.BoolOracleFinTM2` machine deciding membership of the
  unary-encoded input cost `(a, b)`, with the run characterization
  `tmTable_run`: from `initList (1^a 0 1^b)` the machine reaches
  `haltList [0]` iff `(a, b) ∈ T` (and `[1]` otherwise), in exactly
  `a + b + 2` steps.
* (M2) `tmTable_halt_unique`: halt uniqueness for `tmTable T`,
  obtained from the generic `tm2Run_halt_unique` (SlotIIAtom S32)
  applied through the step-irreducibility lemma
  `tmTable_step_none_of_halted`.
* Bridge: `tm2ConstructivePoly_of_table`: any `SlotData` whose
  `Qb` agrees with membership in `T` at EVERY cost is
  `TM2ConstructivePoly` (SlotIIAtom S31 shape), at the explicit
  polynomial `p = X + 1` in the unary input length
  `a + b + 1` (steps `a + b + 2`).

What is uniform, exactly: the definition `tmTable` is one
construction by the table bound (below), uniform in the proof
and in the code; the resulting machine is finite PER FIXED TABLE.
No single finite-label machine works for all tables at once,
because the table must be available somewhere, and here it is
stored in the finite state type: the state is
`(Fin (B+2) × Fin (B+2) × Fin 2 × Fin 2)` where
`B = tabBound T` is the largest coordinate occurring in `T`.
The first two components are the counts of `1`s seen before and
after the separator, CAPPED at the sentinel `B + 1`; the third
records whether the separator has been seen; the fourth is the
end-of-input flag. The verdict at end of input tests whether the
two capped counts (when not saturated) form an entry of `T`.
This is the eq/le counter-stack idea of SlotIIAtom S23/S24
(count `a`, consume separator, count/decrement against `b`)
specialised to a finite table: instead of decrementing a counter
stack per entry, both counts are held capped in the finite state,
which suffices because undoing a count beyond `B` is never needed
(no entry has a coordinate above `B`).

Cost honesty: steps are `a + b + 2`, i.e. one step per input
symbol plus the final peek/push/halt step, INDEPENDENT of the
table size and of `B`; the table size is paid in the cardinality
of the state type (`(B+2)^2 * 4` states), which is finite for
each fixed `T` but grows with the table. The polynomial bound in
the S31 predicate is therefore `p = X + 1` in the unary input
length, with no table-dependent coefficient; this is stronger in
time, and weaker in machine description size, than a
table-dependent bound would suggest. Both facts are stated, not
hidden.

Scope limits: the characterization is proved for well-formed
unary inputs `1^a 0 1^b` (the S31 encoding). Behaviour on
malformed inputs (missing or repeated separator) is unspecified
by these theorems. The reject-table variant is not constructed
here; only the accept-table membership machine is claimed.

No filler instance is claimed (the exhibits below are
concrete-property checkers like zeroPair), no P=NP or P≠NP
claim, no circuit lower bound. Axiom audit: `#print axioms` per
theorem at the end; no `native_decide` is used.
-/

namespace Tm2TableShadow

open SlotIIAtom

/-! ## Table bound (representation replayed from
`FiniteTableCheckerShadow`: a table is `List Cost`) -/

/-- Largest coordinate occurring in a table; caps the counting
state of `tmTable`. -/
def tabBound : List Cost → Nat
  | [] => 0
  | c :: T => max (max c.1 c.2) (tabBound T)

theorem mem_entry_le_tabBound {c : Cost} {T : List Cost} (hc : c ∈ T) :
    c.1 ≤ tabBound T ∧ c.2 ≤ tabBound T := by
  induction T with
  | nil => simp at hc
  | cons d T ih =>
    rw [List.mem_cons] at hc
    unfold tabBound
    rcases hc with rfl | hc
    · constructor
      · exact le_trans (le_max_left _ _) (le_max_left _ _)
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · obtain ⟨h1, h2⟩ := ih hc
      exact ⟨le_trans h1 (le_max_right _ _), le_trans h2 (le_max_right _ _)⟩

/-! ## The state type and capped counting -/

/-- Per-table finite state: capped `a`-count, capped `b`-count,
separator-seen flag, end-of-input flag. -/
abbrev TabState (T : List Cost) :=
  Fin (tabBound T + 2) × Fin (tabBound T + 2) × Fin 2 × Fin 2

/-- The capped count of `n`: `min n (B+1)`, so the value `B+1`
is the saturation sentinel ("more than any entry coordinate"). -/
def tabCap (T : List Cost) (n : Nat) : Fin (tabBound T + 2) :=
  ⟨min n (tabBound T + 1), by
    have h := Nat.min_le_right n (tabBound T + 1)
    omega⟩

theorem tabCap_val (T : List Cost) (n : Nat) :
    (tabCap T n).val = min n (tabBound T + 1) := rfl

/-- One capped increment: `min (v+1) (B+1)`. -/
def tabInc {B : Nat} (v : Fin (B + 2)) : Fin (B + 2) :=
  ⟨min (v.val + 1) (B + 1), by
    have h := Nat.min_le_right (v.val + 1) (B + 1)
    omega⟩

theorem tabInc_tabCap (T : List Cost) (n : Nat) :
    tabInc (tabCap T n) = tabCap T (n + 1) := by
  apply Fin.ext
  simp only [tabInc, tabCap]
  omega

/-- Initial state of `tmTable T`: both counts zero, no separator,
not done. -/
def tabInitial (T : List Cost) : TabState T :=
  (tabCap T 0, tabCap T 0, 0, 0)

/-- Peeked-state update: end of input sets the done flag; the
separator sets the separator flag; a `1` increments the `a`-count
before the separator and the `b`-count after it (both capped). -/
def tabUpdate (T : List Cost) : TabState T → Option (Fin 2) → TabState T
  | s, none => (s.1, s.2.1, s.2.2.1, 1)
  | s, some x =>
    if x = 0 then (s.1, s.2.1, 1, 0)
    else if s.2.2.1 = 0 then (tabInc s.1, s.2.1, 0, 0)
    else (s.1, tabInc s.2.1, 1, 0)

/-- Verdict on capped counts: `0` (accept) iff neither count is
saturated past `B` and the counted pair is an entry of `T`. -/
def tabVerdict (T : List Cost) (x y : Fin (tabBound T + 2)) : Fin 2 :=
  if x.val ≤ tabBound T ∧ y.val ≤ tabBound T ∧ (x.val, y.val) ∈ T
  then 0 else 1

theorem tabVerdict_tabCap_eq_zero_iff (T : List Cost) (a b : Nat) :
    tabVerdict T (tabCap T a) (tabCap T b) = 0 ↔ (a, b) ∈ T := by
  unfold tabVerdict
  rw [tabCap_val, tabCap_val]
  constructor
  · intro h
    split_ifs at h with hcond
    · obtain ⟨ha, hb, hmem⟩ := hcond
      have haB : a ≤ tabBound T := by
        by_contra hgt
        have hgt2 : tabBound T < a := by omega
        have hmin : min a (tabBound T + 1) = tabBound T + 1 :=
          min_eq_right (by omega)
        omega
      have hbB : b ≤ tabBound T := by
        by_contra hgt
        have hgt2 : tabBound T < b := by omega
        have hmin : min b (tabBound T + 1) = tabBound T + 1 :=
          min_eq_right (by omega)
        omega
      rw [min_eq_left (by omega : a ≤ tabBound T + 1),
        min_eq_left (by omega : b ≤ tabBound T + 1)] at hmem
      exact hmem
    · simp at h
  · intro hmem
    obtain ⟨ha, hb⟩ := mem_entry_le_tabBound hmem
    have hcond : min a (tabBound T + 1) ≤ tabBound T
        ∧ min b (tabBound T + 1) ≤ tabBound T
        ∧ (min a (tabBound T + 1), min b (tabBound T + 1)) ∈ T := by
      rw [min_eq_left (by omega : a ≤ tabBound T + 1),
        min_eq_left (by omega : b ≤ tabBound T + 1)]
      exact ⟨ha, hb, hmem⟩
    simp [hcond]

theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

theorem tabVerdict_tabCap (T : List Cost) (a b : Nat) :
    tabVerdict T (tabCap T a) (tabCap T b)
      = if (a, b) ∈ T then (0 : Fin 2) else (1 : Fin 2) := by
  by_cases h : (a, b) ∈ T
  · rw [if_pos h]
    exact (tabVerdict_tabCap_eq_zero_iff T a b).mpr h
  · rw [if_neg h]
    have h1 : tabVerdict T (tabCap T a) (tabCap T b) ≠ 0 := by
      intro h0
      exact h ((tabVerdict_tabCap_eq_zero_iff T a b).mp h0)
    rcases fin2_eq_zero_or_one (tabVerdict T (tabCap T a) (tabCap T b)) with h0 | h0
    · exact absurd h0 h1
    · exact h0

/-! ## The uniform machine -/

/-- The single looping statement of `tmTable T`: peek, update the
capped counts, and either pop-and-loop or (at end of input)
push the verdict and halt. -/
def tm2TableStmt (T : List Cost) :
    Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2) (Fin 2) (TabState T) 0 :=
  .peek 0 (tabUpdate T)
    (.branch (fun s => s.2.2.2 = 1)
      (.push 1 (fun s => tabVerdict T s.1 s.2.1)
        (.load (fun _ => tabInitial T) .halt))
      (.pop 0 (fun s _ => (s.1, s.2.1, s.2.2.1, 0)) (.goto (fun _ => 0))))

/-- The uniform finite-table TM2 machine: one construction,
finite (per fixed table) labels `Fin 2`, stacks `Fin 2`, and
state `TabState T`. -/
def tmTable (T : List Cost) : Turing.BoolOracleFinTM2 where
  K := Fin 2
  KDecidableEq := inferInstance
  KFin := inferInstance
  k₀ := 0
  k₁ := 1
  kq := 0
  Γ := fun _ => Fin 2
  Γk₀Fin := inferInstance
  queryAlpha := fin2EquivBool
  Λ := Fin 2
  ΛFin := inferInstance
  main := 0
  σ := TabState T
  σFin := inferInstance
  initialState := tabInitial T
  m := fun _ => tm2TableStmt T

/-- Looping configuration: label 0, state `s`, input on stack 0. -/
def tabCfg (T : List Cost) (inp : List (Fin 2)) (s : TabState T) :
    (tmTable T).Cfg :=
  ⟨some (0 : Fin 2), s, fun k : Fin 2 => if k = 0 then inp else []⟩

/-- Halted configuration with output `out` on stack 1. -/
def tabHaltCfg (T : List Cost) (out : List (Fin 2)) : (tmTable T).Cfg :=
  ⟨none, tabInitial T, fun k : Fin 2 => if k = 0 then [] else out⟩

theorem tmTable_step_one_a (T : List Cost)
    (x y : Fin (tabBound T + 2)) (rest : List (Fin 2)) :
    (tmTable T).step (fun _ => false)
        (tabCfg T (1 :: rest) (x, y, 0, 0))
      = some (tabCfg T rest (tabInc x, y, 0, 0)) := by
  simp [tmTable, tm2TableStmt, tabCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_goto,
    tabUpdate]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem tmTable_step_sep (T : List Cost)
    (x y : Fin (tabBound T + 2)) (rest : List (Fin 2)) :
    (tmTable T).step (fun _ => false)
        (tabCfg T (0 :: rest) (x, y, 0, 0))
      = some (tabCfg T rest (x, y, 1, 0)) := by
  simp [tmTable, tm2TableStmt, tabCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_goto, tabUpdate]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem tmTable_step_one_b (T : List Cost)
    (x y : Fin (tabBound T + 2)) (rest : List (Fin 2)) :
    (tmTable T).step (fun _ => false)
        (tabCfg T (1 :: rest) (x, y, 1, 0))
      = some (tabCfg T rest (x, tabInc y, 1, 0)) := by
  simp [tmTable, tm2TableStmt, tabCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_goto, tabUpdate]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem tmTable_step_none (T : List Cost)
    (x y : Fin (tabBound T + 2)) (p : Fin 2) :
    (tmTable T).step (fun _ => false) (tabCfg T [] (x, y, p, 0))
      = some (tabHaltCfg T [tabVerdict T x y]) := by
  simp [tmTable, tm2TableStmt, tabCfg, tabHaltCfg,
    Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_push,
    Turing.OracleTM2.stepAux_load, Turing.OracleTM2.stepAux_halt,
    tabUpdate]
  have hstk : (Function.update (fun _ : Fin 2 => ([] : List (Fin 2)))
        1 [tabVerdict T x y])
      = (fun k : Fin 2 => if k = 0 then [] else [tabVerdict T x y]) := by
    funext k
    fin_cases k <;> simp [Function.update]
  rw [hstk]

/-! ## Phase inductions (S20/S23/S24 pattern) -/

/-- Phase A: count `a` ones (capped) and consume the separator,
in `a + 1` steps. -/
theorem tmTable_phase_a (T : List Cost) :
    ∀ (a m : Nat) (rest : List (Fin 2)) (y : Fin (tabBound T + 2)),
      tm2Run (tmTable T) (fun _ => false) (a + 1)
          (tabCfg T (List.replicate a (1 : Fin 2) ++ [0] ++ rest)
            (tabCap T m, y, 0, 0))
        = some (tabCfg T rest (tabCap T (m + a), y, 1, 0)) := by
  intro a
  induction a with
  | zero =>
    intro m rest y
    show (tmTable T).step (fun _ => false)
        (tabCfg T ([0] ++ rest) (tabCap T m, y, 0, 0)) = _
    rw [show ([0] ++ rest) = (0 : Fin 2) :: rest from rfl,
      tmTable_step_sep]
    simp
  | succ a iha =>
    intro m rest y
    have hrun : tm2Run (tmTable T) (fun _ => false) (a + 2)
          (tabCfg T (List.replicate (a + 1) (1 : Fin 2) ++ [0] ++ rest)
            (tabCap T m, y, 0, 0))
        = tm2Run (tmTable T) (fun _ => false) (a + 1)
            (tabCfg T (List.replicate a (1 : Fin 2) ++ [0] ++ rest)
              (tabCap T (m + 1), y, 0, 0)) := by
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (a + 1) (1 : Fin 2) ++ [0] ++ rest
            = 1 :: (List.replicate a (1 : Fin 2) ++ [0] ++ rest) from rfl,
        tmTable_step_one_a, tabInc_tabCap]
      rfl
    rw [hrun, iha (m + 1) rest y]
    congr 1
    congr 1
    congr 1
    congr 1
    rw [show m + (a + 1) = m + 1 + a from by omega]

/-- Phase B: count `b` ones (capped) after the separator, then
the final empty peek pushes the verdict and halts, in `b + 1`
steps. -/
theorem tmTable_phase_b (T : List Cost) :
    ∀ (b m : Nat) (x : Fin (tabBound T + 2)),
      tm2Run (tmTable T) (fun _ => false) (b + 1)
          (tabCfg T (List.replicate b (1 : Fin 2)) (x, tabCap T m, 1, 0))
        = some (tabHaltCfg T [tabVerdict T x (tabCap T (m + b))]) := by
  intro b
  induction b with
  | zero =>
    intro m x
    show (tmTable T).step (fun _ => false)
        (tabCfg T [] (x, tabCap T m, 1, 0)) = _
    rw [tmTable_step_none]
    simp
  | succ b ihb =>
    intro m x
    have hrun : tm2Run (tmTable T) (fun _ => false) (b + 2)
          (tabCfg T (List.replicate (b + 1) (1 : Fin 2)) (x, tabCap T m, 1, 0))
        = tm2Run (tmTable T) (fun _ => false) (b + 1)
            (tabCfg T (List.replicate b (1 : Fin 2))
              (x, tabCap T (m + 1), 1, 0)) := by
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (b + 1) (1 : Fin 2)
            = 1 :: List.replicate b (1 : Fin 2) from rfl,
        tmTable_step_one_b, tabInc_tabCap]
      rfl
    rw [hrun, ihb (m + 1) x]
    congr 1
    congr 1
    congr 1
    rw [show m + (b + 1) = m + 1 + b from by omega]

/-! ## (M1) Run characterization -/

/-- (M1) Run characterization: from the initial configuration on
the unary encoding `1^a 0 1^b`, `tmTable T` reaches the halt
configuration pushing `0` iff `(a, b) ∈ T`, else pushing `1`,
in exactly `a + b + 2` steps. -/
theorem tmTable_run (T : List Cost) (a b : Nat) :
    tm2Run (tmTable T) (fun _ => false) (a + b + 2)
        ((tmTable T).initList
          (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2)))
      = some ((tmTable T).haltList
          [if (a, b) ∈ T then (0 : Fin 2) else (1 : Fin 2)]) := by
  have hinit : (tmTable T).initList
        (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
      = tabCfg T (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          (tabCap T 0, tabCap T 0, 0, 0) := by
    simp only [tmTable, Turing.BoolOracleFinTM2.initList_def, tabCfg,
      tabInitial]
    congr 1
    funext k
    fin_cases k <;> simp
  have hhalt : (tmTable T).haltList
        [if (a, b) ∈ T then (0 : Fin 2) else (1 : Fin 2)]
      = tabHaltCfg T [if (a, b) ∈ T then (0 : Fin 2) else (1 : Fin 2)] := by
    simp only [tmTable, Turing.BoolOracleFinTM2.haltList_def, tabHaltCfg,
      tabInitial]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [hinit, hhalt]
  have hA := tmTable_phase_a T a 0 (List.replicate b (1 : Fin 2)) (tabCap T 0)
  have hrun1 : tm2Run (tmTable T) (fun _ => false) (a + b + 2)
        (tabCfg T (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          (tabCap T 0, tabCap T 0, 0, 0))
      = tm2Run (tmTable T) (fun _ => false) (b + 1)
          (tabCfg T (List.replicate b (1 : Fin 2))
            (tabCap T (0 + a), tabCap T 0, 1, 0)) := by
    have hA' : (fun oc => oc.bind ((tmTable T).step (fun _ => false)))^[a + 1]
        (some (tabCfg T
          (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          (tabCap T 0, tabCap T 0, 0, 0)))
      = some (tabCfg T (List.replicate b (1 : Fin 2))
          (tabCap T (0 + a), tabCap T 0, 1, 0)) := by
      simpa [tm2Run] using hA
    simp only [tm2Run]
    rw [show a + b + 2 = (b + 1) + (a + 1) from by omega,
      Function.iterate_add_apply, hA']
  rw [hrun1]
  have hB := tmTable_phase_b T b 0 (tabCap T (0 + a))
  have hfin : tabVerdict T (tabCap T (0 + a)) (tabCap T (0 + b))
      = if (a, b) ∈ T then (0 : Fin 2) else 1 := by
    simp only [Nat.zero_add]
    exact tabVerdict_tabCap T a b
  rw [hB, hfin]

/-! ## (M2) Halt uniqueness -/

/-- Halted configurations are step-irreducible for `tmTable T`
(the S32-style lemma, per table). -/
theorem tmTable_step_none_of_halted (T : List Cost) (cfg : (tmTable T).Cfg)
    (hcfg : cfg.1 = none) :
    (tmTable T).step (fun _ => false) cfg = none := by
  obtain ⟨l, v, S⟩ := cfg
  cases l with
  | none => rfl
  | some l => simp at hcfg

/-- (M2) Halt uniqueness for `tmTable T`: the generic
`tm2Run_halt_unique` (SlotIIAtom S32) applied to the (M1) run.
Any halted configuration reachable from the initial
configuration on `1^a 0 1^b` is reached in exactly `a + b + 2`
steps and equals the (M1) halt configuration. -/
theorem tmTable_halt_unique (T : List Cost) (a b : Nat)
    {t : Nat} {cfg : (tmTable T).Cfg}
    (hrun : tm2Run (tmTable T) (fun _ => false) t
        ((tmTable T).initList
          (List.replicate a (1 : Fin 2) ++ [0]
            ++ List.replicate b (1 : Fin 2)))
      = some cfg)
    (hhalt : cfg.1 = none) :
    t = a + b + 2 ∧ cfg = (tmTable T).haltList
      [if (a, b) ∈ T then (0 : Fin 2) else (1 : Fin 2)] :=
  tm2Run_halt_unique (tmTable_step_none_of_halted T)
    (tmTable_run T a b) rfl hrun hhalt

/-! ## Bridge to `TM2ConstructivePoly` (S31 shape) -/

/-- Bridge: any slot whose `Qb` agrees with membership in the
finite table `T` at EVERY cost is `TM2ConstructivePoly`, via
`tmTable T` at the explicit polynomial `p = X + 1` in the unary
input length `a + b + 1` (run time `a + b + 2`, independent of
the table; the table is paid in the finite state cardinality,
see the header). -/
theorem tm2ConstructivePoly_of_table (S : SlotData) (T : List Cost)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∈ T)) :
    TM2ConstructivePoly S := by
  refine ⟨tmTable T, Polynomial.X + 1,
    fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2),
    ((0 : Fin 2) : (tmTable T).Γ (tmTable T).k₁),
    ((1 : Fin 2) : (tmTable T).Γ (tmTable T).k₁),
    by
      intro h
      have h' : (0 : Fin 2) = 1 := h
      exact (by decide : (0 : Fin 2) ≠ 1) h',
    fun c => unaryEnc_length c.1 c.2, fun c => ?_⟩
  refine ⟨(tmTable T).haltList
      [if (c.1, c.2) ∈ T then (0 : Fin 2) else (1 : Fin 2)],
    c.1 + c.2 + 2, ?_, tmTable_run T c.1 c.2, ?_, rfl⟩
  · have hev : (Polynomial.X + 1 : Polynomial Nat).eval (c.1 + c.2 + 1)
        = c.1 + c.2 + 2 := by simp
    omega
  · have heta : (c.1, c.2) = c := Prod.eta c
    by_cases hq : S.Qb c = true
    · have hp : c ∈ T := (hS c).mp hq
      have hp' : (c.1, c.2) ∈ T := by rwa [heta]
      simp [Turing.BoolOracleFinTM2.haltList, tmTable, hq, hp']
    · have hp : c ∉ T := fun h => hq ((hS c).mpr h)
      have hp' : (c.1, c.2) ∉ T := by rwa [heta]
      simp [Turing.BoolOracleFinTM2.haltList, tmTable, hq, hp']

/-- Exhibit (concrete property only, as in
`FiniteTableCheckerShadow`): the generated clock-3 table
`[(3, 0), (3, 1)]` as data; any slot whose `Qb` is membership
in it is `TM2ConstructivePoly`. Completeness of the generated
table is the sister room's landed theorem, credited in
`papers/loop_fintable_01.md`, and is NOT reproved here. -/
def clock3Table : List Cost := [(3, 0), (3, 1)]

theorem tm2ConstructivePoly_clock3Table (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∈ clock3Table)) :
    TM2ConstructivePoly S :=
  tm2ConstructivePoly_of_table S clock3Table hS

/-! ## Reject-table bridge (flipped verdict convention)

The accept bridge above needs `Qb c = true ↔ c ∈ T`. The
invention candidates N2/N3/N4 below have COFINITE true sets
(their false sets are finite), so the needed form is the reject
form `Qb c = true ↔ c ∉ F` for a finite false-set table `F`.
No new machine is needed: reuse `tmTable F` (which pushes `0`
iff the input is in `F`) and flip the S31 verdict convention,
taking accept symbol `z = 1` and reject symbol `o = 0`. -/

/-- Reject bridge: any slot whose `Qb` agrees with
NONmembership in the finite false-set table `F` at EVERY cost
is `TM2ConstructivePoly`, via `tmTable F` with flipped verdict
symbols (`z = 1`, `o = 0`) at the same polynomial `p = X + 1`
(steps `a + b + 2` in unary input length `a + b + 1`, from
`tmTable_run`). -/
theorem tm2ConstructivePoly_of_rejectTable (S : SlotData) (F : List Cost)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∉ F)) :
    TM2ConstructivePoly S := by
  refine ⟨tmTable F, Polynomial.X + 1,
    fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2),
    ((1 : Fin 2) : (tmTable F).Γ (tmTable F).k₁),
    ((0 : Fin 2) : (tmTable F).Γ (tmTable F).k₁),
    by
      intro h
      have h' : (1 : Fin 2) = 0 := h
      exact (by decide : (1 : Fin 2) ≠ 0) h',
    fun c => unaryEnc_length c.1 c.2, fun c => ?_⟩
  refine ⟨(tmTable F).haltList
      [if (c.1, c.2) ∈ F then (0 : Fin 2) else (1 : Fin 2)],
    c.1 + c.2 + 2, ?_, tmTable_run F c.1 c.2, ?_, rfl⟩
  · have hev : (Polynomial.X + 1 : Polynomial Nat).eval (c.1 + c.2 + 1)
        = c.1 + c.2 + 2 := by simp
    omega
  · have heta : (c.1, c.2) = c := Prod.eta c
    by_cases hq : S.Qb c = true
    · have hp : c ∉ F := (hS c).mp hq
      have hp' : (c.1, c.2) ∉ F := by rwa [heta]
      simp [Turing.BoolOracleFinTM2.haltList, tmTable, hq, hp']
    · have hp : c ∈ F := by
        by_contra hnot
        exact hq ((hS c).mpr hnot)
      have hp' : (c.1, c.2) ∈ F := by rwa [heta]
      simp [Turing.BoolOracleFinTM2.haltList, tmTable, hq, hp']

/-! ## Candidate Qb carriers (PATH B: N2, N4; N3 object-level, loop_tm2table_03)

The Qb functions below are REPLAYED verbatim from the sister
file `lean/CandidateAttainShadow.lean` (read-only this loop,
not imported; that file is sister-live and not a library here):

* `qBFinReplay`: candidate N2's `Qb = qBFin`, false exactly on
  `{(1, 0), (3, 2)}` (natural clock, item1_17 there).
* `qBConsReplay`: candidate N4's `Qb = qBCons`, false exactly
  on `{(0, 1), (4, 16)}` (consumed clock, item1_18 there).
* `sizeQbReplay`: candidate N3's `Qb = sizeQb`, false exactly
  on `{(0, 1), (4, 4)}` (size clock, item1_08 there).

Each replay is wrapped in a `SlotData` via `falsePairSlot`
(Alg `Bool`, costs `(0, 0)` and `(2, 0)`, both `Qb`-true points
outside every false set above; the anti-trivialization fields
are checked kernel-side). This carrier slot is NOT the
candidate object: the candidates' own structures
(`NatClockBarrier17`, `ConsumedBarrier18`, `SchemaBarrier`)
and their cost/clock machinery live in the sister file and are
not imported. What is instantiated here is exactly the TM2
checker for the candidate's Qb FUNCTION, at `p = X + 1` with
run time `a + b + 2` steps on unary input length `a + b + 1`
(`tmTable_run` applied to the false-set table, verdict
symbols flipped as in the reject bridge). For N3 this is
object-level in the following stated sense (see the
`slotN3Qb` note): the carrier mirrors `candidateN3`'s Qb
and `f`, and `candidateN3`'s completeness fields are now
native-free sister results (item1_20, commit 8e973983),
cited by name; the candidate structure itself is still not
imported by this standalone file. -/

/-- Generic `SlotData` carrier for a replayed candidate Qb:
Alg `Bool`, the two costs `(0, 0)`, `(2, 0)` (both must be
`Qb`-true, supplied as `huni`), and the candidate's own `f`. -/
def falsePairSlot (Qb : Cost → Bool) (f : Cost)
    (huni : ∀ b : Bool, Qb (if b then (2, 0) else (0, 0)) = true)
    (hnot : Qb f = false)
    (hcheap : bits f ≤ 1 ∧ actions f ≤ 1)
    (hnz : f ≠ (0, 0)) : SlotData where
  Alg := Bool
  cost := fun b => if b then (2, 0) else (0, 0)
  Qb := Qb
  f := f
  universalProof := huni
  hf_notQ := hnot
  hf_cheap := hcheap
  hf_nonzero := hnz
  two_algs := ⟨false, true, by decide⟩
  cost_nonconstant := ⟨false, true, by decide⟩

/-- N2 Qb replayed verbatim from `qBFin` in
`CandidateAttainShadow.lean` (read-only, not imported). -/
def qBFinReplay : Cost → Bool :=
  fun c => if c = (1, 0) ∨ c = (3, 2) then false else true

theorem qBFinReplay_agree (c : Cost) :
    qBFinReplay c = true ↔ c ∉ [(1, 0), (3, 2)] := by
  by_cases h1 : c = (1, 0) <;> by_cases h3 : c = (3, 2) <;>
    simp [qBFinReplay, h1, h3]

/-- N2 carrier slot: `SlotData` mirroring `candidateN2`'s Qb
(with the candidate's `f = (1, 0)`); see the section note on
what this is and is not. -/
def slotN2Qb : SlotData :=
  falsePairSlot qBFinReplay (1, 0)
    (by intro b; cases b <;> simp [qBFinReplay])
    (by simp [qBFinReplay])
    (by simp [bits, actions])
    (by simp)

/-- N4 Qb replayed verbatim from `qBCons` in
`CandidateAttainShadow.lean` (read-only, not imported). -/
def qBConsReplay : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = (4, 16) then false else true

theorem qBConsReplay_agree (c : Cost) :
    qBConsReplay c = true ↔ c ∉ [(0, 1), (4, 16)] := by
  by_cases h1 : c = (0, 1) <;> by_cases h4 : c = (4, 16) <;>
    simp [qBConsReplay, h1, h4]

/-- N4 carrier slot: `SlotData` mirroring `candidateN4`'s Qb
(with the candidate's `f = (0, 1)`); see the section note. -/
def slotN4Qb : SlotData :=
  falsePairSlot qBConsReplay (0, 1)
    (by intro b; cases b <;> simp [qBConsReplay])
    (by simp [qBConsReplay])
    (by simp [bits, actions])
    (by simp)

/-- N3 Qb replayed verbatim from `sizeQb` in
`CandidateAttainShadow.lean` (read-only, not imported). -/
def sizeQbReplay : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = (4, 4) then false else true

theorem sizeQbReplay_agree (c : Cost) :
    sizeQbReplay c = true ↔ c ∉ [(0, 1), (4, 4)] := by
  by_cases h1 : c = (0, 1) <;> by_cases h4 : c = (4, 4) <;>
    simp [sizeQbReplay, h1, h4]

/-- N3 carrier slot (UPGRADED, loop_tm2table_03): `SlotData`
mirroring `candidateN3`'s Qb and `f = (0, 1)` (verified
in-tree this loop: `candidateN3` in
`CandidateAttainShadow.lean` has `Qb := sizeQb`,
`f := (0, 1)`, and `sizeQb` is the replayed function above
verbatim). Object-level status, stated exactly: this file
imports only `SlotIIAtom`, so the `SchemaBarrier` object
`candidateN3` itself is not imported; the instantiation is
at the mirroring carrier slot. The former CONDITIONAL
blocker is gone: `candidateN3`'s completeness fields
(`universal := sizeEvasionBase.universal`,
`boundedViolators := sizeEvasionBarrier.boundedViolators`)
rested on `size4_all_ok`, formerly proved by
`native_decide`; item1_20 (record
`papers/loop_slotii_subgaps_watson_item1_20.md`, commit
8e973983) replaced it with kernel `decide +kernel` at
raised `maxRecDepth`, after which `candidateN3` prints
only the standard trio `[propext, Classical.choice,
Quot.sound]` (and `size4_all_ok` only `[propext]`). The
remaining sister native theorems (`size3_F8_oracle_all`,
`size3_F9_oracle_all`) feed no candidate and are off-chain
here. Agreement below is by finite case split on the two
false points (kernel `simp`); both the carrier and the
checker theorems print axiom-clean (checker: standard
trio; no `Lean.ofReduceBool` in this file or its chain).
Completeness is cited by theorem name and commit, not
reproved: nothing here asserts `candidateN3`'s clock, cost,
or barrier fields beyond the mirrored Qb and `f`. -/
def slotN3Qb : SlotData :=
  falsePairSlot sizeQbReplay (0, 1)
    (by intro b; cases b <;> simp [sizeQbReplay])
    (by simp [sizeQbReplay])
    (by simp [bits, actions])
    (by simp)

/-! ## Per-candidate TM2 instantiations (PATH B results)

All three run at `p = X + 1` in unary input length `a + b + 1`
with exact run time `a + b + 2` steps (`tmTable_run` on the
false-set table, flipped verdict symbols `z = 1`, `o = 0`). -/

/-- N2 (natural clock, false set `{(1, 0), (3, 2)}`): the
carrier slot mirroring `candidateN2`'s Qb is
`TM2ConstructivePoly`. General form: any slot whose Qb agrees
with nonmembership in `[(1, 0), (3, 2)]` is. -/
theorem tm2ConstructivePoly_slotN2Qb : TM2ConstructivePoly slotN2Qb :=
  tm2ConstructivePoly_of_rejectTable slotN2Qb [(1, 0), (3, 2)]
    qBFinReplay_agree

theorem tm2ConstructivePoly_of_qBFin (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∉ [(1, 0), (3, 2)])) :
    TM2ConstructivePoly S :=
  tm2ConstructivePoly_of_rejectTable S [(1, 0), (3, 2)] hS

/-- N4 (consumed clock, false set `{(0, 1), (4, 16)}`): the
carrier slot mirroring `candidateN4`'s Qb is
`TM2ConstructivePoly`. General form: any slot whose Qb agrees
with nonmembership in `[(0, 1), (4, 16)]` is. -/
theorem tm2ConstructivePoly_slotN4Qb : TM2ConstructivePoly slotN4Qb :=
  tm2ConstructivePoly_of_rejectTable slotN4Qb [(0, 1), (4, 16)]
    qBConsReplay_agree

theorem tm2ConstructivePoly_of_qBCons (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∉ [(0, 1), (4, 16)])) :
    TM2ConstructivePoly S :=
  tm2ConstructivePoly_of_rejectTable S [(0, 1), (4, 16)] hS

/-- N3 TM2 checker (see the `slotN3Qb` note): the carrier
slot mirroring `candidateN3`'s Qb is `TM2ConstructivePoly`
at `p = X + 1`, steps `a + b + 2`, axiom-clean (standard
trio; no `Lean.ofReduceBool`). -/
theorem tm2ConstructivePoly_slotN3Qb : TM2ConstructivePoly slotN3Qb :=
  tm2ConstructivePoly_of_rejectTable slotN3Qb [(0, 1), (4, 4)]
    sizeQbReplay_agree

/-- N3 OBJECT-LEVEL TM2 instantiation (PATH B item 4a,
loop_tm2table_03): `TM2ConstructivePoly` at the `SlotData`
mirroring `candidateN3`'s Qb (`sizeQb`, replayed verbatim)
and `f = (0, 1)`, false set `[(0, 1), (4, 4)]`, polynomial
`X + 1` in unary input length `a + b + 1` with exact run
time `a + b + 2` steps. Dependency upgrade recorded:
`candidateN3`'s completeness fields in
`CandidateAttainShadow.lean` (`universal`,
`boundedViolators`, via `sizeEvasionBase` /
`sizeEvasionBarrier` and `size4_all_ok`) are now
native-free (item1_20, commit 8e973983: `size4_all_ok` by
kernel `decide +kernel`; `candidateN3` standard trio), so
no conditionality remains at the Qb/carrier level stated
here. The candidate structure is cited by name and commit,
not imported (this file imports `SlotIIAtom` only). -/
theorem tm2ConstructivePoly_candidateN3 :
    TM2ConstructivePoly slotN3Qb :=
  tm2ConstructivePoly_slotN3Qb

theorem tm2ConstructivePoly_of_sizeQb (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∉ [(0, 1), (4, 4)])) :
    TM2ConstructivePoly S :=
  tm2ConstructivePoly_of_rejectTable S [(0, 1), (4, 4)] hS

/-! ## Queued interface for the bridge instantiation (TASK 3, preparatory)

At the time of loop_tm2table_04, `lean/BridgeInstShadow.lean`
did not exist in-tree (checked by path and by glob this
loop), so no concrete bridge Qb could be read or
instantiated. The corollary below is the preparatory queued
interface only: when that file lands with a concrete Qb
having a finite false set `F`, its instantiation is this
corollary applied to its everywhere agreement proof, at
`p = X + 1` with exact run time `a + b + 2` steps on unary
input length `a + b + 1` (from `tmTable_run` through the
reject bridge). If the concrete Qb instead has an infinite
false set or is rule-based with no finite false-set
agreement, this corollary does not apply and the exact
agreement gap is to be named at that time. -/

/-- Generic finite-false-set reject corollary (queued
interface for the pending bridge instantiation): any slot
whose `Qb` agrees everywhere with nonmembership in a finite
false-set table `F` is `TM2ConstructivePoly`, via
`tm2ConstructivePoly_of_rejectTable` at `p = X + 1` (steps
`a + b + 2` in unary input length `a + b + 1`). This is a
restatement of the reject bridge in the exact hypothesis
shape a concrete finite-false-set Qb supplies; no concrete
Qb is instantiated by this theorem. -/
theorem tm2ConstructivePoly_of_finiteFalseSet (S : SlotData)
    (F : List Cost)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∉ F)) :
    TM2ConstructivePoly S :=
  tm2ConstructivePoly_of_rejectTable S F hS

/-! ## Concrete bridge instantiation (TASK 3, loop_tm2table_05)

`lean/BridgeInstShadow.lean` has now landed (commits
4e7aef7b/4e79603a), superseding the queued note above. Its
concrete `QbBridge` (read-only this loop, not imported) is
the finite-false-set function replayed verbatim below, and
the queued corollary `tm2ConstructivePoly_of_finiteFalseSet`
instantiates it at `p = X + 1`, steps `a + b + 2`.

Boundary, stated plainly: this is a checker for a
`QbBridge`-shaped carrier `SlotData` only (checker ≠
candidate completeness). The sister objects are not
imported and their completeness fields are not asserted
here: `bridgeOracleSlot` in `BridgeInstShadow.lean`
(oracle/alg cost machinery over circuit evaluation, with
`universalBridge` etc.) and `bridgeCandidate` in
`lean/BridgeCandidateShadow.lean` (`CircBetaBarrierSlot`
with its own `circQb`, `f = (0, 1)`). The sister OCode-grade
concrete carrier (fintable_04) had not landed at read time
this loop; the carrier below mirrors the shared
`falsePairSlot` shape of fintable_02/03 and loop_tm2table_02. -/

/-- Bridge Qb replayed verbatim from `QbBridge` in
`BridgeInstShadow.lean` (read-only, not imported): false
exactly on `{(0, 1), (3, 6)}`. -/
def qBBridgeReplay : Cost → Bool :=
  fun c => !(c = (0, 1) || c = (3, 6))

theorem qBBridgeReplay_agree (c : Cost) :
    qBBridgeReplay c = true ↔ c ∉ [(0, 1), (3, 6)] := by
  by_cases h1 : c = (0, 1) <;> by_cases h3 : c = (3, 6) <;>
    simp [qBBridgeReplay, h1, h3]

/-- Bridge carrier slot: `SlotData` mirroring
`bridgeOracleSlot`'s Qb and `f = (0, 1)` (see the boundary
note above; the bridge candidate objects themselves live in
the sister files and are not imported). -/
def slotBridgeQb : SlotData :=
  falsePairSlot qBBridgeReplay (0, 1)
    (by intro b; cases b <;> simp [qBBridgeReplay])
    (by simp [qBBridgeReplay])
    (by simp [bits, actions])
    (by simp)

/-- Concrete bridge instantiation: the carrier slot
mirroring `QbBridge` is `TM2ConstructivePoly`, via
`tm2ConstructivePoly_of_finiteFalseSet` at `p = X + 1`
(exact run time `a + b + 2` steps on unary input length
`a + b + 1`, from `tmTable_run`). -/
theorem tm2ConstructivePoly_slotBridgeQb :
    TM2ConstructivePoly slotBridgeQb :=
  tm2ConstructivePoly_of_finiteFalseSet slotBridgeQb [(0, 1), (3, 6)]
    qBBridgeReplay_agree

/-- General concrete form: any slot whose `Qb` agrees
everywhere with nonmembership in `[(0, 1), (3, 6)]` (the
`QbBridge` false set) is `TM2ConstructivePoly` at the same
bound. -/
theorem tm2ConstructivePoly_of_qBBridge (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c ∉ [(0, 1), (3, 6)])) :
    TM2ConstructivePoly S :=
  tm2ConstructivePoly_of_finiteFalseSet S [(0, 1), (3, 6)] hS

/-! ## Axiom audit (no `native_decide` anywhere in this file) -/

#print axioms mem_entry_le_tabBound
#print axioms tabInc_tabCap
#print axioms tabVerdict_tabCap_eq_zero_iff
#print axioms tabVerdict_tabCap
#print axioms tmTable_step_one_a
#print axioms tmTable_step_sep
#print axioms tmTable_step_one_b
#print axioms tmTable_step_none
#print axioms tmTable_phase_a
#print axioms tmTable_phase_b
#print axioms tmTable_run
#print axioms tmTable_step_none_of_halted
#print axioms tmTable_halt_unique
#print axioms tm2ConstructivePoly_of_table
#print axioms tm2ConstructivePoly_clock3Table
#print axioms tm2ConstructivePoly_of_rejectTable
#print axioms qBFinReplay_agree
#print axioms qBConsReplay_agree
#print axioms sizeQbReplay_agree
#print axioms falsePairSlot
#print axioms slotN2Qb
#print axioms slotN4Qb
#print axioms slotN3Qb
#print axioms tm2ConstructivePoly_slotN2Qb
#print axioms tm2ConstructivePoly_of_qBFin
#print axioms tm2ConstructivePoly_slotN4Qb
#print axioms tm2ConstructivePoly_of_qBCons
#print axioms tm2ConstructivePoly_slotN3Qb
#print axioms tm2ConstructivePoly_candidateN3
#print axioms tm2ConstructivePoly_of_sizeQb
#print axioms tm2ConstructivePoly_of_finiteFalseSet
#print axioms qBBridgeReplay_agree
#print axioms slotBridgeQb
#print axioms tm2ConstructivePoly_slotBridgeQb
#print axioms tm2ConstructivePoly_of_qBBridge

end Tm2TableShadow
