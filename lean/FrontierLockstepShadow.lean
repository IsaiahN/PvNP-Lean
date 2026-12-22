import SlotIIAtom

/-!
# Frontier lockstep shadow (B3a): coordinated v4.37 bump assessment

CONDITIONAL mathematics only. No P=NP claim, no P!=NP claim, no
circuit lower bound claim of our own. This file binds the three
feasibility questions of the coordinated v4.37.0 lockstep bump as
named hypotheses, for the assessment in
`papers/loop_frontierlockstep_01.md`. It imports `SlotIIAtom`
only (compiles at the repo's current v4.36.0 pins, standalone);
the scratch v4.37.0 build lives outside the repo and is not
imported here. Nothing below asserts that any hypothesis is
inhabited at v4.37.0; that is measured in the scratch project
and reported in the record, not in Lean.

The three questions, named as hypothesis parameters:

- slotOk: `SlotIIAtom.lean` (importing `Mathlib.Tactic`,
  `Mathlib.Computability.PartrecCode`,
  `Mathlib.Computability.TuringMachine.ToPartrec`, and
  `PaperLib.Computability.CountingComplexity.Oracle`) elaborates
  against the v4.37.0 pin set (toolchain
  `leanprover/lean4:v4.37.0`, mathlib rev
  b19a33db3379b26e9dd8e640ee93c4f0548fca0a, the same rev the
  clone `cslib-frontier-latest` manifest carries).
- thrOk: the clone endpoints
  `Cslib.Circuits.Boolean.SymAnd.exists_accThrSAT_decider`
  (ThrSAT.lean:761) and
  `Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0Thr`
  (NQuasiPNotACC0Thr.lean:203) are importable in the same Lake
  graph as `SlotIIAtom`, path-depending on the clone at commit
  4e3058677529fddd9cbef66184387b976c00e4b0 (cslib rev
  563b555c8d96cd552e9943adf7bf560801c12603).
- fpOk: the FormalPapers lane (the `PaperLib` package,
  google-deepmind/formal-papers) exists at a v4.37.0-aligned
  rev whose transitive mathlib pin is the same b19a33db rev, so
  the `PaperLib...Oracle` import of `SlotIIAtom` resolves in
  the bumped graph.

`CheckerOf` and `tmConstructivePoly_of_checkerOf` (section 2)
replay `FrontierPortShadow.lean` lines 211-223 (itself a replay
of `BridgeTransferShadow.lean` lines 940-959); they are included
so this file's SlotIIAtom dependence is a checked theorem, not
a vacuous import. The bridge discharge classification is NOT
repeated here: see `FrontierPortShadow.accThrDischarge`.
-/

namespace FrontierLockstepShadow

open SlotIIAtom

/-! ## 1. The lockstep bump as a named hypothesis -/

/-- The three feasibility questions of the coordinated bump,
bound as named hypothesis fields over abstract outcome
predicates. `LockstepBumpHyp` is inhabited only if all three
scratch measurements pass; this file claims no inhabitation. -/
structure LockstepBumpHyp (slotOk thrOk fpOk : Prop) : Prop where
  slot437 : slotOk
  thrImportable437 : thrOk
  formalPapers437 : fpOk

/-- CONDITIONAL derivation: the bump is feasible (all three
outcomes hold) from the named lockstep hypothesis only. -/
theorem bump_feasible_of_hyp {slotOk thrOk fpOk : Prop}
    (H : LockstepBumpHyp slotOk thrOk fpOk) :
    slotOk ∧ thrOk ∧ fpOk :=
  ⟨H.slot437, H.thrImportable437, H.formalPapers437⟩

/-- CONDITIONAL derivation: failure of any one leg blocks the
whole bump, by contraposition on the named hypothesis. This is
the logical shape of the scratch-A failure at v4.36.0 pins
(loop_frontierport_01): a mixed-pin graph fails resolution
before any module compiles. -/
theorem bump_blocked_of_missing_slot {slotOk thrOk fpOk : Prop}
    (H : LockstepBumpHyp slotOk thrOk fpOk) (h : ¬ slotOk) : False :=
  h H.slot437

/-- Boolean form of the same conjunction, for citing measured
outcomes in scripts: the bump is feasible exactly when all
three measured legs are `true`. -/
def lockstepFeasible (slotOk thrOk fpOk : Bool) : Bool :=
  slotOk && thrOk && fpOk

theorem lockstepFeasible_all_true :
    lockstepFeasible true true true = true := rfl

theorem lockstepFeasible_slot_false :
    lockstepFeasible false true true = false := rfl

theorem lockstepFeasible_thr_false :
    lockstepFeasible true false true = false := rfl

theorem lockstepFeasible_fp_false :
    lockstepFeasible true true false = false := rfl

/-! ## 2. SlotIIAtom dependence, checked (B3 checker replay) -/

/-- B3 checker shape, replayed from `FrontierPortShadow.CheckerOf`
(lines 211-216): an `OCode` checker with polynomial fuel in
`c.1 + c.2`, empty oracle, `out = 0` iff `Qb c = true`. -/
def CheckerOf (Qb : Cost → Bool) : Prop :=
  ∃ (chk : OCode) (p : Polynomial Nat),
    ∀ c : Cost, ∃ (out q : Nat),
      OEvalnQ (fun _ => false) (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2)
        = some (out, q)
      ∧ (out = 0 ↔ Qb c = true)

/-- B3 into `TMConstructivePoly` for a carrier slot with this
`Qb` (replay of `FrontierPortShadow.tmConstructivePoly_of_checkerOf`). -/
theorem tmConstructivePoly_of_checkerOf (S : SlotData)
    (h : CheckerOf S.Qb) : TMConstructivePoly S := by
  obtain ⟨chk, p, hchk⟩ := h
  exact ⟨chk, p, hchk⟩

/-- CONDITIONAL composition: if the lockstep hypothesis holds
and a B3 checker is supplied (by whatever coding route a future
bumped graph makes available), the carrier slot is
constructive-polynomial. Hypothesis composition only; no
checker is constructed here. -/
theorem tmConstructivePoly_of_bump_and_checker {slotOk thrOk fpOk : Prop}
    (_H : LockstepBumpHyp slotOk thrOk fpOk) (S : SlotData)
    (h : CheckerOf S.Qb) : TMConstructivePoly S :=
  tmConstructivePoly_of_checkerOf S h

#print axioms bump_feasible_of_hyp
#print axioms bump_blocked_of_missing_slot
#print axioms tmConstructivePoly_of_checkerOf
#print axioms tmConstructivePoly_of_bump_and_checker

end FrontierLockstepShadow
