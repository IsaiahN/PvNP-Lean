import SlotIIAtom

/-!
# TM2 slot shadow: evalB2-to-tmCost projection + TM2-grade slot (new room)

No filler existence is claimed, no P vs NP claim, no circuit lower
bound. Structure labels: `TM2Slot2` / `TM2BarrierSlot2` below are
INVENTED (R2 repair), mirroring `TMBarrierSlot`; every theorem about
them is kernel-checked in this file.

Reusable machinery (`codeSize`, `evalB`, `evalB_eq_OEvalnQ`, `evalB2`,
`fuelOf`/`budgetOf`/`clockFun`/`costFun`, `runQ`, `chainStmt`,
`popStmt`, `popChainTM` and their lemmas) is replayed from
`lean/CandidateAttainShadow.lean` with attribution, so this file
stands alone against `SlotIIAtom` (the sister room's file is not
imported or edited).

Task A (projection): the consumed-step evaluator `evalB2` projects
exactly onto `evalB`/`OEvalnQ` on (value, queries); only the bits
coordinate diverges (allotted fuel vs consumed steps). Stated and
proved below with concrete divergence witnesses.

Task B (TM2 slot): `TM2BarrierSlot2` over `Alg2 = Sigma tm, List ...`
(below) is proved empty under the cap-sentinel cost convention, and
the halt-only `(0,0)`-sentinel variant `TM2BarrierSlot2H` is proved
empty too. Non-halting costs are defined for ALL machines in both
conventions; the pump machines halt.
-/

namespace TM2SlotShadow

open SlotIIAtom

/-! ## Replay from CandidateAttainShadow (attribution): codeSize, evalB -/

def codeSize : OCode → Nat
  | .zero => 1
  | .succ => 1
  | .left => 1
  | .right => 1
  | .query => 1
  | .pair cf cg => 1 + codeSize cf + codeSize cg
  | .comp cf cg => 1 + codeSize cf + codeSize cg
  | .prec cf cg => 1 + codeSize cf + codeSize cg
  | .rfind' cf => 1 + codeSize cf

theorem codeSize_pos : ∀ c, 1 ≤ codeSize c := by
  intro c
  cases c <;> simp [codeSize] <;> omega

def evalB (O : Nat → Bool) : Nat → Nat → OCode → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | _ + 1, 0, _, _ => none
  | B + 1, F + 1, .zero, x => do
    guard (x ≤ F)
    return (0, 0)
  | B + 1, F + 1, .succ, x => do
    guard (x ≤ F)
    return (x + 1, 0)
  | B + 1, F + 1, .left, x => do
    guard (x ≤ F)
    return (x.unpair.1, 0)
  | B + 1, F + 1, .right, x => do
    guard (x ≤ F)
    return (x.unpair.2, 0)
  | B + 1, F + 1, .query, x => do
    guard (x ≤ F)
    return (if O x then 1 else 0, 1)
  | B + 1, F + 1, .pair cf cg, x => do
    guard (x ≤ F)
    let (y, qy) ← evalB O B (F + 1) cf x
    let (z, qz) ← evalB O B (F + 1) cg x
    return (Nat.pair y z, qy + qz)
  | B + 1, F + 1, .comp cf cg, x => do
    guard (x ≤ F)
    let (y, qy) ← evalB O B (F + 1) cg x
    let (z, qz) ← evalB O B (F + 1) cf y
    return (z, qy + qz)
  | B + 1, F + 1, .prec cf cg, x => do
    guard (x ≤ F)
    x.unpaired fun a m =>
      m.casesOn (evalB O B (F + 1) cf a) fun y => do
        let (_base, qb) ← evalB O B (F + 1) cf a
        let (i, qi) ← evalB O B F (.prec cf cg) (Nat.pair a y)
        let (z, qz) ← evalB O B (F + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz)
  | B + 1, F + 1, .rfind' cf, x => do
    guard (x ≤ F)
    x.unpaired fun a m => do
      let (y, qx) ← evalB O B (F + 1) cf (Nat.pair a m)
      if y = 0 then
        return (m, qx)
      else do
        let (res, qr) ← evalB O B F (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr)

theorem evalB_eq_OEvalnQ (O : Nat → Bool) :
    ∀ (B F : Nat) (c : OCode) (x : Nat),
      F + codeSize c ≤ B → evalB O B F c x = OEvalnQ O F c x := by
  intro B
  induction B with
  | zero =>
    intro F c x h
    have := codeSize_pos c
    omega
  | succ B ih =>
    intro F c x hbound
    cases F with
    | zero => simp [evalB, OEvalnQ]
    | succ F =>
      cases c with
      | zero => simp [evalB, OEvalnQ]
      | succ => simp [evalB, OEvalnQ]
      | left => simp [evalB, OEvalnQ]
      | right => simp [evalB, OEvalnQ]
      | query => simp [evalB, OEvalnQ]
      | pair cf cg =>
        have h1 := ih (F + 1) cf x (by simp [codeSize] at hbound ⊢; omega)
        have h2 := ih (F + 1) cg x (by simp [codeSize] at hbound ⊢; omega)
        simp [evalB, OEvalnQ, h1, h2]
      | comp cf cg =>
        have h1 : ∀ y, evalB O B (F + 1) cf y = OEvalnQ O (F + 1) cf y :=
          fun y => ih (F + 1) cf y (by simp [codeSize] at hbound ⊢; omega)
        have h2 := ih (F + 1) cg x (by simp [codeSize] at hbound ⊢; omega)
        simp [evalB, OEvalnQ, h1, h2]
      | prec cf cg =>
        have hcf : ∀ y, evalB O B (F + 1) cf y = OEvalnQ O (F + 1) cf y :=
          fun y => ih (F + 1) cf y (by simp [codeSize] at hbound ⊢; omega)
        have hcg : ∀ y, evalB O B (F + 1) cg y = OEvalnQ O (F + 1) cg y :=
          fun y => ih (F + 1) cg y (by simp [codeSize] at hbound ⊢; omega)
        have hrec : ∀ y, evalB O B F (.prec cf cg) y
            = OEvalnQ O F (.prec cf cg) y :=
          fun y => ih F (.prec cf cg) y (by simp [codeSize] at hbound ⊢; omega)
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        cases m with
        | zero => simp [evalB, OEvalnQ, hcf]
        | succ m => simp [evalB, OEvalnQ, hcf, hcg, hrec]
      | rfind' cf =>
        have hcf : ∀ y, evalB O B (F + 1) cf y = OEvalnQ O (F + 1) cf y :=
          fun y => ih (F + 1) cf y (by simp [codeSize] at hbound ⊢; omega)
        have hrec : ∀ y, evalB O B F (.rfind' cf) y
            = OEvalnQ O F (.rfind' cf) y :=
          fun y => ih F (.rfind' cf) y (by simp [codeSize] at hbound ⊢; omega)
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        cases hcfv : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [evalB, OEvalnQ, hcf, hcfv]
        | some p =>
          obtain ⟨y, qx⟩ := p
          cases y with
          | zero => simp [evalB, OEvalnQ, hcf, hcfv]
          | succ y => simp [evalB, OEvalnQ, hcf, hrec, hcfv]

/-! ## Replay from CandidateAttainShadow class 4 (attribution): evalB2 -/

def evalB2 (O : Nat → Bool) : Nat → Nat → OCode → Nat → Option (Nat × Nat × Nat)
  | 0, _, _, _ => none
  | _ + 1, 0, _, _ => none
  | B + 1, F + 1, .zero, x => do
    guard (x ≤ F)
    return (0, 0, 1)
  | B + 1, F + 1, .succ, x => do
    guard (x ≤ F)
    return (x + 1, 0, 1)
  | B + 1, F + 1, .left, x => do
    guard (x ≤ F)
    return (x.unpair.1, 0, 1)
  | B + 1, F + 1, .right, x => do
    guard (x ≤ F)
    return (x.unpair.2, 0, 1)
  | B + 1, F + 1, .query, x => do
    guard (x ≤ F)
    return (if O x then 1 else 0, 1, 1)
  | B + 1, F + 1, .pair cf cg, x => do
    guard (x ≤ F)
    let (y, qy, cy) ← evalB2 O B (F + 1) cf x
    let (z, qz, cz) ← evalB2 O B (F + 1) cg x
    return (Nat.pair y z, qy + qz, 1 + cy + cz)
  | B + 1, F + 1, .comp cf cg, x => do
    guard (x ≤ F)
    let (y, qy, cy) ← evalB2 O B (F + 1) cg x
    let (z, qz, cz) ← evalB2 O B (F + 1) cf y
    return (z, qy + qz, 1 + cy + cz)
  | B + 1, F + 1, .prec cf cg, x => do
    guard (x ≤ F)
    x.unpaired fun a m =>
      m.casesOn (evalB2 O B (F + 1) cf a) fun y => do
        let (_b, qb, cb) ← evalB2 O B (F + 1) cf a
        let (i, qi, ci) ← evalB2 O B F (.prec cf cg) (Nat.pair a y)
        let (z, qz, cz) ← evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz, 1 + cb + ci + cz)
  | B + 1, F + 1, .rfind' cf, x => do
    guard (x ≤ F)
    x.unpaired fun a m => do
      let (y, qx, cx) ← evalB2 O B (F + 1) cf (Nat.pair a m)
      if y = 0 then
        return (m, qx, 1 + cx)
      else do
        let (res, qr, cr) ← evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr, 1 + cx + cr)

/-! ## Task A: the projection lemma

`evalB2` mirrors `evalB` clause by clause, adding a consumed count.
The (value, queries) projection is EXACT; divergence is confined to
the bits coordinate (consumed steps vs allotted fuel). -/

def projPair (r : Nat × Nat × Nat) : Nat × Nat := (r.1, r.2.1)

theorem evalB2_proj_evalB (O : Nat → Bool) :
    ∀ (B F : Nat) (c : OCode) (x : Nat),
      (evalB2 O B F c x).map projPair = evalB O B F c x := by
  intro B
  induction B with
  | zero =>
    intro F c x
    simp [evalB2, evalB]
  | succ B ih =>
    intro F c x
    cases F with
    | zero => simp [evalB2, evalB]
    | succ F =>
      cases c with
      | zero =>
        by_cases hx : x ≤ F <;> simp [evalB2, evalB, hx, projPair]
      | succ =>
        by_cases hx : x ≤ F <;> simp [evalB2, evalB, hx, projPair]
      | left =>
        by_cases hx : x ≤ F <;> simp [evalB2, evalB, hx, projPair]
      | right =>
        by_cases hx : x ≤ F <;> simp [evalB2, evalB, hx, projPair]
      | query =>
        by_cases hx : x ≤ F <;> simp [evalB2, evalB, hx, projPair]
      | pair cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2 O B (F + 1) cf x with
          | none =>
            have e1 : evalB O B (F + 1) cf x = none := by
              have h := ih (F + 1) cf x
              rw [h1] at h
              simpa using h.symm
            simp [evalB2, evalB, hx, h1, e1]
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            have e1 : evalB O B (F + 1) cf x = some (y1, q1) := by
              have h := ih (F + 1) cf x
              rw [h1] at h
              simpa [projPair] using h.symm
            cases h2 : evalB2 O B (F + 1) cg x with
            | none =>
              have e2 : evalB O B (F + 1) cg x = none := by
                have h := ih (F + 1) cg x
                rw [h2] at h
                simpa using h.symm
              simp [evalB2, evalB, hx, h1, h2, e1, e2]
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              have e2 : evalB O B (F + 1) cg x = some (y2, q2) := by
                have h := ih (F + 1) cg x
                rw [h2] at h
                simpa [projPair] using h.symm
              simp [evalB2, evalB, hx, h1, h2, e1, e2, projPair]
        · simp [evalB2, evalB, hx]
      | comp cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2 O B (F + 1) cg x with
          | none =>
            have e1 : evalB O B (F + 1) cg x = none := by
              have h := ih (F + 1) cg x
              rw [h1] at h
              simpa using h.symm
            simp [evalB2, evalB, hx, h1, e1]
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            have e1 : evalB O B (F + 1) cg x = some (y1, q1) := by
              have h := ih (F + 1) cg x
              rw [h1] at h
              simpa [projPair] using h.symm
            cases h2 : evalB2 O B (F + 1) cf y1 with
            | none =>
              have e2 : evalB O B (F + 1) cf y1 = none := by
                have h := ih (F + 1) cf y1
                rw [h2] at h
                simpa using h.symm
              simp [evalB2, evalB, hx, h1, h2, e1, e2]
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              have e2 : evalB O B (F + 1) cf y1 = some (y2, q2) := by
                have h := ih (F + 1) cf y1
                rw [h2] at h
                simpa [projPair] using h.symm
              simp [evalB2, evalB, hx, h1, h2, e1, e2, projPair]
        · simp [evalB2, evalB, hx]
      | prec cf cg =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases m with
          | zero =>
            simp only [evalB2, evalB, hx, guard_true, Nat.unpaired,
              Nat.unpair_pair]
            exact ih (F + 1) cf a
          | succ n =>
            cases h1 : evalB2 O B (F + 1) cf a with
            | none =>
              have e1 : evalB O B (F + 1) cf a = none := by
                have h := ih (F + 1) cf a
                rw [h1] at h
                simpa using h.symm
              simp [evalB2, evalB, hx, h1, e1]
            | some r1 =>
              obtain ⟨b, qb, cb⟩ := r1
              have e1 : evalB O B (F + 1) cf a = some (b, qb) := by
                have h := ih (F + 1) cf a
                rw [h1] at h
                simpa [projPair] using h.symm
              cases h2 : evalB2 O B F (.prec cf cg) (Nat.pair a n) with
              | none =>
                have e2 : evalB O B F (.prec cf cg) (Nat.pair a n) = none := by
                  have h := ih F (.prec cf cg) (Nat.pair a n)
                  rw [h2] at h
                  simpa using h.symm
                simp [evalB2, evalB, hx, h1, h2, e1, e2]
              | some r2 =>
                obtain ⟨i, qi, ci⟩ := r2
                have e2 : evalB O B F (.prec cf cg) (Nat.pair a n)
                    = some (i, qi) := by
                  have h := ih F (.prec cf cg) (Nat.pair a n)
                  rw [h2] at h
                  simpa [projPair] using h.symm
                cases h3 : evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair n i)) with
                | none =>
                  have e3 : evalB O B (F + 1) cg (Nat.pair a (Nat.pair n i))
                      = none := by
                    have h := ih (F + 1) cg (Nat.pair a (Nat.pair n i))
                    rw [h3] at h
                    simpa using h.symm
                  simp [evalB2, evalB, hx, h1, h2, h3, e1, e2, e3]
                | some r3 =>
                  obtain ⟨z, qz, cz⟩ := r3
                  have e3 : evalB O B (F + 1) cg (Nat.pair a (Nat.pair n i))
                      = some (z, qz) := by
                    have h := ih (F + 1) cg (Nat.pair a (Nat.pair n i))
                    rw [h3] at h
                    simpa [projPair] using h.symm
                  simp [evalB2, evalB, hx, h1, h2, h3, e1, e2, e3, projPair]
        · simp [evalB2, evalB, hx]
      | rfind' cf =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases h1 : evalB2 O B (F + 1) cf (Nat.pair a m) with
          | none =>
            have e1 : evalB O B (F + 1) cf (Nat.pair a m) = none := by
              have h := ih (F + 1) cf (Nat.pair a m)
              rw [h1] at h
              simpa using h.symm
            simp [evalB2, evalB, hx, h1, e1]
          | some r1 =>
            obtain ⟨y0, qx, cx⟩ := r1
            have e1 : evalB O B (F + 1) cf (Nat.pair a m) = some (y0, qx) := by
              have h := ih (F + 1) cf (Nat.pair a m)
              rw [h1] at h
              simpa [projPair] using h.symm
            by_cases hy : y0 = 0
            · simp [evalB2, evalB, hx, h1, e1, hy, projPair]
            · cases h2 : evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1)) with
              | none =>
                have e2 : evalB O B F (.rfind' cf) (Nat.pair a (m + 1))
                    = none := by
                  have h := ih F (.rfind' cf) (Nat.pair a (m + 1))
                  rw [h2] at h
                  simpa using h.symm
                simp [evalB2, evalB, hx, h1, h2, e1, e2, hy]
              | some r2 =>
                obtain ⟨res, qr, cr⟩ := r2
                have e2 : evalB O B F (.rfind' cf) (Nat.pair a (m + 1))
                    = some (res, qr) := by
                  have h := ih F (.rfind' cf) (Nat.pair a (m + 1))
                  rw [h2] at h
                  simpa [projPair] using h.symm
                simp [evalB2, evalB, hx, h1, h2, e1, e2, hy, projPair]
        · simp [evalB2, evalB, hx]

/-- Projection onto `OEvalnQ` under matched budget (the same budget
condition as `evalB_eq_OEvalnQ`). -/
theorem evalB2_proj_OEvalnQ (O : Nat → Bool) (B F : Nat) (c : OCode) (x : Nat)
    (hB : F + codeSize c ≤ B) :
    (evalB2 O B F c x).map projPair = OEvalnQ O F c x := by
  rw [evalB2_proj_evalB, evalB_eq_OEvalnQ O B F c x hB]

theorem tmCost_fst (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    (tmCost O F c x).1 = F := by
  unfold tmCost
  cases OEvalnQ O F c x <;> simp

/-- Consumed-step cost at allotment `F` (budget `F + size + 1`, the
`costB` budget of CandidateAttainShadow): exhaustion is charged the
full budget on the bits coordinate, mirroring `clockFun` there. -/
def costB2 (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) : Cost :=
  match evalB2 O (F + codeSize c + 1) F c x with
  | some (_y, q, cons) => (cons, q)
  | none => (F + codeSize c + 1, 0)

/-- Exact queries projection: the actions coordinate agrees with
`tmCost` at matched allotment, for every oracle (empty included). -/
theorem costB2_snd_eq_tmCost_snd (O : Nat → Bool) (F : Nat) (c : OCode)
    (x : Nat) :
    (costB2 O F c x).2 = (tmCost O F c x).2 := by
  have h := evalB2_proj_OEvalnQ O (F + codeSize c + 1) F c x (by omega)
  unfold costB2 tmCost
  cases h2 : evalB2 O (F + codeSize c + 1) F c x with
  | none =>
    rw [h2] at h
    simp only [Option.map_none] at h
    rw [← h]
  | some r =>
    obtain ⟨y, q, cons⟩ := r
    rw [h2] at h
    simp [projPair] at h
    rw [← h]

/-- Some-case projection with correction term: `tmCost` keeps the
allotted fuel `F` where `costB2` carries the consumed count `cons`;
value and queries are identical. Costs are equal iff `cons = F`. -/
theorem evalB2_some_projection (O : Nat → Bool) (F : Nat) (c : OCode)
    (x y q cons : Nat)
    (h : evalB2 O (F + codeSize c + 1) F c x = some (y, q, cons)) :
    tmCost O F c x = (F, q) ∧ costB2 O F c x = (cons, q)
      ∧ (costB2 O F c x = tmCost O F c x ↔ cons = F) := by
  have hp := evalB2_proj_OEvalnQ O (F + codeSize c + 1) F c x (by omega)
  rw [h] at hp
  simp [projPair] at hp
  refine ⟨by simp [tmCost, ← hp], by simp [costB2, h], ?_⟩
  simp [costB2, h, tmCost, ← hp]

/-- None-case projection: exhaustion charges allotted `F` (queries 0)
in `tmCost`, full budget in `costB2`. -/
theorem evalB2_none_projection (O : Nat → Bool) (F : Nat) (c : OCode)
    (x : Nat)
    (h : evalB2 O (F + codeSize c + 1) F c x = none) :
    tmCost O F c x = (F, 0) ∧ costB2 O F c x = (F + codeSize c + 1, 0) := by
  have hp := evalB2_proj_OEvalnQ O (F + codeSize c + 1) F c x (by omega)
  rw [h] at hp
  simp at hp
  exact ⟨by simp [tmCost, ← hp], by simp [costB2, h]⟩

/-- Consumed is NOT bounded by allotted fuel in general: two queries
at allotment 1 consume 3 steps. The naive `cons ≤ F` form is false;
the divergence is a genuine correction term, not a bound. -/
theorem consumed_gt_fuel_witness :
    evalB2 (fun _ => false) 5 1 (.pair .query .query) 0
      = some (Nat.pair 0 0, 2, 3)
    ∧ costB2 (fun _ => false) 1 (.pair .query .query) 0 = (3, 2)
    ∧ tmCost (fun _ => false) 1 (.pair .query .query) 0 = (1, 2) := by
  have h5 : evalB2 (fun _ => false) 5 1 (.pair .query .query) 0
      = some (Nat.pair 0 0, 2, 3) := by decide
  refine ⟨h5, by decide, ?_⟩
  · exact (evalB2_some_projection (fun _ => false) 1 (.pair .query .query)
      0 (Nat.pair 0 0) 2 3 (by decide)).1

/-! ## Replay from CandidateAttainShadow class 4 (attribution):
fuel/budget/clock/cost functions, and the loop divergence witness. -/

def fuelOf (p : OCode × Nat) : Nat := 2 ^ (codeSize p.1 + p.2 + 4)

def budgetOf (p : OCode × Nat) : Nat := fuelOf p + codeSize p.1 + 1

def clockFun (p : OCode × Nat) : Nat :=
  match evalB2 (fun _ => false) (budgetOf p) (fuelOf p) p.1 p.2 with
  | some (_, _, c) => c
  | none => budgetOf p

def costFun (O : Nat → Bool) (p : OCode × Nat) : Cost :=
  (clockFun p,
    match evalB2 O (budgetOf p) (fuelOf p) p.1 p.2 with
    | some (_, q, _) => q
    | none => 0)

/-- The item1 class-4 cost, projected: bits = empty-oracle consumed
clock (NOT the allotted fuel), actions = `tmCost` actions at the
allotted fuel `fuelOf p`. This is the exact correction-term form. -/
theorem costFun_eq_tmCost_snd (O : Nat → Bool) (p : OCode × Nat) :
    costFun O p = (clockFun p, (tmCost O (fuelOf p) p.1 p.2).2) := by
  unfold costFun
  congr 1
  have h := evalB2_proj_OEvalnQ O (budgetOf p) (fuelOf p) p.1 p.2 (by
    unfold budgetOf; omega)
  unfold tmCost
  cases h2 : evalB2 O (budgetOf p) (fuelOf p) p.1 p.2 with
  | none =>
    rw [h2] at h
    simp only [Option.map_none] at h
    rw [← h]
  | some r =>
    obtain ⟨y, q, cons⟩ := r
    rw [h2] at h
    simp [projPair] at h
    rw [← h]

/-- Empty-oracle form named in the task: query counts agree, bits
coordinates are consumed vs allotted. -/
theorem costFun_empty_projection (p : OCode × Nat) :
    (costFun (fun _ => false) p).2
      = (tmCost (fun _ => false) (fuelOf p) p.1 p.2).2
    ∧ (tmCost (fun _ => false) (fuelOf p) p.1 p.2).1 = fuelOf p
    ∧ (costFun (fun _ => false) p).1 = clockFun p := by
  refine ⟨by rw [costFun_eq_tmCost_snd], tmCost_fst _ _ _ _, rfl⟩

/-- The rfind loop code (replayed from CandidateAttainShadow):
empty-oracle consumed 4 against allotment 256. -/
def loopCode : OCode := .rfind' (.comp .query .right)

def loopPair : OCode × Nat := (loopCode, 0)

set_option maxRecDepth 100000 in
theorem loopClock : clockFun loopPair = 4 := by
  simp [clockFun, loopPair, loopCode, fuelOf, budgetOf, codeSize, evalB2]
  decide

/-- Divergence at the loop pair, kernel-checked: same empty-oracle
query count, bits 4 (consumed) vs 256 (allotted). -/
theorem loopPair_divergence :
    clockFun loopPair = 4 ∧ fuelOf loopPair = 256
    ∧ (costFun (fun _ => false) loopPair).1 = 4
    ∧ (tmCost (fun _ => false) (fuelOf loopPair) loopCode 0).1 = 256
    ∧ (costFun (fun _ => false) loopPair).2
      = (tmCost (fun _ => false) (fuelOf loopPair) loopCode 0).2 := by
  refine ⟨loopClock, by simp [fuelOf, loopPair, loopCode, codeSize],
    by rw [(costFun_empty_projection loopPair).2.2]; exact loopClock,
    by rw [tmCost_fst]; simp [fuelOf, loopPair, loopCode, codeSize],
    (costFun_empty_projection loopPair).1⟩


/-! ## Task B replay from CandidateAttainShadow class 3 (attribution)

Scoped cost model: runQ iterates stepAuxQ counting steps-to-halt
and queries; popChainTM pads steps (pop loop), chainStmt pads
queries (one step). tm2_attainable_breaking is not replayed: the
needed consequence tm2_attainable_pos is replayed-linear below and
the breaking form follows from it for halting (t>=1) pairs. -/

/-! ## Class 3: TM2-grade costs (steps to halt, queries).

Cost model defined here (scoped): `runQ` iterates `tmStepQ`
(instrumented TM2 steps from SlotIIAtom) counting queries and
steps-to-halt. Attainability = every oracle-attained halting
pair (t,q) is attained at the empty oracle by some machine/input
in exactly t steps. -/

def runQ (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool) :
    Nat → tm.Cfg → tm.Cfg × Nat × Nat
  | 0, cfg => (cfg, 0, 0)
  | fuel + 1, cfg =>
    match cfg with
    | ⟨none, _, _⟩ => (cfg, 0, 0)
    | ⟨some l, v, S⟩ =>
      let r := stepAuxQ O tm.queryAlpha (tm.m l) v S
      let rest := runQ tm O fuel r.1
      (rest.1, r.2 + rest.2.1, rest.2.2 + 1)

/-- Query chain: `q'` query nodes then halt, all in one TM2 step. -/
def chainStmt : Nat → Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2)
    (Fin 2) (Fin 2) 0
  | 0 => .halt
  | n + 1 => .query (fun v _ => v) (chainStmt n)

theorem stepAuxQ_chain (O : List Bool → Bool) :
    ∀ (q' : Nat) (v : Fin 2) (S : ∀ k : Fin 2, List (Fin 2)),
      stepAuxQ (K := Fin 2) (Γ := fun _ : Fin 2 => Fin 2) (Λ := Fin 2)
          (σ := Fin 2) (kq := 0) O fin2EquivBool (chainStmt q') v S
        = (⟨none, v, S⟩, q') := by
  intro q'
  induction q' with
  | zero =>
    intro v S
    simp [chainStmt, stepAuxQ]
  | succ q' ih =>
    intro v S
    simp [chainStmt, stepAuxQ, ih]

/-- Pop-loop statement at label 0: pop one symbol per step, else
goto the chain label 1. -/
def popStmt : Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2)
    (Fin 2) (Fin 2) 0 :=
  .peek 0 (fun _ o => if o.isSome then 1 else 0)
    (.branch (fun s => s = 1)
      (.pop 0 (fun _ _ => 0) (.goto (fun _ => 0)))
      (.goto (fun _ => 1)))

/-- Padding machine family: label 0 pops input symbols one per
step (0 queries), label 1 is the query chain. `main` selects the
entry label (0 for >=2 steps via input pops, 1 for 1 step). -/
def popChainTM (main : Fin 2) (q' : Nat) : Turing.BoolOracleFinTM2 where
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
  main := main
  σ := Fin 2
  σFin := inferInstance
  initialState := 0
  m := fun l => if l = 0 then popStmt else chainStmt q'

def popCfg (q' n : Nat) : (popChainTM 0 q').Cfg :=
  ⟨some (0 : Fin 2), (0 : Fin 2),
    fun k : Fin 2 => if k = 0 then List.replicate n (1 : Fin 2) else []⟩

theorem popChain_init (q' a : Nat) :
    (popChainTM 0 q').initList (List.replicate a (1 : Fin 2))
      = popCfg q' a := by
  simp [popChainTM, Turing.BoolOracleFinTM2.initList_def, popCfg]

theorem runQ_none_fuel (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool)
    (fuel : Nat) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    runQ tm O fuel ⟨none, v, S⟩ = (⟨none, v, S⟩, 0, 0) := by
  cases fuel <;> rfl

theorem stepAuxQ_pop_empty (O : List Bool → Bool)
    (S : ∀ k : Fin 2, List (Fin 2)) (hS : S 0 = []) :
    stepAuxQ (K := Fin 2) (Γ := fun _ : Fin 2 => Fin 2) (Λ := Fin 2)
        (σ := Fin 2) (kq := 0) O fin2EquivBool popStmt 0 S
      = (⟨some (1 : Fin 2), (0 : Fin 2), S⟩, 0) := by
  simp [popStmt, stepAuxQ, hS]

theorem stepAuxQ_pop_cons (O : List Bool → Bool) (x : Fin 2)
    (rest : List (Fin 2)) (S : ∀ k : Fin 2, List (Fin 2))
    (hS : S 0 = x :: rest) :
    stepAuxQ (K := Fin 2) (Γ := fun _ : Fin 2 => Fin 2) (Λ := Fin 2)
        (σ := Fin 2) (kq := 0) O fin2EquivBool popStmt 0 S
      = (⟨some (0 : Fin 2), (0 : Fin 2), Function.update S 0 rest⟩, 0) := by
  simp [popStmt, stepAuxQ, hS]

theorem update_popCfg_stacks (a : Nat) :
    Function.update
        (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
          else [])
        (0 : Fin 2) (List.replicate a (1 : Fin 2))
      = fun k : Fin 2 => if k = 0 then List.replicate a (1 : Fin 2)
          else [] := by
  funext k
  by_cases hk : k = 0
  · subst hk; simp [Function.update]
  · simp [Function.update, hk]

theorem runQ_pop_empty_step (q' : Nat) (O : List Bool → Bool) (fuel : Nat) :
    runQ (popChainTM 0 q') O (fuel + 1) (popCfg q' 0)
      = ((runQ (popChainTM 0 q') O fuel
            ⟨some (1 : Fin 2), (0 : Fin 2),
              fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else []⟩).1,
         (runQ (popChainTM 0 q') O fuel
            ⟨some (1 : Fin 2), (0 : Fin 2),
              fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else []⟩).2.1,
         (runQ (popChainTM 0 q') O fuel
            ⟨some (1 : Fin 2), (0 : Fin 2),
              fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else []⟩).2.2 + 1) := by
  have hm0 : (popChainTM 0 q').m (0 : Fin 2) = popStmt := by
    simp [popChainTM]
  have hqA : (popChainTM 0 q').queryAlpha = fin2EquivBool := rfl
  have hstep : stepAuxQ O (popChainTM 0 q').queryAlpha
        ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
        (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2) else [])
      = (⟨some (1 : Fin 2), (0 : Fin 2),
          fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
          else []⟩, 0) := by
    rw [hm0, hqA]
    exact stepAuxQ_pop_empty O
      (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2) else [])
      (by decide)
  calc runQ (popChainTM 0 q') O (fuel + 1) (popCfg q' 0)
      = ((runQ (popChainTM 0 q') O fuel
            (stepAuxQ O (popChainTM 0 q').queryAlpha
              ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
              (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
                else [])).1).1,
         (stepAuxQ O (popChainTM 0 q').queryAlpha
            ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
            (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else [])).2
          + (runQ (popChainTM 0 q') O fuel
              (stepAuxQ O (popChainTM 0 q').queryAlpha
                ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
                (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
                  else [])).1).2.1,
         (runQ (popChainTM 0 q') O fuel
            (stepAuxQ O (popChainTM 0 q').queryAlpha
              ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
              (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
                else [])).1).2.2 + 1) := rfl
    _ = _ := by rw [hstep]; simp

theorem runQ_pop_cons_step (q' : Nat) (O : List Bool → Bool)
    (fuel a : Nat) :
    runQ (popChainTM 0 q') O (fuel + 1) (popCfg q' (a + 1))
      = ((runQ (popChainTM 0 q') O fuel (popCfg q' a)).1,
         (runQ (popChainTM 0 q') O fuel (popCfg q' a)).2.1,
         (runQ (popChainTM 0 q') O fuel (popCfg q' a)).2.2 + 1) := by
  have hm0 : (popChainTM 0 q').m (0 : Fin 2) = popStmt := by
    simp [popChainTM]
  have hqA : (popChainTM 0 q').queryAlpha = fin2EquivBool := rfl
  have hcfg : (⟨some (0 : Fin 2), (0 : Fin 2),
        Function.update
          (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
            else [])
          (0 : Fin 2) (List.replicate a (1 : Fin 2))⟩ :
      (popChainTM 0 q').Cfg) = popCfg q' a :=
    congrArg (fun S => (⟨some (0 : Fin 2), (0 : Fin 2), S⟩ :
      (popChainTM 0 q').Cfg)) (update_popCfg_stacks a)
  have hstep : stepAuxQ O (popChainTM 0 q').queryAlpha
        ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
        (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
          else [])
      = (⟨some (0 : Fin 2), (0 : Fin 2),
          Function.update
            (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
              else [])
            (0 : Fin 2) (List.replicate a (1 : Fin 2))⟩, 0) := by
    rw [hm0, hqA]
    exact stepAuxQ_pop_cons O 1 _ _ (by exact List.replicate_succ)
  calc runQ (popChainTM 0 q') O (fuel + 1) (popCfg q' (a + 1))
      = ((runQ (popChainTM 0 q') O fuel
            (stepAuxQ O (popChainTM 0 q').queryAlpha
              ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
              (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
                else [])).1).1,
         (stepAuxQ O (popChainTM 0 q').queryAlpha
            ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
            (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
              else [])).2
          + (runQ (popChainTM 0 q') O fuel
              (stepAuxQ O (popChainTM 0 q').queryAlpha
                ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
                (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
                  else [])).1).2.1,
         (runQ (popChainTM 0 q') O fuel
            (stepAuxQ O (popChainTM 0 q').queryAlpha
              ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
              (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
                else [])).1).2.2 + 1) := rfl
    _ = _ := by rw [hstep, hcfg]; simp

theorem runQ_chain_step (main : Fin 2) (q' : Nat) (O : List Bool → Bool)
    (fuel : Nat) (S : ∀ k : Fin 2, List (Fin 2)) :
    runQ (popChainTM main q') O (fuel + 1)
        ⟨some (1 : Fin 2), (0 : Fin 2), S⟩
      = ((runQ (popChainTM main q') O fuel ⟨none, (0 : Fin 2), S⟩).1,
         q' + (runQ (popChainTM main q') O fuel ⟨none, (0 : Fin 2), S⟩).2.1,
         (runQ (popChainTM main q') O fuel ⟨none, (0 : Fin 2), S⟩).2.2 + 1) := by
  have hm1 : (popChainTM main q').m (1 : Fin 2) = chainStmt q' := by
    simp [popChainTM]
  have hqA : (popChainTM main q').queryAlpha = fin2EquivBool := rfl
  have hstep : stepAuxQ O (popChainTM main q').queryAlpha
        ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S
      = (⟨none, (0 : Fin 2), S⟩, q') := by
    rw [hm1, hqA]
    exact stepAuxQ_chain O q' (0 : Fin 2) S
  calc runQ (popChainTM main q') O (fuel + 1)
        ⟨some (1 : Fin 2), (0 : Fin 2), S⟩
      = ((runQ (popChainTM main q') O fuel
            (stepAuxQ O (popChainTM main q').queryAlpha
              ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S).1).1,
         (stepAuxQ O (popChainTM main q').queryAlpha
            ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S).2
          + (runQ (popChainTM main q') O fuel
              (stepAuxQ O (popChainTM main q').queryAlpha
                ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S).1).2.1,
         (runQ (popChainTM main q') O fuel
            (stepAuxQ O (popChainTM main q').queryAlpha
              ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S).1).2.2 + 1) := rfl
    _ = _ := by rw [hstep]

/-- One-step-at-a-time pop phase, by induction on input length:
`a` pops + 1 goto step + 1 chain step = a+2 steps, q' queries. -/
theorem popChain_run (O : List Bool → Bool) :
    ∀ (q' a : Nat),
      runQ (popChainTM 0 q') O (a + 2) (popCfg q' a)
        = (⟨none, (0 : Fin 2),
            fun k : Fin 2 => if k = (0 : Fin 2) then ([] : List (Fin 2))
            else []⟩, q', a + 2) := by
  intro q' a
  induction a with
  | zero =>
    show runQ (popChainTM 0 q') O (1 + 1) (popCfg q' 0) = _
    have h1 := runQ_pop_empty_step q' O 1
    have h2 : runQ (popChainTM 0 q') O 1
          ⟨some (1 : Fin 2), (0 : Fin 2),
            fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
            else []⟩
        = (⟨none, (0 : Fin 2),
            fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
            else []⟩, q', 1) :=
      (runQ_chain_step 0 q' O 0
        (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2) else [])).trans
        (congrArg (fun r => (r.1, q' + r.2.1, r.2.2 + 1))
          (runQ_none_fuel (popChainTM 0 q') O 0 (0 : Fin 2)
            (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else [])))
    exact h1.trans (congrArg (fun r => (r.1, r.2.1, r.2.2 + 1)) h2)
  | succ a ih =>
    show runQ (popChainTM 0 q') O ((a + 2) + 1) (popCfg q' (a + 1)) = _
    rw [runQ_pop_cons_step, ih]

/-- Chain-entry machine (main = chain label): q' queries in
exactly 1 step at any oracle. -/
theorem chain_run (O : List Bool → Bool) (q' : Nat) :
    ∃ cfg', runQ (popChainTM 1 q') O 1
        ((popChainTM 1 q').initList []) = (cfg', q', 1) ∧ cfg'.1 = none := by
  refine ⟨⟨none, (0 : Fin 2), fun k : Fin 2 => []⟩, ?_, rfl⟩
  have hinit : (popChainTM 1 q').initList []
      = ⟨some (1 : Fin 2), (0 : Fin 2), fun k : Fin 2 => []⟩ := by
    simp [popChainTM, Turing.BoolOracleFinTM2.initList_def]
  rw [hinit]
  exact (runQ_chain_step 1 q' O 0 (fun k : Fin 2 => [])).trans
    (congrArg (fun r => (r.1, q' + r.2.1, r.2.2 + 1))
      (runQ_none_fuel (popChainTM 1 q') O 0 (0 : Fin 2)
        (fun k : Fin 2 => [])))

/-- TM2 attainability for breaking pairs (A4' at TM2 grade):
every oracle-attained halting (steps, queries) pair is attained
at the empty oracle, by the pop/chain padding machines. -/
theorem tm2_attainable_breaking :
    ∀ (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool)
      (L : List (tm.Γ tm.k₀)) (t q' : Nat) (cfg : tm.Cfg),
      runQ tm O t (tm.initList L) = (cfg, q', t) → cfg.1 = none →
      ∃ (tm' : Turing.BoolOracleFinTM2) (L' : List (tm'.Γ tm'.k₀))
        (cfg' : tm'.Cfg),
        runQ tm' (fun _ => false) t (tm'.initList L') = (cfg', q', t)
        ∧ cfg'.1 = none := by
  intro tm O L t q' cfg hrun hhalt
  cases t with
  | zero =>
    simp only [runQ, Prod.mk.injEq] at hrun
    obtain ⟨h1, -, -⟩ := hrun
    rw [← h1] at hhalt
    simp [Turing.BoolOracleFinTM2.initList_def] at hhalt
  | succ t =>
    cases t with
    | zero =>
      obtain ⟨cfg', h1, h2⟩ := chain_run (fun _ => false) q'
      exact ⟨popChainTM 1 q', [], cfg', h1, h2⟩
    | succ a =>
      refine ⟨popChainTM 0 q', List.replicate a (1 : Fin 2),
        ⟨none, (0 : Fin 2),
          fun k : Fin 2 => if k = (0 : Fin 2) then ([] : List (Fin 2))
          else []⟩, ?_, rfl⟩
      rw [popChain_init]
      exact popChain_run (fun _ => false) q' a

/-- Full TM2 attainability for t >= 1 (every query count). -/
theorem tm2_attainable_pos :
    ∀ (t q' : Nat), 1 ≤ t →
      ∃ (tm' : Turing.BoolOracleFinTM2) (L' : List (tm'.Γ tm'.k₀))
        (cfg' : tm'.Cfg),
        runQ tm' (fun _ => false) t (tm'.initList L') = (cfg', q', t)
        ∧ cfg'.1 = none := by
  intro t q' ht
  cases t with
  | zero => omega
  | succ t =>
    cases t with
    | zero =>
      obtain ⟨cfg', h1, h2⟩ := chain_run (fun _ => false) q'
      exact ⟨popChainTM 1 q', [], cfg', h1, h2⟩
    | succ a =>
      refine ⟨popChainTM 0 q', List.replicate a (1 : Fin 2),
        ⟨none, (0 : Fin 2),
          fun k : Fin 2 => if k = (0 : Fin 2) then ([] : List (Fin 2))
          else []⟩, ?_, rfl⟩
      rw [popChain_init]
      exact popChain_run (fun _ => false) q' a

/-! ## Task B (new): TM2-grade slot structure and impossibility

`Alg2` is the honest TM2 algorithm type: a machine paired with its
input stack contents (`List (tm.Γ tm.k₀)`, the `initList` input).
Cost convention 1 (cap sentinel, the structure below): run `runQ`
for at most `fuel` steps; cost = (steps taken, queries counted by
`stepAuxQ`). Non-halting within the cap costs `(fuel, queries-so-far)`
-- defined for ALL machines, total and computable. Convention 2
(halt-only sentinel, `TM2BarrierSlot2H` below): cost = (t, q) if the
machine halts in exactly `t` steps with `q` queries, else `(0, 0)`.
Both are proved empty; the pump machines halt, so their cost is the
true steps-to-halt under either convention. -/

structure Alg2 where
  tm : Turing.BoolOracleFinTM2
  L : List (tm.Γ tm.k₀)

def tm2Cost (O : List Bool → Bool) (cap : Nat) (p : Alg2) : Cost :=
  let r := runQ p.1 O cap (p.1.initList p.2)
  (r.2.2, r.2.1)

theorem tm2Cost_zero_cap (O : List Bool → Bool) (p : Alg2) :
    tm2Cost O 0 p = (0, 0) := rfl

theorem runQ_steps_le (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool) :
    ∀ (fuel : Nat) (cfg : tm.Cfg), (runQ tm O fuel cfg).2.2 ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro cfg
    simp [runQ]
  | succ fuel ih =>
    intro cfg
    cases cfg with
    | mk l v S =>
      cases l with
      | none => simp [runQ]
      | some l =>
        have h := ih (stepAuxQ O tm.queryAlpha (tm.m l) v S).1
        simp only [runQ]
        omega

theorem tm2Cost_steps_le (O : List Bool → Bool) (cap : Nat) (p : Alg2) :
    (tm2Cost O cap p).1 ≤ cap :=
  runQ_steps_le p.1 O cap (p.1.initList p.2)

theorem initList_label_some (tm : Turing.BoolOracleFinTM2)
    (L : List (tm.Γ tm.k₀)) :
    (tm.initList L).1 = some tm.main := by
  simp [Turing.BoolOracleFinTM2.initList_def]

theorem tm2Cost_steps_pos (O : List Bool → Bool) {cap : Nat} (hcap : 1 ≤ cap)
    (p : Alg2) :
    1 ≤ (tm2Cost O cap p).1 := by
  cases cap with
  | zero => omega
  | succ k =>
    unfold tm2Cost
    cases hcfg : p.1.initList p.2 with
    | mk l v S =>
      have hl : l = some p.1.main := by
        have h := initList_label_some p.1 p.2
        rw [hcfg] at h
        exact h
      cases hl
      simp only [runQ]
      omega

/-- Halting runs are stable under extra fuel: once halted (label
`none`), more steps change neither configuration, queries, nor the
step count. -/
theorem runQ_halt_stable (tm : Turing.BoolOracleFinTM2)
    (O : List Bool → Bool) :
    ∀ (t d : Nat) (cfg0 cfg' : tm.Cfg) (q : Nat),
      runQ tm O t cfg0 = (cfg', q, t) → cfg'.1 = none →
      runQ tm O (t + d) cfg0 = (cfg', q, t) := by
  intro t
  induction t with
  | zero =>
    intro d cfg0 cfg' q hrun hhalt
    simp only [runQ, Prod.mk.injEq] at hrun
    obtain ⟨h1, h2, -⟩ := hrun
    subst h1
    subst h2
    cases cfg0 with
    | mk l v S =>
      cases l with
      | none => simpa using runQ_none_fuel tm O d v S
      | some l => simp at hhalt
  | succ t ih =>
    intro d cfg0 cfg' q hrun hhalt
    cases cfg0 with
    | mk l v S =>
      cases l with
      | none =>
        have h := congrArg (fun r : tm.Cfg × Nat × Nat => r.2.2) hrun
        simp [runQ] at h
      | some l =>
        cases hr : stepAuxQ O tm.queryAlpha (tm.m l) v S with
        | mk cfg1 q1 =>
          obtain ⟨hc, hqq, hte⟩ :
              (runQ tm O t cfg1).1 = cfg'
                ∧ q1 + (runQ tm O t cfg1).2.1 = q
                ∧ (runQ tm O t cfg1).2.2 + 1 = t + 1 := by
            have h := hrun
            simp only [runQ, hr, Prod.mk.injEq] at h
            exact ⟨h.1, h.2.1, h.2.2⟩
          have hrest : runQ tm O t cfg1 = (cfg', q - q1, t) :=
            Prod.ext hc (Prod.ext
              (by show (runQ tm O t cfg1).2.1 = q - q1; omega)
              (by show (runQ tm O t cfg1).2.2 = t; omega))
          have hstab := ih d cfg1 cfg' (q - q1) hrest hhalt
          have htd : t + 1 + d = (t + d) + 1 := by omega
          rw [htd]
          simp only [runQ, hr]
          rw [hstab]
          show (cfg', q1 + (q - q1), t + 1) = (cfg', q, t + 1)
          have hqle : q1 ≤ q := by omega
          rw [Nat.add_sub_cancel' hqle]

theorem tm2Cost_of_halting {tm : Turing.BoolOracleFinTM2}
    {O : List Bool → Bool} {L : List (tm.Γ tm.k₀)} {t q cap : Nat}
    {cfg : tm.Cfg}
    (hrun : runQ tm O t (tm.initList L) = (cfg, q, t))
    (hhalt : cfg.1 = none) (hle : t ≤ cap) :
    tm2Cost O cap ⟨tm, L⟩ = (t, q) := by
  unfold tm2Cost
  have hstab := runQ_halt_stable tm O t (cap - t) (tm.initList L) cfg q
    hrun hhalt
  rw [show t + (cap - t) = cap by omega] at hstab
  rw [hstab]

theorem runQ_halts_unique_data {tm : Turing.BoolOracleFinTM2}
    {O : List Bool → Bool} {L : List (tm.Γ tm.k₀)}
    {t1 t2 q1 q2 : Nat} {cfg1 cfg2 : tm.Cfg}
    (h1 : runQ tm O t1 (tm.initList L) = (cfg1, q1, t1))
    (hh1 : cfg1.1 = none)
    (h2 : runQ tm O t2 (tm.initList L) = (cfg2, q2, t2))
    (hh2 : cfg2.1 = none) :
    t1 = t2 ∧ q1 = q2 ∧ cfg1 = cfg2 := by
  cases le_total t1 t2 with
  | inl hle =>
    have hs := runQ_halt_stable tm O t1 (t2 - t1) (tm.initList L) cfg1 q1
      h1 hh1
    rw [show t1 + (t2 - t1) = t2 by omega] at hs
    rw [h2] at hs
    simp only [Prod.mk.injEq] at hs
    exact ⟨hs.2.2.symm, hs.2.1.symm, hs.1.symm⟩
  | inr hle =>
    have hs := runQ_halt_stable tm O t2 (t1 - t2) (tm.initList L) cfg2 q2
      h2 hh2
    rw [show t2 + (t1 - t2) = t1 by omega] at hs
    rw [h1] at hs
    simp only [Prod.mk.injEq] at hs
    exact ⟨hs.2.2, hs.2.1, hs.1⟩

/-- Halting at time `t` under `runQ` (scoped replay model). -/
def TM2HaltsAt (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool)
    (L : List (tm.Γ tm.k₀)) (t : Nat) : Prop :=
  ∃ q cfg, runQ tm O t (tm.initList L) = (cfg, q, t) ∧ cfg.1 = none

theorem TM2HaltsAt_pos {tm : Turing.BoolOracleFinTM2}
    {O : List Bool → Bool} {L : List (tm.Γ tm.k₀)} {t : Nat}
    (h : TM2HaltsAt tm O L t) :
    1 ≤ t := by
  cases t with
  | zero =>
    obtain ⟨q, cfg, hrun, hhalt⟩ := h
    simp only [runQ, Prod.mk.injEq] at hrun
    rw [← hrun.1] at hhalt
    rw [initList_label_some] at hhalt
    simp at hhalt
  | succ t => omega

/-- Convention 2 cost existence spec: every machine/input has a
cost, either its halting pair or the `(0, 0)` non-halting sentinel.
Uniqueness of the halting pair is `runQ_halts_unique_data`. -/
theorem tm2CostH_exists (O : List Bool → Bool) (p : Alg2) :
    ∃ c : Cost,
      (∃ t q cfg, runQ p.1 O t (p.1.initList p.2) = (cfg, q, t)
        ∧ cfg.1 = none ∧ c = (t, q))
      ∨ (c = (0, 0) ∧ ¬ ∃ t, TM2HaltsAt p.1 O p.2 t) := by
  by_cases hex : ∃ t, TM2HaltsAt p.1 O p.2 t
  · obtain ⟨t, q, cfg, hrun, hhalt⟩ := hex
    exact ⟨(t, q), Or.inl ⟨t, q, cfg, hrun, hhalt, rfl⟩⟩
  · exact ⟨(0, 0), Or.inr ⟨rfl, hex⟩⟩

/-- Convention 2 cost: halting time/queries if the machine halts,
`(0, 0)` sentinel if it never halts. Total on all machines
(noncomputable choice, pinned by `tm2CostH_exists` +
`runQ_halts_unique_data`). -/
noncomputable def tm2CostH (O : List Bool → Bool) (p : Alg2) : Cost :=
  Classical.choose (tm2CostH_exists O p)

theorem tm2CostH_spec (O : List Bool → Bool) (p : Alg2) :
    (∃ t q cfg, runQ p.1 O t (p.1.initList p.2) = (cfg, q, t)
      ∧ cfg.1 = none ∧ tm2CostH O p = (t, q))
    ∨ (tm2CostH O p = (0, 0) ∧ ¬ ∃ t, TM2HaltsAt p.1 O p.2 t) :=
  Classical.choose_spec (tm2CostH_exists O p)

theorem tm2CostH_of_halting {tm : Turing.BoolOracleFinTM2}
    {O : List Bool → Bool} {L : List (tm.Γ tm.k₀)} {t q : Nat}
    {cfg : tm.Cfg}
    (hrun : runQ tm O t (tm.initList L) = (cfg, q, t))
    (hhalt : cfg.1 = none) :
    tm2CostH O ⟨tm, L⟩ = (t, q) := by
  cases tm2CostH_spec O ⟨tm, L⟩ with
  | inl h =>
    obtain ⟨t', q', cfg', hrun', hhalt', hc⟩ := h
    obtain ⟨ht, hq, -⟩ := runQ_halts_unique_data hrun hhalt hrun' hhalt'
    rw [hc, ← ht, ← hq]
  | inr h =>
    exact absurd ⟨t, q, cfg, hrun, hhalt⟩ h.2

theorem tm2CostH_of_nonhalting {tm : Turing.BoolOracleFinTM2}
    {O : List Bool → Bool} {L : List (tm.Γ tm.k₀)}
    (h : ¬ ∃ t, TM2HaltsAt tm O L t) :
    tm2CostH O ⟨tm, L⟩ = (0, 0) := by
  cases tm2CostH_spec O ⟨tm, L⟩ with
  | inl h' =>
    obtain ⟨t', q', cfg', hrun', hhalt', -⟩ := h'
    exact absurd ⟨t', q', cfg', hrun', hhalt'⟩ h
  | inr h' => exact h'.1

/-- The never-halting loop machine (goto self at label 0): the
`(0, 0)` sentinel under convention 2 is attained at the empty
oracle, so the halt-only convention does not open a spectrum gap. -/
def loopTM : Turing.BoolOracleFinTM2 where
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
  σ := Fin 2
  σFin := inferInstance
  initialState := 0
  m := fun _ => .goto (fun _ => 0)

theorem runQ_loopTM_some_cfg (O : List Bool → Bool) :
    ∀ (fuel : Nat) (cfg : loopTM.Cfg), cfg.1 = some loopTM.main →
      (runQ loopTM O fuel cfg).1.1 = some loopTM.main := by
  intro fuel
  induction fuel with
  | zero =>
    intro cfg hcfg
    exact hcfg
  | succ fuel ih =>
    intro cfg hcfg
    cases cfg with
    | mk l v S =>
      have hl : l = some loopTM.main := hcfg
      cases hl
      have hstep : stepAuxQ O loopTM.queryAlpha (loopTM.m loopTM.main) v S
          = (⟨some loopTM.main, v, S⟩, 0) := by
        simp [loopTM, stepAuxQ]
      have hrun : runQ loopTM O (fuel + 1) ⟨some loopTM.main, v, S⟩
          = ((runQ loopTM O fuel ⟨some loopTM.main, v, S⟩).1,
             (runQ loopTM O fuel ⟨some loopTM.main, v, S⟩).2.1,
             (runQ loopTM O fuel ⟨some loopTM.main, v, S⟩).2.2 + 1) := by
        simp [runQ, hstep]
      have hcong := congrArg (fun r : loopTM.Cfg × Nat × Nat => r.1.1) hrun
      exact hcong.trans (ih _ rfl)

theorem loopTM_not_halting (O : List Bool → Bool)
    (L : List (loopTM.Γ loopTM.k₀)) (t : Nat) :
    ¬ TM2HaltsAt loopTM O L t := by
  rintro ⟨q, cfg, hrun, hhalt⟩
  have h3 := congrArg (fun r : loopTM.Cfg × Nat × Nat => r.1.1) hrun
  have h4 := runQ_loopTM_some_cfg O t (loopTM.initList L)
    (initList_label_some loopTM L)
  rw [h4] at h3
  rw [hhalt] at h3
  simp at h3

/-! ### The invented TM2 slot structures (INVENTED, R2 repair)

Mirror `TMBarrierSlot` field for field, with `Alg2`, the TM2 oracle
`List Bool → Bool`, and `tm2Cost`. One deliberate omission, named:
`costA_bool` has no literal analogue because the TM2 Boolean oracle
does not range over `Alg2`; `algCost` is kept as in `TMCodeSlot`
(a stipulated algebraic-access behavior function, with `breakAlg`
as its barrier field). -/

structure TM2Slot2 where
  fuel : Nat
  oracleCost : (List Bool → Bool) → Alg2 → Cost
  algCost : (Alg2 → Int) → Alg2 → Cost
  Qb : Cost → Bool
  f : Cost
  tm_consistent : ∀ (O : List Bool → Bool) (p : Alg2),
    oracleCost O p = tm2Cost O fuel p
  universalProofTM2 : ∀ p, Qb (oracleCost (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_algs : ∃ A B : Alg2, A ≠ B
  cost_nonconstant : ∃ A B : Alg2,
    oracleCost (fun _ => false) A ≠ oracleCost (fun _ => false) B

structure TM2BarrierSlot2 extends TM2Slot2 where
  breakRel : ∃ (O : List Bool → Bool) (p : Alg2),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : Alg2 → Int) (p : Alg2),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-- The §12-style package, conditional on a slot (which the next
theorem shows cannot exist): universal verdict over all
machine/input pairs at the empty oracle, cheap violator, both
breaks, bounded violators. -/
theorem tm2BarrierSlot2_all (C : TM2BarrierSlot2) :
    (∀ p, C.Qb (C.oracleCost (fun _ => false) p) = true)
      ∧ C.Qb C.f = false ∧ bits C.f ≤ 1 ∧ actions C.f ≤ 1
      ∧ (∃ (O : List Bool → Bool) (p : Alg2),
          C.Qb (C.oracleCost O p) = false)
      ∧ (∃ (Atild : Alg2 → Int) (p : Alg2),
          C.Qb (C.algCost Atild p) = false)
      ∧ (∃ N : Nat, ∀ c : Cost, N ≤ bits c + actions c → C.Qb c = true) :=
  ⟨C.universalProofTM2, C.hf_notQ, C.hf_cheap.1, C.hf_cheap.2,
   C.breakRel, by obtain ⟨Atild, p, -, h⟩ := C.breakAlg; exact ⟨Atild, p, h⟩,
   C.boundedViolators⟩

/-- TM2-grade impossibility, cap-sentinel convention: the replayed
`tm2_attainable_pos` pump machines (halt in exactly `t` steps with
any query count `q'`, at the empty oracle) collide `universalProofTM2`
with `breakRel` at the breaking pair `(t, q')`. At fuel 0 every cost
is `(0, 0)`, contradicting `cost_nonconstant` (the `no_tmBarrierSlot`
shape). Scoped to this invented structure, not to slot (ii) in
general; no filler existence is claimed. -/
theorem no_tm2BarrierSlot2 : ¬ Nonempty TM2BarrierSlot2 := by
  rintro ⟨C⟩
  cases hfuel : C.fuel with
  | zero =>
    obtain ⟨A, B, hne⟩ := C.cost_nonconstant
    apply hne
    have hA : C.oracleCost (fun _ => false) A = (0, 0) := by
      rw [C.tm_consistent, hfuel]
      exact tm2Cost_zero_cap _ _
    have hB : C.oracleCost (fun _ => false) B = (0, 0) := by
      rw [C.tm_consistent, hfuel]
      exact tm2Cost_zero_cap _ _
    rw [hA, hB]
  | succ k =>
    obtain ⟨O, p, hbreak⟩ := C.breakRel
    rw [C.tm_consistent, hfuel] at hbreak
    set t := (tm2Cost O (k + 1) p).1 with ht_def
    set q' := (tm2Cost O (k + 1) p).2 with hq_def
    have htpos : 1 ≤ t := tm2Cost_steps_pos O (by omega) p
    have htle : t ≤ k + 1 := tm2Cost_steps_le O (k + 1) p
    obtain ⟨tm', L', cfg', hrun', hhalt'⟩ := tm2_attainable_pos t q' htpos
    have huniv := C.universalProofTM2 ⟨tm', L'⟩
    rw [C.tm_consistent, hfuel] at huniv
    rw [tm2Cost_of_halting hrun' hhalt' htle] at huniv
    have hpair : tm2Cost O (k + 1) p = (t, q') := rfl
    rw [hpair] at hbreak
    rw [huniv] at hbreak
    exact Bool.noConfusion hbreak

/-! ### Convention 2 slot: halt-only `(0, 0)` sentinel -/

structure TM2Slot2H where
  oracleCost : (List Bool → Bool) → Alg2 → Cost
  algCost : (Alg2 → Int) → Alg2 → Cost
  Qb : Cost → Bool
  f : Cost
  tm_consistentH : ∀ (O : List Bool → Bool) (p : Alg2),
    oracleCost O p = tm2CostH O p
  universalProofTM2 : ∀ p, Qb (oracleCost (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_algs : ∃ A B : Alg2, A ≠ B
  cost_nonconstant : ∃ A B : Alg2,
    oracleCost (fun _ => false) A ≠ oracleCost (fun _ => false) B

structure TM2BarrierSlot2H extends TM2Slot2H where
  breakRel : ∃ (O : List Bool → Bool) (p : Alg2),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : Alg2 → Int) (p : Alg2),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-- TM2-grade impossibility, halt-only convention: a halting break
`(t, q)` with `t ≥ 1` is attained at the empty oracle by the pump
machines; a non-halting break costs `(0, 0)`, attained at the empty
oracle by `loopTM`. No fuel-0 degenerate case arises, and no
spectrum gap opens at either convention. -/
theorem no_tm2BarrierSlot2H : ¬ Nonempty TM2BarrierSlot2H := by
  rintro ⟨C⟩
  obtain ⟨O, p, hbreak⟩ := C.breakRel
  rw [C.tm_consistentH] at hbreak
  cases p with
  | mk tm L =>
    by_cases hex : ∃ t, TM2HaltsAt tm O L t
    · obtain ⟨t, ht⟩ := hex
      obtain ⟨q, cfg, hrun, hhalt⟩ := ht
      have htpos : 1 ≤ t := TM2HaltsAt_pos ⟨q, cfg, hrun, hhalt⟩
      obtain ⟨tm', L', cfg', hrun', hhalt'⟩ := tm2_attainable_pos t q htpos
      have huniv := C.universalProofTM2 ⟨tm', L'⟩
      rw [C.tm_consistentH] at huniv
      rw [tm2CostH_of_halting hrun' hhalt'] at huniv
      rw [tm2CostH_of_halting hrun hhalt] at hbreak
      rw [huniv] at hbreak
      exact Bool.noConfusion hbreak
    · have hcostp : tm2CostH O ⟨tm, L⟩ = (0, 0) :=
        tm2CostH_of_nonhalting hex
      have hloop : ¬ ∃ t, TM2HaltsAt loopTM (fun _ => false)
          ([] : List (loopTM.Γ loopTM.k₀)) t := by
        rintro ⟨t, ht⟩
        exact loopTM_not_halting _ _ t ht
      have hcostl : tm2CostH (fun _ => false)
          (⟨loopTM, ([] : List (loopTM.Γ loopTM.k₀))⟩ : Alg2) = (0, 0) :=
        tm2CostH_of_nonhalting hloop
      have huniv := C.universalProofTM2
        (⟨loopTM, ([] : List (loopTM.Γ loopTM.k₀))⟩ : Alg2)
      rw [C.tm_consistentH] at huniv
      rw [hcostl] at huniv
      rw [hcostp] at hbreak
      rw [huniv] at hbreak
      exact Bool.noConfusion hbreak

#print axioms evalB2_proj_evalB
#print axioms evalB2_proj_OEvalnQ
#print axioms costB2_snd_eq_tmCost_snd
#print axioms evalB2_some_projection
#print axioms evalB2_none_projection
#print axioms consumed_gt_fuel_witness
#print axioms costFun_eq_tmCost_snd
#print axioms costFun_empty_projection
#print axioms loopPair_divergence
#print axioms tm2_attainable_pos
#print axioms runQ_halt_stable
#print axioms runQ_halts_unique_data
#print axioms tm2Cost_of_halting
#print axioms tm2CostH_of_halting
#print axioms tm2CostH_of_nonhalting
#print axioms loopTM_not_halting
#print axioms tm2BarrierSlot2_all
#print axioms no_tm2BarrierSlot2
#print axioms no_tm2BarrierSlot2H

end TM2SlotShadow
