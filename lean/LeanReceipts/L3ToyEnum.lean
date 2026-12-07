import LeanReceipts.Statement
import LeanReceipts.CircuitSubstrate

/-!
# L3ToyEnum — the crossing-toy instance's enumeration layer

THE DESIGN (watson_l3toy_ruling.md): the A→Boolean crossing's toy instance's first
layer — the size-exact enumeration of LCirc's circuit catalog CONSTRUCTED IN LEAN (the
fuel-lex form: the toy's own parseLenF pattern — the fuel strictly decreases, the
size rides along), the resistance scan over it, and the membership lemmas (the scan's
own bridge to the ∀-quantifier).

GROUND TRUTH (l3toy_ground.py, BEFORE the Lean): the size-exact counts — size-1: 10
(the 8 input wires + the two constants), size-2: 210, size-3: 8,610 (cumulative ≤3:
8,830 scanned); the resistance scan: 0 refuter hits (NO size-≤3 circuit correct on
Cert5's 10 rows — the SAT-column unrealized); the size-4 count 441,210 (the named
scale boundary).

THE ENUMERATION: `allE fuel k` = all LCirc circuits of size exactly k, with the
fuel = the recursion-depth budget (the lex measure (fuel, k): the recursive calls
keep the fuel and decrease the size, so the first component's decrease proves every
goal). `allLE fuel k` = the cumulative list (the sizes ≤ k at the fuel budget). The
membership lemmas: `mem_allE` (the exact form) and `mem_allLE` (the cumulative).

THE SCAN: `(allLE 64 8).all (fun C => ∃ a ∈ Cert5, l3Eval C a ≠ satOfBits a) = true`
— the resistance datum's decided form (the pre-registered refuter: a size-≤3 circuit
correct on Cert5 would make this scan FALSE — the datum banks as the negative).

DECIDE-COST MAP: the scan's decide over the enumerated circuits × 10 rows × the
circuit's eval ≈ a few M evals — minutes, NO chunking. The membership lemmas: no
decides. The b-growth boundary: the size-4 count 441,210 — the named scale limit.

NO P=NP OR P!=NP CLAIM. The filters remain filters. Circle.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The size-1 circuits: the 8 input wires of the toy's n=8 window plus the two
constants. -/
def l3Atoms : List LCirc :=
  (List.range 8).map (fun i => LCirc.vz i) ++ [LCirc.tt, LCirc.ff]

/-- The circuit size is at least 1 (the atoms' positivity — the enumeration's
case-tree's impossibility closures). -/
theorem l3Size_pos (c : LCirc) : 1 ≤ l3Size c := by
  cases c <;> simp only [l3Size] <;> omega

/-- The size-EXACT enumeration: all circuits of size exactly k (the fuel = the
recursion-depth budget; the lex measure (fuel, k) — the recursive calls keep the
fuel and decrease the size). -/
def allE : Nat → Nat → List LCirc
  | 0, _ => []
  | _ + 1, 0 => []
  | _ + 1, 1 => l3Atoms
  | fuel + 1, k + 2 =>
      (allE fuel (k + 1)).map (fun c => LCirc.ng c) ++
      (List.range (k + 2)).flatMap (fun i =>
        (allE fuel i).flatMap (fun c1 =>
          (allE fuel (k + 1 - i)).map (fun c2 => LCirc.cj c1 c2))) ++
      (List.range (k + 2)).flatMap (fun i =>
        (allE fuel i).flatMap (fun c1 =>
          (allE fuel (k + 1 - i)).map (fun c2 => LCirc.ds c1 c2)))
termination_by fuel k => (fuel, k)
decreasing_by all_goals (first | omega | simp [Prod.lex] <;> omega)

/-- The CUMULATIVE enumeration: all circuits of size at most k (the fuel budget). -/
def allLE : Nat → Nat → List LCirc
  | 0, _ => []
  | fuel + 1, k => allLE fuel (k - 1) ++ allE fuel k

/-! ### The membership lemma (the exact form) -/

/-- Every circuit of size exactly k is enumerated by `allE fuel k` (the fuel ≥ the
depth: the honest bound is the fuel ≥ k). -/
theorem mem_allE : ∀ (fuel : Nat) (k : Nat) (C : LCirc), l3Size C = k →
    k ≤ fuel → C ∈ allE fuel k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k C h hk
    have hk0 : k = 0 := by omega
    subst hk0
    cases C <;> simp [l3Size] at h
  | succ fuel ih =>
    intro k C h hk
    cases k with
    | zero =>
      -- l3Size C = 0 impossible
      cases C <;> simp [l3Size] at h
    | succ k' =>
      cases k' with
      | zero =>
        -- k = 1: the size-1 circuits
        cases C with
        | vz i =>
          simp only [allE]
          exact List.mem_append.mpr (Or.inl (by simp [l3Atoms]))
        | tt =>
          simp only [allE]
          exact List.mem_append.mpr (Or.inl (by simp [l3Atoms]))
        | ff =>
          simp only [allE]
          exact List.mem_append.mpr (Or.inl (by simp [l3Atoms]))
        | ng c => simp only [l3Size] at h; omega
        | cj c d => simp only [l3Size] at h; omega
        | ds c d => simp only [l3Size] at h; omega
      | succ k'' =>
        -- k = k'' + 2: the size-exact circuits via the third arm
        cases C with
        | vz i => simp only [l3Size] at h; omega
        | tt => simp only [l3Size] at h; omega
        | ff => simp only [l3Size] at h; omega
        | ng c =>
          have hsize : l3Size c = k'' + 1 := by simp only [l3Size] at h; omega
          have hlen : k'' + 1 ≤ fuel := by omega
          have hc : c ∈ allE fuel (k'' + 1) := ih (k'' + 1) c hsize hlen
          rw [allE]
          exact List.mem_append.mpr (Or.inl (by simp [hc]))
        | cj c d =>
          have hsum : l3Size c + l3Size d + 1 = k'' + 2 := by
            simp only [l3Size] at h; omega
          have heq : l3Size d = k'' + 1 - l3Size c := by omega
          have hle : k'' + 1 - l3Size c ≤ fuel := by omega
          have hc : c ∈ allE fuel (l3Size c) := ih (l3Size c) c rfl (by omega)
          have hd : d ∈ allE fuel (k'' + 1 - l3Size c) :=
            ih (k'' + 1 - l3Size c) d heq hle
          rw [allE]
          exact Or.inr (List.mem_flatMap.mpr ⟨l3Size c,
            List.mem_range.mpr (by omega),
            List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d, hd, rfl⟩⟩⟩)
        | ds c d =>
          have hsum : l3Size c + l3Size d + 1 = k'' + 2 := by
            simp only [l3Size] at h; omega
          have heq : l3Size d = k'' + 1 - l3Size c := by omega
          have hle : k'' + 1 - l3Size c ≤ fuel := by omega
          have hc : c ∈ allE fuel (l3Size c) := ih (l3Size c) c rfl (by omega)
          have hd : d ∈ allE fuel (k'' + 1 - l3Size c) :=
            ih (k'' + 1 - l3Size c) d heq hle
          rw [allE]
          exact Or.inr (Or.inr (List.mem_flatMap.mpr ⟨l3Size c,
            List.mem_range.mpr (by omega),
            List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨d, hd, rfl⟩⟩⟩))

/-! ### The membership lemma (the cumulative form) -/

/-- Every circuit of size ≤ k is enumerated by `allLE fuel k` (the fuel ≥ the
depth). -/
theorem mem_allLE : ∀ (fuel : Nat) (k : Nat) (C : LCirc), l3Size C ≤ k →
    k ≤ fuel → C ∈ allLE fuel k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k C h hk
    have hk0 : k = 0 := by omega
    subst hk0
    cases C <;> simp [l3Size] at h
  | succ fuel ih =>
    intro k C h hk
    rw [allLE]
    by_cases hEq : l3Size C = k + 1
    · exact List.mem_append.mpr (Or.inr (mem_allE (fuel + 1) (k + 1) C hEq (by omega)))
    · by_cases hEq2 : l3Size C = k
      · exact List.mem_append.mpr (Or.inr (mem_allE (fuel + 1) k C hEq2 (by omega)))
      · exact List.mem_append.mpr (Or.inl (ih (k - 1) C (by omega) (by omega)))
