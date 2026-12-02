import LeanReceipts.Statement

/-!
# B0 — THE SCALED-INTEGER DUAL FRAMEWORK, n-generic (run 333)
## the formalization substrate B1–B3's statements stand on

The receipts' per-n machinery (wCheck12/load12 over the fixed wpts12/wts12)
generalized to arbitrary n, weighted point sets, and certificates — the shapes
B1's unit-extension, B2's stall-condition, and B3's selection-correctness
consume. The semantics follow the receipts EXACTLY (the s=12 WITNESS's scan):
a cube that CONTAINS an OFF point errs there and cannot appear in a correct
DNF — its load is irrelevant (the excluded class); the load bound binds only
on the OFF-free cubes (the admissible class).

Everything here is DEFINITIONS + trivial lemmas at the fixed-n generic level;
no LP duality, no claims. **No P vs NP claim.**
-/

set_option maxHeartbeats 100000000

namespace Dual

/-- A cube covers the point (the point satisfies the term). -/
def covers (t : List Lit) (p : List Bool) : Bool := termSat t p

/-- The cube ERRS on the OFF set: it contains some OFF point — the excluded
class (such a term cannot appear in a correct DNF). -/
def errsOn (t : List Lit) (off : List (List Bool)) : Bool :=
  off.any (fun o => termSat t o)

/-- The cube is admissible for the certificate: it covers NO OFF point. -/
def admissible (t : List Lit) (off : List (List Bool)) : Bool :=
  !(errsOn t off)

/-- The load of the cube over the weighted ON points (the scaled-integer
weights; the receipts' foldl form, generalized). -/
def loadW (t : List Lit) (wps : List (List Bool × Nat)) : Nat :=
  List.foldl (fun acc pr => acc + (if termSat t pr.1 then pr.2 else 0)) 0 wps

/-- THE DUAL FEASIBILITY PREDICATE (the receipts' scan shape, n-generic):
every cube either errs on the OFF set (the excluded class — no constraint)
or carries load at most `cap`. -/
def dualFeasible (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) : Prop :=
  ∀ t : List Lit, admissible t off → loadW t wps ≤ cap

/-- The simpler decidable scan-form feasibility (the predicate over ALL
cubes of the pattern space, via the allW-style enumeration at fixed n —
the receipts' shape). For the B-blocks' statements the Prop form above is
the interface; the scan-form is the n-fixed decision route. -/
def dualFeasibleScan (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (patterns : List (List Lit)) : Bool :=
  patterns.all (fun t => (errsOn t off) || (loadW t wps ≤ cap))

/-- The dual's mass (the scaled-integer total). -/
def dualMass (wps : List (List Bool × Nat)) : Nat :=
  wps.foldl (fun acc pr => acc + pr.2) 0

/-- THE UNIT-EXTENSION SETTING (B1's substrate): the certificate extended by
a separated ON point p carrying weight `wp` (scaled). -/
def extendW (wps : List (List Bool × Nat)) (p : List Bool) (wp : Nat) :
    List (List Bool × Nat) :=
  wps ++ [(p, wp)]

/-- B1's target shape (the STATEMENT, not yet the proof): the extended dual
stays feasible and gains `wp` mass. The proof is the body's work (the
re-solve mechanism per the run-332 correction — the naive extension is
falsified; the constructive adjustment or the direct LP-structure route). -/
def B1_goal (off : List (List Bool)) (wps : List (List Bool × Nat))
    (cap : Nat) (p : List Bool) (wp : Nat)
    (patterns : List (List Lit)) : Prop :=
  dualFeasibleScan off wps cap patterns →
  ∃ w' : List (List Bool × Nat),
    dualFeasibleScan off w' cap patterns ∧
    dualMass w' ≥ dualMass wps + wp

/-- The mass arithmetic basics (O2's trivial half). -/
theorem extendW_mass (wps : List (List Bool × Nat)) (p : List Bool) (wp : Nat) :
    dualMass (extendW wps p wp) = dualMass wps + wp := by
  unfold extendW dualMass
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]

/-- The OFF-free cube's load is unaffected by... the basic monotonicity: a
feasible assignment stays feasible for the SAME cap on the same patterns
with the same OFF set (identity). -/
theorem dualFeasibleScan_refl (off : List (List Bool))
    (wps : List (List Bool × Nat)) (cap : Nat)
    (patterns : List (List Lit)) (h : dualFeasibleScan off wps cap patterns) :
    dualFeasibleScan off wps cap patterns := h

end Dual
