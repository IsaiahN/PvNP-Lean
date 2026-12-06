import LeanReceipts.ApexPacking
import LeanReceipts.Solution

/-!
# ApexInstances — the certified instances and the Move-3 step bindings (rung 7)

The apex campaign's instance layer on top of ApexPacking:

- `apex_base_s1`: the s=1 instance of UniformLadder, PROVED from the landed
  `receipt_general` (Solution.lean) — the canonical 3-point antichecker A3set k
  kills every 1-term DNF at every size k+4. This is the apex's base case.
- `wcert_instance_s12`: the s=12 mass-only instance, PROVED from the landed
  `no_correct_12_dnf` (Rung12Assembly.lean) — the Stratum-II datum (nu* = 12.5,
  the scaled dyadic certificate, total 25 > 12·2). Its size residual (51 points
  vs the 2·13 bound) is NAMED here: it sits outside `PackingCert` until thinned.
- `TrackInvB` + `trackinvb_instance`: the Stratum-I route — the landed TrackInv
  strengthened with the printability (size) content, and its instance theorem.
- `Stratum1Step` / `Stratum2Step`: the Move-3 obligations (i)/(iii) as bound terms
  (record run 199; GUESS 4 run 200 — the SHAPE-guess, a filter, not a verdict).
- `ApexRemaining`: the general-s step's named residual — the per-s instance family.

DECIDE-COST MAP: no kernel decides beyond two rfl-evaluated List.all's over the
concrete certificates (A5: 5 points, A12w: 51 points - each a literal list; the
same pattern the landed on12_sat/off12_unsat used) and the sat_a3_pt1-shaped simp
chain (the same simp set the landed ReceiptA3.sat_a3_pt1 used; re-derived here
inline to avoid the ReceiptA3 -> Mathlib import). Est. compile: minutes.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The s=1 base instance (PROVED) -/

/-- THE APEX BASE: at s=1 the canonical 3-point antichecker A3set 1 (the points
'01000' = va, '00000' = fls, '10000' = NOT fls, size 5) kills every 1-term DNF,
within the 2·(1+1) = 4 size bound at 3 ≤ 4. Proof: a term of length 5 errs by the
landed `receipt_general`; a term of any other length errs on the ON point '01000'
(`termSat_len_ne` + the decode lemma, the landed `ReceiptA3.sat_a3_pt1`'s
computation re-derived inline). -/
theorem apex_base_s1 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * (1 + 1) ∧
      (∀ terms : List (List Lit), terms.length = 1 →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨5, A3set 1, ?_, ?_, ?_⟩
  · intro a ha
    simp only [A3set, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | ha
    · rfl
    · rcases ha with rfl | rfl
      · rfl
      · rfl
  · have hlen : (A3set 1).length = 3 := rfl
    omega
  · intro terms hlen1
    cases terms with
    | nil => simp at hlen1
    | cons t rest =>
      cases rest with
      | nil =>
        by_cases h5 : t.length = 5
        · intro hall
          obtain ⟨a, ha, hne⟩ := receipt_general 1 t h5
          have h := hall a ha
          simp only [dnfVal, List.any_cons, List.any_nil] at h
          rw [h] at hne
          simp at hne
        · intro hall
          have ha1mem : (false :: true :: false :: false :: List.replicate 1 false) ∈ A3set 1 := by
            simp [A3set]
          have ha1len : (false :: true :: false :: false :: List.replicate 1 false).length = 5 := rfl
          have hsat : satOfBits (false :: true :: false :: false :: List.replicate 1 false) = true := by
            simp [satOfBits, parseLen, parseLenF, satF, evalF]
          have h0 : termSat t (false :: true :: false :: false :: List.replicate 1 false) = false :=
            termSat_len_ne t _ (by omega)
          have h := hall _ ha1mem
          simp only [dnfVal, List.any_cons, List.any_nil] at h
          rw [h0, hsat] at h
          simp at h
      | cons _ _ =>
        simp only [List.length_cons] at hlen1
        omega

/-- The s=1 instance in the UniformLadder body's exact form (for the assembly's
base step). -/
theorem uniformLadder_body_s1 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * (1 + 1) ∧
      (∀ terms : List (List Lit), terms.length = 1 →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) :=
  apex_base_s1

/-! ### The s=12 Stratum-II datum (PROVED, mass-only) -/

/-- THE STRATUM-II DATUM at (n=10, s=12): the landed weighted certificate A12w
(18 weighted ON points carrying 25, 33 OFF points) kills every 12-term DNF of
length-10 terms (Rung12Assembly.no_correct_12_dnf). THE NAMED RESIDUAL: the
certificate has 51 points; UniformLadder's bound is 2·(12+1) = 26 — the size
bound is NOT met by this datum. This is the record's residual (i) (run 194,
line 11299), now stated as a theorem-shaped gap: the s=12 instance is a WCert
instance, and thinning it into a PackingCert instance is the Stratum-II
recursion's obligation. -/
theorem wcert_instance_s12 :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧
      (∀ terms : List (List Lit), terms.length = 12 → (∀ t ∈ terms, t.length = 10) →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  refine ⟨10, A12w, ?_, ?_⟩
  · intro a ha
    have hall : A12w.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen hall
    exact no_correct_12_dnf terms hcount hlen hall

/-! ### The Stratum-I route (the strengthened TrackInv) -/

/-- The Stratum-I certificate: the landed TrackInv (Statement.lean, run 227)
strengthened with the printability content — the certificate's length within the
2(s+1) bound. The strengthening is exactly what Move-3 obligation (i) must
preserve under the greedy's OFF-growth (record run 199). -/
def TrackInvB (s : Nat) : Prop :=
  ∃ (n : Nat) (cert : List (List Bool)),
    (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * (s + 1) ∧
    MutuallySep cert ∧ (∀ a ∈ cert, satOfBits a == true) ∧
    (∀ terms : List (List Lit), terms.length = s →
      ∃ a ∈ cert, dnfVal terms a ≠ satOfBits a)

/-- A TrackInvB certificate is a UniformLadder instance at s. -/
theorem trackinvb_instance (s : Nat) (h : TrackInvB s) :
    ∃ (n : Nat) (cert : List (List Bool)),
      (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * (s + 1) ∧
      (∀ terms : List (List Lit), terms.length = s →
        ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a) := by
  obtain ⟨n, cert, h1, h2, _, _, h5⟩ := h
  refine ⟨n, cert, h1, h2, ?_⟩
  intro terms hcount hall
  obtain ⟨a, ha, hne⟩ := h5 terms hcount
  exact hne ((beq_iff_eq).mp (hall a ha))

/-- THE APEX REDUCTION (Stratum-I route). -/
theorem uniformladder_of_trackinvb (h : ∀ s, TrackInvB s) : UniformLadder :=
  fun s => trackinvb_instance s (h s)

/-! ### The Move-3 step bindings (obligations (i)-(iii), bound terms) -/

/-- Move-3 obligation (i) (record run 199): the Stratum-I recursion — the
+1-separated-point growth under the greedy's OFF-growth, carrying the size bound.
The landed `sep_extend` (Statement.lean) is its rule-agnostic atom; the OFF-growth
step itself is the open content. -/
def Stratum1Step (s : Nat) : Prop := TrackInvB s → TrackInvB (s + 1)

/-- Move-3 obligation (iii) (record run 199): the Stratum-II recursion — the
weights' redistribution rule (the boundary-layer's thickness-rule, GUESS 3 run
200 — a priced filter, not a verdict). -/
def Stratum2Step (s : Nat) : Prop := WCert s → WCert (s + 1)

/-- Move-3 obligation (ii), the transition's characterization, NAMED as the
stratum-boundary residual: where Stratum1Step fails (the integrality's
exhaustion point — GUESS 1 run 200's depth(n) = 3n-19 line is the falsifiable
FILTER on it, two points verified n=8/10, the n=12/14 windows measured, runs
199-244). Not formalized here — its Lean form is the falsified-or-verified
boundary term, the same shape as CensusBoundary (run 719). -/
def StratumTransition (m : Nat) : Prop :=
  (∀ s ≤ m, TrackInvB s) ∧ ¬ TrackInvB (m + 1)

/-- THE APEX REDUCTION (the strata-union, GUESS 4 run 200): UniformLadder follows
from the per-s disjunction of the two strata's certificates. The packing engine
(ApexPacking.kills) is shared. -/
theorem uniformladder_of_union (h : ∀ s, TrackInvB s ∨ PackingCert s) : UniformLadder := by
  intro s
  rcases h s with h1 | h2
  · exact trackinvb_instance s h1
  · exact packing_instance s h2

/-- THE APEX REMAINING — the general-s step's named residual: the per-s instance
family. Everything above reduces UniformLadder to exactly this; the strata
recursions and the transition's characterization are its content. -/
def ApexRemaining : Prop := ∀ s, TrackInvB s ∨ PackingCert s

/-- The apex reduction in one line. -/
theorem uniformladder_of_apex_remaining (h : ApexRemaining) : UniformLadder :=
  uniformladder_of_union h
