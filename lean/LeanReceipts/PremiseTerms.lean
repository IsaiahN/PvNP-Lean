import LeanReceipts.Statement
import LeanReceipts.CircuitSubstrate
import LeanReceipts.Solution
import LeanReceipts.Rung2
import LeanReceipts.Rung12Assembly

/-!
# PremiseTerms — the four open premises as ordinary bound terms (rung 8, frontier)

The frontier (record lines 1235-1236, run 119 close lines 6594-6598): the four
open premises are E-hard subexp function, EF not p-bounded, feasible antichecker,
adaptive ell-gap reduction. They are CONDITIONAL and OUTSIDE the circle (the
record's L2 coverage note: "open premises are conditional; terra incognita
uncut"). Nothing here discharges one; the staged artifact is the NAME plus the
certified correspondence - which branches already exist as kernel-certified
fixed-window instances, and what each premise requests.

THE RECORD'S OWN PRICE (run 119, lines 6594-6598, verbatim in effect): "the four
premises jointly request ONE ordinary term: an explicit NP-verifiable set A over
SAT truth tables output by an S1_2-proved polynomial-time generator, with
adaptive ell-gap realized and EF bridge discharged. hardness -> antichecker is
proved; antichecker -> explicit A and A -> Boolean separation are requested, not
delivered."

THE CORRESPONDENCE (each theorem below is PROVED from landed modules):
- premise_antichecker_general_1: the s=1 antichecker exists at EVERY size (the
  landed receipt_general) - the premise's certified general-k branch at s=1.
- premise_antichecker_window_2 / premise_antichecker_window_12: the fixed-window
  certified instances at (n=8, s=2) (receipt_rung2) and (n=10, s=12)
  (no_correct_12_dnf). The rungs 3/4/5 instances (receipt_rung3..5, landed) are
  the same shape at the same window - named here, not re-proven.
The premise itself (the ∃ over an explicit generator with its provability
qualifiers) remains open - that is the minted term's construction, staged
NOWHERE (the record's own words, watson ruling rung 8).

DECIDE-COST MAP: no kernel decides. Three small proofs from landed receipts.
Import chain: Statement + CircuitSubstrate + Solution + Rung2 + Rung12Assembly
(all mathlib-free with fresh oleans; Rung2 and CircuitSubstrate overlap). No
chunking required. Est. compile: minutes.

No P vs NP claim. No premise is discharged, assumed, or priced as empty.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The antichecker property (the premise's toy form) -/

/-- The antichecker property at (n, s): a size-uniform certificate subset killing
every s-term DNF of length-n terms. This is the toy form of the record's
"explicit NO-instance = antichecker = certification task in NP" (line 1230-1231)
- the certificate IS the antichecker's exhibited no-instance set. -/
def AnticheckerAt (cert : List (List Bool)) (n s : Nat) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧
  (∀ terms : List (List Lit), terms.length = s → (∀ t ∈ terms, t.length = n) →
    ∃ a ∈ cert, dnfVal terms a ≠ satOfBits a)

/-- THE FEASIBLE-ANTICHECKER PREMISE (line 1236 "feasible antichecker"), as a
bound term: a uniform family of antichecker sets, one per budget. The minted
term's remaining qualifiers - EXPLICIT construction, NP-verifiability of the
membership, the S1_2-proved polynomial-time generator - are the named content
this binding does not yet carry (run 119's shape: "explicitly CONSTRUCTED,
bounded, checkable, weakly-verifiable, produced by a generator whose totality is
provable in a weak system, with no class-change and a real crossing back").
Discharging THIS def is the minted term's construction itself; it is staged
nowhere, per the record's own park. -/
def PremiseAntichecker : Prop :=
  ∃ A : Nat → List (List Bool), ∀ s, ∃ n, AnticheckerAt (A n) n s

/-- THE E-HARD-SUBEXP PREMISE (line 1235 "E-hard subexp function"), as a bound
term over the Layer-3 circuit instrument (CircuitSubstrate.LCirc): a function
computable by exponential-size circuit families, hard for every subexponential
size bound. The circuit quantifier is the toy's own LCirc; the E-membership via
circuit families of size 2^(c·n) is the standard upper-bound shape. Bound term
only - no instance claimed, no lower bound proved. -/
def EComputable (f : Nat → Bool) : Prop :=
  ∃ (c : Nat) (g : Nat → LCirc),
    (∀ n, l3Size (g n) ≤ 2 ^ (c * n)) ∧
    (∀ (n : Nat) (a : List Bool), a.length = n → l3Eval (g n) a == f n)

/-- Subexponential hardness: for every size-exponent e the function defeats every
LCirc of size ≤ 2^(n/e) at some input of length n (beyond a threshold). -/
def SubexpHardFor (f : Nat → Bool) : Prop :=
  ∀ (e : Nat), 1 ≤ e → ∃ n0 : Nat, ∀ n ≥ n0, ∀ C : LCirc, l3Size C ≤ 2 ^ (n / e) →
    ∃ a : List Bool, a.length = n ∧ l3Eval C a ≠ f n

/-- THE PREMISE (the conjunction the record prices). -/
def PremiseEHard : Prop := ∃ f : Nat → Bool, EComputable f ∧ SubexpHardFor f

/-- THE EF-NOT-P-BOUNDED PREMISE (line 1236 "EF not p-bounded"), as a bound term
with ABSTRACT parameters: for every exponent there is a theorem whose every
proof object overshoots the polynomial size bound. The proof relation `Prv` and
the size measure `Sz` are the abstract parameters - supplying them concretely is
the record's EF bridge (the room's named-but-uncrossed item, run 119's "EF
bridge discharged"; the cartographic audit's "EF proving the transformation
efficiently (room, named but uncrossed)"). The abstract parameters are the
honest form: inventing a concrete EF inside Lean would be an unrequested mint. -/
def PremiseEF (ProofObj : Type) (Prv : ProofObj → Prop → Prop) (Sz : ProofObj → Nat) : Prop :=
  ∀ k : Nat, ∃ (T : Prop) (m : Nat), 2 ≤ m ∧ ∀ pf : ProofObj, Prv pf T → m ^ k < Sz pf

/-- THE ADAPTIVE ELL-GAP-REDUCTION PREMISE (line 1236 "adaptive ell-gap
reduction"; the gap itself priced at lines 1232-1233: "ell = advice complexity
of sampling, proved gap ell^(1-o(1)) vs O(ell)"), as a bound term: an adaptive
family whose ell grows unboundedly - the gap's realization at scale. The
nonadaptive route is coAM-excluded (line 1226: "ADAPTIVE reduction (nonadaptive
is coAM-excluded) - the single survivor"). The sampler objects and the
adaptivity relation are abstract; their concretization is the minted term's
ell-gap piece - the record's "area in room" gate, located but uncut. -/
def PremiseEllGap (S : Type) (ell : S → Nat) (adaptive : (Nat → S) → Prop) : Prop :=
  ∃ f : Nat → S, adaptive f ∧ (∀ k : Nat, ∃ n > k, n ≤ ell (f n))

/-! ### The certified correspondence (PROVED) -/

/-- THE CORRESPONDENCE, general-1 branch: at s=1 the premise's toy form holds at
EVERY size k+4 - the landed receipt_general (Solution.lean) IS the s=1
antichecker family (the canonical 3-point set, 3 ≤ 2·(1+1)). The premise's
content beyond this is the generator's explicitness and its s > 1 uniformity. -/
theorem premise_antichecker_general_1 : ∀ k : Nat, AnticheckerAt (A3set k) (k + 4) 1 := by
  intro k
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [A3set, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | ha
    · simp
    · rcases ha with rfl | rfl
      · simp
      · simp
  · intro terms hcount hlen
    cases terms with
    | nil =>
      have hz : ([] : List (List Lit)).length = 0 := rfl
      omega
    | cons t rest =>
      cases rest with
      | nil =>
        have h5 : t.length = k + 4 := hlen t (by simp)
        obtain ⟨a, ha, hne⟩ := receipt_general k t h5
        refine ⟨a, ha, ?_⟩
        simp [dnfVal]
        intro heq
        rw [heq] at hne
        simp at hne
      | cons _ _ =>
        simp only [List.length_cons] at hcount
        omega

/-- THE CORRESPONDENCE, fixed-window branch (n=8, s=2): the landed receipt_rung2
IS the antichecker instance (A5, 5 points ≤ 2·(1+1)? no - at s=2 the bound is
2·3 = 6 ≥ 5). Rungs 3, 4, 5 (receipt_rung3..5, landed in Rung3/Rung4/Rung5.lean)
are the same shape at the same window - named, not re-proven here. -/
theorem premise_antichecker_window_2 : AnticheckerAt A5 8 2 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    have hall : A5.all (fun a => a.length == 8) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen
    cases terms with
    | nil =>
      have hz : ([] : List (List Lit)).length = 0 := rfl
      omega
    | cons p1 rest1 =>
      cases rest1 with
      | nil =>
        have hz : (p1 :: []).length = 1 := rfl
        omega
      | cons p2 rest2 =>
        cases rest2 with
        | nil =>
          have hp1 : p1.length = 8 := hlen p1 (by simp)
          have hp2 : p2.length = 8 := hlen p2 (by simp)
          refine Classical.byContradiction (fun hnoerr => ?_)
          refine absurd ?_ (receipt_rung2 p1 p2 hp1 hp2)
          intro a ha
          refine Classical.byContradiction (fun hne => ?_)
          exact hnoerr ⟨a, ha, fun heq => hne ((beq_iff_eq).mpr heq)⟩
        | cons x rest3 =>
          have h3 : (p1 :: p2 :: x :: rest3).length = rest3.length + 3 := rfl
          omega

/-- THE CORRESPONDENCE, fixed-window branch (n=10, s=12): the landed
no_correct_12_dnf IS the antichecker instance at the fractional regime's top
rung (the Stratum-II datum). Its certificate's size residual (51 vs 2·13) is
the named gap of ApexInstances.wcert_instance_s12. -/
theorem premise_antichecker_window_12 : AnticheckerAt A12w 10 12 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    have hall : A12w.all (fun a => a.length == 10) = true := rfl
    have h := List.all_eq_true.mp hall a ha
    simpa using h
  · intro terms hcount hlen
    refine Classical.byContradiction (fun hnoerr => ?_)
    refine absurd ?_ (no_correct_12_dnf terms hcount hlen)
    intro a ha
    refine Classical.byContradiction (fun hne => ?_)
    exact hnoerr ⟨a, ha, fun heq => hne ((beq_iff_eq).mpr heq)⟩

/-! ### The premise-status ledger (what each premise requests) -/

/-- The correspondence ledger as a theorem-shaped statement: the toy antichecker
premise's s=1 and fixed-window branches are CERTIFIED; the s-uniform family
(the premise proper) is not. This is the underivable-vs-unreachable split's
premise-side analogue (run 692's discipline, applied here): the missing piece
is UNDERIVABLE from today's closure (the generator's explicitness), not
merely unreachable at budget. -/
theorem premise_status_antichecker :
    (∀ k : Nat, AnticheckerAt (A3set k) (k + 4) 1) ∧
    AnticheckerAt A5 8 2 ∧ AnticheckerAt A12w 10 12 :=
  ⟨premise_antichecker_general_1, premise_antichecker_window_2, premise_antichecker_window_12⟩
