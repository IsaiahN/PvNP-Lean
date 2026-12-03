import LeanReceipts.Block0
import LeanReceipts.Block1b
import LeanReceipts.Block4
import LeanReceipts.Solution

open Dual

/-!
# B5 - THE LOOP CLOSURE (run 380, closed honestly in run 381)
## the body's last statement, now with its true status

THE FINDING (this session's closure work): the banked target

    trackInv_all : forall s : Nat, TrackInv s

is NOT an open gap - it is REFUTABLE. The critical honesty analysis asked
whether ExtConcls can carry TrackInv's DNF-resistance half; the answer is
stronger: the resistance half cannot be carried by ANY extension, because
the all-SAT clause + the unrestricted s-term-DNF quantifier are jointly
inconsistent for every s >= 1:

  For s >= 1 the resistance clause forces cert to be nonempty, and the
  uniformity clause makes every point have length n. The ALL-ANY term
  (List.replicate n Lit.any, a perfectly legal 1-term DNF) then evaluates
  TRUE on every uniform point (litSat .any _ = true), so dnfVal terms a =
  true = satOfBits a for every a in cert: NO point misclassifies it, and
  the resistance clause fails. Padded with (s-1) empty terms this kills
  TrackInv s for EVERY s >= 1 (trackInv_ge_one_false below).

The receipts themselves never had this shape: Receipt8/ReceiptGeneral use
MIXED ON/OFF antichecker sets (A8 contains the FALSE point bitsOf 8 0), and
their resistance semantics is "every pattern errs on SOME point of the
set" - erring on an OFF point means the DNF says TRUE there, which is
exactly what resists the all-any term. The all-SAT clause in TrackInv is
the formalization bug; dropping it gives the corrected invariant TrackInvC
below, whose rung one CLOSES via Solution.lean's kernel-proven
receipt_general (trackInvC_one below).

What the step really needs (precise gap statement):
- The dual-mass half is NOT the blocker: dualMass is the plain weight sum,
  so [(a, s+1)] over any nonempty cert satisfies CertHyps.p3 and [(a, s+2)]
  over cert ++ [p] satisfies one_step's hext (certHyps_of_mem / hext_of_mem
  below) - one_step fires for ANY distinct SAT point p.
- The blocker is the RESISTANCE transfer: ExtConcls (c1 separation, c2 SAT,
  c3 dual mass) carries no statement about (s+1)-term DNFs, and over the
  banked all-SAT invariant no such statement is even true (the refutation
  above). The corrected invariant's step (rung s to rung s+1 over mixed
  anticheckers) is the rule's actual selection argument; in this artifact
  it is proven only at fixed widths (Rung2.lean's ReceiptRung2 at n=8,
  Rung5.lean's ReceiptRung5), not for all s.

**No P vs NP claim anywhere.**
-/

set_option maxHeartbeats 100000000

namespace Closure

/-! ### The OFF-separation from disequality (Block4's Step.offSeparated_of_ne,
copied verbatim at root level to keep this file's dependency surface local). -/

theorem offSep_of_ne {a b : List Bool} (h : a ≠ b) : offSeparated a b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact absurd rfl h
    | cons c t => exact ⟨0, by simp⟩
  | cons x xs ih =>
    cases b with
    | nil => exact ⟨0, by simp⟩
    | cons y ys =>
      by_cases hxy : x = y
      · have hne : xs ≠ ys := fun he => h (by rw [hxy, he])
        obtain ⟨i, hi⟩ := ih hne
        exact ⟨i + 1, by simpa using hi⟩
      · exact ⟨0, by simpa using hxy⟩

/-! ### The all-any term: the 1-term DNF that covers every uniform point -/

/-- The all-any term over n bits (every literal free). -/
def allAny (n : Nat) : List Lit := List.replicate n Lit.any

theorem litSat_any (b : Bool) : litSat Lit.any b = true := by cases b <;> rfl

theorem termSat_replicate_any (k : Nat) : ∀ b : List Bool, b.length = k →
    termSat (List.replicate k Lit.any) b = true := by
  induction k with
  | zero =>
    intro b hb
    cases b with
    | nil => rfl
    | cons x xs => simp at hb
  | succ k ih =>
    intro b hb
    cases b with
    | nil => simp at hb
    | cons x xs =>
      have hxs : xs.length = k := by
        simp only [List.length_cons] at hb
        omega
      simp only [List.replicate, termSat, litSat_any, ih xs hxs, Bool.true_and]

theorem termSat_allAny (n : Nat) (a : List Bool) (ha : a.length = n) :
    termSat (allAny n) a = true :=
  termSat_replicate_any n a ha

theorem dnfVal_single (t : List Lit) (a : List Bool) : dnfVal [t] a = termSat t a := by
  simp only [dnfVal, List.any_cons, List.any_nil, Bool.or_false]

theorem dnfVal_of_term_true {t : List Lit} {rest : List (List Lit)} {a : List Bool}
    (h : termSat t a = true) : dnfVal (t :: rest) a = true := by
  simp only [dnfVal, List.any_cons, h, Bool.true_or]

/-- A term whose length differs from the point's matches nothing. -/
theorem termSat_len_ne (t : List Lit) : ∀ a : List Bool, t.length ≠ a.length →
    termSat t a = false := by
  induction t with
  | nil =>
    intro a hne
    cases a with
    | nil => exact absurd rfl hne
    | cons x xs => rfl
  | cons l ls ih =>
    intro a hne
    cases a with
    | nil => rfl
    | cons b bs =>
      have hls : ls.length ≠ bs.length := by
        simp only [List.length_cons] at hne
        omega
      simp only [termSat]
      rw [ih bs hls]
      simp

/-! ### THE REFUTATION: the banked TrackInv is false on every rung s ≥ 1 -/

/-- THE REFUTATION (kernel-checked): for every s ≥ 1, TrackInv s is FALSE.
The all-any term padded to s terms is an s-term DNF that no all-SAT
uniform certificate can resist. -/
theorem trackInv_ge_one_false : ∀ s : Nat, 1 ≤ s → ¬ TrackInv s := by
  intro s hs h
  obtain ⟨n, cert, hlen, hsep, hsat, hres⟩ := h
  have hterms : (((allAny n) :: List.replicate (s - 1) [] : List (List Lit))).length = s := by
    simp only [List.length_cons, allAny, List.length_replicate]
    omega
  obtain ⟨a, ha, hbad⟩ := hres ((allAny n) :: List.replicate (s - 1) []) hterms
  have hsat' : satOfBits a = true := by simpa using hsat a ha
  have hval : dnfVal ((allAny n) :: List.replicate (s - 1) []) a = true :=
    dnfVal_of_term_true (termSat_allAny n a (hlen a ha))
  exact hbad (by rw [hval, hsat'])

/-- The banked loop-closure target is refutable. -/
theorem not_trackInv_all : ¬ (∀ s : Nat, TrackInv s) := by
  intro hall
  exact trackInv_ge_one_false 1 (by omega) (hall 1)

/-! ### The base case that DOES hold: TrackInv 0 -/

/-- The rung-zero base case: the singleton NOT-FALSE point '1000' resists
every 0-term DNF (the empty term list evaluates false, the point is SAT). -/
theorem trackInv_zero : TrackInv 0 := by
  refine ⟨4, [true :: false :: false :: false :: []], ?_, ?_, ?_, ?_⟩
  · intro a ha
    simp at ha
    subst ha
    simp
  · intro x hx y hy hne
    exact offSep_of_ne hne
  · intro a ha
    simp at ha
    subst ha
    simp [satOfBits, parseLen, parseLenF, satF, evalF]
  · intro terms hterms
    cases terms with
    | nil =>
      refine ⟨true :: false :: false :: false :: [], by simp, ?_⟩
      simp [dnfVal, satOfBits, parseLen, parseLenF, satF, evalF]
    | cons t ts =>
      simp only [List.length_cons] at hterms
      omega

/-! ### The dual-mass half is NOT the blocker (the honest pin) -/

/-- The dual-mass half of B4's CertHyps is trivially satisfiable for any
nonempty certificate: dualMass is the plain weight sum, so one point
carrying weight s+1 suffices. This pins the closure's obstruction to the
DNF-resistance half alone. -/
theorem certHyps_of_mem {cert : List (List Bool)} {s : Nat} {a : List Bool}
    (ha : a ∈ cert) (hsep : MutuallySep cert)
    (hsat : ∀ b ∈ cert, satOfBits b = true) : Step.CertHyps cert s :=
  ⟨hsep, hsat, ⟨[(a, s + 1)], by simp [dualMass], by
    intro x hx
    simp at hx
    subst hx
    exact ha, fun x _ => Nat.zero_le x.2⟩⟩

/-- Likewise one_step's selection hypothesis hext is trivially satisfiable:
one existing point carrying weight s+2 over cert ++ [p]. -/
theorem hext_of_mem {cert : List (List Bool)} {p : List Bool} {s : Nat} {a : List Bool}
    (ha : a ∈ cert) :
    ∃ wps' : List (List Bool × Nat),
      dualMass wps' ≥ s + 2 ∧ (∀ x ∈ wps', x.1 ∈ cert ++ [p]) := by
  refine ⟨[(a, s + 2)], by simp [dualMass], ?_⟩
  intro x hx
  simp at hx
  subst hx
  simp [ha]

/-! ### THE CORRECTED INVARIANT (the receipts' antichecker semantics) -/

/-- THE CORRECTED TRACK INVARIANT: the certificate is an antichecker that may
mix ON and OFF points (the Receipt8/ReceiptGeneral shape); the all-SAT clause
is dropped - that clause is what made the banked TrackInv refutable. -/
def TrackInvC (s : Nat) : Prop :=
  ∃ (n : Nat) (cert : List (List Bool)),
    (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧
    (∀ terms : List (List Lit), terms.length = s →
      ∃ a ∈ cert, dnfVal terms a ≠ satOfBits a)

/-- RUNG ONE of the corrected track CLOSES: the canonical 3-point antichecker
'0100'/'0000'/'1000' at n = 4 resists every 1-term DNF, via Solution.lean's
kernel-proven receipt_general (length-matching terms) and the length-mismatch
route (termSat_len_ne). -/
theorem trackInvC_one : TrackInvC 1 := by
  refine ⟨4, A3set 0, ?_, ?_, ?_⟩
  · intro a ha
    simp [A3set] at ha
    rcases ha with h | h | h
    · subst h; simp
    · subst h; simp
    · subst h; simp
  · intro x hx y hy hne
    exact offSep_of_ne hne
  · intro terms hterms
    obtain ⟨t, rfl⟩ : ∃ t, terms = [t] := by
      cases terms with
      | nil => simp at hterms
      | cons t ts =>
        have hts : ts = [] := by
          cases ts with
          | nil => rfl
          | cons x xs => simp only [List.length_cons] at hterms; omega
        subst hts
        exact ⟨t, rfl⟩
    by_cases h4 : t.length = 4
    · -- a length-4 term: receipt_general hands the erring point
      obtain ⟨a, ha, herr⟩ := receipt_general 0 t (by omega)
      refine ⟨a, ha, ?_⟩
      rw [dnfVal_single]
      intro he
      rw [he] at herr
      simp at herr
    · -- a length-mismatched term matches nothing: the ON point '0100' errs
      refine ⟨false :: true :: false :: false :: [], by simp [A3set], ?_⟩
      rw [dnfVal_single]
      have hne : t.length ≠ (false :: true :: false :: false :: []).length := by
        simp
        exact h4
      rw [termSat_len_ne t _ hne]
      simp [satOfBits, parseLen, parseLenF, satF, evalF]

/-! ### THE BANKED TARGET, with its true status -/

/-- THE LOOP-CLOSURE THEOREM (banked run 380).

STATUS (run 381): NOT PROVEN, NOT OPEN - REFUTED. `trackInv_ge_one_false`
above shows TrackInv s is false for every s ≥ 1 (the all-any term), and
`not_trackInv_all` derives the negation of this exact statement. The `sorry`
below is a deliberate MARKER of the false target, kept so the body's last
statement stays addressable; it must be resolved by REPLACING the statement
(the honest closure lives in TrackInvC/trackInvC_one above; the corrected
step from rung s to rung s+1 needs the rule's selection argument, which in
this artifact is proven only at fixed widths - Rung2/Rung5 - not for all s).
Nothing downstream may consume this theorem: it is false. -/
theorem trackInv_all : ∀ s : Nat, TrackInv s := by
  -- REFUTED by trackInv_ge_one_false (above): the all-any term kills every
  -- all-SAT uniform certificate at every rung s ≥ 1. See not_trackInv_all.
  sorry

end Closure
