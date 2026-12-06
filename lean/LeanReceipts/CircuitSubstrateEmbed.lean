import LeanReceipts.CircuitSubstrate

/-!
# CircuitSubstrateEmbed — the DNF-substrate embedding's proofs (rung 9, support)

The proofs behind CircuitSubstrate.L3DNFEmbedding. The chain:

1. `termSatAt` - the positional restatement of the landed `termSat` (the same
   literal-checking walk, indexed by position instead of by list-walking).
2. `termSatAt_shift` - reading position m+1 of (b :: bs) is reading position m
   of bs (the positional walk's shift lemma).
3. `termSatAt_eq_termSat` - the positional form equals the landed form at equal
   lengths (the bridge to the landed termSat/termSat_len_ne kit).
4. `l3TermAt_eval` - the term-circuit's evaluation IS the positional walk
   (both sides unfold to the same two-argument recursion; no case analysis on
   the bit list needed).
5. `l3DNF_eval` - the DNF-circuit's evaluation IS the landed `dnfVal` on
   equal-length terms. This discharges CircuitSubstrate.L3DNFEmbedding.

DECIDE-COST MAP: no kernel decides. Four small inductions; the getD/drop steps
route through simp's default list lemmas (no named core lemma relied on).
Import: CircuitSubstrate (Statement + Rung2 chain, mathlib-free, fresh oleans).
No chunking required. Est. compile: minutes.

No P vs NP claim.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The positional term-walk: literal i of the term checks position off + i of
the bits. The landed `termSat` re-indexed (same values, positional form; the
bit read in the 4.36-normalized option form, matching `l3Eval`). -/
def termSatAt : List Lit → List Bool → Nat → Bool
  | [], _, _ => true
  | l :: ls, a, off => litSat l ((a[off]?).getD false) && termSatAt ls a (off + 1)

/-- The shift lemma: reading position m+1 of (b :: bs) is reading position m of
bs, all the way down the term. -/
theorem termSatAt_shift (t : List Lit) (b : Bool) (bs : List Bool) :
    ∀ m : Nat, termSatAt t (b :: bs) (m + 1) = termSatAt t bs m := by
  induction t with
  | nil => intro m; rfl
  | cons l ls ih =>
    intro m
    simp only [termSatAt]
    have hget : ((b :: bs)[m + 1]?).getD false = (bs[m]?).getD false := by simp
    rw [hget]
    exact congrArg (fun x => litSat l ((bs[m]?).getD false) && x) (ih (m + 1))

/-- THE BRIDGE: the positional form equals the landed form at equal lengths. -/
theorem termSatAt_eq_termSat (t : List Lit) :
    ∀ (a : List Bool), t.length = a.length → termSatAt t a 0 = termSat t a := by
  induction t with
  | nil =>
    intro a hlen
    cases a with
    | nil => rfl
    | cons b bs =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
  | cons l ls ih =>
    intro a hlen
    cases a with
    | nil =>
      simp only [List.length_cons, List.length_nil] at hlen
      omega
    | cons b bs =>
      have hlen2 : ls.length = bs.length := by
        simp only [List.length_cons] at hlen
        omega
      have hget : ((b :: bs)[0]?).getD false = b := by simp
      simp only [termSatAt, termSat]
      rw [hget, termSatAt_shift ls b bs 0, ih bs hlen2]

/-- THE TERM-CIRCUIT'S EVALUATION IS THE POSITIONAL WALK: both sides are the same
two-argument recursion (literal at the offset, then recurse at offset + 1); no
case analysis on the bit list is needed. -/
theorem l3TermAt_eval (t : List Lit) :
    ∀ (off : Nat) (a : List Bool), l3Eval (l3TermAt t off) a = termSatAt t a off := by
  induction t with
  | nil => intro off a; simp [l3TermAt, l3Eval, termSatAt]
  | cons l ls ih =>
    intro off a
    simp only [l3TermAt, l3Eval, termSatAt, l3LitAt_eval, ih (off + 1)]

/-- The term-circuit from position 0 evaluates to the landed `termSat` at equal
lengths. -/
theorem l3Term_eval (t : List Lit) (a : List Bool) (hlen : t.length = a.length) :
    l3Eval (l3Term t) a = termSat t a := by
  show l3Eval (l3TermAt t 0) a = termSat t a
  rw [l3TermAt_eval t 0 a, termSatAt_eq_termSat t a hlen]

/-- THE DNF-CIRCUIT'S EVALUATION IS THE LANDED dnfVal on equal-length terms. -/
theorem l3DNF_eval (terms : List (List Lit)) (a : List Bool)
    (hlen : ∀ t ∈ terms, t.length = a.length) :
    l3Eval (l3DNF terms) a = dnfVal terms a := by
  induction terms with
  | nil => simp [l3DNF, l3Eval, dnfVal]
  | cons t rest ih =>
    have hlen2 : ∀ x ∈ rest, x.length = a.length := fun x hx => hlen x (by simp [hx])
    have h0 : l3Eval (l3Term t) a = termSat t a := l3Term_eval t a (hlen t (by simp))
    simp only [l3DNF, l3Eval, h0, ih hlen2, dnfVal, List.any_cons, List.any_nil]

/-- CircuitSubstrate.L3DNFEmbedding, discharged. -/
theorem l3dnf_embedding : L3DNFEmbedding := l3DNF_eval
