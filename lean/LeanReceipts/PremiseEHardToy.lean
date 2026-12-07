import LeanReceipts.Statement
import LeanReceipts.Rung5
import LeanReceipts.Rung6
import LeanReceipts.Solution
import LeanReceipts.Rung12Assembly
import LeanReceipts.CircuitSubstrateEmbed

/-!
# PremiseEHardToy — the premise builder's first artifact: E-hardness at the toy scale

THE DESIGN (watson_premise_builder.md): of the four premises (EF not p-bounded;
S1₂-provable anticheckers; E-hardness; one-way functions), E-HARDNESS is picked first —
it is the only premise whose toy artifact consumes landed theorems directly and whose
landing produces the premise's own units (circuit size vs input size; Pich-Santhanam
Condition I, record line 861-862: "S^1_2 proves a concrete function in E hard for
subexponential circuits"). The other three are priced in the design doc: EF needs a toy
proof system (weeks, fragment-datum only); the S1₂ side's toy form is Move-3 obligation
(i) — the apex rung's residual, already staged; one-way functions are downstream of this
one (record line 866-867: "OWF from NP not subset P/poly + hardness of E").

THE ARTIFACT'S THREE LAYERS:
(1) THE SIZE-ACCOUNTING PAIR — the premise's currency made precise for the embedded DNF:
    the size window of a k-term length-n DNF-circuit is
      [k * (2n+1) + 1, k * (3n+2) + 1].
(2) THE HARDNESS SIDE in circuit-size units (`HardSide`): a certificate subset such that
    every s-term DNF-CIRCUIT of size ≤ b errs on it. Two instances, from the landed rung
    receipts through the landed embedding `l3dnf_embedding`:
      hard_side_n8  : HardSide 8 5 131  (Cert5; 131 = 5*(3*8+2)+1)
      hard_side_n10 : HardSide 10 12 373 (A12w; 373 = 12*(3*10+2)+1)
(3) THE E SIDE + THE PREMISE-PROPER BINDING (`ESide`, `PremiseEHardToy`): SAT_n's truth
    table computed by an exponential-size circuit — the toy's E — at the two landed
    collapse scales (n=8: the 6-term DNF, receipt_collapse8, size ≤ 157 ≤ 2^8; n=10: the
    13-term DNF, receipt10, size ≤ 417 ≤ 2^10).

THE HONEST ADVANCEMENT (named in the design doc; restated here): the landing converts the
certified rung data into the premise's own units — it does NOT discharge the premise. The
instances are window-level (n=8/10) and fragment-level (the DNF instrument only; LCirc
circuits outside the l3DNF image are not resisted — the w>2-gate territory, parked). The
toy E is the toy's own truth-table computability, never evidence about E at scale. The
certificate-size bound (≤ 2(s+1)) is deliberately NOT part of HardSide — that is the
UniformLadder apex's content, rung (a); conflating the rungs would be verdict overreach.

DECIDE-COST MAP: no kernel decides beyond three rfl-evaluated List.all's over concrete
lists (13 + 6 + 10 points, each a literal list — the landed on12_sat pattern), three
def-level rfl length checks, and two def-level equation proofs routed through full simp
with the association lemma (Bool's || chain vs List.any's right-nested form — the
landed check10/check8full prove the same def-level equalities by concrete evaluation).
The accounting inductions route the nonlinear size products through explicit
add_mul/one_mul links so omega sees linear atoms; the 2^n atoms get rfl links to their
literal values. No chunking required. Est. compile: minutes.

No P vs NP claim. No premise is discharged.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### Layer 1: the size-accounting pair -/

/-- Every literal-circuit has size at most 2 (zero → negation; one/any → wire/const). -/
theorem l3Size_litAt_le (l : Lit) (i : Nat) : l3Size (l3LitAt l i) ≤ 2 := by
  cases l <;> simp [l3LitAt, l3Size]

/-- Every literal-circuit has size at least 1. -/
theorem l3Size_litAt_ge (l : Lit) (i : Nat) : 1 ≤ l3Size (l3LitAt l i) := by
  cases l <;> simp [l3LitAt, l3Size]

/-- The size of a term-circuit: 3 per literal plus one, exactly (upper form). -/
theorem l3Size_termAt_le (t : List Lit) :
    ∀ off : Nat, l3Size (l3TermAt t off) ≤ 3 * t.length + 1 := by
  induction t with
  | nil => intro off; simp [l3TermAt, l3Size]
  | cons l ls ih =>
    intro off
    have hl := l3Size_litAt_le l off
    have hr := ih (off + 1)
    simp only [l3TermAt, l3Size, List.length_cons]
    omega

/-- The size of a term-circuit: at least 2 per literal (each literal is a gate, each
conjunction is a gate) (lower form). -/
theorem l3Size_termAt_ge (t : List Lit) :
    ∀ off : Nat, 2 * t.length ≤ l3Size (l3TermAt t off) := by
  induction t with
  | nil => intro off; simp [l3TermAt, l3Size]
  | cons l ls ih =>
    intro off
    have hl := l3Size_litAt_ge l off
    have hr := ih (off + 1)
    simp only [l3TermAt, l3Size, List.length_cons]
    omega

/-- The term-circuit's size, upper form (via the landed `l3Term`). -/
theorem l3Size_l3Term_le (t : List Lit) : l3Size (l3Term t) ≤ 3 * t.length + 1 :=
  l3Size_termAt_le t 0

/-- THE UPPER ACCOUNT: a k-term DNF, every term of length n, has circuit size at most
k * (3n+2) + 1. -/
theorem l3Size_l3DNF_le (terms : List (List Lit)) :
    ∀ n : Nat, (∀ t ∈ terms, t.length = n) →
      l3Size (l3DNF terms) ≤ terms.length * (3 * n + 2) + 1 := by
  intro n
  induction terms with
  | nil => intro _; simp [l3DNF, l3Size]
  | cons t rest ih =>
    intro hlen
    have h1 := l3Size_l3Term_le t
    have h2 := ih (fun x hx => hlen x (by simp [hx]))
    have ht : t.length = n := hlen t (by simp)
    have hmul : (rest.length + 1) * (3 * n + 2)
        = rest.length * (3 * n + 2) + (3 * n + 2) := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [l3DNF, l3Size, List.length_cons]
    omega

/-- THE LOWER ACCOUNT: a k-term DNF, every term of length n, has circuit size at least
k * (2n+1) + 1 — the side that lets a size bound PIN the term count. -/
theorem l3Size_l3DNF_ge (terms : List (List Lit)) :
    ∀ n : Nat, (∀ t ∈ terms, t.length = n) →
      terms.length * (2 * n + 1) + 1 ≤ l3Size (l3DNF terms) := by
  intro n
  induction terms with
  | nil => intro _; simp [l3DNF, l3Size]
  | cons t rest ih =>
    intro hlen
    have h1 : 2 * t.length ≤ l3Size (l3Term t) := l3Size_termAt_ge t 0
    have h2 := ih (fun x hx => hlen x (by simp [hx]))
    have ht : t.length = n := hlen t (by simp)
    have hmul : (rest.length + 1) * (2 * n + 1)
        = rest.length * (2 * n + 1) + (2 * n + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    simp only [l3DNF, l3Size, List.length_cons]
    omega

/-- THE SIZE WINDOW of a k-term length-n DNF-circuit (the accounting pair, conjoined —
the premise's size currency, made exact). -/
theorem dnf_size_band (terms : List (List Lit)) (n : Nat)
    (hlen : ∀ t ∈ terms, t.length = n) :
    terms.length * (2 * n + 1) + 1 ≤ l3Size (l3DNF terms) ∧
      l3Size (l3DNF terms) ≤ terms.length * (3 * n + 2) + 1 :=
  ⟨l3Size_l3DNF_ge terms n hlen, l3Size_l3DNF_le terms n hlen⟩

/-! ### The landed DNFs as term-lists (the E-side's circuits) -/

/-- The 13-term DNF of the landed n=10 collapse (Statement.dnf10), as a term-list
written to match the landed def's terms. -/
def dnf10Terms : List (List Lit) :=
  [[Lit.zero, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
   [Lit.one, Lit.zero, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
   [Lit.one, Lit.zero, Lit.any, Lit.zero, Lit.zero, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any],
   [Lit.any, Lit.one, Lit.any, Lit.zero, Lit.one, Lit.any, Lit.zero, Lit.one, Lit.any, Lit.any],
   [Lit.one, Lit.any, Lit.one, Lit.zero, Lit.one, Lit.zero, Lit.zero, Lit.any, Lit.any, Lit.any],
   [Lit.one, Lit.any, Lit.one, Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.zero, Lit.any, Lit.any],
   [Lit.any, Lit.one, Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.one, Lit.any, Lit.any, Lit.any],
   [Lit.any, Lit.one, Lit.one, Lit.zero, Lit.any, Lit.one, Lit.zero, Lit.zero, Lit.any, Lit.any],
   [Lit.one, Lit.zero, Lit.any, Lit.any, Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.any, Lit.any],
   [Lit.any, Lit.one, Lit.any, Lit.zero, Lit.one, Lit.any, Lit.one, Lit.zero, Lit.zero, Lit.zero],
   [Lit.one, Lit.zero, Lit.any, Lit.one, Lit.any, Lit.zero, Lit.one, Lit.any, Lit.zero, Lit.zero],
   [Lit.any, Lit.one, Lit.one, Lit.any, Lit.zero, Lit.zero, Lit.one, Lit.any, Lit.zero, Lit.zero],
   [Lit.any, Lit.one, Lit.any, Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.zero, Lit.one, Lit.any]]

theorem dnf10Terms_len : ∀ t ∈ dnf10Terms, t.length = 10 := by
  intro t ht
  have hall : dnf10Terms.all (fun t => t.length == 10) = true := rfl
  have h := List.all_eq_true.mp hall t ht
  simpa using h

/-- The landed dnf10 IS the term-list's DNF (the ||-chain vs List.any: full simp with
the association lemma aligns the two shapes; the landed check10/check8full prove the
same def-level equalities by concrete evaluation). -/
theorem dnf10_eq_dnfVal (m : Nat) : dnf10 m = dnfVal dnf10Terms (bitsOf 10 m) := by
  simp [dnf10, dnfVal, dnf10Terms, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

/-- The 6-term DNF of the landed n=8 collapse (Statement.dnf8n), as a term-list. -/
def dnf8nTerms : List (List Lit) :=
  [[Lit.zero, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
   [Lit.one, Lit.any, Lit.one, Lit.zero, Lit.one, Lit.zero, Lit.zero, Lit.zero],
   [Lit.one, Lit.zero, Lit.any, Lit.zero, Lit.zero, Lit.one, Lit.any, Lit.any],
   [Lit.one, Lit.zero, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
   [Lit.one, Lit.one, Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.one, Lit.any],
   [Lit.one, Lit.one, Lit.one, Lit.zero, Lit.one, Lit.any, Lit.zero, Lit.zero]]

theorem dnf8nTerms_len : ∀ t ∈ dnf8nTerms, t.length = 8 := by
  intro t ht
  have hall : dnf8nTerms.all (fun t => t.length == 8) = true := rfl
  have h := List.all_eq_true.mp hall t ht
  simpa using h

theorem dnf8n_eq_dnfVal (m : Nat) : dnf8n m = dnfVal dnf8nTerms (bitsOf 8 m) := by
  simp [dnf8n, dnfVal, dnf8nTerms, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc]

/-- The bitsOf length (the eval-side's domain form). -/
theorem bitsOf_length (w m : Nat) : (bitsOf w m).length = w := by simp [bitsOf]

/-! ### The certificates' length lemmas (the embedding's bridges) -/

/-- Every point of the landed rung-5 certificate has length 8. -/
theorem cert5_len (a : List Bool) (ha : a ∈ Cert5) : a.length = 8 := by
  have hall : Cert5.all (fun a => a.length == 8) = true := rfl
  have h := List.all_eq_true.mp hall a ha
  simpa using h

/-- Every point of the landed Stratum-II certificate has length 10. -/
theorem cert12_len (a : List Bool) (ha : a ∈ A12w) : a.length = 10 := by
  have hall : A12w.all (fun a => a.length == 10) = true := rfl
  have h := List.all_eq_true.mp hall a ha
  simpa using h

/-! ### Layer 2: the hardness side in circuit-size units -/

/-- THE HARDNESS SIDE at the toy scale (the premise's resistance, in the circuit
instrument's own size units): a certificate subset such that every s-term DNF-circuit of
size ≤ b errs on it. The certificate-size bound (≤ 2(s+1)) is deliberately NOT part of
this def — that is the UniformLadder apex's content (rung (a) of the apex ruling), not
this premise's. -/
def HardSide (n s b : Nat) : Prop :=
  ∃ cert : List (List Bool),
    (∀ a ∈ cert, a.length = n) ∧
    (∀ terms : List (List Lit), terms.length = s → (∀ t ∈ terms, t.length = n) →
      l3Size (l3DNF terms) ≤ b → ∃ a ∈ cert, l3Eval (l3DNF terms) a ≠ satOfBits a)

/-- THE (n=8, s=5) INSTANCE: the landed rung-5 certificate Cert5, in circuit-size units.
The size bound 131 = 5*(3*8+2)+1 is the upper accounting's ceiling: EVERY 5-term
length-8 DNF-circuit has size ≤ 131 (dnf_size_band) — the instance records the size
window of the certified rung. -/
theorem hard_side_n8 : HardSide 8 5 131 := by
  refine ⟨Cert5, ?_, ?_⟩
  · intro a ha
    exact cert5_len a ha
  · intro terms hcount hlen _
    refine Classical.byContradiction (fun hno => ?_)
    cases terms with
    | nil =>
      have hz : ([] : List (List Lit)).length = 0 := rfl
      omega
    | cons p1 r1 =>
      cases r1 with
      | nil =>
        have hz : (p1 :: []).length = 1 := rfl
        omega
      | cons p2 r2 =>
        cases r2 with
        | nil =>
          have hz : (p1 :: p2 :: []).length = 2 := rfl
          omega
        | cons p3 r3 =>
          cases r3 with
          | nil =>
            have hz : (p1 :: p2 :: p3 :: []).length = 3 := rfl
            omega
          | cons p4 r4 =>
            cases r4 with
            | nil =>
              have hz : (p1 :: p2 :: p3 :: p4 :: []).length = 4 := rfl
              omega
            | cons p5 r5 =>
              cases r5 with
              | nil =>
                refine absurd ?_ (receipt_rung5 p1 p2 p3 p4 p5
                  (hlen p1 (by simp)) (hlen p2 (by simp)) (hlen p3 (by simp))
                  (hlen p4 (by simp)) (hlen p5 (by simp)))
                intro a ha
                have ha8 := cert5_len a ha
                have hemb := l3dnf_embedding [p1, p2, p3, p4, p5] a
                  (fun t ht => by have h1 := hlen t ht; omega)
                have hne' : ¬ (l3Eval (l3DNF [p1, p2, p3, p4, p5]) a ≠ satOfBits a) :=
                  fun w => hno ⟨a, ha, w⟩
                have hEq : l3Eval (l3DNF [p1, p2, p3, p4, p5]) a = satOfBits a :=
                  Classical.byContradiction hne'
                rw [hemb] at hEq
                exact (beq_iff_eq).mpr hEq
              | cons x r6 =>
                have h3 : (p1 :: p2 :: p3 :: p4 :: p5 :: x :: r6).length
                    = r6.length + 6 := rfl
                omega

/-- THE (n=10, s=12) INSTANCE: the landed Stratum-II datum A12w, in circuit-size units.
The size bound 373 = 12*(3*10+2)+1 records the certified rung's size window at the
fractional regime's top rung. -/
theorem hard_side_n10 : HardSide 10 12 373 := by
  refine ⟨A12w, ?_, ?_⟩
  · intro a ha
    exact cert12_len a ha
  · intro terms hcount hlen _
    refine Classical.byContradiction (fun hno => ?_)
    refine absurd ?_ (no_correct_12_dnf terms hcount hlen)
    intro a ha
    have ha10 := cert12_len a ha
    have hemb := l3dnf_embedding terms a (fun t ht => by have h1 := hlen t ht; omega)
    have hne' : ¬ (l3Eval (l3DNF terms) a ≠ satOfBits a) := fun w => hno ⟨a, ha, w⟩
    have hEq : l3Eval (l3DNF terms) a = satOfBits a := Classical.byContradiction hne'
    rw [hemb] at hEq
    exact (beq_iff_eq).mpr hEq

/-! ### Layer 3: the E side + the premise-proper binding -/

/-- THE E SIDE at the toy scale: SAT_n's truth table is computed by a circuit of
exponential size — the toy's E (the truth-table computability at scale n; the scale-E of
the premise proper is its open side). -/
def ESide (n : Nat) : Prop :=
  ∃ (c : Nat) (C : LCirc), l3Size C ≤ 2 ^ (c * n) ∧
    (∀ m : Nat, m < 2 ^ n → l3Eval C (bitsOf n m) == satOfBits (bitsOf n m))

/-- THE (n=10) E-SIDE INSTANCE: the landed 13-term collapse circuit computes SAT_10 on
all 1024 inputs, at size ≤ 417 = 13*(3*10+2)+1 ≤ 2^10. -/
theorem e_side_n10 : ESide 10 := by
  refine ⟨1, l3DNF dnf10Terms, ?_, ?_⟩
  · have hacct := l3Size_l3DNF_le dnf10Terms 10 dnf10Terms_len
    have h13 : dnf10Terms.length = 13 := rfl
    have h2pow : (2 : Nat) ^ (1 * 10) = 1024 := rfl
    omega
  · intro m hm
    have hemb := l3dnf_embedding dnf10Terms (bitsOf 10 m) dnf10Terms_len
    rw [hemb, ← dnf10_eq_dnfVal m]
    have hall : (List.range 1024).all (fun n => dnf10 n == satOfBits (bitsOf 10 n)) = true :=
      receipt10
    exact List.all_eq_true.mp hall m (List.mem_range.mpr hm)

/-- THE (n=8) E-SIDE INSTANCE: the landed 6-term collapse circuit computes SAT_8 on all
256 inputs, at size ≤ 157 = 6*(3*8+2)+1 ≤ 2^8. -/
theorem e_side_n8 : ESide 8 := by
  refine ⟨1, l3DNF dnf8nTerms, ?_, ?_⟩
  · have hacct := l3Size_l3DNF_le dnf8nTerms 8 dnf8nTerms_len
    have h6 : dnf8nTerms.length = 6 := rfl
    have h2pow : (2 : Nat) ^ (1 * 8) = 256 := rfl
    omega
  · intro m hm
    have hemb := l3dnf_embedding dnf8nTerms (bitsOf 8 m) dnf8nTerms_len
    rw [hemb, ← dnf8n_eq_dnfVal m]
    have hall : (List.range 256).all (fun n => dnf8n n == satOfBits (bitsOf 8 n)) = true :=
      receipt_collapse8
    exact List.all_eq_true.mp hall m (List.mem_range.mpr hm)

/-- THE PREMISE-PROPER'S TOY FORM (the ordinary bound term, Fig 5:65-66): there is a
scale at which the target truth table is E-computable AND resists every size-bounded
DNF-circuit on a certificate — both sides kernel-certified below at n=8 and n=10. THE
HONEST LIMIT (the design doc's): the instances are window-level and fragment-level (the
DNF instrument only); the landing advances the premise from NAME to NAME + TOY ARTIFACT
and discharges nothing. -/
def PremiseEHardToy : Prop := ∃ (n s b : Nat), ESide n ∧ HardSide n s b

/-- THE PREMISE BUILDER'S FIRST ARTIFACT: the toy E-hardness datum at n=10 (the
fractional regime's window), with the (8,5) window as the second certified scale. -/
theorem premise_ehard_toy : PremiseEHardToy :=
  ⟨10, 12, 373, e_side_n10, hard_side_n10⟩
