import LeanReceipts.Statement
import LeanReceipts.Solution
import LeanReceipts.Block5c
import Mathlib.Tactic

/-!
# B6 / BR2 — THE BRIDGE: the S0 → S1 rung of the substrate ladder

The bridge's second receipt rung: the s-term DNF receipts (S0, banked as
`ReceiptGeneral` / `Closure.TrackInvC` 1, kernel-proven) restated as the
s-size DNF-CIRCUIT receipts (S1), width-free. Per the paper-form
(`record/data/bridge_circuit_substrate_paper_form.md`):

§2, S1 verbatim: *"The same class read as a circuit (a top OR of fan-in s
over ANDs of unbounded width). Same receipts, new reading; the bookkeeping
rung."* So the S1 size measure IS the top OR's fan-in — the number of terms —
and the AND widths are unbounded and unmeasured. That is exactly the S0
measure (the s-term count), so the two size measures MATCH EXACTLY and the
width-free class match is an IFF, not an inclusion with a slack constant
(`size_measures_match`, `s0_s1_class_iff`).

§2, S0 note verbatim: *"the toy's own class with the length-mismatch route
(`termSat_len_ne`) removed: at general n every pattern has length n, so the
toy's escape hatch is a window artifact."* The banked S0 quantifier
(`B5C.ResistsC`) does NOT carry the full-width side condition: it admits
off-width terms, which are inert (`termSat_offwidth_inert`, banked in Block5
as `Closure.termSat_len_ne`). That inert junk is the ONLY slack between the
banked S0 quantifier and the width-free S1 class, and it is real: no
full-width term is unsatisfiable (`full_width_term_satisfiable`), so the
constant-false junk DNF has no s-size circuit image (`resistsCirc_offPoint`
vs `resistsC_onPoint`: the two schemata force an OFF resp. an ON point).
On every certificate WITH an ON point the two resistance schemata are an
iff (`resistsC_of_resistsCirc` + the unconditional transport
`resistsCirc_of_resistsC`), and every banked resisting certificate has one
(`resistsC_onPoint`) — so the transport is force-preserving on every banked
instance. The slack is named, never papered over.

SCOPE: the honest transport rung. NO new mathematics, NO new conjectures;
everything reduces to the encoding's evaluation equivalence plus the class
inclusions. There is NO P vs NP claim and NO P != NP claim of any kind here
or downstream; every definition below is a FILTER on the receipts, never a
claim about SAT or circuits.
-/

set_option maxHeartbeats 100000000

/-! ### 1. The size measure (the paper-form §2's S1 definition, verbatim) -/

/-- **THE S1 SIZE MEASURE.** The top OR's fan-in: the number of terms.
§2's S1 is "a top OR of fan-in `s` over ANDs of unbounded width" — the AND
widths are unbounded and therefore unmeasured. This is definitionally the
S0 measure (the s-term count): the size measures MATCH EXACTLY. -/
def dnfSize (terms : List (List Lit)) : Nat := terms.length

/-- Per-term bookkeeping: the literal count of one AND gate. NOT part of the
S1 measure per §2 ("ANDs of unbounded width"); recorded only so the
width-free fragment (every term of length n) can be stated precisely. -/
def termWidth (t : List Lit) : Nat := t.length

/-- The size measures match — definitionally, hence exactly: the S1 "size"
and the S0 "term count" are the same number. No slack constant. -/
theorem size_measures_match (terms : List (List Lit)) : dnfSize terms = terms.length := rfl

/-- THE WIDTH-FREE CLASS MATCH (the iff verdict): at width n, "s terms, each
of length n" (the S0 width-free class) is THE SAME class as "s-size DNF
circuit over the width-n wires" (S1) — the encoding is the identity on the
data, only the reading changes. This is the iff, not an inclusion. -/
theorem s0_s1_class_iff (s n : Nat) (terms : List (List Lit)) :
    (terms.length = s ∧ ∀ t ∈ terms, t.length = n) ↔
    (dnfSize terms = s ∧ ∀ t ∈ terms, termWidth t = n) :=
  ⟨fun h => ⟨h.1, fun t ht => h.2 t ht⟩, fun h => ⟨h.1, fun t ht => h.2 t ht⟩⟩

/-! ### 2. The circuit evaluation and the equivalence (the transport's heart) -/

/-- The literal gate: the wire's bit under literal `l` — the task's
"literal → termSat/its negation form": `zero` = the negated wire, `one` =
the wire itself, `any` = the constant-true gate. -/
def litGate (l : Lit) (b : Bool) : Bool := litSat l b

/-- The AND-tree of one term (the structural recursion literal → gate,
AND → `Bool.and`), TYPED at the term's own width: a width mismatch is the
toy encoding's length-typing kept verbatim — the gate is stuck at false
(§2's S0 escape hatch, carried as a property of the gate's type and named
in `termSat_offwidth_inert`). -/
def termEvalC : List Lit → List Bool → Bool
  | [], [] => true
  | l :: ls, b :: bs => litGate l b && termEvalC ls bs
  | _, _ => false

/-- The DNF circuit: the top OR-tree over the AND-trees (OR → `Bool.or`). -/
def evalDNFC : List (List Lit) → List Bool → Bool
  | [], _ => false
  | t :: ts, a => termEvalC t a || evalDNFC ts a

/-- **THE EVALUATION EQUIVALENCE, termwise** (the transport's heart): the
typed AND-gate evaluation IS the toy's `termSat` — the circuit reading is
the same evaluation, gate by gate. -/
theorem termEvalC_eq_termSat (t : List Lit) (a : List Bool) :
    termEvalC t a = termSat t a := by
  induction t generalizing a with
  | nil => cases a <;> rfl
  | cons l ls ih => cases a <;> simp [termEvalC, termSat, litGate, ih]

/-- **THE EVALUATION EQUIVALENCE** (the transport's heart, whole-circuit):
the OR-tree over the typed AND-trees IS the toy's `dnfVal` — the two views
agree on EVERY term list and EVERY input, no side condition. This is what
makes the S0 → S1 transport unconditional. -/
theorem evalDNFC_eq_dnfVal (terms : List (List Lit)) (a : List Bool) :
    evalDNFC terms a = dnfVal terms a := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    rw [evalDNFC, termEvalC_eq_termSat, B5C.dnfVal_cons, ih]

/-! ### 3. The wire-indexed gate reading and the width-free fragment -/

/-- The UNTYPED wire-indexed reading: each literal is a gate on wire `i`
reading the input's `i`-th bit (`getD`'s fallback `false` is the
constant-false wire); the AND-tree walks the wires `i, i+1, …`; the empty
conjunction is the constant-TRUE gate. Off the full-width fragment this
reading differs from the typed one — see `offwidth_mismatch`. -/
def termGates : List Lit → List Bool → Nat → Bool
  | [], _, _ => true
  | l :: ls, a, i => litGate l (a.getD i false) && termGates ls a (i + 1)

/-- Positional helper: for `i < a.length`, the suffix `a.drop i` is the
wire-`i` bit followed by the rest. -/
theorem drop_eq_getD_cons : ∀ (a : List Bool) (i : Nat), i < a.length →
    a.drop i = a.getD i false :: a.drop (i + 1) := by
  intro a
  induction a with
  | nil => intro i hi; simp at hi
  | cons b bs ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ j =>
      have hbs : j < bs.length := by
        rw [List.length_cons] at hi
        omega
      show bs.drop j = bs.getD j false :: bs.drop (j + 1)
      exact ih j hbs

/-- **THE WIDTH-FREE AGREEMENT** (the two gate readings agree exactly on the
full-width fragment — the fragment §2's S0 names width-free, "at general n
every pattern has length n"): the wire-indexed gate evaluation of `t` along
the wires `i, i+1, …` equals the typed evaluation of `t` against the
remaining input `a.drop i`. -/
theorem termGates_eq_termSat_drop (t : List Lit) : ∀ (a : List Bool) (i : Nat),
    a.length = t.length + i → termGates t a i = termSat t (a.drop i) := by
  induction t with
  | nil =>
    intro a i hi
    rw [termGates]
    have hle : a.length ≤ i := by
      rw [List.length_nil] at hi
      omega
    have hd : a.drop i = [] := List.drop_eq_nil_of_le hle
    rw [hd]
    rfl
  | cons l ls ih =>
    intro a i hi
    cases a with
    | nil => exfalso; simp only [List.length_nil, List.length_cons] at hi; omega
    | cons b bs =>
      have hlt : i < (b :: bs).length := by
        simp only [List.length_cons] at hi ⊢
        omega
      have hne : (b :: bs).drop i ≠ [] := by
        intro h0
        have h1 : (b :: bs).length - i = 0 := by
          rw [← List.length_drop, h0]
          rfl
        omega
      obtain ⟨c, cs, hdrop⟩ := List.exists_cons_of_ne_nil hne
      rw [drop_eq_getD_cons (b :: bs) i hlt] at hdrop
      obtain ⟨hgetD, _⟩ : (b :: bs).getD i false = c ∧ cs = (b :: bs).drop (i + 1) := by
        injection hdrop with h1 h2
        exact ⟨h1, h2.symm⟩
      rw [termGates, drop_eq_getD_cons (b :: bs) i hlt, termSat, hgetD, litGate]
      rw [ih (b :: bs) (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)]

/-- The width-free agreement at the circuit's input wire (the form the
transport consumes). -/
theorem termGates_full (t : List Lit) (a : List Bool) (hlen : t.length = a.length) :
    termGates t a 0 = termSat t a := by
  have h := termGates_eq_termSat_drop t a 0 (by rw [hlen]; simp)
  rwa [List.drop_zero] at h

/-- **THE OFF-WIDTH SLACK, exhibited** (never papered over): off the
full-width fragment the two gate readings differ — the typed gate is stuck
at false (the toy's length-typing) while the wire-indexed gate reads wire 0
and fires. -/
theorem offwidth_mismatch :
    termGates [Lit.zero] [false, false] 0 = true ∧
      termSat [Lit.zero] [false, false] = false := by
  refine ⟨?_, ?_⟩
  · simp [termGates, litGate, litSat]
  · simp [termSat, litSat]

/-- The typed reading's off-width inertness (banked in Block5 as
`Closure.termSat_len_ne`): an off-width term never fires. -/
theorem termSat_offwidth_inert (t : List Lit) (a : List Bool)
    (hne : t.length ≠ a.length) : termSat t a = false :=
  Closure.termSat_len_ne t a hne

/-- **THE JUNK NEVER CLASSIFIES** (the slack's receipt-level content): at
width n, dropping every off-width (inert) term leaves the DNF's
classification unchanged — the banked S0 quantifier's junk terms are pure
bookkeeping. -/
theorem dnfVal_eq_live (n : Nat) (terms : List (List Lit)) (a : List Bool)
    (ha : a.length = n) :
    dnfVal terms a = dnfVal (terms.filter (fun t : List Lit => t.length = n)) a := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    by_cases hlen : t.length = n
    · have hf : (t :: ts).filter (fun t : List Lit => t.length = n)
          = t :: ts.filter (fun t : List Lit => t.length = n) := by
        simp [List.filter, hlen]
      rw [hf, B5C.dnfVal_cons, B5C.dnfVal_cons, ih]
    · have hf : (t :: ts).filter (fun t : List Lit => t.length = n)
          = ts.filter (fun t : List Lit => t.length = n) := by
        simp [List.filter, hlen]
      rw [hf, B5C.dnfVal_cons, termSat_offwidth_inert t a (by omega), Bool.false_or, ih]

/-! ### 4. The receipt transport, S0 → S1 (the rung's bank) -/

/-- **THE S1 RECEIPT SCHEMA** — the corrected invariant's resistance clause
(`B5C.ResistsC`, verbatim: uniform length, mutually OFF-separated, mixed
ON/OFF allowed) with the DNF's evaluation replaced by the circuit's. -/
def ResistsCirc (cert : List (List Bool)) (s : Nat) : Prop :=
  ∀ terms : List (List Lit), terms.length = s →
    ∃ a ∈ cert, evalDNFC terms a ≠ satOfBits a

/-- The corrected invariant's certificate-level body (`B5C.CertInvC`) in the
circuit vocabulary — the paper-form §1's `G_S1^win(s)` body with the
witnesses taken as parameters. -/
def CertInvCirc (s : Nat) (n : Nat) (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsCirc cert s

/-- The corrected invariant (`Closure.TrackInvC`) in the circuit vocabulary:
the paper-form §1's window-form schema `G_S1^win(s)` verbatim, with the
substrate's evaluation `evalDNFC`. -/
def TrackInvCirc (s : Nat) : Prop :=
  ∃ (n : Nat) (cert : List (List Bool)),
    (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsCirc cert s

/-- **THE TRANSPORT, S0 → S1 (unconditional — the direction the receipts
live on):** every s-term DNF IS an s-size DNF-circuit via the encoding (the
encoding is the identity on the data), and the two evaluations agree
(`evalDNFC_eq_dnfVal`), so the banked S0 resistance clause carries the S1
clause verbatim. -/
theorem resistsCirc_of_resistsC {cert : List (List Bool)} {s : Nat}
    (h : B5C.ResistsC cert s) : ResistsCirc cert s := by
  intro terms hlen
  obtain ⟨a, ha, hne⟩ := h terms hlen
  exact ⟨a, ha, by rwa [evalDNFC_eq_dnfVal]⟩

/-- The certificate-level body transports the same way. -/
theorem certInvCirc_of_certInvC {s n : Nat} {cert : List (List Bool)}
    (h : B5C.CertInvC s n cert) : CertInvCirc s n cert :=
  ⟨h.1, h.2.1, resistsCirc_of_resistsC h.2.2⟩

/-- **RUNG ONE of the corrected invariant, transported to S1:** the canonical
3-point antichecker (`A3set`, the paper-form BR1's banked object — uniform
length, mutually OFF-separated, mixed ON/OFF: two ON points, one OFF (the kernel-verified label census: va ON, fls OFF, NOT fls ON - ReceiptA3.lean)) with
the circuit's evaluation. -/
theorem trackInvCirc_one : TrackInvCirc 1 := by
  obtain ⟨n, cert, h1, h2, h3⟩ := Closure.trackInvC_one
  exact ⟨n, cert, h1, h2, resistsCirc_of_resistsC h3⟩

/-! ### 5. The converse force: the iff at the receipts' level -/

/-- The OR-tree absorbs a member term (`t ∈ ts`): oring `t` in again changes
nothing (the OR is idempotent once `t` is already a disjunct). -/
theorem dnfVal_mem_or (t : List Lit) (ts : List (List Lit)) (a : List Bool)
    (h : t ∈ ts) : (termSat t a || dnfVal ts a) = dnfVal ts a := by
  cases ht : termSat t a with
  | false => simp
  | true =>
    have hval : dnfVal ts a = true := by
      show ts.any (fun x => termSat x a) = true
      rw [List.any_eq_true]
      exact ⟨t, h, ht⟩
    rw [hval]
    rfl

/-- Padding the front with copies of a member term never changes the
classification — the ≤s → =s size bookkeeping (the OR absorbs its own
members). -/
theorem dnfVal_replicate_mem (t : List Lit) (ts : List (List Lit)) (a : List Bool)
    (h : t ∈ ts) (k : Nat) :
    dnfVal (List.replicate k t ++ ts) a = dnfVal ts a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show dnfVal (t :: (List.replicate k t ++ ts)) a = dnfVal ts a
    rw [B5C.dnfVal_cons, ih, dnfVal_mem_or t ts a h]

/-- **THE CONVERSE FORCE (the iff's S1 → S0 half, at the receipts' level):**
a uniform certificate with an ON point that resists every s-size DNF-circuit
also resists every raw s-term DNF. The junk terms cannot hide: they are
inert at width n (`dnfVal_eq_live`), and the live remainder is padded to
exactly s terms by duplicating a live term (`dnfVal_replicate_mem`). The
ON-point side condition is exactly the empty-live remainder: the all-junk
DNF computes the constant-false function, which NO s-size circuit computes
(`full_width_term_satisfiable`), and it errs precisely at an ON point. -/
theorem resistsC_of_resistsCirc {n : Nat} {cert : List (List Bool)} {s : Nat}
    (hunif : ∀ a ∈ cert, a.length = n)
    (hon : ∃ a ∈ cert, satOfBits a = true)
    (h : ResistsCirc cert s) : B5C.ResistsC cert s := by
  intro terms hlen
  set live := terms.filter (fun t : List Lit => t.length = n) with hlive_def
  have hsub : live.length ≤ terms.length := List.length_filter_le _ _
  by_cases hempty : live = []
  · -- the all-junk DNF: constant-false on the certificate; the ON point errs
    obtain ⟨a₀, ha₀, hlab⟩ := hon
    refine ⟨a₀, ha₀, ?_⟩
    rw [dnfVal_eq_live n terms a₀ (hunif a₀ ha₀), ← hlive_def, hempty]
    simp [dnfVal, hlab]
  · -- the live remainder: pad to exactly s terms and transport
    obtain ⟨t₀, ht₀mem⟩ := List.exists_mem_of_ne_nil _ hempty
    have ht₀w : t₀.length = n := by simpa using (List.mem_filter.mp ht₀mem).2
    have hpadlen : (List.replicate (s - live.length) t₀ ++ live).length = s := by
      rw [List.length_append, List.length_replicate]
      omega
    have hpadwidth : ∀ t ∈ (List.replicate (s - live.length) t₀ ++ live), t.length = n := by
      intro t ht
      rw [List.mem_append] at ht
      rcases ht with ht | ht
      · rw [List.eq_of_mem_replicate ht]; exact ht₀w
      · simpa using (List.mem_filter.mp ht).2
    obtain ⟨a, ha, hne⟩ := h _ hpadlen
    refine ⟨a, ha, ?_⟩
    rw [dnfVal_eq_live n terms a (hunif a ha), ← hlive_def,
      ← dnfVal_replicate_mem t₀ live a ht₀mem (s - live.length), ← evalDNFC_eq_dnfVal]
    exact hne

/-- The certificate-level body's converse, with the same ON-point side
condition (on the S0 side the ON point is automatic, see
`resistsC_onPoint`). -/
theorem certInvC_of_certInvCirc {s n : Nat} {cert : List (List Bool)}
    (hcirc : CertInvCirc s n cert) (hon : ∃ a ∈ cert, satOfBits a = true) :
    B5C.CertInvC s n cert :=
  ⟨hcirc.1, hcirc.2.1, resistsC_of_resistsCirc hcirc.1 hon hcirc.2.2⟩

/-! ### 6. The slack's two ends, pinned (no resisting certificate is all-OFF) -/

/-- An off-width inert term exists at EVERY width (length 2 at n = 1, length
1 elsewhere) — the junk the banked S0 quantifier admits. -/
def junkTerm (n : Nat) : List Lit := if n = 1 then [Lit.zero, Lit.zero] else [Lit.zero]

theorem junkTerm_offwidth (n : Nat) (a : List Bool) (ha : a.length = n) :
    termSat (junkTerm n) a = false := by
  show termSat (if n = 1 then [Lit.zero, Lit.zero] else [Lit.zero]) a = false
  split
  · next hn =>
    exact termSat_offwidth_inert _ a
      (by simp only [List.length_cons, List.length_nil]; omega)
  · next hn =>
    exact termSat_offwidth_inert _ a
      (by simp only [List.length_cons, List.length_nil]; omega)

/-- `false ≠ b` forces `b = true`. -/
theorem satOfBits_eq_true_of_ne {a : List Bool} (h : (false : Bool) ≠ satOfBits a) :
    satOfBits a = true := by
  cases hl : satOfBits a with
  | false => rw [hl] at h; simp at h
  | true => rfl

/-- **THE ON POINT IS AUTOMATIC ON THE S0 SIDE:** a uniform certificate
resisting every s-term DNF always carries an ON point — the all-junk DNF
(s copies of the inert term) is correct on an all-OFF certificate, so an
all-OFF certificate cannot resist. Hence the S0 resistance schema forces
exactly what the converse transport's side condition asks, and on every
`B5C.CertInvC` instance the two schemata are an iff. -/
theorem resistsC_onPoint {n : Nat} {cert : List (List Bool)} {s : Nat}
    (hc : B5C.CertInvC s n cert) : ∃ a ∈ cert, satOfBits a = true := by
  obtain ⟨hunif, hsep, hres⟩ := hc
  cases s with
  | zero =>
    obtain ⟨a, ha, hne⟩ := hres [] (by simp)
    refine ⟨a, ha, satOfBits_eq_true_of_ne ?_⟩
    have hv : dnfVal [] a = false := by simp [dnfVal]
    rwa [hv] at hne
  | succ s' =>
    obtain ⟨a, ha, hne⟩ := hres (List.replicate (s' + 1) (junkTerm n)) (by simp)
    refine ⟨a, ha, satOfBits_eq_true_of_ne ?_⟩
    have hv : ∀ k : Nat, dnfVal (List.replicate k (junkTerm n)) a = false := by
      intro k
      induction k with
      | zero => simp [dnfVal]
      | succ k ih =>
        simp only [List.replicate]
        rw [B5C.dnfVal_cons, junkTerm_offwidth n a (hunif a ha), Bool.false_or, ih]
    rwa [hv (s' + 1)] at hne

/-- The constant-TRUE 1-cube at width n (the all-any full-width term): the
degenerate s-size circuit. -/
def anyTerm (n : Nat) : List Lit := List.replicate n Lit.any

theorem anyTerm_fires : ∀ (n : Nat) (a : List Bool), a.length = n →
    termSat (anyTerm n) a = true := by
  intro n
  induction n with
  | zero =>
    intro a ha
    cases a with
    | nil => rfl
    | cons b bs => simp at ha
  | succ n ih =>
    intro a ha
    cases a with
    | nil => rw [List.length_nil] at ha; omega
    | cons b bs =>
      have hbs : bs.length = n := by rw [List.length_cons] at ha; omega
      show litSat Lit.any b && termSat (anyTerm n) bs = true
      rw [ih bs hbs]
      rfl

/-- **THE CIRCUIT SIDE FORCES AN OFF POINT** (the slack's other end): the
constant-TRUE 1-cube is an s-size circuit (s ≥ 1) and errs exactly at an OFF
point, so a uniform certificate resisting every s-size DNF-circuit always
carries an OFF point. Combined with `resistsC_onPoint`: the banked S0
schema and the S1 schema force the same certificate shape (mixed ON/OFF),
and differ ONLY on the junk direction, which no receipt consumes. -/
theorem resistsCirc_offPoint {n : Nat} {cert : List (List Bool)} {s : Nat}
    (hc : CertInvCirc s n cert) (hs : 0 < s) : ∃ a ∈ cert, satOfBits a = false := by
  obtain ⟨hunif, hsep, hres⟩ := hc
  have hw : (anyTerm n).length = n := by simp [anyTerm, List.length_replicate]
  have hterms : (anyTerm n :: List.replicate (s - 1) (anyTerm n)).length = s := by
    rw [List.length_cons, List.length_replicate]
    omega
  have hwidth : ∀ t ∈ (anyTerm n :: List.replicate (s - 1) (anyTerm n)), t.length = n := by
    intro t ht
    rw [List.mem_cons] at ht
    rcases ht with ht | ht
    · rw [ht]; exact hw
    · rw [List.eq_of_mem_replicate ht]; exact hw
  obtain ⟨a, ha, hne⟩ := hres _ hterms
  refine ⟨a, ha, ?_⟩
  have hval : evalDNFC (anyTerm n :: List.replicate (s - 1) (anyTerm n)) a = true := by
    simp [evalDNFC, termEvalC_eq_termSat, anyTerm_fires n a (hunif a ha)]
  cases hl : satOfBits a with
  | false => rfl
  | true => rw [hval, hl] at hne; simp at hne

/-! ### 7. No constant-false gate in the width-free class (the slack is real) -/

/-- What each literal's accepted bit is: the witness wire for the cube. -/
def litBit : Lit → Bool
  | .zero => false
  | .one => true
  | .any => false

theorem termSat_litBit (t : List Lit) : termSat t (t.map litBit) = true := by
  induction t with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons, termSat, ih]
    cases l <;> rfl

/-- **NO CONSTANT-FALSE GATE EXISTS in the width-free S1 class:** every
full-width term fires on the input that reads each wire as its literal
accepts — so the constant-false function is the exact slack between the
banked S0 quantifier (which admits inert junk) and the s-size circuit class,
and no s-size circuit represents it. Named; no receipt consumes it (the
junk direction of the transport is never needed — see §5–6). -/
theorem full_width_term_satisfiable (t : List Lit) :
    ∃ a : List Bool, a.length = t.length ∧ termSat t a = true :=
  ⟨t.map litBit, by rw [List.length_map], termSat_litBit t⟩

/-! ### 8. BR2 — the banked rung, packaged in ReceiptGeneral's ∀k form -/

/-- **BR2 — THE S0 → S1 RUNG, BANKED** (the width-free transport of the
banked general receipt): for every k, every 1-size DNF-circuit over the
width-(k+4) patterns errs on one of the three canonical points. This is
`ReceiptGeneral`'s ∀k form — the kernel-proven BR1 statement, whose k
quantifier is already width-free (no window ceiling: k is arbitrary) —
restated in the circuit vocabulary with the evaluation rewritten along
`evalDNFC_eq_dnfVal`. The certificate is the corrected form: uniform length
k+4, mutually OFF-separated, mixed ON/OFF (two ON points, one OFF - the kernel-verified labels, ReceiptA3.lean). The
window receipts (Receipt8 at n = 8, Receipt10w at n = 10) are the fixed-n
decidable instances of this same schema; the ∀k form is the banked one and
is what BR2 transports. -/
theorem bridge_BR2_rung1 : ∀ (k : Nat) (terms : List (List Lit)), terms.length = 1 →
    (∀ t ∈ terms, t.length = k + 4) →
    ∃ a ∈ A3set k, evalDNFC terms a ≠ satOfBits a := by
  intro k terms h1 h2
  rcases terms with _ | ⟨t, ts⟩
  · exact absurd h1 (by simp)
  · have hts : ts = [] := by
      cases ts with
      | nil => rfl
      | cons x xs =>
        exfalso
        simp only [List.length_cons] at h1
        have h0 : (x :: xs).length = 0 := by omega
        rw [List.length_cons] at h0
        omega
    subst hts
    have hp : t.length = k + 4 := h2 t (by simp)
    obtain ⟨a, ha, herr⟩ := receipt_general k t hp
    refine ⟨a, ha, ?_⟩
    rw [evalDNFC_eq_dnfVal, Closure.dnfVal_single]
    intro he
    rw [he] at herr
    simp at herr

/-- **BR2's corrected-invariant packaging at rung one** (the same ∀k width
freedom, read through `TrackInvCirc`): the canonical certificate carries the
circuit-vocabulary invariant at s = 1. The lift direction (window to
uniform-n, and the step to s > 1) is NOT claimed here: it is the banked S0
frontier (`B5C.trackInvC_step_exists`'s named selection remainder), and BR2
adds nothing to it — this rung is the transport, not new mathematics. -/
theorem trackInvCirc_one_banked : TrackInvCirc 1 := trackInvCirc_one
