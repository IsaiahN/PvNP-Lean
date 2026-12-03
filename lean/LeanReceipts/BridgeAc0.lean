import LeanReceipts.Statement
import LeanReceipts.Bridge
import LeanReceipts.Block5c
import Mathlib.Tactic

/-!
# B6 / BR3-a — THE AC0/S2 RUNG'S FIRST SESSION: the measure decision

The third bridge rung's first Lean session (per
`record/data/bridge_br3_ac0_rung_paper_form.md`, §6: BR3-a is the measure
decision — the M1-kill, the `Ac0Circ3` encoding with `ac0Size` pinned at the
gate-count default, the support-w fragment, and the measure-parameterized
§1 schema — and NO receipt). This stands on BR2's banked ground
(`Bridge.lean`: `evalDNFC = dnfVal`, `ResistsCirc` / `CertInvCirc` /
`TrackInvCirc`, the junk-slack analysis) and reuses its idioms verbatim.

§1. THE ENCODING. `Ac0Circ3` is the depth-3 circuit in the paper-form §3's
shape: the bottom layer = literal gates (each of the gate's literals reads
one wire: positional — the gate's `j`-th literal reads wire `j`, polarity =
the `Lit`), the middle layer = AND-gates over arbitrary literal lists
(unbounded fan-in), the top = an OR over arbitrary middle gates. The data
carries the wire-indexed READING, not the typed one: a middle gate
evaluates through `Bridge.termGates` (wire `j` = position `j`, `getD false`
past the input's end), so a gate is width-free by construction — this is
exactly the slack Bridge named (`offwidth_mismatch`), now LIVE on the
attacking side (`attack_junk_alive` below).

§2. THE TWO MEASURES. `m1Size c` = the top OR's fan-in — THE S1 MEASURE
RE-USED (`Bridge.dnfSize`'s bookkeeping, exactly). `ac0Size c` = 1 + the
number of middle gates — THE GATE-COUNT DEFAULT per the paper-form's
pricing (the top OR gate + the middle AND gates; the bottom literal gates
are free). The measure is the rung's live decision, so the schema (§2
below) carries it as an explicit parameter and is NOT re-cut when the
decision moves.

§3. THE SUPPORT-w FRAGMENT. `midSupport g` = the number of distinct wires
the gate's literals touch — in the positional reading the touched wires are
`0 .. g.length - 1`, all distinct, so the count IS the literal count, and it
is `Bridge.termWidth` verbatim (`midSupport_eq_termWidth`). `supportW c w` =
every middle gate reads ≤ w distinct wires — the paper-form §3 Route A's
class, stated as a predicate over `Ac0Circ3`.

§4. THE M1-KILL (`defeats_by_pointTerms`, `ac0_m1_dead`). Under the M1
measure, for any uniform certificate and any size s ≥ (the number of ON
points), the point-term construction — one full-width term per ON point
(the conjunction of the literals fixing all wires to that point's bits),
padded with wire-inert past-width junk gates — is a depth-3 circuit with
top fan-in exactly s that is CORRECT ON THE WHOLE CERTIFICATE. Hence the
certificate fails to resist (∃ c correct-on-cert KILLS the resistance
clause; this is NOT a resistance claim — the kill's quantifier structure is
`∃ c, ∀ a ∈ cert, evalAC0 c a = satOfBits a`, the pointwise negation of
`ResistsAC0`). The all-OFF case needs no ON point at all: the empty OR
(plus padding) is correct there — the kill is stated generally, its
threshold is `onCount cert`. `ac0_m1_dead` is the schema-falsity form:
`¬ ResistsAC0 m1Size cert s` whenever `onCount cert ≤ s`. The forcing
corollaries (`certInvAC0_m1_forces_onCount`,
`certInvAC0_size_forces_onCount`) pin what the kill leaves: a certificate
resisting either measure at size s must be ON-heavy (more ON points than
the measure's middle-gate budget) — the tower shape is FORCED by the kill,
not defeated. The padding gap the paper-form's falsifier F-BR3-1 names is
real and is NAMED, not papered over: at sizes s < onCount cert the
point-term construction does not fit, and whether some uniform certificate
resists M1-size-s circuits there is open (REMAINDER R1).

§5. THE SCHEMA + THE TRANSPORTS. `ResistsAC0` / `CertInvAC0` /
`TrackInvAC0` mirror `Bridge.ResistsCirc` / `CertInvCirc` / `TrackInvCirc`
(the paper-form §1's three clauses preserved EXACTLY: uniform length,
`MutuallySep`, and "every class member errs on SOME certificate point"),
with the quantified class changed to `Ac0Circ3` and the measure an explicit
parameter. Banked transports: (i) the embedding — an s-term DNF IS a
depth-3 circuit (`embedDNF`, the identity on the data; only the reading
changes), with the evaluation agreement on the full-width image
(`evalAC0_embedDNF_eq_dnfVal_fullwidth`) and the image transport
`err_embedDNF_of_resistsC`; (ii) the M1-resistance transport DOWN to the
S0/S1 receipts (`resistsC_of_resistsAC0m1`, `resistsCirc_of_resistsAC0m1`)
— unconditional in the uniformity hypothesis, because the wire reading
DOES have inert attacking gates (past-width junk: the all-padding circuit
is correct on any uniform certificate, which is what closes the all-junk
case that needed Bridge's ON-point side condition on the typed side). The
converse transports need the attacking-side junk normalization and are
NAMED, not banked (REMAINDERS R3/R4 below).

SCOPE: BR3-a banks NO receipts (the paper-form: "no receipts") — the
encoding, the measures, the support-w fragment, the kill and the schema
only. Every definition below is a FILTER on the receipts, never a claim
about SAT or circuits. There is NO P = NP claim and NO P != NP claim of any
kind here or downstream. A rung that fails is a banked negative.
-/

set_option maxHeartbeats 100000000

/-! ### 0. The bit-level helpers -/

/-- The polarity literal that ACCEPTS exactly the bit `b`: `true` → the
wire itself, `false` → the negated wire. -/
def bitLit : Bool → Lit
  | true => Lit.one
  | false => Lit.zero

@[simp] theorem litGate_bitLit_self (b : Bool) : litGate (bitLit b) b = true := by
  cases b <;> rfl

/-- The accepting literal refuses the other bit. -/
theorem litGate_bitLit_ne {b c : Bool} (h : b ≠ c) : litGate (bitLit b) c = false := by
  cases b <;> cases c <;> simp_all [litGate, bitLit, litSat]

/-- Past the input's end every wire reads `false` (`getD`'s fallback). -/
theorem getD_offlen (a : List Bool) : ∀ i : Nat, a.length ≤ i → a.getD i false = false := by
  induction a with
  | nil => intro i _; rfl
  | cons b bs ih =>
    intro i h
    cases i with
    | zero => simp at h
    | succ j =>
      have hbs : bs.length ≤ j := by
        simp only [List.length_cons] at h
        omega
      show bs.getD j false = false
      exact ih j hbs

/-! ### 1. The encoding: `Ac0Circ3`, the evaluation, the two measures,
the support-w fragment (the paper-form §3's shape, §6's piece 2) -/

/-- **THE DEPTH-3 CIRCUIT** (the paper-form §3's shape): the top is an OR
over a list of middle gates; each middle gate is an AND over a list of
literals (unbounded fan-in — an arbitrary literal list, with `Lit.any` as
the inert filler for skipped wires); the bottom layer is the literal gates
themselves (positional: the gate's `j`-th literal reads wire `j`, polarity
= the `Lit`). The data is a term list — the SAME data as BR2's DNF — but
the READING is the wire-indexed one (`midEval` via `Bridge.termGates`), so
the circuit is width-free by construction: a middle gate longer than the
input reads past the end instead of being length-stuck. -/
inductive Ac0Circ3 : Type where
  | mk : List (List Lit) → Ac0Circ3

/-- The middle gates of a circuit (the top OR's disjuncts). -/
def Ac0Circ3.gates : Ac0Circ3 → List (List Lit)
  | .mk gs => gs

/-- The middle gate's evaluation: the AND over its literals, the `j`-th
literal reading wire `j` of the input (`Bridge.termGates`'s wire-indexed
reading, verbatim; the empty conjunction is the constant-TRUE gate). -/
def midEval (g : List Lit) (a : List Bool) : Bool := termGates g a 0

/-- The depth-3 circuit's evaluation: the top OR over the middle gates. -/
def evalAC0 (c : Ac0Circ3) (a : List Bool) : Bool :=
  c.gates.any (fun g => midEval g a)

theorem evalAC0_mk (gs : List (List Lit)) (a : List Bool) :
    evalAC0 (Ac0Circ3.mk gs) a = gs.any (fun g => midEval g a) := rfl

theorem evalAC0_nil (a : List Bool) : evalAC0 (Ac0Circ3.mk []) a = false := rfl

theorem evalAC0_cons (t : List Lit) (ts : List (List Lit)) (a : List Bool) :
    evalAC0 (Ac0Circ3.mk (t :: ts)) a = (midEval t a || evalAC0 (Ac0Circ3.mk ts) a) := rfl

/-- **THE M1 MEASURE — THE S1 MEASURE RE-USED:** the top OR's fan-in, the
number of middle gates. This is `Bridge.dnfSize`'s bookkeeping exactly; the
paper-form §2's M1 catastrophe lives here. -/
def m1Size (c : Ac0Circ3) : Nat := c.gates.length

/-- **THE GATE-COUNT MEASURE (the honest default, per the paper-form's
pricing):** the top OR gate + the middle AND gates; the bottom literal
gates are free ("literal inputs free, AND/OR gates counted"). -/
def ac0Size (c : Ac0Circ3) : Nat := 1 + c.gates.length

/-- The measures' definitional readings at the constructor. -/
theorem m1Size_mk (gs : List (List Lit)) : m1Size (Ac0Circ3.mk gs) = gs.length := rfl

theorem ac0Size_mk (gs : List (List Lit)) : ac0Size (Ac0Circ3.mk gs) = 1 + gs.length := rfl

/-- A middle gate's support: the number of DISTINCT wires its literals
touch. In the positional reading the gate's `j`-th literal reads wire `j`,
so the touched wires are `0 .. g.length - 1`, all distinct — the count IS
the literal count, and it is `Bridge.termWidth` verbatim. -/
def midSupport (g : List Lit) : Nat := g.length

/-- The support measure is `Bridge.termWidth` (recorded at S1, never
counted) — the support-w fragment makes it count. -/
theorem midSupport_eq_termWidth (g : List Lit) : midSupport g = termWidth g := rfl

/-- **THE SUPPORT-w FRAGMENT** (the paper-form §3 Route A's class): every
middle gate reads at most `w` distinct wires. -/
def supportW (c : Ac0Circ3) (w : Nat) : Prop := ∀ g ∈ c.gates, midSupport g ≤ w

/-! ### 2. THE SCHEMA (the paper-form §1, measure-parameterized) -/

/-- **THE S2 RESISTANCE CLAUSE, measure-parameterized** — the paper-form
§1's schema verbatim with the size measure an explicit parameter so the
measure decision is revisable without re-cutting the schema: every class
member of the pinned measure errs on SOME certificate point. -/
def ResistsAC0 (measure : Ac0Circ3 → Nat) (cert : List (List Bool)) (s : Nat) : Prop :=
  ∀ c : Ac0Circ3, measure c = s →
    ∃ a ∈ cert, evalAC0 c a ≠ satOfBits a

/-- The corrected invariant's certificate-level body in the AC0 vocabulary
— the paper-form §1's three clauses preserved EXACTLY (uniform length,
`MutuallySep`, the resistance clause) with the witnesses taken as
parameters, mirroring `B5C.CertInvC` / `Bridge.CertInvCirc`. -/
def CertInvAC0 (measure : Ac0Circ3 → Nat) (s : Nat) (n : Nat)
    (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsAC0 measure cert s

/-- **THE WINDOW-FORM SCHEMA `G_S2^win(s)`** (the paper-form §1's
`TrackInvAC0`, verbatim, measure-parameterized) — the corrected invariant
in the AC0 vocabulary, mirroring `Bridge.TrackInvCirc`. -/
def TrackInvAC0 (measure : Ac0Circ3 → Nat) (s : Nat) : Prop :=
  ∃ (n : Nat) (cert : List (List Bool)),
    (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsAC0 measure cert s

/-- The certificate's ON points (the points the label reads TRUE). -/
def onPts (cert : List (List Bool)) : List (List Bool) :=
  cert.filter (fun a : List Bool => satOfBits a)

/-- The certificate's ON-point count — the M1-kill's threshold. -/
def onCount (cert : List (List Bool)) : Nat := (onPts cert).length

/-! ### 3. The two readings: the full-width agreement, the wire-inert
padding, the junk slack alive on the attacking side -/

/-- **THE FULL-WIDTH AGREEMENT** (the two readings agree exactly on the
full-width fragment — the paper-form's "at least on full-width terms"): the
wire-indexed evaluation of a term list whose every gate has the input's
width IS the toy's `dnfVal`. This is Bridge's `termGates_full` lifted
through the OR, gate by gate. -/
theorem evalAC0_eq_dnfVal_aux (a : List Bool) : ∀ terms : List (List Lit),
    (∀ t ∈ terms, t.length = a.length) →
    evalAC0 (Ac0Circ3.mk terms) a = dnfVal terms a := by
  intro terms
  induction terms with
  | nil => intro _; rfl
  | cons t ts ih =>
    intro hwidth
    rw [evalAC0_cons, B5C.dnfVal_cons]
    show (termGates t a 0 || evalAC0 (Ac0Circ3.mk ts) a) = (termSat t a || dnfVal ts a)
    rw [termGates_full t a (hwidth t (by simp)),
      ih (fun u hu => hwidth u (by rw [List.mem_cons]; exact Or.inr hu))]

theorem evalAC0_eq_dnfVal_fullwidth (terms : List (List Lit)) (a : List Bool)
    (hwidth : ∀ t ∈ terms, t.length = a.length) :
    evalAC0 (Ac0Circ3.mk terms) a = dnfVal terms a :=
  evalAC0_eq_dnfVal_aux a terms hwidth

/-- The wire-inert padding gate: `n` inert-true `any` literals and then a
`one` literal at wire `n`. On every width-`n` input the last literal reads
`false` (past the end) and kills the AND — so the gate NEVER fires on a
width-`n` input. This is the attacking side's junk: Bridge's `junkTerm` is
the TYPED reading's inert junk; the wire reading's inert junk is this
gate — the two inert classes differ (`attack_junk_alive` below). -/
def junkGate (n : Nat) : List Lit := List.replicate n Lit.any ++ [Lit.one]

/-- The last-literal decomposition of a one-element tail. -/
theorem termGates_append_last : ∀ (xs : List Lit) (l : Lit) (a : List Bool) (i : Nat),
    termGates (xs ++ [l]) a i =
      (termGates xs a i && litGate l (a.getD (i + xs.length) false)) := by
  intro xs
  induction xs with
  | nil => intro l a i; simp [termGates]
  | cons x xs ih =>
    intro l a i
    simp only [List.cons_append, List.length_cons, termGates]
    rw [ih l a (i + 1), Bool.and_assoc,
      show i + 1 + xs.length = i + (xs.length + 1) from by omega]

/-- **THE WIRE-INERT JUNK, certified:** the padding gate never fires on a
width-`n` input. (The paper-form §2: "pad to exact fan-in s with inert
middle gates" — this is the inert middle gate.) -/
theorem termGates_junkGate (n : Nat) (a : List Bool) (ha : a.length = n) :
    midEval (junkGate n) a = false := by
  show termGates (List.replicate n Lit.any ++ [Lit.one]) a 0 = false
  rw [termGates_append_last, List.length_replicate, Nat.zero_add, getD_offlen a n (by omega)]
  simp [litGate, litSat]

/-- Padding with the wire-inert junk gate never changes the evaluation on a
width-`n` input (junk placed in FRONT of the live gates — the front-padding
form the transports consume). -/
theorem evalAC0_pad_front (n : Nat) (live : List (List Lit)) (k : Nat) (a : List Bool)
    (ha : a.length = n) :
    evalAC0 (Ac0Circ3.mk (List.replicate k (junkGate n) ++ live)) a
      = evalAC0 (Ac0Circ3.mk live) a := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrep : List.replicate (k + 1) (junkGate n)
        = junkGate n :: List.replicate k (junkGate n) := rfl
    rw [hrep, List.cons_append, evalAC0_cons, ih,
      termGates_junkGate n a ha, Bool.false_or]

/-- **THE JUNK SLACK IS ALIVE ON THE ATTACKING SIDE** (the exhibit, Bridge's
`offwidth_mismatch` re-read): a TYPED-inert attacking gate (length ≠ input
width) still FIRES in the wire-indexed reading. This is exactly why the
converse transports (S0/S1 receipts → unrestricted AC0 resistance) are a
named remainder and not a banked instance: the typed reading's inertness
argument does not see the attacking gates the wire reading fires. -/
theorem attack_junk_alive :
    termSat [Lit.zero] [false, false] = false ∧
      termGates [Lit.zero] [false, false] 0 = true := by
  refine ⟨termSat_offwidth_inert _ _ (by simp), ?_⟩
  simp [termGates, litGate, litSat]

/-! ### 4. THE M1-KILL (the paper-form §6's piece 1: `defeats_by_pointTerms`
/ `ac0_m1_dead`) -/

/-- The point-term of one point: the full-width term fixing every wire to
the point's own bit (wire `j` gets the literal accepting exactly `a[j]`). -/
def pointTerm (a : List Bool) : List Lit := a.map bitLit

/-- A point-term fires on its own point. -/
theorem termSat_pointTerm_self (a : List Bool) : termSat (pointTerm a) a = true := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    show (litGate (bitLit x) x && termSat (pointTerm xs) xs) = true
    rw [ih, litGate_bitLit_self]
    rfl

/-- A point-term refuses every OTHER same-width point: the two points
differ at some wire, and the point-term's literal there accepts only its
own point's bit. (The proof shape is Block4's `Step.offSeparated_of_ne`:
distinct Bool-lists differ at some index.) -/
theorem termSat_pointTerm_refuses : ∀ (a b : List Bool), a.length = b.length → a ≠ b →
    termSat (pointTerm a) b = false := by
  intro a
  induction a with
  | nil =>
    intro b hlen hne
    cases b with
    | nil => exact absurd rfl hne
    | cons y ys =>
      rw [List.length_nil] at hlen
      exact absurd hlen (by simp)
  | cons x xs ih =>
    intro b hlen hne
    cases b with
    | nil =>
      rw [List.length_cons] at hlen
      exact absurd hlen (by simp)
    | cons y ys =>
      show (litGate (bitLit x) y && termSat (pointTerm xs) ys) = false
      by_cases hxy : x = y
      · have hne' : xs ≠ ys := fun he => hne (by rw [hxy, he])
        have hlen' : xs.length = ys.length := by
          rw [List.length_cons, List.length_cons] at hlen
          omega
        rw [ih ys hlen' hne', Bool.and_false]
      · rw [litGate_bitLit_ne hxy, Bool.false_and]

/-- **THE POINT-TERM CIRCUIT IS CORRECT ON THE WHOLE CERTIFICATE:** the OR
over the ON points' point-terms classifies every certificate point
correctly — on an ON point its own term fires; on an OFF point every
point-term is refused (the term's point differs from the input at some
wire, and the AND dies there). No correctness is claimed OFF-cert: the
resistance clause only demands an error SOMEWHERE ON CERT, so a circuit
correct on cert does not err and cannot be resisted. -/
theorem evalAC0_pointTerms_onCert (n : Nat) (cert : List (List Bool)) (a : List Bool)
    (hunif : ∀ b ∈ cert, b.length = n) (ha : a ∈ cert) :
    evalAC0 (Ac0Circ3.mk ((onPts cert).map pointTerm)) a = satOfBits a := by
  cases hsat : satOfBits a with
  | true =>
    have hamem : a ∈ onPts cert := List.mem_filter.mpr ⟨ha, hsat⟩
    show ((onPts cert).map pointTerm).any (fun g => midEval g a) = true
    rw [List.any_eq_true]
    refine ⟨pointTerm a, List.mem_map_of_mem hamem, ?_⟩
    show termGates (pointTerm a) a 0 = true
    rw [termGates_full (pointTerm a) a (by simp [pointTerm]), termSat_pointTerm_self]
  | false =>
    show ((onPts cert).map pointTerm).any (fun g => midEval g a) = false
    rw [List.any_eq_false]
    intro g hg
    obtain ⟨a', ha'mem, rfl⟩ := List.mem_map.mp hg
    have ha'cert : a' ∈ cert := (List.mem_filter.mp ha'mem).1
    have ha'sat : satOfBits a' = true := (List.mem_filter.mp ha'mem).2
    have hne : a' ≠ a := by
      intro he
      rw [he] at ha'sat
      exact absurd ha'sat (by rw [hsat]; simp)
    have href : midEval (pointTerm a') a = false := by
      show termGates (pointTerm a') a 0 = false
      rw [termGates_full (pointTerm a') a (by
          have h1 : (pointTerm a').length = a'.length := by simp [pointTerm]
          rw [h1, hunif a' ha'cert, hunif a ha]),
        termSat_pointTerm_refuses a' a (by rw [hunif a' ha'cert, hunif a ha]) hne]
    rw [href]
    simp

/-- **THE M1-KILL, CONSTRUCTION FORM** (the paper-form §6's piece 1): for
any uniform certificate, at any size s ≥ the certificate's ON count, there
is a depth-3 circuit with top fan-in EXACTLY s that is correct on the whole
certificate: the ON points' point-terms (one full-width term per ON point,
top fan-in ≤ |ON cert points|) padded to exactly s gates with wire-inert
past-width junk gates. The certificate MUST contain at least one ON point
for the circuit to output TRUE there — and if it contains NONE (all-OFF),
the padding-only circuit is already correct, so the kill holds there too,
even easier: the statement is general, the threshold is `onCount cert`.
The exact-fan-in padding gap (s < onCount cert) is NOT papered over: see
REMAINDER R1 in §7. -/
theorem defeats_by_pointTerms (n : Nat) (cert : List (List Bool)) (s : Nat)
    (hunif : ∀ a ∈ cert, a.length = n) (hs : onCount cert ≤ s) :
    ∃ c : Ac0Circ3, m1Size c = s ∧ ∀ a ∈ cert, evalAC0 c a = satOfBits a := by
  have hc : (onPts cert).length ≤ s := hs
  refine ⟨Ac0Circ3.mk (List.replicate (s - (onPts cert).length) (junkGate n)
      ++ (onPts cert).map pointTerm), ?_, fun a ha => ?_⟩
  · show (List.replicate (s - (onPts cert).length) (junkGate n)
      ++ (onPts cert).map pointTerm).length = s
    rw [List.length_append, List.length_replicate, List.length_map]
    omega
  · rw [evalAC0_pad_front n ((onPts cert).map pointTerm) (s - (onPts cert).length) a
      (hunif a ha)]
    exact evalAC0_pointTerms_onCert n cert a hunif ha

/-- **THE M1-KILL, SCHEMA-FALSITY FORM** (the paper-form §2's `ac0_m1_dead`):
under the M1 measure (the S1 measure re-used), a uniform certificate does
NOT resist at any size s ≥ its ON count — the point-term circuit defeats
it. THE QUANTIFIER STRUCTURE IS THE KILL'S: ∃ c correct-on-cert kills the
resistance clause; this is NOT a resistance claim. The paper-form's
"G_S2^win(s) FALSE at every width" is banked HERE exactly in this form:
the kill fires at every width, at every s ≥ onCount cert (and at every s ≥ 0
on all-OFF certificates, where onCount = 0). What remains open is the
s < onCount cert window (REMAINDER R1). -/
theorem ac0_m1_dead (n : Nat) (cert : List (List Bool)) (s : Nat)
    (hunif : ∀ a ∈ cert, a.length = n) (hs : onCount cert ≤ s) :
    ¬ ResistsAC0 m1Size cert s := by
  intro h
  obtain ⟨c, hsize, hcorr⟩ := defeats_by_pointTerms n cert s hunif hs
  obtain ⟨a, ha, hne⟩ := h c hsize
  exact hne (hcorr a ha)

/-- The M1-kill under the GATE-COUNT measure: the same construction, the
size paid as 1 (the top OR) + the middle gates, so the kill fires at every
s ≥ onCount cert + 1. -/
theorem defeats_by_pointTerms_gatecount (n : Nat) (cert : List (List Bool)) (s : Nat)
    (hunif : ∀ a ∈ cert, a.length = n) (hs : onCount cert + 1 ≤ s) :
    ∃ c : Ac0Circ3, ac0Size c = s ∧ ∀ a ∈ cert, evalAC0 c a = satOfBits a := by
  have hc : (onPts cert).length + 1 ≤ s := hs
  obtain ⟨c, hsize, hcorr⟩ := defeats_by_pointTerms n cert (s - 1) hunif (by omega)
  refine ⟨c, ?_, hcorr⟩
  have h1 : ac0Size c = m1Size c + 1 := by
    cases c with
    | mk gs => show 1 + gs.length = gs.length + 1; omega
  rw [h1, hsize]
  omega

/-- The gate-count schema-falsity form: no uniform certificate resists at
any size s ≥ onCount cert + 1. -/
theorem ac0_m1_dead_gatecount (n : Nat) (cert : List (List Bool)) (s : Nat)
    (hunif : ∀ a ∈ cert, a.length = n) (hs : onCount cert + 1 ≤ s) :
    ¬ ResistsAC0 ac0Size cert s := by
  intro h
  obtain ⟨c, hsize, hcorr⟩ := defeats_by_pointTerms_gatecount n cert s hunif hs
  obtain ⟨a, ha, hne⟩ := h c hsize
  exact hne (hcorr a ha)

/-- **THE KILL'S FORCE, M1 FORM:** a uniform certificate resisting every
M1-size-s circuit must carry STRICTLY MORE than s ON points — the tower
shape (more ON points than the size budget) is FORCED by the kill, not
defeated. (The banked tower data agrees: the canonical 3-point antichecker
resists size-1 and carries 2 ON points; at size 2 the covering pair is
correct on it — the s = 2 wall, positively certified at S0.) -/
theorem certInvAC0_m1_forces_onCount {s n : Nat} {cert : List (List Bool)}
    (h : CertInvAC0 m1Size s n cert) : s < onCount cert := by
  obtain ⟨hunif, _, hres⟩ := h
  by_contra hle
  exact ac0_m1_dead n cert s hunif (by omega) hres

/-- **THE KILL'S FORCE, GATE-COUNT FORM:** a uniform certificate resisting
every gate-count-s circuit must carry at least s ON points (the point-terms
alone would not fit under the budget otherwise). -/
theorem certInvAC0_size_forces_onCount {s n : Nat} {cert : List (List Bool)}
    (h : CertInvAC0 ac0Size s n cert) : s ≤ onCount cert := by
  obtain ⟨hunif, _, hres⟩ := h
  by_contra hlt
  exact ac0_m1_dead_gatecount n cert s hunif (by omega) hres

/-- The window form of the M1 forcing corollary: any `G_S2^win(s)` witness
under M1 is an ON-heavy certificate. -/
theorem trackInvAC0_m1_forces_onCount {s : Nat} (h : TrackInvAC0 m1Size s) :
    ∃ (n : Nat) (cert : List (List Bool)),
      CertInvAC0 m1Size s n cert ∧ s < onCount cert := by
  obtain ⟨n, cert, hunif, hsep, hres⟩ := h
  exact ⟨n, cert, ⟨hunif, hsep, hres⟩, certInvAC0_m1_forces_onCount ⟨hunif, hsep, hres⟩⟩

/-- The window form of the gate-count forcing corollary. -/
theorem trackInvAC0_size_forces_onCount {s : Nat} (h : TrackInvAC0 ac0Size s) :
    ∃ (n : Nat) (cert : List (List Bool)),
      CertInvAC0 ac0Size s n cert ∧ s ≤ onCount cert := by
  obtain ⟨n, cert, hunif, hsep, hres⟩ := h
  exact ⟨n, cert, ⟨hunif, hsep, hres⟩, certInvAC0_size_forces_onCount ⟨hunif, hsep, hres⟩⟩

/-! ### 5. The transports (the paper-form §6's piece 3: the trivial
instances banked as far as they go; the remainders named in §7) -/

/-- **THE EMBEDDING, S0 → S2:** an s-term DNF IS a depth-3 circuit — the
embedding is the identity on the data (each term = one middle gate over its
literals; the top = the OR); only the reading changes (typed →
wire-indexed). -/
def embedDNF (terms : List (List Lit)) : Ac0Circ3 := Ac0Circ3.mk terms

/-- The embedding preserves the S1 measure exactly (the top fan-in IS the
term count — `Bridge.dnfSize` verbatim). -/
theorem m1Size_embedDNF (terms : List (List Lit)) :
    m1Size (embedDNF terms) = dnfSize terms := rfl

/-- The embedding's gate-count: 1 (the top OR) + one middle gate per term —
an s-term DNF is an ac0Size-(s+1) circuit. -/
theorem ac0Size_embedDNF (terms : List (List Lit)) :
    ac0Size (embedDNF terms) = dnfSize terms + 1 := by
  have h1 : ac0Size (embedDNF terms) = 1 + terms.length := rfl
  have h2 : dnfSize terms = terms.length := rfl
  omega

/-- **THE EMBEDDING'S EVALUATION AGREEMENT** (the paper-form §6: "the
embedding evalAC0(embed(c)) = dnfVal … at least on full-width terms"): on
the full-width image the two readings agree pointwise, no side condition
beyond the gates' width. -/
theorem evalAC0_embedDNF_eq_dnfVal_fullwidth (terms : List (List Lit)) (a : List Bool)
    (hwidth : ∀ t ∈ terms, t.length = a.length) :
    evalAC0 (embedDNF terms) a = dnfVal terms a :=
  evalAC0_eq_dnfVal_fullwidth terms a hwidth

/-- **THE EMBEDDING TRANSPORT ON THE FULL-WIDTH IMAGE** (the trivial
instance the paper-form §6 names): every s-term full-width DNF the S0
receipt resists is, read wire-indexed, an s-fan-in depth-3 circuit the S2
schema resists at the same size. Banked in this width-restricted form only;
the unrestricted form is REMAINDER R3. -/
theorem err_embedDNF_of_resistsC {n : Nat} {cert : List (List Bool)} {s : Nat}
    (hunif : ∀ a ∈ cert, a.length = n) (h : B5C.ResistsC cert s) (terms : List (List Lit))
    (hlen : terms.length = s) (hwidth : ∀ t ∈ terms, t.length = n) :
    ∃ a ∈ cert, evalAC0 (embedDNF terms) a ≠ satOfBits a := by
  obtain ⟨a, ha, hne⟩ := h terms hlen
  refine ⟨a, ha, ?_⟩
  rw [evalAC0_embedDNF_eq_dnfVal_fullwidth terms a (fun t ht => by
    rw [hwidth t ht, hunif a ha])]
  exact hne

/-- **THE M1-RESISTANCE TRANSPORT DOWN TO S0 (unconditional in the
uniformity hypothesis):** a uniform certificate resisting every M1-size-s
depth-3 circuit resists every s-term DNF. The junk closes BOTH ways: the
typed reading's live part is the full-width filter (`dnfVal_eq_live`), and
the all-junk case needs no ON-point side condition here — the wire reading
HAS a correct-on-cert attacker for that case, namely the all-padding
circuit of wire-inert junk gates (which is what Bridge's §7 says the TYPED
width-free class lacks; the two readings' inert classes genuinely differ).
The proof mirrors Bridge's `resistsC_of_resistsCirc`, with the ON-point
side condition discharged by the padding circuit instead of assumed. -/
theorem resistsC_of_resistsAC0m1 {n : Nat} {cert : List (List Bool)} {s : Nat}
    (hunif : ∀ a ∈ cert, a.length = n) (h : ResistsAC0 m1Size cert s) :
    B5C.ResistsC cert s := by
  intro terms hlen
  have hle : (terms.filter (fun t : List Lit => t.length = n)).length ≤ s := by
    have h0 := List.length_filter_le (fun t : List Lit => t.length = n) terms
    omega
  by_cases hempty : (terms.filter (fun t : List Lit => t.length = n)) = []
  · -- the all-junk DNF: constant-false on the certificate.
    by_cases hon : ∃ a₀ ∈ cert, satOfBits a₀ = true
    · -- the ON point errs (the typed junk is inert at width n).
      obtain ⟨a₀, ha₀, hlab⟩ := hon
      refine ⟨a₀, ha₀, ?_⟩
      rw [dnfVal_eq_live n terms a₀ (hunif a₀ ha₀), hempty]
      show (false : Bool) ≠ satOfBits a₀
      rw [hlab]
      simp
    · -- no ON point: the M1-kill itself kills `h` (the padding-only circuit
      -- is correct on cert, so no M1-size-s resistance can hold).
      exfalso
      have hnil : onPts cert = [] :=
        List.filter_eq_nil_iff.mpr (fun a ha hs => hon ⟨a, ha, hs⟩)
      have h0 : onCount cert = 0 := by
        show (onPts cert).length = 0
        simp [hnil]
      obtain ⟨c, hsize, hcorr⟩ :=
        defeats_by_pointTerms n cert s hunif (by rw [h0]; omega)
      obtain ⟨a, ha, hne⟩ := h c hsize
      exact hne (hcorr a ha)
  · -- the live part: pad with wire-inert junk to exactly s gates and read
    -- the err point off the M1 clause.
    obtain ⟨t₀, ht₀mem⟩ :=
      List.exists_mem_of_ne_nil (terms.filter (fun t : List Lit => t.length = n)) hempty
    have hpadlen : (List.replicate
        (s - (terms.filter (fun t : List Lit => t.length = n)).length) (junkGate n)
        ++ terms.filter (fun t : List Lit => t.length = n)).length = s := by
      rw [List.length_append, List.length_replicate]
      omega
    obtain ⟨a, ha, hne⟩ := h (Ac0Circ3.mk (List.replicate
        (s - (terms.filter (fun t : List Lit => t.length = n)).length) (junkGate n)
        ++ terms.filter (fun t : List Lit => t.length = n))) hpadlen
    refine ⟨a, ha, ?_⟩
    rw [dnfVal_eq_live n terms a (hunif a ha),
      ← evalAC0_eq_dnfVal_fullwidth
        (terms.filter (fun t : List Lit => t.length = n)) a
        (fun t ht => by
          have hw : t.length = n := by simpa using (List.mem_filter.mp ht).2
          rw [hw, hunif a ha]),
      ← evalAC0_pad_front n (terms.filter (fun t : List Lit => t.length = n))
        (s - (terms.filter (fun t : List Lit => t.length = n)).length) a (hunif a ha)]
    exact hne

/-- The same transport to the S1 schema (`Bridge.ResistsCirc`), via the
banked `evalDNFC = dnfVal`. -/
theorem resistsCirc_of_resistsAC0m1 {n : Nat} {cert : List (List Bool)} {s : Nat}
    (hunif : ∀ a ∈ cert, a.length = n) (h : ResistsAC0 m1Size cert s) :
    ResistsCirc cert s := by
  have h0 := resistsC_of_resistsAC0m1 hunif h
  intro terms hlen
  obtain ⟨a, ha, hne⟩ := h0 terms hlen
  refine ⟨a, ha, ?_⟩
  rwa [evalDNFC_eq_dnfVal]

/-! ### 6. The support-w fragment's first census row (the encoding's own
consistency check, no receipt) -/

/-- The point-term circuit lies in the support-n fragment (each point-term
reads exactly the width's n wires) — the fragment the Route-A flattening
(§3 of the paper-form) will price. Stated as the encoding's own consistency
row; NO receipt is claimed. -/
theorem pointTerms_supportW (n : Nat) (cert : List (List Bool)) (w : Nat)
    (hunif : ∀ a ∈ cert, a.length = n) (hw : n ≤ w) :
    supportW (embedDNF ((onPts cert).map pointTerm)) w := by
  intro g hg
  obtain ⟨a, ha'mem, rfl⟩ := List.mem_map.mp hg
  show (pointTerm a).length ≤ w
  rw [pointTerm, List.length_map, hunif a (List.mem_filter.mp ha'mem).1]
  exact hw

/-! ### 7. THE NAMED REMAINDERS (banked as comments only — BR3-a banks no
receipts; each remainder is a precise target for a later session) -/

/-! **REMAINDER R1 (the exact-fan-in padding gap; falsifier F-BR3-1's second
half).** The M1-kill fires at every s ≥ onCount cert. At s < onCount cert
the point-term construction does not fit (each ON point needs its own
full-width term), and whether SOME uniform certificate resists M1-size-s
circuits there is open. The paper-form §2's stronger reading ("G_S2^win(s)
FALSE at every width for EVERY s ≥ 1") does NOT transfer to this encoding:
resisting the M1 measure here is exactly resisting the S1 class on the
uniform fragment, and the banked tower families (onCount = s+1 at rung s)
sit precisely in the uncovered window. Killing that window needs the
richer middle layer (R2) or a certificate-side argument (Route B) — both
out of BR3-a's scope. -/

/-! **REMAINDER R2 (the richer middle layer; the paper-form §2's Items 2–3,
§3's Routes A/B).** This encoding's middle gates are ANDs over literal
lists (prefix cubes with `any`-fillers): the paper-form's richer fragments
— a middle gate as an ARBITRARY function of a w-wire support (Item 2: XOR
on 2 wires as ONE middle gate of support 2), and the OR-AND-OR clause shapes
(Item 3) — are NOT expressible in it. `supportW` here is therefore the
width-bounded term fragment (support = `termWidth`), and the Route-A
flattening (BR3-b) must be stated over the richer encoding, or over this
one with the flattening degenerate. The M1 catastrophe's full force (top
fan-in 1 gathering the point-terms under one middle OR) also lives only in
the richer encoding. -/

/-! **REMAINDER R3 (the attacking-side junk normalization; the unrestricted
embedding transport).** `err_embedDNF_of_resistsC` is width-restricted.
Unrestricted (S0 receipt → AC0 resistance at the embedding's sizes) fails
on attacking circuits with off-width gates: typed-inert junk FIRES in the
wire reading (`attack_junk_alive`), so the typed receipt's inertness
argument does not see everything the wire reading evaluates. Closing it
needs the wire→typed normalization of the attacking gates on the uniform
fragment (every middle gate ≡ a full-width term or wire-inert past-width
junk on a width-n input) — BR3-b material, alongside Route A's flattening. -/

/-! **REMAINDER R4 (the converse transports, both measures).**
`ResistsCirc cert s → ResistsAC0 m1Size cert s` and the unrestricted
gate-count transports are NOT banked: a circuit the typed reading errs on
can be CORRECT in the wire reading (its off-width gates fire and can repair
the errors), so the S0/S1 receipts do not carry the AC0 clauses without the
R3 normalization. Under M1 the two classes coincide on the uniform fragment
modulo junk, so the R3 normalization closes both directions at once. -/

/-! **REMAINDER R5 (the depth-3 cover shapes; falsifiers F-BR3-a/F-BR3-b).**
Condition F's repair structure does not transfer: a DNF repair covers a
subcube; a depth-3 repair gadget (a new middle gate) covers a
union-of-subcubes or a w-local set, so the certificate needs more structure.
The defPairF analogue at depth 3 (gadget = middle gate) and the cover-shape
escape census rows are BR3-d's target, not this session's. -/
