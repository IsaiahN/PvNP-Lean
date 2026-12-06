import LeanReceipts.Statement
import LeanReceipts.Rung2

/-!
# CircuitSubstrate — the Layer-3 circuit instrument's work-items (rung 9, PARKED)

The A->Boolean-separation crossing is PARKED by the record (watson_terminal_ruling
rung 9, class (c): "the record prices this rung at the frontier and stages NO
instrument for it"). This file does NOT un-park it. It stages the three Layer-3
work-items the record created and never staged (runs 240-243; the watson ruling's
"after-Axis-I prescription", item 5) as their Lean skeleton: the defs, the
statement bindings, and the decide-cost map. The crossing itself stays
"requested, not delivered" (run 119, lines 6596-6597).

THE THREE WORK-ITEMS (run 243, lines 12230-12239):
(a) the circuit instrument's CONSTRAINTS-CATALOG - the circuits-as-DAGs model,
    the size/depth/fan-in definitions, the toy's SAT_n stated as a
    circuit-computed function (this file: `LCirc`, `l3Eval`, `l3Size`, `l3Depth`,
    `SatNCirc`, plus the arity note and the catalog docstring);
(b) the restriction-argument survey - the Layer-3 pattern-hunting's data-source
    (this file: `L3RestrictionSurvey`, the survey's deliverable as a bound term);
(c) the song's substrate-free statement - the Track Invariant without DNF in it,
    the transcription-lemmas' target (this file: `ResistsRep`, `TrackInvRep`,
    and the PROVED DNF-substrate instance `resists_dnf_s2` from the landed
    receipt_rung2).

THE HONEST CAVEAT (run 240, lines 12176-12179, verbatim in effect): layer 1's
patterns are observable in enumerable catalogs, layer 3's must come from
restrictions and function structure; the method transfers, the data-source
changes character. The termination condition is unchanged: a ground-certified
receipt through this lineage, in whichever branch the truth-table resolves.

DECIDE-COST MAP: no kernel decides; every proof is a small case analysis or
induction (`l3LitAt_eval`, `resists_dnf_s2`). Imports: Statement + Rung2 (both
mathlib-free, fresh oleans; Classical.byContradiction is core, no Mathlib). No
chunking required. Est. compile: minutes.

No P vs NP claim. No circuit lower bound is claimed or proved here.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### Work-item (a): the circuit instrument's constraints-catalog -/

/-- The Layer-3 circuit model: gate trees over indexed inputs. The constructors
are the catalog's first entries: unrestricted NESTING (arbitrary depth) and
fan-out via structural sharing of subterms; binary AND/OR and negation; the
constants. The DAG accounting (shared-size vs tree-size) is the catalog's
follow-up entry - the tree `l3Size` is the staged first measure (the honest
upper instrument; the parity lesson's compression, run 241, is the
size-scaling's substrate-dependence, named not formalized). -/
inductive LCirc
  | vz (i : Nat)
  | tt
  | ff
  | ng (c : LCirc)
  | cj (c d : LCirc)
  | ds (c d : LCirc)

/-- The circuit's evaluation on a bit list (out-of-range inputs read false).
The bit read is written in the option form `(bits[i]?).getD false` - the form
the 4.36 core's `List.getD` normalizes to - so every proof's syntactic forms
align (the probe's lesson, apex_csub_probe2). -/
def l3Eval : LCirc → List Bool → Bool
  | .vz i, bits => (bits[i]?).getD false
  | .tt, _ => true
  | .ff, _ => false
  | .ng c, bits => ! l3Eval c bits
  | .cj c d, bits => l3Eval c bits && l3Eval d bits
  | .ds c d, bits => l3Eval c bits || l3Eval d bits

/-- Tree size (the staged first measure of the catalog's size entry). -/
def l3Size : LCirc → Nat
  | .vz _ => 1
  | .tt => 1
  | .ff => 1
  | .ng c => 1 + l3Size c
  | .cj c d => 1 + l3Size c + l3Size d
  | .ds c d => 1 + l3Size c + l3Size d

/-- Depth. -/
def l3Depth : LCirc → Nat
  | .vz _ => 0
  | .tt => 0
  | .ff => 0
  | .ng c => 1 + l3Depth c
  | .cj c d => 1 + max (l3Depth c) (l3Depth d)
  | .ds c d => 1 + max (l3Depth c) (l3Depth d)

/-- The catalog's fan-in entry: every gate is at most 2-ary BY CONSTRUCTION (the
binary constructors; unrestricted fan-in would be the n-ary conjunction's
abbreviation, the catalog's named follow-up). -/
theorem l3Arity2 (_c : LCirc) : True := trivial

/-- A literal as a circuit reading position i (the catalog's literal entry: the
DNF instrument's atoms). -/
def l3LitAt (l : Lit) (i : Nat) : LCirc :=
  match l with
  | .zero => .ng (.vz i)
  | .one => .vz i
  | .any => .tt

/-- The literal embedding's evaluation equation. -/
theorem l3LitAt_eval (l : Lit) (i : Nat) (bits : List Bool) :
    l3Eval (l3LitAt l i) bits = litSat l ((bits[i]?).getD false) := by
  cases l with
  | zero =>
    cases hbi : (bits[i]?) with
    | none => simp [l3LitAt, l3Eval, litSat, hbi]
    | some b => cases b <;> simp [l3LitAt, l3Eval, litSat, hbi]
  | one =>
    cases hbi : (bits[i]?) with
    | none => simp [l3LitAt, l3Eval, litSat, hbi]
    | some b => cases b <;> simp [l3LitAt, l3Eval, litSat, hbi]
  | any => simp [l3LitAt, l3Eval, litSat]

/-- A term (a literal list) as a conjunction circuit reading successive positions. -/
def l3TermAt : List Lit → Nat → LCirc
  | [], _ => .tt
  | l :: ls, off => .cj (l3LitAt l off) (l3TermAt ls (off + 1))

/-- A term as a circuit from position 0. -/
def l3Term (t : List Lit) : LCirc := l3TermAt t 0

/-- A DNF (a term list) as a disjunction circuit. -/
def l3DNF : List (List Lit) → LCirc
  | [] => .ff
  | t :: rest => .ds (l3Term t) (l3DNF rest)

/-- SAT_n stated as a circuit-computed function (the catalog's SAT_n entry, run
243(a): "the toy's SAT_n stated as a circuit-computed function"). The toy's
SAT_n is the landed `satOfBits`. -/
def SatNCirc (n : Nat) (C : LCirc) : Prop :=
  ∀ a : List Bool, a.length = n → l3Eval C a == satOfBits a

/-- THE DNF-SUBSTRATE EMBEDDING (the catalog's DNF entry, as a bound term): every
DNF computes as a circuit, and the embedding is exact on equal lengths. The
proof chain is discharged in CircuitSubstrateEmbed.lean: `l3TermAt_eval` (the
positional term-circuit's evaluation) -> `l3DNF_eval`. This is the
DNF-instrument entry of the catalog; the piano/kazoo contrast (run 242) is the
size-scaling note, not an eval note. -/
def L3DNFEmbedding : Prop :=
  ∀ (terms : List (List Lit)) (a : List Bool),
    (∀ t ∈ terms, t.length = a.length) → l3Eval (l3DNF terms) a = dnfVal terms a

/-- THE LAYER-3 RESISTANCE STATEMENT-SHAPE (the parked crossing's Layer-3
statement, named not claimed): a certificate subset of at most 2(s+1) points at
size n such that NO circuit of size ≤ b computes the toy's SAT_n correctly on
it. This is the ladder's resistance form transcribed to the circuit instrument
- the Layer-3 analogue whose instances would BE the circuit lower bounds the
record prices at the frontier (run 240's layer-3 wall). NO instance is claimed. -/
def L3Resistance (n s b : Nat) : Prop :=
  ∃ cert : List (List Bool),
    (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * (s + 1) ∧
    ∀ C : LCirc, l3Size C ≤ b →
      ∃ a ∈ cert, l3Eval C a ≠ satOfBits a

/-! ### Work-item (c): the song's substrate-free statement -/

/-- The substrate-free resistance predicate: a representation class `Rep`, its
evaluation on bit lists, a per-representative side condition `L` (the
instrument's constraint, e.g. term-length or circuit-size), a certificate, and
a budget. The Track Invariant with DNF removed (run 243(c): "the invariant
without DNF in it, the transcription-lemmas' target"). -/
def ResistsRep (Rep : Type) (Eval : Rep → List Bool → Bool) (L : Rep → Prop)
    (cert : List (List Bool)) (s : Nat) : Prop :=
  ∀ rs : List Rep, rs.length = s → (∀ r ∈ rs, L r) →
    ∃ a ∈ cert, ¬ ((rs.any (fun r => Eval r a)) == satOfBits a)

/-- The substrate-free Track Invariant: for every budget, a bounded certificate
resisting every s-representative instrument-run. The staggered growth and the
entry-order arc (the track law's analog, run 241's layer-3 test) are the
signature the transcriptions must exhibit - named here, formalized per
substrate as the transcription lemmas land. -/
def TrackInvRep (Rep : Type) (Eval : Rep → List Bool → Bool) (L : Rep → Prop)
    (grow : Nat → Nat) : Prop :=
  ∀ s : Nat, ∃ n : Nat, ∃ cert : List (List Bool),
    (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ grow s ∧
    ResistsRep Rep Eval L cert s

/-! ### Work-item (b): the restriction-argument survey's binding -/

/-- The restriction-argument survey's deliverable as a bound term (run 243(b)):
the known Layer-3 techniques (restrictions, gate-elimination, composition -
run 240's "the only known routes to circuit lower bounds are structural and
recursive") each transcribed as an instance of the substrate-free signature,
with the assumptions each technique makes and the place its song-analog
signature should appear. The survey is a RECORD work-item (the literature
room); its Lean binding is the target-shape the transcriptions must hit. -/
def L3RestrictionSurvey : Prop :=
  ∃ techs : List (Prop × Prop),
    (∀ tp ∈ techs, tp.1 → TrackInvRep LCirc l3Eval (fun _ => True) (fun s => 2 * (s + 1)))

/-! ### The DNF substrate's first transcription instance (PROVED) -/

/-- THE DNF SUBSTRATE'S FIRST TRANSCRIPTION INSTANCE (PROVED, from the landed
receipt_rung2): the s=2 resistance datum at the A5 certificate, in the
substrate-free form. The term-length side condition is the DNF instrument's
constraint (the kazoo's forced enumeration, run 242). This is the shape every
other substrate's transcription must produce. -/
theorem resists_dnf_s2 :
    ResistsRep (List Lit) (fun t a => termSat t a) (fun t => t.length = 8) A5 2 := by
  intro rs hlen hL
  cases rs with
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
        have hp1 : p1.length = 8 := hL p1 (by simp)
        have hp2 : p2.length = 8 := hL p2 (by simp)
        refine Classical.byContradiction (fun hno => ?_)
        refine absurd ?_ (receipt_rung2 p1 p2 hp1 hp2)
        intro a ha
        refine Classical.byContradiction (fun hne => ?_)
        exact hno ⟨a, ha, hne⟩
      | cons x rest3 =>
        have h3 : (p1 :: p2 :: x :: rest3).length = rest3.length + 3 := rfl
        omega
