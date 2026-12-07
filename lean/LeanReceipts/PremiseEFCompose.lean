import LeanReceipts.ToyEF
import LeanReceipts.ToyEFSound
import LeanReceipts.ToyEFSep
import LeanReceipts.PremiseEFCert
import LeanReceipts.PremiseEFCertCodec
import LeanReceipts.PremiseEFCertCodec
import LeanReceipts.ConditionalComplementSeal

/-!
# PremiseEFCompose — the EF continuation's composition: PrvCheckable's clause filled

THE MINT'S COMPOSITION (the B1–A overlap's concrete instantiation, per the landed
ConditionalComplementSeal's `PrvCheckable` docstring: "(a) every actual proof has a
polynomial-length accepting witness ... (b) the extraction direction — ANY accepting
witness for s yields SOME proof of s. (b) is the load-bearing clause: a concrete EF
instantiation supplies it with its validity check").

THE CONCRETE PROOF RELATION (`EFPrv`): a toy-encoded formula string s (the landed
parseLen chain — the toy's own language, the TAUT canary's encoding) and a certificate
string pf; the relation holds when the certificate decodes to a tree that the checker
certifies as deriving the toy-EF sequent `⊢ formToE f` (the singleton-succedent
convention; the certificate's depth budget is 64, the toy's own fuel-pattern
constant).

THE CLAUSE FILL (both directions, over the landed pieces):
- (a)-extraction: `EFPrv pf s → efCheck s pf = true` — the check's accepting witness
  is the certificate string itself (the checker re-derives the same certificate from
  pf's decode — the extraction direction PrvCheckable's clause names, at the function
  level).
- (b)-extraction (THE LOAD-BEARING CLAUSE): `efCheck s pf = true → EFPrv pf s` — via
  the landed `certCheck_sound`: the checker's acceptance yields the genuine proof
  object (Nonempty of the Type-valued datatype), and the witness string pf IS the
  extracted proof's encoding.
- THE SOUNDNESS COMPOSITION: `efprv_sound : ToyProofSystem tautOfBits EFPrv` — the
  chain: the certificate's check → the landed `certCheck_sound` → the landed
  `toyef_sound` (the sequent's validity under the defined reading) → the singleton-
  succedent consequence → the landed `evalE_evalF` glue (the toy's own substrate) →
  `tautF` → the landed `tautOfBits`.
- THE CONCRETE SAMPLE: `sample_check` — the toy's own 4-bit tautology NOT-FALSE
  ('1000', the landed `taut_not_fls`'s string) with the certificate of the toy-EF
  proof `⊢ ¬fls` (R¬ over the L-fls axiom) — the checker accepts, by evaluation.

THE FUNCTION-LEVEL CLAUSE (`PrvCheckableFun`) and THE BRIDGE
(`prvcheckable_of_circ`): PrvCheckable's literal form requires the verifier as an
LCirc circuit family of polynomial size (`V : Nat → LCirc`, `l3Size (V n) ≤ n^c +
k0`); the minterm-DNF route to the checker circuit is exponential (2^n rows), so the
poly-size checker CIRCUIT is the named-not-landed gap. The bridge states exactly
what a circuit instantiation would supply: a circuit family that computes the
function-level checker fills PrvCheckable from PrvCheckableFun (the witness-
composition arithmetic is then the landed seal's `pow_sum_le_pow_succ` route).

MUST-FAIL (the discipline): the canary (`ToyNPneCoNPCanary`) is NOT touched — the
mint fills the EXTRACTION clause of PrvCheckable's shape, not the seal's hypothesis.
The p-boundedness half of the Cook-Reckhow chain (every toy tautology HAS a toy-EF
proof — the completeness direction) is the named next piece, staged nowhere here.
No P=NP or P!=NP claim; the concrete toy-EF is never evidence about EF at scale.

DECIDE-COST MAP: no kernel decides beyond the concrete sample's evaluation (the
4-bit toy string and a 2-node certificate — `rfl`-scale); the checker composes
landed decodable pieces; the soundness composition is rcases plumbing over the
landed soundness. No chunking required. Est. compile: minutes.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- THE CONCRETE CHECKER: a toy-encoded formula string s and a certificate string
pf — the checker accepts when the certificate decodes to a tree that certCheck
certifies as deriving `⊢ formToE f`. -/
def efCheck (s pf : List Bool) : Bool :=
  match parseLen s with
  | some (f, _) =>
      match certDec 64 pf with
      | some (c, []) => certCheck 64 [] [formToE f] c
      | some (_, _ :: _) => false
      | none => false
  | none => false

/-- THE CONCRETE PROOF RELATION: the certificate decodes to a tree that certifies
the toy-EF sequent `⊢ formToE f`, AND a genuine proof object exists (the extraction
theorem's Nonempty), AND the structural check passes. -/
def EFPrv (pf s : List Bool) : Prop :=
  ∃ (f : Form), parseLen s = some (f, s.length) ∧
    ∃ c : EFCert, certDec 64 pf = some (c, []) ∧
      Nonempty (ToyEFProof [] [formToE f]) ∧
      certCheck 64 [] [formToE f] c = true

/-! ### The clause fill (both extraction directions) -/

/-- (a)-EXTRACTION: a concrete proof's certificate string passes the checker —
the check's accepting witness is the certificate itself. -/
theorem efprv_check_a (s pf : List Bool) (h : EFPrv pf s) : efCheck s pf = true := by
  obtain ⟨f, hparse, c, hdec, _, hchk⟩ := h
  unfold efCheck
  rw [hparse, hdec]
  exact hchk

/-- (b)-EXTRACTION (THE LOAD-BEARING CLAUSE): the checker's acceptance extracts a
concrete proof — the witness string pf IS the extracted proof's encoding (the
landed certCheck_sound supplies the genuine proof object). -/
theorem efprv_check_b (s pf : List Bool) (h : efCheck s pf = true) : EFPrv pf s := by
  unfold efCheck at h
  cases hparse : parseLen s with
  | none => simp at h
  | some pair =>
    obtain ⟨f, _⟩ := pair
    cases hdec : certDec 64 pf with
    | none => rw [hdec] at h; simp at h
    | some pair2 =>
      obtain ⟨c, rest⟩ := pair2
      cases rest with
      | nil =>
        rw [hdec] at h
        exact ⟨f, hparse, c, hdec, certCheck_sound 64 [] [formToE f] c h, h⟩
      | cons _ _ => rw [hdec] at h; simp at h

/-- THE FUNCTION-LEVEL CLAUSE (the honest form of PrvCheckable's shape at the
checker-function level). -/
def PrvCheckableFun (Prv : List Bool → List Bool → Prop) : Prop :=
  ∃ Chk : List Bool → List Bool → Bool,
    (∀ s pf : List Bool, Prv pf s → Chk s pf = true) ∧
    (∀ s pf : List Bool, Chk s pf = true → Prv pf s)

/-- THE CLAUSE FILLED: the concrete toy-EF is function-level checkable with both
extraction directions. -/
theorem efprv_checkable : PrvCheckableFun EFPrv :=
  ⟨efCheck, efprv_check_a, efprv_check_b⟩

/-! ### The soundness composition (the Cook-Reckhow chain's first link) -/

/-- THE SOUNDNESS COMPOSITION: the concrete toy-EF proves only toy tautologies —
the chain certCheck → certCheck_sound → toyef_sound → evalE_evalF → tautF →
tautOfBits, all landed. -/
theorem efprv_sound : ToyProofSystem tautOfBits EFPrv := by
  intro pf s h
  obtain ⟨f, hparse, c, hdec, hne, hchk⟩ := h
  obtain ⟨p⟩ := hne
  have hvalid := toyef_sound p
  have h4 : ∀ x y : Bool, evalE (fun _ => false) x y (formToE f) = true := by
    intro x y
    rcases hvalid (fun _ => false) x y with ⟨a, ha, _⟩ | ⟨d, hd, hde⟩
    · cases ha
    · rcases List.mem_cons.mp hd with heq | hm
      · rw [← heq]; exact hde
      · cases hm
  have htaut : tautF f = true := by
    rw [tautF, ← evalE_evalF f false false, ← evalE_evalF f false true,
      ← evalE_evalF f true false, ← evalE_evalF f true true]
    exact h4 false false && (h4 false true && (h4 true false && h4 true true))
  unfold tautOfBits
  rw [hparse]
  exact htaut

/-! ### The concrete sample (the instantiation's datum) -/

/-- The toy-EF proof of the toy's 4-bit tautology `⊢ ¬fls` (R¬ over the L-fls
axiom — the landed `taut_not_fls`'s string's sequent). -/
def sampleProof : ToyEFProof [] [formToE (Form.neg Form.fls)] :=
  ToyEFProof.rneg [] [] (formToE Form.fls) (ToyEFProof.lfls [] [])

/-- The sample's certificate (the skeleton erasure of the constructive object). -/
def sampleCert : EFCert := certOf sampleProof

/-- The sample's toy-encoding string (the landed `taut_not_fls`'s '1000'). -/
def sampleSeq : List Bool := [true, false, false, false]

/-- THE CONCRETE INSTANCE: the checker accepts the sample's certificate on the
sample's tautology string (the EF toy's concrete datum, by evaluation). -/
theorem sample_check : efCheck sampleSeq (certEnc sampleCert) = true := by
  simp [efCheck, parseLen, parseLenF, sampleSeq, formToE, certEnc, sampleCert,
    certDec, eCode, certCheck]

/-! ### The bridge to the landed seal's clause (the honest circuit-side note) -/

/-- THE BRIDGE: a circuit family computing the function-level checker fills
PrvCheckable from PrvCheckableFun — the witness-composition arithmetic is then the
landed seal's `pow_sum_le_pow_succ` route. THE NAMED GAP: the poly-size checker
circuit (the minterm-DNF route is exponential in n) is the honest boundary of this
mint. -/
theorem prvcheckable_of_circ (Prv : List Bool → List Bool → Prop)
    (hfun : PrvCheckableFun Prv)
    (hcirc : ∃ (c k0 : Nat) (V : Nat → LCirc),
      (∀ n, l3Size (V n) ≤ n ^ c + k0) ∧
      (∀ s pf : List Bool, hfun.2.1 pf s = true →
        l3Eval (V s.length) (s ++ pf) = true) ∧
      ∀ W s : List Bool, l3Eval (V s.length) (s ++ W) = true →
        hfun.2.2 s W = true) :
    PrvCheckable Prv := by
  obtain ⟨Chk, ha, hb⟩ := hfun
  obtain ⟨c2, k02, V, hsize, hcomp, hfaith⟩ := hcirc
  refine ⟨c2, k02, V, hsize, ?_, ?_⟩
  · intro s pf hprv
    exact ⟨[], Nat.zero_le _, by
      rw [List.append_nil]
      exact hcomp s pf (ha pf s hprv)⟩
  · intro s W hW
    exact ⟨W, hb s W (hfaith W s hW)⟩
