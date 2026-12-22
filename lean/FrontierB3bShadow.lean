import SlotIIAtom

/-!
# B3b THR-THR primary-text skeleton (room frontierb3b_01)

CONDITIONAL-ONLY skeleton. This file formalizes NO external theorem
from Chen-Tal-Wang (STOC 2026, DOI 10.1145/3798129.3800802, ECCC
TR26-039), proves NO circuit lower bound, constructs NO CAPP
algorithm, and claims nothing about P vs NP. Every external-shaped
statement below is a NAMED hypothesis field whose provenance is
SEARCH-TEXT-OPENED (search-integration body text, record in
papers/loop_frontierb3b_01.md), never a direct fetch claim.

Provenance split, recorded in the loop file: direct dl.acm.org
fetch FAILED in the main session; the ECCC report page returned
the institute maintenance page when fetched directly in prior
rooms. The quotes banked there were re-extracted this room by
websearch queries against the indexed ACM/ECCC text layer
(label SEARCH-TEXT-OPENED per quote). Remaining unextracted tails
(Definition 3.6 continuation, Theorem 5.2 / 5.4 / 6.1 full
statements) are named residues in the loop record, not fields here.

Sister files read-only, not imported, not edited (standalone
pattern of FrontierTierShadow.lean and FrontierTC0Shadow.lean:
import SlotIIAtom only, shapes mirrored with attribution):
- lean/FrontierTierShadow.lean: ThrGate / ThrThr2 / XorThrThr2
  datatype and acceptCount / acceptProb (replayed below),
  CappRuntimeShape, ThrThrSizeShape / NoThrThrSizeShape,
  CappThrThrHyp field style, ThrThrLowerHyp.transfer pattern.
- lean/BridgeEquivShadow.lean: named transfer field pattern
  (AccThrSepTransferHyp.transfer, WilliamsSepTransferHyp.transfer),
  mirrored here for the Lemma 3.8 transfer.

What is new here versus the sister Tier B skeleton: the sibling
CappThrThrHyp carried one existential runtime shape. The extracted
Theorem 1.2 shape quantifies over every constant eps in (0,1) with
an Omega(eps) exponent saving, so CappThrThr12Hyp below carries
that per-eps saving as a named hypothesis field (exponent_saving),
NOT proved. Lemma 3.8 (extracted shape: alpha > 1; a CAPP-with-
error-o(1) algorithm for O(n^alpha)-size XOR2-THR-THR circuits in
2^n / n^{omega(1)} time gives no n^alpha-size THR-THR circuits for
E^NP, same for SYM-THR) is carried as the named transfer structure
Lemma38TransferHyp, and lemma38_conditional is the conditional
composition only. No instance of either structure is claimed.
The SYM-THR variant is the same field shape with a SYM size
shadow and is not modelled here (sister-file convention).
-/

namespace FrontierB3bShadow

open Filter

/-! ## Tier B datatype (replay from FrontierTierShadow.lean)

Minimal integer-weight problem shape only: one hidden threshold
layer, one output threshold gate, XOR of two such circuits. The
paper's size measure, weight bit-length, and fan-in conventions
are NOT modelled; the size exponent enters only through the
abstract size shapes replayed further below. -/

/-- One integer-weight linear threshold gate: `w ⋅ x ≥ t`. -/
structure ThrGate (n : Nat) where
  w : Fin n → Int
  t : Int

namespace ThrGate

/-- Boolean evaluation of a threshold gate on assignment `x`. -/
def eval {n : Nat} (g : ThrGate n) (x : Fin n → Bool) : Bool :=
  decide (g.t ≤ ∑ i, g.w i * (if x i then (1 : Int) else 0))

end ThrGate

/-- Depth-2 THR∘THR circuit: `h` hidden threshold gates feeding one
output threshold gate. -/
structure ThrThr2 (n h : Nat) where
  hidden : Fin h → ThrGate n
  outW : Fin h → Int
  outT : Int

namespace ThrThr2

/-- Depth-2 evaluation: hidden layer first, then the output gate. -/
def eval {n h : Nat} (C : ThrThr2 n h) (x : Fin n → Bool) : Bool :=
  decide (C.outT ≤ ∑ j, C.outW j * (if C.hidden j |>.eval x then (1 : Int) else 0))

end ThrThr2

/-- XOR2 shape: XOR of two THR∘THR circuits (the CAPP input shape
of the extracted Theorem 1.2 and Lemma 3.8). -/
structure XorThrThr2 (n h : Nat) where
  left : ThrThr2 n h
  right : ThrThr2 n h

namespace XorThrThr2

def eval {n h : Nat} (C : XorThrThr2 n h) (x : Fin n → Bool) : Bool :=
  xor (C.left.eval x) (C.right.eval x)

/-- Exact acceptance count over all assignments. -/
def acceptCount {n h : Nat} (C : XorThrThr2 n h) : Nat :=
  (Finset.univ.filter (fun x => C.eval x = true)).card

/-- Acceptance probability shadow: `acceptCount / 2^n` as a real. -/
noncomputable def acceptProb {n h : Nat} (C : XorThrThr2 n h) : ℝ :=
  (C.acceptCount : ℝ) / (2 : ℝ) ^ n

theorem acceptCount_le {n h : Nat} (C : XorThrThr2 n h) :
    C.acceptCount ≤ 2 ^ n := by
  unfold acceptCount
  refine (Finset.card_filter_le _ _).trans_eq ?_
  simp [Fintype.card_bool, Fintype.card_fin]

theorem acceptProb_nonneg {n h : Nat} (C : XorThrThr2 n h) :
    0 ≤ C.acceptProb := by
  unfold acceptProb
  positivity

theorem acceptProb_le_one {n h : Nat} (C : XorThrThr2 n h) :
    C.acceptProb ≤ 1 := by
  unfold acceptProb
  rw [div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  exact_mod_cast C.acceptCount_le

end XorThrThr2

/-! ## Runtime and size shapes (replay from FrontierTierShadow.lean)

CappRuntimeShape mirrors the sister existential form. The
per-eps Omega(eps) saving of the extracted Theorem 1.2 is NOT
this replay: it is the separate named field exponent_saving in
CappThrThr12Hyp below. -/

/-- Skeleton shadow of a fast CAPP runtime with exponent saving:
some `0 < ε < δ < 1`, `0 < c₀`, constant `M`, with
`t n ≤ M * 2^(n - c₀ * n^δ) + M` (real shadow, constants suppressed;
the external O-content is not reproduced or proved here). -/
def CappRuntimeShape (t : Nat → Nat) : Prop :=
  ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ M : Nat, ∀ n,
      (t n : ℝ) ≤ M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M

/-- Skeleton shadow of "size at most `n^(2.5-eps)` for some `eps > 0`". -/
def ThrThrSizeShape (s : Nat → Nat) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ n, (s n : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2 - ε)

/-- Negated Tier B size shadow (the E^NP lower-bound statement
shape of the extracted Theorem 1.1 / Corollary 6.2, at shadow
grade only; no circuit class is defined here). -/
def NoThrThrSizeShape (s : Nat → Nat) : Prop :=
  ¬ ThrThrSizeShape s

/-! ## Theorem 1.2 shape: per-eps CAPP hypothesis (named, not proved)

Extracted Theorem 1.2 (SEARCH-TEXT-OPENED, loop record): for
every constant eps in (0,1), a deterministic CAPP algorithm for
XOR2-THR_{O(n^(2.5-eps))}-THR with error o(1) in
O(2^(n - n^{Omega(eps)})) time. Field mapping:
- `estimate`: the deterministic estimator (a function; no
  randomness field, matching "deterministic algorithm").
- `err_tendsto_zero`: the o(1) error field (Tendsto to 0).
- `accurate`: accuracy against the exact acceptProb above.
  The O(n^(2.5-eps)) size gate of the extracted statement is
  NOT modelled (sister-file convention: the datatype carries
  no paper size measure); this field is therefore stated for
  every instance of the minimal datatype, which is the
  hypothesis strength the transfer rooms must discharge
  against the paper model, named here as a residue.
- `exponent_saving`: for every eps in (0,1), some delta with
  eps < delta < 1 (the Omega(eps) shadow), 0 < c0, constant M,
  and the runtime bound. NAMED HYPOTHESIS FIELD, NOT PROVED.
No instance is claimed and no algorithm is constructed. -/

structure CappThrThr12Hyp where
  estimate : ∀ {n h : Nat}, XorThrThr2 n h → ℝ
  err : Nat → ℝ
  runtime : Nat → Nat
  err_tendsto_zero : Tendsto err atTop (nhds 0)
  accurate : ∀ {n h : Nat} (C : XorThrThr2 n h),
    |estimate C - C.acceptProb| ≤ err n
  exponent_saving : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ (δ c₀ : ℝ) (M : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∀ n, (runtime n : ℝ) ≤ M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M

/-- CONDITIONAL derivation: the sister-shape runtime existential
of the named per-eps field, instantiated at eps = 1/2. Asserts
no actual algorithm. -/
theorem cappRuntimeShape_of_12 (H : CappThrThr12Hyp) :
    CappRuntimeShape H.runtime := by
  obtain ⟨δ, c₀, M, hδ, hδ1, hc₀, hbound⟩ :=
    H.exponent_saving (1 / 2 : ℝ) (by norm_num) (by norm_num)
  exact ⟨1 / 2, δ, c₀, by norm_num, hδ, hδ1, hc₀, M, hbound⟩

/-- CONDITIONAL derivation: accuracy field of the named
hypothesis only, against the exact acceptProb. -/
theorem capp12_accurate_conditional (H : CappThrThr12Hyp) {n h : Nat}
    (C : XorThrThr2 n h) :
    |H.estimate C - C.acceptProb| ≤ H.err n :=
  H.accurate C

/-- CONDITIONAL derivation: the o(1) field of the named
hypothesis only. -/
theorem capp12_err_conditional (H : CappThrThr12Hyp) :
    Tendsto H.err atTop (nhds 0) :=
  H.err_tendsto_zero

/-! ## Lemma 3.8 transfer (named field; conditional theorem only)

Extracted Lemma 3.8 shape (SEARCH-TEXT-OPENED, loop record;
attribution line in the paper text: [BW24, Theorem 3.7,
Section 3.3]): let alpha > 1; if CAPP with error o(1) for
O(n^alpha)-size XOR2-THR-THR circuits can be solved in
2^n / n^{omega(1)} time, then E^NP does not have n^alpha-size
THR-THR circuits; same for SYM-THR. The algorithmic-method
content (easy witnesses, hierarchy contradiction) is carried
by the named transfer field below, mirroring
ThrThrLowerHyp.transfer of FrontierTierShadow and the
BridgeEquivShadow transfer fields. It is NOT proved here. -/

/-- NAMED Lemma 3.8 transfer field: the fast-runtime shape
implies the negated size shadow. Not inhabited here. -/
structure Lemma38TransferHyp (t s : Nat → Nat) where
  transfer : CappRuntimeShape t → NoThrThrSizeShape s

/-- Lemma 3.8 CONDITIONAL theorem: from the named Theorem 1.2
CAPP hypothesis and the named Lemma 3.8 transfer field only,
the negated size shadow (the E^NP statement shape at shadow
grade). Hypothesis composition only; proves neither the
algorithm nor the lower bound. -/
theorem lemma38_conditional (Hc : CappThrThr12Hyp) (s : Nat → Nat)
    (Hl : Lemma38TransferHyp Hc.runtime s) :
    NoThrThrSizeShape s :=
  Hl.transfer (cappRuntimeShape_of_12 Hc)

/-- Contrapositive companion of the same named field: if the
negated size shadow fails, the per-eps CAPP hypothesis cannot
hold together with the transfer field. Records both directions
of the named field and nothing more. -/
theorem not_capp12_of_sizeShape {s : Nat → Nat} (Hc : CappThrThr12Hyp)
    (Hl : Lemma38TransferHyp Hc.runtime s)
    (hsize : ¬ NoThrThrSizeShape s) :
    False :=
  hsize (lemma38_conditional Hc s Hl)

/-! ## Non-vacuity witness for the datatype (replay)

One concrete n = 1, h = 1 XOR instance with computed acceptance
count 1 of 2 (sister-file witness, replayed). Witnesses only
that acceptCount / acceptProb compute on the datatype. -/

/-- Left witness circuit: accepts iff the single input is true. -/
def witnessLeft : ThrThr2 1 1 where
  hidden := fun _ => ⟨fun _ => 1, 1⟩
  outW := fun _ => 1
  outT := 1

/-- Right witness circuit: accepts on no input. -/
def witnessRight : ThrThr2 1 1 where
  hidden := fun _ => ⟨fun _ => 0, 1⟩
  outW := fun _ => 1
  outT := 1

def witnessXor : XorThrThr2 1 1 where
  left := witnessLeft
  right := witnessRight

theorem witness_acceptCount : witnessXor.acceptCount = 1 := by
  decide

theorem witness_acceptProb : witnessXor.acceptProb = 1 / 2 := by
  unfold XorThrThr2.acceptProb
  rw [witness_acceptCount]
  norm_num

#print axioms cappRuntimeShape_of_12
#print axioms capp12_accurate_conditional
#print axioms capp12_err_conditional
#print axioms lemma38_conditional
#print axioms not_capp12_of_sizeShape
#print axioms XorThrThr2.acceptCount_le
#print axioms XorThrThr2.acceptProb_nonneg
#print axioms XorThrThr2.acceptProb_le_one
#print axioms witness_acceptCount
#print axioms witness_acceptProb

end FrontierB3bShadow
