#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""ConditionalComplementSeal.lean — staged emitter (def-by-def, compiled incrementally).

THE CONDITIONAL (the record's run-178 direction correction (a), formalized):
  NP != coNP  ==>  EF not p-bounded,
in the toy's terms: the toy tautology language (the dual of the landed satOfBits),
the toy's NP in witness form over the landed LCirc instrument, the toy proof-system
hypotheses (soundness + checkability + the size-measure convention), the p-boundedness
negation, and the toy-graduated PremiseEFTaut (mirroring the landed PremiseEF's
quantifier structure with theorems-as-toy-strings).

THE MUST-FAIL (pre-registered): the canary (¬ ToyNP tautOfBits) must REMAIN a
hypothesis. It appears only as a theorem parameter; the forward chain
(toyNP_of_pbounded) proves ToyNP tautOfBits ONLY UNDER p-boundedness+soundness+
checkability; no theorem in the file (nor in its landed imports) discharges it.

Usage: python gen_seal_lean.py <stage 1..4>   (emits the cumulative prefix)
"""
import os, sys

ROOT = r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts'

HEADER = '''import LeanReceipts.PremiseTerms

/-!
# ConditionalComplementSeal — the toy's complement seal (TASK A, the conditional)

THE CONDITIONAL formalized (the record's run-178 direction correction (a),
verbatim in effect: "Cook-Reckhow gives EF p-bounded => NP=coNP, so the
implication runs the OTHER way: NP!=coNP IMPLIES EF not p-bounded"):

    NP != coNP  ==>  EF not p-bounded,

in the toy's terms, following the certified correspondence ledger
(PremiseTerms.lean: premise_status_antichecker + the certified instances;
the LCirc instrument from CircuitSubstrate.lean).

FIVE-LINE HEADER:
- DECIDES: the conditional's structural proofs — toyNP_of_pbounded (the forward
  chain: p-bounded + sound + checkable + the size convention => the toy tautology
  language IS toy-NP), the one-line seal, the PremiseEFTaut bridge, and three
  tiny arithmetic lemmas (mul-ge, pow-mono, pow-sum). NO kernel decides on
  finite data; two small structural inductions; one 4-bit simp instance.
- HOURS: hours-scale. Every ingredient mirrors a landed shape: the witness-form
  NP over LCirc (the landed SatNCirc/L3Resistance vocabulary), the PremiseEF
  abstract-parameter discipline (the landed PremiseTerms), the simp-chain
  instance shape (the landed satOfBits computations).
- PRIOR CASE: the landed PremiseTerms correspondence ledger (the premise terms
  as bound terms with certified branches); ApexPacking's PackingCert/WCert
  hypothesis-complete obligations; run 178's EF-frontier room.
- ANALOGUE: Cook-Reckhow's theorem (TAUT has a p-bounded proof system iff
  NP = coNP) — here only the record's certified DIRECTION is staged, at the
  toy's granularity (the canary form, not the class form).
- LIMIT: the canary is NEVER discharged (the must-fail, below). No toy-NP
  instance of any concrete language is proved (the parse-mux obstruction —
  decoding the toy encoding as a polynomial-size circuit — is exactly the
  toy's own Cook-Levin gap, named not claimed). The antichecker=>EF edge of
  the record's constraint list (line 9841: "anticheckers => EF not p-bounded")
  is the ledger's OTHER conditional edge — its S1_2 content is NOT staged here.
  No P vs NP-shaped consequence is derivable: the hypothesis stays a hypothesis.

THE MUST-FAIL CHECK (pre-registered, documented three ways):
1. The canary `ToyNPneCoNPCanary := ¬ ToyNP tautOfBits` appears ONLY as a
   theorem parameter (`toy_complement_seal`'s hcanary); it is a def, never
   proven, never assumed as an axiom.
2. The forward theorem `toyNP_of_pbounded` proves `ToyNP tautOfBits` ONLY
   under its four hypotheses (p-boundedness, soundness, checkability, the
   size-measure convention) — it does not discharge the canary; unconditionally
   the file proves NEITHER `ToyNP tautOfBits` NOR its negation.
3. The seal's derivation uses the canary exactly once (the final contradiction
   application) — the derivation is genuinely conditional.

GROUND TRUTH (gen_seal_groundtruth.py, BEFORE the Lean): the concrete 4-bit
tautology NOT-FALSE = '1000' is a tautology; the minimum tautology length is 4
(exhaustive over all 2^L strings up to L = 14); the small formulas '00', '010',
'011' are not tautologies; the duality taut(f) = ¬sat(¬f) spot-checked on 6,358
decoded strings, 0 violations.

DECIDE-COST MAP: no kernel decides on finite data. The proofs: two structural
inductions (pow helpers), one 4-bit simp instance (taut_not_fls, the landed
satOfBits simp-chain's dual), one length case-split (taut_len_ge), and the
conditional's plumbing. Imports: PremiseTerms (transitively Statement +
CircuitSubstrate + Solution + Rung2 + Rung12Assembly — all banked oleans).
No chunking required. Est. compile: minutes.

No P vs NP claim. The filters remain filters. Circle.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
'''

STAGE1 = '''
/-! ### Stage 1: the toy tautology language (the dual of the landed SAT_n) -/

/-- The toy tautology check on a parsed toy formula: true under ALL FOUR
assignments (the dual of the landed `satF`; the Python ground truth verified
the duality `taut(f) = ¬sat(¬f)` on 6,358 decoded strings, 0 violations). -/
def tautF (f : Form) : Bool :=
  evalF f false false && evalF f false true && evalF f true false && evalF f true true

/-- THE TOY TAUTOLOGY LANGUAGE: the dual of the landed `satOfBits` over the same
prefix-free encoding; a failed decode labels the input not-a-tautology (the
landed satOfBits convention). This is the toy's TAUT canary language. -/
def tautOfBits (s : List Bool) : Bool :=
  match parseLen s with
  | some (f, _) => tautF f
  | none => false

/-- The concrete 4-bit tautology (Python ground truth (1): NOT-FALSE = '1000'
is a tautology; the landed satOfBits simp-chain's dual). -/
theorem taut_not_fls : tautOfBits [true, false, false, false] = true := by
  simp [tautOfBits, parseLen, parseLenF, tautF, evalF]

/-- Every toy tautology has length at least 2 (the witness-arithmetic's base
case; the Python ground truth gives the sharper exhaustive minimum 4). -/
theorem taut_len_ge (s : List Bool) (h : tautOfBits s = true) : 2 ≤ s.length := by
  cases s with
  | nil => simp [tautOfBits, parseLen, parseLenF] at h
  | cons b bs =>
    cases bs with
    | nil => simp [tautOfBits, parseLen, parseLenF] at h
    | cons b2 bs2 =>
      simp only [List.length_cons]
      omega
'''

STAGE2 = '''
/-! ### Stage 2: the toy's NP vocabulary and the proof-system hypotheses -/

/-- THE TOY'S NP (the witness form over the landed LCirc instrument): a language
is toy-NP when a polynomial-size circuit family verifies polynomial-length
witnesses appended to the input. The size bounds carry the +k0 slack (the
length-0 input edge; the honest polynomial form). This is the toy's own
"certification task in NP" vocabulary (record line 1230-1231). NO instance of
any concrete language is claimed here. -/
def ToyNP (L : List Bool → Bool) : Prop :=
  ∃ (c k0 : Nat) (V : Nat → LCirc),
    (∀ n, l3Size (V n) ≤ n ^ c + k0) ∧
    ∀ s, L s = true ↔ ∃ W : List Bool, W.length ≤ s.length ^ c + k0 ∧
      l3Eval (V s.length) (s ++ W) = true

/-- The toy proof system's SOUNDNESS half: a proof proves only tautologies. -/
def ToyProofSystem (L : List Bool → Bool) (Prv : List Bool → List Bool → Prop) : Prop :=
  ∀ pf s : List Bool, Prv pf s → L s = true

/-- THE TOY'S P-BOUNDEDNESS (the Cook-Reckhow form): every theorem has a proof
whose abstract size measure is polynomially bounded in the theorem's length.
The negation of this is "EF not p-bounded" in the toy's terms. -/
def ToyPBounded (L : List Bool → Bool) (Prv : List Bool → List Bool → Prop)
    (Sz : List Bool → Nat) : Prop :=
  ∃ (c k0 : Nat), ∀ s : List Bool, L s = true →
    ∃ pf : List Bool, Prv pf s ∧ Sz pf ≤ s.length ^ c + k0

/-- The CHECKABILITY half (the p-bounded-systems' efficiency assumption that
puts TAUT into NP): (a) every actual proof has a polynomial-length accepting
witness for the polynomial-size verifier; (b) the extraction direction — ANY
accepting witness for s yields SOME proof of s. (b) is the load-bearing clause:
a concrete EF instantiation supplies it with its validity check (the TASK-B1
overlap, named not minted here — inventing a concrete EF inside Lean would be
an unrequested mint per the record's own rule). -/
def PrvCheckable (Prv : List Bool → List Bool → Prop) : Prop :=
  ∃ (c k0 : Nat) (V : Nat → LCirc),
    (∀ n, l3Size (V n) ≤ n ^ c + k0) ∧
    (∀ (s pf : List Bool), Prv pf s →
      ∃ w : List Bool, w.length ≤ s.length ^ c + k0 ∧
        l3Eval (V s.length) (s ++ pf ++ w) = true) ∧
    (∀ (s W : List Bool), l3Eval (V s.length) (s ++ W) = true →
      ∃ pf : List Bool, Prv pf s)

/-- THE TOY'S NP≠coNP CANARY (the named hypothesis; NEVER discharged in this
file): the toy tautology language is not in the toy's NP. In the class
vocabulary this is the record's high-value contact (line 9831: "certifying
NP!=coNP gives P!=NP immediately"); the toy's granularity law keeps it at the
canary form — TAUT is coNP-complete, so TAUT ∉ NP witnesses NP ≠ coNP (the
completeness direction is the B1-adjacent content, named not formalized). -/
def ToyNPneCoNPCanary : Prop := ¬ ToyNP tautOfBits

/-! #### The three tiny arithmetic lemmas (core-safe; no Mathlib import) -/

/-- Monotonicity of multiplication in the second argument, via the add-split
(the core-safe route; no mul-mono lemma needed). -/
theorem mul_ge_of_ge (a k m : Nat) (h : k ≤ m) : a * k ≤ a * m := by
  have hm : m = k + (m - k) := by omega
  rw [hm, Nat.mul_add]
  exact Nat.le_add_right _ _

/-- 1 ≤ n^k for n ≥ 1 (own induction; core-safe). -/
theorem one_le_pow_mine (n : Nat) (h : 1 ≤ n) (k : Nat) : 1 ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ]
    have h2 : n ^ k * 1 ≤ n ^ k * n := mul_ge_of_ge (n ^ k) 1 n (by omega)
    have h3 : n ^ k * 1 = n ^ k := Nat.mul_one (n ^ k)
    omega

/-- The powers' monotonicity in the exponent (own induction; core-safe). -/
theorem pow_le_pow_of_le (n : Nat) (h1 : 1 ≤ n) (a b : Nat) (h2 : a ≤ b) :
    n ^ a ≤ n ^ b := by
  have hab : a + (b - a) = b := by omega
  have hsplit : n ^ (a + (b - a)) = n ^ a * n ^ (b - a) := Nat.pow_add n a (b - a)
  have hge : 1 ≤ n ^ (b - a) := one_le_pow_mine n h1 (b - a)
  have hmul : n ^ a * 1 ≤ n ^ a * n ^ (b - a) := mul_ge_of_ge (n ^ a) 1 (n ^ (b - a)) hge
  have hone : n ^ a * 1 = n ^ a := Nat.mul_one (n ^ a)
  rw [← hab]
  omega

/-- The sum of two powers is dominated by the power of the summed+1 exponent
(n ≥ 2): the witness-composition arithmetic's one real inequality. -/
theorem pow_sum_le_pow_succ (n : Nat) (h : 2 ≤ n) (a b : Nat) :
    n ^ a + n ^ b ≤ n ^ (a + b + 1) := by
  have hmono1 : n ^ a ≤ n ^ (a + b) := pow_le_pow_of_le n (by omega) a (a + b) (by omega)
  have hmono2 : n ^ b ≤ n ^ (a + b) := pow_le_pow_of_le n (by omega) b (a + b) (by omega)
  have hpow : n ^ (a + b + 1) = n ^ (a + b) * n := Nat.pow_succ n (a + b)
  have hmul : n ^ (a + b) * 2 ≤ n ^ (a + b) * n :=
    mul_ge_of_ge (n ^ (a + b)) 2 n (by omega)
  have htwo : n ^ (a + b) * 2 = n ^ (a + b) + n ^ (a + b) := by omega
  omega
'''

STAGE3 = '''
/-! ### Stage 3: the forward chain (the seal's engine, proved unconditionally) -/

/-- THE FORWARD CHAIN (the Cook-Reckhow engine, the seal's real content): a
p-bounded, sound, checkable proof system with the size convention
(string length ≤ size measure) puts the toy tautology language INTO the toy's
NP. The witness: the p-bound's proof itself, concatenated with the check's
witness (the witness-composition arithmetic is `pow_sum_le_pow_succ` at the
tautology's length ≥ 2). This theorem does NOT discharge the canary — it is
the reason the canary and p-boundedness are in tension. -/
theorem toyNP_of_pbounded (Prv : List Bool → List Bool → Prop) (Sz : List Bool → Nat)
    (hsound : ToyProofSystem tautOfBits Prv)
    (hcheck : PrvCheckable Prv)
    (hSz : ∀ pf : List Bool, pf.length ≤ Sz pf)
    (hpb : ToyPBounded tautOfBits Prv Sz) :
    ToyNP tautOfBits := by
  obtain ⟨c1, k01, hpbbody⟩ := hpb
  obtain ⟨c2, k02, V, hsize, ha, hb⟩ := hcheck
  refine ⟨c1 + c2 + 1, k01 + k02 + 1, V, ?_, ?_⟩
  · intro n
    have h1 := hsize n
    rcases n with _ | n1
    · rcases Nat.eq_zero_or_pos c2 with hc20 | hc2p
      · subst hc20
        have hr : (0: Nat) ^ (c1 + 0 + 1) = 0 := Nat.zero_pow (by omega)
        rw [hr]
        rw [Nat.pow_zero] at h1
        omega
      · have hr : (0: Nat) ^ c2 = 0 := Nat.zero_pow hc2p
        have hr2 : (0: Nat) ^ (c1 + c2 + 1) = 0 := Nat.zero_pow (by omega)
        rw [hr] at h1
        rw [hr2]
        omega
    · have hmono : (n1 + 1) ^ c2 ≤ (n1 + 1) ^ (c1 + c2 + 1) :=
        pow_le_pow_of_le (n1 + 1) (by omega) c2 (c1 + c2 + 1) (by omega)
      have hstep1 : (n1 + 1) ^ c2 + k02 ≤ (n1 + 1) ^ (c1 + c2 + 1) + k02 :=
        Nat.add_le_add_right hmono k02
      have hstep2 : (n1 + 1) ^ (c1 + c2 + 1) + k02 ≤
          (n1 + 1) ^ (c1 + c2 + 1) + (k01 + k02 + 1) := by omega
      exact Nat.le_trans (Nat.le_trans h1 hstep1) hstep2
  · intro s
    constructor
    · intro htau
      have hn2 : 2 ≤ s.length := taut_len_ge s htau
      obtain ⟨pf, hprv, hsz⟩ := hpbbody s htau
      obtain ⟨w, hwlen, hwcheck⟩ := ha s pf hprv
      refine ⟨pf ++ w, ?_, ?_⟩
      · have hla : (pf ++ w).length = pf.length + w.length := List.length_append
        have hpf : pf.length ≤ Sz pf := hSz pf
        have hrel := pow_sum_le_pow_succ s.length hn2 c1 c2
        omega
      · rw [← List.append_assoc]
        exact hwcheck
    · intro ⟨W, hWlen, hWcheck⟩
      obtain ⟨pf, hprv⟩ := hb s W hWcheck
      exact hsound pf s hprv
'''

STAGE4 = '''
/-! ### Stage 4: the seal and the ledger bridge -/

/-- THE TOY COMPLEMENT SEAL: the toy's NP≠coNP canary implies EF is not
p-bounded in the toy's terms. THE HYPOTHESIS REMAINS A HYPOTHESIS: hcanary is
used exactly once, at the final contradiction; nothing in this file (nor in
its landed imports) proves `ToyNP tautOfBits` or its negation
unconditionally. -/
theorem toy_complement_seal (Prv : List Bool → List Bool → Prop) (Sz : List Bool → Nat)
    (hsound : ToyProofSystem tautOfBits Prv)
    (hcheck : PrvCheckable Prv)
    (hSz : ∀ pf : List Bool, pf.length ≤ Sz pf)
    (hcanary : ¬ ToyNP tautOfBits) :
    ¬ ToyPBounded tautOfBits Prv Sz := by
  intro hpb
  exact hcanary (toyNP_of_pbounded Prv Sz hsound hcheck hSz hpb)

/-- THE PREMISE'S TOY GRADUATION (the mirror of the landed `PremiseEF`'s
quantifier structure with the theorems as toy formula strings — the toy's
granularity law; the landed PremiseEF's theorems are Props, the toy's are
strings, so the two terms are named side by side, not identified). -/
def PremiseEFTaut (Prv : List Bool → List Bool → Prop) (Sz : List Bool → Nat) : Prop :=
  ∀ k : Nat, ∃ (T : List Bool) (m : Nat), 2 ≤ m ∧ tautOfBits T = true ∧
    ∀ pf : List Bool, Prv pf T → m ^ k < Sz pf

/-- THE LEDGER BRIDGE (one direction only, and it is the record's direction):
EF not p-bounded (the seal's conclusion) yields the premise's toy-graduated
superpolynomial form. The witness: m := the tautology's own length (≥ 2 by
`taut_len_ge`). The CONVERSE is false in general (a system can have one hard
tautology while remaining p-bounded overall) — the relationship's other
direction is named open content, not claimed. -/
theorem premiseEFtaut_of_not_pbounded (Prv : List Bool → List Bool → Prop)
    (Sz : List Bool → Nat)
    (h : ¬ ToyPBounded tautOfBits Prv Sz) :
    PremiseEFTaut Prv Sz := by
  intro k
  refine Classical.byContradiction (fun hno => ?_)
  refine h ⟨k, 0, fun s hs => ?_⟩
  refine Classical.byContradiction (fun hno2 => ?_)
  have hall : ∀ pf : List Bool, Prv pf s → s.length ^ k < Sz pf := by
    intro pf hprv
    refine Classical.byContradiction (fun hle => ?_)
    exact hno2 ⟨pf, hprv, by omega⟩
  refine hno ⟨s, s.length, ?_, hs, hall⟩
  exact taut_len_ge s hs

/-! ### THE CHAIN, in one theorem-shaped statement (the seal's ledger row)

  ToyNPneCoNPCanary  -(toy_complement_seal)->  ¬ ToyPBounded
                     -(premiseEFtaut_of_not_pbounded)->  PremiseEFTaut

The hypothesis enters at the left edge and is never discharged; the two
conclusion forms are the record's "EF not p-bounded" (the run-178 form) and
the premise's superpolynomial form (the landed PremiseEF's toy graduation).
-/

theorem complement_seal_chain (Prv : List Bool → List Bool → Prop) (Sz : List Bool → Nat)
    (hsound : ToyProofSystem tautOfBits Prv)
    (hcheck : PrvCheckable Prv)
    (hSz : ∀ pf : List Bool, pf.length ≤ Sz pf)
    (hcanary : ToyNPneCoNPCanary) :
    ¬ ToyPBounded tautOfBits Prv Sz ∧ PremiseEFTaut Prv Sz :=
  ⟨toy_complement_seal Prv Sz hsound hcheck hSz hcanary,
   premiseEFtaut_of_not_pbounded Prv Sz
     (toy_complement_seal Prv Sz hsound hcheck hSz hcanary)⟩

/-! ### The must-fail check's third form (the derivation's canary dependency,
stated as the contrapositive's shape): WITHOUT the canary the seal is silent —
the forward chain is the only unconditional content, and it concludes the
canary's NEGATION-under-hypotheses, never the canary itself. NO P VS NP CLAIM.
The filters remain filters. Circle. -/
'''

STAGES = [HEADER, STAGE1, STAGE2, STAGE3, STAGE4]

def main():
    stage = int(sys.argv[1])
    text = ''.join(STAGES[:stage + 1])
    path = os.path.join(ROOT, 'ConditionalComplementSeal.lean')
    data = text.replace('\\r\\n', '\\n').encode('utf-8')  # LF, no BOM
    with open(path, 'wb') as f:
        f.write(data)
    print(f'wrote {path} stage {stage} ({len(data)} bytes)')

if __name__ == '__main__':
    main()
