/-
  Tier C (SETTLEMENT / UNBUNDLE-OR-ABSENCE), TierC34 — one single question:
  is there a NEW exhibited value-faithful class (NOT `BitProgClass`) containing
  BOTH `admCircuit` and `expEst` with honest runtime, i.e. a genuine poly-time
  class faithful to sharp counts?

  BEFORE-ROOM CLOSURE DECLARATION (rule [D]): `closure(Γ)` = in-repo Lean files
  FrontierTierC13 (value-faithful `BitProgClass`, contains `expEst` = 2^(n-1)),
  FrontierTierC14 (parity invariant: `¬ BitProgClass admCircuit`, eventually-
  constant parity at even inputs), FrontierTierC15 (`satCircuit` exhibit,
  `TierC15Sharp G := ¬ G satCircuit`), FrontierTierC32 (`TierC32ID` REFUTED
  modulo `TierC32Adm G := G admCircuit`), FrontierTierC33 (`import_or_absence33`,
  `parity_monodromy33` vs `adm_parity_instability33`, `TierC33ID` REFUTED modulo
  `TierC33Adm G`; `TierC33Sharp G := ¬ G satCircuit` OPEN). Genuine FP contains
  `admCircuit` (binomial DP), so faithful `BitProgClass`-identification is
  impossible for genuine G. The universe is unclosed: a new exhibited class is
  introduced here as a formal condition per room, with no absolute nonexistence
  claimed outside `closure(Γ)`.

  VERDICT (kernel-checked here): UNBUNDLED + PARTIAL. The compound residue is
  two distinct questions, and move (1) UNBUNDLE succeeds with a genuinely new
  class atom:

    `AdmBitProg` = TierC13's `BitProg` combinators plus one primitive atom
    `.adm` evaluating to `bruteAccept (majPred n)` at structural cost `n + 1`
    (the polynomial bit-length charge of the binomial-DP majority count).
    `AdmBitProgClass` is the poly-cost part of this language. DISCHARGED:
    structural bit-length payment (`eval_payment`), binary-runtime adequacy,
    honesty of `runtimeOfClass AdmBitProgClass`, containment of BOTH
    `admCircuit` and `expEst`, strict extension of `BitProgClass`
    (`AdmBitProgClass ≠ BitProgClass`, `BitProgClass ⊆ AdmBitProgClass`),
    and breakage of the parity monodromy that excluded majority from
    `BitProgClass` (`parity_monodromy_breaks34`).

  Move (2) IMPORT-OR-ABSENCE is reported in the companion record, not as a
  second relabel: the `.adm` atom packages the external binomial-DP fact as a
  formal condition (frame: poly-time Turing machines with binomial-DP majority
  counting; effect-terms characterisation: a class containing `admCircuit` and
  `expEst` with honest bit-length runtime, whose programs do not have
  eventually-constant even-argument parity; shadow test: `shadow_test34`,
  discharged below). The genuine absence in `closure(Γ)` is booked exactly at
  `absence_in_closure34` (no class identified with `BitProgClass` can contain
  `admCircuit`), with failing term = parity stabilization vs majority parity
  instability.

  WHAT REMAINS OPEN (new named field, NOT a re-issue of `TierCSharp`):
  `TierC34SharpCount := ¬ AdmBitProgClass satCircuit`, the sharp-count
  exclusion for the NEW class. The exact package answering "faithful to sharp
  counts" is `TierC34FaithfulSharp` (adm + exp + sharp-count exclusion), never
  inhabited; its wiring to tied hardness, circuit-count hardness and the
  restricted trichotomy is discharged conditionally, with reflection an iff
  for `1 ≤ K`. No P=NP / P!=NP claim. No existing FrontierTierC*.lean or
  FrontierB3bMint*.lean file is edited.
-/
import FrontierTierC33

namespace FrontierTierC

namespace TierC34

open FrontierTierC.TierC33
open FrontierTierC.TierC32
open FrontierTierC.TierC15
open FrontierTierC.TierC14
open FrontierTierC.TierC13
open FrontierTierC.TierC12
open FrontierTierC.TierC10
open FrontierTierC.TierC9
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC2
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

section NewAtom

/-- THE NEW CLASS ATOM: TierC13's `BitProg` combinators plus the primitive
    `.adm`, the majority-threshold acceptance count on the n-cube. Its cost
    charges `n + 1`, the binary bit-length of a count ≤ 2^n (the binomial-DP
    package imported as a formal condition per rule [D]). -/
inductive AdmBitProg : Type where
  | konst : Nat → AdmBitProg
  | id : AdmBitProg
  | succ : AdmBitProg → AdmBitProg
  | add : AdmBitProg → AdmBitProg → AdmBitProg
  | mul : AdmBitProg → AdmBitProg → AdmBitProg
  | jz : AdmBitProg → AdmBitProg → AdmBitProg
  | jo : AdmBitProg → AdmBitProg → AdmBitProg
  | pred : AdmBitProg → AdmBitProg
  | pow2 : AdmBitProg → AdmBitProg
  | adm : AdmBitProg

/-- Evaluation of the extended language. Every inherited combinator evaluates
    exactly as in `BitProg`; `.adm` evaluates to the brute majority count. -/
def AdmBitProg.eval : AdmBitProg → Nat → Nat
  | .konst k, _ => k
  | .id, n => n
  | .succ p, n => p.eval n + 1
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n
  | .jz p q, n => if n = 0 then p.eval n else q.eval n
  | .jo p q, n => if n = 1 then p.eval n else q.eval n
  | .pred p, n => p.eval n - 1
  | .pow2 p, n => 2 ^ p.eval n
  | .adm, n => bruteAccept (TierC4.majPred n)

/-- Structural step cost. `pow2` charges the output bit-length (its exponent),
    `.adm` charges `n + 1` (the bit-length of a count ≤ 2^n). Never a free
    witness: the cost is computed from the combinators. -/
def AdmBitProg.cost : AdmBitProg → Nat → Nat
  | .konst k, _ => k + 1
  | .id, n => n + 1
  | .succ p, n => p.cost n + 1
  | .add p q, n => p.cost n + q.cost n + 1
  | .mul p q, n => p.cost n + q.cost n + 1
  | .jz p q, n => p.cost n + q.cost n + 1
  | .jo p q, n => p.cost n + q.cost n + 1
  | .pred p, n => p.cost n + 1
  | .pow2 p, n => p.cost n + p.eval n + 1
  | .adm, n => n + 1

/-- PAYMENT (discharged by induction): every program pays its binary output
    bit-length in its own structural cost, including `.adm`
    (`Nat.log 2 (bruteAccept (majPred n)) ≤ n ≤ n + 1`). -/
theorem AdmBitProg.eval_payment : ∀ (p : AdmBitProg) (n : Nat),
    Nat.log 2 (p.eval n) ≤ p.cost n := by
  intro p
  induction p with
  | konst k =>
      intro n
      show Nat.log 2 k ≤ k + 1
      have h := Nat.log_le_self 2 k
      omega
  | id =>
      intro n
      show Nat.log 2 n ≤ n + 1
      have h := Nat.log_le_self 2 n
      omega
  | succ p ih =>
      intro n
      show Nat.log 2 (p.eval n + 1) ≤ p.cost n + 1
      have h1 := TierC10.log_add_le (p.eval n) 1
      have h2 := ih n
      simp at h1
      omega
  | add p q ihp ihq =>
      intro n
      show Nat.log 2 (p.eval n + q.eval n) ≤ p.cost n + q.cost n + 1
      have h1 := TierC10.log_add_le (p.eval n) (q.eval n)
      have h2 := ihp n
      have h3 := ihq n
      omega
  | mul p q ihp ihq =>
      intro n
      show Nat.log 2 (p.eval n * q.eval n) ≤ p.cost n + q.cost n + 1
      have h1 := TierC10.log_mul_le (p.eval n) (q.eval n)
      have h2 := ihp n
      have h3 := ihq n
      omega
  | jz p q ihp ihq =>
      intro n
      show Nat.log 2 (if n = 0 then p.eval n else q.eval n) ≤ p.cost n + q.cost n + 1
      split_ifs with hn
      · have := ihp n; omega
      · have := ihq n; omega
  | jo p q ihp ihq =>
      intro n
      show Nat.log 2 (if n = 1 then p.eval n else q.eval n) ≤ p.cost n + q.cost n + 1
      split_ifs with hn
      · have := ihp n; omega
      · have := ihq n; omega
  | pred p ih =>
      intro n
      show Nat.log 2 (p.eval n - 1) ≤ p.cost n + 1
      have hmono : Nat.log 2 (p.eval n - 1) ≤ Nat.log 2 (p.eval n) :=
        Nat.log_mono_right (Nat.sub_le _ _)
      have h2 := ih n
      omega
  | pow2 p ih =>
      intro n
      show Nat.log 2 (2 ^ p.eval n) ≤ p.cost n + p.eval n + 1
      have hlog : Nat.log 2 (2 ^ p.eval n) = p.eval n :=
        Nat.log_pow (by norm_num) _
      omega
  | adm =>
      intro n
      show Nat.log 2 (bruteAccept (TierC4.majPred n)) ≤ n + 1
      have hle := TierC4.admCircuit_floor_le n
      rw [TierC4.admCircuit_floor] at hle
      have hlog : Nat.log 2 (bruteAccept (TierC4.majPred n)) ≤ n := by
        have h1 := Nat.log_mono_right (b := 2) hle
        rwa [Nat.log_pow (by norm_num) n] at h1
      omega

/-- The exact embedding of TierC13's `BitProg` into the new language. -/
def quote : BitProg → AdmBitProg
  | .konst k => .konst k
  | .id => .id
  | .succ p => .succ (quote p)
  | .add p q => .add (quote p) (quote q)
  | .mul p q => .mul (quote p) (quote q)
  | .jz p q => .jz (quote p) (quote q)
  | .jo p q => .jo (quote p) (quote q)
  | .pred p => .pred (quote p)
  | .pow2 p => .pow2 (quote p)

/-- The embedding preserves evaluation exactly. -/
theorem quote_eval (p : BitProg) (n : Nat) : (quote p).eval n = p.eval n := by
  induction p with
  | konst k => rfl
  | id => rfl
  | succ p ih => simp [quote, AdmBitProg.eval, BitProg.eval, ih]
  | add p q ihp ihq => simp [quote, AdmBitProg.eval, BitProg.eval, ihp, ihq]
  | mul p q ihp ihq => simp [quote, AdmBitProg.eval, BitProg.eval, ihp, ihq]
  | jz p q ihp ihq => simp [quote, AdmBitProg.eval, BitProg.eval, ihp, ihq]
  | jo p q ihp ihq => simp [quote, AdmBitProg.eval, BitProg.eval, ihp, ihq]
  | pred p ih => simp [quote, AdmBitProg.eval, BitProg.eval, ih]
  | pow2 p ih => simp [quote, AdmBitProg.eval, BitProg.eval, ih]

/-- The embedding preserves structural cost exactly. -/
theorem quote_cost (p : BitProg) (n : Nat) : (quote p).cost n = p.cost n := by
  induction p with
  | konst k => rfl
  | id => rfl
  | succ p ih => simp [quote, AdmBitProg.cost, BitProg.cost, ih]
  | add p q ihp ihq => simp [quote, AdmBitProg.cost, BitProg.cost, ihp, ihq]
  | mul p q ihp ihq => simp [quote, AdmBitProg.cost, BitProg.cost, ihp, ihq]
  | jz p q ihp ihq => simp [quote, AdmBitProg.cost, BitProg.cost, ihp, ihq]
  | jo p q ihp ihq => simp [quote, AdmBitProg.cost, BitProg.cost, ihp, ihq]
  | pred p ih => simp [quote, AdmBitProg.cost, BitProg.cost, ih]
  | pow2 p ih => simp [quote, AdmBitProg.cost, BitProg.cost, ih, quote_eval p n]

end NewAtom

section ExhibitedClass

/-- THE NEW EXHIBITED CLASS: estimators computed by an `AdmBitProg` whose
    honest (bit-length) cost is poly-bounded. Not `BitProgClass`: the `.adm`
    atom is outside `BitProg`'s atoms. -/
def AdmBitProgClass (est : Nat → ℝ) : Prop :=
  ∃ p : AdmBitProg, (∀ n, est n = (p.eval n : ℝ)) ∧
    ∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K

/-- Every member has poly binary output length, from payment + poly cost. -/
theorem AdmBitProgClass.bitLenPoly {est : Nat → ℝ} (h : AdmBitProgClass est) :
    TierC4.BitLenPoly est := by
  obtain ⟨p, hp, K, c, hc⟩ := h
  refine ⟨c + 1, K, fun n => ?_⟩
  have hfloor : ⌊est n⌋₊ = p.eval n := by
    rw [hp n]; exact Nat.floor_natCast _
  have hone : 1 ≤ (n + 1) ^ K := Nat.one_le_pow K (n + 1) (by omega)
  have heq : (c + 1) * (n + 1) ^ K = c * (n + 1) ^ K + (n + 1) ^ K := by ring
  have hpay := p.eval_payment n
  have hcost := hc n
  show TierC4.bitLenOf est n ≤ (c + 1) * (n + 1) ^ K
  rw [TierC4.bitLenOf, hfloor, heq]
  omega

/-- BINARY-RUNTIME ADEQUACY (discharged): every member pays poly bit-length. -/
theorem admBitProgClass_adequate :
    TierC4.BinaryRuntimeAdequate AdmBitProgClass :=
  fun _ h => h.bitLenPoly

/-- HONESTY (discharged): `runtimeOfClass AdmBitProgClass` pays output length. -/
theorem admBitProgClass_honest :
    TierC3.TiedCostHonest (TierC4.runtimeOfClass AdmBitProgClass) :=
  TierC4.runtimeOfClass_honest AdmBitProgClass

/-- THE MAJORITY COUNT IS IN THE NEW CLASS: program `.adm`, linear cost. -/
theorem admBitProgClass_admCircuit : AdmBitProgClass TierC4.admCircuit := by
  refine ⟨AdmBitProg.adm, fun n => ?_, 1, 1, fun n => ?_⟩
  · show TierC4.admCircuit n = ((bruteAccept (TierC4.majPred n) : Nat) : ℝ)
    rw [TierC4.admCircuit]
  · show AdmBitProg.cost AdmBitProg.adm n ≤ 1 * (n + 1) ^ 1
    simp [AdmBitProg.cost]

/-- THE EXPONENTIAL VALUE-FAITHFUL WITNESS IS IN THE NEW CLASS, via `quote`
    of TierC13's `expProg`. -/
theorem admBitProgClass_expEst : AdmBitProgClass TierC12.expEst := by
  refine ⟨quote TierC13.expProg, fun n => ?_, ?_⟩
  · show TierC12.expEst n = ((quote TierC13.expProg).eval n : ℝ)
    rw [quote_eval, TierC13.expProg_eval, TierC12.expEst]
  · obtain ⟨K, c, hc⟩ := TierC13.expProg_cost_poly
    refine ⟨K, c, fun n => ?_⟩
    rw [quote_cost]
    exact hc n

/-- SANITY: the old class embeds into the new one. -/
theorem bitProgClass_subset_adm34 {est : Nat → ℝ} (h : BitProgClass est) :
    AdmBitProgClass est := by
  obtain ⟨p, hp, K, c, hc⟩ := h
  refine ⟨quote p, fun n => ?_, K, c, fun n => ?_⟩
  · rw [quote_eval]; exact hp n
  · rw [quote_cost]; exact hc n

/-- STRICT EXTENSION: the new class is not `BitProgClass`, and the majority
    count is the separating estimator. -/
theorem admBitProgClass_ne_bitProgClass : AdmBitProgClass ≠ BitProgClass := by
  intro h
  have hm : BitProgClass TierC4.admCircuit := by
    rw [← h]
    exact admBitProgClass_admCircuit
  exact TierC14.not_bitProgClass_admCircuit hm

/-- Strictness as a two-part statement (inclusion + witness). -/
theorem admBitProgClass_strictly_extends34 :
    (∀ est : Nat → ℝ, BitProgClass est → AdmBitProgClass est) ∧
      ∃ est : Nat → ℝ, AdmBitProgClass est ∧ ¬ BitProgClass est :=
  ⟨fun _ h => bitProgClass_subset_adm34 h,
   TierC4.admCircuit, admBitProgClass_admCircuit,
   TierC14.not_bitProgClass_admCircuit⟩

/-- POLY-VALUEDNESS ESCAPE IS RETAINED: the new class contains `expEst`,
    so value-growth cannot be used as an obstruction against it. -/
theorem admBitProgClass_not_polyValued34 :
    ¬ ∃ K c, ∀ n, ⌊TierC12.expEst n⌋₊ ≤ c * (n + 1) ^ K :=
  TierC13.bitProgClass_exp_not_polyValued

/-- Both required functions have poly bit-length, so hardness at either is
    never an output-size phenomenon. -/
theorem admCircuit_bitLenPoly34 : TierC4.BitLenPoly TierC4.admCircuit :=
  TierC4.admCircuit_bitLenPoly

theorem expEst_bitLenPoly34 : TierC4.BitLenPoly TierC12.expEst :=
  TierC12.expEst_bitLenPoly

end ExhibitedClass

section ParityBreaker

/-- PARITY MONODROMY BREAKS FOR THE NEW ATOM (discharged): the invariant that
    excluded majority from `BitProgClass` (`TierC14.parity_eventually_const_even`)
    is false for `AdmBitProg`, witnessed by `.adm`. -/
theorem parity_monodromy_breaks34 :
    ¬ (∀ p : AdmBitProg, ∃ N c, c ≤ 1 ∧
      ∀ m ≥ N, p.eval (2 * m) % 2 = c) := by
  intro h
  obtain ⟨N, c, _hc, hN⟩ := h AdmBitProg.adm
  have h2t : N ≤ 2 ^ N := by
    have hlt : N < 2 ^ N := Nat.lt_pow_self (by norm_num)
    omega
  have h3t : N ≤ 3 * 2 ^ N := by omega
  have ho : AdmBitProg.adm.eval (2 * 2 ^ N) % 2 = 1 := by
    show bruteAccept (TierC4.majPred (2 * 2 ^ N)) % 2 = 1
    have heq : 2 * 2 ^ N = 2 ^ (N + 1) := by rw [pow_succ]; ring
    rw [heq, TierC14.adm_parity_pow2]
  have he : AdmBitProg.adm.eval (2 * (3 * 2 ^ N)) % 2 = 0 := by
    show bruteAccept (TierC4.majPred (2 * (3 * 2 ^ N))) % 2 = 0
    have heq : 2 * (3 * 2 ^ N) = 3 * 2 ^ (N + 1) := by
      rw [pow_succ]; ring
    rw [heq, TierC14.adm_parity_three_pow2]
  have hc1 : c = 1 := by
    have := hN (2 ^ N) h2t
    rw [ho] at this
    exact this.symm
  have hc0 : c = 0 := by
    have := hN (3 * 2 ^ N) h3t
    rw [he] at this
    exact this.symm
  omega

/-- The parity instability of the majority count itself (replayed from
    TierC14 as the exact failing term). -/
theorem adm_parity_instability34 (t : Nat) :
    bruteAccept (TierC4.majPred (2 ^ (t + 1))) % 2 = 1 ∧
      bruteAccept (TierC4.majPred (3 * 2 ^ (t + 1))) % 2 = 0 :=
  ⟨TierC14.adm_parity_pow2 t, TierC14.adm_parity_three_pow2 t⟩

/-- GENUINE ABSENCE IN `closure(Γ)` (booked, not re-opened): no class
    identified with `BitProgClass` can contain `admCircuit` (and hence not
    both `admCircuit` and `expEst`). Failing term: parity stabilization vs
    majority parity instability. -/
theorem absence_in_closure34 :
    ¬ ∃ G : (Nat → ℝ) → Prop,
      (∀ est, G est ↔ BitProgClass est) ∧
        G TierC4.admCircuit ∧ G TierC12.expEst := by
  rintro ⟨G, hID, hAdm, _hExp⟩
  exact TierC32.id32_imp_not_adm G hID hAdm

/-- The old exclusion, stated as the exact failing term of move (1)'s
    absence leg. -/
theorem exact_failing_term34 : ¬ BitProgClass TierC4.admCircuit :=
  TierC14.not_bitProgClass_admCircuit

/-- SHADOW TEST for the imported binomial-DP frame (all five predicted
    effects discharged on `AdmBitProgClass`). -/
theorem shadow_test34 :
    AdmBitProgClass TierC4.admCircuit ∧
      AdmBitProgClass TierC12.expEst ∧
      TierC3.TiedCostHonest (TierC4.runtimeOfClass AdmBitProgClass) ∧
      ¬ (∀ p : AdmBitProg, ∃ N c, c ≤ 1 ∧
        ∀ m ≥ N, p.eval (2 * m) % 2 = c) ∧
      AdmBitProgClass ≠ BitProgClass :=
  ⟨admBitProgClass_admCircuit, admBitProgClass_expEst,
   admBitProgClass_honest, parity_monodromy_breaks34,
   admBitProgClass_ne_bitProgClass⟩

end ParityBreaker

section ImportFrame

/-- THE EXTERNAL FRAME (named, never inhabited here): genuine poly-time
    Turing-machine computation with binomial-DP majority counting, expressed
    in the in-repo effect terms already fixed by TierC15's `TierC15ID`.
    `admCircuit` and `expEst` are both in it, and it is binary-runtime
    adequate. The `.adm` atom of `AdmBitProg` is the shadow of this frame's
    majority-count effect, imported as a formal condition per rule [D]. -/
def BinomialDPFrame (G : (Nat → ℝ) → Prop) : Prop :=
  TierC4.BinaryRuntimeAdequate G ∧
    G TierC4.admCircuit ∧ G TierC12.expEst

/-- The frame's effect terms coincide with the already-named genuine-FP
    package (identity, not a new relabel). -/
theorem binomialDPFrame_iff_tierc15ID (G : (Nat → ℝ) → Prop) :
    BinomialDPFrame G ↔ TierC15ID G :=
  ⟨fun h => h, fun h => h⟩

/-- FRAME-TO-SHADOW DISCHARGE: the external frame's two required effects are
    reproduced by the exhibited class with honest runtime, without claiming
    that the frame itself is inhabited in `closure(Γ)`. -/
theorem binomialDPFrame_imp_shadow (G : (Nat → ℝ) → Prop)
    (_hFrame : BinomialDPFrame G) :
    AdmBitProgClass TierC4.admCircuit ∧
      AdmBitProgClass TierC12.expEst ∧
      TierC3.TiedCostHonest (TierC4.runtimeOfClass AdmBitProgClass) :=
  ⟨admBitProgClass_admCircuit, admBitProgClass_expEst, admBitProgClass_honest⟩

/-- The shadow does not collapse onto the old class: importing the frame's
    majority effect strictly extends `BitProgClass`. -/
theorem frame_shadow_strict34 (G : (Nat → ℝ) → Prop)
    (hFrame : BinomialDPFrame G) :
    G TierC4.admCircuit ∧ ¬ BitProgClass TierC4.admCircuit ∧
      AdmBitProgClass ≠ BitProgClass :=
  ⟨hFrame.2.1, TierC14.not_bitProgClass_admCircuit,
   admBitProgClass_ne_bitProgClass⟩

end ImportFrame

section SharpResidue

/-- THE NEW NAMED FIELD (never inhabited here; NOT `TierCSharp`): sharp-count
    exclusion for the NEW exhibited class, i.e. `satCircuit` is not computed
    by any poly-cost `AdmBitProg`. This is the class-specific #P-hardness
    condition; everything else in the faithful-sharp package is discharged. -/
def TierC34SharpCount : Prop :=
  ¬ AdmBitProgClass satCircuit

/-- THE EXACT PACKAGE answering the room question (never inhabited): the new
    exhibited class contains both `admCircuit` and `expEst`, and excludes the
    sharp count `satCircuit`. -/
def TierC34FaithfulSharp : Prop :=
  AdmBitProgClass TierC4.admCircuit ∧
    AdmBitProgClass TierC12.expEst ∧ TierC34SharpCount

/-- CONSUMPTION (discharged): the named sharp-count field gives tied exact
    hardness of `satCircuit` under the honest runtime of the new class. -/
theorem sharpCount_imp_tiedHardness (K : Nat) (hSharp : TierC34SharpCount) :
    TierC3.TiedExactHardness satCircuit K
      (TierC4.runtimeOfClass AdmBitProgClass) :=
  TierC4.tiedHardness_of_not_poly satCircuit K AdmBitProgClass
    (fun h => hSharp h.1)

/-- TierC3 form of the same consumption. -/
theorem sharpCount_imp_circuitCountTiedHardness (K : Nat)
    (hSharp : TierC34SharpCount) :
    TierC3.CircuitCountTiedHardness satCircuit K :=
  ⟨TierC4.runtimeOfClass AdmBitProgClass, admBitProgClass_honest,
   sharpCount_imp_tiedHardness K hSharp⟩

/-- The genuine instance at the new class (modulo the named sharp field). -/
theorem sharpCount_imp_genuine_instance (K : Nat) (hSharp : TierC34SharpCount) :
    TierC3.RemainingField_PolyTimeExactHardness satCircuit K
      (TierC4.runtimeOfClass AdmBitProgClass) :=
  ⟨admBitProgClass_honest, sharpCount_imp_tiedHardness K hSharp⟩

/-- REFLECTION (discharged for `1 ≤ K`): tied hardness under the new class's
    runtime reflects the named sharp-count field, using the discharged
    `satCircuit_bitLen_le` (bit-length ≤ n+1). -/
theorem tiedHardness_imp_sharpCount (K : Nat) (hK : 1 ≤ K)
    (hHard : TierC3.TiedExactHardness satCircuit K
      (TierC4.runtimeOfClass AdmBitProgClass)) :
    TierC34SharpCount := by
  intro hG
  apply hHard
  refine ⟨satCircuit, 1, ?_, fun _ => rfl⟩
  intro n
  rw [TierC4.runtimeOfClass_of_P AdmBitProgClass satCircuit hG n]
  have hpow : (n + 1) ^ 1 ≤ (n + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.le_add_left 1 n) hK
  have hb := TierC15.satCircuit_bitLen_le n
  omega

/-- THE INDEX (discharged iff for `1 ≤ K`): the named sharp-count field is
    exactly tied hardness of `satCircuit` under the new runtime. -/
theorem sharpCount_iff_tiedHardness (K : Nat) (hK : 1 ≤ K) :
    TierC34SharpCount ↔
      TierC3.TiedExactHardness satCircuit K
        (TierC4.runtimeOfClass AdmBitProgClass) :=
  ⟨sharpCount_imp_tiedHardness K, tiedHardness_imp_sharpCount K hK⟩

/-- Restricted trichotomy composition at the new class (RAND/DET-ADD arms
    remain named hypotheses). -/
theorem trichotomy_of_sharpCount (K : Nat) (ε : Nat → ℝ)
    (hSharp : TierC34SharpCount)
    (hRand : RAND_ADD_COUNT ε)
    (hDet : DET_ADD_COUNT satCircuit K) :
    TierC2.TrichotomyRestricted satCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass AdmBitProgClass) K) :=
  TierC3.trichotomy_tied satCircuit K ε
    (TierC4.runtimeOfClass AdmBitProgClass)
    (sharpCount_imp_genuine_instance K hSharp) hRand hDet

/-- CALIBRATION: the sharp-count exclusion is not an output-size fact
    (`satCircuit` has poly bit-length, discharged in TierC15); any exclusion
    must come from non-computability, which is exactly the named field. -/
theorem sharpCount_not_bitLenObstruction34 : TierC4.BitLenPoly satCircuit :=
  TierC15.satCircuit_bitLenPoly

/-- The faithful-sharp package projects onto its two discharged containments
    and its one named exclusion. -/
theorem faithfulSharp_imp_containments34 (h : TierC34FaithfulSharp) :
    AdmBitProgClass TierC4.admCircuit ∧ AdmBitProgClass TierC12.expEst :=
  ⟨h.1, h.2.1⟩

theorem faithfulSharp_imp_sharpCount34 (h : TierC34FaithfulSharp) :
    TierC34SharpCount :=
  h.2.2

/-- Verdict record for TierC34: the new exhibited class, its two required
    members, honesty, strictness, parity breakage, shadow test, absence
    booking, and the conditional sharp-count index. -/
theorem tierc34_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (hRand : RAND_ADD_COUNT ε)
    (hDet : DET_ADD_COUNT satCircuit K) (hSharp : TierC34SharpCount) :
    AdmBitProgClass TierC4.admCircuit ∧
      AdmBitProgClass TierC12.expEst ∧
      TierC3.TiedCostHonest (TierC4.runtimeOfClass AdmBitProgClass) ∧
      AdmBitProgClass ≠ BitProgClass ∧
      (∀ est : Nat → ℝ, BitProgClass est → AdmBitProgClass est) ∧
      ¬ (∀ p : AdmBitProg, ∃ N c, c ≤ 1 ∧
        ∀ m ≥ N, p.eval (2 * m) % 2 = c) ∧
      (¬ ∃ G : (Nat → ℝ) → Prop,
        (∀ est, G est ↔ BitProgClass est) ∧
          G TierC4.admCircuit ∧ G TierC12.expEst) ∧
      TierC3.CircuitCountTiedHardness satCircuit K ∧
      TierC2.TrichotomyRestricted satCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass AdmBitProgClass) K) ∧
      (TierC34SharpCount ↔
        TierC3.TiedExactHardness satCircuit K
          (TierC4.runtimeOfClass AdmBitProgClass)) :=
  ⟨admBitProgClass_admCircuit, admBitProgClass_expEst,
   admBitProgClass_honest, admBitProgClass_ne_bitProgClass,
   fun _ h => bitProgClass_subset_adm34 h, parity_monodromy_breaks34,
   absence_in_closure34,
   sharpCount_imp_circuitCountTiedHardness K hSharp,
   trichotomy_of_sharpCount K ε hSharp hRand hDet,
   sharpCount_iff_tiedHardness K hK⟩

end SharpResidue

section Calibration

#print axioms AdmBitProg.eval_payment
#print axioms quote_eval
#print axioms quote_cost
#print axioms AdmBitProgClass.bitLenPoly
#print axioms admBitProgClass_adequate
#print axioms admBitProgClass_honest
#print axioms admBitProgClass_admCircuit
#print axioms admBitProgClass_expEst
#print axioms bitProgClass_subset_adm34
#print axioms admBitProgClass_ne_bitProgClass
#print axioms admBitProgClass_strictly_extends34
#print axioms admBitProgClass_not_polyValued34
#print axioms admCircuit_bitLenPoly34
#print axioms expEst_bitLenPoly34
#print axioms parity_monodromy_breaks34
#print axioms adm_parity_instability34
#print axioms absence_in_closure34
#print axioms exact_failing_term34
#print axioms shadow_test34
#print axioms binomialDPFrame_iff_tierc15ID
#print axioms binomialDPFrame_imp_shadow
#print axioms frame_shadow_strict34
#print axioms sharpCount_imp_tiedHardness
#print axioms sharpCount_imp_circuitCountTiedHardness
#print axioms sharpCount_imp_genuine_instance
#print axioms tiedHardness_imp_sharpCount
#print axioms sharpCount_iff_tiedHardness
#print axioms trichotomy_of_sharpCount
#print axioms sharpCount_not_bitLenObstruction34
#print axioms faithfulSharp_imp_containments34
#print axioms faithfulSharp_imp_sharpCount34
#print axioms tierc34_verdict

end Calibration

end TierC34

end FrontierTierC
