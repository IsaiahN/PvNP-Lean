/-
  Tier C (TIER C46 — exact certificate shapes in Lean, formalization + conditional
  equivalences only). MODE: grounded. User's word: "so use them to build the lean".

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(Γ46)` = the in-repo TierC closure
  up to `FrontierTierC45` (which contains the kernel-checked Arora–Barak Lemma 17.7
  `FrontierTierC.TierC45.lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` and the reduced
  conditional P vs NP theorem `p_vs_NP_conditional45`), plus Tier B CLOSED
  (`3a4d9136`) and cslib-frontier at pinned rev
  `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared in-file as
  `ClosureGamma46`, witnessed by `closureGamma46`; the universe outside it is
  unclosed. `hAbs : ValiantReceiptAbsence36`, `PEqNP_imp_PPEqP45`,
  `CountLevelNegation67`, `NonRelativizingSignPreservingUpperBond56`,
  `ExactCertShape k` and `HalfCertShape k` are DECLARED EXTERNAL CONDITIONS /
  FORMAL CONDITIONS PER ROOM, NEVER INHABITED. No `hAbs`, `hPP`,
  `#3SAT ∉ FP`, or `P = NP ⇒ PP = P` is proved or refuted here.

  SINGLE QUESTION (unbundled; formalization + conditional equivalences only):
  write the exact certificate shapes (`ExactCert`, `HalfCert` with `TieCert`,
  `CountLevelNegation67`, `NonRelativizingSignPreservingUpperBond56`) as precise
  Lean definitions/propositions over our existing classes, and prove only what
  follows from already-checked bridges.

  VERDICT: SHAPES FORMALIZED + CONDITIONAL EQUIVALENCES KERNEL-CHECKED.
    (1) A fixed-in-advance cost index `k` ([A], never re-widened) is carried by
        `PolyDegBound k t := ∃ c, ∀ n, t n ≤ c * (n + 1) ^ k` and
        `ComputableInPolyDeg k f encIn encOut`, an explicit degree-≤k
        specialization of `ComputableInPolyTime`. `computableInPolyTime_iff_exists_polyDeg`
        proves that `ComputableInPolyTime` is exactly `∃ k, ComputableInPolyDeg k`.
    (2) `ExactCertShape k := ComputableInPolyDeg k SharpSAT encCNF encNat` is the
        exact `#SAT` certificate at fixed cost `k`; via Valiant/Cook–Levin
        #P-completeness, `(∃ k, ExactCertShape k) ↔ SharpPSubsetFP40` (tierc_40's
        `#P = FP` effect term), and `ExactCertShape k → PPEqP43` by Lemma 17.7.
    (3) `TieCert` books the exact half `2^(n-1)` and the tie decider
        `f a = q` alongside the threshold decider `q ≤ f a`; `HalfCertShape k`
        is the degree-≤k threshold enclosure with an explicit `TieCert`
        component. `(∃ k, HalfCertShape k) ↔ PPEqP43 ↔ SharpPEqFP43` by
        `setOf_le_mem_PP`, `sharpP_mem_FP_of_threshold_mem_P` (tierc_42's binary
        search) and Lemma 17.7 (tierc_45).
    (4) `uncosted_shape_trivial`: erasing the cost/uniformity parameters makes
        both certificate specs unconditionally inhabited by brute-force
        `decide` functions — mechanically demonstrating 'named ≠ paid,
        spec ≠ receipt'. All mathematical content lies in the cost index `k`.
    (5) `shape_substitution`: supplying `ExactCertShape k` / `HalfCertShape k`
        discharges `p_vs_NP_conditional45`'s `hPP` leg and yields
        `P encCNF ≠ NP encCNF` through the already-checked proof term, modulo
        `hAbs`. Neither `hAbs` nor any certificate shape is inhabited here.

  SLIDERULE / HOW TOLERANCE ([A]), FIXED IN ADVANCE: 3 compile attempts x 180 s
  wall-clock under `lean-build-slot.ps1`; no re-widening, refusal booked if
  exhausted. Monty-Hall fractional coverage ([B]) is search only, never a proof
  obligation. Two independent moves ([C]): UNBUNDLE (cost-indexed certificate
  vs uncosted spec; exact-count certificate vs half-threshold + TieCert;
  decision leg vs counting leg) and IMPORT-OR-ABSENCE (import cslib's
  #SAT/#P/PP threshold receipts and tierc_40/42/43/45 bridges; book
  `hAbs`, `PEqNP_imp_PPEqP45`, `CountLevelNegation67`,
  `NonRelativizingSignPreservingUpperBond56`, never inhabited). Closure is a
  formal condition per room ([D]); unclosed universe unasserted.

  BUILD RECEIPT ([A], TIER C47 CERTIFICATION): **EXIT=0** under
  `lean-build-slot.ps1 -Owner tierc-47`, producing `FrontierTierC46.olean`.
  All 23 `#print axioms` lines are strictly `[propext, Classical.choice,
  Quot.sound]` with 0 extra axioms, 0 placeholder constants, 0 unreduced
  errors, 0 child-`lean` PIDs left. The tierc_46 in-file fixes were
  completed by purely mechanical API repairs: `intro α enc f; constructor`
  with Cook-Levin for the forward direction and `mem_SharpP_of_polyTime`
  for the reverse direction in `exactCertShape_imp_sharpPEqFP43` and
  `halfCertShape_imp_sharpPEqFP43` (the `change` target is an iff, not an
  implication); tierc_46's `Classical.choose` / `Classical.choose_spec` fix
  in `tieCert_of_threshold_decider` was retained unchanged. NO placeholder
  constants, NO forbidden
  elaborators, NO unconditional P=NP/P!=NP claim, NO other file edited.
-/
import FrontierTierC45
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.Classes.Oracle.PP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

namespace FrontierTierC46

open FrontierTierC.TierC45
open FrontierTierC.TierC42
open FrontierTierC.TierC43
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

-- Implicit ε, γ in imported frontier-link lambdas appear only in the expected
-- proposition type, not in the lambda body.
set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): in-repo TierC up to
    `FrontierTierC45`, Tier B CLOSED at `3a4d9136`, and cslib-frontier at
    pinned rev `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared as a
    formal condition per room; the universe outside it is unclosed. -/
def ClosureGamma46 : Prop :=
  FrontierTierC.TierC45.ClosureGamma45

/-- WITNESS OF `ClosureGamma46`: no hypothesis, no added assumption. -/
theorem closureGamma46 : ClosureGamma46 :=
  FrontierTierC.TierC45.closureGamma45

/-- BOOKED EXTERNAL CONDITION (never inhabited): `hAbs : ValiantReceiptAbsence36`,
    i.e. `#3SAT ∉ FP`. Named here for booking only; this room neither proves nor
    refutes it. -/
def ValiantReceiptAbsenceBooking46 : Prop :=
  ValiantReceiptAbsence36

/-- BOOKED OPEN LEG (never inhabited): `PEqNP_imp_PPEqP45`, i.e.
    `P = NP ⇒ PP = P`. Named here for booking only; this room neither proves nor
    refutes it. -/
def OpenLegBooking46 : Prop :=
  FrontierTierC.TierC45.PEqNP_imp_PPEqP45

end ClosureDeclaration

section FixedCostIndex

/-- FIXED-IN-ADVANCE COST INDEX ([A]): a time/space bound `t` has degree at most
    `k` when `t n ≤ c * (n + 1) ^ k` for a fixed constant `c`. Unlike
    `Cslib.PolynomiallyBounded`, the exponent `k` is explicit and cannot be
    re-widened after a refusal. -/
def PolyDegBound (k : ℕ) (t : ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ n, t n ≤ c * (n + 1) ^ k

/-- DISCHARGED: `PolynomiallyBounded t` is exactly `∃ k, PolyDegBound k t`
    (`Cslib.polynomiallyBounded_iff_le`). -/
theorem polynomiallyBounded_iff_exists_polyDegBound (t : ℕ → ℕ) :
    Cslib.PolynomiallyBounded t ↔ ∃ k : ℕ, PolyDegBound k t := by
  constructor
  · intro ht
    obtain ⟨c, d, hd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
    exact ⟨d, c, hd⟩
  · rintro ⟨k, c, hk⟩
    exact Cslib.polynomiallyBounded_iff_le.mpr ⟨c, k, hk⟩

/-- DISCHARGED: degree bounds are monotone in the exponent. -/
theorem PolyDegBound.mono {k k' : ℕ} {t : ℕ → ℕ}
    (ht : PolyDegBound k t) (hkk' : k ≤ k') : PolyDegBound k' t := by
  obtain ⟨c, hc⟩ := ht
  refine ⟨c, fun n => (hc n).trans ?_⟩
  exact Nat.mul_le_mul_left c (pow_le_pow_right₀ (by omega : 1 ≤ n + 1) hkk')

/-- FIXED-COST COMPUTABILITY: `f` is computable within degree-≤`k` time and
    space bounds. This is the cost-indexed refinement of
    `ComputableInPolyTime` used by every certificate shape below. -/
def ComputableInPolyDeg (k : ℕ) {α β : Type} (f : α → β)
    (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, PolyDegBound k t ∧ PolyDegBound k s ∧
    ComputableInTimeAndSpaceOfLength f encIn encOut t s

/-- DISCHARGED: degree-≤`k` computability implies polynomial-time computability,
    with no additional hypothesis. -/
theorem computableInPolyDeg_imp_polyTime {k : ℕ} {α β : Type} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : ComputableInPolyDeg k f encIn encOut) :
    ComputableInPolyTime f encIn encOut := by
  rcases h with ⟨t, s, ⟨c₁, ht⟩, ⟨c₂, hs⟩, hts⟩
  exact ⟨t, s, Cslib.polynomiallyBounded_iff_le.mpr ⟨c₁, k, ht⟩,
    Cslib.polynomiallyBounded_iff_le.mpr ⟨c₂, k, hs⟩, hts⟩

/-- DISCHARGED: `ComputableInPolyTime` is exactly `∃ k, ComputableInPolyDeg k`.
    This is the exact bridge between the cost-indexed shapes and our existing
    `ComputableInPolyTime` / `SharpPSubsetFP40` API. -/
theorem computableInPolyTime_iff_exists_polyDeg {α β : Type} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} :
    ComputableInPolyTime f encIn encOut ↔ ∃ k : ℕ, ComputableInPolyDeg k f encIn encOut := by
  constructor
  · intro h
    obtain ⟨t, s, ht, hs, hts⟩ := h.exists_bounds
    obtain ⟨d₁, hd₁⟩ := (polynomiallyBounded_iff_exists_polyDegBound t).1 ht
    obtain ⟨d₂, hd₂⟩ := (polynomiallyBounded_iff_exists_polyDegBound s).1 hs
    refine ⟨d₁ + d₂, t, s, hd₁.mono (Nat.le_add_right _ _),
      hd₂.mono (Nat.le_add_left _ _), hts⟩
  · rintro ⟨k, hk⟩
    exact computableInPolyDeg_imp_polyTime hk

/-- DISCHARGED: fixed-cost computability is monotone in the exponent. -/
theorem ComputableInPolyDeg.mono {k k' : ℕ} {α β : Type} {f : α → β}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : ComputableInPolyDeg k f encIn encOut) (hkk' : k ≤ k') :
    ComputableInPolyDeg k' f encIn encOut := by
  rcases h with ⟨t, s, ht, hs, hts⟩
  exact ⟨t, s, ht.mono hkk', hs.mono hkk', hts⟩

end FixedCostIndex

section ExactCertShape

/-- **EXACT CERTIFICATE SHAPE AT FIXED COST `k`.** The exact `#SAT` count function
    is computable within degree-≤`k` time and space under `encCNF`/`encNat`.
    Declared external condition per room ([D]), NEVER inhabited: `hAbs` says
    `SharpSAT` is not polynomial-time computable at all. -/
def ExactCertShape (k : ℕ) : Prop :=
  ComputableInPolyDeg k SharpSAT encCNF encNat

/-- DISCHARGED: `ExactCertShape k` at any fixed cost `k` gives
    `SharpPSubsetFP40` (`#P = FP` in cslib effect terms), via Cook–Levin's
    parsimonious `#SAT`-completeness (`SharpSAT_sharpPHard`) and
    `mem_SharpP_of_polyTime`. -/
theorem exactCertShape_imp_sharpPEqFP43 {k : ℕ} (h : ExactCertShape k) :
    SharpPEqFP43 := by
  change ∀ {α : Type} (enc : α ↪ List Bool) (f : α → ℕ),
    f ∈ SharpP enc ↔ ComputableInPolyTime f enc encNat
  have hSAT : ComputableInPolyTime SharpSAT encCNF encNat :=
    computableInPolyDeg_imp_polyTime h
  intro α enc f
  constructor
  · intro hf
    obtain ⟨r, hr, hred⟩ := CookLevin.SharpSAT_sharpPHard enc f hf
    have hcomp : ComputableInPolyTime (fun a => SharpSAT (r a)) enc encNat :=
      hSAT.comp hr
    exact hcomp.of_enc_eq (fun a => congrArg encNat (hred a))
  · intro hf
    exact mem_SharpP_of_polyTime hf

/-- DISCHARGED: `SharpPSubsetFP40` gives `ExactCertShape k` for SOME cost `k`
    (the cost index is existential, never paid in advance). -/
theorem sharpPEqFP43_imp_exists_exactCertShape (h : SharpPEqFP43) :
    ∃ k : ℕ, ExactCertShape k :=
  (computableInPolyTime_iff_exists_polyDeg).1
    ((h encCNF SharpSAT).1 CookLevin.SharpSAT_sharpPComplete.1)

/-- **EXACT COST-INDEXED CERTIFICATE EQUIVALENCE.** The uncosted union of
    fixed-cost exact `#SAT` certificates is EXACTLY tierc-40's
    `SharpPSubsetFP40` (`#P = FP` in effect terms). Neither side is inhabited. -/
theorem exactCertShape_iff_sharpPSubsetFP40 :
    (∃ k : ℕ, ExactCertShape k) ↔ SharpPSubsetFP40 := by
  constructor
  · rintro ⟨k, hk⟩
    exact exactCertShape_imp_sharpPEqFP43 hk
  · exact sharpPEqFP43_imp_exists_exactCertShape

/-- DISCHARGED: cost-indexed monotonicity of the exact certificate. -/
theorem exactCertShape_mono {k k' : ℕ} (h : ExactCertShape k) (hkk' : k ≤ k') :
    ExactCertShape k' :=
  h.mono hkk'

/-- DISCHARGED (via tierc-45 Lemma 17.7): an exact certificate at any fixed cost
    gives `PPEqP43`. -/
theorem exactCertShape_imp_PPEqP43 {k : ℕ} (h : ExactCertShape k) : PPEqP43 :=
  (FrontierTierC.TierC45.lemma17_7_pp_eq_p_iff_sharpP_eq_FP45).2
    (exactCertShape_imp_sharpPEqFP43 h)

end ExactCertShape

section HalfCertShape

/-- **TIE CERTIFICATE.** The exact-half / tie component of a certified count
    enclosure: a polynomial `p` bounding `f a ≤ 2 ^ p(|enc a|)`, the exact half
    `half a = 2 ^ (p(|enc a|) - 1)`, a threshold decider for `q ≤ f a`, and an
    explicit tie decider for exact equality `f a = q` (in particular
    `f a = half a`). Additive width `< 1` at the half is thereby certified
    without any probabilistic margin ([A], [B]: the half-width tolerance is
    fixed, never re-widened). -/
structure TieCert {α : Type} (enc : α ↪ List Bool) (f : α → ℕ) where
  lengthPoly : Polynomial ℕ
  length_bound : ∀ a, f a ≤ 2 ^ lengthPoly.eval (enc a).length
  half : α → ℕ
  half_eq : ∀ a, half a = 2 ^ (lengthPoly.eval (enc a).length - 1)
  leDecider : α × ℕ → Bool
  le_poly : ComputableInPolyTime leDecider (encProd enc encNat) encBool
  le_correct : ∀ a q, leDecider (a, q) = true ↔ q ≤ f a
  tieDecider : α × ℕ → Bool
  tie_poly : ComputableInPolyTime tieDecider (encProd enc encNat) encBool
  tie_correct : ∀ a q, tieDecider (a, q) = true ↔ f a = q

/-- DISCHARGED: a polynomial-time threshold decider for `q ≤ f a` and a `#P`
    membership proof of `f` construct a `TieCert`. The tie decider is
    `D(a, q) ∧ ¬ D(a, q + 1)`, i.e. exact equality `f a = q` at the half
    `2 ^ (p(|enc a|) - 1)`. `TieCert` is Type-valued (it carries the polynomial
    `p` and the Boolean deciders as data), so this constructor is a
    `noncomputable def`, not a theorem. -/
noncomputable def tieCert_of_threshold_decider {α : Type} (enc : α ↪ List Bool) {f : α → ℕ}
    (hf : f ∈ SharpP enc) (D : α × ℕ → Bool)
    (hDpoly : ComputableInPolyTime D (encProd enc encNat) encBool)
    (hDmem : ∀ x : α × ℕ, x ∈ {x : α × ℕ | x.2 ≤ f x.1} ↔ D x = true) :
    TieCert enc f := by
  classical
  let p := Classical.choose (SharpP.exists_le_two_pow hf)
  have hp : ∀ a, f a ≤ 2 ^ p.eval (enc a).length :=
    Classical.choose_spec (SharpP.exists_le_two_pow hf)
  let leDec : α × ℕ → Bool := fun x => D (x.1, x.2)
  have hle_poly : ComputableInPolyTime leDec (encProd enc encNat) encBool := by
    simpa only [leDec, Function.comp_def] using
      hDpoly.comp (ComputableInPolyTime.id' :
        ComputableInPolyTime (fun x : α × ℕ => x)
          (encProd enc encNat) (encProd enc encNat))
  have hle : ∀ a q, leDec (a, q) = true ↔ q ≤ f a := by
    intro a q
    exact (hDmem (a, q)).symm
  have ha : ComputableInPolyTime (fun x : α × ℕ => x.1)
      (encProd enc encNat) enc :=
    ComputableInPolyTime.fst enc encNat
  have hq : ComputableInPolyTime (fun x : α × ℕ => x.2)
      (encProd enc encNat) encNat :=
    ComputableInPolyTime.snd enc encNat
  have hq1 : ComputableInPolyTime (fun x : α × ℕ => x.2 + 1)
      (encProd enc encNat) encNat :=
    ComputableInPolyTime.binary_add' hq (ComputableInPolyTime.const 1)
  have hDsucc : ComputableInPolyTime (fun x : α × ℕ => D (x.1, x.2 + 1))
      (encProd enc encNat) encBool :=
    hDpoly.comp (ha.prod hq1)
  have hnot : ComputableInPolyTime (fun b : Bool => !b) encBool encBool :=
    ComputableInPolyTime.of_finite _
  let tieDec : α × ℕ → Bool :=
    fun x => if leDec x then !(D (x.1, x.2 + 1)) else false
  have htie_poly : ComputableInPolyTime tieDec (encProd enc encNat) encBool := by
    dsimp only [tieDec]
    exact hle_poly.ite' (hnot.comp hDsucc) (ComputableInPolyTime.const false)
  have htie : ∀ a q, tieDec (a, q) = true ↔ f a = q := by
    intro a q
    dsimp only [tieDec]
    by_cases h1 : q ≤ f a
    · have h1' : leDec (a, q) = true := (hle a q).2 h1
      by_cases h2 : q + 1 ≤ f a
      · have h2' : D (a, q + 1) = true := (hDmem (a, q + 1)).1 h2
        simp [h1', h2']
        omega
      · have h2' : D (a, q + 1) = false :=
          Bool.eq_false_iff.mpr (fun ht => h2 ((hDmem (a, q + 1)).2 ht))
        simp [h1', h2']
        omega
    · have h1' : leDec (a, q) = false :=
        Bool.eq_false_iff.mpr (fun ht => h1 ((hle a q).1 ht))
      simp [h1']
      omega
  exact ⟨p, hp, fun a => 2 ^ (p.eval (enc a).length - 1),
    fun a => rfl, leDec, hle_poly, hle, tieDec, htie_poly, htie⟩

/-- **HALF-CERTIFICATE SHAPE AT FIXED COST `k`.** A degree-≤`k` Boolean decider
    for the threshold language `{x : α × ℕ | x.2 ≤ f x.1}` at `#SAT`, together
    with an explicit `TieCert` resolving the exact half `2^(n-1)`. Declared
    external condition per room ([D]), NEVER inhabited. -/
def HalfCertShape (k : ℕ) : Prop :=
  ∃ D : CNF ℕ × ℕ → Bool,
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ a q, D (a, q) = true ↔ q ≤ SharpSAT a) ∧
    Nonempty (TieCert encCNF SharpSAT)

/-- DISCHARGED: `HalfCertShape k` at any fixed cost `k` gives
    `SharpPEqFP43`, by feeding its threshold decider into tierc-42's
    `sharpP_mem_FP_of_threshold_mem_P` and globalizing with Cook–Levin's
    `#SAT`-completeness. -/
theorem halfCertShape_imp_sharpPEqFP43 {k : ℕ} (h : HalfCertShape k) :
    SharpPEqFP43 := by
  change ∀ {α : Type} (enc : α ↪ List Bool) (f : α → ℕ),
    f ∈ SharpP enc ↔ ComputableInPolyTime f enc encNat
  obtain ⟨D, hDdeg, hDcorrect, hTie⟩ := h
  have hTh : {x : CNF ℕ × ℕ | x.2 ≤ SharpSAT x.1} ∈
      P (encProd encCNF encNat) :=
    ⟨D, computableInPolyDeg_imp_polyTime hDdeg, fun x => (hDcorrect x.1 x.2).symm⟩
  have hSAT : ComputableInPolyTime SharpSAT encCNF encNat :=
    sharpP_mem_FP_of_threshold_mem_P encCNF CookLevin.SharpSAT_sharpPComplete.1 hTh
  intro α enc f
  constructor
  · intro hf
    obtain ⟨r, hr, hred⟩ := CookLevin.SharpSAT_sharpPHard enc f hf
    exact (hSAT.comp hr).of_enc_eq (fun a => congrArg encNat (hred a))
  · intro hf
    exact mem_SharpP_of_polyTime hf

/-- DISCHARGED (via tierc-45 Lemma 17.7): `HalfCertShape k → PPEqP43`. -/
theorem halfCertShape_imp_PPEqP43 {k : ℕ} (h : HalfCertShape k) : PPEqP43 :=
  (FrontierTierC.TierC45.lemma17_7_pp_eq_p_iff_sharpP_eq_FP45).2
    (halfCertShape_imp_sharpPEqFP43 h)

/-- DISCHARGED: `PPEqP43` gives `HalfCertShape k` for SOME fixed cost `k`.
    The threshold language of `SharpSAT` is in `PP` by `setOf_le_mem_PP`;
    `PP = P` at `encProd encCNF encNat` supplies a polynomial-time decider,
    whose degree is bounded by `computableInPolyTime_iff_exists_polyDeg`, and
    `tieCert_of_threshold_decider` supplies the explicit `TieCert`. -/
theorem pPEqP43_imp_exists_halfCertShape (hQ : PPEqP43) :
    ∃ k : ℕ, HalfCertShape k := by
  classical
  have hThPP : {x : CNF ℕ × ℕ | x.2 ≤ SharpSAT x.1} ∈
      PP (encProd encCNF encNat) :=
    setOf_le_mem_PP CookLevin.SharpSAT_sharpPComplete.1
  have hThP : {x : CNF ℕ × ℕ | x.2 ≤ SharpSAT x.1} ∈
      P (encProd encCNF encNat) := by
    rw [← hQ (encProd encCNF encNat)]
    exact hThPP
  obtain ⟨D, hDpoly, hDmem⟩ := mem_P.mp hThP
  obtain ⟨k, hDdeg⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hDpoly
  refine ⟨k, D, hDdeg, ?_, ?_⟩
  · intro a q
    exact (hDmem (a, q)).symm
  · exact ⟨tieCert_of_threshold_decider encCNF CookLevin.SharpSAT_sharpPComplete.1
      D hDpoly hDmem⟩

/-- **HALF-CERTIFICATE EQUIVALENCE (PP form).** The uncosted union of
    fixed-cost half certificates is EXACTLY `PPEqP43`. Neither side is
    inhabited. -/
theorem halfCertShape_iff_PPEqP43 : (∃ k : ℕ, HalfCertShape k) ↔ PPEqP43 := by
  constructor
  · rintro ⟨k, hk⟩
    exact halfCertShape_imp_PPEqP43 hk
  · exact pPEqP43_imp_exists_halfCertShape

/-- **HALF-CERTIFICATE EQUIVALENCE (#P = FP form, via Lemma 17.7).** -/
theorem halfCertShape_iff_sharpPEqFP43 :
    (∃ k : ℕ, HalfCertShape k) ↔ SharpPEqFP43 :=
  halfCertShape_iff_PPEqP43.trans
    FrontierTierC.TierC45.lemma17_7_pp_eq_p_iff_sharpP_eq_FP45

end HalfCertShape

section UncostedShapeTriviality

/-- UNCOSTED ERASURE OF THE EXACT SHAPE: drop the degree bound `k` and the
    polynomial-time requirement, keeping only "some exact `#SAT` function
    exists". Named ≠ paid, spec ≠ receipt. -/
def UncostedExactCert : Prop :=
  ∃ f : CNF ℕ → ℕ, ∀ a, f a = SharpSAT a

/-- UNCOSTED ERASURE OF THE HALF SHAPE: drop the degree bound `k` and the
    polynomial-time requirement, keeping only arbitrary Boolean threshold and
    tie deciders. -/
def UncostedHalfCert : Prop :=
  ∃ (D tie : CNF ℕ × ℕ → Bool),
    (∀ a q, D (a, q) = true ↔ q ≤ SharpSAT a) ∧
    (∀ a q, tie (a, q) = true ↔ SharpSAT a = q)

/-- **MECHANICAL TRIVIALITY OF THE UNCOSTED SHAPES.** Both erasures are
    unconditionally inhabited by brute-force `decide` functions (exponential
    evaluation is permitted once all cost/uniformity parameters are erased).
    Consequently every mathematical content of `ExactCertShape` /
    `HalfCertShape` lies in the fixed cost index `k` and the polynomial-time
    requirement; neither costed shape is claimed inhabited here. -/
theorem uncosted_shape_trivial : UncostedExactCert ∧ UncostedHalfCert := by
  refine ⟨⟨SharpSAT, fun _ => rfl⟩, ?_⟩
  refine ⟨fun x => decide (x.2 ≤ SharpSAT x.1),
    fun x => decide (SharpSAT x.1 = x.2), ?_, ?_⟩
  · intro a q
    simp only [decide_eq_true_eq]
  · intro a q
    simp only [decide_eq_true_eq]

/-- DISCHARGED: the costed exact shape erases to the trivial uncosted spec. -/
theorem exactCertShape_erases_to_uncosted {k : ℕ} (h : ExactCertShape k) :
    UncostedExactCert :=
  ⟨SharpSAT, fun _ => rfl⟩

/-- DISCHARGED: the costed half shape erases to the trivial uncosted spec. -/
theorem halfCertShape_erases_to_uncosted {k : ℕ} (h : HalfCertShape k) :
    UncostedHalfCert := by
  obtain ⟨D, _, hD, ⟨hTie⟩⟩ := h
  exact ⟨D, hTie.tieDecider, hD, hTie.tie_correct⟩

end UncostedShapeTriviality

section ShapeSubstitution

/-- **SHAPE SUBSTITUTION (exact certificate).** Supplying `hAbs` and an exact
    `#SAT` certificate at ANY fixed cost `k` discharges
    `p_vs_NP_conditional45`'s `hPP` hypothesis (`P = NP ⇒ PP = P` holds
    constantly, since `ExactCertShape k → PPEqP43`) and yields
    `P encCNF ≠ NP encCNF` by the already-checked proof term, with NO new
    assumption. Neither `hAbs` nor `ExactCertShape k` is inhabited here: this is a
    conditional theorem only. -/
theorem shape_substitution_exact (hAbs : ValiantReceiptAbsence36) {k : ℕ}
    (hExact : ExactCertShape k) : P encCNF ≠ NP encCNF :=
  FrontierTierC.TierC45.p_vs_NP_conditional45 hAbs
    (fun _ => exactCertShape_imp_PPEqP43 hExact)

/-- **SHAPE SUBSTITUTION (half certificate).** Supplying `hAbs` and a
    half/threshold certificate with explicit `TieCert` at ANY fixed cost `k`
    likewise discharges `hPP` and yields `P encCNF ≠ NP encCNF` by
    `p_vs_NP_conditional45`. Conditional only; no hypothesis inhabited. -/
theorem shape_substitution_half (hAbs : ValiantReceiptAbsence36) {k : ℕ}
    (hHalf : HalfCertShape k) : P encCNF ≠ NP encCNF :=
  FrontierTierC.TierC45.p_vs_NP_conditional45 hAbs
    (fun _ => halfCertShape_imp_PPEqP43 hHalf)

/-- **SHAPE SUBSTITUTION (full reduced hypothesis set).** Supplying `hAbs`,
    the reduced open leg `hPP`, and both cost-indexed certificate shapes at
    fixed costs `kE`, `kH` discharges every hypothesis of
    `p_vs_NP_conditional45`, yielding `P encCNF ≠ NP encCNF` by the
    already-checked proof term. In fact `hE` or `hH` alone already discharges
    `hPP` (above); `hPP` is included only to exhibit the exact substitution
    into `p_vs_NP_conditional45 hAbs hPP`. No hypothesis is inhabited here. -/
theorem shape_substitution (hAbs : ValiantReceiptAbsence36)
    (hPP : PEqNP40 → PPEqP43) {kE kH : ℕ}
    (_hExact : ExactCertShape kE) (_hHalf : HalfCertShape kH) :
    P encCNF ≠ NP encCNF :=
  FrontierTierC.TierC45.p_vs_NP_conditional45 hAbs hPP

end ShapeSubstitution

section ExternalImportShapes

/-- **EXTERNAL IMPORT SHAPE (room 67, NEVER INHABITED).** `CountLevelNegation67`
    typed in our cslib/TierC effect terms: from the CODE of a polynomial-time
    `SAT` decider `hD : SAT ∈ P encCNF`, a uniform, code-level, non-relativizing,
    sign-preserving construction shifting `#SAT(C)` by exactly `+1` (or
    extracting `#SAT` at additive precision `< 1`) in fixed polynomial degree
    `k`, without `2^n` truth-table tabulation. Declared external condition per
    room ([D]); no atom in `closure(Γ46)` inhabits it, and none is claimed. -/
def CountLevelNegation67 (hD : SAT ∈ P encCNF) : Prop :=
  ∃ (shift : CNF ℕ → CNF ℕ) (k : ℕ),
    ComputableInPolyDeg k shift encCNF encCNF ∧
    (∀ C, SharpSAT (shift C) = SharpSAT C + 1)

/-- **EXTERNAL IMPORT SHAPE (room 56, NEVER INHABITED).**
    `NonRelativizingSignPreservingUpperBond56` typed in our cslib/TierC effect
    terms: from the CODE of a polynomial-time `SAT` decider
    `hD : SAT ∈ P encCNF`, a uniform, non-relativizing, sign-preserving upper
    bound producing at fixed polynomial degree `k` a decider for the exact
    strict-majority threshold `2 ^ p(|encCNF C|) < 2 * SharpSAT C` at the exact
    half `2 ^ (p(|encCNF C|) - 1)`, i.e. additive half-width `< 1` with the tie
    booked by `TieCert`. Declared external condition per room ([D]); no atom in
    `closure(Γ46)` inhabits it, and none is claimed. -/
def NonRelativizingSignPreservingUpperBond56 (hD : SAT ∈ P encCNF) : Prop :=
  ∃ (p : Polynomial ℕ) (Φ : CNF ℕ → Bool) (k : ℕ),
    ComputableInPolyDeg k Φ encCNF encBool ∧
    (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧
    (∀ C, Φ C = true ↔ 2 ^ p.eval (encCNF C).length < 2 * SharpSAT C)

#check CountLevelNegation67
#check NonRelativizingSignPreservingUpperBond56

end ExternalImportShapes

section Calibration

#print axioms closureGamma46
#print axioms polynomiallyBounded_iff_exists_polyDegBound
#print axioms PolyDegBound.mono
#print axioms computableInPolyDeg_imp_polyTime
#print axioms computableInPolyTime_iff_exists_polyDeg
#print axioms ComputableInPolyDeg.mono
#print axioms exactCertShape_imp_sharpPEqFP43
#print axioms sharpPEqFP43_imp_exists_exactCertShape
#print axioms exactCertShape_iff_sharpPSubsetFP40
#print axioms exactCertShape_mono
#print axioms exactCertShape_imp_PPEqP43
#print axioms tieCert_of_threshold_decider
#print axioms halfCertShape_imp_sharpPEqFP43
#print axioms halfCertShape_imp_PPEqP43
#print axioms pPEqP43_imp_exists_halfCertShape
#print axioms halfCertShape_iff_PPEqP43
#print axioms halfCertShape_iff_sharpPEqFP43
#print axioms uncosted_shape_trivial
#print axioms exactCertShape_erases_to_uncosted
#print axioms halfCertShape_erases_to_uncosted
#print axioms shape_substitution_exact
#print axioms shape_substitution_half
#print axioms shape_substitution

end Calibration

end FrontierTierC46
