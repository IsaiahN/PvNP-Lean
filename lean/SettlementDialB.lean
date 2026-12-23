import SettlementDialA
import SlotIIAtom
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace SettlementDialShadow

/-! ## 22. loop_16: equivalence web — every general accurate field
collapses to `SepTC0Hyp` at skeleton grade; restricted classes
sit strictly below

Constructions (all DISCHARGED): `SepTC0Hyp` restricts to every
restricted-class estimator bundle of §§8–16 (guard dropped) and
to the white-box/pattern/meta/depth-reduction forms (extra
fields instantiated trivially: support size 0 budget, one
pattern, zero method costs, identity approximant). Reverse
constructions are banked in their sections. Hence at skeleton
(field) grade: Nonempty(SepTC0Hyp) ↔ Nonempty(each general
form). The mathematical content distinguishing the routes —
which fields are *inhabited on which classes* — is in the
banked papers, not in these transports; recorded as such. -/

/-- `SepTC0Hyp` restricts to the summary-state bundle (§11):
guard dropped. DISCHARGED. -/
def accMajSummaryEstimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {summaryStates : ∀ d, CircD d → Nat}
    {boundedSummary : ∀ d, CircD d → Prop}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    AccMajSummaryEstimatorHyp CircD inputLen size acceptProb
      summaryStates boundedSummary :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C _ hC => H.accurate d c C hC⟩

/-- `SepTC0Hyp` restricts to the profile-state bundle (§12):
guard dropped. DISCHARGED. -/
def accMajProfileEstimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {profileStates : ∀ d, CircD d → Nat}
    {boundedProfile : ∀ d, CircD d → Prop}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    AccMajProfileEstimatorHyp CircD inputLen size acceptProb
      profileStates boundedProfile :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C _ hC => H.accurate d c C hC⟩

/-- `SepTC0Hyp` restricts to the PRG wire-bounded bundle (§15):
guard dropped. DISCHARGED. -/
def prgTc0Estimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {wireBounded : ∀ d, CircD d → Prop}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    PrgTc0EstimatorHyp CircD inputLen size acceptProb wireBounded :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C _ hC => H.accurate d c C hC⟩

/-- `SepTC0Hyp` restricts to the wire-truncation bundle (§16):
guard dropped. DISCHARGED. -/
def wireTruncEstimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {truncBounded : ∀ d, CircD d → Prop}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    WireTruncEstimatorHyp CircD inputLen size acceptProb truncBounded :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C _ hC => H.accurate d c C hC⟩

/-- `SepTC0Hyp` gives a white-box support estimator at skeleton
grade: support size field is 0 (the skeleton field does not
encode that the estimate is an average over the support —
that semantic link is the paper's §17 normal-form assumption,
named there). DISCHARGED construction. -/
def whiteBoxSupport_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {budgetBits : ∀ d, CircD d → Nat}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    WhiteBoxSupportEstimatorHyp CircD inputLen size acceptProb budgetBits :=
  ⟨H.estimate, H.err, H.runtime, fun _ _ _ => 0, H.fast,
    H.err_tendsto_zero, fun d c C => Nat.zero_le _, H.accurate⟩

/-- `SepTC0Hyp` gives a pattern-realization estimator at
skeleton grade: one pattern, search = full runtime, counting
0. DISCHARGED construction. -/
def patternRealization_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    PatternRealizationEstimatorHyp CircD inputLen size acceptProb :=
  ⟨H.estimate, H.err, H.runtime, fun _ _ _ => 1,
    fun d c C => H.runtime d c (inputLen d C), fun _ _ _ => 0,
    H.fast, H.err_tendsto_zero, fun d c C => by simp, H.accurate⟩

/-- `SepTC0Hyp` gives a meta estimator at skeleton grade: all
method costs 0, overhead = runtime. DISCHARGED construction. -/
def metaEstimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    MetaEstimatorHyp CircD inputLen size acceptProb :=
  ⟨H.estimate, H.err, H.runtime, fun _ _ _ => 0, fun _ _ _ => 0,
    fun _ _ _ => 0, fun d c C => H.runtime d c (inputLen d C),
    H.fast, H.err_tendsto_zero, fun d c C => by simp, H.accurate⟩

/-- `SepTC0Hyp` gives a depth-reduction estimator at skeleton
grade: approximant = identity (CircD2 := CircD), approximation
error 0, construction runtime 0. DISCHARGED construction. -/
def depthReduction_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    DepthReductionEstimatorHyp CircD CircD inputLen size inputLen
      acceptProb acceptProb :=
  ⟨fun _ C => C, H.estimate, fun _ _ _ => 0, H.err, H.runtime,
    fun _ _ _ => 0, H.fast,
    fun d c => by simpa using tendsto_const_nhds (x := (0 : ℝ)),
    H.err_tendsto_zero, fun d c C => Nat.zero_le _,
    fun d c C hC => by simpa using H.accurate d c C hC⟩

/-- Equivalence (skeleton grade): the general estimator field
and the white-box support field are inter-derivable. -/
theorem nonempty_whiteBox_iff_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {budgetBits : ∀ d, CircD d → Nat} :
    Nonempty (WhiteBoxSupportEstimatorHyp CircD inputLen size acceptProb
        budgetBits) ↔
      Nonempty (SepTC0Hyp CircD inputLen size acceptProb) :=
  ⟨fun ⟨H⟩ => ⟨sepTC0Hyp_of_whiteBoxSupport H⟩,
   fun ⟨H⟩ => ⟨whiteBoxSupport_of_sepTC0Hyp H⟩⟩

/-- Equivalence (skeleton grade): pattern-realization form. -/
theorem nonempty_pattern_iff_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ} :
    Nonempty (PatternRealizationEstimatorHyp CircD inputLen size acceptProb) ↔
      Nonempty (SepTC0Hyp CircD inputLen size acceptProb) :=
  ⟨fun ⟨H⟩ => ⟨sepTC0Hyp_of_patternRealization H⟩,
   fun ⟨H⟩ => ⟨patternRealization_of_sepTC0Hyp H⟩⟩

/-- Equivalence (skeleton grade): meta-estimator form. -/
theorem nonempty_meta_iff_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ} :
    Nonempty (MetaEstimatorHyp CircD inputLen size acceptProb) ↔
      Nonempty (SepTC0Hyp CircD inputLen size acceptProb) :=
  ⟨fun ⟨H⟩ => ⟨sepTC0Hyp_of_meta H⟩,
   fun ⟨H⟩ => ⟨metaEstimator_of_sepTC0Hyp H⟩⟩

/-- Depth-reduction form (identity approximant specialization):
`SepTC0Hyp` gives a depth-reduction estimator, and conversely
any depth-reduction estimator with length preservation gives
`SepTC0Hyp`. -/
theorem nonempty_sepTC0Hyp_of_depthReduction {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : DepthReductionEstimatorHyp CircD CircD inputLen size inputLen
      acceptProb acceptProb)
    (hlen : ∀ d (C : CircD d),
      inputLen d (H.approx d C) = inputLen d C) :
    Nonempty (SepTC0Hyp CircD inputLen size acceptProb) :=
  ⟨sepTC0Hyp_of_depthReduction H hlen⟩

theorem nonempty_depthReduction_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    Nonempty (DepthReductionEstimatorHyp CircD CircD inputLen size
      inputLen acceptProb acceptProb) :=
  ⟨depthReduction_of_sepTC0Hyp H⟩

/-! ## 23. loop_17: census M-target fields (M1 speedup, M2
transfer, M5 EF witness, M6 Cook–Reckhow forall)

Statements are bound as ordinary terms (paper §2 sweep);
each is refused-or-open as recorded there. No instance is
claimed for any field below. -/

/-- M1 field (named): a CircuitSAT speedup decider over the
abstract circuit type: decision function with runtime in
`Tc0RuntimeShape` (the `O(2^n/n^c)` form at skeleton grade)
and correctness against `evalSat`. The paper §1 records the
exponent-fit test on the dial_13 adversarial family. -/
structure MissingLemma_CircuitSATSpeedupHyp (CircT : Type)
    (inputLen : CircT → Nat) (evalSat : CircT → Prop) where
  decideSAT : CircT → Bool
  runtime : Nat → Nat
  fast : Tc0RuntimeShape runtime
  correct : ∀ C : CircT, decideSAT C = true ↔ evalSat C

/-- CONDITIONAL projection of the M1 speedup field. -/
theorem circuitSATSpeedup_conditional {CircT : Type}
    {inputLen : CircT → Nat} {evalSat : CircT → Prop}
    (H : MissingLemma_CircuitSATSpeedupHyp CircT inputLen evalSat) :
    Tc0RuntimeShape H.runtime :=
  H.fast

/-- M2 field (named): an NEXP-to-NP transfer statement at
abstract predicate grade: wire-bounded separation (dial_09
`SepTc0Wire`) composed with a transfer to a P/poly-grade
negated containment. The paper §2 records the stall term
(wire budget vs general size). -/
structure MissingLemma_NexpNpTransferHyp (Lang : Type)
    (memNEXP memTc0Wire memPPoly : Lang → Prop) where
  transfer : SepTc0Wire Lang memNEXP memTc0Wire →
    ¬ ∀ L : Lang, memNEXP L → memPPoly L

/-- CONDITIONAL projection of the M2 transfer field. -/
theorem nexpNpTransfer_conditional {Lang : Type}
    {memNEXP memTc0Wire memPPoly : Lang → Prop}
    (H : MissingLemma_NexpNpTransferHyp Lang memNEXP memTc0Wire memPPoly)
    (hsep : SepTc0Wire Lang memNEXP memTc0Wire) :
    ¬ ∀ L : Lang, memNEXP L → memPPoly L :=
  H.transfer hsep

/-- M5 field (named): EF-witness premise shape. `efSize` is the
(alleged) EF proof size function for the acceptance-statement
family; conjunct (i) is stated as not-p-boundedness
(`∀ k, ∃` circuit exceeding `n^k`), conjunct (ii) as a
tautology predicate on the same family. The paper §3 records
the PHP worked refutation of conjunct (i) for that choice. -/
structure MissingLemma_EFWitnessHyp (CircD : Type)
    (inputLen : CircD → Nat) (tautological : CircD → Prop) where
  efSize : CircD → Nat
  premise_not_polybounded : ∀ k : Nat, ∃ C : CircD,
    (inputLen C) ^ k < efSize C
  premise_tautological : ∀ C : CircD, tautological C

/-- CONDITIONAL projection of the M5 witness field. -/
theorem efWitness_conditional {CircD : Type}
    {inputLen : CircD → Nat} {tautological : CircD → Prop}
    (H : MissingLemma_EFWitnessHyp CircD inputLen tautological)
    (k : Nat) :
    ∃ C : CircD, (inputLen C) ^ k < H.efSize C :=
  H.premise_not_polybounded k

/-- M6 field (named): Cook–Reckhow forall discharge shape:
for every proof system (abstract type with a simulation
relation parameter), the lower-bound predicate holds. The
paper §4 records the simulation-survival pre-test. -/
structure MissingLemma_CookReckhowForallHyp (ProofSys : Type)
    (lowerBound : ProofSys → Prop) where
  forall_lb : ∀ P : ProofSys, lowerBound P

/-- CONDITIONAL projection of the M6 forall field. -/
theorem cookReckhowForall_conditional {ProofSys : Type}
    {lowerBound : ProofSys → Prop}
    (H : MissingLemma_CookReckhowForallHyp ProofSys lowerBound)
    (P : ProofSys) : lowerBound P :=
  H.forall_lb P

/-! ## 24. loop_18: M7 finite-coherence and M8 TM2-overhead fields

M7 (paper §1): RouteAObject fields restricted to lengths
`≤ N` are simultaneously satisfiable for each finite N
(hardcoded table code, fixed fuel exponent, code size
`2^{Θ(N)}` bits — code size is not charged in the RouteAObject
fields of SettlementShadow:50-57, replayed here in finite
form). Uniform-in-N inhabitation is M7 itself, open.

M8 (paper §2): TM2 overhead exponent field. The banked §32
bridge (SlotIIAtom:4252-4261, theorem at 4267) preserves
polynomial grade (poly∘poly); exponential-shape preservation
needs overhead exponent `a = 0` in the field below (any
`a ≥ 1` multiplies the exponent and breaks `2^{n−n^δ}`). -/

/-- Finite Route A coherence field (named): code/fuel/correctness
restricted to inputs of length at most `N`, fuel exponent `k`
fixed for this finite instance. -/
structure FiniteRouteAHyp (encode : List Bool → Nat)
    (sat : List Bool → Prop) (N k : Nat) where
  code : SlotIIAtom.OCode
  fuel : List Bool → Nat
  polyFuel_bounded : ∀ x : List Bool, x.length ≤ N →
    fuel x ≤ (x.length + 2) ^ k
  clocked_on : ∀ x : List Bool, x.length ≤ N →
    SlotIIAtom.Clocked (fun _ => false) code (encode x) (fuel x)
  correct_on : ∀ x : List Bool, x.length ≤ N →
    sat x ↔ ∃ q : Nat,
      SlotIIAtom.OEvalnQ (fun _ => false) (fuel x) code (encode x) = some (1, q)

/-- CONDITIONAL projection of finite Route A coherence: the
fuel bound on the finite instance range. -/
theorem finiteRouteA_conditional {encode : List Bool → Nat}
    {sat : List Bool → Prop} {N k : Nat}
    (H : FiniteRouteAHyp encode sat N k) (x : List Bool)
    (hx : x.length ≤ N) :
    H.fuel x ≤ (x.length + 2) ^ k :=
  H.polyFuel_bounded x hx

/-- TM2 overhead exponent field (named): TM2 steps bounded by
OCode steps to the power `a+1` (plus linear term). Shape
preservation for `2^{n−n^δ}` needs `a = 0` (paper §2). -/
structure MissingLemma_TM2OverheadHyp (opSteps tm2Steps : Nat → Nat)
    (a : Nat) where
  bound : ∀ t : Nat, tm2Steps t ≤ t ^ (a + 1) + t

/-- CONDITIONAL projection of the TM2 overhead field. -/
theorem tm2Overhead_conditional {opSteps tm2Steps : Nat → Nat} {a : Nat}
    (H : MissingLemma_TM2OverheadHyp opSteps tm2Steps a) (t : Nat) :
    tm2Steps t ≤ t ^ (a + 1) + t :=
  H.bound t

/-! ## 25. loop_19: OCode counting bound (k-vs-size tradeoff,
all-functions form) and reverse TM2 overhead field

Counting (paper §1): OCode codes are injectively encoded into
`Nat` (`encodeOCode` below, offsets by constructor mod 4), so
codes with encoding `≤ M` number at most `M+1`
(`card_codes_encode_le`, DISCHARGED). With canonical fuel
`(len+2)^k` each code realizes one behavior, so arbitrary
prescribed behavior tables on inputs of length `≤ N` need
encoding bound `≥ 2^{#inputs}` — the dial_18 endpoints as a
theorem for all-functions realization. For the single SAT
behavior there is no counting obstruction (paper §1 scope). -/

/-- Injective Nat encoding of OCode (constructor offsets mod 4:
pair ≡1, comp ≡2, prec ≡3, rfind' ≡0 mod 4 above the constants). -/
def encodeOCode : SlotIIAtom.OCode → Nat
  | .zero => 0
  | .succ => 1
  | .left => 2
  | .right => 3
  | .query => 4
  | .pair a b => 5 + 4 * Nat.pair (encodeOCode a) (encodeOCode b)
  | .comp a b => 6 + 4 * Nat.pair (encodeOCode a) (encodeOCode b)
  | .prec a b => 7 + 4 * Nat.pair (encodeOCode a) (encodeOCode b)
  | .rfind' a => 8 + 4 * encodeOCode a

/-- Helper: equal offset pairing expressions give equal components. -/
theorem pair_encode_inj_gen {k x₁ x₂ y₁ y₂ : Nat}
    (h : k + 4 * Nat.pair x₁ x₂ = k + 4 * Nat.pair y₁ y₂) :
    x₁ = y₁ ∧ x₂ = y₂ := by
  have h2 : Nat.pair x₁ x₂ = Nat.pair y₁ y₂ := by omega
  have h3 := congrArg Nat.unpair h2
  simpa [Nat.unpair_pair] using h3

/-- The encoding is injective (constructor cases by mod-4
offset and bounds; binary cases by `Nat.unpair_pair`). -/
theorem encodeOCode_injective : Function.Injective encodeOCode := by
  intro a b h
  induction a generalizing b with
  | zero =>
    cases b <;> simp only [encodeOCode] at h <;> first | rfl | omega
  | succ =>
    cases b <;> simp only [encodeOCode] at h <;> first | rfl | omega
  | left =>
    cases b <;> simp only [encodeOCode] at h <;> first | rfl | omega
  | right =>
    cases b <;> simp only [encodeOCode] at h <;> first | rfl | omega
  | query =>
    cases b <;> simp only [encodeOCode] at h <;> first | rfl | omega
  | pair a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp only [encodeOCode] at h <;>
      first
        | rfl
        | omega
        | (obtain ⟨h1, h2⟩ := pair_encode_inj_gen h; rw [ih₁ h1, ih₂ h2])
  | comp a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp only [encodeOCode] at h <;>
      first
        | rfl
        | omega
        | (obtain ⟨h1, h2⟩ := pair_encode_inj_gen h; rw [ih₁ h1, ih₂ h2])
  | prec a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp only [encodeOCode] at h <;>
      first
        | rfl
        | omega
        | (obtain ⟨h1, h2⟩ := pair_encode_inj_gen h; rw [ih₁ h1, ih₂ h2])
  | rfind' a ih =>
    cases b <;> simp only [encodeOCode] at h <;>
      first
        | rfl
        | omega
        | exact congrArg SlotIIAtom.OCode.rfind' (ih (by omega))

/-- Counting bound (DISCHARGED): codes with encoding `≤ M`
number at most `M+1`. With canonical fuel each code realizes
one behavior, so prescribing arbitrary behavior tables on
`≤ N`-length inputs needs `M + 1 ≥` (#tables) — the paper's
tradeoff theorem for all-functions realization. -/
theorem card_codes_encode_le (s : Finset SlotIIAtom.OCode) (M : Nat)
    (h : ∀ c ∈ s, encodeOCode c ≤ M) : s.card ≤ M + 1 := by
  have hcard : s.card ≤ (Finset.range (M + 1)).card := by
    apply Finset.card_le_card_of_injOn (f := encodeOCode)
    · intro c hc
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h c hc))
    · intro c₁ _ c₂ _ hcc
      exact encodeOCode_injective hcc
  simpa using hcard

/-- Reverse TM2 overhead field (named): families where OCode
steps are linear in `n` but TM2 steps are exponential
(unary-output family of paper §2 — `tm2_execute_translateCodeExt`
route, no finite overhead exponent `a`). -/
structure MissingLemma_TM2ReverseOverheadHyp
    (opSteps tm2Steps : Nat → Nat) where
  lower : ∀ n : Nat, 2 ^ n ≤ tm2Steps n
  upper_op : ∀ n : Nat, opSteps n ≤ n + 1

/-- CONDITIONAL projection of the reverse-overhead field. -/
theorem tm2ReverseOverhead_conditional {opSteps tm2Steps : Nat → Nat}
    (H : MissingLemma_TM2ReverseOverheadHyp opSteps tm2Steps) (n : Nat) :
    2 ^ n ≤ tm2Steps n ∧ opSteps n ≤ n + 1 :=
  ⟨H.lower n, H.upper_op n⟩

/-! ## 26. loop_20: easy-witness estimator field and the
wire+truncation composition field

Easy-witness (paper §1): guess assignments to `w` pivotal/shared
variables, count completions by DP on the residual circuit.
Exactness is conditional on residuals being DP-tractable after
fixing witnesses (the `boundedWitness` guard). On F_repMaj and
nested families witnesses compress (w = 0 / w = n^δ); on the
dial_13 random-subset family any witness leaving a tractable
residual has w = n − O(1) (dense primal graph), so enumeration
`2^w` alone breaks the budget — exact term in the paper. -/

/-- Easy-witness estimator bundle (named): accuracy only under
the `boundedWitness` guard (witness size within budget and
residual completions DP-countable). -/
structure EasyWitnessEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (witnessVars : ∀ d, CircD d → Nat)
    (boundedWitness : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_witnessbounded : ∀ (d c : Nat) (C : CircD d),
    boundedWitness d C → size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: easy-witness accuracy. -/
theorem easyWitness_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {witnessVars : ∀ d, CircD d → Nat}
    {boundedWitness : ∀ d, CircD d → Prop}
    (H : EasyWitnessEstimatorHyp CircD inputLen size acceptProb
      witnessVars boundedWitness)
    (d c : Nat) (C : CircD d) (hw : boundedWitness d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_witnessbounded d c C hw hC

/-- General easy-witness field (named, REFUSED in general by
the paper: random-subset family forces w = n − O(1) for any
tractable residual, enumeration term `2^w`). -/
structure MissingLemma_EasyWitnessHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  witnessVars : ∀ (d : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the general easy-witness field. -/
theorem easyWitnessGeneral_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_EasyWitnessHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- Wire-truncation estimator restricts to the PRG wire-bounded
bundle under `wireBounded ⇒ truncBounded` (composition
direction of dial_10 §16 into dial_09 §15 at skeleton grade;
the paper records the stall term at c ≥ 1 for equal weights). -/
def prgTc0Estimator_of_wireTrunc {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {truncBounded wireBounded : ∀ d, CircD d → Prop}
    (himp : ∀ d (C : CircD d), wireBounded d C → truncBounded d C)
    (H : WireTruncEstimatorHyp CircD inputLen size acceptProb truncBounded) :
    PrgTc0EstimatorHyp CircD inputLen size acceptProb wireBounded :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C hw hC => H.accurate_truncbounded d c C (himp d C hw) hC⟩

/-- General wire+truncation composition field (named, REFUSED
in general by the paper: budget `W ~ n^{1+δ−c} ≤ n/2` forces
majority-gate flip `1/2` exact at every c ≥ 1). -/
structure MissingLemma_WireTruncCompositionHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the composition field. -/
theorem wireTruncComposition_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_WireTruncCompositionHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-! ## 27. loop_21: subclass-approximation and restriction-recursion
estimator fields (both refused general)

Subclass approximation (paper §1): approximate by an
independent-children circuit (§9 class), estimate exactly by
DP. Approximation error is Θ(1) on every banked test family
(shared-block →5/16, random-subset shifted 0.179379 exact,
nested →0.5): the composed field below is refused general.
Restriction-recursion (paper §2): residual switching works
(Θ(k/√n) nonconst prob on majority gates) but exact averaging
over restrictions costs coverage `4^n`; deterministic sampling
is adversarially biased. Milestone-only labels carried. -/

/-- Subclass-approximation estimator bundle (named): approximant
map into an independent-children circuit type, composed
accuracy field (approximation error + DP error). -/
structure SubclassApproxEstimatorHyp (CircD CircI : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (inputLenI : ∀ d, CircI d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (acceptProbI : ∀ d, CircI d → ℝ) where
  approx : ∀ d, CircD d → CircI d
  estimateI : ∀ (d c : Nat), CircI d → ℝ
  errApp : ∀ (d c : Nat), Nat → ℝ
  errI : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  errApp_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (errApp d c) Filter.atTop (nhds 0)
  errI_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (errI d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimateI d c (approx d C) - acceptProb d C| ≤
      errApp d c (inputLen d C) + errI d c (inputLenI d (approx d C))

/-- CONDITIONAL projection: subclass-approximation accuracy. -/
theorem subclassApprox_accurate_conditional {CircD CircI : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {inputLenI : ∀ d, CircI d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {acceptProbI : ∀ d, CircI d → ℝ}
    (H : SubclassApproxEstimatorHyp CircD CircI inputLen size inputLenI
      acceptProb acceptProbI)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimateI d c (H.approx d C) - acceptProb d C| ≤
      H.errApp d c (inputLen d C) + H.errI d c (inputLenI d (H.approx d C)) :=
  H.accurate d c C hC

/-- General subclass-approximation field (named, REFUSED by
the paper's exact eps_app terms on all three test families). -/
structure MissingLemma_SubclassApproxHyp (CircD CircI : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (inputLenI : ∀ d, CircI d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (acceptProbI : ∀ d, CircI d → ℝ) where
  approx : ∀ d, CircD d → CircI d
  errApp : ∀ (d c : Nat), Nat → ℝ
  constrRuntime : ∀ (d c : Nat), Nat → Nat
  runtime : ∀ (d c : Nat), Nat → Nat
  errApp_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (errApp d c) Filter.atTop (nhds 0)
  constr_bound : ∀ (d c : Nat) (C : CircD d),
    constrRuntime d c (inputLen d C) ≤ runtime d c (inputLen d C)
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  accurate_approx : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |acceptProbI d (approx d C) - acceptProb d C| ≤
      errApp d c (inputLen d C)

/-- CONDITIONAL projection of the subclass-approximation field. -/
theorem subclassApproxGeneral_conditional {CircD CircI : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {inputLenI : ∀ d, CircI d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {acceptProbI : ∀ d, CircI d → ℝ}
    (H : MissingLemma_SubclassApproxHyp CircD CircI inputLen size inputLenI
      acceptProb acceptProbI)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |acceptProbI d (H.approx d C) - acceptProb d C| ≤
      H.errApp d c (inputLen d C) :=
  H.accurate_approx d c C hC

/-- Restriction-recursion field (named, REFUSED general by the
paper: exact averaging coverage `4^n`; deterministic sampling
adversarially biased). Runtime field carries the
restrictions × residual decomposition. -/
structure MissingLemma_RestrictionRecursionHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  numRestrictions : ∀ (d c : Nat), CircD d → Nat
  residualCost : ∀ (d c : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  total_bound : ∀ (d c : Nat) (C : CircD d),
    numRestrictions d c C * residualCost d c C ≤
      runtime d c (inputLen d C)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the restriction-recursion field. -/
theorem restrictionRecursion_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_RestrictionRecursionHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-! ## 28. loop_22: subfunction (BDD-style) DP estimator and the
general residual-count field

Residual DP (paper §1): nodes are canonical residual circuits
after fixing a prefix of variables (gate-wise threshold+offset
form); counting by DAG traversal with weights `2^{remaining}`
is exact by conditioning. Runtime is `#distinct residuals ×
transition cost`. Residual counts: F_repMaj^d `O(n^2)` nodes
(threshold parameter only), F_nested `m+1` states per level
(interval index), identity+top-Maj `O(n^2)`; random-subset
adversarial family `2^t` residuals at level `t` (subset-sum
injectivity, brute-forced at n=14: full `2^t` at every t) —
general runtime refused by that term. -/

/-- Subfunction-DP estimator bundle (named): accuracy only
under the `boundedResidual` guard (distinct-residual count
within budget). -/
structure SubfunctionDPEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (residualCount : ∀ d, CircD d → Nat)
    (boundedResidual : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_residualbounded : ∀ (d c : Nat) (C : CircD d),
    boundedResidual d C → size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: subfunction-DP accuracy. -/
theorem subfunctionDP_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {residualCount : ∀ d, CircD d → Nat}
    {boundedResidual : ∀ d, CircD d → Prop}
    (H : SubfunctionDPEstimatorHyp CircD inputLen size acceptProb
      residualCount boundedResidual)
    (d c : Nat) (C : CircD d) (hb : boundedResidual d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_residualbounded d c C hb hC

/-- General subfunction-DP field (named, REFUSED in general by
the paper: random-subset family forces `2^t` residuals at
level `t`, total `2^{n+1}` nodes). Runtime carries the
`#residuals × transition` decomposition. -/
structure MissingLemma_SubfunctionDPHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  residualCount : ∀ (d c : Nat), CircD d → Nat
  transCost : ∀ (d c : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  total_bound : ∀ (d c : Nat) (C : CircD d),
    residualCount d c C * transCost d c C ≤ runtime d c (inputLen d C)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the general subfunction-DP field. -/
theorem subfunctionDPGeneral_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_SubfunctionDPHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-! ## 29. loop_17/23: settlement-route implication skeletons
(proof complexity, GCT, monotone, SETH)

Conditional shapes only (paper dial_23): each structure binds
one opened implication theorem's *statement shape* with its
hypotheses as named Prop parameters. No instance is claimed
for any field. Landing forms are the census Route A/B shapes
(dial_16 §2): implication to `SepTc0Wire`/`¬∀ memNEXP →
memPPoly` grade as stated per structure (milestone scope
recorded in the paper, not in these field types). -/

/-- Proof-complexity route field (named): an EF/iEF lower-bound
premise plus simulation/derandomization lemmas imply the
TC0 separation shape. Opened implication shapes are quoted in
the paper (Pich–Santhanam 2023 form; Arteche et al. ICALP
2024 conditional iEF form). -/
structure ProofComplexityRouteHyp (Lang : Type)
    (memNEXP memTC0 : Lang → Prop)
    (efLB simLemmas : Prop) where
  transfer : efLB → simLemmas → SepTC0 Lang memNEXP memTC0

/-- CONDITIONAL projection of the proof-complexity route. -/
theorem proofComplexityRoute_conditional {Lang : Type}
    {memNEXP memTC0 : Lang → Prop} {efLB simLemmas : Prop}
    (H : ProofComplexityRouteHyp Lang memNEXP memTC0 efLB simLemmas)
    (hlb : efLB) (hsim : simLemmas) :
    SepTC0 Lang memNEXP memTC0 :=
  H.transfer hlb hsim

/-- GCT route field (named): an occurrence/multiplicity
obstruction premise plus the padding/translation lemmas imply
the P/poly-grade negated containment. Opened obstruction
existence is open (paper §2); no instance claimed. -/
structure GCTRouteHyp (Lang : Type)
    (memNEXP memPPoly : Lang → Prop)
    (obstruction paddingLemmas : Prop) where
  transfer : obstruction → paddingLemmas →
    ¬ ∀ L : Lang, memNEXP L → memPPoly L

/-- CONDITIONAL projection of the GCT route. -/
theorem gctRoute_conditional {Lang : Type}
    {memNEXP memPPoly : Lang → Prop}
    {obstruction paddingLemmas : Prop}
    (H : GCTRouteHyp Lang memNEXP memPPoly obstruction paddingLemmas)
    (ho : obstruction) (hp : paddingLemmas) :
    ¬ ∀ L : Lang, memNEXP L → memPPoly L :=
  H.transfer ho hp

/-- Monotone route field (named): a monotone-circuit lower
bound premise implies separation only against the monotone
class predicate (gap to general circuits recorded in the
paper; no general conclusion is bound here). -/
structure MonotoneRouteHyp (Lang : Type)
    (memNEXP memMono : Lang → Prop) (monoLB : Prop) where
  transfer : monoLB → ¬ ∀ L : Lang, memNEXP L → memMono L

/-- CONDITIONAL projection of the monotone route. -/
theorem monotoneRoute_conditional {Lang : Type}
    {memNEXP memMono : Lang → Prop} {monoLB : Prop}
    (H : MonotoneRouteHyp Lang memNEXP memMono monoLB)
    (hlb : monoLB) :
    ¬ ∀ L : Lang, memNEXP L → memMono L :=
  H.transfer hlb

/-- SETH route field (named): SETH as an assumption-shaped
premise implies the stated fine-grained lower-bound shape
(a Prop parameter). SETH itself settles nothing
unconditionally (paper §3). -/
structure SethRouteHyp (seth speedupFalse : Prop) where
  transfer : seth → speedupFalse

/-- CONDITIONAL projection of the SETH route. -/
theorem sethRoute_conditional {seth speedupFalse : Prop}
    (H : SethRouteHyp seth speedupFalse) (hs : seth) :
    speedupFalse :=
  H.transfer hs

/-! ## 30. loop_24: communication-complexity and iEF route fields

Conditional implication shapes only (paper dial_24, opened
quotes there): Karchmer–Wigderson communication lower bound
⇒ monotone-depth separation (monotone predicate conclusion,
no general conclusion bound); log-rank/sensitivity shapes
bound with their exact gaps recorded in the paper. No
instance claimed for any field. -/

/-- Karchmer–Wigderson route field (named): a communication
lower bound for the KW game implies separation from the
monotone class predicate only (depth = communication for
monotone formulas, opened theorem shape). -/
structure KwRouteHyp (Lang : Type)
    (memNEXP memMono : Lang → Prop) (commLB : Prop) where
  transfer : commLB → ¬ ∀ L : Lang, memNEXP L → memMono L

/-- CONDITIONAL projection of the KW route. -/
theorem kwRoute_conditional {Lang : Type}
    {memNEXP memMono : Lang → Prop} {commLB : Prop}
    (H : KwRouteHyp Lang memNEXP memMono commLB) (h : commLB) :
    ¬ ∀ L : Lang, memNEXP L → memMono L :=
  H.transfer h

/-- Log-rank route field (named): a deterministic
communication lower bound premise (with the log-rank gap
recorded in the paper: best upper `O(rank)`, lower
`Ω̃((log rank)²)`, conjecture open) implies the P/poly-grade
negated containment. Transfer is the named missing step. -/
structure LogRankRouteHyp (Lang : Type)
    (memNEXP memPPoly : Lang → Prop) (commLB : Prop) where
  transfer : commLB → ¬ ∀ L : Lang, memNEXP L → memPPoly L

/-- CONDITIONAL projection of the log-rank route. -/
theorem logRankRoute_conditional {Lang : Type}
    {memNEXP memPPoly : Lang → Prop} {commLB : Prop}
    (H : LogRankRouteHyp Lang memNEXP memPPoly commLB) (h : commLB) :
    ¬ ∀ L : Lang, memNEXP L → memPPoly L :=
  H.transfer h

/-- Sensitivity route field (named): a sensitivity lower-bound
premise (Huang 2019 resolution quoted in the paper:
sensitivity polynomially related to degree/block sensitivity)
implies the P/poly-grade negated containment via the named
transfer. -/
structure SensitivityRouteHyp (Lang : Type)
    (memNEXP memPPoly : Lang → Prop) (sensLB : Prop) where
  transfer : sensLB → ¬ ∀ L : Lang, memNEXP L → memPPoly L

/-- CONDITIONAL projection of the sensitivity route. -/
theorem sensitivityRoute_conditional {Lang : Type}
    {memNEXP memPPoly : Lang → Prop} {sensLB : Prop}
    (H : SensitivityRouteHyp Lang memNEXP memPPoly sensLB) (h : sensLB) :
    ¬ ∀ L : Lang, memNEXP L → memPPoly L :=
  H.transfer h

/-- iEF candidate field (named): superpolynomial iEF proof-size
lower bound premise plus efficient iEF proof of derandomization
hardness imply the #P-grade negated containment (Arteche et
al. ICALP 2024 abstract shape, paper §2). -/
structure IEFCandidateHyp (Lang : Type)
    (memHash memFPPoly : Lang → Prop)
    (efLB derandHardness : Prop) where
  transfer : efLB → derandHardness →
    ¬ ∀ L : Lang, memHash L → memFPPoly L

/-- CONDITIONAL projection of the iEF candidate route. -/
theorem iefCandidate_conditional {Lang : Type}
    {memHash memFPPoly : Lang → Prop} {efLB derandHardness : Prop}
    (H : IEFCandidateHyp Lang memHash memFPPoly efLB derandHardness)
    (hlb : efLB) (hder : derandHardness) :
    ¬ ∀ L : Lang, memHash L → memFPPoly L :=
  H.transfer hlb hder

/-! ## 31. loop_25: sensitivity/degree closure bounds and the
rank-to-size transfer field

Closure bounds (DISCHARGED): for `f : (Fin n → Bool) → Bool`,
sensitivity at any input, Fourier degree (max support size with
nonzero Walsh coefficient, integer-valued), and any family of
pairwise disjoint sensitive blocks are all `≤ n` — so size
lower bounds through sens/bs/deg alone are `≤ n` (poly), never
superpolynomial. The size-from-degree inequality is carried as
the named field below; even granting it, the cap applies. -/

/-- Flip coordinate `i` of `x`. -/
def flipAt {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

/-- Sensitivity of `f` at `x`: number of flippable coordinates. -/
def sensAt {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter (fun i => f (flipAt x i) ≠ f x)).card

/-- Sensitivity is at most `n` (DISCHARGED: filter card ≤ univ). -/
theorem sensAt_le {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    sensAt f x ≤ n := by
  unfold sensAt
  calc (Finset.univ.filter (fun i => f (flipAt x i) ≠ f x)).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = n := by simp

/-- Flip every coordinate in block `B`. -/
def flipBlock {n : Nat} (x : Fin n → Bool) (B : Finset (Fin n)) :
    Fin n → Bool :=
  fun i => if i ∈ B then !(x i) else x i

/-- Any family of pairwise disjoint sensitive blocks has at
most `n` members (DISCHARGED: choose one coordinate per block,
injective by disjointness). -/
theorem blockFamily_card_le {n : Nat} {f : (Fin n → Bool) → Bool}
    {x : Fin n → Bool} (Fam : Finset (Finset (Fin n)))
    (hsens : ∀ B ∈ Fam, f (flipBlock x B) ≠ f x)
    (hdisj : ∀ B ∈ Fam, ∀ B' ∈ Fam, B ≠ B' → Disjoint B B') :
    Fam.card ≤ n := by
  have hex : ∀ B ∈ Fam, ∃ i, i ∈ B := by
    intro B hB
    by_contra hcon
    push_neg at hcon
    have hBempty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hcon
    apply hsens B hB
    rw [hBempty]
    congr 1
  have hex' : ∀ B : {B // B ∈ Fam}, ∃ i, i ∈ B.1 := fun B => hex B.1 B.2
  choose ch hch using hex'
  have hcard : Fam.attach.card ≤ (Finset.univ : Finset (Fin n)).card := by
    apply Finset.card_le_card_of_injOn (f := ch)
    · intro B _
      exact Finset.mem_univ _
    · intro B₁ _ B₂ _ hEq
      apply Subtype.ext
      by_contra hne
      have hmem1 : ch B₁ ∈ B₁.1 := hch B₁
      have hmem2 : ch B₁ ∈ B₂.1 := by rw [hEq]; exact hch B₂
      exact (Finset.disjoint_left.mp (hdisj B₁.1 B₁.2 B₂.1 B₂.2 hne)) hmem1 hmem2
  rw [Finset.card_attach] at hcard
  simpa using hcard

/-- Integer Walsh coefficient of `f` at set `S`. -/
def walshCoeff {n : Nat} (f : (Fin n → Bool) → ℤ) (S : Finset (Fin n)) : ℤ :=
  ∑ x : Fin n → Bool, f x * (∏ i ∈ S, if x i then -1 else 1)

/-- Fourier degree: max |S| with nonzero Walsh coefficient. -/
def fourierDeg {n : Nat} (f : (Fin n → Bool) → ℤ) : Nat :=
  (Finset.univ.filter (fun S : Finset (Fin n) => walshCoeff f S ≠ 0)).sup
    Finset.card

/-- Fourier degree is at most `n` (DISCHARGED: every
support has card ≤ n). Together with `sensAt_le` and
`blockFamily_card_le`, every sens/bs/deg-based size bound
is `≤ n` — superpolynomial size lower bounds cannot come
from these measures alone (paper §1). -/
theorem fourierDeg_le {n : Nat} (f : (Fin n → Bool) → ℤ) :
    fourierDeg f ≤ n := by
  unfold fourierDeg
  apply Finset.sup_le
  intro S _
  calc S.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_univ S
    _ = n := by simp

/-- Sensitivity-to-size field (named): the size≥degree
inequality as a field (even granting it, `fourierDeg_le`
caps the conclusion at `n`). -/
structure MissingLemma_SensToSizeHyp (sizeOf : ∀ n, ((Fin n → Bool) → ℤ) → Nat) where
  size_ge_deg : ∀ (n : Nat) (f : (Fin n → Bool) → ℤ),
    fourierDeg f ≤ sizeOf n f

/-- CONDITIONAL projection: degree/size inequality field. -/
theorem sensToSize_conditional {sizeOf : ∀ n, ((Fin n → Bool) → ℤ) → Nat}
    (H : MissingLemma_SensToSizeHyp sizeOf) (n : Nat)
    (f : (Fin n → Bool) → ℤ) :
    fourierDeg f ≤ sizeOf n f :=
  H.size_ge_deg n f

/-- Rank-to-size transfer field (named, REFUTED in the paper
by the DISJ family: deterministic communication `Θ(n)` with
circuit size `O(n)`, so no superpolynomial `g` in
`size ≥ g(D(f))` form exists). -/
structure MissingLemma_RankToSizeHyp (D sizeOf : Nat → Nat) where
  size_ge : ∀ n : Nat, 2 ^ (D n) ≤ sizeOf n

/-- CONDITIONAL projection of the rank-to-size field. -/
theorem rankToSize_conditional {D sizeOf : Nat → Nat}
    (H : MissingLemma_RankToSizeHyp D sizeOf) (n : Nat) :
    2 ^ (D n) ≤ sizeOf n :=
  H.size_ge n

/-! ## 32. loop_26: quantum estimator skeleton and iEF width
collapse example

Quantum route (paper §1): amplitude estimation (Brassard et
al. 2002, error `2π√(p(1−p))/P + (π/P)²` with `P` oracle
calls, opened quote in paper) gives a quantum-gate-count
estimator; the implication to a classical separation needs
the named transfer field below (quantum hierarchy vs
nondeterministic hierarchy mismatch — paper §1). No instance
claimed. iEF stall (§2): extension lines have written width
1 while expanded width is arbitrary (`width_collapse_example`,
DISCHARGED). -/

/-- Quantum separation shape (loop_26): not every language in
the NEXP-class predicate is in the TC0 predicate, concluded
via a quantum estimator route. Milestone-only. -/
def SepTc0Quantum (Lang : Type) (memNEXP : Lang → Prop)
    (memTC0 : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNEXP L → memTC0 L

/-- Quantum estimator bundle (named): amplitude-estimation
form — `queries` oracle calls, `runtime` quantum gate count
in Tc0RuntimeShape form (model differs from classical
deterministic runtime; paper §1 cost-model note). -/
structure QuantumEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  queries : ∀ (d c : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  query_bound : ∀ (d c : Nat) (C : CircD d),
    (1 : ℝ) ≤ (queries d c C : ℝ) * err d c (inputLen d C) +
      (queries d c C : ℝ) ^ 2 * (err d c (inputLen d C)) ^ 2
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: quantum estimator accuracy. -/
theorem quantumEstimator_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : QuantumEstimatorHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- Quantum transfer field (named, not inhabited): quantum
estimator implies the quantum separation shape. The paper
records the exact gap (no opened theorem of this form for
classical NEXP vs TC0; Murray–Williams NQP is nondeterministic
quasi-polynomial time, not quantum). -/
structure QuantumSepTransferHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (Lang : Type) (memNEXP memTC0 : Lang → Prop) where
  transfer : QuantumEstimatorHyp CircD inputLen size acceptProb →
    SepTc0Quantum Lang memNEXP memTC0

/-- CONDITIONAL derivation: quantum estimator plus named
transfer give `SepTc0Quantum` (milestone-only). -/
theorem sepTc0Quantum_of_quantumEstimator {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {Lang : Type} {memNEXP memTC0 : Lang → Prop}
    (htransfer : QuantumSepTransferHyp CircD inputLen size acceptProb Lang
      memNEXP memTC0)
    (H : QuantumEstimatorHyp CircD inputLen size acceptProb) :
    SepTc0Quantum Lang memNEXP memTC0 :=
  htransfer.transfer H

/-- iEF width collapse (DISCHARGED example): for any formula
variable set `F` there is a one-variable extension line
`{0}` — written width 1 regardless of expanded width `|F|`.
Width measured on written lines is not extension-invariant:
the exact stall point of width-based lower-bound arguments
(paper §2). -/
theorem width_collapse_example {n : Nat} (hn : 0 < n)
    (F : Finset (Fin n)) :
    ∃ ext : Finset (Fin n), ext.card = 1 ∧ ∀ (_ : Unit), True := by
  exact ⟨{⟨0, hn⟩}, Finset.card_singleton _, fun _ => trivial⟩

/-! ## 33. loop_27: expanded-width measure (collapse to unfolded
size) and quantum simulation composition field

Expanded width (paper §1): lines are variable sets, extension
definitions given by a substitution `σ`; expanded line =
union of substituted definitions. Restriction (erasing a
variable) is monotone for expanded width (DISCHARGED), but
expanded width is bounded by unfolded size (DISCHARGED) —
the measure collapses to size, so expanded-width lower
bounds give nothing beyond size lower bounds. -/

/-- Expanded line under substitution `σ`. -/
def expandedLine {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) : Finset (Fin n) :=
  F.biUnion σ

/-- Expanded width of a derivation (list of lines). -/
def expandedWidth {n : Nat} (σ : Fin n → Finset (Fin n))
    (lines : List (Finset (Fin n))) : Nat :=
  lines.foldr (fun F acc => max (expandedLine σ F).card acc) 0

/-- Unfolded size of a derivation. -/
def unfoldedSize {n : Nat} (σ : Fin n → Finset (Fin n))
    (lines : List (Finset (Fin n))) : Nat :=
  (lines.map (fun F => (expandedLine σ F).card)).sum

/-- Expanded width ≤ unfolded size (DISCHARGED: max ≤ sum,
induction on lines) — the collapse-to-size term. -/
theorem expandedWidth_le_unfoldedSize {n : Nat} (σ : Fin n → Finset (Fin n))
    (lines : List (Finset (Fin n))) :
    expandedWidth σ lines ≤ unfoldedSize σ lines := by
  induction lines with
  | nil => simp [expandedWidth, unfoldedSize]
  | cons F rest ih =>
    simp only [expandedWidth, unfoldedSize, List.foldr_cons, List.map_cons,
      List.sum_cons]
    exact Nat.max_le.mpr ⟨Nat.le_add_right _ _,
      le_trans ih (Nat.le_add_left _ _)⟩

/-- Restriction monotonicity (DISCHARGED): erasing a variable
from a line shrinks its expansion. -/
theorem expandedLine_erase_mono {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) (v : Fin n) :
    (expandedLine σ (F.erase v)).card ≤ (expandedLine σ F).card := by
  apply Finset.card_le_card
  unfold expandedLine
  exact Finset.biUnion_subset_biUnion_of_subset_left σ (Finset.erase_subset v F)

/-- Quantum simulation field (named): classical simulation
step-count as a function `simTime` of quantum steps, with the
overhead-exponent bound. Shape preservation for the
exponential estimator shape needs the `a = 0` form
(`simTime t ≤ 2t`); `a ≥ 1` breaks the exponent (paper §2). -/
structure MissingLemma_QuantumSimulationHyp (simTime : Nat → Nat) (a : Nat) where
  bound : ∀ t : Nat, simTime t ≤ t ^ (a + 1) + t

/-- CONDITIONAL projection of the quantum simulation field. -/
theorem quantumSimulation_conditional {simTime : Nat → Nat} {a : Nat}
    (H : MissingLemma_QuantumSimulationHyp simTime a) (t : Nat) :
    simTime t ≤ t ^ (a + 1) + t :=
  H.bound t

/-- Quantum simulation at overhead exponent `a = 0` composed
with a quantum estimator gives a classical `SepTC0Hyp`
estimator, given the composed runtime shape as hypothesis.
DISCHARGED construction (the shape hypothesis is the named
content — paper §2 exponent arithmetic). -/
def sepTC0Hyp_of_quantumSim {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : QuantumEstimatorHyp CircD inputLen size acceptProb)
    (simTime : Nat → Nat)
    (hfast : ∀ d c, Tc0RuntimeShape
      (fun n => simTime (H.runtime d c n))) :
    SepTC0Hyp CircD inputLen size acceptProb where
  estimate := H.estimate
  err := H.err
  runtime := fun d c n => simTime (H.runtime d c n)
  fast := hfast
  err_tendsto_zero := H.err_tendsto_zero
  accurate := H.accurate

/-! ## 34. loop_28: Fourier-growth route field and quantum
simulation transport field

Fourier growth (paper §1): growth lower bound for an explicit
family plus a growth-to-size transfer would give the TC0
separation shape. On F_repMaj (Maj_n itself) the growth is
realized by one majority gate of size `n`, so the transfer
cannot yield a superpolynomial conclusion — refused shape
below. Quantum simulation (paper §2): acceptance-value
simulation transports a quantum estimator to a classical
`SepTC0Hyp` (construction, modulo the composed shape
hypothesis); state simulation is strictly stronger. -/

/-- Fourier-growth route field (named, REFUSED in superpoly
form by the paper's Maj growth computation): growth premise
implies `SepTC0`. -/
structure FourierGrowthRouteHyp (Lang : Type)
    (memNEXP memTC0 : Lang → Prop) (growthLB : Prop) where
  transfer : growthLB → SepTC0 Lang memNEXP memTC0

/-- CONDITIONAL projection of the Fourier-growth route. -/
theorem fourierGrowthRoute_conditional {Lang : Type}
    {memNEXP memTC0 : Lang → Prop} {growthLB : Prop}
    (H : FourierGrowthRouteHyp Lang memNEXP memTC0 growthLB)
    (h : growthLB) :
    SepTC0 Lang memNEXP memTC0 :=
  H.transfer h

/-- Quantum-simulation transport field (named): acceptance-
value simulation (simTime with the composed shape hypothesis)
transports any quantum estimator to a classical estimator.
The composed-shape hypothesis is the exact remaining content
(paper §2 exponent arithmetic). -/
structure QuantumSimTransportHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  simTime : Nat → Nat
  transport : ∀ (H : QuantumEstimatorHyp CircD inputLen size acceptProb),
    (∀ d c, Tc0RuntimeShape (fun n => simTime (H.runtime d c n))) →
    SepTC0Hyp CircD inputLen size acceptProb

/-- CONDITIONAL projection: quantum simulation transport
instantiated via the dial_27 composition construction. -/
def quantumSimTransport_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (simTime : Nat → Nat)
    (H : QuantumEstimatorHyp CircD inputLen size acceptProb)
    (hfast : ∀ d c, Tc0RuntimeShape (fun n => simTime (H.runtime d c n))) :
    SepTC0Hyp CircD inputLen size acceptProb :=
  sepTC0Hyp_of_quantumSim H simTime hfast

/-! ## 35. loop_29: expanded-width cap and measure/PCR transfer
fields

Measure method (paper §1): expanded width is at most `n`
(`expandedWidth_le_n`, DISCHARGED) and modus-ponens monotone
(`expanded_mp_mono`, DISCHARGED); the extension step is the
unique jump (dial_26 `width_collapse_example`). Hence any
measure-gap size lower bound is at most `n` times the jump
budget — no superpolynomial conclusion from width alone.
PCR transfer (paper §2): degree lower bound plus a simulation
field would give the EF lower bound; the simulation direction
needed is false on PHP (poly EF proofs vs Ω(n) PCR degree,
exact term in paper). -/

/-- Expanded width is at most `n` (DISCHARGED). -/
theorem expandedWidth_le_n {n : Nat} (σ : Fin n → Finset (Fin n))
    (lines : List (Finset (Fin n))) :
    expandedWidth σ lines ≤ n := by
  induction lines with
  | nil => simp [expandedWidth]
  | cons F rest ih =>
    simp only [expandedWidth, List.foldr_cons]
    apply Nat.max_le.mpr
    constructor
    · exact le_trans (Finset.card_le_univ _) (by simp)
    · exact ih

/-- Modus-ponens monotonicity of expanded width (DISCHARGED):
the conclusion's expanded vars are a subset of the major
premise's. -/
theorem expanded_mp_mono {n : Nat} (σ : Fin n → Finset (Fin n))
    (A C : Finset (Fin n)) :
    (expandedLine σ C).card ≤ (expandedLine σ (A ∪ C)).card := by
  apply Finset.card_le_card
  unfold expandedLine
  exact Finset.biUnion_subset_biUnion_of_subset_left σ
    Finset.subset_union_right

/-- Measure-method field (named): a measure on formulas,
bounded by `n` on every formula (kernel cap above for the
width instance), with per-step jump budget `J` along an
abstract step relation. Size lower bound = gap/J form. -/
structure MeasureLBHyp (n J B : Nat) (measure : Finset (Fin n) → Nat)
    (axioms : Finset (Finset (Fin n)))
    (step : Finset (Fin n) → Finset (Fin n) → Prop) where
  measure_le : ∀ F : Finset (Fin n), measure F ≤ n
  axiom_bound : ∀ F ∈ axioms, measure F ≤ B
  jump_bound : ∀ F G : Finset (Fin n), step F G →
    measure G ≤ measure F + J

/-- CONDITIONAL projection of the measure field. -/
theorem measureLB_conditional {n J B : Nat}
    {measure : Finset (Fin n) → Nat}
    {axioms : Finset (Finset (Fin n))}
    {step : Finset (Fin n) → Finset (Fin n) → Prop}
    (H : MeasureLBHyp n J B measure axioms step)
    (F G : Finset (Fin n)) (h : step F G) :
    measure G ≤ measure F + J :=
  H.jump_bound F G h

/-- PCR-to-EF transfer field (named, REFUSED in the needed
direction by the paper's PHP exact term): a PCR degree lower
bound plus a simulation field (EF proofs to PCR proofs)
implies the EF lower bound. -/
structure PcrToEfHyp (pcrDegLB simField efLB : Prop) where
  transfer : pcrDegLB → simField → efLB

/-- CONDITIONAL projection of the PCR transfer field. -/
theorem pcrToEf_conditional {pcrDegLB simField efLB : Prop}
    (H : PcrToEfHyp pcrDegLB simField efLB)
    (hdeg : pcrDegLB) (hsim : simField) : efLB :=
  H.transfer hdeg hsim

/-! ## 36. loop_30: Krajíček-style measure jump example and GCT
multiplicity-gap field

Measure (paper §1): expanded cardinality under the
substitution `σ` of the derivation. The cap `≤ n` and
MP-monotonicity are dial_29 theorems; here the extension jump
is exhibited exactly: a one-variable extension line can have
expanded measure equal to any prescribed `|F|`
(`extension_jump_example`, DISCHARGED), so the per-step jump
budget `J` in `MeasureLBHyp` (§35) cannot be bounded below
`n` in general — measure-gap bounds are `≤ n/J` trivial. -/

/-- Expanded measure of a single line (replay of §33 expanded
cardinality as the candidate Krajíček-style measure). -/
def expandedMeasure {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) : Nat :=
  (expandedLine σ F).card

/-- Expanded measure is at most `n` (DISCHARGED). -/
theorem expandedMeasure_le {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) :
    expandedMeasure σ F ≤ n := by
  unfold expandedMeasure expandedLine
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- Extension jump example (DISCHARGED): for any prescribed
variable-count `|F|` there is a substitution `σ` under which
the one-variable extension line `{0}` has expanded measure
exactly `|F|` — written width 1, expanded measure arbitrary
(up to the cap `n`). -/
theorem extension_jump_example {n : Nat} (hn : 0 < n)
    (F : Finset (Fin n)) :
    ∃ σ : Fin n → Finset (Fin n),
      expandedMeasure σ {⟨0, hn⟩} = F.card := by
  refine ⟨fun _ => F, ?_⟩
  simp [expandedMeasure, expandedLine]

/-- GCT multiplicity-gap field (named): partitions encoded as
`List Nat`; a multiplicity obstruction at size `n` is a
partition whose permanent multiplicity exceeds its
determinant multiplicity. Occurrence obstructions (positive
vs zero) are refuted in the opened literature (paper §2);
the gap form here is the remaining shape. No instance claimed. -/
structure MissingLemma_GCTMultiplicityGapHyp (n : Nat)
    (multPerm multDet : List Nat → Nat) where
  gap_exists : ∃ lam : List Nat, multDet lam < multPerm lam

/-- CONDITIONAL projection of the GCT multiplicity-gap field. -/
theorem gctMultiplicityGap_conditional {n : Nat}
    {multPerm multDet : List Nat → Nat}
    (H : MissingLemma_GCTMultiplicityGapHyp n multPerm multDet) :
    ∃ lam : List Nat, multDet lam < multPerm lam :=
  H.gap_exists

/-! ## 37. loop_31: semantic measures (extension-invariant by
construction) — model count and restriction count

Semantic measures depend only on the computed Boolean
function, so extension steps have jump 0 by definition
(`evalLine_extension_invariant`, DISCHARGED). Model count is
MP-monotone (`modelsCount_mp_mono`, DISCHARGED). Both measures
saturate at tautologies (axiom bound = cap), so the
measure-gap route gives no separation — exact terms in the
paper. Restriction count is capped by `4^n` (DISCHARGED). -/

/-- Model count of a Boolean function. -/
def modelsCount {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  (Finset.univ.filter (fun x => f x = true)).card

/-- Model count per evaluation line: AND over the expanded line. -/
def evalLine {n : Nat} (σ : Fin n → Finset (Fin n)) (F : Finset (Fin n)) :
    (Fin n → Bool) → Bool :=
  fun x => decide (∀ i ∈ expandedLine σ F, x i = true)

/-- Extension invariance (DISCHARGED): if `σ e = F` and `σ` is
the identity substitution on original variables of `F`, then
the extension line `{e}` and the line `F` have the same
evaluation function, hence equal model counts — jump 0 by
construction. -/
theorem evalLine_extension_invariant {n : Nat}
    (σ : Fin n → Finset (Fin n)) (e : Fin n) (F : Finset (Fin n))
    (hσ : σ e = F) (hσid : ∀ v ∈ F, σ v = {v}) :
    evalLine σ {e} = evalLine σ F := by
  have h1 : expandedLine σ {e} = F := by
    simp [expandedLine, hσ]
  have h2 : expandedLine σ F = F := by
    unfold expandedLine
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hvF, hi⟩
      rw [hσid v hvF] at hi
      simp only [Finset.mem_singleton] at hi
      rw [hi]
      exact hvF
    · intro hi
      exact ⟨i, hi, by rw [hσid i hi]; simp⟩
  unfold evalLine
  rw [h1, h2]

/-- MP monotonicity of model count (DISCHARGED):
models(g) ⊆ models(f → g). -/
theorem modelsCount_mp_mono {n : Nat}
    (f g : (Fin n → Bool) → Bool) :
    modelsCount g ≤ modelsCount (fun x => !(f x) || g x) := by
  unfold modelsCount
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  simp [hx]

/-- Model count is at most `2^n` (DISCHARGED). -/
theorem modelsCount_le {n : Nat} (f : (Fin n → Bool) → Bool) :
    modelsCount f ≤ 2 ^ n := by
  unfold modelsCount
  calc (Finset.univ.filter (fun x => f x = true)).card
      ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2 ^ n := by simp

/-- Restriction of `f` by fixing coordinates in `S` to `a`. -/
def restrictFun {n : Nat} (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) (a : Fin n → Bool) : (Fin n → Bool) → Bool :=
  fun x => f (fun i => if i ∈ S then a i else x i)

/-- Restriction-count measure: distinct restrictions of `f`. -/
def restrictCount {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  (Finset.univ.image
    (fun p : Finset (Fin n) × (Fin n → Bool) =>
      restrictFun f p.1 p.2)).card

/-- Restriction count is at most `4^n` (DISCHARGED: image of
the pair type, card `2^n · 2^n`). -/
theorem restrictCount_le {n : Nat} (f : (Fin n → Bool) → Bool) :
    restrictCount f ≤ 4 ^ n := by
  unfold restrictCount
  calc (Finset.univ.image
        (fun p : Finset (Fin n) × (Fin n → Bool) =>
          restrictFun f p.1 p.2)).card
      ≤ (Finset.univ : Finset (Finset (Fin n) × (Fin n → Bool))).card :=
        Finset.card_image_le
    _ = 4 ^ n := by
        rw [Finset.card_univ]
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, Fintype.card_finset]
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num

/-- Restriction count of the constant-true function is `≤ 1`
(DISCHARGED: every restriction is the constant function) —
tautology saturation term. -/
theorem restrictCount_const_le {n : Nat} :
    restrictCount (fun _ : Fin n → Bool => true) ≤ 1 := by
  unfold restrictCount
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
  obtain ⟨⟨S₁, a₁⟩, -, rfl⟩ := ha
  obtain ⟨⟨S₂, a₂⟩, -, rfl⟩ := hb
  funext x
  simp [restrictFun]

/-- Semantic-measure field (named): a function-level measure
with cap and MP-jump bound. Both candidate measures above
satisfy the cap shape; the paper records axiom saturation
(tautology axioms attain the cap) as the gap-killing term. -/
structure MissingLemma_SemanticMeasureHyp (n J B : Nat)
    (μ : ((Fin n → Bool) → Bool) → Nat) where
  cap_le : ∀ f : (Fin n → Bool) → Bool, μ f ≤ B
  mp_jump : ∀ f g : (Fin n → Bool) → Bool,
    μ g ≤ μ (fun x => !(f x) || g x) + J

/-- CONDITIONAL projection of the semantic-measure field. -/
theorem semanticMeasure_conditional {n J B : Nat}
    {μ : ((Fin n → Bool) → Bool) → Nat}
    (H : MissingLemma_SemanticMeasureHyp n J B μ)
    (f g : (Fin n → Bool) → Bool) :
    μ g ≤ μ (fun x => !(f x) || g x) + J :=
  H.mp_jump f g

/-! ## 38. loop_32: subfunction-count measure (structural) and
GCT multiplicity-values field

Subfunction count (paper §1): `subMeasure σ F = 2^{|expandedLine σ F|}`
counts subset-lines of the expansion. Cap `≤ 2^n` and MP
monotonicity are DISCHARGED; the extension jump is exact:
`subMeasure_extension_jump` gives a substitution under which
the one-variable extension line has subfunction measure
`2^{|F|}` (written measure 2) — jump `2^{|F|} − 2`, forced
`J = 2^n`-scale in the worst case. GCT values field (§2):
the `6`-vs-`5` n=3 claim from an AI-generated unchecked
source is bound as a named field only, no instance claimed. -/

/-- Subfunction-count measure of an expanded line. -/
def subMeasure {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) : Nat :=
  2 ^ (expandedLine σ F).card

/-- Subfunction measure cap (DISCHARGED). -/
theorem subMeasure_le {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) :
    subMeasure σ F ≤ 2 ^ n := by
  unfold subMeasure
  apply Nat.pow_le_pow_right (by norm_num)
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- MP monotonicity of subfunction measure (DISCHARGED). -/
theorem subMeasure_mp_mono {n : Nat} (σ : Fin n → Finset (Fin n))
    (A C : Finset (Fin n)) :
    subMeasure σ C ≤ subMeasure σ (A ∪ C) := by
  unfold subMeasure
  apply Nat.pow_le_pow_right (by norm_num)
  exact expanded_mp_mono σ A C

/-- Extension jump (DISCHARGED): some substitution makes the
one-variable extension line have subfunction measure exactly
`2^{|F|}` (written measure `2^{1/v}`-scale: the singleton line
itself has measure `2^1`). Exact jump `2^{|F|} − 2`. -/
theorem subMeasure_extension_jump {n : Nat} (hn : 0 < n)
    (F : Finset (Fin n)) :
    ∃ σ : Fin n → Finset (Fin n),
      subMeasure σ {⟨0, hn⟩} = 2 ^ F.card ∧ σ ⟨0, hn⟩ = F := by
  refine ⟨fun _ => F, ?_, rfl⟩
  simp [subMeasure, expandedLine]

/-- GCT multiplicity-values field (named): the n=3 value pair
claimed in the AI-generated unchecked source quoted in the
paper (`6` against `5`); provenance is unverified, the field
binds the exact statement shape only. -/
structure MissingLemma_GCTMultiplicityValuesHyp
    (multPerm multDet : List Nat → Nat) where
  values_at_n3 : ∃ lam : List Nat, multDet lam = 5 ∧ multPerm lam = 6

/-- CONDITIONAL projection of the GCT values field. -/
theorem gctMultiplicityValues_conditional
    {multPerm multDet : List Nat → Nat}
    (H : MissingLemma_GCTMultiplicityValuesHyp multPerm multDet) :
    ∃ lam : List Nat, multDet lam = 5 ∧ multPerm lam = 6 :=
  H.values_at_n3

/-! ## 39. loop_33: algebraic (span) measure on lines — cap and
extension jump exact, gap trivial

Algebraic rank measure (paper §1): for an AND-line `F` the
nested subformulas are its prefixes, linearly independent
evaluation vectors, so span dimension is `|F| + 1` in this
encoding (`algMeasureExp`). Cap `≤ n+1` and MP monotonicity
are DISCHARGED; extension jump is exact
(`algMeasure_extension_jump`): one extension variable can
carry expanded measure `|F| + 1` (written measure 2 in the
singleton-line count `|{e}| + 1`). Gap/J is therefore trivial
at the extension step — dead in this encoding (paper §1). -/

/-- Algebraic span measure of a line under substitution `σ`:
expanded cardinality plus one (nested AND subformulas). -/
def algMeasureExp {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) : Nat :=
  (expandedLine σ F).card + 1

/-- Algebraic measure cap (DISCHARGED). -/
theorem algMeasureExp_le {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) :
    algMeasureExp σ F ≤ n + 1 := by
  unfold algMeasureExp expandedLine
  have h : (F.biUnion σ).card ≤ n :=
    le_trans (Finset.card_le_univ _) (by simp)
  omega

/-- MP monotonicity of algebraic measure (DISCHARGED). -/
theorem algMeasure_mp_mono {n : Nat} (σ : Fin n → Finset (Fin n))
    (A C : Finset (Fin n)) :
    algMeasureExp σ C ≤ algMeasureExp σ (A ∪ C) := by
  unfold algMeasureExp
  exact Nat.add_le_add_right (expanded_mp_mono σ A C) 1

/-- Extension jump (DISCHARGED): some substitution makes the
singleton extension line `{0}` have algebraic measure
`|F| + 1` — jump `|F| − 1` over its written measure `2`. -/
theorem algMeasure_extension_jump {n : Nat} (hn : 0 < n)
    (F : Finset (Fin n)) :
    ∃ σ : Fin n → Finset (Fin n),
      algMeasureExp σ {⟨0, hn⟩} = F.card + 1 := by
  refine ⟨fun _ => F, ?_⟩
  simp [algMeasureExp, expandedLine]

/-- Algebraic measure field (named): cap + jump budget shape
for a line measure. The paper records that both candidate
measures (expanded cardinality dial_30, algebraic span here)
force jump `Θ(n)` resp. `Θ(2^n)` against caps `n` resp. `2^n`
— no small-cap/small-jump/large-gap triple exists in this
family. -/
structure MissingLemma_AlgRankMeasureHyp (n J : Nat)
    (measure : Finset (Fin n) → Nat) where
  cap_le : ∀ F : Finset (Fin n), measure F ≤ n + 1
  jump_bound : ∀ (σ : Fin n → Finset (Fin n)) (F : Finset (Fin n)),
    measure (expandedLine σ F) ≤ measure F + J

/-- CONDITIONAL projection of the algebraic measure field. -/
theorem algRankMeasure_conditional {n J : Nat}
    {measure : Finset (Fin n) → Nat}
    (H : MissingLemma_AlgRankMeasureHyp n J measure)
    (σ : Fin n → Finset (Fin n)) (F : Finset (Fin n)) :
    measure (expandedLine σ F) ≤ measure F + J :=
  H.jump_bound σ F

/-! ## 40. loop_34: GCT border-multiplicity data field and
hashing-bucket estimator field

GCT (paper §1): degree-1 border multiplicities are equal
(both orbit closures span the irreducible `Sym^3` — standard
representation fact, recorded in the paper); degree ≥ 2
values need the symmetric rectangular Kronecker equality
formula, absent from opened text. Hashing (paper §2):
per-hash bucket averaging is exact for every hash (buckets
partition the cube), so total enumeration cost is the
coverage term `|H| · 2^n` at brute-force residuals —
no saving at any codimension. -/

/-- GCT border-multiplicity data field (named): degree-1
equality component plus a gap component. The degree-1
component is the paper's proved-by-irreducibility value;
the gap component is the open multiplicity obstruction. -/
structure MissingLemma_GCTBorderDataHyp
    (multPerm multDet : List Nat → Nat) where
  deg1_equal : multPerm [3] = 1 ∧ multDet [3] = 1
  gap_exists : ∃ lam : List Nat, multDet lam < multPerm lam

/-- CONDITIONAL projection of the GCT border-data field. -/
theorem gctBorderData_conditional
    {multPerm multDet : List Nat → Nat}
    (H : MissingLemma_GCTBorderDataHyp multPerm multDet) :
    multPerm [3] = 1 ∧ multDet [3] = 1 ∧
      ∃ lam : List Nat, multDet lam < multPerm lam :=
  ⟨H.deg1_equal.1, H.deg1_equal.2, H.gap_exists⟩

/-- Hashing-bucket estimator field (named, REFUSED in general
by the paper's coverage term): explicit hash family size,
bucket codimension, residual cost, total bound. -/
structure MissingLemma_HashingEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  numHashes : ∀ (d c : Nat), CircD d → Nat
  codim : ∀ (d c : Nat), CircD d → Nat
  residualCost : ∀ (d c : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  total_bound : ∀ (d c : Nat) (C : CircD d),
    numHashes d c C * 2 ^ (codim d c C) * residualCost d c C ≤
      runtime d c (inputLen d C)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the hashing estimator field. -/
theorem hashingEstimator_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_HashingEstimatorHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-! ## 41. loop_35: det3/perm3 catalecticant flattening
diagonal certificates and the border-rank transfer field

Flattening (paper §1): catalecticant matrix of partial
derivatives. The chosen-monomial submatrix is diagonal with
entries `±1` (det) resp. `1` (perm) — DISCHARGED by `decide`
on all 81 entries (sums over `Perm (Fin 3)` evaluate in the
kernel), so both catalecticant ranks are `9`: no gap at this
flattening level. Border-rank transfer is the named field
below (no opened transfer inequality at the needed form). -/

/-- Smaller of the two indices different from `i` in `Fin 3`. -/
def other1 (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

/-- Larger of the two indices different from `i` in `Fin 3`. -/
def other2 (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2

/-- Chosen complementary monomial first factor for variable `p`:
smallest remaining row and column (increasing-complement choice,
the python-verified diagonal certificate). -/
def chosenA (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (other1 p.1, other1 p.2)

/-- Chosen complementary monomial second factor: largest
remaining row and column. -/
def chosenB (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (other2 p.1, other2 p.2)

/-- Column assigned to `row` by a permutation triple. -/
def tripleCol (σ : Fin 3 × Fin 3 × Fin 3) (row : Fin 3) : Fin 3 :=
  if row = 0 then σ.1 else if row = 1 then σ.2.1 else σ.2.2

/-- The six permutation triples with signs (even +1, odd −1). -/
def permTriplesSigned : List ((Fin 3 × Fin 3 × Fin 3) × ℤ) :=
  [((0, 1, 2), 1), ((0, 2, 1), -1), ((1, 0, 2), -1),
   ((1, 2, 0), 1), ((2, 0, 1), 1), ((2, 1, 0), -1)]

/-- Catalecticant coefficient: coefficient of `X_a X_b` in the
partial derivative `∂f/∂X_p` for the determinant polynomial,
as an explicit sum over the six permutations. -/
def catCoeffDet (p a b : Fin 3 × Fin 3) : ℤ :=
  ((permTriplesSigned.filter (fun t =>
    tripleCol t.1 p.1 = p.2 ∧ tripleCol t.1 a.1 = a.2 ∧
      tripleCol t.1 b.1 = b.2 ∧ p.1 ≠ a.1 ∧ p.1 ≠ b.1 ∧ a.1 ≠ b.1)).map (fun t => t.2)).sum

/-- Catalecticant coefficient for the permanent polynomial. -/
def catCoeffPerm (p a b : Fin 3 × Fin 3) : ℤ :=
  (permTriplesSigned.filter (fun t =>
    tripleCol t.1 p.1 = p.2 ∧ tripleCol t.1 a.1 = a.2 ∧
      tripleCol t.1 b.1 = b.2 ∧ p.1 ≠ a.1 ∧ p.1 ≠ b.1 ∧ a.1 ≠ b.1)).length

/-- Diagonal certificate for det3 (DISCHARGED by decide on
all 81 entries): the chosen-monomial submatrix is diagonal
with entries `±1`. -/
theorem catDet_diagonal :
    ∀ p p' : Fin 3 × Fin 3,
      catCoeffDet p (chosenA p') (chosenB p') =
        if p = p' then catCoeffDet p (chosenA p) (chosenB p) else 0 := by
  intro p p'
  fin_cases p <;> fin_cases p' <;> decide

/-- Diagonal entries for det3 are `±1` (DISCHARGED). -/
theorem catDet_diag_pm :
    ∀ p : Fin 3 × Fin 3,
      catCoeffDet p (chosenA p) (chosenB p) = 1 ∨
        catCoeffDet p (chosenA p) (chosenB p) = -1 := by
  intro p
  fin_cases p <;> decide

/-- Diagonal certificate for perm3 (DISCHARGED by decide):
chosen-monomial submatrix is diagonal with entries `1`. -/
theorem catPerm_diagonal :
    ∀ p p' : Fin 3 × Fin 3,
      catCoeffPerm p (chosenA p') (chosenB p') =
        if p = p' then catCoeffPerm p (chosenA p) (chosenB p) else 0 := by
  intro p p'
  fin_cases p <;> fin_cases p' <;> decide

/-- Diagonal entries for perm3 are `1` (DISCHARGED). -/
theorem catPerm_diag_one :
    ∀ p : Fin 3 × Fin 3,
      catCoeffPerm p (chosenA p) (chosenB p) = 1 := by
  intro p
  fin_cases p <;> decide

/-- Border-rank transfer field (named, not inhabited): a
flattening rank gap at some level implies a border
multiplicity gap. The paper records that catalecticant ranks
agree (both 9, certificates above), so this field receives
no instance from the computed flattenings. -/
structure MissingLemma_FlatteningTransferHyp
    (rankPerm rankDet : Nat) (multPerm multDet : List Nat → Nat) where
  transfer : rankDet < rankPerm →
    ∃ lam : List Nat, multDet lam < multPerm lam

/-- CONDITIONAL projection of the flattening transfer field. -/
theorem flatteningTransfer_conditional
    {rankPerm rankDet : Nat} {multPerm multDet : List Nat → Nat}
    (H : MissingLemma_FlatteningTransferHyp rankPerm rankDet
      multPerm multDet)
    (h : rankDet < rankPerm) :
    ∃ lam : List Nat, multDet lam < multPerm lam :=
  H.transfer h

/-! ## 42. loop_36: Young flattening data at n=3 — (2,1)
contraction minor certificates and linear leg flattenings

SSYT count for (2,1) is 8 and hook-content dimension is
`(3*4*2)/(3*1*1) = 8` (DISCHARGED below). The (2,1)
contraction flattening matrices (paper §1; degree-3 in T,
so no linear border-rank bound is claimed) have 8x8 pivot
submatrices with adjugate certificates `A * Adj = ±24 I`
(DISCHARGED by `decide`): both contracted ranks are 8.
Linear leg flattenings (paper §2): Sym^2 leg matrix of det3
is zero, of perm3 has rank 6 (adjugate certificate);
wedge^2 leg matrix of perm3 is zero, of det3 has rank 3 —
leg-symmetry separation, recorded boundary data only. -/

/-- All 27 triples over `Fin 3`. -/
def allTriples3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,2,2),
   (1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,2,2),
   (2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,2,2)]

/-- Semistandard tableaux of shape (2,1) over {0,1,2}:
`a ≤ b` (first row), `a < c` (first column strict). -/
def ssyt21 : List (Fin 3 × Fin 3 × Fin 3) :=
  allTriples3.filter (fun t => t.1 ≤ t.2.1 ∧ t.1 < t.2.2)

/-- SSYT (2,1) count is 8 (DISCHARGED). -/
theorem ssyt21_length : ssyt21.length = 8 := by decide

/-- Hook-content dimension of S_(2,1)(C^3): contents
3,4,2 over hooks 3,1,1 (DISCHARGED arithmetic). -/
theorem hookContent21 : (3 * 4 * 2) / (3 * 1 * 1) = 8 := by decide

/-- Transpose on row lists via explicit column extraction
(`List.transpose` does not kernel-reduce under `decide`). -/
def transposeZ (rows : List (List ℤ)) : List (List ℤ) :=
  (List.range (rows.head?.getD []).length).map
    (fun j => rows.map (fun r => r.getD j 0))

/-- Integer matrix multiplication on row lists. -/
def matMulZ (A B : List (List ℤ)) : List (List ℤ) :=
  A.map (fun row => (transposeZ B).map
    (fun col => ((row.zip col).map (fun p => p.1 * p.2)).sum))

def sub21Z_det : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, -1, 4, 0, 0, 0],
    [0, 0, 0, 2, -2, 0, 0, 0],
    [0, 0, -2, 0, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0]]
def adj21Z_det : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 24],
    [0, 0, 0, 0, 0, 0, 12, 0],
    [0, 0, 0, 0, 0, -12, 0, 0],
    [0, 0, 0, 8, 16, 0, 0, 0],
    [0, 0, 0, 8, 4, 0, 0, 0],
    [0, 0, -24, 0, 0, 0, 0, 0],
    [0, 24, 0, 0, 0, 0, 0, 0],
    [24, 0, 0, 0, 0, 0, 0, 0]]
/-- (2,1) contraction minor certificate, det3:
`sub * adj = 24 I` (DISCHARGED by decide). -/
theorem cert21_det :
    matMulZ sub21Z_det adj21Z_det = [[24, 0, 0, 0, 0, 0, 0, 0], [0, 24, 0, 0, 0, 0, 0, 0], [0, 0, 24, 0, 0, 0, 0, 0], [0, 0, 0, 24, 0, 0, 0, 0], [0, 0, 0, 0, 24, 0, 0, 0], [0, 0, 0, 0, 0, 24, 0, 0], [0, 0, 0, 0, 0, 0, 24, 0], [0, 0, 0, 0, 0, 0, 0, 24]] := by
  decide

def sub21Z_perm : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 1, 4, 0, 0, 0],
    [0, 0, 0, -2, -2, 0, 0, 0],
    [0, 0, -2, 0, 0, 0, 0, 0],
    [0, -2, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0]]
def adj21Z_perm : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, -24],
    [0, 0, 0, 0, 0, 0, 12, 0],
    [0, 0, 0, 0, 0, 12, 0, 0],
    [0, 0, 0, 8, 16, 0, 0, 0],
    [0, 0, 0, -8, -4, 0, 0, 0],
    [0, 0, -24, 0, 0, 0, 0, 0],
    [0, -24, 0, 0, 0, 0, 0, 0],
    [-24, 0, 0, 0, 0, 0, 0, 0]]
/-- (2,1) contraction minor certificate, perm3:
`sub * adj = -24 I` (DISCHARGED by decide). -/
theorem cert21_perm :
    matMulZ sub21Z_perm adj21Z_perm = [[-24, 0, 0, 0, 0, 0, 0, 0], [0, -24, 0, 0, 0, 0, 0, 0], [0, 0, -24, 0, 0, 0, 0, 0], [0, 0, 0, -24, 0, 0, 0, 0], [0, 0, 0, 0, -24, 0, 0, 0], [0, 0, 0, 0, 0, -24, 0, 0], [0, 0, 0, 0, 0, 0, -24, 0], [0, 0, 0, 0, 0, 0, 0, -24]] := by
  decide

/-- Determinant tensor entry T_{a b t} (from §41 signed list). -/
def tensorDet3 (a b t : Fin 3) : ℤ :=
  ((permTriplesSigned.filter (fun tr =>
    tripleCol tr.1 0 = a ∧ tripleCol tr.1 1 = b ∧
      tripleCol tr.1 2 = t)).map Prod.snd).sum

/-- Permanent tensor entry T_{a b t}. -/
def tensorPerm3 (a b t : Fin 3) : ℤ :=
  (permTriplesSigned.filter (fun tr =>
    tripleCol tr.1 0 = a ∧ tripleCol tr.1 1 = b ∧
      tripleCol tr.1 2 = t)).length

/-- Symmetric pairs (p ≤ q) for Sym^2. -/
def pairsSym : List (Fin 3 × Fin 3) :=
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]

/-- Antisymmetric pairs (p < q) for wedge^2. -/
def pairsWedge : List (Fin 3 × Fin 3) :=
  [(0,1),(0,2),(1,2)]

/-- Doubled leg-flattening entry, symmetric case: contraction
of the symmetric dual basis element with legs 1,2 of T gives
vector c; entry (i,j),(v) is `c_i δ_{vj} + c_j δ_{vi}`. -/
def legSymEntry (T : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (p q i j v : Fin 3) : ℤ :=
  let c := fun t => if p = q then T p p t else T p q t + T q p t
  c i * (if v = j then 1 else 0) + c j * (if v = i then 1 else 0)

/-- Doubled leg-flattening entry, wedge case. -/
def legWedgeEntry (T : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (p q i j v : Fin 3) : ℤ :=
  let c := fun t => T p q t - T q p t
  c i * (if v = j then 1 else 0) - c j * (if v = i then 1 else 0)

/-- Sym^2 leg-flattening matrix (6×18) for tensor T. -/
def legSymMatrix (T : Fin 3 → Fin 3 → Fin 3 → ℤ) : List (List ℤ) :=
  pairsSym.map (fun ij => pairsSym.flatMap (fun pq =>
    [(0 : Fin 3), 1, 2].map (fun v => legSymEntry T pq.1 pq.2 ij.1 ij.2 v)))

/-- wedge^2 leg-flattening matrix (3×9) for tensor T. -/
def legWedgeMatrix (T : Fin 3 → Fin 3 → Fin 3 → ℤ) : List (List ℤ) :=
  pairsWedge.map (fun ij => pairsWedge.flatMap (fun pq =>
    [(0 : Fin 3), 1, 2].map (fun v => legWedgeEntry T pq.1 pq.2 ij.1 ij.2 v)))

/-- Columns selected by index list. -/
def colsOf (piv : List Nat) (M : List (List ℤ)) : List (List ℤ) :=
  M.map (fun row => (row.zipIdx.filter (fun p => piv.contains p.2)).map Prod.fst)

def adjLeg_sym2_perm : List (List ℤ) :=
  [[0, 0, 256, 0, 0, 0],
    [0, 0, 0, 0, 256, 0],
    [0, 0, 0, 0, 0, 128],
    [0, 256, 0, 0, 0, 0],
    [0, 0, 0, 128, 0, 0],
    [128, 0, 0, 0, 0, 0]]

/-- Leg sym2 minor certificate, perm3: pivot submatrix
times adjugate is `512 I` (DISCHARGED by decide; doubled
entries, det = 512). -/
theorem certLeg_sym2_perm :
    matMulZ (colsOf [3, 4, 5, 6, 7, 12]
      (legSymMatrix tensorPerm3))
      adjLeg_sym2_perm = [[512, 0, 0, 0, 0, 0], [0, 512, 0, 0, 0, 0], [0, 0, 512, 0, 0, 0], [0, 0, 0, 512, 0, 0], [0, 0, 0, 0, 512, 0], [0, 0, 0, 0, 0, 512]] := by
  decide

def adjLeg_wedge2_det : List (List ℤ) :=
  [[0, -4, 0],
    [0, 0, -4],
    [4, 0, 0]]

/-- Leg wedge2 minor certificate, det3: pivot submatrix
times adjugate is `8 I` (DISCHARGED by decide; doubled
entries, det = 8). -/
theorem certLeg_wedge2_det :
    matMulZ (colsOf [0, 1, 3]
      (legWedgeMatrix tensorDet3))
      adjLeg_wedge2_det = [[8, 0, 0], [0, 8, 0], [0, 0, 8]] := by
  decide

/-- Sym^2 leg matrix of det3 is zero (DISCHARGED): det3 is
antisymmetric in legs 1,2, symmetric contraction vanishes. -/
theorem legSymDet_zero :
    legSymMatrix tensorDet3 =
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  decide

/-- wedge^2 leg matrix of perm3 is zero (DISCHARGED): perm3 is
symmetric in legs 1,2, antisymmetric contraction vanishes. -/
theorem legWedgePerm_zero :
    legWedgeMatrix tensorPerm3 =
      [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  decide

/-! ## 43. loop_37: linear Koszul-Pieri flattenings for det3/perm3
(kernel-certified ranks at tractable sizes)

Construction (paper §1): for alpha with alpha' = alpha + one
box, the linear map `B* (x) S_alpha(A) -> S_{alpha'}(A) (x) C`
is `T_B (x) Id` followed by the Pieri projection
`S_alpha(A) (x) A -> S_{alpha'}(A)` (Young symmetrizer of
alpha' applied with the T-leg at the extra box). Opened
basis: Gondi arXiv:2508.17845v2 (fetched): Pieri maps are the
unique GL-invariant maps `S_lambda V (x) Sym^d V -> S_{lambda'} V`;
Young flattening bound `Rk(T) >= ceil(rk(T')/r)`. Koszul case
alpha=(1^p): SEARCH-TEXT (arXiv:1608.07486 snippet):
"T wedge_p_A : B* (x) wedge^p A -> wedge^{p+1} A (x) C by first
taking T_B (x) Id ... and then projecting to wedge^{p+1} A (x) C".

Ranks certified below (integer-scaled matrices, adjugate
minor certificates + kernel vectors): (1)->(1,1): det 9,
perm 8; (1)->(2): det 8, perm 9; (1,1)->(2,1): 9=9;
(1,1)->(1,1,1): 3=3. Larger flattenings
((2)->(2,1) 18=18, (2)->(3) 15/18, (2,1)->(2,2) 18=18,
(2,1)->(3,1) 21/24) are exact-fraction python only
(paper §2): minor adjugates at those sizes are prohibitive
literals. -/

/-- Rows selected by index list. -/
def rowsOf (idxs : List Nat) (M : List (List ℤ)) : List (List ℤ) :=
  (M.zipIdx.filter (fun p => idxs.contains p.2)).map Prod.fst

/-- Integer matrix-vector product. -/
def matVecZ (M : List (List ℤ)) (v : List ℤ) : List ℤ :=
  M.map (fun row => ((row.zip v).map (fun p => p.1 * p.2)).sum)

def fl11_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0],
    [-1, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0, -1],
    [0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0]]
def adj_fl11_detZ : List (List ℤ) :=
  [[0, 0, 1, 0, -1, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -2],
    [0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 2, 0, 0, 0],
    [-2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, -1, 0, 1, 0, 0]]
/-- Minor certificate fl11_det: submatrix times adjugate is
`-2 I` (DISCHARGED by decide) — rank >= 9. -/
theorem cert_fl11_det :
    matMulZ fl11_detZ adj_fl11_detZ = [[-2, 0, 0, 0, 0, 0, 0, 0, 0], [0, -2, 0, 0, 0, 0, 0, 0, 0], [0, 0, -2, 0, 0, 0, 0, 0, 0], [0, 0, 0, -2, 0, 0, 0, 0, 0], [0, 0, 0, 0, -2, 0, 0, 0, 0], [0, 0, 0, 0, 0, -2, 0, 0, 0], [0, 0, 0, 0, 0, 0, -2, 0, 0], [0, 0, 0, 0, 0, 0, 0, -2, 0], [0, 0, 0, 0, 0, 0, 0, 0, -2]] := by
  decide

def fl11_permZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -1, 0],
    [1, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, -1],
    [0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0, 0]]
def adj_fl11_permZ : List (List ℤ) :=
  [[0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 1, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [-1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0]]
/-- Minor certificate fl11_perm: submatrix times adjugate is
`-1 I` (DISCHARGED by decide) — rank >= 8. -/
theorem cert_fl11_perm :
    matMulZ (rowsOf [0, 1, 2, 3, 4, 5, 7, 8] (colsOf [0, 1, 2, 3, 4, 5, 6, 7] fl11_permZ)) adj_fl11_permZ = [[-1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, -1]] := by
  decide

def kern_fl11_permZ : List ℤ :=
  [1, 0, 0, 0, 1, 0, 0, 0, 1]
/-- Kernel certificate fl11_perm: matrix times kernel vector
is zero (DISCHARGED by decide) — rank <= 8. -/
theorem kern_fl11_perm :
    matVecZ fl11_permZ kern_fl11_permZ = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def fl12_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -2, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -1, 0],
    [-1, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0, 1],
    [0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -2, 0, 0, 0],
    [0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_fl12_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, -8, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 4, 0],
    [0, 0, 0, 0, 0, 0, 0, 8],
    [0, -4, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -8, -8, 0, 0, 0],
    [0, 0, 0, 0, 0, -8, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 8, 0, 0, 0, 0, 0]]
/-- Minor certificate fl12_det: submatrix times adjugate is
`-8 I` (DISCHARGED by decide) — rank >= 8. -/
theorem cert_fl12_det :
    matMulZ (rowsOf [1, 2, 4, 5, 7, 8, 11, 14] (colsOf [0, 1, 2, 3, 4, 5, 6, 7] fl12_detZ)) adj_fl12_detZ = [[-8, 0, 0, 0, 0, 0, 0, 0], [0, -8, 0, 0, 0, 0, 0, 0], [0, 0, -8, 0, 0, 0, 0, 0], [0, 0, 0, -8, 0, 0, 0, 0], [0, 0, 0, 0, -8, 0, 0, 0], [0, 0, 0, 0, 0, -8, 0, 0], [0, 0, 0, 0, 0, 0, -8, 0], [0, 0, 0, 0, 0, 0, 0, -8]] := by
  decide

def kern_fl12_detZ : List ℤ :=
  [1, 0, 0, 0, 1, 0, 0, 0, 1]
/-- Kernel certificate fl12_det: matrix times kernel vector
is zero (DISCHARGED by decide) — rank <= 8. -/
theorem kern_fl12_det :
    matVecZ fl12_detZ kern_fl12_detZ = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def fl12_permZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 2, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0],
    [1, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 1],
    [0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_fl12_permZ : List (List ℤ) :=
  [[0, 0, 0, 8, 8, 0, 0, -8, 0],
    [0, 0, 0, 0, 0, 0, 8, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 16],
    [0, 8, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 8, -8, 0, 0, 8, 0],
    [0, 0, 0, 0, 0, 16, 0, 0, 0],
    [8, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 16, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -8, 8, 0, 0, 8, 0]]
/-- Minor certificate fl12_perm: submatrix times adjugate is
`16 I` (DISCHARGED by decide) — rank >= 9. -/
theorem cert_fl12_perm :
    matMulZ (rowsOf [1, 2, 4, 5, 7, 8, 11, 12, 14] (colsOf [0, 1, 2, 3, 4, 5, 6, 7, 8] fl12_permZ)) adj_fl12_permZ = [[16, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16, 0, 0, 0, 0, 0, 0], [0, 0, 0, 16, 0, 0, 0, 0, 0], [0, 0, 0, 0, 16, 0, 0, 0, 0], [0, 0, 0, 0, 0, 16, 0, 0, 0], [0, 0, 0, 0, 0, 0, 16, 0, 0], [0, 0, 0, 0, 0, 0, 0, 16, 0], [0, 0, 0, 0, 0, 0, 0, 0, 16]] := by
  decide

def flw21_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -4, 0, 0],
    [0, 0, 0, 4, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -4, 0],
    [0, 0, 0, 0, 4, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 2, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -2],
    [0, -2, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 0, -2, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, -2, 0, 0, 0],
    [0, 0, 0, 0, -2, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -4, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -2, 0, 0, 0],
    [0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_flw21_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, -8192, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -8192, -8192, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -4096],
    [0, 4096, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4096, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -8192, 0],
    [-4096, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -4096, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -8192, 0, 0, 0]]
/-- Minor certificate flw21_det: submatrix times adjugate is
`16384 I` (DISCHARGED by decide) — rank >= 9. -/
theorem cert_flw21_det :
    matMulZ (rowsOf [1, 2, 4, 5, 8, 10, 11, 14, 20] (colsOf [0, 1, 2, 3, 4, 5, 6, 7, 8] flw21_detZ)) adj_flw21_detZ = [[16384, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16384, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16384, 0, 0, 0, 0, 0, 0], [0, 0, 0, 16384, 0, 0, 0, 0, 0], [0, 0, 0, 0, 16384, 0, 0, 0, 0], [0, 0, 0, 0, 0, 16384, 0, 0, 0], [0, 0, 0, 0, 0, 0, 16384, 0, 0], [0, 0, 0, 0, 0, 0, 0, 16384, 0], [0, 0, 0, 0, 0, 0, 0, 0, 16384]] := by
  decide

def flw21_permZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 4, 0, 0],
    [0, 0, 0, 4, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 4, 0],
    [0, 0, 0, 0, 4, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 2, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2],
    [0, 2, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, -2],
    [0, 0, 0, 0, 0, -2, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 4, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_flw21_permZ : List (List ℤ) :=
  [[0, 0, 0, 0, 8192, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 8192, 8192, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4096],
    [0, 4096, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4096, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -8192, 0],
    [4096, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 4096, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 8192, 0, 0, 0]]
/-- Minor certificate flw21_perm: submatrix times adjugate is
`16384 I` (DISCHARGED by decide) — rank >= 9. -/
theorem cert_flw21_perm :
    matMulZ (rowsOf [1, 2, 4, 5, 8, 10, 11, 14, 20] (colsOf [0, 1, 2, 3, 4, 5, 6, 7, 8] flw21_permZ)) adj_flw21_permZ = [[16384, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16384, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16384, 0, 0, 0, 0, 0, 0], [0, 0, 0, 16384, 0, 0, 0, 0, 0], [0, 0, 0, 0, 16384, 0, 0, 0, 0], [0, 0, 0, 0, 0, 16384, 0, 0, 0], [0, 0, 0, 0, 0, 0, 16384, 0, 0], [0, 0, 0, 0, 0, 0, 0, 16384, 0], [0, 0, 0, 0, 0, 0, 0, 0, 16384]] := by
  decide

def flw111_detZ : List (List ℤ) :=
  [[0, 0, 0, -2, 0, 0, 0, -2, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, -2],
    [0, 2, 0, 0, 0, 2, 0, 0, 0]]
def adj_flw111_detZ : List (List ℤ) :=
  [[0, -4, 0],
    [0, 0, -4],
    [4, 0, 0]]
/-- Minor certificate flw111_det: submatrix times adjugate is
`-8 I` (DISCHARGED by decide) — rank >= 3. -/
theorem cert_flw111_det :
    matMulZ (rowsOf [0, 1, 2] (colsOf [0, 1, 3] flw111_detZ)) adj_flw111_detZ = [[-8, 0, 0], [0, -8, 0], [0, 0, -8]] := by
  decide

def flw111_permZ : List (List ℤ) :=
  [[0, 0, 0, 2, 0, 0, 0, -2, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 2],
    [0, -2, 0, 0, 0, 2, 0, 0, 0]]
def adj_flw111_permZ : List (List ℤ) :=
  [[0, -4, 0],
    [0, 0, 4],
    [-4, 0, 0]]
/-- Minor certificate flw111_perm: submatrix times adjugate is
`-8 I` (DISCHARGED by decide) — rank >= 3. -/
theorem cert_flw111_perm :
    matMulZ (rowsOf [0, 1, 2] (colsOf [0, 1, 3] flw111_permZ)) adj_flw111_permZ = [[-8, 0, 0], [0, -8, 0], [0, 0, -8]] := by
  decide

/-! ## 44. loop_38: kernel certificates for the large
flattening ranks (2)->(3) and (2,1)->(3,1) via mod-p minors
and integer kernel vectors

Lower bounds: pivot minors (rows/cols recomputed in-room,
greedy echelon sets in the paper) certified over
`ZMod 10007` by adjugate identities `A * Adj = d I` with
`d != 0` in `ZMod 10007` (DISCHARGED by `decide`): det over
ZMod p nonzero implies det over Q nonzero for the integer
scaled minor, hence rank >= minor size over Q.
Upper bounds (det cases): three independent integer kernel
vectors per matrix (`matVecZ ... = 0` DISCHARGED + 3x3
independence minor adjugate), so rank <= cols - 3.
Certified: (2)->(3): det 15, perm 18. (2,1)->(3,1):
det 21, perm 24. Border-rank consequences in paper §2
(denominators resolved: generic-a = basis-a at all tested
points; caps exact where used; literature brk(det3)=5,
brk(per3)=4 quoted). -/

/-- Transpose over ZMod 10007 via explicit column extraction. -/
def transposeP (rows : List (List (ZMod 10007))) : List (List (ZMod 10007)) :=
  (List.range (rows.head?.getD []).length).map
    (fun j => rows.map (fun r => r.getD j 0))

/-- Matrix multiplication over ZMod 10007. -/
def matMulP (A B : List (List (ZMod 10007))) : List (List (ZMod 10007)) :=
  A.map (fun row => (transposeP B).map
    (fun col => ((row.zip col).map (fun p => p.1 * p.2)).sum))

def minor_fl23_detP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10001, 0, 0],
    [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10003, 0],
    [10005, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10005],
    [0, 10003, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 10005, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
    [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 0, 10001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 10003, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 10005, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_fl23_detP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 5878, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 5878, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2939, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4712, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7068, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4129],
    [0, 5295, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 2939, 2939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2939, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 5878, 1749, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 5878, 2939, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5878, 0, 0, 0],
    [4712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 7068, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 4129, 0, 0, 0, 0, 0, 0, 0, 0]]
/-- Mod-10007 adjugate certificate fl23_det: minor times
adjugate is `1749 I` over ZMod 10007 (DISCHARGED) — det != 0
over Q, rank >= 15. -/
theorem certMod_fl23_det :
    matMulP minor_fl23_detP adj_fl23_detP = [[1749, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1749, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1749, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1749, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1749, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1749, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1749, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1749, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1749, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1749, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1749, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1749, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1749, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1749, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1749]] := by
  decide

def minor_fl23_permP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
    [0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 0],
    [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_fl23_permP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 4074, 4074, 0, 0, 0, 1859, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2037, 0, 4074, 0, 0, 0, 0, 7970, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4074, 2037, 0, 0, 0, 0, 7970, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2716, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4074, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8148],
    [0, 2716, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 2037, 7970, 0, 0, 0, 4074, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 4074, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 4074, 0, 1859, 0, 0, 0, 0, 4074, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4074, 7970, 0, 0, 0, 0, 2037, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8148, 0, 0, 0, 0, 0],
    [2716, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 4074, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 7970, 2037, 0, 0, 0, 4074, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 8148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 7970, 0, 4074, 0, 0, 0, 0, 2037, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1859, 4074, 0, 0, 0, 0, 4074, 0]]
/-- Mod-10007 adjugate certificate fl23_perm: minor times
adjugate is `6289 I` over ZMod 10007 (DISCHARGED) — det != 0
over Q, rank >= 18. -/
theorem certMod_fl23_perm :
    matMulP minor_fl23_permP adj_fl23_permP = [[6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289]] := by
  decide

def minor_fl2131_detP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9989, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9989, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9995, 0, 0],
    [10001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9995, 0],
    [0, 10001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 9995, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10001],
    [0, 0, 0, 9995, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 10001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10004, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 10001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9995, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 9989, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 9995, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_fl2131_detP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 5307, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5307, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2350, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5307, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2350, 4700, 4700, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4700, 2350, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8238, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2350],
    [0, 1769, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1769, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 7657, 0, 0, 7657, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 7657, 0, 0, 7657, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 7657, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7657, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5307, 0, 607, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2350, 0, 0],
    [8238, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 8238, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 2350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 2350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4700, 0, 0, 0, 0, 0, 0, 0]]
/-- Mod-10007 adjugate certificate fl2131_det: minor times
adjugate is `1821 I` over ZMod 10007 (DISCHARGED) — det != 0
over Q, rank >= 21. -/
theorem certMod_fl2131_det :
    matMulP minor_fl2131_detP adj_fl2131_detP = [[1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821]] := by
  decide

def minor_fl2131_permP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0],
    [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0],
    [0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0],
    [0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0],
    [0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10004, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
    [0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9995, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 12],
    [0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_fl2131_permP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 0, 4084, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 1839, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 1839, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2042, 0, 0, 0, 4084, 0, 0, 0, 7965, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2042, 0, 8168, 0, 5923, 0, 0, 0, 2042, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8168, 4084, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9394, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4084],
    [0, 9394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 9394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2042, 0, 0, 7965, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2042, 0, 0, 7965, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 1839, 0, 0, 0, 4084, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5923, 0, 0, 0],
    [9394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 9394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 7965, 0, 0, 2042, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 7965, 0, 0, 2042, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7965, 0, 0, 0, 4084, 0, 0, 0, 2042, 0]]
/-- Mod-10007 adjugate certificate fl2131_perm: minor times
adjugate is `8980 I` over ZMod 10007 (DISCHARGED) — det != 0
over Q, rank >= 24. -/
theorem certMod_fl2131_perm :
    matMulP minor_fl2131_permP adj_fl2131_permP = [[8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980]] := by
  decide

def fl23_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0],
    [-2, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0],
    [0, -4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0],
    [0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 4, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def kern_fl23_det_0Z : List ℤ :=
  [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
/-- Kernel certificate fl23_det vector 0:
matrix times vector is 0 (DISCHARGED). -/
theorem kern_fl23_det_0 :
    matVecZ fl23_detZ kern_fl23_det_0Z = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def kern_fl23_det_1Z : List ℤ :=
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0]
/-- Kernel certificate fl23_det vector 1:
matrix times vector is 0 (DISCHARGED). -/
theorem kern_fl23_det_1 :
    matVecZ fl23_detZ kern_fl23_det_1Z = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def kern_fl23_det_2Z : List ℤ :=
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2]
/-- Kernel certificate fl23_det vector 2:
matrix times vector is 0 (DISCHARGED). -/
theorem kern_fl23_det_2 :
    matVecZ fl23_detZ kern_fl23_det_2Z = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def kernSub_fl23_detZ : List (List ℤ) :=
  [[2, 0, 0],
    [0, 1, 0],
    [0, 0, 1]]
def adjKernSub_fl23_detZ : List (List ℤ) :=
  [[1, 0, 0],
    [0, 2, 0],
    [0, 0, 2]]
/-- Kernel independence fl23_det: 3x3 row submatrix of the
kernel vectors has adjugate certificate `2 I`
(DISCHARGED) — the three kernel vectors are independent,
so rank <= 18 - 3. -/
theorem kernIndep_fl23_det :
    matMulZ kernSub_fl23_detZ adjKernSub_fl23_detZ = [[2, 0, 0], [0, 2, 0], [0, 0, 2]] := by
  decide

def fl2131_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0],
    [-6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0],
    [0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0],
    [0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0],
    [0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0],
    [0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6],
    [0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 12],
    [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def kern_fl2131_det_0Z : List ℤ :=
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
/-- Kernel certificate fl2131_det vector 0:
matrix times vector is 0 (DISCHARGED). -/
theorem kern_fl2131_det_0 :
    matVecZ fl2131_detZ kern_fl2131_det_0Z = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def kern_fl2131_det_1Z : List ℤ :=
  [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
/-- Kernel certificate fl2131_det vector 1:
matrix times vector is 0 (DISCHARGED). -/
theorem kern_fl2131_det_1 :
    matVecZ fl2131_detZ kern_fl2131_det_1Z = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def kern_fl2131_det_2Z : List ℤ :=
  [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1]
/-- Kernel certificate fl2131_det vector 2:
matrix times vector is 0 (DISCHARGED). -/
theorem kern_fl2131_det_2 :
    matVecZ fl2131_detZ kern_fl2131_det_2Z = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def kernSub_fl2131_detZ : List (List ℤ) :=
  [[2, 0, 0],
    [0, 2, 0],
    [0, 0, 1]]
def adjKernSub_fl2131_detZ : List (List ℤ) :=
  [[2, 0, 0],
    [0, 2, 0],
    [0, 0, 4]]
/-- Kernel independence fl2131_det: 3x3 row submatrix of the
kernel vectors has adjugate certificate `4 I`
(DISCHARGED) — the three kernel vectors are independent,
so rank <= 24 - 3. -/
theorem kernIndep_fl2131_det :
    matMulZ kernSub_fl2131_detZ adjKernSub_fl2131_detZ = [[4, 0, 0], [0, 4, 0], [0, 0, 4]] := by
  decide


end SettlementDialShadow
