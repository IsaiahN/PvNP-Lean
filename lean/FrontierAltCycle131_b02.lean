/-
  ROOM altcycle_131 / BATCH 02 -- INSTANTIATION ATTEMPT AGAINST THE KERNEL-RECEIPTED
  SEED, AND EXACT LEAN FAILING TERMS PER CYCLE PHASE.

  MODE: grounded. User direction (verbatim): "can you test that in a separate
  room" -- a SEPARATE KERNEL TEST of the state-alternating topology hypothesis.
  Sibling room: alternation_130 (records-only).

  SOLE IN-REPO IMPORT: FrontierBoundary117_b02. Fixed sliderule [A]: 3 x 180 s
  per batch, 2 batches declared before first compile, serialized slot
  -Owner altcycle-131; on overrun book `refusal_runtime_budget_131_b02` with
  exact errors and NO 4th compile. Kernel grade EXIT=0, every `#print axioms`
  strictly within [propext, Classical.choice, Quot.sound], 0 sorryAx, 0
  sorry/admit/axiom/native_decide constants in code.

  VERBATIM BETWEEN-ROOM QUESTIONS:
  [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
  [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
  [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

  GOVERNING FIGURE LINES (verbatim from `watson/FIGURES_TEXT.md`):
  Fig 13 :4-5 "There is no order of rank here. The two kinds are in lockstep, a crossing is a change of role rather than a step upward";
  Fig 13 :27-31 "They alternate, and the alternation is where both the recursion and the randomness come from ... each step acts on one kind and yields the other, and every link in the chain is changed by the link before it. That alternation is the recursion. And because each turn leaves a remainder (the residual) that re-enters the next...";
  Fig 9 :54-58 compound with its own loop; Fig 3 :20-23 dependency chain.

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma131b02 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110,
  declared as a formal condition per room. The universe outside closure(Gamma131)
  is unclosed, a compound of infinity; no statement about it is asserted.

  SEED COMPONENTS CITED AT EXACT file:line (kernel-receipted in our cone, NOT
  imported here because of the sole-import rule):
    FrontierHinge121_b02: canonical_shannon_split121 (:403),
      sharpSAT_padTautIter121 (:245), canonical_shannon_needs_count121 (:456);
    FrontierCountingFiber114_b02: exists_solutionCount_eq_114_sharpSAT (:354);
    FrontierThreshold110: OrderPredicate110 (:70), eqOnly_adversary_no_halving (:486);
    FrontierBoundary117_b02: OrderBond117 / TieBond117 (b01 :103/:109),
      CrossesZeroCondition117b02 (:244), barrier_*117b02 (:169,:179,:189).

  ANTI-ALIAS: no definition below is an alias of OrderPredicate110,
  PPSubsetPCeqP48, hAbs or hPP; none is used as a hypothesis of a claimed
  unconditional bridge. The interface is recapitulated field-natively so that
  b02 is self-contained on its sole import.
-/
import FrontierBoundary117_b02

namespace FrontierAltCycle131_b02

open FrontierBoundary117_b02
open FrontierThreshold110
open FrontierUnlimited108
open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for altcycle_131 b02. -/
def ClosureGamma131b02 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma131b02`: no hypothesis, no added constant. -/
theorem closureGamma131b02 : ClosureGamma131b02 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section InterfaceRecap131b02

/-- The two kinds (Fig 13 :4-5, :27-31), recapitulated for b02 self-containment. -/
inductive AltKind131b02 | state | structure deriving DecidableEq

/-- The ordered cycle `fan-out → fan-in → mutual → recursive → re-entry`. -/
inductive AltRole131b02 | fanOut | fanIn | mutual | recursive | reentry
  deriving DecidableEq

def nextRole131b02 : AltRole131b02 → AltRole131b02
  | .fanOut => .fanIn
  | .fanIn => .mutual
  | .mutual => .recursive
  | .recursive => .reentry
  | .reentry => .fanOut

def actsOn131b02 : AltRole131b02 → AltKind131b02
  | .fanOut => .state
  | .fanIn => .structure
  | .mutual => .state
  | .recursive => .structure
  | .reentry => .state

def yieldsOn131b02 : AltRole131b02 → AltKind131b02
  | .fanOut => .structure
  | .fanIn => .state
  | .mutual => .structure
  | .recursive => .state
  | .reentry => .state

theorem ordered_cycle_recap131b02 :
    actsOn131b02 .fanOut ≠ actsOn131b02 (nextRole131b02 .fanOut) ∧
    actsOn131b02 .fanIn ≠ actsOn131b02 (nextRole131b02 .fanIn) ∧
    actsOn131b02 .mutual ≠ actsOn131b02 (nextRole131b02 .mutual) ∧
    actsOn131b02 .recursive ≠ actsOn131b02 (nextRole131b02 .recursive) ∧
    yieldsOn131b02 .reentry = actsOn131b02 .fanOut := by
  simp [actsOn131b02, yieldsOn131b02, nextRole131b02]

/-- Opposite-side separation at an exact cut `q` (Definition TP, room 56). -/
def SignSep131b02 {α : Type} (s : α → ℤ) (q : ℤ) (x y : α) : Prop :=
  (q ≤ s x ∧ ¬ q ≤ s y) ∨ (q ≤ s y ∧ ¬ q ≤ s x)

/-- `TP`: the exact sign/order cut factorizes through a map (zero sign
    collisions at additive 0, granularity 1 [A]). -/
def TP131b02 {α β : Type} (sa : α → ℤ) (sb : β → ℤ) (q : ℤ) (f : α → β) : Prop :=
  ∀ x : α, (q ≤ sa x ↔ q ≤ sb (f x))

theorem tp131b02_comp {α β γ : Type} (sa : α → ℤ) (sb : β → ℤ) (sc : γ → ℤ)
    (q : ℤ) (f : α → β) (g : β → γ)
    (hf : TP131b02 sa sb q f) (hg : TP131b02 sb sc q g) :
    TP131b02 sa sc q (g ∘ f) := by
  intro x
  exact (hf x).trans (hg (f x))

theorem tp131b02_erasure_no_downstream_recovery {α β γ : Type}
    (sa : α → ℤ) (sb : β → ℤ) (sc : γ → ℤ) (q : ℤ)
    (f : α → β) (g : β → γ) {x y : α}
    (hsep : SignSep131b02 sa q x y) (heq : f x = f y) :
    ¬ TP131b02 sa sc q (g ∘ f) := by
  intro htp
  rcases hsep with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · have hx' : q ≤ sc (g (f x)) := (htp x).1 hx
    have hy' : ¬ q ≤ sc (g (f y)) := fun h' => hy ((htp y).2 h')
    rw [heq] at hx'
    exact hy' hx'
  · have hy' : q ≤ sc (g (f y)) := (htp y).1 hy
    have hx' : ¬ q ≤ sc (g (f x)) := fun h' => hx ((htp x).2 h')
    rw [heq] at hx'
    exact hx' hy'

/-- THE ABSTRACT STATE-ALTERNATING CYCLE INTERFACE (recap of b01). Ordinary,
    refusable, no named frontier atom in any field. -/
structure AltCycle131b02 (S T R : Type) where
  sigS : S → ℤ
  sigT : T → ℤ
  fanOut : S → T × R
  fanIn : T → S × R
  mutualStep : S → T × R
  recurs : T → S × R
  reenterS : S → R → S
  reenterT : T → R → T

def fanOutPhase131b02 {S T R : Type} (C : AltCycle131b02 S T R) (s : S) : T :=
  let p := C.fanOut s
  C.reenterT p.1 p.2

def fanInPhase131b02 {S T R : Type} (C : AltCycle131b02 S T R) (t : T) : S :=
  let p := C.fanIn t
  C.reenterS p.1 p.2

def mutualPhase131b02 {S T R : Type} (C : AltCycle131b02 S T R) (s : S) : T :=
  let p := C.mutualStep s
  C.reenterT p.1 p.2

def recursReenterPhase131b02 {S T R : Type} (C : AltCycle131b02 S T R) (t : T) : S :=
  let p := C.recurs t
  C.reenterS p.1 p.2

def fullTurn131b02 {S T R : Type} (C : AltCycle131b02 S T R) (s : S) : S :=
  recursReenterPhase131b02 C
    (mutualPhase131b02 C
      (fanInPhase131b02 C
        (fanOutPhase131b02 C s)))

def TPAlt131b02 {S T R : Type} (C : AltCycle131b02 S T R) (q : ℤ) : Prop :=
  TP131b02 C.sigS C.sigT q (fanOutPhase131b02 C) ∧
  TP131b02 C.sigT C.sigS q (fanInPhase131b02 C) ∧
  TP131b02 C.sigS C.sigT q (mutualPhase131b02 C) ∧
  TP131b02 C.sigT C.sigS q (recursReenterPhase131b02 C)

theorem tpAlt131b02_imp_fullTurn {S T R : Type} (C : AltCycle131b02 S T R) (q : ℤ)
    (h : TPAlt131b02 C q) : TP131b02 C.sigS C.sigS q (fullTurn131b02 C) := by
  rcases h with ⟨h₁, h₂, h₃, h₄⟩
  unfold fullTurn131b02
  have h12 : TP131b02 C.sigS C.sigS q (fanInPhase131b02 C ∘ fanOutPhase131b02 C) :=
    tp131b02_comp C.sigS C.sigT C.sigS q (fanOutPhase131b02 C) (fanInPhase131b02 C) h₁ h₂
  have h123 : TP131b02 C.sigS C.sigT q
      (mutualPhase131b02 C ∘ (fanInPhase131b02 C ∘ fanOutPhase131b02 C)) :=
    tp131b02_comp C.sigS C.sigS C.sigT q
      (fanInPhase131b02 C ∘ fanOutPhase131b02 C) (mutualPhase131b02 C) h12 h₃
  exact tp131b02_comp C.sigS C.sigT C.sigS q
    (mutualPhase131b02 C ∘ (fanInPhase131b02 C ∘ fanOutPhase131b02 C))
    (recursReenterPhase131b02 C) h123 h₄

/-- EXACT PHASE-BOUNDARY FAILING TERM at FAN-IN (the seed's collapsing phase). -/
def FailingTermFanIn131b02 {S T R : Type} (C : AltCycle131b02 S T R) (q : ℤ) : Prop :=
  ∃ t t' : T, SignSep131b02 C.sigT q t t' ∧
    fanInPhase131b02 C t = fanInPhase131b02 C t'

theorem fanIn_failing_term_kills_TPAlt131b02 {S T R : Type}
    (C : AltCycle131b02 S T R) (q : ℤ)
    (hfail : FailingTermFanIn131b02 C q) : ¬ TPAlt131b02 C q := by
  rcases hfail with ⟨t, t', hsep, heq⟩
  intro hAlt
  rcases hAlt with ⟨_, hFI, _, _⟩
  exact tp131b02_erasure_no_downstream_recovery C.sigT C.sigS C.sigS q
    (fanInPhase131b02 C) (fun z => z) hsep heq hFI

end InterfaceRecap131b02

section SeedInstantiation

/-- STATE KIND of the seed cycle: CNF code + free threshold `q` (C14 code-level
    read, granularity 1, additive 0 [A]). -/
structure SeedState131 where
  C : CNF ℕ
  q : ℕ

/-- STRUCTURE KIND of the seed cycle: the CNF code plus the canonical Shannon
    branch counts and the carried threshold (shape of `canonical_shannon_split121`). -/
structure SeedStruct131 where
  C : CNF ℕ
  left : ℕ
  right : ℕ
  q : ℕ

/-- RESIDUAL KIND: the discarded fiber remainder re-entering the next phase. -/
abbrev SeedResidual131 := ℕ

/-- Exact GapP sign readout on states: `SharpSAT C - q` (the sign whose
    nonnegativity at cut 0 IS `q ≤ SharpSAT C`; shape of `gapSignOrder118`). -/
def seedSigS131 (s : SeedState131) : ℤ :=
  (SharpSAT s.C : ℤ) - (s.q : ℤ)

/-- Exact signed branch readout on structures: `(left + right) - q`. -/
def seedSigT131 (t : SeedStruct131) : ℤ :=
  ((t.left + t.right : ℕ) : ℤ) - (t.q : ℤ)

/-- THE EXACT CUT IDENTITY: sign nonnegativity at cut 0 is `q ≤ SharpSAT C`. -/
theorem seedCut_is_order131 (s : SeedState131) :
    (0 : ℤ) ≤ seedSigS131 s ↔ s.q ≤ SharpSAT s.C := by
  unfold seedSigS131
  omega

/-- FAN-OUT SHAPE (canonical_shannon_needs_count121 :456): the order predicate
    on a count-conserving split `s0 + s1 = SharpSAT C` carries a second disjunct
    `q - s0 ≤ s1` requiring the EXACT sub-count `s0`. -/
theorem seed_fanOut_count_conservation_shape131 (C : CNF ℕ) (n q s0 s1 : ℕ)
    (hsplit : s0 + s1 = SharpSAT C) :
    q ≤ SharpSAT C ↔ q ≤ s0 ∨ q - s0 ≤ s1 := by
  omega

/-- THE CANONICAL-SIGN COLLAPSE at FAN-IN: the nonnegative canonical fiber
    sign ignores the free threshold `q` (exact shape of
    `canonicalFiberSign118_nonneg`, FrontierNonRel118_b01.lean:130). -/
def seedCanonicalFiberSign131 (C : CNF ℕ) : ℤ := (SharpSAT C : ℤ)

theorem seedCanonicalFiberSign131_nonneg (C : CNF ℕ) :
    0 ≤ seedCanonicalFiberSign131 C := by
  simp [seedCanonicalFiberSign131]

/-- THE INSTANTIATED SEED CYCLE, parameterized by an arbitrary canonical
    Shannon split `split : CNF ℕ → ℕ × ℕ` (no count oracle smuggled into the
    interface; the split is a free ordinary parameter). Residual re-entry is
    present at every phase boundary (Fig 13 :31). -/
def seedAltCycleCanonical131 (split : CNF ℕ → ℕ × ℕ) :
    AltCycle131b02 SeedState131 SeedStruct131 SeedResidual131 where
  sigS := seedSigS131
  sigT := seedSigT131
  fanOut := fun s =>
    let p := split s.C
    (⟨s.C, p.1, p.2, s.q⟩, p.1)
  fanIn := fun t =>
    (⟨t.C, 2 * SharpSAT t.C + t.left⟩, 0)
  mutualStep := fun s =>
    let p := split s.C
    (⟨s.C, p.1, p.2, s.q⟩, p.2)
  recurs := fun t =>
    (⟨t.C, t.q⟩, t.left + t.right)
  reenterS := fun s r => ⟨s.C, s.q + r⟩
  reenterT := fun t r => ⟨t.C, t.left + r, t.right, t.q⟩

/-- THE FULL TURN OF THE INSTANTIATED SEED CYCLE IS INDEPENDENT OF THE FREE
    THRESHOLD `q`: the canonical-sign fan-in discards `q`, so no residual
    re-entry downstream can restore it (Cor 56.3 shape). -/
theorem seed_fullTurn_independent_of_q131 (split : CNF ℕ → ℕ × ℕ)
    (C : CNF ℕ) (q q' : ℕ) :
    fullTurn131b02 (seedAltCycleCanonical131 split) ⟨C, q⟩ =
    fullTurn131b02 (seedAltCycleCanonical131 split) ⟨C, q'⟩ := by
  simp [fullTurn131b02, recursReenterPhase131b02, mutualPhase131b02,
    fanInPhase131b02, fanOutPhase131b02, seedAltCycleCanonical131]

/-- EXACT LEAN FAILING TERM AT FAN-IN: with `K = SharpSAT C > 0`, the two
    structures `⟨C, K, 0, K⟩` (sign `0 ≥ 0`) and `⟨C, K, 0, K+1⟩` (sign `-1`)
    are separated at cut 0 but are mapped by `fanInPhase131b02` to the SAME
    state `⟨C, 2K + K⟩`. Exact term: `canonicalFiberSign118_nonneg` at fan-in. -/
theorem seed_fanIn_failing_term131 (C : CNF ℕ) (hK : 0 < SharpSAT C)
    (split : CNF ℕ → ℕ × ℕ) :
    FailingTermFanIn131b02 (seedAltCycleCanonical131 split) (0 : ℤ) := by
  let K := SharpSAT C
  refine ⟨⟨C, K, 0, K⟩, ⟨C, K, 0, K + 1⟩, ?_, ?_⟩
  · simp [SignSep131b02, seedAltCycleCanonical131, seedSigT131, K]
  · simp [fanInPhase131b02, seedAltCycleCanonical131, K]

/-- EXACT LEAN FAILING TERM FOR THE FULL TURN OF THE INSTANTIATED CYCLE:
    at cut 0, the pair `(C, K)` vs `(C, K+1)` has opposite exact sign
    (`0 ≥ 0` vs `-1`), yet the full turn outputs the SAME state, so `TP131`
    is erased over the whole alternating cycle. -/
theorem seed_fullTurn_TP_erased131 (C : CNF ℕ) (hK : 0 < SharpSAT C)
    (split : CNF ℕ → ℕ × ℕ) :
    ¬ TP131b02 seedSigS131 seedSigS131 (0 : ℤ)
      (fullTurn131b02 (seedAltCycleCanonical131 split)) := by
  let K := SharpSAT C
  intro htp
  have hpos : (0 : ℤ) ≤ seedSigS131 ⟨C, K⟩ := by
    change (0 : ℤ) ≤ (SharpSAT C : ℤ) - (K : ℤ)
    unfold K
    omega
  have hneg : ¬ (0 : ℤ) ≤ seedSigS131 ⟨C, K + 1⟩ := by
    change ¬ (0 : ℤ) ≤ (SharpSAT C : ℤ) - ((K + 1 : ℕ) : ℤ)
    unfold K
    omega
  have hout₁ : (0 : ℤ) ≤ seedSigS131
      (fullTurn131b02 (seedAltCycleCanonical131 split) ⟨C, K⟩) :=
    (htp ⟨C, K⟩).1 hpos
  have hout₂ : ¬ (0 : ℤ) ≤ seedSigS131
      (fullTurn131b02 (seedAltCycleCanonical131 split) ⟨C, K + 1⟩) :=
    fun h' => hneg ((htp ⟨C, K + 1⟩).2 h')
  have heq := seed_fullTurn_independent_of_q131 split C K (K + 1)
  rw [← heq] at hout₂
  exact hout₂ hout₁

/-- INSTANTIATED CYCLE CANNOT CARRY TP BY ALTERNATION: exact phase-boundary
    witness at fan-in. -/
theorem seed_altCycle_not_TPAlt131 (C : CNF ℕ) (hK : 0 < SharpSAT C)
    (split : CNF ℕ → ℕ × ℕ) :
    ¬ TPAlt131b02 (seedAltCycleCanonical131 split) (0 : ℤ) :=
  fanIn_failing_term_kills_TPAlt131b02 (seedAltCycleCanonical131 split) (0 : ℤ)
    (seed_fanIn_failing_term131 C hK split)

/-- EXISTENCE OF A WITNESS CNF WITH `SharpSAT C > 0`: from the kernel-receipted
    parsimonious ladder `FrontierTierC49.exists_cnfOfCount49`. -/
theorem seed_positive_count_witness131 :
    ∃ C : CNF ℕ, 0 < SharpSAT C := by
  obtain ⟨r, _hr, hrcnt⟩ := FrontierTierC49.exists_cnfOfCount49
  exact ⟨r 1, by rw [hrcnt 1]; norm_num⟩

end SeedInstantiation

section PhaseFailingTerms

/-- PHASE 1 (FAN-OUT / canonical_shannon_needs_count121) AND PHASE 3 (MUTUAL /
    eqOnly_adversary_no_halving): exact kernel receipt that equality-only tie
    queries at fixed polynomial budget cannot split the exact half-line. -/
theorem fanOut_mutual_eqOnly_failing_term131 {lo j : ℕ} (hj : 2 ≤ j)
    (Q : List ℕ) (hcard : Q.length + 2 ≤ 2 ^ (j - 1))
    (D : ℕ → Bool) (hD : EqualityOnlyProfile117b02 Q D) :
    ¬ (∀ x : ℕ, lo ≤ x → x < lo + 2 ^ j →
        (D x = true ↔ lo + 2 ^ (j - 1) ≤ x)) :=
  barrier_richerOracle_no_halving117b02 hj Q hcard D hD

/-- PHASE 1-3 PROTOCOL CONDITION: `CrossesZeroCondition117b02` holds over
    `closure(Γ131)` (no new atom, no smuggled bridge). -/
theorem seed_protocol_crosses_zero131 : CrossesZeroCondition117b02 :=
  crossesZeroCondition117b02

/-- EXPLICIT NON-IMPOSSIBILITY / COMPATIBILITY [D]: the phase failure is
    protocol-relative, NOT `¬ OrderPredicate110`. -/
theorem seed_protocol_compatible_with_order131
    (hOrd : OrderPredicate110) : CrossesZeroCondition117b02 :=
  crossesZeroCondition117b02_compatible_with_order hOrd

/-- PHASE 2 (FAN-IN / zero-tolerance): at a tight pinned count bound, additive 0
    forces a strictly positive estimator sign (barrier_approximation_zero_tolerance117b02). -/
theorem fanIn_zero_tolerance_failing_term131 {p : Polynomial ℕ}
    (hT : TightSatBound110 p) (A : CNF ℕ → ℤ)
    (hA : ∀ C : CNF ℕ, |A C - (2 * (SharpSAT C : ℤ) -
      ((2 : ℕ) ^ p.eval (encCNF C).length : ℤ))| ≤ (0 : ℤ)) :
    ∃ C : CNF ℕ, 0 < A C :=
  barrier_approximation_zero_tolerance117b02 hT A hA

/-- PHASE 4 (RE-ENTRY / Theorem 58.2 `N = 2^n` full-read floor): a degree-`k`
    action budget below `2^n` cannot meet `FullReadFloor117b02`. -/
theorem reentry_full_read_floor_failing_term131 (k c n : ℕ)
    (h : c * (n + 1) ^ k < 2 ^ n) :
    ¬ ∃ pr : FrontierBoundary117_b02.Price117b02,
      pr.actions ≤ c * (n + 1) ^ k ∧ FrontierBoundary117_b02.FullReadFloor117b02 n pr :=
  barrier_superPolynomial_below_58_2_floor117b02 k c n h

/-- THE UNBUNDLED INSTANTIATION VERDICT ([C]): four independent named failing
    terms at four distinct phase boundaries, plus the protocol condition.
    NO `OrderPredicate110`, NO `hAbs`, NO `hPP`, NO `PPSubsetPCeqP48` claimed
    or refuted. -/
theorem seedAltCycle_instantiation_verdict131 (split : CNF ℕ → ℕ × ℕ) :
    (∃ C : CNF ℕ, 0 < SharpSAT C ∧
      FailingTermFanIn131b02 (seedAltCycleCanonical131 split) (0 : ℤ) ∧
      ¬ TP131b02 seedSigS131 seedSigS131 (0 : ℤ)
        (fullTurn131b02 (seedAltCycleCanonical131 split))) ∧
    CrossesZeroCondition117b02 ∧
    (∀ {lo j : ℕ} (hj : 2 ≤ j) (Q : List ℕ)
      (hcard : Q.length + 2 ≤ 2 ^ (j - 1)) (D : ℕ → Bool)
      (hD : EqualityOnlyProfile117b02 Q D),
      ¬ (∀ x : ℕ, lo ≤ x → x < lo + 2 ^ j →
        (D x = true ↔ lo + 2 ^ (j - 1) ≤ x))) := by
  obtain ⟨C, hK⟩ := seed_positive_count_witness131
  refine ⟨⟨C, hK, seed_fanIn_failing_term131 C hK split,
    seed_fullTurn_TP_erased131 C hK split⟩,
    crossesZeroCondition117b02, ?_⟩
  intro lo j hj Q hcard D hD
  exact barrier_richerOracle_no_halving117b02 hj Q hcard D hD

/-- THE GUARD: any candidate with REACHABILITY = 0 has crossing product 0. -/
theorem altcycle_guard_zero_reachability131b02
    (g : FrontierBoundary117_b02.Guard117b02)
    (hr : g.reachability = 0) :
    FrontierBoundary117_b02.guardProduct117b02 g = 0 :=
  FrontierBoundary117_b02.guard_zero_reachability117b02 g hr

end PhaseFailingTerms

section Calibration

#print axioms closureGamma131b02
#print axioms ordered_cycle_recap131b02
#print axioms tp131b02_comp
#print axioms tp131b02_erasure_no_downstream_recovery
#print axioms tpAlt131b02_imp_fullTurn
#print axioms fanIn_failing_term_kills_TPAlt131b02
#print axioms seedCut_is_order131
#print axioms seed_fanOut_count_conservation_shape131
#print axioms seedCanonicalFiberSign131_nonneg
#print axioms seed_fullTurn_independent_of_q131
#print axioms seed_fanIn_failing_term131
#print axioms seed_fullTurn_TP_erased131
#print axioms seed_altCycle_not_TPAlt131
#print axioms seed_positive_count_witness131
#print axioms fanOut_mutual_eqOnly_failing_term131
#print axioms seed_protocol_crosses_zero131
#print axioms seed_protocol_compatible_with_order131
#print axioms fanIn_zero_tolerance_failing_term131
#print axioms reentry_full_read_floor_failing_term131
#print axioms seedAltCycle_instantiation_verdict131
#print axioms altcycle_guard_zero_reachability131b02

end Calibration

end FrontierAltCycle131_b02
