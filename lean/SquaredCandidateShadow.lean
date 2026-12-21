import SlotIIAtom

/-!
# Squared-clock candidate instances (design/shadow only)

Candidate instances of `TMBetaBarrierSlot` (SlotIIAtom section
36) at the two squared combined clocks, mirroring
`candidateN2Beta` (natural clock) field by field:

- `candidateSq1Beta`: beta p = (codeSize p.1 + p.2 + 1)^2,
  false-set {(0,1), (9,2)}, f = (0,1). The gap point (9,2) is
  the squared clock-3 gap: empty-unattainable over the finite
  representations s+x+1=3 (kernel case analysis below),
  oracle-attained by rfind' query under the delta-at-0 oracle.
  Bounded violators at N = 12.
- `candidateSq0Beta`: beta p = (codeSize p.1 + p.2)^2,
  false-set {(0,1), (4,2)}, f = (0,1). Gap point (4,2):
  empty-unattainable over s+x=2 (kernel cases), oracle-attained
  by rfind' query under delta-at-0. Bounded violators at N = 7.

Both are kernel (standard trio, see #print axioms): no native
decide anywhere in this file. Labelling: CANDIDATE-COMPLETE
variant / FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-sq* premise:
the beta sentences above), following loop_labelling_03's
convention for the candidateN2Beta precedent. No claim about
P vs NP, no circuit lower bound, no filler claim beyond the
labelling.
-/

namespace SquaredCandidateShadow

open SlotIIAtom

/-- Syntactic code size (replayed from SlotIIAtom section 36
`codeSize`, attribution there). -/
def codeSizeSq : OCode → Nat
  | .zero => 1
  | .succ => 1
  | .left => 1
  | .right => 1
  | .query => 1
  | .pair cf cg => 1 + codeSizeSq cf + codeSizeSq cg
  | .comp cf cg => 1 + codeSizeSq cf + codeSizeSq cg
  | .prec cf cg => 1 + codeSizeSq cf + codeSizeSq cg
  | .rfind' cf => 1 + codeSizeSq cf

theorem codeSizeSq_pos : ∀ c, 1 ≤ codeSizeSq c := by
  intro c
  cases c <;> simp [codeSizeSq] <;> omega

def betaSq1 : OCode × Nat → Nat := fun p => (codeSizeSq p.1 + p.2 + 1) ^ 2

def betaSq0 : OCode × Nat → Nat := fun p => (codeSizeSq p.1 + p.2) ^ 2

def oracleCostSq (beta : OCode × Nat → Nat) (O : (OCode × Nat) → Bool)
    (p : OCode × Nat) : Cost :=
  tmCost (fun n => O (OCode.query, n)) (beta p) p.1 p.2

def algCostSq (beta : OCode × Nat → Nat) (At : (OCode × Nat) → Int)
    (p : OCode × Nat) : Cost :=
  match AEvalnQ (fun n => At (OCode.query, n)) (beta p) p.1 p.2 with
  | some (_y, q) => (beta p, q)
  | none => (beta p, 0)

theorem algCostSq_bool (beta : OCode × Nat → Nat)
    (O : (OCode × Nat) → Bool) (p : OCode × Nat) :
    algCostSq beta (fun a => if O a then (1 : Int) else 0) p
      = oracleCostSq beta O p := by
  unfold algCostSq oracleCostSq tmCost
  rw [AEvalnQ_bool_embed]
  rfl

/-- Algebraic pattern for breakAlg: 2 at the first query point. -/
def AtSq : (OCode × Nat) → Int :=
  fun a => if a = (OCode.query, 0) then 2 else 0

theorem AtSq_ne_one (a : OCode × Nat) (h : AtSq a = 0 ∨ AtSq a = 1) :
    AtSq a = 0 := by
  by_cases hq : a = (OCode.query, 0)
  · subst hq
    simp [AtSq] at h
  · simp [AtSq, hq]

theorem betaSq1_ge : ∀ p, 4 ≤ betaSq1 p := by
  intro p
  have h1 : 2 ≤ codeSizeSq p.1 + p.2 + 1 := by
    have := codeSizeSq_pos p.1
    omega
  calc (4 : Nat) = 2 ^ 2 := by norm_num
    _ ≤ betaSq1 p := by
      unfold betaSq1
      exact Nat.pow_le_pow_left h1 2

theorem betaSq0_ge : ∀ p, 1 ≤ betaSq0 p := by
  intro p
  unfold betaSq0
  have h1 : 1 ≤ codeSizeSq p.1 + p.2 := by
    have := codeSizeSq_pos p.1
    omega
  calc (1 : Nat) = 1 ^ 2 := by norm_num
    _ ≤ (codeSizeSq p.1 + p.2) ^ 2 := Nat.pow_le_pow_left h1 2

theorem sq1_of_beta_eq_nine {c : OCode} {x : Nat}
    (h : betaSq1 (c, x) = 9) : codeSizeSq c + x + 1 = 3 := by
  have h2 : (codeSizeSq c + x + 1) ^ 2 = 3 ^ 2 := h
  have hle : codeSizeSq c + x + 1 ≤ 3 := by
    by_contra hcon
    have h4 : 4 ≤ codeSizeSq c + x + 1 := by omega
    have hsq : 4 * 4 ≤ (codeSizeSq c + x + 1) * (codeSizeSq c + x + 1) :=
      Nat.mul_le_mul h4 h4
    rw [pow_two] at h2
    omega
  have hge : 3 ≤ codeSizeSq c + x + 1 := by
    by_contra hcon
    have h2' : codeSizeSq c + x + 1 ≤ 2 := by omega
    have hsq : (codeSizeSq c + x + 1) * (codeSizeSq c + x + 1) ≤ 2 * 2 :=
      Nat.mul_le_mul h2' h2'
    rw [pow_two] at h2
    omega
  omega

theorem sq0_of_beta_eq_four {c : OCode} {x : Nat}
    (h : betaSq0 (c, x) = 4) : codeSizeSq c + x = 2 := by
  have h2 : (codeSizeSq c + x) ^ 2 = 2 ^ 2 := h
  have hle : codeSizeSq c + x ≤ 2 := by
    by_contra hcon
    have h3 : 3 ≤ codeSizeSq c + x := by omega
    have hsq : 3 * 3 ≤ (codeSizeSq c + x) * (codeSizeSq c + x) :=
      Nat.mul_le_mul h3 h3
    rw [pow_two] at h2
    omega
  have hge : 2 ≤ codeSizeSq c + x := by
    by_contra hcon
    have h1 : codeSizeSq c + x ≤ 1 := by omega
    have hsq : (codeSizeSq c + x) * (codeSizeSq c + x) ≤ 1 * 1 :=
      Nat.mul_le_mul h1 h1
    rw [pow_two] at h2
    omega
  omega

/-- Empty gap at sq1 clock value 9: no code of size s with
s+x+1=3 attains 2 empty queries at fuel 9 (finite cases:
size 1 at x=1 has at most 1 query; size 2 at x=0 is
rfind' of a leaf, at most 1 empty query before stopping or
exhausting). -/
theorem sq1_gap_empty_ne {c : OCode} {x : Nat} (h : betaSq1 (c, x) = 9) :
    tmCost (fun _ => false) 9 c x ≠ (9, 2) := by
  have hsx := sq1_of_beta_eq_nine h
  have hspos := codeSizeSq_pos c
  cases c with
  | zero =>
    have hx : x = 1 := by simp [codeSizeSq] at hsx; omega
    subst hx
    simp [tmCost, OEvalnQ]
  | succ =>
    have hx : x = 1 := by simp [codeSizeSq] at hsx; omega
    subst hx
    simp [tmCost, OEvalnQ]
  | left =>
    have hx : x = 1 := by simp [codeSizeSq] at hsx; omega
    subst hx
    have hv : (1 : Nat).unpair.1 = 0 := by
      rw [show (1 : Nat) = Nat.pair 0 1 from by decide, Nat.unpair_pair]
    simp [tmCost, OEvalnQ, hv]
  | right =>
    have hx : x = 1 := by simp [codeSizeSq] at hsx; omega
    subst hx
    have hv : (1 : Nat).unpair.2 = 1 := by
      rw [show (1 : Nat) = Nat.pair 0 1 from by decide, Nat.unpair_pair]
      rfl
    simp [tmCost, OEvalnQ, hv]
  | query =>
    have hx : x = 1 := by simp [codeSizeSq] at hsx; omega
    subst hx
    simp [tmCost, OEvalnQ]
  | pair cf cg =>
    simp [codeSizeSq] at hsx
    have h1 := codeSizeSq_pos cf
    have h2 := codeSizeSq_pos cg
    omega
  | comp cf cg =>
    simp [codeSizeSq] at hsx
    have h1 := codeSizeSq_pos cf
    have h2 := codeSizeSq_pos cg
    omega
  | prec cf cg =>
    simp [codeSizeSq] at hsx
    have h1 := codeSizeSq_pos cf
    have h2 := codeSizeSq_pos cg
    omega
  | rfind' cf =>
    have hcf : codeSizeSq cf = 1 := by
      have hpos := codeSizeSq_pos cf
      simp [codeSizeSq] at hsx
      omega
    have hx : x = 0 := by
      simp [codeSizeSq] at hsx
      omega
    subst hx
    cases cf with
    | zero =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | succ =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      have hp1 : Nat.pair 0 1 = 1 := by decide
      have hp2 : Nat.pair 0 2 = 4 := by decide
      have hp3 : Nat.pair 0 3 = 9 := by decide
      have hv1 : (1 : Nat).unpair = (0, 1) := by
        conv_lhs => rw [show (1 : Nat) = Nat.pair 0 1 from by decide]
        rw [Nat.unpair_pair]
      have hv4 : (4 : Nat).unpair = (0, 2) := by
        conv_lhs => rw [show (4 : Nat) = Nat.pair 0 2 from by decide]
        rw [Nat.unpair_pair]
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0, hp1, hp2, hp3, hv1, hv4]
    | left =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | right =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | query =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | pair cf cg =>
      simp [codeSizeSq] at hcf
      have h1 := codeSizeSq_pos cf
      have h2 := codeSizeSq_pos cg
      omega
    | comp cf cg =>
      simp [codeSizeSq] at hcf
      have h1 := codeSizeSq_pos cf
      have h2 := codeSizeSq_pos cg
      omega
    | prec cf cg =>
      simp [codeSizeSq] at hcf
      have h1 := codeSizeSq_pos cf
      have h2 := codeSizeSq_pos cg
      omega
    | rfind' cf =>
      simp [codeSizeSq] at hcf
      have h1 := codeSizeSq_pos cf
      omega

theorem sq0_gap_empty_ne {c : OCode} {x : Nat} (h : betaSq0 (c, x) = 4) :
    tmCost (fun _ => false) 4 c x ≠ (4, 2) := by
  have hsx := sq0_of_beta_eq_four h
  have hspos := codeSizeSq_pos c
  cases c with
  | zero =>
    have hx : x = 1 := by simp [codeSizeSq] at hsx; omega
    subst hx
    simp [tmCost, OEvalnQ]
  | succ =>
    have hx : x = 1 := by simp [codeSizeSq] at hsx; omega
    subst hx
    simp [tmCost, OEvalnQ]
  | left =>
    have hx : x = 1 := by simp [codeSizeSq] at hsx; omega
    subst hx
    have hv : (1 : Nat).unpair.1 = 0 := by
      rw [show (1 : Nat) = Nat.pair 0 1 from by decide, Nat.unpair_pair]
    simp [tmCost, OEvalnQ, hv]
  | right =>
    have hx : x = 1 := by simp [codeSizeSq] at hsx; omega
    subst hx
    have hv : (1 : Nat).unpair.2 = 1 := by
      rw [show (1 : Nat) = Nat.pair 0 1 from by decide, Nat.unpair_pair]
      rfl
    simp [tmCost, OEvalnQ, hv]
  | query =>
    have hx : x = 1 := by simp [codeSizeSq] at hsx; omega
    subst hx
    simp [tmCost, OEvalnQ]
  | pair cf cg =>
    simp [codeSizeSq] at hsx
    have h1 := codeSizeSq_pos cf
    have h2 := codeSizeSq_pos cg
    omega
  | comp cf cg =>
    simp [codeSizeSq] at hsx
    have h1 := codeSizeSq_pos cf
    have h2 := codeSizeSq_pos cg
    omega
  | prec cf cg =>
    simp [codeSizeSq] at hsx
    have h1 := codeSizeSq_pos cf
    have h2 := codeSizeSq_pos cg
    omega
  | rfind' cf =>
    have hcf : codeSizeSq cf = 1 := by
      have hpos := codeSizeSq_pos cf
      simp [codeSizeSq] at hsx
      omega
    have hx : x = 0 := by
      simp [codeSizeSq] at hsx
      omega
    subst hx
    cases cf with
    | zero =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | succ =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      have hp1 : Nat.pair 0 1 = 1 := by decide
      have hp2 : Nat.pair 0 2 = 4 := by decide
      have hp3 : Nat.pair 0 3 = 9 := by decide
      have hv1 : (1 : Nat).unpair = (0, 1) := by
        conv_lhs => rw [show (1 : Nat) = Nat.pair 0 1 from by decide]
        rw [Nat.unpair_pair]
      have hv4 : (4 : Nat).unpair = (0, 2) := by
        conv_lhs => rw [show (4 : Nat) = Nat.pair 0 2 from by decide]
        rw [Nat.unpair_pair]
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0, hp1, hp2, hp3, hv1, hv4]
    | left =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | right =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | query =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | pair cf cg =>
      simp [codeSizeSq] at hcf
      have h1 := codeSizeSq_pos cf
      have h2 := codeSizeSq_pos cg
      omega
    | comp cf cg =>
      simp [codeSizeSq] at hcf
      have h1 := codeSizeSq_pos cf
      have h2 := codeSizeSq_pos cg
      omega
    | prec cf cg =>
      simp [codeSizeSq] at hcf
      have h1 := codeSizeSq_pos cf
      have h2 := codeSizeSq_pos cg
      omega
    | rfind' cf =>
      simp [codeSizeSq] at hcf
      have h1 := codeSizeSq_pos cf
      omega

theorem sq1_oracle_witness :
    tmCost (fun n => decide (n = 0)) 9 (.rfind' .query) 0 = (9, 2) := by
  have hp0 : Nat.pair 0 0 = 0 := by decide
  have hp1 : Nat.pair 0 1 = 1 := by decide
  simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0, hp1]

theorem sq0_oracle_witness :
    tmCost (fun n => decide (n = 0)) 4 (.rfind' .query) 0 = (4, 2) := by
  have hp0 : Nat.pair 0 0 = 0 := by decide
  have hp1 : Nat.pair 0 1 = 1 := by decide
  simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0, hp1]

theorem AEvalnQ_atSq_witness_sq1 :
    AEvalnQ (fun n => AtSq (OCode.query, n)) 9 (.rfind' .query) 0
      = some (1, 2) := by
  simp [AEvalnQ, AtSq, Nat.unpair_pair]
  decide

theorem AEvalnQ_atSq_witness_sq0 :
    AEvalnQ (fun n => AtSq (OCode.query, n)) 4 (.rfind' .query) 0
      = some (1, 2) := by
  simp [AEvalnQ, AtSq, Nat.unpair_pair]
  decide

def qBSq1 : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = (9, 2) then false else true

def qBSq0 : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = (4, 2) then false else true

theorem qBSq1_true_of_ne {c : Cost} (h1 : c ≠ (0, 1)) (h9 : c ≠ (9, 2)) :
    qBSq1 c = true := by
  simp [qBSq1, h1, h9]

theorem qBSq0_true_of_ne {c : Cost} (h1 : c ≠ (0, 1)) (h4 : c ≠ (4, 2)) :
    qBSq0 c = true := by
  simp [qBSq0, h1, h4]

/-- Squared candidate at clockSq1 (EXT-G + P-sq1* labelling):
beta = (size+input+1)^2, false-set {(0,1),(9,2)}, N=12. -/
def candidateSq1Beta : TMBetaBarrierSlot where
  beta := betaSq1
  oracleCost := oracleCostSq betaSq1
  algCost := algCostSq betaSq1
  Qb := qBSq1
  f := (0, 1)
  tm_consistent_beta := fun _ _ => rfl
  universalProofTM := by
    intro p
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (betaSq1 p) p.1 p.2
    show qBSq1 (tmCost (fun _ => false) (betaSq1 p) p.1 p.2) = true
    rw [hq]
    apply qBSq1_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      simp at h1
      have := betaSq1_ge p
      omega
    · intro hcon
      have hbeta : betaSq1 p = 9 := congrArg Prod.fst hcon
      have hq2 : q = 2 := congrArg Prod.snd hcon
      have hcost : tmCost (fun _ => false) 9 p.1 p.2 = (9, 2) := by
        have htmp := hq
        rw [hbeta, hq2] at htmp
        exact htmp
      exact sq1_gap_empty_ne hbeta hcost
  hf_notQ := by simp [qBSq1]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨(.rfind' .query, 0), (.zero, 1), by simp⟩
  cost_nonconstant := by
    refine ⟨(.zero, 0), (.query, 0), ?_⟩
    have h1 : betaSq1 (OCode.zero, 0) = 4 := rfl
    have h2 : betaSq1 (OCode.query, 0) = 4 := rfl
    show tmCost (fun _ => false) (betaSq1 (OCode.zero, 0)) OCode.zero 0
      ≠ tmCost (fun _ => false) (betaSq1 (OCode.query, 0)) OCode.query 0
    rw [h1, h2]
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    exact algCostSq_bool betaSq1 O p
  breakRel := by
    refine ⟨fun a => decide (a.2 = 0), (.rfind' .query, 0), ?_⟩
    show qBSq1 (tmCost (fun n => decide (n = 0)) (betaSq1 (.rfind' .query, 0))
      (.rfind' .query) 0) = false
    have h1 : betaSq1 (.rfind' .query, 0) = 9 := rfl
    rw [h1, sq1_oracle_witness]
    simp [qBSq1]
  breakAlg := by
    refine ⟨AtSq, (.rfind' .query, 0), AtSq_ne_one, ?_⟩
    show qBSq1 (algCostSq betaSq1 AtSq (.rfind' .query, 0)) = false
    have h1 : betaSq1 (.rfind' .query, 0) = 9 := rfl
    have h2 : algCostSq betaSq1 AtSq (.rfind' .query, 0) = (9, 2) := by
      unfold algCostSq
      rw [h1, AEvalnQ_atSq_witness_sq1]
    rw [h2]
    simp [qBSq1]
  boundedViolators := by
    refine ⟨12, ?_⟩
    intro c hc
    by_cases h1 : c = (0, 1)
    · subst h1
      simp [bits, actions] at hc
    · by_cases h9 : c = (9, 2)
      · subst h9
        simp [bits, actions] at hc
      · exact qBSq1_true_of_ne h1 h9

/-- Squared candidate at clockSq0 (EXT-G + P-sq0* labelling):
beta = (size+input)^2, false-set {(0,1),(4,2)}, N=7. -/
def candidateSq0Beta : TMBetaBarrierSlot where
  beta := betaSq0
  oracleCost := oracleCostSq betaSq0
  algCost := algCostSq betaSq0
  Qb := qBSq0
  f := (0, 1)
  tm_consistent_beta := fun _ _ => rfl
  universalProofTM := by
    intro p
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (betaSq0 p) p.1 p.2
    show qBSq0 (tmCost (fun _ => false) (betaSq0 p) p.1 p.2) = true
    rw [hq]
    apply qBSq0_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      simp at h1
      have := betaSq0_ge p
      omega
    · intro hcon
      have hbeta : betaSq0 p = 4 := congrArg Prod.fst hcon
      have hq2 : q = 2 := congrArg Prod.snd hcon
      have hcost : tmCost (fun _ => false) 4 p.1 p.2 = (4, 2) := by
        have htmp := hq
        rw [hbeta, hq2] at htmp
        exact htmp
      exact sq0_gap_empty_ne hbeta hcost
  hf_notQ := by simp [qBSq0]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨(.rfind' .query, 0), (.zero, 1), by simp⟩
  cost_nonconstant := by
    refine ⟨(.zero, 0), (.query, 0), ?_⟩
    have h1 : betaSq0 (OCode.zero, 0) = 1 := rfl
    have h2 : betaSq0 (OCode.query, 0) = 1 := rfl
    show tmCost (fun _ => false) (betaSq0 (OCode.zero, 0)) OCode.zero 0
      ≠ tmCost (fun _ => false) (betaSq0 (OCode.query, 0)) OCode.query 0
    rw [h1, h2]
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    exact algCostSq_bool betaSq0 O p
  breakRel := by
    refine ⟨fun a => decide (a.2 = 0), (.rfind' .query, 0), ?_⟩
    show qBSq0 (tmCost (fun n => decide (n = 0)) (betaSq0 (.rfind' .query, 0))
      (.rfind' .query) 0) = false
    have h1 : betaSq0 (.rfind' .query, 0) = 4 := rfl
    rw [h1, sq0_oracle_witness]
    simp [qBSq0]
  breakAlg := by
    refine ⟨AtSq, (.rfind' .query, 0), AtSq_ne_one, ?_⟩
    show qBSq0 (algCostSq betaSq0 AtSq (.rfind' .query, 0)) = false
    have h1 : betaSq0 (.rfind' .query, 0) = 4 := rfl
    have h2 : algCostSq betaSq0 AtSq (.rfind' .query, 0) = (4, 2) := by
      unfold algCostSq
      rw [h1, AEvalnQ_atSq_witness_sq0]
    rw [h2]
    simp [qBSq0]
  boundedViolators := by
    refine ⟨7, ?_⟩
    intro c hc
    by_cases h1 : c = (0, 1)
    · subst h1
      simp [bits, actions] at hc
    · by_cases h4 : c = (4, 2)
      · subst h4
        simp [bits, actions] at hc
      · exact qBSq0_true_of_ne h1 h4

#print axioms sq1_gap_empty_ne
#print axioms sq0_gap_empty_ne
#print axioms sq1_oracle_witness
#print axioms sq0_oracle_witness
#print axioms AEvalnQ_atSq_witness_sq1
#print axioms AEvalnQ_atSq_witness_sq0
#print axioms candidateSq1Beta
#print axioms candidateSq0Beta

end SquaredCandidateShadow
