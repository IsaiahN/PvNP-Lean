import SlotIIAtom

/-!
# Both-clocks collapse shadow: RichPad verdicts for product and weighted clocks

Question (clock_grouping_coverage.md slots 4/5): do linear-both clocks
(s+2x, 2s+x, and the natural s+x+1 of RichnessShadow) and the
product-type clock s*(x+1) unify under one characterization
(RichPad, loop_richness_01), or are they genuinely different
mechanisms? This file decides the RichPad side for every named
both-clock and records kernel oracle-reach witnesses at K = 16, 24, 36
for the product clock. Attainability gap persistence for the product
clock is NOT decided here (see loop_collapse_02): the exact empty-bound
lemma that would decide it is named in the record.

Conventions: clockProd p = codeSize p.1 * (p.2 + 1) (as in
CombinedClockShadow). The variant clockProd0 p = codeSize p.1 * p.2
is also tested: at input 0 it gives clock 0 (degenerate), which the
RichPad guard 1 <= kappa p excludes; the refutation below uses
p = (zero, 1).

Machinery replayed with attribution from RichnessShadow.lean
(codeSize, pumpCode and pump costs, padPair lemmas, evalB/costB
replica) and CombinedClockShadow.lean (clock vocabulary, pump ranges);
RichnessShadow.lean itself is that room's file and is read only here.
This file stands alone against SlotIIAtom. No filler existence is
claimed, no P vs NP claim, no circuit lower bound.

DISCLOSED native chunks: `prodK16_oracle`, `prodK24_oracle` and
`prodK36_oracle` are `native_decide` (kernel `decide` over evalB at
fuels 16/24/36 failed to reduce, observed this loop; axiom
Lean.ofReduceBool, visible in `#print axioms`). Further disclosed
native chunks: tower instances and `phi_counterexample_eval`
(loop_collapse_03) and `gated_empty` (loop_collapse_05). Every
other theorem here is kernel (standard trio where the OEvalnQ
equation lemmas intrude), including the loop_collapse_06/07
additions (`out0Val_spec`, `spine_depth_guard`, the `vBoundU`
empty output bound replayed from SquaredBoundShadow sqbound_05,
`sqCode_eval`, `comp_potential_obstruction`, `phiF_lt_altQ`,
`phiF_altQ_conditional`), including the loop_collapse_08 EB
two-factor bound (`EBstep`/`EB`, `EB_mono_le`,
`eval_empty_le_EB`, `tmCost_empty_le_EB`, `EB_sqCode_le`,
`EB_rfindNest_ge`, `EB_rfindNest_crossing`), including the
loop_collapse_09 EBsum sum-form bound (`EBSumOfC`,
`EBsumStep`/`EBsum`, `EBsum_mono_le`, `sum_j2_sqrt_le`,
`eval_empty_le_EBsum`, `tmCost_empty_le_EBsum`,
`EBsum_rfindNest_eq`, `EBsum_rfindNest_crossing`,
`rfindNest_empty_eval`, `tmCost_rfindNest`), including the
loop_collapse_10 EBexact exact-step bound (`stopIdx`,
`OEvalnQ_succ_persist`, coordinate replay `pathVal`/
`coordDepth`/`eval_value_determined` from
SquaredBoundShadow sqbound_08, `EBexactStep`/`EBexact`,
`EBexact_mono_le`, `rfindNest_eval_pair0`,
`EBexact_rfindNest_le`, `EBexact_pair_rfindNest_lt_altQ`,
`eval_empty_le_EBexact`, `tmCost_empty_le_EBexact`), including
the loop_collapse_11 EBexact2 bound (`qCount`,
`straight_query_count`, `EBexact2Step`/`EBexact2` comp at
actual out0Val + prec exact intermediate sequences,
`EBexact2Step_mono_prev`, `EBexact2Step_straight_le`,
`rfindNest_eval_eq`, `stopIdx_rfindNest_zero`,
`EBexactStep_rfindNest_le`, `EBexact2Step_rfindNest_le`,
`EBexact2_sqCode_le`, `EBexact2_comp_witness_lt_altQ`,
`eval_empty_le_EBexact2`, `tmCost_empty_le_EBexact2`), including
the loop_collapse_12 closed forms (`out0Val_eq_match`,
`stopIdx_le_sqrt_rfind`, `rankR_straight_zero`,
`Bnd_straight_eq`, `EBexactStep_straight_le`,
`EBexact2Step_rfind_straight_le`, `EBexact2Step_prec_le`,
`EBexact2Step_prec_query_ge`, `EBexact2_comp_prec_tower_lower`,
`tmCost_prec_tower_guard_fail`, `EBexact2Step_prec_tower_ge`),
including the loop_collapse_13 trajectory bound (`ΨU`,
`ΨU_mono_le`, `ΨU_le_closed`, `ΨU_K_bound`,
`altQ_lt_ΨUbound`, `EBTStep`/`EBT` guard-only terms,
`EBTStep_mono`, `EBT_mono_le`, `EBT_le_ΨU`,
`rfind_step_inputs_lt`, `eval_empty_le_EBT`,
`tmCost_empty_le_EBT`, `precChain` with
`precChain_eval_pair0`, `tmCost_precChain_pair0`,
`EBT_precChain_ge`), including the loop_collapse_14
effective-rank refinement (`ΨU2`, `effR`/`effP`,
`ΨUeff`, `ΨUeff_le_closed`, `ΨUeff_K_bound`,
`altQ_lt_Φeffbound`, `ΨUeff_le_ΨU2`, `EBT2Step`/`EBT2`
with snd-gated prec prev term and stopIdx-sum rfind'
term, `EBT2Step_mono`, `EBT2_mono_le`,
`EBT2_le_ΨUeff`, `eval_empty_le_EBT2`,
`tmCost_empty_le_EBT2`, `tmCost_le_ΨUeff`, precChain
effective tests `codeSize_precChain`,
`eff_precChain_zero`, `ΨUeff_precChain_bound`,
`EBT2_precChain_pair0_le`, rfindNest tests
`rankR_rfindNest`, `effR_rfindNest`,
`ΨUeff_rfindNest_bound`, `EBT2Step_rfindNest_le`,
`EBT2_rfindNest_le`, `EBT2_sqCode_zero`, and the
depth-3 family `depth3Code` with
`codeSize_depth3Code`, `eff_depth3Code_le`,
`ΨUeff_depth3_bound`), including the loop_collapse_15
visited-input refinement (`ΨU3` with stopIdx-sum
rfind' clause at visited inputs and clamped
out0Val comp/prec inputs, `ΨU3_le_ΨU2`,
`rfind_visited_le`, `EmaxR3F` with fuel auxiliaries
`effR3aux`/`effP3aux`, `effR3`/`effP3`,
`effR3aux_irrel`/`effP3aux_irrel`,
`ΨU3_le_closed3`, `ΨU3_K_bound`,
`altQ_lt_Phi3bound`, `eff3_le_size`, `EBT3Step`/`EBT3`
snd-gated prec with EBT2 rfind' terms,
`EBT3Step_mono_prev`, `eval_empty_le_EBT3_aux`,
`eval_empty_le_EBT3`, `tmCost_empty_le_EBT3`,
rfindNest tests `ΨU3_rfindNest_le`, `eff3_rfindNest`,
precChain-under-comp tests `ΨU3_precChain_zero`,
`ΨU3_precChain_one_le`, `out0Val_succ_zero`,
`ΨU3_comp_precChain_succ_le`, `effP3_precChain_zero`,
`effP3_precChain_one_le`,
`effP3_comp_precChain_succ_le`, `rankP_precChain`,
`effP_comp_precChain_succ`, `EBT3_precChain_pair0_le`,
`EBT3_sqCode_zero`, `EBT3_rfindNest_le`, depth-3
kernel crossing `eff3_depth3Code_le`,
`ΨU3_depth3_bound`, `pow9_le_two_pow`, `F2_le_cube`,
`depth3_bound_lt_altQ`, `depth3_actual_lt_altQ`,
`depth3_PsiU3_lt_altQ`, `depth3_actual_bound_all`), including the loop_collapse_16
monotonicity repair and counterexamples (`ΨU3step`,
`ΨU3m` max-prefix, `ΨU3m_mono_succ`, `ΨU3m_mono_le`,
`ΨU3m_le_of_steps`, `Φ3form`, `Φ3form_mono`,
`Φ3form_mono_size`, `Φ3form_pair_add_le`,
`Φ3form_comp_add_le`, `coeff_le_phi3`,
`ΨU3_zero_le_phi3form`, `ΨU3m_le_phi3form_aux`,
`ΨU3m_le_phi3form`, `ΨU3m_Kbound`,
`altQ_lt_Phi3m_bound`, `unpair_of_pair`,
`out0Val_succ_fail`, `out0Val_succ_one_two`,
`ΨU3_not_mono`, `EBT3_not_le_ΨU3m`, `nestInput`,
`nestInput_ge`, `altQ_ge_pow3`,
`ΨU3_precChain_nest_zero_le`, `EBT3_precChain_nest_le`,
`ΨU3m_precChain_nest_le`,
`tmCost_precChain_nest_lt_altQ`,
`ΨU3m_precChain_nest_lt_altQ`), including the loop_collapse_17/18
same-fuel ΨU3m2 repair (`ΨU3prec`, `ΨU3prec_congr`,
`ΨU3m2aux`, `ΨU3m2`, `ΨU3m2aux_irrel`,
`ΨU3m2aux_eq`, `ΨU3m2_pair_eq`, `ΨU3m2_comp_eq`,
`ΨU3m2_rfind_eq`, `ΨU3m2_prec_eq`, `ΨU3m2_leaf`,
`ΨU3m2_query`, `ΨU3m2_succ_leaf`, `ΨU3m2_prec_snd0`,
`ΨU3m2_zero_le_phi3form`, `ΨU3m2_le_phi3form_aux`,
`ΨU3m2_le_phi3form`, `ΨU3m2m`, `ΨU3m2m_succ`,
`ΨU3m2m_mono_succ`, `ΨU3m2m_mono_le`,
`ΨU3m2m_le_of_all`, `ΨU3m2m_le_phi3form`,
`ΨU3m2m_Kbound`, `altQ_lt_Phi3m2_bound`,
`out0Val_pairss_fail`, `out0Val_pairss_three_four`,
`EBT3_not_le_ΨU3m2`, `EBT3_not_le_ΨU3m2m`,
`ΨU3m2_comp_chain2_succ_three_eq`,
`ΨU3m2_precChain_nest_zero_le`,
`ΨU3m2_precChain_nest_le`, `ΨU3m2_precChain_nest_lt_altQ`), including the loop_collapse_19
vBoundU-snd envelope and ΨU3m2-v2 (`out0Val_le_max_vBoundU`,
`snd_out0Val_le_sqrt_env`, `Ψv2prec`, `Ψv2aux`, `Ψv2`,
`Ψv2aux_irrel`, `Ψv2_pair_eq`, `Ψv2_comp_eq`, `Ψv2_rfind_eq`,
`Ψv2_prec_eq`, `EBT3_le_Ψv2`, `Ψv2_le_U`, `ΨU3m2_le_U`,
`ΨU3m2_comp_envelope`, `Ψv2_comp_envelope`,
`Ψv2_comp_pairss_instance`, `Ψv2_satCode_ge`, `Ψv2_saturation`,
`Ψv2_not_lt_altQ_all`, `satCode_tmCost_zero`), including loop_collapse_20
Φ^sharp:=Ψv2 (`tmCost_le_Ψv2`, `Ψv2_left_right_zero`,
`Ψv2_straight_le`, `three_d_add_four_le_altQ`,
`prod_straight_Ψv2`, `Ψv2_rfindNest_le`,
`Ψv2_precChain_zero_le`, `altQ_Φsharp_cross_odd`), all kernel;
no new native chunks this loop;
`phiF_lt_altQ` uses a disclosed
`set_option maxHeartbeats 400000`. This matches the disclosure
pattern of CombinedClockShadow.
-/

namespace BothCollapseShadow

open SlotIIAtom

/-! ## Replay: codeSize (RichnessShadow, attribution) -/


def codeSize : OCode → Nat
  | .zero => 1
  | .succ => 1
  | .left => 1
  | .right => 1
  | .query => 1
  | .pair cf cg => 1 + codeSize cf + codeSize cg
  | .comp cf cg => 1 + codeSize cf + codeSize cg
  | .prec cf cg => 1 + codeSize cf + codeSize cg
  | .rfind' cf => 1 + codeSize cf

theorem codeSize_pos : ∀ c, 1 ≤ codeSize c := by
  intro c
  cases c <;> simp [codeSize] <;> omega


/-! ## Replay: pump codes, pair-with-zero padding (RichnessShadow) -/

/-! ## Replay block 2: pump codes (CandidateCoverageShadow) -/

def pumpCode : Nat → OCode
  | 0 => .zero
  | n + 1 => .pair .query (pumpCode n)

theorem pump_eval_any_input (O : Nat → Bool) :
    ∀ (k q x : Nat), x ≤ k →
      ∃ y, OEvalnQ O (k + 1) (pumpCode q) x = some (y, q) := by
  intro k q
  induction q with
  | zero =>
    intro x hx
    refine ⟨0, ?_⟩
    simp [pumpCode, OEvalnQ, hx]
  | succ q ih =>
    intro x hx
    obtain ⟨y, hy⟩ := ih x hx
    refine ⟨Nat.pair (if O x then 1 else 0) y, ?_⟩
    simp [pumpCode, OEvalnQ, hy, hx]
    omega

theorem pump_tmCost_any_input (O : Nat → Bool) (k q x : Nat) (hx : x ≤ k) :
    tmCost O (k + 1) (pumpCode q) x = (k + 1, q) := by
  obtain ⟨y, hy⟩ := pump_eval_any_input O k q x hx
  simp [tmCost, hy]

theorem tmCost_mem (O : Nat → Bool) (fuel : Nat) (c : OCode) (x : Nat) :
    ∃ q, tmCost O fuel c x = (fuel, q) := by
  unfold tmCost
  cases OEvalnQ O fuel c x with
  | none => exact ⟨0, by simp⟩
  | some p => exact ⟨p.2, by simp⟩

theorem tmCost_zero (O : Nat → Bool) (c : OCode) (x : Nat) :
    tmCost O 0 c x = (0, 0) := by
  simp [tmCost, OEvalnQ]

/-- Top-level fuel guard (CandidateAttainShadow, attribution). -/
theorem tmCost_guard {k : Nat} {c : OCode} {x : Nat} (hx : k < x)
    (O : Nat → Bool) :
    tmCost O (k + 1) c x = (k + 1, 0) := by
  have h : ¬ x ≤ k := by omega
  cases c <;> simp [tmCost, OEvalnQ, h]

/-! ## Replay block 3: pair-with-zero padding
(CandidateAttainShadow item1_13, attribution; proved there,
replayed here so the padding lemmas are in this file). -/

theorem tmCost_pair_zero (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    tmCost O F (.pair c .zero) x = tmCost O F c x := by
  cases F with
  | zero => simp [tmCost, OEvalnQ]
  | succ k =>
    by_cases hx : x ≤ k
    · cases h : OEvalnQ O (k + 1) c x with
      | none => simp [tmCost, OEvalnQ, hx, h]
      | some r =>
        obtain ⟨y, q⟩ := r
        simp [tmCost, OEvalnQ, hx, h]
    · have hg := tmCost_guard (O := O) (k := k) (c := c) (x := x) (by omega)
      rw [hg]
      simp [tmCost, OEvalnQ, hx]

def padPair : OCode → Nat → OCode
  | c, 0 => c
  | c, k + 1 => .pair (padPair c k) .zero

theorem padPair_size (c : OCode) :
    ∀ k, codeSize (padPair c k) = codeSize c + 2 * k := by
  intro k
  induction k with
  | zero => simp [padPair]
  | succ k ih =>
    simp [padPair, codeSize, ih]
    omega

theorem padPair_tmCost (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    ∀ k, tmCost O F (padPair c k) x = tmCost O F c x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show tmCost O F (.pair (padPair c k) .zero) x = _
    rw [tmCost_pair_zero, ih]

theorem codeSize_pumpCode : ∀ q', codeSize (pumpCode q') = 2 * q' + 1 := by
  intro q'
  induction q' with
  | zero => rfl
  | succ q' ih =>
    show codeSize (.pair .query (pumpCode q')) = _
    simp [codeSize, ih]
    omega

/-- Padded pumps still execute exactly `q'` queries at any input
below the fuel guard, at every fuel above the input. This is the
explicit code-padding lemma the richness condition rests on;
no pump-closure hypothesis remains at clock grade. -/
theorem padPump_tmCost (O : Nat → Bool) (K q' k x : Nat)
    (hK : 1 ≤ K) (hx : x < K) :
    tmCost O K (padPair (pumpCode q') k) x = (K, q') := by
  rw [padPair_tmCost]
  obtain ⟨k0, hk0⟩ : ∃ k0, K = k0 + 1 := ⟨K - 1, by omega⟩
  rw [hk0]
  exact pump_tmCost_any_input O k0 q' x (by omega)

/-! ## Replay: evalB/costB replica evaluator (RichnessShadow) -/

/-! ## Replay block 4: evalB/costB replica evaluator
(CandidateCoverageShadow, attribution; makes the branch costs
below kernel-decidable, since OEvalnQ is well-founded recursion). -/

def evalB (O : Nat → Bool) : Nat → Nat → OCode → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | _ + 1, 0, _, _ => none
  | B + 1, F + 1, .zero, x => do
    guard (x ≤ F)
    return (0, 0)
  | B + 1, F + 1, .succ, x => do
    guard (x ≤ F)
    return (x + 1, 0)
  | B + 1, F + 1, .left, x => do
    guard (x ≤ F)
    return (x.unpair.1, 0)
  | B + 1, F + 1, .right, x => do
    guard (x ≤ F)
    return (x.unpair.2, 0)
  | B + 1, F + 1, .query, x => do
    guard (x ≤ F)
    return (if O x then 1 else 0, 1)
  | B + 1, F + 1, .pair cf cg, x => do
    guard (x ≤ F)
    let (y, qy) ← evalB O B (F + 1) cf x
    let (z, qz) ← evalB O B (F + 1) cg x
    return (Nat.pair y z, qy + qz)
  | B + 1, F + 1, .comp cf cg, x => do
    guard (x ≤ F)
    let (y, qy) ← evalB O B (F + 1) cg x
    let (z, qz) ← evalB O B (F + 1) cf y
    return (z, qy + qz)
  | B + 1, F + 1, .prec cf cg, x => do
    guard (x ≤ F)
    x.unpaired fun a m =>
      m.casesOn (evalB O B (F + 1) cf a) fun y => do
        let (_base, qb) ← evalB O B (F + 1) cf a
        let (i, qi) ← evalB O B F (.prec cf cg) (Nat.pair a y)
        let (z, qz) ← evalB O B (F + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz)
  | B + 1, F + 1, .rfind' cf, x => do
    guard (x ≤ F)
    x.unpaired fun a m => do
      let (y, qx) ← evalB O B (F + 1) cf (Nat.pair a m)
      if y = 0 then
        return (m, qx)
      else do
        let (res, qr) ← evalB O B F (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr)

theorem evalB_eq_OEvalnQ (O : Nat → Bool) :
    ∀ (B F : Nat) (c : OCode) (x : Nat),
      F + codeSize c ≤ B → evalB O B F c x = OEvalnQ O F c x := by
  intro B
  induction B with
  | zero =>
    intro F c x h
    have := codeSize_pos c
    omega
  | succ B ih =>
    intro F c x hbound
    cases F with
    | zero => simp [evalB, OEvalnQ]
    | succ F =>
      cases c with
      | zero => simp [evalB, OEvalnQ]
      | succ => simp [evalB, OEvalnQ]
      | left => simp [evalB, OEvalnQ]
      | right => simp [evalB, OEvalnQ]
      | query => simp [evalB, OEvalnQ]
      | pair cf cg =>
        have h1 := ih (F + 1) cf x (by simp [codeSize] at hbound ⊢; omega)
        have h2 := ih (F + 1) cg x (by simp [codeSize] at hbound ⊢; omega)
        simp [evalB, OEvalnQ, h1, h2]
      | comp cf cg =>
        have h1 : ∀ y, evalB O B (F + 1) cf y = OEvalnQ O (F + 1) cf y :=
          fun y => ih (F + 1) cf y (by simp [codeSize] at hbound ⊢; omega)
        have h2 := ih (F + 1) cg x (by simp [codeSize] at hbound ⊢; omega)
        simp [evalB, OEvalnQ, h1, h2]
      | prec cf cg =>
        have hcf : ∀ y, evalB O B (F + 1) cf y = OEvalnQ O (F + 1) cf y :=
          fun y => ih (F + 1) cf y (by simp [codeSize] at hbound ⊢; omega)
        have hcg : ∀ y, evalB O B (F + 1) cg y = OEvalnQ O (F + 1) cg y :=
          fun y => ih (F + 1) cg y (by simp [codeSize] at hbound ⊢; omega)
        have hrec : ∀ y, evalB O B F (.prec cf cg) y
            = OEvalnQ O F (.prec cf cg) y :=
          fun y => ih F (.prec cf cg) y (by simp [codeSize] at hbound ⊢; omega)
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        cases m with
        | zero => simp [evalB, OEvalnQ, hcf]
        | succ m => simp [evalB, OEvalnQ, hcf, hcg, hrec]
      | rfind' cf =>
        have hcf : ∀ y, evalB O B (F + 1) cf y = OEvalnQ O (F + 1) cf y :=
          fun y => ih (F + 1) cf y (by simp [codeSize] at hbound ⊢; omega)
        have hrec : ∀ y, evalB O B F (.rfind' cf) y
            = OEvalnQ O F (.rfind' cf) y :=
          fun y => ih F (.rfind' cf) y (by simp [codeSize] at hbound ⊢; omega)
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        cases hcfv : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [evalB, OEvalnQ, hcf, hcfv]
        | some p =>
          obtain ⟨y, qx⟩ := p
          cases y with
          | zero => simp [evalB, OEvalnQ, hcf, hcfv]
          | succ y => simp [evalB, OEvalnQ, hcf, hrec, hcfv]

def costB (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) : Cost :=
  match evalB O (F + codeSize c + 1) F c x with
  | some (_y, q) => (F, q)
  | none => (F, 0)

theorem costB_eq_tmCost (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    costB O F c x = tmCost O F c x := by
  have h := evalB_eq_OEvalnQ O (F + codeSize c + 1) F c x (by omega)
  cases h2 : evalB O (F + codeSize c + 1) F c x with
  | none =>
    have h3 : OEvalnQ O F c x = none := by rw [← h]; exact h2
    simp [costB, tmCost, h2, h3]
  | some p =>
    obtain ⟨y, q⟩ := p
    have h3 : OEvalnQ O F c x = some (y, q) := by rw [← h]; exact h2
    simp [costB, tmCost, h2, h3]

/-! ## Clock-grade vocabulary (RichnessShadow / CombinedClockShadow) -/

def EmptyAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x, κ (c, x) = K ∧ tmCost (fun _ => false) K c x = (K, q')

def OracleAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x O, κ (c, x) = K ∧ tmCost O K c x = (K, q')

/-- Breaking-grade attainability for a clock function. -/
def AttainableBreakingClock (κ : OCode × Nat → Nat) : Prop :=
  ∀ K q', OracleAttainsAt κ K q' → EmptyAttainsAt κ K q'

/-- R2: padded-pump richness (RichnessShadow, loop_richness_01). -/
def RichPad (κ : OCode × Nat → Nat) : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat), 1 ≤ κ p →
    ∃ k x, x < κ p ∧ κ (padPair (pumpCode q') k, x) = κ p

/-! ## The four both-clocks under test, plus the natural clock -/

/-- Product clock (main convention, CombinedClockShadow): s*(x+1). -/
def clockProd : OCode × Nat → Nat := fun p => codeSize p.1 * (p.2 + 1)

/-- Product variant: s*x. Degenerate at x = 0 (clock 0). -/
def clockProd0 : OCode × Nat → Nat := fun p => codeSize p.1 * p.2

/-- Weighted linear clock: s + 2x. -/
def clockLinS2X : OCode × Nat → Nat := fun p => codeSize p.1 + 2 * p.2

/-- Weighted linear clock: 2s + x. -/
def clockLin2SX : OCode × Nat → Nat := fun p => 2 * codeSize p.1 + p.2

/-- Natural clock s + x + 1 (RichnessShadow replay of the verdict). -/
def clockNat : OCode × Nat → Nat := fun p => codeSize p.1 + p.2 + 1

theorem padPump_size (q' k : Nat) :
    codeSize (padPair (pumpCode q') k) = 2 * q' + 1 + 2 * k := by
  rw [padPair_size, codeSize_pumpCode]

/-! ## RichPad refutations: every both-clock fails R2.

Mechanism (one line for all five): at a fixed minimal pair p the clock
value c is small (1 or 2), while a padded pump for q' = 1 already has
size at least 3, and each clock below is at least its code size (for
clockProd0 when the clock value is positive), so the padded-pump clock
value exceeds c. This is the same size-excess argument as
RichnessShadow's `not_richPad_clockNat` / `not_richPad_clockSizeId`,
now checked clock by clock. No parity or primality subtlety is needed:
the large-q' size excess alone refutes R2 at the minimal pair. -/

theorem not_richPad_clockProd : ¬ RichPad clockProd := by
  intro hR
  obtain ⟨k, x, _hx, hκ⟩ := hR (OCode.zero, 0) 1 (by simp [clockProd, codeSize])
  have hκ1 : codeSize (padPair (pumpCode 1) k) * (x + 1) = 1 := hκ
  rw [padPump_size] at hκ1
  have hle : 3 * 1 ≤ (2 * 1 + 1 + 2 * k) * (x + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem not_richPad_clockProd0 : ¬ RichPad clockProd0 := by
  intro hR
  obtain ⟨k, x, _hx, hκ⟩ := hR (OCode.zero, 1) 1 (by simp [clockProd0, codeSize])
  have hκ1 : codeSize (padPair (pumpCode 1) k) * x = 1 := hκ
  rw [padPump_size] at hκ1
  cases x with
  | zero => simp at hκ1
  | succ x =>
    have hle : 3 * 1 ≤ (2 * 1 + 1 + 2 * k) * (x + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

theorem not_richPad_clockLinS2X : ¬ RichPad clockLinS2X := by
  intro hR
  obtain ⟨k, x, _hx, hκ⟩ := hR (OCode.zero, 0) 1 (by simp [clockLinS2X, codeSize])
  have hκ1 : codeSize (padPair (pumpCode 1) k) + 2 * x = 1 := hκ
  rw [padPump_size] at hκ1
  omega

theorem not_richPad_clockLin2SX : ¬ RichPad clockLin2SX := by
  intro hR
  obtain ⟨k, x, _hx, hκ⟩ := hR (OCode.zero, 0) 1 (by simp [clockLin2SX, codeSize])
  have hκ1 : 2 * codeSize (padPair (pumpCode 1) k) + x = 2 := hκ
  rw [padPump_size] at hκ1
  omega

/-- Natural clock replay (RichnessShadow `not_richPad_clockNat`):
same mechanism, c = 2 at (zero, 0), q' = 5 pump size at least 11. -/
theorem not_richPad_clockNat : ¬ RichPad clockNat := by
  intro hR
  obtain ⟨k, x, _hx, hκ⟩ := hR (OCode.zero, 0) 5 (by simp [clockNat, codeSize])
  have hκ1 : codeSize (padPair (pumpCode 5) k) + x + 1 = 2 := hκ
  rw [padPump_size] at hκ1
  omega

/-! ## Product-clock empty pump capacity: every q' <= (K-1)/2 is
empty-attained at every K >= 1 (odd K by size-K padding at input 0,
CombinedClockShadow `prod_pump_range_odd`; even K by the rfind'-wrapped
pump of size 2q'+2 at input 0). So the empty spectrum at clock K
contains the full pump interval [0, floor((K-1)/2)] at every K. -/

/-- Pump at arbitrary clock value above the input (kernel). -/
theorem empty_pump_at (K q' x : Nat) (hK : 1 ≤ K) (hx : x < K) :
    tmCost (fun _ => false) K (pumpCode q') x = (K, q') := by
  obtain ⟨k0, hk0⟩ : ∃ k0, K = k0 + 1 := ⟨K - 1, by omega⟩
  rw [hk0]
  exact pump_tmCost_any_input (fun _ => false) k0 q' x (by omega)

/-- `size*(input+1)` pump range at odd `K` (CombinedClockShadow,
replayed): pad the pump to size exactly `K` at input `0`. -/
theorem prod_pump_range_odd (K q' : Nat) (hK : Odd K)
    (h : 2 * q' + 1 ≤ K) :
    EmptyAttainsAt clockProd K q' := by
  obtain ⟨t, ht⟩ := hK
  have hpad : (2 * q' + 1) + 2 * ((K - (2 * q' + 1)) / 2) = K := by
    omega
  refine ⟨padPair (pumpCode q') ((K - (2 * q' + 1)) / 2), 0, ?_, ?_⟩
  · show codeSize (padPair (pumpCode q') ((K - (2 * q' + 1)) / 2)) * (0 + 1) = K
    rw [padPair_size, codeSize_pumpCode]
    omega
  · rw [padPair_tmCost]
    exact empty_pump_at K q' 0 (by omega) (by omega)

/-- Under the empty oracle the pump output is 0 (every query answers
false, and Nat.pair 0 0 = 0 by induction down the pump). -/
theorem pump_empty_zero : ∀ (k q x : Nat), x ≤ k →
    OEvalnQ (fun _ => false) (k + 1) (pumpCode q) x = some (0, q) := by
  intro k q
  induction q with
  | zero =>
    intro x hx
    simp [pumpCode, OEvalnQ, hx]
  | succ q ih =>
    intro x hx
    have hy := ih x hx
    simp [pumpCode, OEvalnQ, hy, hx]
    exact ⟨rfl, by omega⟩

/-- The rfind'-wrapped pump attains q at input 0 under the empty
oracle: the wrapped pump evaluates to some (0, q) at pair 0 0, so the
rfind stops immediately with q queries. Size is 2q+2. -/
theorem rfindpump_tmCost (K q : Nat) (hK : 1 ≤ K) :
    tmCost (fun _ => false) K (.rfind' (pumpCode q)) 0 = (K, q) := by
  obtain ⟨k, hk⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  subst hk
  have h := pump_empty_zero k q 0 (Nat.zero_le k)
  have h' : OEvalnQ (fun _ => false) (k + 1) (pumpCode q) (Nat.pair 0 0)
      = some (0, q) := h
  simp [tmCost, OEvalnQ, h']

theorem codeSize_rfindpump (q : Nat) :
    codeSize (.rfind' (pumpCode q)) = 2 * q + 2 := by
  simp [codeSize, codeSize_pumpCode]
  omega

/-- Even-K pump range: pad the rfind'-wrapped pump (even size 2q+2)
to size exactly K at input 0. -/
theorem prod_pump_range_even (q' t : Nat) :
    EmptyAttainsAt clockProd (2 * q' + 2 + 2 * t) q' := by
  refine ⟨padPair (.rfind' (pumpCode q')) t, 0, ?_, ?_⟩
  · show codeSize (padPair (.rfind' (pumpCode q')) t) * (0 + 1)
      = 2 * q' + 2 + 2 * t
    rw [padPair_size, codeSize_rfindpump]
    omega
  · rw [padPair_tmCost]
    exact rfindpump_tmCost _ q' (by omega)

/-- Full pump capacity at every clock value: 2q'+1 <= K implies q'
is empty-attained under clockProd at K. -/
theorem prod_pump_capacity (K q' : Nat) (hK : 1 ≤ K)
    (h : 2 * q' + 1 ≤ K) :
    EmptyAttainsAt clockProd K q' := by
  rcases Nat.even_or_odd K with hev | hod
  · obtain ⟨t, ht⟩ := hev
    have htq : q' + 1 ≤ t := by omega
    have hKeq : K = 2 * q' + 2 + 2 * (t - q' - 1) := by omega
    rw [hKeq]
    exact prod_pump_range_even q' (t - q' - 1)
  · exact prod_pump_range_odd K q' hod h

/-! ## Oracle-reach witnesses for clockProd at K = 16, 24, 36.

These are single-code computations (kernel `decide` via costB unless
noted). They show the oracle spectrum at these K reaches the stated
counts at the stated (size, input) representations. They do NOT by
themselves prove gap points: the empty side at the remaining
representations (in particular (K, 0), whose empty spectrum is
reached by prec/rfind towers, see loop_collapse_02) is not bounded
by any lemma proved here or in CombinedClockShadow. Gap status at
these K is therefore UNKNOWN, pending the named empty-bound lemma. -/

/-- Anchor (CombinedClockShadow `prodK4_oracle`, replayed): delta-at-0
oracle, rfind'(pair query query) size 4 at input 0, fuel 4: 4 queries.
Clock: 4*(0+1) = 4. -/
theorem prodK4_oracle :
    tmCost (fun n => Nat.testBit 1 n) 4
      (.rfind' (.pair .query .query)) 0 = (4, 4) := by
  rw [← costB_eq_tmCost]
  decide

/-- K = 16, representation (size 8, input 1): oracle (n <= 4),
prec (comp right (rfind' (pair query query))) left attains 16.
Found by offline structured-mask search (loop_collapse_02). -/
theorem prodK16_oracle :
    tmCost (fun n => decide (n ≤ 4)) 16
      (.prec (.comp .right (.rfind' (.pair .query .query))) .left) 1
      = (16, 16) := by
  rw [← costB_eq_tmCost]
  native_decide

theorem prodK16_oracleAttains : OracleAttainsAt clockProd 16 16 :=
  ⟨.prec (.comp .right (.rfind' (.pair .query .query))) .left, 1,
    fun n => decide (n ≤ 4), by decide, prodK16_oracle⟩

/-- K = 24, representation (size 6, input 3): delta-at-2 oracle,
rfind' (prec (prec query query) query) attains 18. -/
theorem prodK24_oracle :
    tmCost (fun n => decide (n = 2)) 24
      (.rfind' (.prec (.prec .query .query) .query)) 3 = (24, 18) := by
  rw [← costB_eq_tmCost]
  native_decide

theorem prodK24_oracleAttains : OracleAttainsAt clockProd 24 18 :=
  ⟨.rfind' (.prec (.prec .query .query) .query), 3,
    fun n => decide (n = 2), by decide, prodK24_oracle⟩

/-- K = 36, representation (size 6, input 5): oracle (n <= 1),
prec (rfind' (prec query query)) query attains 26. -/
theorem prodK36_oracle :
    tmCost (fun n => decide (n ≤ 1)) 36
      (.prec (.rfind' (.prec .query .query)) .query) 5 = (36, 26) := by
  rw [← costB_eq_tmCost]
  native_decide

theorem prodK36_oracleAttains : OracleAttainsAt clockProd 36 26 :=
  ⟨.prec (.rfind' (.prec .query .query)) .query, 5,
    fun n => decide (n ≤ 1), by decide, prodK36_oracle⟩

/-! ## Path A: two-rank query bounds (empty and oracle)

Adapted from SquaredBoundShadow `query_bound` (sister room, read
only; proof pattern replayed with attribution, not imported):
induction on fuel, inside on code, with unrolled prec/rfind forms
as induction hypotheses (total queries of a prec/rfind evaluation
are the per-level subcode bounds times the iteration count, and
the unrolled form is what the fuel step consumes). Refinements
over the sister bound `q <= s*(F+1)^rank`: prec iterations in a
successful evaluation are at most `sqrt(sqrt F)+1` (the top-level
cg guard `pair a (pair m i) <= F` forces `m^4 <= F`,
`prec_iter_le` below), and rfind steps are at most `sqrt F + 1`
(each step input `pair a (m+t)` is at least `(m+t)^2`). This gives
separate exponents for rfind-rank and prec-rank. The bound holds
for every oracle, in particular the empty one; it is therefore
both the EmptyBoundProd and the OracleBoundProd of loop_collapse_03
in rank form. It does not by itself separate spectra: at product
representations (K,0) the exponent `rank` ranges up to about K/3.

The three components are proved together by induction on fuel:
the main bound for all codes, the unrolled prec bound, and the
unrolled rfind bound (with output index bound). -/

def rankR : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (rankR cf) (rankR cg)
  | .comp cf cg => max (rankR cf) (rankR cg)
  | .prec cf cg => max (rankR cf) (rankR cg)
  | .rfind' cf => rankR cf + 1

def rankP : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (rankP cf) (rankP cg)
  | .comp cf cg => max (rankP cf) (rankP cg)
  | .prec cf cg => max (rankP cf) (rankP cg) + 1
  | .rfind' cf => rankP cf

def bfR (F : Nat) : Nat := Nat.sqrt F + 1

def bfP (F : Nat) : Nat := Nat.sqrt (Nat.sqrt F) + 2

def Bnd (c : OCode) (F : Nat) : Nat :=
  codeSize c * (bfR F) ^ (rankR c) * (bfP F) ^ (rankP c)

theorem one_le_bfR (F : Nat) : 1 ≤ bfR F := by simp [bfR]

theorem two_le_bfP (F : Nat) : 2 ≤ bfP F := by simp [bfP]

theorem bfR_mono {F G : Nat} (h : F ≤ G) : bfR F ≤ bfR G := by
  simp [bfR, Nat.sqrt_le_sqrt h]

theorem bfP_mono {F G : Nat} (h : F ≤ G) : bfP F ≤ bfP G := by
  simp [bfP, Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt h)]

theorem Bnd_mono (c : OCode) {F G : Nat} (h : F ≤ G) :
    Bnd c F ≤ Bnd c G := by
  unfold Bnd
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bfR_mono h) _))
    (Nat.pow_le_pow_left (bfP_mono h) _)

theorem Bnd_le_of_size_rank_le {c d : OCode} {F : Nat}
    (hs : codeSize c ≤ codeSize d) (hR : rankR c ≤ rankR d)
    (hP : rankP c ≤ rankP d) : Bnd c F ≤ Bnd d F := by
  unfold Bnd
  exact Nat.mul_le_mul
    (Nat.mul_le_mul hs (Nat.pow_le_pow_right (one_le_bfR F) hR))
    (Nat.pow_le_pow_right (by simp [bfP]) hP)

theorem sq_le_pair_right (a b : Nat) : b * b ≤ Nat.pair a b := by
  unfold Nat.pair
  split <;> nlinarith [Nat.zero_le a, Nat.zero_le b]

theorem sq_le_pair_left (a b : Nat) : a * a ≤ Nat.pair a b := by
  unfold Nat.pair
  split
  · have hab : a ≤ b := by omega
    have hmul : a * a ≤ b * b := Nat.mul_le_mul hab hab
    omega
  · nlinarith [Nat.zero_le a, Nat.zero_le b]

theorem OEvalnQ_none_of_gt (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat)
    (hx : F < x) : OEvalnQ O (F + 1) c x = none := by
  have h : ¬ x ≤ F := by omega
  cases c <;> simp [OEvalnQ, h]

/-- prec iteration bound (any oracle): a successful prec evaluation
at fuel F+1 on input pair a m (m >= 1) has m <= sqrt(sqrt F)+1,
because the top-level cg guard gives (m-1)^4 <= F. -/
theorem prec_iter_le (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (a m y q : Nat)
    (h : OEvalnQ O (F + 1) (.prec cf cg) (Nat.pair a m) = some (y, q)) :
    m ≤ Nat.sqrt (Nat.sqrt F) + 1 := by
  cases m with
  | zero => omega
  | succ m =>
    have hx : Nat.pair a (m + 1) ≤ F := by
      by_contra hgt
      push_neg at hgt
      rw [OEvalnQ_none_of_gt O F (.prec cf cg) _ hgt] at h
      simp at h
    cases hf : OEvalnQ O (F + 1) cf a with
    | none => simp [OEvalnQ, hx, hf] at h
    | some pf =>
      obtain ⟨yf, qb⟩ := pf
      cases hrec : OEvalnQ O F (.prec cf cg) (Nat.pair a m) with
      | none => simp [OEvalnQ, hx, hf, hrec] at h
      | some pr =>
        obtain ⟨i, qi⟩ := pr
        cases hg : OEvalnQ O (F + 1) cg (Nat.pair a (Nat.pair m i)) with
        | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
        | some pg =>
          have hz : Nat.pair a (Nat.pair m i) ≤ F := by
            by_contra hgt
            push_neg at hgt
            rw [OEvalnQ_none_of_gt O F cg _ hgt] at hg
            simp at hg
          have h1 : m * m ≤ Nat.pair m i := sq_le_pair_left m i
          have h2 : (Nat.pair m i) * (Nat.pair m i)
              ≤ Nat.pair a (Nat.pair m i) := sq_le_pair_right a _
          have h4 : (m * m) * (m * m) ≤ F :=
            le_trans (Nat.mul_le_mul h1 h1) (le_trans h2 hz)
          have hm2 : m * m ≤ Nat.sqrt F := Nat.le_sqrt.mpr h4
          have hm : m ≤ Nat.sqrt (Nat.sqrt F) := Nat.le_sqrt.mpr hm2
          omega

theorem query_bound_aux (O : Nat → Bool) : ∀ F : Nat,
    (∀ (c : OCode) (x y q : Nat),
      OEvalnQ O F c x = some (y, q) → q ≤ Bnd c F) ∧
    (∀ (cf cg : OCode) (a m y q : Nat),
      OEvalnQ O F (.prec cf cg) (Nat.pair a m) = some (y, q) →
      q ≤ (m + 1) * Bnd cf F + m * Bnd cg F) ∧
    (∀ (cf : OCode) (a m y q : Nat),
      OEvalnQ O F (.rfind' cf) (Nat.pair a m) = some (y, q) →
      m ≤ y ∧ y ≤ Nat.sqrt F ∧ q ≤ (y + 1 - m) * Bnd cf F) := by
  intro F
  induction F with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro c x y q h; simp [OEvalnQ] at h
    · intro cf cg a m y q h; simp [OEvalnQ] at h
    · intro cf a m y q h; simp [OEvalnQ] at h
  | succ F ih =>
    obtain ⟨ihMain, ihPrec, ihRfind⟩ := ih
    have hMain : ∀ (c : OCode) (x y q : Nat),
        OEvalnQ O (F + 1) c x = some (y, q) → q ≤ Bnd c (F + 1) := by
      intro c
      induction c with
      | zero =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [Bnd, bfR, bfP, rankR, rankP, codeSize]
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [Bnd, bfR, bfP, rankR, rankP, codeSize]
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨-, rfl⟩ := h
        simp [Bnd, bfR, bfP, rankR, rankP, codeSize]
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨-, rfl⟩ := h
        simp [Bnd, bfR, bfP, rankR, rankP, codeSize]
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨-, rfl⟩ := h
        simp [Bnd, bfR, bfP, rankR, rankP, codeSize]
      | pair cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hf : OEvalnQ O (F + 1) cf x with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            cases hg : OEvalnQ O (F + 1) cg x with
            | none => simp [OEvalnQ, hx, hf, hg] at h
            | some pg =>
              obtain ⟨yg, qg⟩ := pg
              simp [OEvalnQ, hx, hf, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              have h1 := ihf x yf qf hf
              have h2 := ihg x yg qg hg
              have e1 : qf ≤ codeSize cf
                  * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                  * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) :=
                le_trans h1 (Nat.mul_le_mul
                  (Nat.mul_le_mul_left _
                    (Nat.pow_le_pow_right (one_le_bfR _) (Nat.le_max_left _ _)))
                  (Nat.pow_le_pow_right (by simp [bfP]) (Nat.le_max_left _ _)))
              have e2 : qg ≤ codeSize cg
                  * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                  * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) :=
                le_trans h2 (Nat.mul_le_mul
                  (Nat.mul_le_mul_left _
                    (Nat.pow_le_pow_right (one_le_bfR _) (Nat.le_max_right _ _)))
                  (Nat.pow_le_pow_right (by simp [bfP]) (Nat.le_max_right _ _)))
              have hsum : qf + qg ≤ (codeSize cf + codeSize cg)
                  * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                  * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) := by
                have := Nat.add_le_add e1 e2
                calc qf + qg
                    ≤ codeSize cf * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                      * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg))
                      + codeSize cg
                        * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                        * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) := this
                  _ = (codeSize cf + codeSize cg)
                      * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                      * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) := by ring
              refine le_trans hsum ?_
              unfold Bnd
              simp only [rankR, rankP, codeSize]
              exact Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (by omega))
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hg : OEvalnQ O (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hg] at h
          | some pg =>
            obtain ⟨yg, qg⟩ := pg
            cases hf : OEvalnQ O (F + 1) cf yg with
            | none => simp [OEvalnQ, hx, hg, hf] at h
            | some pf =>
              obtain ⟨yf, qf⟩ := pf
              simp [OEvalnQ, hx, hg, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have h1 := ihg x yg qg hg
              have h2 := ihf yg yf qf hf
              have e1 : qg ≤ codeSize cg
                  * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                  * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) :=
                le_trans h1 (Nat.mul_le_mul
                  (Nat.mul_le_mul_left _
                    (Nat.pow_le_pow_right (one_le_bfR _) (Nat.le_max_right _ _)))
                  (Nat.pow_le_pow_right (by simp [bfP]) (Nat.le_max_right _ _)))
              have e2 : qf ≤ codeSize cf
                  * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                  * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) :=
                le_trans h2 (Nat.mul_le_mul
                  (Nat.mul_le_mul_left _
                    (Nat.pow_le_pow_right (one_le_bfR _) (Nat.le_max_left _ _)))
                  (Nat.pow_le_pow_right (by simp [bfP]) (Nat.le_max_left _ _)))
              have hsum : qg + qf ≤ (codeSize cf + codeSize cg)
                  * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                  * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) := by
                have h21 := Nat.add_le_add e2 e1
                have h12 := Nat.add_le_add e1 e2
                calc qg + qf
                    ≤ codeSize cg
                      * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                      * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg))
                      + codeSize cf
                        * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                        * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) := h12
                  _ = (codeSize cf + codeSize cg)
                      * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                      * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) := by ring
              refine le_trans hsum ?_
              unfold Bnd
              simp only [rankR, rankP, codeSize]
              exact Nat.mul_le_mul_right _
                (Nat.mul_le_mul_right _ (by omega))
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        by_cases hx : Nat.pair a m ≤ F
        · cases m with
          | zero =>
            cases hf : OEvalnQ O (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qf⟩ := pf
              simp [OEvalnQ, hx, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have h1 := ihf a yf qf hf
              refine le_trans h1 ?_
              apply Bnd_le_of_size_rank_le <;> simp [rankR, rankP, codeSize] <;> omega
          | succ m =>
            have hmi := prec_iter_le O F cf cg a (m + 1) y q h
            cases hf : OEvalnQ O (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              cases hrec : OEvalnQ O F (.prec cf cg) (Nat.pair a m) with
              | none => simp [OEvalnQ, hx, hf, hrec] at h
              | some pr =>
                obtain ⟨i, qi⟩ := pr
                cases hg : OEvalnQ O (F + 1) cg
                    (Nat.pair a (Nat.pair m i)) with
                | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
                | some pg =>
                  obtain ⟨z, qz⟩ := pg
                  simp [OEvalnQ, hx, hf, hrec, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hqb := ihf a yf qb hf
                  have hqz := ihg _ z qz hg
                  have hqi0 := ihPrec cf cg a m i qi hrec
                  have hqi : qi ≤ (m + 1) * Bnd cf (F + 1)
                      + m * Bnd cg (F + 1) :=
                    le_trans hqi0 (Nat.add_le_add
                      (Nat.mul_le_mul_left _ (Bnd_mono cf (Nat.le_succ F)))
                      (Nat.mul_le_mul_left _ (Bnd_mono cg (Nat.le_succ F))))
                  have hsqrt : Nat.sqrt (Nat.sqrt F)
                      ≤ Nat.sqrt (Nat.sqrt (F + 1)) :=
                    Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (by omega))
                  have hm2 : m + 2 ≤ bfP (F + 1) := by
                    unfold bfP at *
                    omega
                  have hm1 : m + 1 ≤ bfP (F + 1) := by omega
                  have e1 : Bnd cf (F + 1) ≤ codeSize cf
                      * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                      * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) :=
                    Nat.mul_le_mul
                      (Nat.mul_le_mul_left _
                        (Nat.pow_le_pow_right (one_le_bfR _) (Nat.le_max_left _ _)))
                      (Nat.pow_le_pow_right (by simp [bfP]) (Nat.le_max_left _ _))
                  have e2 : Bnd cg (F + 1) ≤ codeSize cg
                      * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                      * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) :=
                    Nat.mul_le_mul
                      (Nat.mul_le_mul_left _
                        (Nat.pow_le_pow_right (one_le_bfR _) (Nat.le_max_right _ _)))
                      (Nat.pow_le_pow_right (by simp [bfP]) (Nat.le_max_right _ _))
                  have htot : qb + qi + qz
                      ≤ (m + 2) * Bnd cf (F + 1) + (m + 1) * Bnd cg (F + 1) :=
                    calc qb + qi + qz
                        ≤ Bnd cf (F + 1)
                          + ((m + 1) * Bnd cf (F + 1) + m * Bnd cg (F + 1))
                          + Bnd cg (F + 1) :=
                        Nat.add_le_add (Nat.add_le_add hqb hqi) hqz
                      _ = (m + 2) * Bnd cf (F + 1)
                          + (m + 1) * Bnd cg (F + 1) := by ring
                  refine le_trans htot ?_
                  have hstep : (m + 2) * Bnd cf (F + 1) + (m + 1) * Bnd cg (F + 1)
                      ≤ bfP (F + 1) * (Bnd cf (F + 1) + Bnd cg (F + 1)) := by
                    have h1 := Nat.mul_le_mul_right (Bnd cf (F + 1)) hm2
                    have h2 := Nat.mul_le_mul_right (Bnd cg (F + 1)) hm1
                    have hadd := Nat.add_le_add h1 h2
                    calc (m + 2) * Bnd cf (F + 1) + (m + 1) * Bnd cg (F + 1)
                        ≤ bfP (F + 1) * Bnd cf (F + 1)
                          + bfP (F + 1) * Bnd cg (F + 1) := hadd
                      _ = bfP (F + 1) * (Bnd cf (F + 1) + Bnd cg (F + 1)) := by
                          ring
                  refine le_trans hstep ?_
                  have hsum2 : Bnd cf (F + 1) + Bnd cg (F + 1)
                      ≤ (codeSize cf + codeSize cg)
                        * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                        * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) := by
                    calc Bnd cf (F + 1) + Bnd cg (F + 1)
                        ≤ codeSize cf
                          * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                          * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg))
                          + codeSize cg
                            * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                            * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) :=
                        Nat.add_le_add e1 e2
                      _ = (codeSize cf + codeSize cg)
                          * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                          * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)) := by ring
                  have hmul := Nat.mul_le_mul_left (bfP (F + 1)) hsum2
                  refine le_trans hmul ?_
                  unfold Bnd
                  simp only [rankR, rankP, codeSize, pow_succ]
                  have e3 : (1 + codeSize cf + codeSize cg)
                        * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                        * ((bfP (F + 1)) ^ (max (rankP cf) (rankP cg))
                          * bfP (F + 1))
                      = bfP (F + 1)
                        * ((codeSize cf + codeSize cg)
                          * (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                          * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg)))
                        + (bfR (F + 1)) ^ (max (rankR cf) (rankR cg))
                          * (bfP (F + 1)) ^ (max (rankP cf) (rankP cg))
                          * bfP (F + 1) := by ring
                  rw [e3]
                  exact Nat.le_add_right _ _
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        by_cases hx : Nat.pair a m ≤ F
        · cases hf : OEvalnQ O (F + 1) cf (Nat.pair a m) with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yv, qx⟩ := pf
            by_cases hy : yv = 0
            · simp [OEvalnQ, hx, hf, hy] at h
              obtain ⟨rfl, rfl⟩ := h
              have h1 := ihf _ yv qx hf
              refine le_trans h1 ?_
              apply Bnd_le_of_size_rank_le <;> simp [rankR, rankP, codeSize] <;> omega
            · cases hrec : OEvalnQ O F (.rfind' cf) (Nat.pair a (m + 1)) with
              | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
              | some pr =>
                obtain ⟨res, qr⟩ := pr
                simp [OEvalnQ, hx, hf, hy, hrec] at h
                obtain ⟨rfl, rfl⟩ := h
                have hqx := ihf _ yv qx hf
                obtain ⟨hge, hres, hqr0⟩ := ihRfind cf a (m + 1) res qr hrec
                have hqr : qr ≤ (res - m) * Bnd cf (F + 1) := by
                  have hsub : res + 1 - (m + 1) = res - m := by omega
                  rw [hsub] at hqr0
                  exact le_trans hqr0 (Nat.mul_le_mul_left _
                    (Bnd_mono cf (Nat.le_succ F)))
                have hsteps : res + 1 - m ≤ bfR (F + 1) := by
                  have hs1 : Nat.sqrt F ≤ Nat.sqrt (F + 1) :=
                    Nat.sqrt_le_sqrt (by omega)
                  unfold bfR at *
                  omega
                refine le_trans (Nat.add_le_add hqx hqr) ?_
                have htmp : Bnd cf (F + 1) + (res - m) * Bnd cf (F + 1)
                    = (res + 1 - m) * Bnd cf (F + 1) := by
                  conv_rhs => rw [show res + 1 - m = (res - m) + 1 by omega]
                  ring
                rw [htmp]
                refine le_trans (Nat.mul_le_mul_right _ hsteps) ?_
                unfold Bnd
                simp only [rankR, rankP, codeSize, pow_succ]
                have e3 : (1 + codeSize cf)
                      * ((bfR (F + 1)) ^ (rankR cf) * bfR (F + 1))
                      * (bfP (F + 1)) ^ (rankP cf)
                    = bfR (F + 1)
                      * (codeSize cf * (bfR (F + 1)) ^ (rankR cf)
                        * (bfP (F + 1)) ^ (rankP cf))
                      + (bfR (F + 1)) ^ (rankR cf) * bfR (F + 1)
                        * (bfP (F + 1)) ^ (rankP cf) := by ring
                rw [e3]
                exact Nat.le_add_right _ _
        · simp [OEvalnQ, hx] at h
    refine ⟨hMain, ?_, ?_⟩
    · intro cf cg a m y q h
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          cases hf : OEvalnQ O (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := hMain cf a yf qf hf
            calc qf ≤ Bnd cf (F + 1) := h1
              _ ≤ (0 + 1) * Bnd cf (F + 1) + 0 * Bnd cg (F + 1) := by simp
        | succ m =>
          cases hf : OEvalnQ O (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ O F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ O (F + 1) cg (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                have hqb := hMain cf a yf qb hf
                have hqz := hMain cg _ z qz hg
                have hqi0 := ihPrec cf cg a m i qi hrec
                have hqi : qi ≤ (m + 1) * Bnd cf (F + 1)
                    + m * Bnd cg (F + 1) :=
                  le_trans hqi0 (Nat.add_le_add
                    (Nat.mul_le_mul_left _ (Bnd_mono cf (Nat.le_succ F)))
                    (Nat.mul_le_mul_left _ (Bnd_mono cg (Nat.le_succ F))))
                calc qb + qi + qz
                    ≤ Bnd cf (F + 1)
                      + ((m + 1) * Bnd cf (F + 1) + m * Bnd cg (F + 1))
                      + Bnd cg (F + 1) :=
                    Nat.add_le_add (Nat.add_le_add hqb hqi) hqz
                  _ = (m + 1 + 1) * Bnd cf (F + 1)
                      + (m + 1) * Bnd cg (F + 1) := by ring
      · simp [OEvalnQ, hx] at h
    · intro cf a m y q h
      by_cases hx : Nat.pair a m ≤ F
      · cases hf : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          by_cases hy : yv = 0
          · simp [OEvalnQ, hx, hf, hy] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := hMain cf _ yv qx hf
            have hmle : m ≤ Nat.sqrt (F + 1) := by
              have hsq : m * m ≤ F + 1 :=
                le_trans (sq_le_pair_right a m) (by omega)
              exact Nat.le_sqrt.mpr hsq
            refine ⟨le_refl m, hmle, ?_⟩
            calc qx ≤ Bnd cf (F + 1) := h1
              _ = (m + 1 - m) * Bnd cf (F + 1) := by simp
          · cases hrec : OEvalnQ O F (.rfind' cf) (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
            | some pr =>
              obtain ⟨res, qr⟩ := pr
              simp [OEvalnQ, hx, hf, hy, hrec] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqx := hMain cf _ yv qx hf
              obtain ⟨hge, hres, hqr0⟩ := ihRfind cf a (m + 1) res qr hrec
              have hqr : qr ≤ (res - m) * Bnd cf (F + 1) := by
                have hsub : res + 1 - (m + 1) = res - m := by omega
                rw [hsub] at hqr0
                exact le_trans hqr0 (Nat.mul_le_mul_left _
                  (Bnd_mono cf (Nat.le_succ F)))
              have hres2 : res ≤ Nat.sqrt (F + 1) :=
                le_trans hres (Nat.sqrt_le_sqrt (by omega))
              refine ⟨by omega, hres2, ?_⟩
              have htmp : Bnd cf (F + 1) + (res - m) * Bnd cf (F + 1)
                  = (res + 1 - m) * Bnd cf (F + 1) := by
                conv_rhs => rw [show res + 1 - m = (res - m) + 1 by omega]
                ring
              calc qx + qr ≤ Bnd cf (F + 1) + (res - m) * Bnd cf (F + 1) :=
                  Nat.add_le_add hqx hqr
                _ = (res + 1 - m) * Bnd cf (F + 1) := htmp
      · simp [OEvalnQ, hx] at h

theorem query_bound_prod (O : Nat → Bool) (F : Nat) (c : OCode)
    (x y q : Nat) (h : OEvalnQ O F c x = some (y, q)) :
    q ≤ Bnd c F :=
  (query_bound_aux O F).1 c x y q h

theorem tmCost_query_bound_prod (O : Nat → Bool) (F : Nat) (c : OCode)
    (x q : Nat) (h : tmCost O F c x = (F, q)) :
    q ≤ Bnd c F := by
  cases he : OEvalnQ O F c x with
  | none =>
    simp [tmCost, he] at h
    omega
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact query_bound_prod O F c x y q he

/-- EmptyBoundProd (rank form): empty-oracle queries at the product
clock fuel are bounded by Bnd. -/
theorem EmptyBoundProd (c : OCode) (x q : Nat)
    (h : tmCost (fun _ => false) (clockProd (c, x)) c x
      = (clockProd (c, x), q)) :
    q ≤ Bnd c (clockProd (c, x)) :=
  tmCost_query_bound_prod _ _ c x q h

/-- OracleBoundProd (rank form): the same bound for every oracle. -/
theorem OracleBoundProd (O : Nat → Bool) (c : OCode) (x q : Nat)
    (h : tmCost O (clockProd (c, x)) c x = (clockProd (c, x), q)) :
    q ≤ Bnd c (clockProd (c, x)) :=
  tmCost_query_bound_prod _ _ c x q h

/-! ## The alternating rfind/prec oracle family at (size, 0)

`rfindAlt d` nests rfind'(prec . query) d times over rfind' query.
Under the delta-at-0 oracle it attains altQ d queries at input 0,
where altQ 0 = 2 and altQ (d+1) = 3 * altQ d + 1: at each level the
prec cf (the previous level, output 1) is evaluated at the base and
at the first level, and the cg query at pair 0 1 answers false,
stopping the rfind after exactly two steps. Wrapped in comp succ
(altCode, size 3d+4) it is a clockProd representation attaining
altQ d at clock value 3d+4, exponential in d while the clock value
is linear in d. -/

def rfindAlt : Nat → OCode
  | 0 => .rfind' .query
  | d + 1 => .rfind' (.prec (rfindAlt d) .query)

def altQ : Nat → Nat
  | 0 => 2
  | d + 1 => 3 * altQ d + 1

def altCode (d : Nat) : OCode := .comp .succ (rfindAlt d)

theorem codeSize_rfindAlt : ∀ d, codeSize (rfindAlt d) = 3 * d + 2 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show codeSize (.rfind' (.prec (rfindAlt d) .query)) = 3 * (d + 1) + 2
    simp [codeSize, ih]
    omega

theorem codeSize_altCode (d : Nat) : codeSize (altCode d) = 3 * d + 4 := by
  simp [altCode, codeSize, codeSize_rfindAlt]
  omega

theorem altQ_formula : ∀ d, altQ d = (5 * 3 ^ d - 1) / 2 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    have h3 : (3 : Nat) ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
    show 3 * altQ d + 1 = (5 * 3 ^ (d + 1) - 1) / 2
    rw [ih, h3]
    have hmod : 3 ^ d % 2 = 1 := by
      have h := Nat.pow_mod 3 d 2
      simp at h
      exact h
    omega

theorem rfindAlt_eval : ∀ (d F : Nat), 3 * d + 3 ≤ F →
    OEvalnQ (fun n => decide (n = 0)) F (rfindAlt d) 0
      = some (1, altQ d) := by
  intro d
  induction d with
  | zero =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 3 := ⟨F - 3, by omega⟩
    have e00 : Nat.pair 0 0 = 0 := rfl
    have e01 : Nat.pair 0 1 = 1 := rfl
    have g1 : (1 : Nat) ≤ F' + 1 := by omega
    simp [rfindAlt, OEvalnQ, e00, e01, altQ, g1]; decide
  | succ d ih =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 3 := ⟨F - 3, by omega⟩
    have ih3 : OEvalnQ (fun n => decide (n = 0)) (F' + 3) (rfindAlt d) 0
        = some (1, altQ d) := ih (F' + 3) (by omega)
    have ih2 : OEvalnQ (fun n => decide (n = 0)) (F' + 2) (rfindAlt d) 0
        = some (1, altQ d) := ih (F' + 2) (by omega)
    have ih1 : OEvalnQ (fun n => decide (n = 0)) (F' + 1) (rfindAlt d) 0
        = some (1, altQ d) := ih (F' + 1) (by omega)
    have hprec3 : OEvalnQ (fun n => decide (n = 0)) (F' + 3)
        (.prec (rfindAlt d) .query) (Nat.pair 0 0) = some (1, altQ d) := by
      have e00 : Nat.pair 0 0 = 0 := rfl
      simp [OEvalnQ, ih3, e00]
    have hprec1 : OEvalnQ (fun n => decide (n = 0)) (F' + 2)
        (.prec (rfindAlt d) .query) (Nat.pair 0 1)
        = some (0, altQ d + altQ d + 1) := by
      have hrec0 : OEvalnQ (fun n => decide (n = 0)) (F' + 1)
          (.prec (rfindAlt d) .query) (Nat.pair 0 0) = some (1, altQ d) := by
        have e00 : Nat.pair 0 0 = 0 := rfl
        simp [OEvalnQ, ih1, e00]
      have hcg : OEvalnQ (fun n => decide (n = 0)) (F' + 2) .query
          (Nat.pair 0 (Nat.pair 0 1)) = some (0, 1) := by
        have e1 : Nat.pair 0 (Nat.pair 0 1) = 1 := rfl
        rw [e1]
        have hg : (1 : Nat) ≤ F' + 1 := by omega
        simp [OEvalnQ, hg]
      have g1 : (1 : Nat) ≤ F' + 1 := by omega
      have e01 : Nat.pair 0 1 = 1 := rfl
      have g2 : Nat.pair 0 1 ≤ F' + 1 := by
        have e01 : Nat.pair 0 1 = 1 := rfl
        omega
      have g0F : Nat.pair 0 0 ≤ F' := by
        have e00 : Nat.pair 0 0 = 0 := rfl
        omega
      have g3 : Nat.pair 0 (Nat.pair 0 1) ≤ F' + 1 := by
        have e1 : Nat.pair 0 (Nat.pair 0 1) = 1 := rfl
        omega
      have hne : Nat.pair 0 (Nat.pair 0 1) ≠ 0 := by decide
      simp [OEvalnQ, ih1, ih2, hrec0, hcg, g1, g2, g0F, g3, hne]
    have hfin : OEvalnQ (fun n => decide (n = 0)) (F' + 3)
        (.rfind' (.prec (rfindAlt d) .query)) (Nat.pair 0 0)
        = some (1, altQ d + (altQ d + altQ d + 1)) := by
      have g1 : (1 : Nat) ≤ F' + 1 := by omega
      have g0 : Nat.pair 0 0 ≤ F' + 2 := by
        have e00 : Nat.pair 0 0 = 0 := rfl
        omega
      have g2 : Nat.pair 0 1 ≤ F' + 1 := by
        have e01 : Nat.pair 0 1 = 1 := rfl
        omega
      simp [OEvalnQ, hprec3, hprec1, g1, g0, g2, ← Nat.add_assoc]
    show OEvalnQ (fun n => decide (n = 0)) (F' + 3)
      (.rfind' (.prec (rfindAlt d) .query)) (Nat.pair 0 0)
      = some (1, altQ (d + 1))
    rw [hfin]
    have hq : altQ (d + 1) = altQ d + (altQ d + altQ d + 1) := by
      simp only [altQ]
      omega
    rw [hq]

theorem altCode_tmcost (d : Nat) :
    tmCost (fun n => decide (n = 0)) (3 * d + 4) (altCode d) 0
      = (3 * d + 4, altQ d) := by
  have h := rfindAlt_eval d (3 * d + 4) (by omega)
  simp [tmCost, altCode, OEvalnQ, h]

theorem altCode_oracleAttains (d : Nat) :
    OracleAttainsAt clockProd (3 * d + 4) (altQ d) :=
  ⟨altCode d, 0, fun n => decide (n = 0),
    by show codeSize (altCode d) * (0 + 1) = 3 * d + 4
       rw [codeSize_altCode]; omega,
    altCode_tmcost d⟩

/-! ## Empty tower instances (lower bounds at (size, 0))

`towerCode d` empty-attains 3d+11 at input 0, fuel 2d+7 (its size):
sizes 9,11,13,15 attain 14,17,20,23. These refute any empty bound
of size/2 form at x=0 and show the tower-sharp constant is at
least 3/2. DISCLOSED native chunks (kernel decide over evalB at
these fuels did not reduce in trial builds of similar instances;
axiom Lean.ofReduceBool). -/

def towerInner : Nat → OCode
  | 0 => .prec .query .query
  | d + 1 => .prec .succ (towerInner d)

def towerCode (d : Nat) : OCode :=
  .rfind' (.comp .right (.rfind' (towerInner d)))

theorem codeSize_towerInner : ∀ d, codeSize (towerInner d) = 2 * d + 3 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show codeSize (.prec .succ (towerInner d)) = 2 * (d + 1) + 3
    simp [codeSize, ih]
    omega

theorem codeSize_towerCode (d : Nat) : codeSize (towerCode d) = 2 * d + 7 := by
  simp [towerCode, codeSize, codeSize_towerInner]
  omega

theorem tower1_empty :
    tmCost (fun _ => false) 9 (towerCode 1) 0 = (9, 14) := by
  rw [← costB_eq_tmCost]; native_decide

theorem tower2_empty :
    tmCost (fun _ => false) 11 (towerCode 2) 0 = (11, 17) := by
  rw [← costB_eq_tmCost]; native_decide

theorem tower3_empty :
    tmCost (fun _ => false) 13 (towerCode 3) 0 = (13, 20) := by
  rw [← costB_eq_tmCost]; native_decide

theorem tower4_empty :
    tmCost (fun _ => false) 15 (towerCode 4) 0 = (15, 23) := by
  rw [← costB_eq_tmCost]; native_decide

theorem tower16_empty :
    tmCost (fun _ => false) 16
      (.pair (.pair (towerCode 2) (.rfind' .query)) .zero) 0 = (16, 18) := by
  rw [← costB_eq_tmCost]; native_decide

/-- Refutation of the candidate empty bound Phi(s,x) = s*(m(x)+2)
at product fuel (m(x) the second unpair component): the code
prec (prec query query) query (size 5) at input 278 = pair 16 6
(m = 6) empty-attains 69 queries at fuel 5*(278+1) = 1395, while
5*(6+2) = 40. DISCLOSED native chunk. -/
theorem phi_counterexample_eval :
    tmCost (fun _ => false) 1395
      (.prec (.prec .query .query) .query) 278 = (1395, 69) := by
  rw [← costB_eq_tmCost]; native_decide


/-! ## Path A item 2: M1, M2, M3 (loop_collapse_04)

M1 (head-sensitive rfind steps): through a prec-headed predicate,
rfind steps are at most sqrt(sqrt F)+1, not sqrt F+1, because the
final step is a successful prec evaluation at pair a y and
`prec_iter_le` bounds its second component y. M2 (prec intermediate
values): in a successful prec evaluation the recursive result i
satisfies i <= sqrt F (the cg guard pair a (pair m i) <= F forces
i*i <= F). M3 (empty interval-filling at (K,0)): the tower codes
are closed forms for all depths (towerCode_eval), junk padding
codes attain 0 queries at every size, and pair sums of towers
with pumps / rfind-pumps / junk / pair(pump,query) give the
EmptyAttainsAt families below. Together with prod_pump_capacity
([0,(K-1)/2] at every K) these families cover, by the arithmetic
in loop_collapse_04, every q in [(K+17)/2, (3K-3)/2] at odd K
(spectra arithmetic recorded there; the gap [(K+1)/2,(K+15)/2]
at (K,0) specifically remains open). -/

theorem le_pair_right (a b : Nat) : b ≤ Nat.pair a b := by
  unfold Nat.pair
  split
  · nlinarith [Nat.zero_le a]
  · omega

/-- M1: rfind steps through a prec-headed predicate are bounded by
sqrt(sqrt F)+1 (any oracle). The final step index y is the second
component of a successful prec evaluation, so `prec_iter_le`
applies; induction on fuel handles the recursion. -/
theorem rfind_prec_steps_le (O : Nat → Bool) : ∀ (F : Nat)
    (cf1 cg1 : OCode) (a m y q : Nat),
    OEvalnQ O (F + 1) (.rfind' (.prec cf1 cg1)) (Nat.pair a m)
      = some (y, q) →
    y ≤ Nat.sqrt (Nat.sqrt F) + 1 := by
  intro F
  induction F with
  | zero =>
    intro cf1 cg1 a m y q h
    by_cases hx : Nat.pair a m ≤ 0
    · cases hf : OEvalnQ O 1 (.prec cf1 cg1) (Nat.pair a m) with
      | none => simp [OEvalnQ, hx, hf] at h
      | some pf =>
        obtain ⟨yv, qx⟩ := pf
        by_cases hy : yv = 0
        · have h2 : OEvalnQ O 1 (.rfind' (.prec cf1 cg1)) (Nat.pair a m)
              = some (m, qx) := by simp [OEvalnQ, hx, hf, hy]
          rw [h2] at h
          simp at h
          obtain ⟨rfl, -⟩ := h
          have hm := prec_iter_le O 0 cf1 cg1 a m yv qx hf
          omega
        · have h2 : OEvalnQ O 1 (.rfind' (.prec cf1 cg1)) (Nat.pair a m)
              = none := by simp [OEvalnQ, hx, hf, hy]
          rw [h2] at h
          simp at h
    · simp [OEvalnQ, hx] at h
  | succ F ih =>
    intro cf1 cg1 a m y q h
    by_cases hx : Nat.pair a m ≤ F + 1
    · cases hf : OEvalnQ O (F + 1 + 1) (.prec cf1 cg1) (Nat.pair a m) with
      | none => simp [OEvalnQ, hx, hf] at h
      | some pf =>
        obtain ⟨yv, qx⟩ := pf
        by_cases hy : yv = 0
        · have h2 : OEvalnQ O (F + 1 + 1) (.rfind' (.prec cf1 cg1))
              (Nat.pair a m) = some (m, qx) := by
            simp [OEvalnQ, hx, hf, hy]
          rw [h2] at h
          simp at h
          obtain ⟨rfl, -⟩ := h
          have hm := prec_iter_le O (F + 1) cf1 cg1 a m yv qx hf
          have hs : Nat.sqrt (Nat.sqrt F) ≤ Nat.sqrt (Nat.sqrt (F + 1)) :=
            Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.le_succ F))
          omega
        · cases hrec : OEvalnQ O (F + 1) (.rfind' (.prec cf1 cg1))
              (Nat.pair a (m + 1)) with
          | none =>
            have h2 : OEvalnQ O (F + 1 + 1) (.rfind' (.prec cf1 cg1))
                (Nat.pair a m) = none := by
              simp [OEvalnQ, hx, hf, hy, hrec]
            rw [h2] at h
            simp at h
          | some pr =>
            obtain ⟨res, qr⟩ := pr
            have h2 : OEvalnQ O (F + 1 + 1) (.rfind' (.prec cf1 cg1))
                (Nat.pair a m) = some (res, qx + qr) := by
              simp [OEvalnQ, hx, hf, hy, hrec]
            rw [h2] at h
            simp at h
            obtain ⟨rfl, -⟩ := h
            have hres := ih cf1 cg1 a (m + 1) res qr hrec
            have hs : Nat.sqrt (Nat.sqrt F) ≤ Nat.sqrt (Nat.sqrt (F + 1)) :=
              Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.le_succ F))
            omega
    · simp [OEvalnQ, hx] at h

/-- M1 corollary: queries of a prec-headed rfind are at most
(sqrt(sqrt F)+2) times the predicate bound, via the unrolled
rfind clause of `query_bound_aux` and `rfind_prec_steps_le`. -/
theorem rfind_prec_bound (O : Nat → Bool) (F : Nat) (cf1 cg1 : OCode)
    (a m y q : Nat)
    (h : OEvalnQ O F (.rfind' (.prec cf1 cg1)) (Nat.pair a m)
      = some (y, q)) :
    q ≤ (Nat.sqrt (Nat.sqrt F) + 2) * Bnd (.prec cf1 cg1) F := by
  obtain ⟨_, _, hq⟩ := (query_bound_aux O F).2.2 (.prec cf1 cg1) a m y q h
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F =>
    have hy := rfind_prec_steps_le O F cf1 cg1 a m y q h
    have hs : Nat.sqrt (Nat.sqrt F) ≤ Nat.sqrt (Nat.sqrt (F + 1)) :=
      Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.le_succ F))
    have hsteps : y + 1 - m ≤ Nat.sqrt (Nat.sqrt (F + 1)) + 2 := by omega
    exact le_trans hq (Nat.mul_le_mul_right _ hsteps)

/-- M2: in a successful prec evaluation, the recursive result i
at the top level is at most sqrt F (any oracle; the cg guard
pair a (pair m i) <= F forces i*i <= F). -/
theorem prec_rec_le_sqrt (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (a m y q : Nat)
    (h : OEvalnQ O (F + 1) (.prec cf cg) (Nat.pair a (m + 1))
      = some (y, q)) :
    ∃ i qi, OEvalnQ O F (.prec cf cg) (Nat.pair a m) = some (i, qi)
      ∧ i ≤ Nat.sqrt F ∧ qi ≤ q := by
  have hx : Nat.pair a (m + 1) ≤ F := by
    by_contra hgt
    push_neg at hgt
    rw [OEvalnQ_none_of_gt O F (.prec cf cg) _ hgt] at h
    simp at h
  cases hf : OEvalnQ O (F + 1) cf a with
  | none => simp [OEvalnQ, hx, hf] at h
  | some pf =>
    obtain ⟨yf, qb⟩ := pf
    cases hrec : OEvalnQ O F (.prec cf cg) (Nat.pair a m) with
    | none => simp [OEvalnQ, hx, hf, hrec] at h
    | some pr =>
      obtain ⟨i, qi⟩ := pr
      cases hg : OEvalnQ O (F + 1) cg (Nat.pair a (Nat.pair m i)) with
      | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
      | some pg =>
        obtain ⟨z, qz⟩ := pg
        have hpair : z = y ∧ qb + qi + qz = q := by
          simpa [OEvalnQ, hx, hf, hrec, hg] using h
        obtain ⟨hy, hqeq⟩ := hpair
        have hz : Nat.pair a (Nat.pair m i) ≤ F := by
          by_contra hgt
          push_neg at hgt
          rw [OEvalnQ_none_of_gt O F cg _ hgt] at hg
          simp at hg
        have hi1 : i * i ≤ Nat.pair m i := sq_le_pair_right m i
        have hi2 : Nat.pair m i ≤ Nat.pair a (Nat.pair m i) :=
          le_pair_right a _
        have hi : i ≤ Nat.sqrt F :=
          Nat.le_sqrt.mpr (le_trans hi1 (le_trans hi2 hz))
        exact ⟨i, qi, rfl, hi, by omega⟩

/-! ## M3: general tower evaluations, junk codes, pair families -/

theorem towerInner_at_zero : ∀ (t F : Nat), 1 ≤ F →
    OEvalnQ (fun _ => false) F (towerInner (t + 1)) 0 = some (1, 0) := by
  intro t F hF
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  have e00 : Nat.pair 0 0 = 0 := rfl
  show OEvalnQ (fun _ => false) (F' + 1) (towerInner (t + 1)) (Nat.pair 0 0)
    = some (1, 0)
  simp [towerInner, OEvalnQ, e00]

theorem towerInner_at_one : ∀ (t F : Nat), 2 ≤ F →
    OEvalnQ (fun _ => false) F (towerInner t) (Nat.pair 0 1) = some (0, 3) := by
  intro t
  induction t with
  | zero =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 2 := ⟨F - 2, by omega⟩
    have e01 : Nat.pair 0 1 = 1 := rfl
    have g1 : Nat.pair 0 1 ≤ F' + 1 := by omega
    have g0 : Nat.pair 0 0 ≤ F' := by
      have e00 : Nat.pair 0 0 = 0 := rfl
      omega
    have ecg : Nat.pair 0 (Nat.pair 0 0) = 0 := rfl
    have hf : OEvalnQ (fun _ => false) (F' + 2) .query 0 = some (0, 1) := by
      simp [OEvalnQ]
    have hrec : OEvalnQ (fun _ => false) (F' + 1) (.prec .query .query)
        (Nat.pair 0 0) = some (0, 1) := by
      have hf1 : OEvalnQ (fun _ => false) (F' + 1) .query 0 = some (0, 1) := by
        simp [OEvalnQ]
      simp [OEvalnQ, hf1, g0]
    have hcg : OEvalnQ (fun _ => false) (F' + 2) .query
        (Nat.pair 0 (Nat.pair 0 0)) = some (0, 1) := by
      rw [ecg]
      simp [OEvalnQ]
    simp [towerInner, OEvalnQ, hf, hrec, hcg, g1, g0, ecg]
  | succ t ih =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 2 := ⟨F - 2, by omega⟩
    have ihF : OEvalnQ (fun _ => false) (F' + 1 + 1) (towerInner t)
        (Nat.pair 0 (Nat.pair 0 1)) = some (0, 3) := ih (F' + 1 + 1) (by omega)
    have ih0 : OEvalnQ (fun _ => false) (F' + 1) (.prec .succ (towerInner t))
        (Nat.pair 0 0) = some (1, 0) := towerInner_at_zero t (F' + 1) (by omega)
    have hf : OEvalnQ (fun _ => false) (F' + 2) .succ 0 = some (1, 0) := by
      simp [OEvalnQ]
    have e01 : Nat.pair 0 1 = 1 := rfl
    have g1 : Nat.pair 0 1 ≤ F' + 1 := by omega
    have g0 : Nat.pair 0 0 ≤ F' := by
      have e00 : Nat.pair 0 0 = 0 := rfl
      omega
    have gcg : Nat.pair 0 (Nat.pair 0 1) ≤ F' + 1 := by
      have e1 : Nat.pair 0 (Nat.pair 0 1) = 1 := rfl
      omega
    have e00 : Nat.pair 0 0 = 0 := rfl
    simp only [towerInner, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hf, ih0, ihF, g1, g0, gcg, e00] <;> simp [e00]
    exact ihF

theorem towerInner_at_two : ∀ (t F : Nat), 5 ≤ F →
    OEvalnQ (fun _ => false) F (towerInner t) (Nat.pair 0 2)
      = some (0, 3 * t + 5) := by
  intro t
  induction t with
  | zero =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 5 := ⟨F - 5, by omega⟩
    have ih1 : OEvalnQ (fun _ => false) (F' + 4) (.prec .query .query)
        (Nat.pair 0 1) = some (0, 3) := towerInner_at_one 0 (F' + 4) (by omega)
    have hf : OEvalnQ (fun _ => false) (F' + 5) .query 0 = some (0, 1) := by
      simp [OEvalnQ]
    have hcg : OEvalnQ (fun _ => false) (F' + 5) .query
        (Nat.pair 0 (Nat.pair 1 0)) = some (0, 1) := by
      have ecg : Nat.pair 0 (Nat.pair 1 0) = 4 := rfl
      rw [ecg]
      have hg4 : (4 : Nat) ≤ F' + 4 := by omega
      simp [OEvalnQ, hg4]
    have e01 : Nat.pair 0 1 = 1 := rfl
    have e02 : Nat.pair 0 2 = 4 := rfl
    have g2 : Nat.pair 0 2 ≤ F' + 4 := by omega
    have g1 : Nat.pair 0 1 ≤ F' + 3 := by omega
    show OEvalnQ (fun _ => false) (F' + 5) (.prec .query .query) (Nat.pair 0 2)
      = some (0, 5)
    unfold OEvalnQ
    simp only [Nat.unpaired, Nat.unpair_pair, hf, ih1, hcg, g2, g1]
    show ((guard True : Option Unit).bind fun _ =>
      (some (0, 1)).bind fun _base =>
      (OEvalnQ (fun _ => false) (F' + 4) (.prec .query .query)
        (Nat.pair 0 1)).bind fun i =>
      (OEvalnQ (fun _ => false) (F' + 5) .query
        (Nat.pair 0 (Nat.pair 1 i.1))).bind fun z =>
      some (z.1, _base.2 + i.2 + z.2)) = some (0, 5)
    simp only [ih1, hcg, Option.bind_some] <;> rfl
  | succ t ih =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 5 := ⟨F - 5, by omega⟩
    have ihF : OEvalnQ (fun _ => false) (F' + 5) (towerInner t)
        (Nat.pair 0 (Nat.pair 1 0)) = some (0, 3 * t + 5) :=
      ih (F' + 5) (by omega)
    have ih1 : OEvalnQ (fun _ => false) (F' + 4) (.prec .succ (towerInner t))
        (Nat.pair 0 1) = some (0, 3) := towerInner_at_one (t + 1) (F' + 4) (by omega)
    have hf : OEvalnQ (fun _ => false) (F' + 5) .succ 0 = some (1, 0) := by
      simp [OEvalnQ]
    have e01 : Nat.pair 0 1 = 1 := rfl
    have e02 : Nat.pair 0 2 = 4 := rfl
    have e120 : Nat.pair 1 0 = 2 := rfl
    have g2 : Nat.pair 0 2 ≤ F' + 4 := by omega
    have g1 : Nat.pair 0 1 ≤ F' + 3 := by omega
    have gcg : Nat.pair 0 (Nat.pair 1 0) ≤ F' + 4 := by
      have e1 : Nat.pair 0 (Nat.pair 1 0) = 4 := rfl
      omega
    show OEvalnQ (fun _ => false) (F' + 5) (.prec .succ (towerInner t))
      (Nat.pair 0 2) = some (0, 3 * (t + 1) + 5)
    unfold OEvalnQ
    simp only [Nat.unpaired, Nat.unpair_pair, hf, ih1, ihF, g2, g1, gcg]
    show ((guard True : Option Unit).bind fun _ =>
      (some (1, 0)).bind fun _base =>
      (OEvalnQ (fun _ => false) (F' + 4) (.prec .succ (towerInner t))
        (Nat.pair 0 1)).bind fun i =>
      (OEvalnQ (fun _ => false) (F' + 5) (towerInner t)
        (Nat.pair 0 (Nat.pair 1 i.1))).bind fun z =>
      some (z.1, _base.2 + i.2 + z.2)) = some (0, 3 * (t + 1) + 5)
    simp only [ih1, ihF, Option.bind_some] <;> simp
    try simp only [Option.some.injEq, Prod.mk.injEq]
    omega

theorem towerCode_eval : ∀ (t F : Nat), 2 * t + 9 ≤ F →
    OEvalnQ (fun _ => false) F (towerCode (t + 1)) 0 = some (2, 3 * t + 14) := by
  intro t F hF
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 2 * t + 9 := ⟨F - (2 * t + 9), by omega⟩
  have hTI0 : OEvalnQ (fun _ => false) (F' + 2 * t + 9) (towerInner (t + 1)) 0
      = some (1, 0) := towerInner_at_zero t _ (by omega)
  have hTI1a : OEvalnQ (fun _ => false) (F' + 2 * t + 8) (towerInner (t + 1))
      (Nat.pair 0 1) = some (0, 3) := towerInner_at_one (t + 1) _ (by omega)
  have hTI2 : OEvalnQ (fun _ => false) (F' + 2 * t + 7) (towerInner (t + 1))
      (Nat.pair 0 2) = some (0, 3 * t + 8) := by
    have h := towerInner_at_two (t + 1) (F' + 2 * t + 7) (by omega)
    calc OEvalnQ (fun _ => false) (F' + 2 * t + 7) (towerInner (t + 1))
          (Nat.pair 0 2)
        = some (0, 3 * (t + 1) + 5) := h
      _ = some (0, 3 * t + 8) := by congr 1 <;> omega
  have hu1 : Nat.unpair 1 = (0, 1) := by
    rw [← show Nat.pair 0 1 = 1 from rfl]
    exact Nat.unpair_pair 0 1
  have hu2 : Nat.unpair 2 = (1, 0) := by
    rw [← show Nat.pair 1 0 = 2 from rfl]
    exact Nat.unpair_pair 1 0
  have e01 : Nat.pair 0 1 = 1 := rfl
  have e02 : Nat.pair 0 2 = 4 := rfl
  have g00 : Nat.pair 0 0 ≤ F' + 2 * t + 8 := by
    have e00 : Nat.pair 0 0 = 0 := rfl
    omega
  have g01 : Nat.pair 0 1 ≤ F' + 2 * t + 7 := by omega
  have g02 : Nat.pair 0 2 ≤ F' + 2 * t + 6 := by omega
  have g1F : (1 : Nat) ≤ F' + 2 * t + 8 := by omega
  have g2F : (2 : Nat) ≤ F' + 2 * t + 6 := by omega
  have hcf0 : OEvalnQ (fun _ => false) (F' + 2 * t + 9)
      (.comp .right (.rfind' (towerInner (t + 1)))) 0 = some (1, 3) := by
    have hinner : OEvalnQ (fun _ => false) (F' + 2 * t + 9)
        (.rfind' (towerInner (t + 1))) 0 = some (1, 3) := by
      have e00 : Nat.pair 0 0 = 0 := rfl
      simp [OEvalnQ, hTI0, hTI1a, e00, g00, g01]
    simp [OEvalnQ, hinner, hu1, g1F]
  have hcf1 : OEvalnQ (fun _ => false) (F' + 2 * t + 8)
      (.comp .right (.rfind' (towerInner (t + 1)))) (Nat.pair 0 1)
      = some (1, 3) := by
    have hinner : OEvalnQ (fun _ => false) (F' + 2 * t + 8)
        (.rfind' (towerInner (t + 1))) (Nat.pair 0 1) = some (1, 3) := by
      simp [OEvalnQ, hTI1a, g01]
    simp [OEvalnQ, hinner, hu1, g1F, g01]
  have hcf2 : OEvalnQ (fun _ => false) (F' + 2 * t + 7)
      (.comp .right (.rfind' (towerInner (t + 1)))) (Nat.pair 0 2)
      = some (0, 3 * t + 8) := by
    have hinner : OEvalnQ (fun _ => false) (F' + 2 * t + 7)
        (.rfind' (towerInner (t + 1))) (Nat.pair 0 2) = some (2, 3 * t + 8) := by
      simp [OEvalnQ, hTI2, g02]
    simp [OEvalnQ, hinner, hu2, g2F, g02]
  show OEvalnQ (fun _ => false) (F' + 2 * t + 9) (towerCode (t + 1))
    (Nat.pair 0 0) = some (2, 3 * t + 14)
  cases hf0 : OEvalnQ (fun _ => false) (F' + 2 * t + 9)
      (.comp .right (.rfind' (towerInner (t + 1)))) (Nat.pair 0 0) with
  | none =>
    have hcf0' : OEvalnQ (fun _ => false) (F' + 2 * t + 9)
        (.comp .right (.rfind' (towerInner (t + 1)))) (Nat.pair 0 0)
        = some (1, 3) := hcf0
    rw [hf0] at hcf0'
    simp at hcf0'
  | some pf0 =>
    obtain ⟨y0, q0⟩ := pf0
    cases hf1 : OEvalnQ (fun _ => false) (F' + 2 * t + 8)
        (.comp .right (.rfind' (towerInner (t + 1)))) (Nat.pair 0 1) with
    | none => rw [hf1] at hcf1; simp at hcf1
    | some pf1 =>
      obtain ⟨y1, q1⟩ := pf1
      cases hf2 : OEvalnQ (fun _ => false) (F' + 2 * t + 7)
          (.comp .right (.rfind' (towerInner (t + 1)))) (Nat.pair 0 2) with
      | none => rw [hf2] at hcf2; simp at hcf2
      | some pf2 =>
        obtain ⟨y2, q2⟩ := pf2
        have h0 : y0 = 1 ∧ q0 = 3 := by
          have h0eq : (some (y0, q0) : Option (Nat × Nat)) = some (1, 3) := by
            rw [← hf0]; exact hcf0
          simpa using h0eq
        have h1 : 1 = y1 ∧ 3 = q1 := by
          rw [hcf1] at hf1; simp at hf1; exact hf1
        have h2 : 0 = y2 ∧ 3 * t + 8 = q2 := by
          rw [hcf2] at hf2; simp at hf2; exact hf2
        obtain ⟨rfl, rfl⟩ := h0
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨rfl, rfl⟩ := h2
        simp [towerCode, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hf0, hf1, hf2, g00, g01, g02] <;> try simp only [Option.some.injEq, Prod.mk.injEq]
        omega


theorem towerCode_tmcost : ∀ (t F : Nat), 2 * t + 9 ≤ F →
    tmCost (fun _ => false) F (towerCode (t + 1)) 0 = (F, 3 * t + 14) := by
  intro t F hF
  have h := towerCode_eval t F hF
  simp [tmCost, h]

def junkCode : Nat → OCode
  | 0 => .zero
  | s + 1 => .rfind' (junkCode s)

theorem junkCode_eval_zero : ∀ (s F : Nat), 1 ≤ F →
    OEvalnQ (fun _ => false) F (junkCode s) 0 = some (0, 0) := by
  intro s
  induction s with
  | zero =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp [junkCode, OEvalnQ]
  | succ s ih =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have h1 : OEvalnQ (fun _ => false) (F' + 1) (junkCode s) 0 = some (0, 0) :=
      ih (F' + 1) (by omega)
    have e00 : Nat.pair 0 0 = 0 := rfl
    simp [junkCode, OEvalnQ, h1, e00]

theorem codeSize_junkCode : ∀ s, codeSize (junkCode s) = s + 1 := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih =>
    show codeSize (.rfind' (junkCode s)) = s + 1 + 1
    simp [codeSize, ih]
    omega

theorem pair_tmcost_add (F : Nat) (hF : 1 ≤ F) (c1 c2 : OCode)
    (q1 q2 y1 y2 : Nat)
    (h1 : OEvalnQ (fun _ => false) F c1 0 = some (y1, q1))
    (h2 : OEvalnQ (fun _ => false) F c2 0 = some (y2, q2)) :
    tmCost (fun _ => false) F (.pair c1 c2) 0 = (F, q1 + q2) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  simp [tmCost, OEvalnQ, h1, h2]

theorem rfindpump_eval (F u : Nat) (hF : 1 ≤ F) :
    OEvalnQ (fun _ => false) F (.rfind' (pumpCode u)) 0 = some (0, u) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  have h1 : OEvalnQ (fun _ => false) (G + 1) (pumpCode u) 0 = some (0, u) := by
    have h := pump_empty_zero G u 0 (Nat.zero_le G)
    exact h
  have e00 : Nat.pair 0 0 = 0 := rfl
  simp [OEvalnQ, h1, e00]

theorem pumpQuery_eval (F u : Nat) (hF : 1 ≤ F) :
    OEvalnQ (fun _ => false) F (.pair (pumpCode u) .query) 0 = some (0, u + 1) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  have h1 : OEvalnQ (fun _ => false) (G + 1) (pumpCode u) 0 = some (0, u) :=
    pump_empty_zero G u 0 (Nat.zero_le G)
  have e00 : Nat.pair 0 0 = 0 := by unfold Nat.pair; split <;> omega
  simp only [OEvalnQ, h1, e00]
  simp [e00]

theorem rfindQuery_empty_eval (F : Nat) (hF : 1 ≤ F) :
    OEvalnQ (fun _ => false) F (.rfind' .query) 0 = some (0, 1) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  have e00 : Nat.pair 0 0 = 0 := by unfold Nat.pair; split <;> omega
  simp only [OEvalnQ, e00]
  simp [e00]

theorem pairQueryQuery_empty_eval (F : Nat) (hF : 1 ≤ F) :
    OEvalnQ (fun _ => false) F (.pair .query .query) 0 = some (0, 2) := by
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  have e00 : Nat.pair 0 0 = 0 := by unfold Nat.pair; split <;> omega
  simp [OEvalnQ, e00] <;> unfold Nat.pair <;> split <;> omega

/-- M3 family 1: tower + pump. -/
theorem tower_pump_empty (d u : Nat) (hd : 1 ≤ d) :
    EmptyAttainsAt clockProd (2 * d + 2 * u + 9) (3 * d + 11 + u) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  refine ⟨.pair (towerCode (t + 1)) (pumpCode u), 0, ?_, ?_⟩
  · show codeSize (.pair (towerCode (t + 1)) (pumpCode u)) * (0 + 1)
      = 2 * (t + 1) + 2 * u + 9
    simp [codeSize, codeSize_towerCode, codeSize_pumpCode]
    omega
  · have h1 : OEvalnQ (fun _ => false) (2 * (t + 1) + 2 * u + 9)
        (towerCode (t + 1)) 0 = some (2, 3 * t + 14) :=
      towerCode_eval t _ (by omega)
    have h2 : OEvalnQ (fun _ => false) (2 * (t + 1) + 2 * u + 9)
        (pumpCode u) 0 = some (0, u) := by
      have h := pump_empty_zero (2 * t + 2 * u + 10) u 0 (by omega)
      rwa [show 2 * t + 2 * u + 10 + 1 = 2 * (t + 1) + 2 * u + 9 by omega] at h
    have h := pair_tmcost_add _ (by omega) _ _ _ _ _ _ h1 h2
    calc tmCost (fun _ => false) (2 * (t + 1) + 2 * u + 9)
          (.pair (towerCode (t + 1)) (pumpCode u)) 0
        = (2 * (t + 1) + 2 * u + 9, 3 * t + 14 + u) := h
      _ = (2 * (t + 1) + 2 * u + 9, 3 * (t + 1) + 11 + u) := by
          exact Prod.ext rfl (by omega)

/-- M3 family 2: tower + rfind-wrapped pump. -/
theorem tower_rfindpump_empty (d u : Nat) (hd : 1 ≤ d) :
    EmptyAttainsAt clockProd (2 * d + 2 * u + 10) (3 * d + 11 + u) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  refine ⟨.pair (towerCode (t + 1)) (.rfind' (pumpCode u)), 0, ?_, ?_⟩
  · show codeSize (.pair (towerCode (t + 1)) (.rfind' (pumpCode u))) * (0 + 1)
      = 2 * (t + 1) + 2 * u + 10
    simp [codeSize, codeSize_towerCode, codeSize_pumpCode]
    omega
  · have h1 : OEvalnQ (fun _ => false) (2 * (t + 1) + 2 * u + 10)
        (towerCode (t + 1)) 0 = some (2, 3 * t + 14) :=
      towerCode_eval t _ (by omega)
    have h2 : OEvalnQ (fun _ => false) (2 * (t + 1) + 2 * u + 10)
        (.rfind' (pumpCode u)) 0 = some (0, u) :=
      rfindpump_eval _ u (by omega)
    have h := pair_tmcost_add _ (by omega) _ _ _ _ _ _ h1 h2
    calc tmCost (fun _ => false) (2 * (t + 1) + 2 * u + 10)
          (.pair (towerCode (t + 1)) (.rfind' (pumpCode u))) 0
        = (2 * (t + 1) + 2 * u + 10, 3 * t + 14 + u) := h
      _ = (2 * (t + 1) + 2 * u + 10, 3 * (t + 1) + 11 + u) := by
          exact Prod.ext rfl (by omega)

/-- M3 family 3: tower + pair(pump, query). -/
theorem tower_pumpQuery_empty (d u : Nat) (hd : 1 ≤ d) :
    EmptyAttainsAt clockProd (2 * d + 2 * u + 11) (3 * d + 12 + u) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  refine ⟨.pair (towerCode (t + 1)) (.pair (pumpCode u) .query), 0, ?_, ?_⟩
  · show codeSize (.pair (towerCode (t + 1)) (.pair (pumpCode u) .query))
        * (0 + 1) = 2 * (t + 1) + 2 * u + 11
    simp [codeSize, codeSize_towerCode, codeSize_pumpCode]
    omega
  · have h1 : OEvalnQ (fun _ => false) (2 * (t + 1) + 2 * u + 11)
        (towerCode (t + 1)) 0 = some (2, 3 * t + 14) :=
      towerCode_eval t _ (by omega)
    have h2 : OEvalnQ (fun _ => false) (2 * (t + 1) + 2 * u + 11)
        (.pair (pumpCode u) .query) 0 = some (0, u + 1) :=
      pumpQuery_eval _ u (by omega)
    have h := pair_tmcost_add _ (by omega) _ _ _ _ _ _ h1 h2
    calc tmCost (fun _ => false) (2 * (t + 1) + 2 * u + 11)
          (.pair (towerCode (t + 1)) (.pair (pumpCode u) .query)) 0
        = (2 * (t + 1) + 2 * u + 11, 3 * t + 14 + (u + 1)) := h
      _ = (2 * (t + 1) + 2 * u + 11, 3 * (t + 1) + 12 + u) := by
          exact Prod.ext rfl (by omega)

/-- M3 family 4: tower + junk (step-3 progression, residue 2 mod 3). -/
theorem tower_junk_empty (d s : Nat) (hd : 1 ≤ d) :
    EmptyAttainsAt clockProd (2 * d + s + 9) (3 * d + 11) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  refine ⟨.pair (towerCode (t + 1)) (junkCode s), 0, ?_, ?_⟩
  · show codeSize (.pair (towerCode (t + 1)) (junkCode s)) * (0 + 1)
      = 2 * (t + 1) + s + 9
    simp [codeSize, codeSize_towerCode, codeSize_junkCode]
    omega
  · have h1 : OEvalnQ (fun _ => false) (2 * (t + 1) + s + 9)
        (towerCode (t + 1)) 0 = some (2, 3 * t + 14) :=
      towerCode_eval t _ (by omega)
    have h2 : OEvalnQ (fun _ => false) (2 * (t + 1) + s + 9)
        (junkCode s) 0 = some (0, 0) :=
      junkCode_eval_zero s _ (by omega)
    have h := pair_tmcost_add _ (by omega) _ _ _ _ _ _ h1 h2
    calc tmCost (fun _ => false) (2 * (t + 1) + s + 9)
          (.pair (towerCode (t + 1)) (junkCode s)) 0
        = (2 * (t + 1) + s + 9, 3 * t + 14 + 0) := h
      _ = (2 * (t + 1) + s + 9, 3 * (t + 1) + 11) := by
          exact Prod.ext rfl (by omega)

/-- M3 family 5: (tower + rfind' query) + junk (residue 0 mod 3). -/
theorem tower_rfindq_junk_empty (d s : Nat) (hd : 1 ≤ d) :
    EmptyAttainsAt clockProd (2 * d + s + 12) (3 * d + 12) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  refine ⟨.pair (.pair (towerCode (t + 1)) (.rfind' .query)) (junkCode s), 0, ?_, ?_⟩
  · show codeSize (.pair (.pair (towerCode (t + 1)) (.rfind' .query))
        (junkCode s)) * (0 + 1) = 2 * (t + 1) + s + 12
    simp [codeSize, codeSize_towerCode, codeSize_junkCode]
    omega
  · have h1 : OEvalnQ (fun _ => false) (2 * (t + 1) + s + 12)
        (towerCode (t + 1)) 0 = some (2, 3 * t + 14) :=
      towerCode_eval t _ (by omega)
    have h2 : OEvalnQ (fun _ => false) (2 * (t + 1) + s + 12)
        (.rfind' .query) 0 = some (0, 1) :=
      rfindQuery_empty_eval _ (by omega)
    have hpair : OEvalnQ (fun _ => false) (2 * (t + 1) + s + 12)
        (.pair (towerCode (t + 1)) (.rfind' .query)) 0
        = some (Nat.pair 2 0, 3 * t + 14 + 1) := by
      obtain ⟨G, hG⟩ : ∃ G, 2 * (t + 1) + s + 12 = G + 1 :=
        ⟨2 * t + s + 13, by omega⟩
      rw [hG] at h1 h2 ⊢
      simp [OEvalnQ, h1, h2]
    have h3 : OEvalnQ (fun _ => false) (2 * (t + 1) + s + 12)
        (junkCode s) 0 = some (0, 0) :=
      junkCode_eval_zero s _ (by omega)
    have h := pair_tmcost_add _ (by omega) _ _ _ _ _ _ hpair h3
    calc tmCost (fun _ => false) (2 * (t + 1) + s + 12)
          (.pair (.pair (towerCode (t + 1)) (.rfind' .query)) (junkCode s)) 0
        = (2 * (t + 1) + s + 12, 3 * t + 14 + 1 + 0) := h
      _ = (2 * (t + 1) + s + 12, 3 * (t + 1) + 12) := by
          exact Prod.ext rfl (by omega)

/-- M3 family 6: (tower + pair query query) + junk (residue 1 mod 3). -/
theorem tower_pairqq_junk_empty (d s : Nat) (hd : 1 ≤ d) :
    EmptyAttainsAt clockProd (2 * d + s + 13) (3 * d + 13) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  refine ⟨.pair (.pair (towerCode (t + 1)) (.pair .query .query))
    (junkCode s), 0, ?_, ?_⟩
  · show codeSize (.pair (.pair (towerCode (t + 1)) (.pair .query .query))
        (junkCode s)) * (0 + 1) = 2 * (t + 1) + s + 13
    simp [codeSize, codeSize_towerCode, codeSize_junkCode]
    omega
  · have h1 : OEvalnQ (fun _ => false) (2 * (t + 1) + s + 13)
        (towerCode (t + 1)) 0 = some (2, 3 * t + 14) :=
      towerCode_eval t _ (by omega)
    have h2 : OEvalnQ (fun _ => false) (2 * (t + 1) + s + 13)
        (.pair .query .query) 0 = some (0, 2) :=
      pairQueryQuery_empty_eval _ (by omega)
    have hpair : OEvalnQ (fun _ => false) (2 * (t + 1) + s + 13)
        (.pair (towerCode (t + 1)) (.pair .query .query)) 0
        = some (Nat.pair 2 0, 3 * t + 14 + 2) := by
      obtain ⟨G, hG⟩ : ∃ G, 2 * (t + 1) + s + 13 = G + 1 :=
        ⟨2 * t + s + 14, by omega⟩
      rw [hG] at h1 h2 ⊢
      simp [OEvalnQ, h1, h2]
    have h3 : OEvalnQ (fun _ => false) (2 * (t + 1) + s + 13)
        (junkCode s) 0 = some (0, 0) :=
      junkCode_eval_zero s _ (by omega)
    have h := pair_tmcost_add _ (by omega) _ _ _ _ _ _ hpair h3
    calc tmCost (fun _ => false) (2 * (t + 1) + s + 13)
          (.pair (.pair (towerCode (t + 1)) (.pair .query .query))
            (junkCode s)) 0
        = (2 * (t + 1) + s + 13, 3 * t + 14 + 2 + 0) := h
      _ = (2 * (t + 1) + s + 13, 3 * (t + 1) + 13) := by
          exact Prod.ext rfl (by omega)


/-- M3 family 7: tower + pair query query directly (no junk):
fills the top endpoint q=3n-2 at odd K=2n+1. -/
theorem tower_pairqq_empty (d : Nat) (hd : 1 ≤ d) :
    EmptyAttainsAt clockProd (2 * d + 11) (3 * d + 13) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t + 1 := ⟨d - 1, by omega⟩
  refine ⟨.pair (towerCode (t + 1)) (.pair .query .query), 0, ?_, ?_⟩
  · show codeSize (.pair (towerCode (t + 1)) (.pair .query .query)) * (0 + 1)
      = 2 * (t + 1) + 11
    simp [codeSize, codeSize_towerCode]
    omega
  · have h1 : OEvalnQ (fun _ => false) (2 * (t + 1) + 11)
        (towerCode (t + 1)) 0 = some (2, 3 * t + 14) :=
      towerCode_eval t _ (by omega)
    have h2 : OEvalnQ (fun _ => false) (2 * (t + 1) + 11)
        (.pair .query .query) 0 = some (0, 2) :=
      pairQueryQuery_empty_eval _ (by omega)
    have h := pair_tmcost_add _ (by omega) _ _ _ _ _ _ h1 h2
    calc tmCost (fun _ => false) (2 * (t + 1) + 11)
          (.pair (towerCode (t + 1)) (.pair .query .query)) 0
        = (2 * (t + 1) + 11, 3 * t + 14 + 2) := h
      _ = (2 * (t + 1) + 11, 3 * (t + 1) + 13) := by congr 1 <;> omega

/-! ## Path A item 2a: M1-general head-sensitive rfind steps

`precSpine cf` holds when evaluation of cf at any input z always
evaluates some prec subcode at an input with second component
equal to z.unpair.2 (prec itself, a pair component at the same
input, the cg of a comp at the same input, or inside an rfind'
whose first cf evaluation is at the same first component). For
such cf, rfind steps are bounded by sqrt(sqrt F)+1 for every
oracle (`rfind_steps_le_general`), strictly stronger than the
sqrt F+1 from `query_bound_aux` when the spine is prec-headed.
Gated predicates pair (subFrom T) (prec succ tree) are
prec-spine-headed through their first component. -/

def precSpine : OCode → Bool
  | .prec _ _ => true
  | .pair cf1 cf2 => precSpine cf1 || precSpine cf2
  | .comp _ cf2 => precSpine cf2
  | .rfind' cf => precSpine cf
  | _ => false

theorem spine_prec_eval : ∀ (cf : OCode), precSpine cf = true →
    ∀ (O : Nat → Bool) (F z y q : Nat),
      OEvalnQ O F cf z = some (y, q) →
      ∃ (a' m' : Nat) (cf1 cg1 : OCode) (y' q' : Nat),
        m' = z.unpair.2 ∧
        OEvalnQ O F (.prec cf1 cg1) (Nat.pair a' m') = some (y', q') := by
  intro cf
  induction cf with
  | zero => intro h; simp [precSpine] at h
  | succ => intro h; simp [precSpine] at h
  | left => intro h; simp [precSpine] at h
  | right => intro h; simp [precSpine] at h
  | query => intro h; simp [precSpine] at h
  | pair cf1 cf2 ih1 ih2 =>
    intro hsp O F z y q h
    simp only [precSpine, Bool.or_eq_true] at hsp
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : z ≤ F
      · cases hf : OEvalnQ O (F + 1) cf1 z with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨y1, q1⟩ := pf
          cases hg : OEvalnQ O (F + 1) cf2 z with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨y2, q2⟩ := pg
            rcases hsp with h1 | h2
            · exact ih1 h1 O (F + 1) z y1 q1 hf
            · exact ih2 h2 O (F + 1) z y2 q2 hg
      · simp [OEvalnQ, hx] at h
  | comp cf1 cf2 ih1 ih2 =>
    intro hsp O F z y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : z ≤ F
      · cases hg : OEvalnQ O (F + 1) cf2 z with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ O (F + 1) cf1 yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            exact ih2 hsp O (F + 1) z yg qg hg
      · simp [OEvalnQ, hx] at h
  | prec cf1 cg1 ih1 ih2 =>
    intro hsp O F z y q h
    refine ⟨z.unpair.1, z.unpair.2, cf1, cg1, y, q, rfl, ?_⟩
    rw [Nat.pair_unpair]
    exact h
  | rfind' cf ih =>
    intro hsp O F z y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = z :=
        ⟨z.unpair.1, z.unpair.2, Nat.pair_unpair z⟩
      have hm2 : (Nat.pair a m).unpair.2 = m := by
        rw [Nat.unpair_pair]
      by_cases hx : Nat.pair a m ≤ F
      · cases hf : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          obtain ⟨a', m', cf1, cg1, y', q', hm', hev⟩ :=
            ih hsp O (F + 1) (Nat.pair a m) yv qx hf
          exact ⟨a', m', cf1, cg1, y', q', hm', hev⟩
      · simp [OEvalnQ, hx] at h

/-- M1-general: rfind steps through any prec-spine predicate end
at index at most sqrt(sqrt F)+1, for every oracle. -/
theorem rfind_steps_le_general (O : Nat → Bool) : ∀ (F : Nat)
    (cf : OCode), precSpine cf = true →
    ∀ (a m y q : Nat),
    OEvalnQ O (F + 1) (.rfind' cf) (Nat.pair a m) = some (y, q) →
    y ≤ Nat.sqrt (Nat.sqrt F) + 1 := by
  intro F
  induction F with
  | zero =>
    intro cf hsp a m y q h
    by_cases hx : Nat.pair a m ≤ 0
    · cases hf : OEvalnQ O 1 cf (Nat.pair a m) with
      | none => simp [OEvalnQ, hx, hf] at h
      | some pf =>
        obtain ⟨yv, qx⟩ := pf
        by_cases hy : yv = 0
        · have h2 : OEvalnQ O 1 (.rfind' cf) (Nat.pair a m)
              = some (m, qx) := by simp [OEvalnQ, hx, hf, hy]
          rw [h2] at h
          simp at h
          obtain ⟨rfl, -⟩ := h
          obtain ⟨a', m', cf1, cg1, y', q', hm', hev⟩ :=
            spine_prec_eval cf hsp O 1 (Nat.pair a m) yv qx hf
          have hm2 : (Nat.pair a m).unpair.2 = m := by
            rw [Nat.unpair_pair]
          rw [hm2] at hm'
          have hle := prec_iter_le O 0 cf1 cg1 a' m' y' q' hev
          omega
        · have h2 : OEvalnQ O 1 (.rfind' cf) (Nat.pair a m) = none := by
            simp [OEvalnQ, hx, hf, hy]
          rw [h2] at h
          simp at h
    · simp [OEvalnQ, hx] at h
  | succ F ih =>
    intro cf hsp a m y q h
    by_cases hx : Nat.pair a m ≤ F + 1
    · cases hf : OEvalnQ O (F + 1 + 1) cf (Nat.pair a m) with
      | none => simp [OEvalnQ, hx, hf] at h
      | some pf =>
        obtain ⟨yv, qx⟩ := pf
        by_cases hy : yv = 0
        · have h2 : OEvalnQ O (F + 1 + 1) (.rfind' cf) (Nat.pair a m)
              = some (m, qx) := by simp [OEvalnQ, hx, hf, hy]
          rw [h2] at h
          simp at h
          obtain ⟨rfl, -⟩ := h
          obtain ⟨a', m', cf1, cg1, y', q', hm', hev⟩ :=
            spine_prec_eval cf hsp O (F + 1 + 1) (Nat.pair a m) yv qx hf
          have hm2 : (Nat.pair a m).unpair.2 = m := by
            rw [Nat.unpair_pair]
          rw [hm2] at hm'
          have hle := prec_iter_le O (F + 1) cf1 cg1 a' m' y' q' hev
          have hs : Nat.sqrt (Nat.sqrt F) ≤ Nat.sqrt (Nat.sqrt (F + 1)) :=
            Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.le_succ F))
          omega
        · cases hrec : OEvalnQ O (F + 1) (.rfind' cf) (Nat.pair a (m + 1)) with
          | none =>
            have h2 : OEvalnQ O (F + 1 + 1) (.rfind' cf) (Nat.pair a m)
                = none := by simp [OEvalnQ, hx, hf, hy, hrec]
            rw [h2] at h
            simp at h
          | some pr =>
            obtain ⟨res, qr⟩ := pr
            have h2 : OEvalnQ O (F + 1 + 1) (.rfind' cf) (Nat.pair a m)
                = some (res, qx + qr) := by
              simp [OEvalnQ, hx, hf, hy, hrec]
            rw [h2] at h
            simp at h
            obtain ⟨rfl, -⟩ := h
            have hres := ih cf hsp a (m + 1) res qr hrec
            have hs : Nat.sqrt (Nat.sqrt F) ≤ Nat.sqrt (Nat.sqrt (F + 1)) :=
              Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.le_succ F))
            omega
    · simp [OEvalnQ, hx] at h

/-- M1-general corollary: query bound through prec-spine rfind. -/
theorem rfind_spine_bound (O : Nat → Bool) (F : Nat) (cf : OCode)
    (hsp : precSpine cf = true) (a m y q : Nat)
    (h : OEvalnQ O F (.rfind' cf) (Nat.pair a m) = some (y, q)) :
    q ≤ (Nat.sqrt (Nat.sqrt F) + 2) * Bnd cf F := by
  obtain ⟨_, _, hq⟩ := (query_bound_aux O F).2.2 cf a m y q h
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F =>
    have hy := rfind_steps_le_general O F cf hsp a m y q h
    have hs : Nat.sqrt (Nat.sqrt F) ≤ Nat.sqrt (Nat.sqrt (F + 1)) :=
      Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.le_succ F))
    have hsteps : y + 1 - m ≤ Nat.sqrt (Nat.sqrt (F + 1)) + 2 := by omega
    exact le_trans hq (Nat.mul_le_mul_right _ hsteps)

/-! ## Path A item 2b: M2 guard-coupling values

In successful evaluations, intermediate values at guarded calls
are bounded by the fuel: comp intermediates are at most F, rfind
outputs at most sqrt F, prec recursive values at most sqrt F
(`prec_rec_le_sqrt`, loop_collapse_04). These are the Out0
guard-coupling facts; the remaining step for a rank-independent
empty bound is stated in loop_collapse_05. -/

theorem rfind_out_le_sqrt (O : Nat → Bool) (F : Nat) (cf : OCode)
    (a m y q : Nat)
    (h : OEvalnQ O F (.rfind' cf) (Nat.pair a m) = some (y, q)) :
    y ≤ Nat.sqrt F :=
  ((query_bound_aux O F).2.2 cf a m y q h).2.1

theorem comp_mid_le (O : Nat → Bool) (F : Nat) (cf cg : OCode)
    (x z q : Nat)
    (h : OEvalnQ O (F + 1) (.comp cf cg) x = some (z, q)) :
    ∃ y q1 q2, OEvalnQ O (F + 1) cg x = some (y, q1)
      ∧ OEvalnQ O (F + 1) cf y = some (z, q2) ∧ y ≤ F ∧ q1 + q2 = q := by
  by_cases hx : x ≤ F
  · cases hg : OEvalnQ O (F + 1) cg x with
    | none => simp [OEvalnQ, hx, hg] at h
    | some pg =>
      obtain ⟨y, q1⟩ := pg
      cases hf : OEvalnQ O (F + 1) cf y with
      | none => simp [OEvalnQ, hx, hg, hf] at h
      | some pf =>
        obtain ⟨z', q2⟩ := pf
        simp [OEvalnQ, hx, hg, hf] at h
        obtain ⟨rfl, rfl⟩ := h
        have hy : y ≤ F := by
          by_contra hgt
          push_neg at hgt
          rw [OEvalnQ_none_of_gt O F cf y hgt] at hf
          simp at hf
        exact ⟨y, q1, q2, rfl, hf, hy, rfl⟩
  · simp [OEvalnQ, hx] at h

/-! ## Path A item 2c: gated wide-rfind empty instance

`subFrom T` computes T - t (truncated) by prec recursion on T;
its fuel guard forces T^4 <= F, so at fuel 412 only T <= 4 fits.
`gatedCode` is rfind'(pair (subFrom 4) (prec succ (queryTree 170))),
size 412, and empty-attains 1710 queries at (412, 0), above the
[0,n] U [n+9,3n-1] interval of loop_collapse_04 (3*206-1 = 617).
DISCLOSED native chunk (compiled evalB); the general gated
family statement is recorded as PL evidence in loop_collapse_05. -/

def constCode : Nat → OCode
  | 0 => .zero
  | n + 1 => .comp .succ (constCode n)

theorem codeSize_constCode : ∀ n, codeSize (constCode n) = 2 * n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show codeSize (.comp .succ (constCode n)) = 2 * (n + 1) + 1
    simp [codeSize, ih]
    omega

def subFrom : Nat → OCode
  | 0 => .prec .zero .zero
  | T + 1 => .prec (constCode (T + 1))
      (.comp (subFrom T) (.pair (constCode T) (.comp .left .right)))

theorem codeSize_subFrom : ∀ T, codeSize (subFrom T) = 2 * T * T + 8 * T + 3 := by
  intro T
  induction T with
  | zero => rfl
  | succ T ih =>
    show codeSize (.prec (constCode (T + 1))
      (.comp (subFrom T) (.pair (constCode T) (.comp .left .right))))
      = 2 * (T + 1) * (T + 1) + 8 * (T + 1) + 3
    simp [codeSize, codeSize_constCode, ih]
    ring

def queryTree : Nat → OCode
  | 0 => .query
  | n + 1 => .pair .query (queryTree n)

theorem codeSize_queryTree : ∀ n, codeSize (queryTree n) = 2 * n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show codeSize (.pair .query (queryTree n)) = 2 * (n + 1) + 1
    simp [codeSize, ih]
    omega

def gatedCode : OCode :=
  .rfind' (.pair (subFrom 4) (.prec .succ (queryTree 170)))

theorem codeSize_gatedCode : codeSize gatedCode = 412 := by
  simp [gatedCode, codeSize, codeSize_subFrom, codeSize_queryTree]

theorem gated_empty :
    tmCost (fun _ => false) 412 gatedCode 0 = (412, 1710) := by
  rw [← costB_eq_tmCost]; native_decide


/-! ## Path A item 2 (loop_collapse_06): Out0 function and spine-depth guard

`out0Val c x F` is the empty-oracle output value, read off the
evalB replica (fuel-indexed; on failed evaluations it defaults
to x, and the spec lemma only applies to successful ones). This
formalizes Out0 as a function. A uniform polynomial bound on
out0Val in x does not exist (pair nesting squares outputs:
iterated pair(succ,succ) gives ~x^(2^depth)), so the usable
bounds are the positional guard bounds of loop_collapse_05.

`sdSpine` is prec depth along the spine (through cg of prec and
comp, through predicates of rfind', max over pair components).
The guard lemma bounds the second unpair component at a
successful evaluation by iterated square roots of the fuel:
(m-1)^(2^(d-1)) <= 2^(2^(d-1)) * (sqrt(sqrt F)+2) for spine
depth d >= 1. Proof: spine_prec_eval_strong extracts a prec
evaluation at the same second component with full spine depth;
at a prec node the cg sub-evaluation at pred=m-1 has second
component pair(m-1,i) >= (m-1)^2, and induction on code through
cg applies. -/

def out0Val (c : OCode) (x F : Nat) : Nat :=
  match evalB (fun _ => false) (F + codeSize c + 1) F c x with
  | some (y, _) => y
  | none => x

theorem out0Val_spec (c : OCode) (x F y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    y = out0Val c x F := by
  have h2 : evalB (fun _ => false) (F + codeSize c + 1) F c x
      = some (y, q) := by
    rw [evalB_eq_OEvalnQ _ _ _ _ _ (by omega)]
    exact h
  simp [out0Val, h2]

def sdSpine : OCode → Nat
  | .prec _ cg => 1 + sdSpine cg
  | .pair cf cg => max (sdSpine cf) (sdSpine cg)
  | .comp _ cg => sdSpine cg
  | .rfind' cf => sdSpine cf
  | _ => 0

theorem sdSpine_pos_iff_spine (c : OCode) :
    precSpine c = true ↔ 1 ≤ sdSpine c := by
  induction c with
  | zero => simp [precSpine, sdSpine]
  | succ => simp [precSpine, sdSpine]
  | left => simp [precSpine, sdSpine]
  | right => simp [precSpine, sdSpine]
  | query => simp [precSpine, sdSpine]
  | pair cf cg ih1 ih2 =>
    simp only [precSpine, sdSpine, Bool.or_eq_true, ih1, ih2]
    omega
  | comp cf cg ih1 ih2 =>
    simp [precSpine, sdSpine, ih2]
  | prec cf cg ih1 ih2 =>
    simp [precSpine, sdSpine]
  | rfind' cf ih =>
    simp [precSpine, sdSpine, ih]

theorem spine_prec_eval_strong : ∀ (cf : OCode), precSpine cf = true →
    ∀ (O : Nat → Bool) (F z y q : Nat),
      OEvalnQ O F cf z = some (y, q) →
      ∃ (a' m' : Nat) (cf1 cg1 : OCode) (y' q' : Nat),
        m' = z.unpair.2 ∧ sdSpine (.prec cf1 cg1) = sdSpine cf ∧
        OEvalnQ O F (.prec cf1 cg1) (Nat.pair a' m') = some (y', q') := by
  intro cf
  induction cf with
  | zero => intro h; simp [precSpine] at h
  | succ => intro h; simp [precSpine] at h
  | left => intro h; simp [precSpine] at h
  | right => intro h; simp [precSpine] at h
  | query => intro h; simp [precSpine] at h
  | pair cf1 cf2 ih1 ih2 =>
    intro hsp O F z y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : z ≤ F
      · cases hf : OEvalnQ O (F + 1) cf1 z with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨y1, q1⟩ := pf
          cases hg : OEvalnQ O (F + 1) cf2 z with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨y2, q2⟩ := pg
            by_cases hle : sdSpine cf2 ≤ sdSpine cf1
            · have h1 : precSpine cf1 = true :=
                (sdSpine_pos_iff_spine cf1).mpr (by
                  have hpos : 1 ≤ sdSpine (.pair cf1 cf2) :=
                    (sdSpine_pos_iff_spine _).mp hsp
                  simp only [sdSpine] at hpos
                  omega)
              obtain ⟨a', m', c1, c2, y', q', hm', hsd, hev⟩ :=
                ih1 h1 O (F + 1) z y1 q1 hf
              refine ⟨a', m', c1, c2, y', q', hm', ?_, hev⟩
              rw [hsd]
              simp [sdSpine, hle]
            · have hle2 : sdSpine cf1 ≤ sdSpine cf2 := by omega
              have h2 : precSpine cf2 = true :=
                (sdSpine_pos_iff_spine cf2).mpr (by
                  have hpos : 1 ≤ sdSpine (.pair cf1 cf2) :=
                    (sdSpine_pos_iff_spine _).mp hsp
                  simp only [sdSpine] at hpos
                  omega)
              obtain ⟨a', m', c1, c2, y', q', hm', hsd, hev⟩ :=
                ih2 h2 O (F + 1) z y2 q2 hg
              refine ⟨a', m', c1, c2, y', q', hm', ?_, hev⟩
              rw [hsd]
              simp [sdSpine, hle2]
      · simp [OEvalnQ, hx] at h
  | comp cf1 cf2 ih1 ih2 =>
    intro hsp O F z y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : z ≤ F
      · cases hg : OEvalnQ O (F + 1) cf2 z with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ O (F + 1) cf1 yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨a', m', c1, c2, y', q', hm', hsd, hev⟩ :=
              ih2 hsp O (F + 1) z yg qg hg
            exact ⟨a', m', c1, c2, y', q', hm', hsd, hev⟩
      · simp [OEvalnQ, hx] at h
  | prec cf1 cg1 ih1 ih2 =>
    intro hsp O F z y q h
    refine ⟨z.unpair.1, z.unpair.2, cf1, cg1, y, q, rfl, rfl, ?_⟩
    rw [Nat.pair_unpair]
    exact h
  | rfind' cf ih =>
    intro hsp O F z y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = z :=
        ⟨z.unpair.1, z.unpair.2, Nat.pair_unpair z⟩
      have hm2 : (Nat.pair a m).unpair.2 = m := by
        rw [Nat.unpair_pair]
      by_cases hx : Nat.pair a m ≤ F
      · cases hf : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          obtain ⟨a', m', c1, c2, y', q', hm', hsd, hev⟩ :=
            ih hsp O (F + 1) (Nat.pair a m) yv qx hf
          exact ⟨a', m', c1, c2, y', q', hm', hsd, hev⟩
      · simp [OEvalnQ, hx] at h

theorem spine_depth_guard : ∀ (c : OCode) (d F x y q : Nat),
    sdSpine c = d → 1 ≤ d →
    OEvalnQ (fun _ => false) F c x = some (y, q) →
    (x.unpair.2 - 1) ^ (2 ^ (d - 1)) ≤ 2 ^ (2 ^ (d - 1)) * (Nat.sqrt (Nat.sqrt F) + 2) := by
  intro c
  induction c with
  | zero => intro d F x y q hd hd1 h; simp [sdSpine] at hd; omega
  | succ => intro d F x y q hd hd1 h; simp [sdSpine] at hd; omega
  | left => intro d F x y q hd hd1 h; simp [sdSpine] at hd; omega
  | right => intro d F x y q hd hd1 h; simp [sdSpine] at hd; omega
  | query => intro d F x y q hd hd1 h; simp [sdSpine] at hd; omega
  | pair cf1 cf2 ih1 ih2 =>
    intro d F x y q hd hd1 h
    have hdmax : max (sdSpine cf1) (sdSpine cf2) = d := hd
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf1 x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨y1, q1⟩ := pf
          cases hg : OEvalnQ (fun _ => false) (F + 1) cf2 x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨y2, q2⟩ := pg
            by_cases hle : sdSpine cf2 ≤ sdSpine cf1
            · have hmax : sdSpine cf1 = d := by
                simp only [sdSpine, Nat.max_eq_left hle] at hdmax
                exact hdmax
              exact ih1 d _ _ _ _ hmax hd1 hf
            · have hmax : sdSpine cf2 = d := by
                have hle2 : sdSpine cf1 ≤ sdSpine cf2 := by omega
                simp only [sdSpine, Nat.max_eq_right hle2] at hdmax
                exact hdmax
              exact ih2 d _ _ _ _ hmax hd1 hg
      · simp [OEvalnQ, hx] at h
  | comp cf1 cf2 ih1 ih2 =>
    intro d F x y q hd hd1 h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cf2 x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf1 yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            exact ih2 d _ _ _ _ hd hd1 hg
      · simp [OEvalnQ, hx] at h
  | prec cf1 cg1 ih1 ih2 =>
    intro d F x y q hd hd1 h
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
      ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
    have hm2 : (Nat.pair a m).unpair.2 = m := by
      rw [Nat.unpair_pair]
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : Nat.pair a m ≤ F
      · by_cases hcg : 1 ≤ sdSpine cg1
        · -- depth at least 2: use cg sub-evaluation at pred = m-1
          have hd' : d = sdSpine cg1 + 1 := by
            simp only [sdSpine] at hd
            omega
          cases m with
          | zero =>
            simp
          | succ m =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf1 a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              cases hrec : OEvalnQ (fun _ => false) F (.prec cf1 cg1)
                  (Nat.pair a m) with
              | none => simp [OEvalnQ, hx, hf, hrec] at h
              | some pr =>
                obtain ⟨i, qi⟩ := pr
                cases hg : OEvalnQ (fun _ => false) (F + 1) cg1
                    (Nat.pair a (Nat.pair m i)) with
                | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
                | some pg =>
                  obtain ⟨z, qz⟩ := pg
                  have hig : (Nat.pair a (Nat.pair m i)).unpair.2 - 1
                      = Nat.pair m i - 1 := by
                    rw [Nat.unpair_pair]
                  have hguard := ih2 (sdSpine cg1) _ _ _ _ rfl hcg hg
                  have hpairge : m * m ≤ Nat.pair m i := sq_le_pair_left m i
                  have hstep : (m * m - 1) ^ (2 ^ (sdSpine cg1 - 1))
                      ≤ 2 ^ (2 ^ (sdSpine cg1 - 1))
                        * (Nat.sqrt (Nat.sqrt (F + 1)) + 2) := by
                    have hle1 : m * m - 1 ≤ Nat.pair m i - 1 := by omega
                    have hle2 := Nat.pow_le_pow_left hle1 (2 ^ (sdSpine cg1 - 1))
                    rw [hig] at hguard
                    exact le_trans hle2 hguard
                  have hgoal : m ^ (2 ^ sdSpine cg1)
                      ≤ 2 ^ (2 ^ sdSpine cg1)
                        * (Nat.sqrt (Nat.sqrt (F + 1)) + 2) := by
                    by_cases hm2le : 2 ≤ m
                    · have hle1 : m * m ≤ 2 * (m * m - 1) := by
                        have h4 : 4 ≤ m * m := Nat.mul_le_mul hm2le hm2le
                        omega
                      have hpowle : (m * m) ^ (2 ^ (sdSpine cg1 - 1))
                          ≤ (2 * (m * m - 1)) ^ (2 ^ (sdSpine cg1 - 1)) :=
                        Nat.pow_le_pow_left hle1 _
                      have hmulpow : (2 * (m * m - 1)) ^ (2 ^ (sdSpine cg1 - 1))
                          = 2 ^ (2 ^ (sdSpine cg1 - 1))
                            * (m * m - 1) ^ (2 ^ (sdSpine cg1 - 1)) := by
                        rw [mul_pow]
                      have h2d : 2 * 2 ^ (sdSpine cg1 - 1) = 2 ^ sdSpine cg1 := by
                        obtain ⟨e, he⟩ : ∃ e, sdSpine cg1 = e + 1 :=
                          ⟨sdSpine cg1 - 1, by omega⟩
                        rw [he]
                        simp [pow_succ]
                        ring
                      have hpow2eq : (m * m) ^ (2 ^ (sdSpine cg1 - 1))
                          = m ^ (2 ^ sdSpine cg1) := by
                        rw [← pow_two m, ← pow_mul, h2d]
                      calc m ^ (2 ^ sdSpine cg1)
                          = (m * m) ^ (2 ^ (sdSpine cg1 - 1)) := hpow2eq.symm
                        _ ≤ (2 * (m * m - 1)) ^ (2 ^ (sdSpine cg1 - 1)) := hpowle
                        _ = 2 ^ (2 ^ (sdSpine cg1 - 1))
                            * (m * m - 1) ^ (2 ^ (sdSpine cg1 - 1)) := hmulpow
                        _ ≤ 2 ^ (2 ^ (sdSpine cg1 - 1))
                            * (2 ^ (2 ^ (sdSpine cg1 - 1))
                              * (Nat.sqrt (Nat.sqrt (F + 1)) + 2)) :=
                          Nat.mul_le_mul_left _ hstep
                        _ = 2 ^ (2 ^ sdSpine cg1)
                            * (Nat.sqrt (Nat.sqrt (F + 1)) + 2) := by
                          rw [← mul_assoc, ← pow_add, ← two_mul, h2d]
                    · have hm1 : m ≤ 1 := by omega
                      have hle : m ^ (2 ^ sdSpine cg1) ≤ 1 := by
                        calc m ^ (2 ^ sdSpine cg1)
                            ≤ 1 ^ (2 ^ sdSpine cg1) :=
                            Nat.pow_le_pow_left hm1 _
                          _ = 1 := by simp
                      have hpos : 0 < 2 ^ (2 ^ sdSpine cg1)
                          * (Nat.sqrt (Nat.sqrt (F + 1)) + 2) := by positivity
                      omega
                  rw [hm2, hd']
                  simp only [Nat.add_sub_cancel]
                  exact hgoal
        · -- spine depth exactly 1: prec_iter_le on the whole evaluation
          obtain ⟨a', m', c1, c2, y', q', hm', hsd', hev⟩ :=
            spine_prec_eval_strong (.prec cf1 cg1) (by simp [precSpine])
              (fun _ => false) (F + 1) (Nat.pair a m) y q h
          have hle := prec_iter_le (fun _ => false) F c1 c2 a' m' y' q' hev
          have hd1eq : d = 1 := by
            simp only [sdSpine] at hd
            omega
          rw [hm2] at hm'
          rw [hd1eq, hm2]
          show (m - 1) ^ 1 ≤ 2 ^ 1 * (Nat.sqrt (Nat.sqrt (F + 1)) + 2)
          simp only [pow_one]
          have hs : Nat.sqrt (Nat.sqrt F) ≤ Nat.sqrt (Nat.sqrt (F + 1)) :=
            Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (Nat.le_succ F))
          omega
      · simp [OEvalnQ, hx] at h
  | rfind' cf ih =>
    intro d F x y q hd hd1 h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      have hm2 : (Nat.pair a m).unpair.2 = m := by
        rw [Nat.unpair_pair]
      by_cases hx : Nat.pair a m ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          have hcf := ih d _ _ _ _ hd hd1 hf
          rw [hm2] at hcf ⊢
          exact hcf
      · simp [OEvalnQ, hx] at h


#print axioms not_richPad_clockProd
#print axioms not_richPad_clockProd0
#print axioms not_richPad_clockLinS2X
#print axioms not_richPad_clockLin2SX
#print axioms not_richPad_clockNat
#print axioms prod_pump_range_odd
#print axioms prod_pump_range_even
#print axioms prod_pump_capacity
#print axioms prodK4_oracle

/-! ## Path A item 2 (loop_collapse_07): vBoundU replay, pair tradeoff,
sqCode comp obstruction, conditional Phi-altQ arithmetic

`vBoundU` and `eval_empty_output_le_vBoundU` are replayed/adapted
from SquaredBoundShadow.lean (sqbound_05, attribution; that file is
the sqbound room's and is read-only here): the empty value-range
bound closing the comp ingredient. `pair_add_sq_four` is the
pair tradeoff guard: a successful guard pair a b <= F forces
(a+b)^2 <= 4F. `sqCode` iterates pair(succ,succ) composition:
its empty output at 0 is sqVal k >= 2^(2^k) - 1 with code size
linear in k, so the second unpair component of a comp inner
output exceeds any constant multiple of codeSize(comp) times
the outer input's second component. Hence an invariant of the
form C*codeSize c*(snd x + 2)*(F+1) cannot be closed by code
induction at the comp case by applying the IH to the outer code
at the inner output: the IH bound there exceeds the target by
an arbitrarily large factor. The actual query count of the
outer code at the transformed input is smaller (its own guards
force snd small when it succeeds with many iterations), so a
proof must use a guard-aware outer bound at transformed
inputs, not the plain (snd+2) potential. This is the same
pair-simultaneous/squaring wall the sqbound room hit in their
squared clock. `phiF_lt_altQ` and `phiF_altQ_conditional` are
the kernel arithmetic: IF the F-form bound held with C = 8,
then at (K,0), K = 3d+4, d >= 8, its value 16*(3d+4)*(3d+5)
is below altQ d. -/

theorem pair_eq_local (a b : Nat) :
    Nat.pair a b = if a < b then b * b + a else a * a + a + b := rfl

theorem pair_mono_local {u u' v v' : Nat} (hu : u ≤ u') (hv : v ≤ v') :
    Nat.pair u v ≤ Nat.pair u' v' := by
  rw [pair_eq_local, pair_eq_local]
  split_ifs with h1 h2 h2 h2 h2 <;> nlinarith [hu, hv,
    Nat.zero_le u, Nat.zero_le u', Nat.zero_le v, Nat.zero_le v']

theorem pair_add_sq_four (a b : Nat) :
    (a + b) * (a + b) ≤ 4 * Nat.pair a b := by
  rw [pair_eq_local]
  split_ifs with h
  · have hab : a ≤ b := by omega
    have hmono : (a + b) * (a + b) ≤ (2 * b) * (2 * b) := by
      apply Nat.mul_le_mul <;> omega
    have hbb : b * b ≤ b * b + a := by omega
    nlinarith [hmono, hbb]
  · have hab : b ≤ a := by omega
    have hmono : (a + b) * (a + b) ≤ (2 * a) * (2 * a) := by
      apply Nat.mul_le_mul <;> omega
    nlinarith [hmono]

theorem snd_unpair_le_sqrt_local (x : Nat) : x.unpair.2 ≤ Nat.sqrt x := by
  rw [Nat.le_sqrt]
  have h := sq_le_pair_right x.unpair.1 x.unpair.2
  rw [Nat.pair_unpair] at h
  exact h

theorem fst_unpair_le_sqrt_local (x : Nat) : x.unpair.1 ≤ Nat.sqrt x := by
  rw [Nat.le_sqrt]
  have h := sq_le_pair_left x.unpair.1 x.unpair.2
  rw [Nat.pair_unpair] at h
  exact h

/-- A successful evaluation at fuel `F+1` has input at most `F`
(top fuel guard; adapted from SquaredBoundShadow). -/
theorem eval_succ_guard_local {O : Nat → Bool} {F : Nat} {c : OCode}
    {z : Nat} {r : Nat × Nat} (h : OEvalnQ O (F + 1) c z = some r) :
    z ≤ F := by
  cases c <;> simp only [OEvalnQ] at h <;>
    (by_cases hz : z ≤ F
     · exact hz
     · simp [hz] at h)

/-- Empty value-range bound (adapted from SquaredBoundShadow
sqbound_05 `vBoundU`, attribution): bounds the output of any
successful empty evaluation of `c` at fuel `F` with input `x`. -/
def vBoundU (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, B => B + 1
  | .left, B => Nat.sqrt B
  | .right, B => Nat.sqrt B
  | .query, _ => 0
  | .pair cf cg, B => Nat.pair (vBoundU F cf B) (vBoundU F cg B)
  | .comp cf cg, B => vBoundU F cf (vBoundU F cg B)
  | .prec cf cg, _ => max (vBoundU F cf F) (vBoundU F cg F)
  | .rfind' _, _ => Nat.sqrt F

theorem vBoundU_mono (F : Nat) (c : OCode) : Monotone (vBoundU F c) := by
  induction c with
  | zero => intro x y _; simp [vBoundU]
  | succ => intro x y hxy; simp only [vBoundU]; omega
  | left => intro x y hxy; simp only [vBoundU]; exact Nat.sqrt_le_sqrt hxy
  | right => intro x y hxy; simp only [vBoundU]; exact Nat.sqrt_le_sqrt hxy
  | query => intro x y _; simp [vBoundU]
  | pair cf cg ihf ihg =>
    intro x y hxy
    simp only [vBoundU]
    exact pair_mono_local (ihf hxy) (ihg hxy)
  | comp cf cg ihf ihg =>
    intro x y hxy
    simp only [vBoundU]
    exact ihf (ihg hxy)
  | prec cf cg _ _ =>
    intro x y _
    simp [vBoundU]
  | rfind' cf _ =>
    intro x y _
    simp [vBoundU]

/-- Empty output bound by `vBoundU` (adapted from
SquaredBoundShadow sqbound_05, attribution). -/
theorem eval_empty_output_le_vBoundU :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → y ≤ vBoundU F c x := by
  intro F
  induction F with
  | zero =>
    intro c x y q h
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [vBoundU]
    | succ =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [vBoundU]
    | left =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [vBoundU]
      exact fst_unpair_le_sqrt_local x
    | right =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [vBoundU]
      exact snd_unpair_le_sqrt_local x
    | query =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨hy, rfl⟩ := h
      simp [vBoundU, hy]
    | pair cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihf x yf qf hf
            have h2 := ihg x yg qg hg
            simp only [vBoundU]
            exact pair_mono_local h1 h2
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihg x yg qg hg
            have h2 := ihf yg yf qf hf
            simp only [vBoundU]
            exact le_trans h2 ((vBoundU_mono (F + 1) cf) h1)
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have ha : a ≤ F := eval_succ_guard_local hf
            have h1 := ihf a yf qf hf
            simp only [vBoundU]
            refine le_trans h1 ?_
            refine le_trans ((vBoundU_mono (F + 1) cf) (by omega : a ≤ F + 1)) ?_
            exact Nat.le_max_left _ _
        | succ m =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                have hz : Nat.pair a (Nat.pair m i) ≤ F :=
                  eval_succ_guard_local hg
                have h1 := ihg _ z qz hg
                simp only [vBoundU]
                refine le_trans h1 ?_
                refine le_trans ((vBoundU_mono (F + 1) cg)
                  (by omega : Nat.pair a (Nat.pair m i) ≤ F + 1)) ?_
                exact Nat.le_max_right _ _
      · simp [OEvalnQ, hx] at h
    | rfind' cf ihf =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · have hmle : m ≤ Nat.sqrt F := by
          rw [Nat.le_sqrt]
          have hsq := sq_le_pair_right a m
          omega
        cases hf : OEvalnQ (fun _ => false) (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          by_cases hy : yv = 0
          · simp [OEvalnQ, hx, hf, hy] at h
            obtain ⟨rfl, rfl⟩ := h
            simp only [vBoundU]
            exact le_trans hmle (Nat.sqrt_le_sqrt (by omega))
          · cases hrec : OEvalnQ (fun _ => false) F (.rfind' cf)
                (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
            | some pr =>
              obtain ⟨res, qr⟩ := pr
              simp [OEvalnQ, hx, hf, hy, hrec] at h
              obtain ⟨rfl, rfl⟩ := h
              have h1 := ihF (.rfind' cf) _ res qr hrec
              simp only [vBoundU] at h1 ⊢
              exact le_trans h1 (Nat.sqrt_le_sqrt (by omega))
      · simp [OEvalnQ, hx] at h

/-- Iterated squaring code: `comp (pair succ succ) (sqCode k)`
squares (up to pairing) the previous output. -/
def sqCode : Nat → OCode
  | 0 => .succ
  | k + 1 => .comp (.pair .succ .succ) (sqCode k)

def sqVal : Nat → Nat
  | 0 => 1
  | k + 1 => Nat.pair (sqVal k + 1) (sqVal k + 1)

theorem codeSize_sqCode_le : ∀ k, codeSize (sqCode k) ≤ 6 * k + 1 := by
  intro k
  induction k with
  | zero => simp [sqCode, codeSize]
  | succ k ih =>
    simp only [sqCode, codeSize]
    omega

theorem sqVal_pair (k : Nat) :
    sqVal (k + 1) = Nat.pair (sqVal k + 1) (sqVal k + 1) := rfl

theorem sqVal_snd_succ (k : Nat) :
    (sqVal (k + 1)).unpair.2 = sqVal k + 1 := by
  rw [sqVal_pair, Nat.unpair_pair]

theorem sqVal_ge_pow : ∀ k, 2 ^ (2 ^ k) ≤ sqVal k + 1 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have hpair : sqVal (k + 1) + 1 = (sqVal k + 2) * (sqVal k + 2) := by
      rw [sqVal_pair, pair_eq_local]
      simp only [lt_self_iff_false, if_false]
      ring
    have hpow : (2 ^ (2 ^ k)) * (2 ^ (2 ^ k)) ≤ (sqVal k + 2) * (sqVal k + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 ^ (2 ^ (k + 1)) = (2 ^ (2 ^ k)) * (2 ^ (2 ^ k)) := by
      rw [pow_succ]
      rw [← pow_add]
      congr 1
      ring
    rw [h2, hpair]
    exact hpow

theorem sqCode_eval : ∀ (k F : Nat), sqVal k + 1 ≤ F →
    OEvalnQ (fun _ => false) F (sqCode k) 0 = some (sqVal k, 0) := by
  intro k
  induction k with
  | zero =>
    intro F hF
    have h0 : (0 : Nat) ≤ F - 1 := by omega
    cases F with
    | zero => simp [sqVal] at hF
    | succ G =>
      simp [sqCode, sqVal, OEvalnQ]
  | succ k ih =>
    intro F hF
    have h1 : sqVal k + 1 ≤ sqVal (k + 1) := by
      rw [sqVal_pair]
      have h := le_pair_right (sqVal k + 1) (sqVal k + 1)
      omega
    have hge : sqVal k + 1 ≤ F := by omega
    have hsub := ih F hge
    cases F with
    | zero => simp [sqVal] at hF
    | succ G =>
      have hguardF : (0 : Nat) ≤ G := Nat.zero_le G
      have hsucc : OEvalnQ (fun _ => false) (G + 1) .succ (sqVal k)
          = some (sqVal k + 1, 0) := by
        have hle : sqVal k ≤ G := by omega
        simp [OEvalnQ, hle]
      have hpair : OEvalnQ (fun _ => false) (G + 1) (.pair .succ .succ) (sqVal k)
          = some (Nat.pair (sqVal k + 1) (sqVal k + 1), 0) := by
        have hle2 : sqVal k ≤ G := by omega
        simp [OEvalnQ, hle2, hsucc]
      have hleG : sqVal k ≤ G := by omega
      have hcomp : OEvalnQ (fun _ => false) (G + 1)
          (.comp (.pair .succ .succ) (sqCode k)) 0
          = some (Nat.pair (sqVal k + 1) (sqVal k + 1), 0) := by
        simp [OEvalnQ, hguardF, hsub, hpair, hleG]
      show OEvalnQ (fun _ => false) (G + 1)
          (.comp (.pair .succ .succ) (sqCode k)) 0 = some (sqVal (k + 1), 0)
      rw [sqVal_pair]
      exact hcomp

theorem aux_pow_ge_mul_self : ∀ n, 4 ≤ n → n * n ≤ 2 ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have h2 : (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
    omega

/-- Exponential beats linear: some iterate of the squaring
tower exceeds any prescribed linear bound. -/
theorem exists_pow_tower_gt_linear (A : Nat) :
    ∃ k, A * (8 * k + 20) < 2 ^ (2 ^ k) := by
  refine ⟨A + 20, ?_⟩
  set k := A + 20 with hk
  have hk4 : 4 ≤ k := by omega
  have hkk : k * k ≤ 2 ^ k := aux_pow_ge_mul_self k hk4
  have h4 : 4 ≤ 2 ^ k := by
    calc (4 : Nat) ≤ k * k := by nlinarith [hk4]
      _ ≤ 2 ^ k := hkk
  have hsq : (2 ^ k) * (2 ^ k) ≤ 2 ^ (2 ^ k) := aux_pow_ge_mul_self _ h4
  have hlin : A * (8 * k + 20) < k * k * k := by
    have hAk : A ≤ k := by omega
    have hk20 : 20 ≤ k := by omega
    have h20k : 20 * k ≤ k * k := Nat.mul_le_mul hk20 (le_refl k)
    have hquad : 8 * k + 20 < k * k := by omega
    calc A * (8 * k + 20) ≤ k * (8 * k + 20) := Nat.mul_le_mul_right _ hAk
      _ < k * (k * k) := Nat.mul_lt_mul_of_pos_left hquad (by omega)
      _ = k * k * k := by ring
  have hk_le : k ≤ 2 ^ k := le_trans (Nat.le_mul_of_pos_right k (by omega)) hkk
  have hle : k * k * k ≤ 2 ^ (2 ^ k) := by
    calc k * k * k ≤ (2 ^ k) * (2 ^ k) := Nat.mul_le_mul hkk hk_le
      _ ≤ 2 ^ (2 ^ k) := hsq
  omega

/-- Comp-case induction obstruction for the (snd x + 2)
potential: for every constant C there is a comp code whose
inner empty output `z` at input 0 satisfies
snd z + 2 > C * codeSize (comp cf0 (sqCode)) * (snd 0 + 2) /
codeSize cf0 form; precisely
`C * codeSize (.comp cf0 (sqCode k)) * 2 * codeSize cf0
  < (snd (sqVal k) + 2) * codeSize cf0` rearranged below as
`C * codeSize (.comp cf0 (sqCode k)) * 2 * 5 < (snd (sqVal k)+2) * 5`
is implied by the displayed inequality with cf0 size 5.
The statement proved: the IH bound for cf0 at the transformed
input z (proportional to snd z + 2) exceeds C times the target
bound for the comp code at input 0 (proportional to
codeSize(comp) * (snd 0 + 2)) by any prescribed factor. -/
theorem comp_potential_obstruction (C : Nat) :
    ∃ k, C * codeSize (.comp (.prec .query .query) (sqCode k)) * 2
      < (sqVal (k + 1)).unpair.2 + 2 := by
  obtain ⟨j, hj⟩ := exists_pow_tower_gt_linear (C * 14 + 14)
  refine ⟨j, ?_⟩
  have hsize : codeSize (.comp (.prec .query .query) (sqCode j))
      = 4 + codeSize (sqCode j) := by simp [codeSize]
  have hle : codeSize (sqCode j) ≤ 6 * j + 1 := codeSize_sqCode_le j
  have hsnd : (sqVal (j + 1)).unpair.2 + 2 = sqVal j + 3 := by
    rw [sqVal_snd_succ]
  have hge : 2 ^ (2 ^ j) ≤ sqVal j + 1 := sqVal_ge_pow j
  rw [hsnd, hsize]
  have hC : C * (4 + codeSize (sqCode j)) * 2 ≤ (C * 14 + 14) * (8 * j + 20) := by
    have h1 : C * (4 + codeSize (sqCode j)) * 2 ≤ C * (4 + (6 * j + 1)) * 2 := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      omega
    refine le_trans h1 ?_
    have hA : 0 < C * 14 + 14 := by omega
    have h2 : C * (4 + (6 * j + 1)) * 2 = C * (12 * j + 10) := by ring
    rw [h2]
    have h3 : C * 14 + 14 ≥ 1 := by omega
    nlinarith [Nat.zero_le (C * j), Nat.zero_le C, Nat.zero_le j]
  omega

theorem altQ_eq : ∀ d, 2 * altQ d + 1 = 5 * 3 ^ d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [altQ, pow_succ] at *
    omega

set_option maxHeartbeats 400000 in
/-- Kernel arithmetic: IF the F-form empty bound held with
C = 8, at (K,0) with K = 3d+4 its value would be
16*(3d+4)*(3d+5), below altQ d for d >= 8. -/
theorem phiF_lt_altQ : ∀ d, 8 ≤ d →
    16 * (3 * d + 4) * (3 * d + 5) < altQ d := by
  intro d hd
  have hkey : ∀ d, 8 ≤ d →
      32 * (3 * d + 4) * (3 * d + 5) + 2 ≤ 5 * 3 ^ d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hpoly : 32 * (3 * (m + 1) + 4) * (3 * (m + 1) + 5) + 2
          ≤ 3 * (32 * (3 * m + 4) * (3 * m + 5) + 2) := by
        have key : 32 * (3 * (m + 1) + 4) * (3 * (m + 1) + 5) + 2
            + (576 * (m * m) + 1152 * m + 132)
            = 3 * (32 * (3 * m + 4) * (3 * m + 5) + 2) := by ring
        omega
      refine le_trans hpoly ?_
      have h3 : 3 * (32 * (3 * m + 4) * (3 * m + 5) + 2) ≤ 3 * (5 * 3 ^ m) :=
        Nat.mul_le_mul_left 3 ih
      refine le_trans h3 ?_
      have e : 5 * 3 ^ (m + 1) = 3 * (5 * 3 ^ m) := by
        rw [pow_succ]; ring
      rw [e]
  have h1 := hkey d hd
  have e : 5 * 3 ^ d = 2 * altQ d + 1 := (altQ_eq d).symm
  have hle : 32 * (3 * d + 4) * (3 * d + 5) + 2 ≤ 2 * altQ d + 1 :=
    le_trans h1 (le_of_eq e)
  have hT : 32 * (3 * d + 4) * (3 * d + 5) < 2 * altQ d :=
    Nat.lt_of_succ_le (Nat.le_of_succ_le_succ hle)
  have h16eq : 2 * (16 * (3 * d + 4) * (3 * d + 5))
      = 32 * (3 * d + 4) * (3 * d + 5) := by ring
  have hlt2 : 2 * (16 * (3 * d + 4) * (3 * d + 5)) < 2 * altQ d := by
    rw [h16eq]
    exact hT
  exact lt_of_mul_lt_mul_left hlt2 (Nat.zero_le 2)

/-- Conditional consequence: IF the F-form bound
`q <= 8 * codeSize c * (snd x + 2) * (F + 1)` held for all
successful empty evaluations, THEN every empty-attained
query count at product fuel (codeSize c, 0) with
codeSize c = 3d+4, d >= 8, is below altQ d, i.e. the oracle
family altCode would give GAP-PERSISTS. The hypothesis is
NOT proved here; the comp obstruction above shows the plain
potential cannot close the induction. -/
theorem phiF_altQ_conditional
    (hPhi : ∀ (c : OCode) (F x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) →
      q ≤ 8 * codeSize c * (x.unpair.2 + 2) * (F + 1))
    (d : Nat) (hd : 8 ≤ d) (c : OCode) (hs : codeSize c = 3 * d + 4)
    (y q : Nat)
    (h : OEvalnQ (fun _ => false) (codeSize c) c 0 = some (y, q)) :
    q < altQ d := by
  have hq := hPhi c (codeSize c) 0 y q h
  have h0 : (0 : Nat).unpair.2 = 0 := rfl
  rw [h0, hs] at hq
  have hlt := phiF_lt_altQ d hd
  calc q ≤ 8 * (3 * d + 4) * (0 + 2) * (3 * d + 4 + 1) := hq
    _ = 16 * (3 * d + 4) * (3 * d + 5) := by ring
    _ < altQ d := hlt



/-! ## Path A item 2 (loop_collapse_08): two-factor guard-aware bound EB

`EB F c x` is a fuel-recursive two-factor bound: the comp term
takes min of the guard-range maximum of the outer code over
inputs up to `vBoundU F cg x` and the input-independent `Bnd`
bound; prec/rfind terms take maxima over guard-bounded inputs
`z <= F`. Soundness (`eval_empty_le_EB`, next section) is by
fuel induction with code induction inside, following the
`query_bound_aux` pattern. The sqCode tower disposition:
EB at sqCode is small (kernel `EB_sqCode_le`) because the
comp min with Bnd (pair succ succ) = 5 kills the tower growth
that refutes the plain (snd+2) potential; raw output magnitude
is the wrong factor (sqCode queries are 0), guard-bounded
inputs are the right ones. Conversely EB still overestimates
through EBmaxOf at rfind levels: `EB_rfindNest_crossing`
(kernel) shows EB at fuel 3d+4 for pair (rfindNest (3d+1)) zero
is at least 3^(3d+1) > altQ d, so the EBmax form as defined is
too weak for the altQ comparison; the corrected form must sum
over actual step inputs (pair a j, j increasing) instead of
taking EBmaxOf at each rfind step. -/

def EBmaxOf (f : OCode → Nat → Nat) (c : OCode) : Nat → Nat
  | 0 => f c 0
  | B + 1 => max (EBmaxOf f c B) (f c (B + 1))

theorem le_EBmaxOf {f : OCode → Nat → Nat} {c : OCode} {B z : Nat}
    (hz : z ≤ B) : f c z ≤ EBmaxOf f c B := by
  induction B generalizing z with
  | zero =>
    have hz0 : z = 0 := by omega
    subst hz0
    exact le_rfl
  | succ B ih =>
    by_cases hle : z ≤ B
    · exact le_trans (ih hle) (le_max_left _ _)
    · have hz1 : z = B + 1 := by omega
      subst hz1
      exact le_max_right _ _

theorem EBmaxOf_mono_B {f : OCode → Nat → Nat} {c : OCode} {B B' : Nat}
    (h : B ≤ B') : EBmaxOf f c B ≤ EBmaxOf f c B' := by
  induction B', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (le_max_left _ _)

theorem EBmaxOf_mono_f {f g : OCode → Nat → Nat} {c : OCode}
    (hfg : ∀ x, f c x ≤ g c x) (B : Nat) :
    EBmaxOf f c B ≤ EBmaxOf g c B := by
  induction B with
  | zero => exact hfg 0
  | succ B ih =>
    simp only [EBmaxOf]
    exact max_le_max ih (hfg (B + 1))

theorem EBmaxOf_le {f : OCode → Nat → Nat} {c : OCode} {B M : Nat}
    (h : ∀ z, z ≤ B → f c z ≤ M) : EBmaxOf f c B ≤ M := by
  induction B with
  | zero => exact h 0 le_rfl
  | succ B ih =>
    have h1 := ih (fun z hz => h z (by omega))
    have h2 := h (B + 1) le_rfl
    simp only [EBmaxOf]
    omega

/-- Max of a plain Nat-to-Nat function over inputs up to B;
used inside EBstep where the recursive call is applied to a
subcode (structural recursion needs full applications). -/
def EBmaxOfC (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | B + 1 => max (EBmaxOfC g B) (g (B + 1))

theorem le_EBmaxOfC {g : Nat → Nat} {B z : Nat}
    (hz : z ≤ B) : g z ≤ EBmaxOfC g B := by
  induction B generalizing z with
  | zero =>
    have hz0 : z = 0 := by omega
    subst hz0
    exact le_rfl
  | succ B ih =>
    by_cases hle : z ≤ B
    · exact le_trans (ih hle) (le_max_left _ _)
    · have hz1 : z = B + 1 := by omega
      subst hz1
      exact le_max_right _ _

theorem EBmaxOfC_mono_B {g : Nat → Nat} {B B' : Nat}
    (h : B ≤ B') : EBmaxOfC g B ≤ EBmaxOfC g B' := by
  induction B', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (le_max_left _ _)

theorem EBmaxOfC_mono_f {g h : Nat → Nat}
    (hfg : ∀ x, g x ≤ h x) (B : Nat) :
    EBmaxOfC g B ≤ EBmaxOfC h B := by
  induction B with
  | zero => exact hfg 0
  | succ B ih =>
    simp only [EBmaxOfC]
    exact max_le_max ih (hfg (B + 1))

theorem EBmaxOfC_le {g : Nat → Nat} {B M : Nat}
    (h : ∀ z, z ≤ B → g z ≤ M) : EBmaxOfC g B ≤ M := by
  induction B with
  | zero => exact h 0 le_rfl
  | succ B ih =>
    have h1 := ih (fun z hz => h z (by omega))
    have h2 := h (B + 1) le_rfl
    simp only [EBmaxOfC]
    omega

/-- One fuel step of the two-factor bound, given the previous
fuel's bound function `prev`. -/
def EBstep (prev : OCode → Nat → Nat) (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 1
  | .succ, _ => 1
  | .left, _ => 1
  | .right, _ => 1
  | .query, _ => 1
  | .pair cf cg, x => EBstep prev F cf x + EBstep prev F cg x
  | .comp cf cg, x => EBstep prev F cg x
      + min (EBmaxOfC (EBstep prev F cf) (vBoundU (F + 1) cg x))
            (Bnd cf (F + 1))
  | .prec cf cg, x => (x.unpair.2 + 2) * EBstep prev F cf x.unpair.1
      + (x.unpair.2 + 1) * EBmaxOfC (EBstep prev F cg) F
      + EBmaxOf prev (.prec cf cg) F
  | .rfind' cf, _ => (Nat.sqrt (F + 1) + 2) * EBmaxOfC (EBstep prev F cf) F

def EB : Nat → OCode → Nat → Nat
  | 0 => fun _ _ => 0
  | F + 1 => EBstep (EB F) F

theorem EB_succ (F : Nat) (c : OCode) (x : Nat) :
    EB (F + 1) c x = EBstep (EB F) F c x := rfl

theorem EBstep_pair (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBstep prev F (.pair cf cg) x = EBstep prev F cf x + EBstep prev F cg x := rfl

theorem EBstep_comp (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBstep prev F (.comp cf cg) x = EBstep prev F cg x
      + min (EBmaxOfC (EBstep prev F cf) (vBoundU (F + 1) cg x)) (Bnd cf (F + 1)) := rfl

theorem EBstep_prec (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBstep prev F (.prec cf cg) x
      = (x.unpair.2 + 2) * EBstep prev F cf x.unpair.1
        + (x.unpair.2 + 1) * EBmaxOfC (EBstep prev F cg) F
        + EBmaxOf prev (.prec cf cg) F := rfl

theorem EBstep_rfind (prev : OCode → Nat → Nat) (F : Nat) (cf : OCode) (x : Nat) :
    EBstep prev F (.rfind' cf) x
      = (Nat.sqrt (F + 1) + 2) * EBmaxOfC (EBstep prev F cf) F := rfl

theorem EBstep_leaf (prev : OCode → Nat → Nat) (F : Nat) (x : Nat) :
    EBstep prev F .zero x = 1 ∧ EBstep prev F .succ x = 1 ∧
    EBstep prev F .left x = 1 ∧ EBstep prev F .right x = 1 ∧
    EBstep prev F .query x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem vBoundU_mono_F : ∀ {F F' : Nat}, F ≤ F' → ∀ (c : OCode) (B : Nat),
    vBoundU F c B ≤ vBoundU F' c B := by
  intro F F' hFF
  intro c
  induction c with
  | zero => intro B; simp [vBoundU]
  | succ => intro B; simp [vBoundU]
  | left => intro B; simp only [vBoundU]; exact le_rfl
  | right => intro B; simp only [vBoundU]; exact le_rfl
  | query => intro B; simp [vBoundU]
  | pair cf cg ihf ihg =>
    intro B
    simp only [vBoundU]
    exact pair_mono_local (ihf B) (ihg B)
  | comp cf cg ihf ihg =>
    intro B
    simp only [vBoundU]
    exact le_trans (ihf (vBoundU F cg B))
      ((vBoundU_mono F' cf) (ihg B))
  | prec cf cg ihf ihg =>
    intro B
    simp only [vBoundU]
    refine max_le_max ?_ ?_
    · exact le_trans (ihf F) ((vBoundU_mono F' cf) hFF)
    · exact le_trans (ihg F) ((vBoundU_mono F' cg) hFF)
  | rfind' cf _ =>
    intro B
    simp only [vBoundU]
    exact Nat.sqrt_le_sqrt hFF

/-- EBstep is monotone in both the previous-fuel function and
the fuel parameter. -/
theorem EBstep_mono {f g : OCode → Nat → Nat} {F F' : Nat}
    (hfg : ∀ c x, f c x ≤ g c x) (hFF : F ≤ F') :
    ∀ (c : OCode) (x : Nat), EBstep f F c x ≤ EBstep g F' c x := by
  intro c
  induction c with
  | zero => intro x; exact le_rfl
  | succ => intro x; exact le_rfl
  | left => intro x; exact le_rfl
  | right => intro x; exact le_rfl
  | query => intro x; exact le_rfl
  | pair cf cg ihf ihg =>
    intro x
    rw [EBstep_pair, EBstep_pair]
    exact Nat.add_le_add (ihf x) (ihg x)
  | comp cf cg ihf ihg =>
    intro x
    rw [EBstep_comp, EBstep_comp]
    refine Nat.add_le_add (ihg x) ?_
    refine min_le_min ?_ (Bnd_mono cf (by omega))
    refine le_trans (EBmaxOfC_mono_f (fun z => ihf z) _) ?_
    · exact EBmaxOfC_mono_B (vBoundU_mono_F (by omega) cg x)
  | prec cf cg ihf ihg =>
    intro x
    rw [EBstep_prec, EBstep_prec]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · exact Nat.mul_le_mul_left _ (ihf x.unpair.1)
    · refine Nat.mul_le_mul_left _ ?_
      refine le_trans (EBmaxOfC_mono_f (fun z => ihg z) F) ?_
      · exact EBmaxOfC_mono_B hFF
    · exact le_trans (EBmaxOf_mono_f (fun x => hfg (.prec cf cg) x) F)
        (EBmaxOf_mono_B hFF)
  | rfind' cf ihf =>
    intro x
    rw [EBstep_rfind, EBstep_rfind]
    refine Nat.mul_le_mul ?_ ?_
    · exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 2
    · refine le_trans (EBmaxOfC_mono_f (fun z => ihf z) F) ?_
      · exact EBmaxOfC_mono_B hFF

theorem EB_mono_step : ∀ (F : Nat) (c : OCode) (x : Nat),
    EB F c x ≤ EB (F + 1) c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c x
    rw [EB_succ (F + 1), EB_succ F]
    exact EBstep_mono ihF (Nat.le_succ F) c x

theorem EB_mono_le {F G : Nat} (h : F ≤ G) (c : OCode) (x : Nat) :
    EB F c x ≤ EB G c x := by
  induction G, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (EB_mono_step m c x)

/-- sqCode disposition for EB: the tower is small under EB
because the comp min with Bnd (pair succ succ) = 5 bounds
each squaring step, unlike the plain (snd+2) potential. -/
theorem EB_sqCode_le : ∀ (k F : Nat), EB F (sqCode k) 0 ≤ 5 * (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro F
    cases F with
    | zero => simp [EB]
    | succ F =>
      rw [EB_succ]
      show EBstep (EB F) F .succ 0 ≤ 5 * (0 + 1)
      simp only [EBstep]
      omega
  | succ k ih =>
    intro F
    cases F with
    | zero => simp [EB]
    | succ F =>
      have hBnd5 : Bnd (.pair .succ .succ) (F + 1) = 3 := by
        simp [Bnd, codeSize, rankR, rankP]
      have hcomp : EB (F + 1) (sqCode (k + 1)) 0
          = EBstep (EB F) F (sqCode k) 0
            + min (EBmaxOfC (EBstep (EB F) F (.pair .succ .succ))
                (vBoundU (F + 1) (sqCode k) 0))
                (Bnd (.pair .succ .succ) (F + 1)) := rfl
      rw [hcomp]
      have h1 : EBstep (EB F) F (sqCode k) 0 ≤ 5 * (k + 1) := ih (F + 1)
      have h2 : min (EBmaxOfC (EBstep (EB F) F (.pair .succ .succ))
            (vBoundU (F + 1) (sqCode k) 0)) (Bnd (.pair .succ .succ) (F + 1))
          ≤ 5 := by
        rw [hBnd5]
        exact le_trans (Nat.min_le_right _ _) (by norm_num)
      omega

def rfindNest : Nat → OCode
  | 0 => .query
  | d + 1 => .rfind' (rfindNest d)

theorem codeSize_rfindNest : ∀ d, codeSize (rfindNest d) = d + 1 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show rfindNest (d + 1) = .rfind' (rfindNest d) from rfl]
    simp only [codeSize, ih]
    omega

theorem EB_rfind_step (G : Nat) (cf : OCode) (x : Nat) :
    EB (G + 1) (.rfind' cf) x
      = (Nat.sqrt (G + 1) + 2) * EBmaxOfC (EB (G + 1) cf) G := rfl

/-- EB lower bound on nested rfind codes: EBmaxOf at each
rfind level multiplies by (sqrt+2), so EB grows like
(sqrt G)^depth. -/
theorem EB_rfindNest_ge : ∀ (d : Nat), ∀ (G : Nat), d < G →
    (Nat.sqrt (G - d) + 2) ^ d ≤ EB G (rfindNest d) 0 := by
  intro d
  induction d with
  | zero =>
    intro G hG
    cases G with
    | zero => omega
    | succ G =>
      show (Nat.sqrt (G + 1 - 0) + 2) ^ 0 ≤ EB (G + 1) .query 0
      rw [EB_succ]
      simp [EBstep]
  | succ d ih =>
    intro G hG
    cases G with
    | zero => omega
    | succ G =>
      have hdG : d < G + 1 := by omega
      have hih := ih (G + 1) hdG
      have hstep : EB (G + 1) (rfindNest (d + 1)) 0
          = (Nat.sqrt (G + 1) + 2) * EBmaxOfC (EB (G + 1) (rfindNest d)) G :=
        EB_rfind_step G (rfindNest d) 0
      rw [hstep]
      have hmax : EB (G + 1) (rfindNest d) 0
          ≤ EBmaxOfC (EB (G + 1) (rfindNest d)) G :=
        le_EBmaxOfC (Nat.zero_le G)
      have hgoal : (Nat.sqrt (G + 1 - (d + 1)) + 2) ^ (d + 1)
          ≤ EB (G + 1) (rfindNest d) 0 * (Nat.sqrt (G + 1) + 2) := by
        have hsub_eq : G + 1 - (d + 1) = G - d := by omega
        rw [hsub_eq, pow_succ]
        refine Nat.mul_le_mul ?_ ?_
        · refine le_trans ?_ hih
          exact Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 2) d
        · exact Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 2
      refine le_trans hgoal ?_
      have hmul := Nat.mul_le_mul_right (Nat.sqrt (G + 1) + 2) hmax
      exact le_trans hmul (le_of_eq (mul_comm _ _))

/-- EB crossing instance: at fuel 3d+4 (the product clock
value of a size-(3d+4) code at input 0), EB for
pair (rfindNest (3d+1)) zero exceeds altQ d for all d >= 1.
So the EBmaxOf form of the two-factor bound is too weak to
decide GAP-PERSISTS; this is a statement about the bound
form, not about actual empty query counts. -/
theorem EB_rfindNest_crossing : ∀ d, 1 ≤ d →
    altQ d < EB (3 * d + 4) (.pair (rfindNest (3 * d + 1)) .zero) 0 := by
  intro d hd
  have hpair : EB (3 * d + 4) (.pair (rfindNest (3 * d + 1)) .zero) 0
      = EB (3 * d + 4) (rfindNest (3 * d + 1)) 0 + EB (3 * d + 4) .zero 0 := rfl
  have hge := EB_rfindNest_ge (3 * d + 1) (3 * d + 4) (by omega)
  have hsub3 : 3 * d + 4 - (3 * d + 1) = 3 := by omega
  rw [hsub3] at hge
  have h1le : 1 ≤ Nat.sqrt 3 := Nat.le_sqrt.mpr (by norm_num)
  have h3le : 3 ^ (3 * d + 1) ≤ (Nat.sqrt 3 + 2) ^ (3 * d + 1) :=
    Nat.pow_le_pow_left (by omega) _
  have h27 : 27 * 3 ^ d ≤ 3 ^ (3 * d + 1) := by
    have hexp : 3 * d + 1 = d + (2 * d + 1) := by ring
    have hpow : (3 : Nat) ^ 3 ≤ 3 ^ (2 * d + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 27 * 3 ^ d = 3 ^ 3 * 3 ^ d := by norm_num
      _ ≤ 3 ^ (2 * d + 1) * 3 ^ d := Nat.mul_le_mul_right _ hpow
      _ = 3 ^ (3 * d + 1) := by
          rw [← pow_add]
          congr 1
          ring
  have halt : altQ d < 3 ^ (3 * d + 1) := by
    have h2 := altQ_eq d
    omega
  have hle1 : 3 ^ (3 * d + 1) ≤ EB (3 * d + 4) (rfindNest (3 * d + 1)) 0 :=
    le_trans h3le hge
  rw [hpair]
  exact lt_of_lt_of_le halt (le_trans hle1 (Nat.le_add_right _ _))



/-! ## EB soundness (loop_collapse_08)

`eval_empty_le_EB_aux`: every successful empty evaluation at
fuel G <= F has query count at most EB G. Proof by induction
on F (fuel bound), with code induction at the top fuel:
prec recursion and rfind recursion are bounded by the IH at
smaller fuel; sibling subcalls by the code IH; comp outer
calls by EBmaxOfC over the vBoundU range and by Bnd (the min
in EBstep), prec cg calls by EBmaxOfC over guard inputs
<= F. -/

theorem eval_empty_le_EB_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ EB G c x := by
  intro F
  induction F with
  | zero =>
    intro G hG c x y q h
    have hG0 : G = 0 := by omega
    subst hG0
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro G hG c
    by_cases hGF : G ≤ F
    · exact ihF G hGF c
    · have hGeq : G = F + 1 := by omega
      subst hGeq
      induction c with
      | zero =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EB_succ, (EBstep_leaf (EB F) F x).1]
        exact Nat.zero_le 1
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EB_succ, (EBstep_leaf (EB F) F x).2.1]
        exact Nat.zero_le 1
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EB_succ, (EBstep_leaf (EB F) F x).2.2.1]
        exact Nat.zero_le 1
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EB_succ, (EBstep_leaf (EB F) F x).2.2.2.1]
        exact Nat.zero_le 1
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [EB_succ, (EBstep_leaf (EB F) F x).2.2.2.2]
      | pair cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
            | none => simp [OEvalnQ, hx, hf, hg] at h
            | some pg =>
              obtain ⟨yf, qf⟩ := pf
              obtain ⟨yg, qg⟩ := pg
              simp [OEvalnQ, hx, hf, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EB_succ, EBstep_pair]
              exact Nat.add_le_add (ihf x yf qf hf) (ihg x yg qg hg)
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hg] at h
          | some pg =>
            obtain ⟨yg, qg⟩ := pg
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
            | none => simp [OEvalnQ, hx, hg, hf] at h
            | some pf =>
              obtain ⟨yf, qf⟩ := pf
              simp [OEvalnQ, hx, hg, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EB_succ, EBstep_comp]
              refine Nat.add_le_add (ihg x yg qg hg) ?_
              have h1 : qf ≤ EBmaxOfC (EBstep (EB F) F cf)
                  (vBoundU (F + 1) cg x) :=
                le_trans (ihf yg yf qf hf)
                  (le_EBmaxOfC (eval_empty_output_le_vBoundU (F + 1) cg x yg qg hg))
              have h2 : qf ≤ Bnd cf (F + 1) :=
                query_bound_prod _ _ _ _ _ _ hf
              exact le_min h1 h2
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        by_cases hx : Nat.pair a m ≤ F
        · cases m with
          | zero =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              simp [OEvalnQ, hx, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqb : qb ≤ EBstep (EB F) F cf a := ihf a yf qb hf
              have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
              rw [EB_succ, EBstep_prec, hun1, hun2]
              omega
          | succ m =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg)
                  (Nat.pair a m) with
              | none => simp [OEvalnQ, hx, hf, hrec] at h
              | some pr =>
                obtain ⟨i, qi⟩ := pr
                cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                    (Nat.pair a (Nat.pair m i)) with
                | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
                | some pg =>
                  obtain ⟨z, qz⟩ := pg
                  simp [OEvalnQ, hx, hf, hrec, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hqb : qb ≤ EBstep (EB F) F cf a := ihf a yf qb hf
                  have hqi1 : qi ≤ EB F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hpairle : Nat.pair a m ≤ F :=
                    le_trans (pair_mono_local (le_refl a) (Nat.le_succ m)) hx
                  have hqi : qi ≤ EBmaxOf (EB F) (.prec cf cg) F :=
                    le_trans hqi1 (le_EBmaxOf hpairle)
                  have hqz : qz ≤ EBmaxOfC (EBstep (EB F) F cg) F :=
                    le_trans (ihg _ z qz hg)
                      (le_EBmaxOfC (eval_succ_guard_local hg))
                  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
                    rw [Nat.unpair_pair]
                  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
                    rw [Nat.unpair_pair]
                  rw [EB_succ, EBstep_prec, hun1, hun2]
                  have hm1 : EBstep (EB F) F cf a
                      ≤ (m + 1 + 2) * EBstep (EB F) F cf a :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  have hm2 : EBmaxOfC (EBstep (EB F) F cg) F
                      ≤ (m + 1 + 1) * EBmaxOfC (EBstep (EB F) F cg) F :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  omega
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        have aux : ∀ (G : Nat), G ≤ F + 1 → ∀ (a m res qr : Nat),
            OEvalnQ (fun _ => false) G (.rfind' cf) (Nat.pair a m)
              = some (res, qr) →
            m ≤ res ∧ res ≤ Nat.sqrt (F + 1)
              ∧ qr ≤ (res + 1 - m) * EBmaxOfC (EB (F + 1) cf) F := by
          intro G
          induction G with
          | zero =>
            intro _ a m res qr h
            simp [OEvalnQ] at h
          | succ G ihG =>
            intro hG a m res qr h
            have hcfb : ∀ (z yv qv : Nat),
                OEvalnQ (fun _ => false) (G + 1) cf z = some (yv, qv) →
                qv ≤ EBmaxOfC (EB (F + 1) cf) F := by
              intro z yv qv hz
              have hzle : z ≤ F :=
                le_trans (eval_succ_guard_local hz) (by omega)
              refine le_trans ?_ (le_EBmaxOfC hzle)
              by_cases hle : G + 1 ≤ F
              · exact le_trans (ihF (G + 1) hle cf z yv qv hz)
                  (EB_mono_le (by omega) cf z)
              · have hGF : G = F := by omega
                subst hGF
                exact ihf z yv qv hz
            by_cases hx2 : Nat.pair a m ≤ G
            · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
              | none => simp [OEvalnQ, hx2, hf] at h
              | some pf =>
                obtain ⟨yv, qx⟩ := pf
                have hqx := hcfb _ _ _ hf
                by_cases hy : yv = 0
                · simp [OEvalnQ, hx2, hf, hy] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨le_rfl, ?_, ?_⟩
                  · exact Nat.le_sqrt.mpr
                      (le_trans (sq_le_pair_right a m) (by omega))
                  · have e1 : m + 1 - m = 1 := by omega
                    rw [e1, one_mul]
                    exact hqx
                · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
                      (Nat.pair a (m + 1)) with
                  | none => simp [OEvalnQ, hx2, hf, hy, hrec] at h
                  | some pr =>
                    obtain ⟨res2, qr2⟩ := pr
                    simp [OEvalnQ, hx2, hf, hy, hrec] at h
                    obtain ⟨h1, h2⟩ := h
                    subst h1
                    rw [← h2]
                    obtain ⟨hmle, hresle, hqr⟩ :=
                      ihG (by omega) a (m + 1) res2 qr2 hrec
                    refine ⟨by omega, hresle, ?_⟩
                    have e1 : res2 + 1 - (m + 1) = res2 - m := by omega
                    rw [e1] at hqr
                    have e2 : res2 + 1 - m = (res2 - m) + 1 := by omega
                    calc qx + qr2
                        ≤ EBmaxOfC (EB (F + 1) cf) F
                          + (res2 - m) * EBmaxOfC (EB (F + 1) cf) F :=
                        Nat.add_le_add hqx hqr
                      _ = (res2 + 1 - m) * EBmaxOfC (EB (F + 1) cf) F := by
                          rw [e2]; ring
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hresle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        rw [EB_succ, EBstep_rfind]
        refine le_trans hqr ?_
        exact Nat.mul_le_mul_right _ (by omega)

theorem eval_empty_le_EB (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ EB F c x :=
  eval_empty_le_EB_aux F F le_rfl c x y q h

theorem tmCost_empty_le_EB (F : Nat) (c : OCode) (x q : Nat)
    (h : tmCost (fun _ => false) F c x = (F, q)) :
    q ≤ EB F c x := by
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he] at h
    omega
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact eval_empty_le_EB F c x y q he



/-! ## EBsum: sum-form two-factor bound (loop_collapse_09)

`EBsumStep prev F c x` replaces the EB maxima over guard
ranges by sums over guard-admissible step inputs:
rfind' sums EBsumStep cf over pair (fst x) j for
j <= sqrt(F+1); prec sums cg step terms over rounds
j <= snd x and intermediate values i <= sqrt F, with the
recursive prec term taken at the exact input
pair (fst x) (snd x - 1); comp keeps the min with Bnd over
the vBoundU range sum. `EBSumOfC g B` is the finite sum of
g over z <= B. Key arithmetic: sum_{j<=B} (j+2) <=
(B+1)*(B+2), and at B = sqrt F this is <= 4*(F+1) for
F >= 1 (t*t<=F for t=sqrt F via Nat.le_sqrt.mp le_rfl).
Sister room sqbound_07 landed exact-step sums (phiSum)
for their triangular predicate; the range-sum here is the
guard-range analogue for arbitrary codes. -/

def EBSumOfC (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | B + 1 => EBSumOfC g B + g (B + 1)

theorem le_EBSumOfC {g : Nat → Nat} {B z : Nat}
    (hz : z ≤ B) : g z ≤ EBSumOfC g B := by
  induction B generalizing z with
  | zero =>
    have hz0 : z = 0 := by omega
    subst hz0
    exact le_rfl
  | succ B ih =>
    by_cases hle : z ≤ B
    · exact le_trans (ih hle) (Nat.le_add_right _ _)
    · have hz1 : z = B + 1 := by omega
      subst hz1
      exact Nat.le_add_left _ _

theorem EBSumOfC_mono_B {g : Nat → Nat} {B B' : Nat}
    (h : B ≤ B') : EBSumOfC g B ≤ EBSumOfC g B' := by
  induction B', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (Nat.le_add_right _ _)

theorem EBSumOfC_mono_f {g h : Nat → Nat}
    (hfg : ∀ x, g x ≤ h x) (B : Nat) :
    EBSumOfC g B ≤ EBSumOfC h B := by
  induction B with
  | zero => exact hfg 0
  | succ B ih =>
    simp only [EBSumOfC]
    exact Nat.add_le_add ih (hfg (B + 1))

theorem EBSumOfC_le {g : Nat → Nat} {B M : Nat}
    (h : ∀ z, z ≤ B → g z ≤ M) : EBSumOfC g B ≤ (B + 1) * M := by
  induction B with
  | zero =>
    simp only [EBSumOfC, Nat.zero_add, one_mul]
    exact h 0 le_rfl
  | succ B ih =>
    have h1 := ih (fun z hz => h z (by omega))
    have h2 := h (B + 1) le_rfl
    simp only [EBSumOfC]
    have hM : 0 ≤ M := Nat.zero_le M
    calc EBSumOfC g B + g (B + 1)
        ≤ (B + 1) * M + M := Nat.add_le_add h1 h2
      _ = (B + 1 + 1) * M := by ring

theorem EBSumOfC_congr {f g : Nat → Nat} {B : Nat}
    (h : ∀ k, k ≤ B → f k = g k) : EBSumOfC f B = EBSumOfC g B := by
  induction B with
  | zero => exact h 0 le_rfl
  | succ B ih =>
    have ih' := ih (fun k hk => h k (by omega))
    simp only [EBSumOfC, ih', h (B + 1) le_rfl]

theorem EBSumOfC_succ_split (g : Nat → Nat) : ∀ B : Nat,
    EBSumOfC g (B + 1) = g 0 + EBSumOfC (fun k => g (k + 1)) B := by
  intro B
  induction B generalizing g with
  | zero => simp [EBSumOfC]
  | succ B ih =>
    show EBSumOfC g (B + 2) = g 0 + EBSumOfC (fun k => g (k + 1)) (B + 1)
    have h1 : EBSumOfC g (B + 2) = EBSumOfC g (B + 1) + g (B + 2) := rfl
    have h2 : EBSumOfC (fun k => g (k + 1)) (B + 1)
        = EBSumOfC (fun k => g (k + 1)) B + g (B + 2) := rfl
    rw [h1, ih, h2]
    ring

theorem EBSumOfC_shift_le : ∀ (g : Nat → Nat) (m B : Nat), m ≤ B →
    EBSumOfC (fun k => g (m + k)) (B - m) ≤ EBSumOfC g B := by
  intro g m
  induction m generalizing g with
  | zero =>
    intro B _
    have hcong : EBSumOfC (fun k => g (0 + k)) (B - 0) = EBSumOfC g B := by
      rw [Nat.sub_zero]
      exact EBSumOfC_congr (fun k _ => by rw [Nat.zero_add])
    exact le_of_eq hcong
  | succ m ih =>
    intro B hmB
    have hB1 : 1 ≤ B := by omega
    have hsplit : EBSumOfC g B
        = g 0 + EBSumOfC (fun k => g (k + 1)) (B - 1) := by
      have hBeq : B = (B - 1) + 1 := by omega
      conv_lhs => rw [hBeq]
      exact EBSumOfC_succ_split g (B - 1)
    have hsub_eq : B - 1 - m = B - (m + 1) := by omega
    have hih := ih (fun k => g (k + 1)) (B - 1) (by omega)
    rw [hsub_eq] at hih
    have hcong : EBSumOfC (fun k => g (m + k + 1)) (B - (m + 1))
        = EBSumOfC (fun k => g (m + 1 + k)) (B - (m + 1)) :=
      EBSumOfC_congr (fun k _ => by
        have hidx : m + k + 1 = m + 1 + k := by ring
        rw [hidx])
    rw [hsplit]
    refine le_trans ?_ (Nat.le_add_left _ _)
    rw [← hcong]
    exact hih

/-- Key arithmetic: sum_{j<=B} (j+2) <= (B+1)*(B+2). -/
theorem sum_j2_le (B : Nat) :
    EBSumOfC (fun j => j + 2) B ≤ (B + 1) * (B + 2) :=
  EBSumOfC_le (fun z hz => by omega)

/-- Key arithmetic at B = sqrt F: sum_{j<=sqrt F} (j+2) <=
4*(F+1) for 1 <= F. -/
theorem sum_j2_sqrt_le : ∀ F, 1 ≤ F →
    EBSumOfC (fun j => j + 2) (Nat.sqrt F) ≤ 4 * (F + 1) := by
  intro F hF
  have ht2 : Nat.sqrt F * Nat.sqrt F ≤ F := Nat.le_sqrt.mp le_rfl
  have htF : Nat.sqrt F ≤ F := Nat.sqrt_le_self F
  refine le_trans (sum_j2_le (Nat.sqrt F)) ?_
  nlinarith [ht2, htF, Nat.zero_le (Nat.sqrt F)]

def EBsumStep (prev : OCode → Nat → Nat) (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 1
  | .succ, _ => 1
  | .left, _ => 1
  | .right, _ => 1
  | .query, _ => 1
  | .pair cf cg, x => EBsumStep prev F cf x + EBsumStep prev F cg x
  | .comp cf cg, x => EBsumStep prev F cg x
      + min (EBSumOfC (EBsumStep prev F cf) (vBoundU (F + 1) cg x))
            (Bnd cf (F + 1))
  | .prec cf cg, x => (x.unpair.2 + 1) * EBsumStep prev F cf x.unpair.1
      + EBSumOfC (fun j => EBSumOfC
          (fun i => EBsumStep prev F cg (Nat.pair x.unpair.1 (Nat.pair j i)))
          (Nat.sqrt F)) x.unpair.2
      + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))
  | .rfind' cf, x => EBSumOfC
      (fun j => EBsumStep prev F cf (Nat.pair x.unpair.1 j)) (Nat.sqrt (F + 1))

def EBsum : Nat → OCode → Nat → Nat
  | 0 => fun _ _ => 0
  | F + 1 => EBsumStep (EBsum F) F

theorem EBsum_succ (F : Nat) (c : OCode) (x : Nat) :
    EBsum (F + 1) c x = EBsumStep (EBsum F) F c x := rfl

theorem EBsumStep_pair (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBsumStep prev F (.pair cf cg) x
      = EBsumStep prev F cf x + EBsumStep prev F cg x := rfl

theorem EBsumStep_comp (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBsumStep prev F (.comp cf cg) x = EBsumStep prev F cg x
      + min (EBSumOfC (EBsumStep prev F cf) (vBoundU (F + 1) cg x))
            (Bnd cf (F + 1)) := rfl

theorem EBsumStep_prec (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBsumStep prev F (.prec cf cg) x
      = (x.unpair.2 + 1) * EBsumStep prev F cf x.unpair.1
        + EBSumOfC (fun j => EBSumOfC
            (fun i => EBsumStep prev F cg (Nat.pair x.unpair.1 (Nat.pair j i)))
            (Nat.sqrt F)) x.unpair.2
        + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)) := rfl

theorem EBsumStep_rfind (prev : OCode → Nat → Nat) (F : Nat) (cf : OCode) (x : Nat) :
    EBsumStep prev F (.rfind' cf) x
      = EBSumOfC (fun j => EBsumStep prev F cf (Nat.pair x.unpair.1 j))
          (Nat.sqrt (F + 1)) := rfl

theorem EBsumStep_leaf (prev : OCode → Nat → Nat) (F : Nat) (x : Nat) :
    EBsumStep prev F .zero x = 1 ∧ EBsumStep prev F .succ x = 1 ∧
    EBsumStep prev F .left x = 1 ∧ EBsumStep prev F .right x = 1 ∧
    EBsumStep prev F .query x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- EBsumStep monotone in prev function and fuel (EB analogue). -/
theorem EBsumStep_mono {f g : OCode → Nat → Nat} {F F' : Nat}
    (hfg : ∀ c x, f c x ≤ g c x) (hFF : F ≤ F') :
    ∀ (c : OCode) (x : Nat), EBsumStep f F c x ≤ EBsumStep g F' c x := by
  intro c
  induction c with
  | zero => intro x; exact le_rfl
  | succ => intro x; exact le_rfl
  | left => intro x; exact le_rfl
  | right => intro x; exact le_rfl
  | query => intro x; exact le_rfl
  | pair cf cg ihf ihg =>
    intro x
    rw [EBsumStep_pair, EBsumStep_pair]
    exact Nat.add_le_add (ihf x) (ihg x)
  | comp cf cg ihf ihg =>
    intro x
    rw [EBsumStep_comp, EBsumStep_comp]
    refine Nat.add_le_add (ihg x) ?_
    refine min_le_min ?_ (Bnd_mono cf (by omega))
    refine le_trans (EBSumOfC_mono_f (fun z => ihf z) _) ?_
    · exact EBSumOfC_mono_B (vBoundU_mono_F (by omega) cg x)
  | prec cf cg ihf ihg =>
    intro x
    rw [EBsumStep_prec, EBsumStep_prec]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · exact Nat.mul_le_mul_left _ (ihf x.unpair.1)
    · refine EBSumOfC_mono_f (fun j => ?_) _
      refine le_trans (EBSumOfC_mono_f (fun i => ihg _) _) ?_
      · exact EBSumOfC_mono_B (Nat.sqrt_le_sqrt hFF)
    · exact hfg (.prec cf cg) _
  | rfind' cf ihf =>
    intro x
    rw [EBsumStep_rfind, EBsumStep_rfind]
    refine le_trans (EBSumOfC_mono_f (fun j => ihf _) _) ?_
    · exact EBSumOfC_mono_B (Nat.sqrt_le_sqrt (by omega))

theorem EBsum_mono_step : ∀ (F : Nat) (c : OCode) (x : Nat),
    EBsum F c x ≤ EBsum (F + 1) c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c x
    rw [EBsum_succ (F + 1), EBsum_succ F]
    exact EBsumStep_mono ihF (Nat.le_succ F) c x

theorem EBsum_mono_le {F G : Nat} (h : F ≤ G) (c : OCode) (x : Nat) :
    EBsum F c x ≤ EBsum G c x := by
  induction G, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (EBsum_mono_step m c x)



/-! ## EBsum on rfindNest: exact value, crossing, actual queries
(loop_collapse_09)

EBsum on rfindNest is exact: for G>=1,
EBsum G (rfindNest k) (pair a m) = (sqrt G + 1)^k, because
the rfind' sum at each level ranges over j<=sqrt G of
terms depending only on fst = a. Hence EBsum at fuel
3d+4 for pair (rfindNest (3d+1)) zero is
(sqrt(3d+4)+1)^(3d+1) >= 3^(3d+1) > altQ d: the
range-sum form still crosses altQ (bound-form crossing).
Actual empty queries are 1: rfindNest_empty_eval
(kernel): from input 0 every level stops at its first
step (innermost query answers 0 under the empty oracle),
so tmCost is (G,1). Bound-crossing is not
construction-crossing. -/

theorem EBSumOfC_const (C : Nat) : ∀ B : Nat,
    EBSumOfC (fun _ => C) B = (B + 1) * C := by
  intro B
  induction B with
  | zero => simp [EBSumOfC]
  | succ B ih =>
    simp only [EBSumOfC]
    rw [ih]
    ring

theorem EBsum_rfind_step (G : Nat) (cf : OCode) (x : Nat) :
    EBsum (G + 1) (.rfind' cf) x
      = EBSumOfC (fun j => EBsum (G + 1) cf (Nat.pair x.unpair.1 j))
          (Nat.sqrt (G + 1)) := rfl

theorem EBsum_rfindNest_eq : ∀ (k : Nat) (G a m : Nat), 1 ≤ G →
    EBsum G (rfindNest k) (Nat.pair a m) = (Nat.sqrt G + 1) ^ k := by
  intro k
  induction k with
  | zero =>
    intro G a m hG
    cases G with
    | zero => omega
    | succ G =>
      show EBsum (G + 1) .query (Nat.pair a m) = (Nat.sqrt (G + 1) + 1) ^ 0
      rw [EBsum_succ, (EBsumStep_leaf (EBsum G) G (Nat.pair a m)).2.2.2.2]
      simp
  | succ k ih =>
    intro G a m hG
    cases G with
    | zero => omega
    | succ G =>
      have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
      have hstep : EBsum (G + 1) (rfindNest (k + 1)) (Nat.pair a m)
          = EBSumOfC (fun j => EBsum (G + 1) (rfindNest k) (Nat.pair a j))
              (Nat.sqrt (G + 1)) := by
        have h := EBsum_rfind_step G (rfindNest k) (Nat.pair a m)
        rw [hun1] at h
        exact h
      rw [hstep]
      have hcong : EBSumOfC (fun j => EBsum (G + 1) (rfindNest k) (Nat.pair a j))
            (Nat.sqrt (G + 1))
          = EBSumOfC (fun _ => (Nat.sqrt (G + 1) + 1) ^ k) (Nat.sqrt (G + 1)) :=
        EBSumOfC_congr (fun j _ => ih (G + 1) a j (by omega))
      rw [hcong, EBSumOfC_const, pow_succ']

theorem EBsum_rfindNest_crossing : ∀ d, 1 ≤ d →
    altQ d < EBsum (3 * d + 4) (.pair (rfindNest (3 * d + 1)) .zero) 0 := by
  intro d hd
  have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; simp
  have hnest : EBsum (3 * d + 4) (rfindNest (3 * d + 1)) 0
      = (Nat.sqrt (3 * d + 4) + 1) ^ (3 * d + 1) := by
    have h := EBsum_rfindNest_eq (3 * d + 1) (3 * d + 4) 0 0 (by omega)
    rwa [hpair00] at h
  have hpair : EBsum (3 * d + 4) (.pair (rfindNest (3 * d + 1)) .zero) 0
      = EBsum (3 * d + 4) (rfindNest (3 * d + 1)) 0
        + EBsum (3 * d + 4) .zero 0 := rfl
  have hbase : 3 ≤ Nat.sqrt (3 * d + 4) + 1 := by
    have h2 : 2 ≤ Nat.sqrt (3 * d + 4) := Nat.le_sqrt.mpr (by omega)
    omega
  have hpowge : 3 ^ (3 * d + 1) ≤ (Nat.sqrt (3 * d + 4) + 1) ^ (3 * d + 1) :=
    Nat.pow_le_pow_left hbase _
  have h27 : 27 * 3 ^ d ≤ 3 ^ (3 * d + 1) := by
    have hexp : 3 * d + 1 = d + (2 * d + 1) := by ring
    have hpow : (3 : Nat) ^ 3 ≤ 3 ^ (2 * d + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 27 * 3 ^ d = 3 ^ 3 * 3 ^ d := by norm_num
      _ ≤ 3 ^ (2 * d + 1) * 3 ^ d := Nat.mul_le_mul_right _ hpow
      _ = 3 ^ (3 * d + 1) := by
          rw [← pow_add]
          congr 1
          ring
  have halt : altQ d < 3 ^ (3 * d + 1) := by
    have h2 := altQ_eq d
    omega
  rw [hpair]
  exact lt_of_lt_of_le halt
    (le_trans (le_trans hpowge (le_of_eq hnest.symm)) (Nat.le_add_right _ _))

/-- Actual empty evaluation of rfindNest at input 0: every
level stops at the first step, one query total. -/
theorem rfindNest_empty_eval : ∀ (k : Nat) (G : Nat), 1 ≤ G →
    OEvalnQ (fun _ => false) G (rfindNest k) 0 = some (0, 1) := by
  intro k
  induction k with
  | zero =>
    intro G hG
    cases G with
    | zero => omega
    | succ G =>
      have hg : (0 : Nat) ≤ G := Nat.zero_le G
      simp [rfindNest, OEvalnQ, hg]
  | succ k ih =>
    intro G hG
    cases G with
    | zero => omega
    | succ G =>
      have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; simp
      have hIH : OEvalnQ (fun _ => false) (G + 1) (rfindNest k) (Nat.pair 0 0)
          = some (0, 1) := by
        rw [hpair00]
        exact ih (G + 1) (by omega)
      have hun0 : (0 : Nat).unpair = (0, 0) := by
        rw [← hpair00]
        exact Nat.unpair_pair 0 0
      have hg0 : (0 : Nat) ≤ G := Nat.zero_le G
      show OEvalnQ (fun _ => false) (G + 1) (.rfind' (rfindNest k)) 0
        = some (0, 1)
      simp [OEvalnQ, hg0, hun0, hIH]

theorem tmCost_rfindNest (k G : Nat) (hG : 1 ≤ G) :
    tmCost (fun _ => false) G (rfindNest k) 0 = (G, 1) := by
  have h := rfindNest_empty_eval k G hG
  simp [tmCost, h]



/-! ## EBsum soundness (loop_collapse_09)

`eval_empty_le_EBsum_aux`: successful empty evaluations at
fuel G <= F have q <= EBsum G c x, by induction on F with
code induction at top fuel. rfind' uses the shifted-sum
auxiliary (sums over actual step inputs pair a (m+k),
k <= sqrt(F+1)-m, split off the first step by
EBSumOfC_succ_split, transported to the full range sum by
EBSumOfC_shift_le); prec uses the exact recursive term
and the double sum over (round j, intermediate i) with
i*i <= pair m i <= pair a (pair m i) <= F. -/

theorem eval_empty_le_EBsum_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ EBsum G c x := by
  intro F
  induction F with
  | zero =>
    intro G hG c x y q h
    have hG0 : G = 0 := by omega
    subst hG0
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro G hG c
    by_cases hGF : G ≤ F
    · exact ihF G hGF c
    · have hGeq : G = F + 1 := by omega
      subst hGeq
      induction c with
      | zero =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBsum_succ, (EBsumStep_leaf (EBsum F) F x).1]
        exact Nat.zero_le 1
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBsum_succ, (EBsumStep_leaf (EBsum F) F x).2.1]
        exact Nat.zero_le 1
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBsum_succ, (EBsumStep_leaf (EBsum F) F x).2.2.1]
        exact Nat.zero_le 1
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBsum_succ, (EBsumStep_leaf (EBsum F) F x).2.2.2.1]
        exact Nat.zero_le 1
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [EBsum_succ, (EBsumStep_leaf (EBsum F) F x).2.2.2.2]
      | pair cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
            | none => simp [OEvalnQ, hx, hf, hg] at h
            | some pg =>
              obtain ⟨yf, qf⟩ := pf
              obtain ⟨yg, qg⟩ := pg
              simp [OEvalnQ, hx, hf, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EBsum_succ, EBsumStep_pair]
              exact Nat.add_le_add (ihf x yf qf hf) (ihg x yg qg hg)
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hg] at h
          | some pg =>
            obtain ⟨yg, qg⟩ := pg
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
            | none => simp [OEvalnQ, hx, hg, hf] at h
            | some pf =>
              obtain ⟨yf, qf⟩ := pf
              simp [OEvalnQ, hx, hg, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EBsum_succ, EBsumStep_comp]
              refine Nat.add_le_add (ihg x yg qg hg) ?_
              have h1 : qf ≤ EBSumOfC (EBsumStep (EBsum F) F cf)
                  (vBoundU (F + 1) cg x) :=
                le_trans (ihf yg yf qf hf)
                  (le_EBSumOfC (eval_empty_output_le_vBoundU (F + 1) cg x yg qg hg))
              have h2 : qf ≤ Bnd cf (F + 1) :=
                query_bound_prod _ _ _ _ _ _ hf
              exact le_min h1 h2
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        by_cases hx : Nat.pair a m ≤ F
        · cases m with
          | zero =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              simp [OEvalnQ, hx, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqb : qb ≤ EBsumStep (EBsum F) F cf a := ihf a yf qb hf
              have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
              rw [EBsum_succ, EBsumStep_prec, hun1, hun2]
              omega
          | succ m =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg)
                  (Nat.pair a m) with
              | none => simp [OEvalnQ, hx, hf, hrec] at h
              | some pr =>
                obtain ⟨i, qi⟩ := pr
                cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                    (Nat.pair a (Nat.pair m i)) with
                | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
                | some pg =>
                  obtain ⟨z, qz⟩ := pg
                  simp [OEvalnQ, hx, hf, hrec, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hqb : qb ≤ EBsumStep (EBsum F) F cf a := ihf a yf qb hf
                  have hqi : qi ≤ EBsum F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hi_le : i ≤ Nat.sqrt F := by
                    have h1 : i * i ≤ Nat.pair m i := sq_le_pair_right m i
                    have h2 : Nat.pair m i ≤ Nat.pair a (Nat.pair m i) :=
                      le_pair_right a (Nat.pair m i)
                    have h3 : Nat.pair a (Nat.pair m i) ≤ F :=
                      eval_succ_guard_local hg
                    exact Nat.le_sqrt.mpr (le_trans h1 (le_trans h2 h3))
                  have hqz1 : qz ≤ EBsumStep (EBsum F) F cg
                      (Nat.pair a (Nat.pair m i)) := ihg _ z qz hg
                  have hinner : EBsumStep (EBsum F) F cg (Nat.pair a (Nat.pair m i))
                      ≤ EBSumOfC (fun i' => EBsumStep (EBsum F) F cg
                          (Nat.pair a (Nat.pair m i'))) (Nat.sqrt F) :=
                    le_EBSumOfC (g := fun i' => EBsumStep (EBsum F) F cg
                      (Nat.pair a (Nat.pair m i'))) hi_le
                  have houter : EBSumOfC (fun i' => EBsumStep (EBsum F) F cg
                        (Nat.pair a (Nat.pair m i'))) (Nat.sqrt F)
                      ≤ EBSumOfC (fun j => EBSumOfC
                          (fun i' => EBsumStep (EBsum F) F cg (Nat.pair a (Nat.pair j i')))
                          (Nat.sqrt F)) (m + 1) :=
                    le_EBSumOfC (g := fun j => EBSumOfC
                      (fun i' => EBsumStep (EBsum F) F cg (Nat.pair a (Nat.pair j i')))
                      (Nat.sqrt F)) (Nat.le_succ m)
                  have hqz : qz ≤ EBSumOfC (fun j => EBSumOfC
                        (fun i' => EBsumStep (EBsum F) F cg (Nat.pair a (Nat.pair j i')))
                        (Nat.sqrt F)) (m + 1) :=
                    le_trans hqz1 (le_trans hinner houter)
                  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
                    rw [Nat.unpair_pair]
                  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
                    rw [Nat.unpair_pair]
                  rw [EBsum_succ, EBsumStep_prec, hun1, hun2]
                  have hsub1 : m + 1 - 1 = m := by omega
                  rw [hsub1]
                  have hm1 : EBsumStep (EBsum F) F cf a
                      ≤ (m + 1 + 1) * EBsumStep (EBsum F) F cf a :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  omega
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        have aux : ∀ (G : Nat), G ≤ F + 1 → ∀ (a m res qr : Nat),
            OEvalnQ (fun _ => false) G (.rfind' cf) (Nat.pair a m)
              = some (res, qr) →
            m ≤ res ∧ res ≤ Nat.sqrt (F + 1)
              ∧ qr ≤ EBSumOfC (fun k => EBsum (F + 1) cf (Nat.pair a (m + k)))
                  (Nat.sqrt (F + 1) - m) := by
          intro G
          induction G with
          | zero =>
            intro _ a m res qr h
            simp [OEvalnQ] at h
          | succ G ihG =>
            intro hG a m res qr h
            have hcfb : ∀ (z yv qv : Nat),
                OEvalnQ (fun _ => false) (G + 1) cf z = some (yv, qv) →
                qv ≤ EBsum (F + 1) cf z := by
              intro z yv qv hz
              by_cases hle : G + 1 ≤ F
              · exact le_trans (ihF (G + 1) hle cf z yv qv hz)
                  (EBsum_mono_le (by omega) cf z)
              · have hGF : G = F := by omega
                subst hGF
                exact ihf z yv qv hz
            by_cases hx2 : Nat.pair a m ≤ G
            · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
              | none => simp [OEvalnQ, hx2, hf] at h
              | some pf =>
                obtain ⟨yv, qx⟩ := pf
                have hqx := hcfb _ _ _ hf
                by_cases hy : yv = 0
                · simp [OEvalnQ, hx2, hf, hy] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨le_rfl, ?_, ?_⟩
                  · exact Nat.le_sqrt.mpr
                      (le_trans (sq_le_pair_right a m) (by omega))
                  · have h0 : EBsum (F + 1) cf (Nat.pair a (m + 0))
                        ≤ EBSumOfC (fun k => EBsum (F + 1) cf (Nat.pair a (m + k)))
                            (Nat.sqrt (F + 1) - m) :=
                      le_EBSumOfC (g := fun k => EBsum (F + 1) cf (Nat.pair a (m + k)))
                        (Nat.zero_le _)
                    rw [Nat.add_zero] at h0
                    exact le_trans hqx h0
                · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
                      (Nat.pair a (m + 1)) with
                  | none => simp [OEvalnQ, hx2, hf, hy, hrec] at h
                  | some pr =>
                    obtain ⟨res2, qr2⟩ := pr
                    simp [OEvalnQ, hx2, hf, hy, hrec] at h
                    obtain ⟨h1, h2⟩ := h
                    subst h1
                    rw [← h2]
                    obtain ⟨hmle, hresle, hqr⟩ :=
                      ihG (by omega) a (m + 1) res2 qr2 hrec
                    refine ⟨by omega, hresle, ?_⟩
                    have hlt : m < Nat.sqrt (F + 1) := by omega
                    have hsplit : EBSumOfC
                          (fun k => EBsum (F + 1) cf (Nat.pair a (m + k)))
                          (Nat.sqrt (F + 1) - m)
                        = EBsum (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBsum (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (Nat.sqrt (F + 1) - (m + 1)) := by
                      have hB : Nat.sqrt (F + 1) - m
                          = (Nat.sqrt (F + 1) - (m + 1)) + 1 := by omega
                      have hs := EBSumOfC_succ_split
                        (fun k => EBsum (F + 1) cf (Nat.pair a (m + k)))
                        (Nat.sqrt (F + 1) - (m + 1))
                      rw [hB, hs]
                      show EBsum (F + 1) cf (Nat.pair a (m + 0))
                          + EBSumOfC (fun k => EBsum (F + 1) cf
                              (Nat.pair a (m + (k + 1)))) (Nat.sqrt (F + 1) - (m + 1))
                        = EBsum (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBsum (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (Nat.sqrt (F + 1) - (m + 1))
                      have hcong : EBSumOfC
                            (fun k => EBsum (F + 1) cf (Nat.pair a (m + (k + 1))))
                            (Nat.sqrt (F + 1) - (m + 1))
                          = EBSumOfC (fun k => EBsum (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (Nat.sqrt (F + 1) - (m + 1)) :=
                        EBSumOfC_congr (fun k _ => by
                          have hidx : m + (k + 1) = m + 1 + k := by ring
                          rw [hidx])
                      rw [hcong, show m + 0 = m from Nat.add_zero m]
                    calc qx + qr2
                        ≤ EBsum (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBsum (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (Nat.sqrt (F + 1) - (m + 1)) :=
                        Nat.add_le_add hqx hqr
                      _ = EBSumOfC (fun k => EBsum (F + 1) cf (Nat.pair a (m + k)))
                            (Nat.sqrt (F + 1) - m) := hsplit.symm
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hresle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        rw [EBsum_succ, EBsumStep_rfind, hun1]
        refine le_trans hqr ?_
        exact EBSumOfC_shift_le (fun j => EBsum (F + 1) cf (Nat.pair a j)) m
          (Nat.sqrt (F + 1)) (by omega)

theorem eval_empty_le_EBsum (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ EBsum F c x :=
  eval_empty_le_EBsum_aux F F le_rfl c x y q h

theorem tmCost_empty_le_EBsum (F : Nat) (c : OCode) (x q : Nat)
    (h : tmCost (fun _ => false) F c x = (F, q)) :
    q ≤ EBsum F c x := by
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he] at h
    omega
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact eval_empty_le_EBsum F c x y q he



/-! ## EBexact prerequisites (loop_collapse_10): OEvalnQ success
persistence, stopIdx, coordinate representation replay

`OEvalnQ_succ_persist`: a successful evaluation at fuel F
remains successful with the same value/queries at fuel
F+1 (guards only relax; recursion fuel increases), by
fuel induction with code induction inside (prec/rfind
recursive calls use the fuel IH). `stopIdx cf x F` is the
actual stop distance of rfind' cf at x and fuel F read
from OEvalnQ directly (0 if the evaluation fails);
`stopIdx_mono`: F <= F' implies stopIdx monotone, via
persistence. (Raw out0Val stop distances are NOT
monotone: on failure out0Val defaults to x, giving a
spurious large distance at small fuel; stopIdx defaults
to 0, which is the fuel-monotone choice.)

Coordinate representation replayed from
SquaredBoundShadow.lean sqbound_08 (attribution; sister
file read-only): `pathVal`, `coordDepth`, `straightB`,
`eval_value_determined` for straight-line (prec/rfind'-
free) codes, plus `coordDepth_pair_le`. Corollary
`straight_stop_determined`: zero-stopping of a
straight-line predicate is determined by path values up
to coordDepth. -/

theorem OEvalnQ_succ_persist : ∀ (O : Nat → Bool) (F : Nat),
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ O F c x = some (y, q) → OEvalnQ O (F + 1) c x = some (y, q) := by
  intro O F
  induction F with
  | zero =>
    intro c x y q h
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        simp [OEvalnQ, hx, hx1] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      · simp [OEvalnQ, hx] at h
    | succ =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        simp [OEvalnQ, hx, hx1] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      · simp [OEvalnQ, hx] at h
    | left =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        simp [OEvalnQ, hx, hx1] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      · simp [OEvalnQ, hx] at h
    | right =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        simp [OEvalnQ, hx, hx1] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, rfl⟩
      · simp [OEvalnQ, hx] at h
    | query =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        simp [OEvalnQ, hx] at h
        obtain ⟨hy, rfl⟩ := h
        simp [OEvalnQ, hx1, hy]
      · simp [OEvalnQ, hx] at h
    | pair cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        cases hf : OEvalnQ O (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ O (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            have hf' := ihf x yf qf hf
            have hg' := ihg x yg qg hg
            simp [OEvalnQ, hx1, hf', hg']
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · have hx1 : x ≤ F + 1 := by omega
        cases hg : OEvalnQ O (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ O (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have hg' := ihg x yg qg hg
            have hf' := ihf yg yf qf hf
            simp [OEvalnQ, hx1, hg', hf']
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · have hx1 : Nat.pair a m ≤ F + 1 := by omega
        cases m with
        | zero =>
          cases hf : OEvalnQ O (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            simp [OEvalnQ, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have hf' := ihf a yf qb hf
            simp [OEvalnQ, hx1, hf']
        | succ m =>
          cases hf : OEvalnQ O (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ O F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ O (F + 1) cg (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                have hf' := ihf a yf qb hf
                have hrec' := ihF (.prec cf cg) (Nat.pair a m) i qi hrec
                have hg' := ihg _ z qz hg
                have ha_le : a ≤ F + 1 := by
                  have h1 : a ≤ Nat.pair a (m + 1) := by
                    rw [pair_eq_local]
                    split_ifs with hh <;> omega
                  omega
                have hpairm_le : Nat.pair a m ≤ F :=
                  le_trans (pair_mono_local (le_refl a) (Nat.le_succ m)) hx
                have hcg_le : Nat.pair a (Nat.pair m i) ≤ F + 1 := by
                  have hcc := eval_succ_guard_local hg
                  omega
                rw [OEvalnQ]
                simp [hx1, ha_le, hpairm_le, hcg_le, hf', hrec', hg']
      · simp [OEvalnQ, hx] at h
    | rfind' cf ihf =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · have hx1 : Nat.pair a m ≤ F + 1 := by omega
        cases hf : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          by_cases hy : yv = 0
          · simp [OEvalnQ, hx, hf, hy] at h
            obtain ⟨rfl, rfl⟩ := h
            have hf' := ihf _ yv qx hf
            simp [OEvalnQ, hx1, hf', hy]
          · cases hrec : OEvalnQ O F (.rfind' cf) (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
            | some pr =>
              obtain ⟨res, qr⟩ := pr
              simp [OEvalnQ, hx, hf, hy, hrec] at h
              obtain ⟨rfl, rfl⟩ := h
              have hf' := ihf _ yv qx hf
              have hrec' := ihF (.rfind' cf) (Nat.pair a (m + 1)) res qr hrec
              simp [OEvalnQ, hx1, hf', hy, hrec']
      · simp [OEvalnQ, hx] at h

/-- Actual stop distance of `rfind' cf` at input `x` and
fuel `F`: distance from snd x to the successful result,
0 if the evaluation fails. -/
def stopIdx (cf : OCode) (x F : Nat) : Nat :=
  match OEvalnQ (fun _ => false) F (.rfind' cf) x with
  | some (y, _) => y - x.unpair.2
  | none => 0

theorem stopIdx_succ_le (cf : OCode) (x : Nat) :
    ∀ F, stopIdx cf x F ≤ stopIdx cf x (F + 1) := by
  intro F
  cases hev : OEvalnQ (fun _ => false) F (.rfind' cf) x with
  | none =>
    have h0 : stopIdx cf x F = 0 := by simp [stopIdx, hev]
    rw [h0]
    exact Nat.zero_le _
  | some p =>
    obtain ⟨y, q⟩ := p
    have hpersist : OEvalnQ (fun _ => false) (F + 1) (.rfind' cf) x
        = some (y, q) :=
      OEvalnQ_succ_persist (fun _ => false) F (.rfind' cf) x y q hev
    have h1 : stopIdx cf x F = y - x.unpair.2 := by simp [stopIdx, hev]
    have h2 : stopIdx cf x (F + 1) = y - x.unpair.2 := by simp [stopIdx, hpersist]
    rw [h1, h2]

theorem stopIdx_mono_le {F F' : Nat} (h : F ≤ F') (cf : OCode) (x : Nat) :
    stopIdx cf x F ≤ stopIdx cf x F' := by
  induction F', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (stopIdx_succ_le cf x m)

theorem stopIdx_of_eval (cf : OCode) (x y q F : Nat)
    (h : OEvalnQ (fun _ => false) F (.rfind' cf) x = some (y, q)) :
    stopIdx cf x F = y - x.unpair.2 := by
  simp [stopIdx, h]


/-- Coordinate representation replayed from
SquaredBoundShadow.lean sqbound_08 (attribution; sister
file lines 3022-3209, read-only there): straight-line
codes have empty values determined by iterated unpair
path values up to coordDepth. -/

def pathVal : List Bool → Nat → Nat
  | [], j => j
  | true :: rest, j => pathVal rest j.unpair.1
  | false :: rest, j => pathVal rest j.unpair.2

def coordDepth : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 1
  | .right => 1
  | .query => 0
  | .pair cf cg => max (coordDepth cf) (coordDepth cg)
  | .comp cf cg => coordDepth cf + coordDepth cg
  | .prec cf cg => max (coordDepth cf) (coordDepth cg)
  | .rfind' cf => coordDepth cf

def straightB : OCode → Bool
  | .zero => true
  | .succ => true
  | .left => true
  | .right => true
  | .query => true
  | .pair cf cg => straightB cf && straightB cg
  | .comp cf cg => straightB cf && straightB cg
  | .prec _ _ => false
  | .rfind' _ => false

theorem eval_value_determined :
    ∀ (cf : OCode), straightB cf = true →
      ∀ (F j1 j2 y1 y2 q1 q2 : Nat),
        OEvalnQ (fun _ => false) F cf j1 = some (y1, q1) →
        OEvalnQ (fun _ => false) F cf j2 = some (y2, q2) →
        (∀ p : List Bool, p.length ≤ coordDepth cf →
          pathVal p j1 = pathVal p j2) → y1 = y2 := by
  intro cf
  induction cf with
  | zero =>
    intro _ F j1 j2 y1 y2 q1 q2 h1 h2 _
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      rfl
  | succ =>
    intro _ F j1 j2 y1 y2 q1 q2 h1 h2 hpaths
    have hj : j1 = j2 := hpaths [] (by simp [coordDepth])
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      rw [hj]
  | left =>
    intro _ F j1 j2 y1 y2 q1 q2 h1 h2 hpaths
    have hj := hpaths [true] (by simp [coordDepth])
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      exact hj
  | right =>
    intro _ F j1 j2 y1 y2 q1 q2 h1 h2 hpaths
    have hj := hpaths [false] (by simp [coordDepth])
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      exact hj
  | query =>
    intro _ F j1 j2 y1 y2 q1 q2 h1 h2 _
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      rfl
  | pair cf cg ihf ihg =>
    intro hst F j1 j2 y1 y2 q1 q2 h1 h2 hpaths
    simp only [straightB, Bool.and_eq_true] at hst
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      cases h1f : OEvalnQ (fun _ => false) (F + 1) cf j1 with
      | none => simp [h1f] at h1
      | some pf =>
        obtain ⟨yf1, qf1⟩ := pf
        cases h1g : OEvalnQ (fun _ => false) (F + 1) cg j1 with
        | none => simp [h1f, h1g] at h1
        | some pg =>
          obtain ⟨yg1, qg1⟩ := pg
          cases h2f : OEvalnQ (fun _ => false) (F + 1) cf j2 with
          | none => simp [h2f] at h2
          | some pf2 =>
            obtain ⟨yf2, qf2⟩ := pf2
            cases h2g : OEvalnQ (fun _ => false) (F + 1) cg j2 with
            | none => simp [h2f, h2g] at h2
            | some pg2 =>
              obtain ⟨yg2, qg2⟩ := pg2
              have heqf : yf1 = yf2 := ihf hst.1 (F + 1) j1 j2 yf1 yf2 qf1 qf2
                h1f h2f (by
                  intro p hp
                  exact hpaths p (by simp [coordDepth] at hp ⊢; omega))
              have heqg : yg1 = yg2 := ihg hst.2 (F + 1) j1 j2 yg1 yg2 qg1 qg2
                h1g h2g (by
                  intro p hp
                  exact hpaths p (by simp [coordDepth] at hp ⊢; omega))
              simp [OEvalnQ, hx1, hx2, h1f, h1g, h2f, h2g] at h1 h2
              obtain ⟨h1y, -⟩ := h1
              obtain ⟨h2y, -⟩ := h2
              rw [← h1y, ← h2y, heqf, heqg]
  | comp cf cg ihf ihg =>
    intro hst F j1 j2 y1 y2 q1 q2 h1 h2 hpaths
    simp only [straightB, Bool.and_eq_true] at hst
    cases F with
    | zero => simp [OEvalnQ] at h1
    | succ F =>
      by_cases hx1 : j1 ≤ F <;> by_cases hx2 : j2 ≤ F <;>
        simp [OEvalnQ, hx1, hx2] at h1 h2
      cases h1g : OEvalnQ (fun _ => false) (F + 1) cg j1 with
      | none => simp [h1g] at h1
      | some pg =>
        obtain ⟨yg1, qg1⟩ := pg
        cases h1f : OEvalnQ (fun _ => false) (F + 1) cf yg1 with
        | none => simp [h1g, h1f] at h1
        | some pf =>
          obtain ⟨yf1, qf1⟩ := pf
          cases h2g : OEvalnQ (fun _ => false) (F + 1) cg j2 with
          | none => simp [h2g] at h2
          | some pg2 =>
            obtain ⟨yg2, qg2⟩ := pg2
            cases h2f : OEvalnQ (fun _ => false) (F + 1) cf yg2 with
            | none => simp [h2g, h2f] at h2
            | some pf2 =>
              obtain ⟨yf2, qf2⟩ := pf2
              have heqg : yg1 = yg2 := ihg hst.2 (F + 1) j1 j2 yg1 yg2 qg1 qg2
                h1g h2g (by
                  intro p hp
                  exact hpaths p (by simp [coordDepth] at hp ⊢; omega))
              have heqf : yf1 = yf2 := ihf hst.1 (F + 1) yg1 yg2 yf1 yf2 qf1 qf2
                h1f h2f (by
                  intro p _
                  rw [heqg])
              simp [OEvalnQ, hx1, hx2, h1g, h1f, h2g, h2f] at h1 h2
              obtain ⟨h1y, -⟩ := h1
              obtain ⟨h2y, -⟩ := h2
              rw [← h1y, ← h2y, heqf]
  | prec cf cg _ _ =>
    intro hst
    simp [straightB] at hst
  | rfind' cf _ =>
    intro hst
    simp [straightB] at hst

theorem coordDepth_pair_le (cf cg : OCode) :
    coordDepth cf ≤ coordDepth (.pair cf cg) ∧
    coordDepth cg ≤ coordDepth (.pair cf cg) := by
  simp [coordDepth]


theorem straight_stop_determined (cf : OCode) (hst : straightB cf = true)
    (F a j1 j2 q1 : Nat)
    (h1 : OEvalnQ (fun _ => false) F cf (Nat.pair a j1) = some (0, q1))
    (hpaths : ∀ p : List Bool, p.length ≤ coordDepth cf →
      pathVal p (Nat.pair a j1) = pathVal p (Nat.pair a j2))
    (h2 : ∃ y q, OEvalnQ (fun _ => false) F cf (Nat.pair a j2) = some (y, q)) :
    ∃ q, OEvalnQ (fun _ => false) F cf (Nat.pair a j2) = some (0, q) := by
  obtain ⟨y, q, hy⟩ := h2
  have heq : 0 = y :=
    eval_value_determined cf hst F (Nat.pair a j1) (Nat.pair a j2) 0 y q1 q h1 hy hpaths
  exact ⟨q, by rw [← heq] at hy; exact hy⟩



/-! ## EBexact: exact-step sum-form bound (loop_collapse_10)

`EBexactStep prev F` is EBsumStep with the rfind' range
sum replaced by the exact visited-step sum: indices
k <= stopIdx cf x (F+1), i.e. step inputs
pair (fst x) (snd x + k) actually visited from snd x to
the actual stop. Soundness (`eval_empty_le_EBexact`):
rfind' auxiliary sums over k <= res-m for the actual
result res (no sqrt range), split by
EBSumOfC_succ_split; prec/comp/pair as in EBsum.
`EBexact_rfindNest_le`: on pair a 0 inputs EBexact of
rfindNest is <= 1 (actual stop at step 0, stopIdx=0),
in contrast to EBsum's (sqrt G+1)^k crossing value. -/

def EBexactStep (prev : OCode → Nat → Nat) (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 1
  | .succ, _ => 1
  | .left, _ => 1
  | .right, _ => 1
  | .query, _ => 1
  | .pair cf cg, x => EBexactStep prev F cf x + EBexactStep prev F cg x
  | .comp cf cg, x => EBexactStep prev F cg x
      + min (EBSumOfC (EBexactStep prev F cf) (vBoundU (F + 1) cg x))
            (Bnd cf (F + 1))
  | .prec cf cg, x => (x.unpair.2 + 1) * EBexactStep prev F cf x.unpair.1
      + EBSumOfC (fun j => EBSumOfC
          (fun i => EBexactStep prev F cg (Nat.pair x.unpair.1 (Nat.pair j i)))
          (Nat.sqrt F)) x.unpair.2
      + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))
  | .rfind' cf, x => EBSumOfC
      (fun k => EBexactStep prev F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1))

def EBexact : Nat → OCode → Nat → Nat
  | 0 => fun _ _ => 0
  | F + 1 => EBexactStep (EBexact F) F

theorem EBexact_succ (F : Nat) (c : OCode) (x : Nat) :
    EBexact (F + 1) c x = EBexactStep (EBexact F) F c x := rfl

theorem EBexactStep_pair (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBexactStep prev F (.pair cf cg) x
      = EBexactStep prev F cf x + EBexactStep prev F cg x := rfl

theorem EBexactStep_comp (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBexactStep prev F (.comp cf cg) x = EBexactStep prev F cg x
      + min (EBSumOfC (EBexactStep prev F cf) (vBoundU (F + 1) cg x))
            (Bnd cf (F + 1)) := rfl

theorem EBexactStep_prec (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBexactStep prev F (.prec cf cg) x
      = (x.unpair.2 + 1) * EBexactStep prev F cf x.unpair.1
        + EBSumOfC (fun j => EBSumOfC
            (fun i => EBexactStep prev F cg (Nat.pair x.unpair.1 (Nat.pair j i)))
            (Nat.sqrt F)) x.unpair.2
        + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)) := rfl

theorem EBexactStep_rfind (prev : OCode → Nat → Nat) (F : Nat) (cf : OCode) (x : Nat) :
    EBexactStep prev F (.rfind' cf) x
      = EBSumOfC (fun k => EBexactStep prev F cf
          (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x (F + 1)) := rfl

theorem EBexactStep_leaf (prev : OCode → Nat → Nat) (F : Nat) (x : Nat) :
    EBexactStep prev F .zero x = 1 ∧ EBexactStep prev F .succ x = 1 ∧
    EBexactStep prev F .left x = 1 ∧ EBexactStep prev F .right x = 1 ∧
    EBexactStep prev F .query x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem EBexactStep_mono {f g : OCode → Nat → Nat} {F F' : Nat}
    (hfg : ∀ c x, f c x ≤ g c x) (hFF : F ≤ F') :
    ∀ (c : OCode) (x : Nat), EBexactStep f F c x ≤ EBexactStep g F' c x := by
  intro c
  induction c with
  | zero => intro x; exact le_rfl
  | succ => intro x; exact le_rfl
  | left => intro x; exact le_rfl
  | right => intro x; exact le_rfl
  | query => intro x; exact le_rfl
  | pair cf cg ihf ihg =>
    intro x
    rw [EBexactStep_pair, EBexactStep_pair]
    exact Nat.add_le_add (ihf x) (ihg x)
  | comp cf cg ihf ihg =>
    intro x
    rw [EBexactStep_comp, EBexactStep_comp]
    refine Nat.add_le_add (ihg x) ?_
    refine min_le_min ?_ (Bnd_mono cf (by omega))
    refine le_trans (EBSumOfC_mono_f (fun z => ihf z) _) ?_
    · exact EBSumOfC_mono_B (vBoundU_mono_F (by omega) cg x)
  | prec cf cg ihf ihg =>
    intro x
    rw [EBexactStep_prec, EBexactStep_prec]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · exact Nat.mul_le_mul_left _ (ihf x.unpair.1)
    · refine EBSumOfC_mono_f (fun j => ?_) _
      refine le_trans (EBSumOfC_mono_f (fun i => ihg _) _) ?_
      · exact EBSumOfC_mono_B (Nat.sqrt_le_sqrt hFF)
    · exact hfg (.prec cf cg) _
  | rfind' cf ihf =>
    intro x
    rw [EBexactStep_rfind, EBexactStep_rfind]
    refine le_trans (EBSumOfC_mono_f (fun k => ihf _) _) ?_
    · exact EBSumOfC_mono_B (stopIdx_mono_le (by omega) cf x)

theorem EBexact_mono_step : ∀ (F : Nat) (c : OCode) (x : Nat),
    EBexact F c x ≤ EBexact (F + 1) c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c x
    rw [EBexact_succ (F + 1), EBexact_succ F]
    exact EBexactStep_mono ihF (Nat.le_succ F) c x

theorem EBexact_mono_le {F G : Nat} (h : F ≤ G) (c : OCode) (x : Nat) :
    EBexact F c x ≤ EBexact G c x := by
  induction G, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (EBexact_mono_step m c x)

theorem EBexact_rfind_step (G : Nat) (cf : OCode) (x : Nat) :
    EBexact (G + 1) (.rfind' cf) x
      = EBSumOfC (fun k => EBexact (G + 1) cf
          (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x (G + 1)) := rfl

/-- Actual empty evaluation of rfindNest at pair a 0. -/
theorem rfindNest_eval_pair0 : ∀ (k F a : Nat), Nat.pair a 0 ≤ F →
    OEvalnQ (fun _ => false) (F + 1) (rfindNest k) (Nat.pair a 0)
      = some (0, 1) := by
  intro k
  induction k with
  | zero =>
    intro F a hg
    simp [rfindNest, OEvalnQ, hg]
  | succ k ih =>
    intro F a hg
    show OEvalnQ (fun _ => false) (F + 1) (.rfind' (rfindNest k)) (Nat.pair a 0)
      = some (0, 1)
    simp [OEvalnQ, hg, ih F a hg, Nat.unpair_pair]

/-- EBexact on rfindNest at pair a 0 inputs: stopIdx = 0
(actual stop at step 0), so EBexact <= 1 by induction. -/
theorem EBexact_rfindNest_le : ∀ (k F a : Nat), Nat.pair a 0 ≤ F →
    EBexact (F + 1) (rfindNest k) (Nat.pair a 0) ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro F a _
    show EBexact (F + 1) .query (Nat.pair a 0) ≤ 1
    rw [EBexact_succ, (EBexactStep_leaf (EBexact F) F (Nat.pair a 0)).2.2.2.2]
  | succ k ih =>
    intro F a hg
    have hev := rfindNest_eval_pair0 (k + 1) F a hg
    have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
    have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
    have hstop : stopIdx (rfindNest k) (Nat.pair a 0) (F + 1) = 0 := by
      have h := stopIdx_of_eval (rfindNest k) (Nat.pair a 0) 0 1 (F + 1) hev
      rw [hun2] at h
      simpa using h
    have hstep := EBexact_rfind_step F (rfindNest k) (Nat.pair a 0)
    rw [hun1, hun2, hstop] at hstep
    show EBexact (F + 1) (.rfind' (rfindNest k)) (Nat.pair a 0) ≤ 1
    rw [hstep]
    exact ih F a hg

/-- Witness comparison: EBexact at the loop_08/09 crossing
witness pair (rfindNest (3d+1)) zero, fuel 3d+4, is at
most 2, below altQ d for all d>=1. -/
theorem EBexact_pair_rfindNest_lt_altQ : ∀ d, 1 ≤ d →
    EBexact (3 * d + 4) (.pair (rfindNest (3 * d + 1)) .zero) 0 < altQ d := by
  intro d hd
  have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; simp
  have hnest : EBexact (3 * d + 4) (rfindNest (3 * d + 1)) 0 ≤ 1 := by
    have h := EBexact_rfindNest_le (3 * d + 1) (3 * d + 3) 0 (by
      rw [hpair00]; exact Nat.zero_le _)
    rwa [hpair00] at h
  have hzero : EBexact (3 * d + 4) .zero 0 = 1 := by
    show EBexact ((3 * d + 3) + 1) .zero 0 = 1
    rw [EBexact_succ, (EBexactStep_leaf (EBexact (3 * d + 3)) (3 * d + 3) 0).1]
  have hpair : EBexact (3 * d + 4) (.pair (rfindNest (3 * d + 1)) .zero) 0
      = EBexact (3 * d + 4) (rfindNest (3 * d + 1)) 0
        + EBexact (3 * d + 4) .zero 0 := rfl
  have h3d : 3 ≤ 3 ^ d := by
    have h := Nat.pow_le_pow_right (show 1 ≤ 3 by norm_num) hd
    simpa using h
  have halt := altQ_eq d
  rw [hpair, hzero]
  omega



/-! ## EBexact soundness (loop_collapse_10)

`eval_empty_le_EBexact_aux`: successful empty evaluations
at fuel G <= F satisfy q <= EBexact G c x, by induction
on F with code induction at top fuel. The rfind'
auxiliary sums over actual visited inputs
pair a (m+k), k <= res-m (res the actual stop from the
evaluation), split by EBSumOfC_succ_split; the main step
matches stopIdx to res-m via stopIdx_of_eval. prec/comp/
pair as in EBsum. -/

theorem eval_empty_le_EBexact_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ EBexact G c x := by
  intro F
  induction F with
  | zero =>
    intro G hG c x y q h
    have hG0 : G = 0 := by omega
    subst hG0
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro G hG c
    by_cases hGF : G ≤ F
    · exact ihF G hGF c
    · have hGeq : G = F + 1 := by omega
      subst hGeq
      induction c with
      | zero =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBexact_succ, (EBexactStep_leaf (EBexact F) F x).1]
        exact Nat.zero_le 1
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBexact_succ, (EBexactStep_leaf (EBexact F) F x).2.1]
        exact Nat.zero_le 1
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBexact_succ, (EBexactStep_leaf (EBexact F) F x).2.2.1]
        exact Nat.zero_le 1
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBexact_succ, (EBexactStep_leaf (EBexact F) F x).2.2.2.1]
        exact Nat.zero_le 1
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [EBexact_succ, (EBexactStep_leaf (EBexact F) F x).2.2.2.2]
      | pair cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
            | none => simp [OEvalnQ, hx, hf, hg] at h
            | some pg =>
              obtain ⟨yf, qf⟩ := pf
              obtain ⟨yg, qg⟩ := pg
              simp [OEvalnQ, hx, hf, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EBexact_succ, EBexactStep_pair]
              exact Nat.add_le_add (ihf x yf qf hf) (ihg x yg qg hg)
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hg] at h
          | some pg =>
            obtain ⟨yg, qg⟩ := pg
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
            | none => simp [OEvalnQ, hx, hg, hf] at h
            | some pf =>
              obtain ⟨yf, qf⟩ := pf
              simp [OEvalnQ, hx, hg, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EBexact_succ, EBexactStep_comp]
              refine Nat.add_le_add (ihg x yg qg hg) ?_
              have h1 : qf ≤ EBSumOfC (EBexactStep (EBexact F) F cf)
                  (vBoundU (F + 1) cg x) :=
                le_trans (ihf yg yf qf hf)
                  (le_EBSumOfC (eval_empty_output_le_vBoundU (F + 1) cg x yg qg hg))
              have h2 : qf ≤ Bnd cf (F + 1) :=
                query_bound_prod _ _ _ _ _ _ hf
              exact le_min h1 h2
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        by_cases hx : Nat.pair a m ≤ F
        · cases m with
          | zero =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              simp [OEvalnQ, hx, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqb : qb ≤ EBexactStep (EBexact F) F cf a := ihf a yf qb hf
              have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
              rw [EBexact_succ, EBexactStep_prec, hun1, hun2]
              omega
          | succ m =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg)
                  (Nat.pair a m) with
              | none => simp [OEvalnQ, hx, hf, hrec] at h
              | some pr =>
                obtain ⟨i, qi⟩ := pr
                cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                    (Nat.pair a (Nat.pair m i)) with
                | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
                | some pg =>
                  obtain ⟨z, qz⟩ := pg
                  simp [OEvalnQ, hx, hf, hrec, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hqb : qb ≤ EBexactStep (EBexact F) F cf a := ihf a yf qb hf
                  have hqi : qi ≤ EBexact F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hi_le : i ≤ Nat.sqrt F := by
                    have h1 : i * i ≤ Nat.pair m i := sq_le_pair_right m i
                    have h2 : Nat.pair m i ≤ Nat.pair a (Nat.pair m i) :=
                      le_pair_right a (Nat.pair m i)
                    have h3 : Nat.pair a (Nat.pair m i) ≤ F :=
                      eval_succ_guard_local hg
                    exact Nat.le_sqrt.mpr (le_trans h1 (le_trans h2 h3))
                  have hqz1 : qz ≤ EBexactStep (EBexact F) F cg
                      (Nat.pair a (Nat.pair m i)) := ihg _ z qz hg
                  have hinner : EBexactStep (EBexact F) F cg (Nat.pair a (Nat.pair m i))
                      ≤ EBSumOfC (fun i' => EBexactStep (EBexact F) F cg
                          (Nat.pair a (Nat.pair m i'))) (Nat.sqrt F) :=
                    le_EBSumOfC (g := fun i' => EBexactStep (EBexact F) F cg
                      (Nat.pair a (Nat.pair m i'))) hi_le
                  have houter : EBSumOfC (fun i' => EBexactStep (EBexact F) F cg
                        (Nat.pair a (Nat.pair m i'))) (Nat.sqrt F)
                      ≤ EBSumOfC (fun j => EBSumOfC
                          (fun i' => EBexactStep (EBexact F) F cg (Nat.pair a (Nat.pair j i')))
                          (Nat.sqrt F)) (m + 1) :=
                    le_EBSumOfC (g := fun j => EBSumOfC
                      (fun i' => EBexactStep (EBexact F) F cg (Nat.pair a (Nat.pair j i')))
                      (Nat.sqrt F)) (Nat.le_succ m)
                  have hqz : qz ≤ EBSumOfC (fun j => EBSumOfC
                        (fun i' => EBexactStep (EBexact F) F cg (Nat.pair a (Nat.pair j i')))
                        (Nat.sqrt F)) (m + 1) :=
                    le_trans hqz1 (le_trans hinner houter)
                  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
                    rw [Nat.unpair_pair]
                  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
                    rw [Nat.unpair_pair]
                  rw [EBexact_succ, EBexactStep_prec, hun1, hun2]
                  have hsub1 : m + 1 - 1 = m := by omega
                  rw [hsub1]
                  have hm1 : EBexactStep (EBexact F) F cf a
                      ≤ (m + 1 + 1) * EBexactStep (EBexact F) F cf a :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  omega
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        have aux : ∀ (G : Nat), G ≤ F + 1 → ∀ (a m res qr : Nat),
            OEvalnQ (fun _ => false) G (.rfind' cf) (Nat.pair a m)
              = some (res, qr) →
            m ≤ res
              ∧ qr ≤ EBSumOfC (fun k => EBexact (F + 1) cf (Nat.pair a (m + k)))
                  (res - m) := by
          intro G
          induction G with
          | zero =>
            intro _ a m res qr h
            simp [OEvalnQ] at h
          | succ G ihG =>
            intro hG a m res qr h
            have hcfb : ∀ (z yv qv : Nat),
                OEvalnQ (fun _ => false) (G + 1) cf z = some (yv, qv) →
                qv ≤ EBexact (F + 1) cf z := by
              intro z yv qv hz
              by_cases hle : G + 1 ≤ F
              · exact le_trans (ihF (G + 1) hle cf z yv qv hz)
                  (EBexact_mono_le (by omega) cf z)
              · have hGF : G = F := by omega
                subst hGF
                exact ihf z yv qv hz
            by_cases hx2 : Nat.pair a m ≤ G
            · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
              | none => simp [OEvalnQ, hx2, hf] at h
              | some pf =>
                obtain ⟨yv, qx⟩ := pf
                have hqx := hcfb _ _ _ hf
                by_cases hy : yv = 0
                · simp [OEvalnQ, hx2, hf, hy] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨le_rfl, ?_⟩
                  have h0 : EBexact (F + 1) cf (Nat.pair a (m + 0))
                      ≤ EBSumOfC (fun k => EBexact (F + 1) cf (Nat.pair a (m + k)))
                          (m - m) :=
                    le_EBSumOfC (g := fun k => EBexact (F + 1) cf (Nat.pair a (m + k)))
                      (Nat.zero_le _)
                  rw [Nat.add_zero] at h0
                  exact le_trans hqx h0
                · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
                      (Nat.pair a (m + 1)) with
                  | none => simp [OEvalnQ, hx2, hf, hy, hrec] at h
                  | some pr =>
                    obtain ⟨res2, qr2⟩ := pr
                    simp [OEvalnQ, hx2, hf, hy, hrec] at h
                    obtain ⟨h1, h2⟩ := h
                    subst h1
                    rw [← h2]
                    obtain ⟨hmle, hqr⟩ :=
                      ihG (by omega) a (m + 1) res2 qr2 hrec
                    refine ⟨by omega, ?_⟩
                    have hsplit : EBSumOfC
                          (fun k => EBexact (F + 1) cf (Nat.pair a (m + k)))
                          (res2 - m)
                        = EBexact (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBexact (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) := by
                      have hB : res2 - m = (res2 - (m + 1)) + 1 := by omega
                      have hs := EBSumOfC_succ_split
                        (fun k => EBexact (F + 1) cf (Nat.pair a (m + k)))
                        (res2 - (m + 1))
                      rw [hB, hs]
                      show EBexact (F + 1) cf (Nat.pair a (m + 0))
                          + EBSumOfC (fun k => EBexact (F + 1) cf
                              (Nat.pair a (m + (k + 1)))) (res2 - (m + 1))
                        = EBexact (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBexact (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1))
                      have hcong : EBSumOfC
                            (fun k => EBexact (F + 1) cf (Nat.pair a (m + (k + 1))))
                            (res2 - (m + 1))
                          = EBSumOfC (fun k => EBexact (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        EBSumOfC_congr (fun k _ => by
                          have hidx : m + (k + 1) = m + 1 + k := by ring
                          rw [hidx])
                      rw [hcong, show m + 0 = m from Nat.add_zero m]
                    calc qx + qr2
                        ≤ EBexact (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBexact (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        Nat.add_le_add hqx hqr
                      _ = EBSumOfC (fun k => EBexact (F + 1) cf (Nat.pair a (m + k)))
                            (res2 - m) := hsplit.symm
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
        have hstop : stopIdx cf (Nat.pair a m) (F + 1) = y - m := by
          have hh := stopIdx_of_eval cf (Nat.pair a m) y q (F + 1) h
          rwa [hun2] at hh
        rw [EBexact_succ, EBexactStep_rfind, hun1, hun2, hstop]
        exact hqr

theorem eval_empty_le_EBexact (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ EBexact F c x :=
  eval_empty_le_EBexact_aux F F le_rfl c x y q h

theorem tmCost_empty_le_EBexact (F : Nat) (c : OCode) (x q : Nat)
    (h : tmCost (fun _ => false) F c x = (F, q)) :
    q ≤ EBexact F c x := by
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he] at h
    omega
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact eval_empty_le_EBexact F c x y q he



/-! ## EBexact2 prerequisites (loop_collapse_11): query counts,
stopIdx on rfindNest, EBexact2 definition

`qCount cf` counts query leaves; for straight-line cf
every query leaf executes exactly once per successful
eval (`straight_query_count`), and EBexact2Step on
straight cf is at most codeSize at every input
(`EBexact2Step_straight_le`) — tower inputs from comp
inner outputs do not inflate straight cf. `stopIdx` on
rfindNest is 0 at every input/fuel: nest(k+1) either
fails or stops at snd (lemma rfindNest_eval_eq:
successful evals of nest(k+1) at pair a m have value m
and (k=0 or m=0), by lexicographic fuel/code induction).
Hence EBexactStep/EBexact2Step on rfindNest is <=1 at
every input. -/

def qCount : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 1
  | .pair cf cg => qCount cf + qCount cg
  | .comp cf cg => qCount cf + qCount cg
  | .prec _ _ => 0
  | .rfind' _ => 0

theorem straight_query_count : ∀ (cf : OCode), straightB cf = true →
    ∀ (F z y q : Nat),
      OEvalnQ (fun _ => false) F cf z = some (y, q) → q = qCount cf := by
  intro cf
  induction cf with
  | zero =>
    intro _ F z y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : z ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | succ =>
    intro _ F z y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : z ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | left =>
    intro _ F z y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : z ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | right =>
    intro _ F z y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : z ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | query =>
    intro _ F z y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : z ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨_, rfl⟩ := h
      rfl
  | pair cf cg ihf ihg =>
    intro hst F z y q h
    simp only [straightB, Bool.and_eq_true] at hst
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : z ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) cf z with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ (fun _ => false) (F + 1) cg z with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihf hst.1 (F + 1) z yf qf hf
            have h2 := ihg hst.2 (F + 1) z yg qg hg
            simp only [qCount]
            rw [h1, h2]
      · simp [OEvalnQ, hx] at h
  | comp cf cg ihf ihg =>
    intro hst F z y q h
    simp only [straightB, Bool.and_eq_true] at hst
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : z ≤ F
      · cases hg : OEvalnQ (fun _ => false) (F + 1) cg z with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihg hst.2 (F + 1) z yg qg hg
            have h2 := ihf hst.1 (F + 1) yg yf qf hf
            simp only [qCount]
            rw [h1, h2, Nat.add_comm]
      · simp [OEvalnQ, hx] at h
  | prec cf cg _ _ =>
    intro hst
    simp [straightB] at hst
  | rfind' cf _ =>
    intro hst
    simp [straightB] at hst

/-- Successful evals of rfindNest (k+1) at pair a m have
value m, and unless k=0 also m=0 (nested search never
stops at positive index). -/
theorem rfindNest_eval_eq : ∀ (F k a m y q : Nat),
    OEvalnQ (fun _ => false) F (rfindNest (k + 1)) (Nat.pair a m)
      = some (y, q) → y = m ∧ (k = 0 ∨ m = 0) := by
  intro F
  induction F with
  | zero =>
    intro k a m y q h
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro k
    induction k with
    | zero =>
      intro a m y q h
      by_cases hx : Nat.pair a m ≤ F
      · simp [rfindNest, OEvalnQ, hx] at h
        obtain ⟨hy, -⟩ := h
        exact ⟨hy.symm, Or.inl rfl⟩
      · simp [rfindNest, OEvalnQ, hx] at h
    | succ k ihk =>
      intro a m y q h
      rw [show rfindNest (k + 1 + 1) = .rfind' (rfindNest (k + 1)) from rfl] at h
      by_cases hx : Nat.pair a m ≤ F
      · cases hf : OEvalnQ (fun _ => false) (F + 1) (rfindNest (k + 1))
            (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨v, qx⟩ := pf
          obtain ⟨hvm, hk0m⟩ := ihk a m v qx hf
          by_cases hv0 : v = 0
          · simp [OEvalnQ, hx, hf, hv0] at h
            obtain ⟨rfl, -⟩ := h
            exact ⟨rfl, Or.inr (by omega)⟩
          · cases hrec : OEvalnQ (fun _ => false) F (.rfind' (rfindNest (k + 1)))
                (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hv0, hrec] at h
            | some pr =>
              obtain ⟨res, qr⟩ := pr
              have hr := ihF (k + 1) a (m + 1) res qr hrec
              simp at hr
      · simp [OEvalnQ, hx] at h

theorem stopIdx_rfindNest_zero : ∀ (k z F : Nat),
    stopIdx (rfindNest k) z F = 0 := by
  intro k z F
  obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = z :=
    ⟨z.unpair.1, z.unpair.2, Nat.pair_unpair z⟩
  cases hev : OEvalnQ (fun _ => false) F (.rfind' (rfindNest k)) (Nat.pair a m) with
  | none => simp [stopIdx, hev]
  | some p =>
    obtain ⟨y, q⟩ := p
    have hy := (rfindNest_eval_eq F k a m y q hev).1
    have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
    simp [stopIdx, hev, hy, hun2]

theorem EBexactStep_rfindNest_le : ∀ (k : Nat) (prev : OCode → Nat → Nat)
    (F z : Nat), EBexactStep prev F (rfindNest k) z ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro prev F z
    show EBexactStep prev F .query z ≤ 1
    exact le_of_eq (EBexactStep_leaf prev F z).2.2.2.2
  | succ k ih =>
    intro prev F z
    show EBexactStep prev F (.rfind' (rfindNest k)) z ≤ 1
    rw [EBexactStep_rfind, stopIdx_rfindNest_zero]
    show EBexactStep prev F (rfindNest k) (Nat.pair z.unpair.1 (z.unpair.2 + 0)) ≤ 1
    rw [Nat.add_zero, Nat.pair_unpair]
    exact ih prev F z

/-- EBexact2: comp at the actual inner output (via
out0Val), prec over the actual intermediate sequence
(via out0Val of the recursive prec), rfind' via loop10
EBexactStep terms at actual stopIdx inputs. -/
def EBexact2Step (prev : OCode → Nat → Nat) (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 1
  | .succ, _ => 1
  | .left, _ => 1
  | .right, _ => 1
  | .query, _ => 1
  | .pair cf cg, x => EBexact2Step prev F cf x + EBexact2Step prev F cg x
  | .comp cf cg, x => EBexact2Step prev F cg x
      + EBexact2Step prev F cf (out0Val cg x (F + 1))
  | .prec cf cg, x => (x.unpair.2 + 1) * EBexact2Step prev F cf x.unpair.1
      + EBSumOfC (fun j => EBexact2Step prev F cg
          (Nat.pair x.unpair.1
            (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
          (x.unpair.2 - 1)
      + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))
  | .rfind' cf, x => EBSumOfC
      (fun k => EBexactStep (EBexact F) F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1))

def EBexact2 : Nat → OCode → Nat → Nat
  | 0 => fun _ _ => 0
  | F + 1 => EBexact2Step (EBexact2 F) F

theorem EBexact2_succ (F : Nat) (c : OCode) (x : Nat) :
    EBexact2 (F + 1) c x = EBexact2Step (EBexact2 F) F c x := rfl

theorem EBexact2Step_pair (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBexact2Step prev F (.pair cf cg) x
      = EBexact2Step prev F cf x + EBexact2Step prev F cg x := rfl

theorem EBexact2Step_comp (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBexact2Step prev F (.comp cf cg) x = EBexact2Step prev F cg x
      + EBexact2Step prev F cf (out0Val cg x (F + 1)) := rfl

theorem EBexact2Step_prec (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBexact2Step prev F (.prec cf cg) x
      = (x.unpair.2 + 1) * EBexact2Step prev F cf x.unpair.1
        + EBSumOfC (fun j => EBexact2Step prev F cg
            (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
            (x.unpair.2 - 1)
        + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)) := rfl

theorem EBexact2Step_rfind (prev : OCode → Nat → Nat) (F : Nat) (cf : OCode) (x : Nat) :
    EBexact2Step prev F (.rfind' cf) x
      = EBSumOfC (fun k => EBexactStep (EBexact F) F cf
          (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x (F + 1)) := rfl

theorem EBexact2Step_leaf (prev : OCode → Nat → Nat) (F : Nat) (x : Nat) :
    EBexact2Step prev F .zero x = 1 ∧ EBexact2Step prev F .succ x = 1 ∧
    EBexact2Step prev F .left x = 1 ∧ EBexact2Step prev F .right x = 1 ∧
    EBexact2Step prev F .query x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- EBexact2Step is monotone in prev at fixed fuel (the
comp/prec out0Val/stopIdx terms use the same fuel on both
sides). Fuel monotonicity of EBexact2 itself FAILS in
general: out0Val cg x (F+1) jumps from the failure
default x to the actual output yg as F grows, and
EBexact2Step cf is not input-monotone; soundness below
does not need fuel monotonicity (same-fuel code IH at
comp/prec, loop10 EBexact for rfind' terms). -/
theorem EBexact2Step_mono_prev {f g : OCode → Nat → Nat}
    (hfg : ∀ c x, f c x ≤ g c x) (F : Nat) :
    ∀ (c : OCode) (x : Nat), EBexact2Step f F c x ≤ EBexact2Step g F c x := by
  intro c
  induction c with
  | zero => intro x; exact le_rfl
  | succ => intro x; exact le_rfl
  | left => intro x; exact le_rfl
  | right => intro x; exact le_rfl
  | query => intro x; exact le_rfl
  | pair cf cg ihf ihg =>
    intro x
    rw [EBexact2Step_pair, EBexact2Step_pair]
    exact Nat.add_le_add (ihf x) (ihg x)
  | comp cf cg ihf ihg =>
    intro x
    rw [EBexact2Step_comp, EBexact2Step_comp]
    exact Nat.add_le_add (ihg x) (ihf _)
  | prec cf cg ihf ihg =>
    intro x
    rw [EBexact2Step_prec, EBexact2Step_prec]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · exact Nat.mul_le_mul_left _ (ihf x.unpair.1)
    · exact EBSumOfC_mono_f (fun j => ihg _) _
    · exact hfg (.prec cf cg) _
  | rfind' cf ihf =>
    intro x
    rw [EBexact2Step_rfind, EBexact2Step_rfind]

theorem EBexact2Step_straight_le : ∀ (cf : OCode), straightB cf = true →
    ∀ (prev : OCode → Nat → Nat) (F z : Nat),
      EBexact2Step prev F cf z ≤ codeSize cf := by
  intro cf
  induction cf with
  | zero =>
    intro _ prev F z
    exact le_of_eq (EBexact2Step_leaf prev F z).1
  | succ =>
    intro _ prev F z
    exact le_of_eq (EBexact2Step_leaf prev F z).2.1
  | left =>
    intro _ prev F z
    exact le_of_eq (EBexact2Step_leaf prev F z).2.2.1
  | right =>
    intro _ prev F z
    exact le_of_eq (EBexact2Step_leaf prev F z).2.2.2.1
  | query =>
    intro _ prev F z
    exact le_of_eq (EBexact2Step_leaf prev F z).2.2.2.2
  | pair cf cg ihf ihg =>
    intro hst prev F z
    simp only [straightB, Bool.and_eq_true] at hst
    rw [EBexact2Step_pair]
    have h1 := ihf hst.1 prev F z
    have h2 := ihg hst.2 prev F z
    have hsize : codeSize (.pair cf cg) = 1 + codeSize cf + codeSize cg := rfl
    omega
  | comp cf cg ihf ihg =>
    intro hst prev F z
    simp only [straightB, Bool.and_eq_true] at hst
    rw [EBexact2Step_comp]
    have h1 := ihg hst.2 prev F z
    have h2 := ihf hst.1 prev F (out0Val cg z (F + 1))
    have hsize : codeSize (.comp cf cg) = 1 + codeSize cf + codeSize cg := rfl
    omega
  | prec cf cg _ _ =>
    intro hst
    simp [straightB] at hst
  | rfind' cf _ =>
    intro hst
    simp [straightB] at hst

theorem EBexact2Step_rfindNest_le : ∀ (k : Nat) (prev : OCode → Nat → Nat)
    (F z : Nat), EBexact2Step prev F (rfindNest k) z ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro prev F z
    show EBexact2Step prev F .query z ≤ 1
    exact le_of_eq (EBexact2Step_leaf prev F z).2.2.2.2
  | succ k ih =>
    intro prev F z
    show EBexact2Step prev F (.rfind' (rfindNest k)) z ≤ 1
    rw [EBexact2Step_rfind, stopIdx_rfindNest_zero]
    show EBexactStep (EBexact F) F (rfindNest k)
      (Nat.pair z.unpair.1 (z.unpair.2 + 0)) ≤ 1
    exact EBexactStep_rfindNest_le k (EBexact F) F _

theorem codeSize_sqCode_eq : ∀ k, codeSize (sqCode k) = 4 * k + 1 := by
  intro k
  induction k with
  | zero => simp [sqCode, codeSize]
  | succ k ih =>
    show codeSize (.comp (.pair .succ .succ) (sqCode k)) = 4 * (k + 1) + 1
    simp only [codeSize, ih]
    omega

theorem EBexact2_sqCode_le : ∀ (k F : Nat), EBexact2 F (sqCode k) 0 ≤ 2 * k + 1 := by
  intro k
  induction k with
  | zero =>
    intro F
    cases F with
    | zero => simp [EBexact2]
    | succ F =>
      show EBexact2 (F + 1) .succ 0 ≤ 2 * 0 + 1
      rw [EBexact2_succ, (EBexact2Step_leaf (EBexact2 F) F 0).2.1]
  | succ k ih =>
    intro F
    cases F with
    | zero => simp [EBexact2]
    | succ F =>
      show EBexact2 (F + 1) (.comp (.pair .succ .succ) (sqCode k)) 0
        ≤ 2 * (k + 1) + 1
      rw [EBexact2_succ, EBexact2Step_comp]
      have h1 : EBexact2Step (EBexact2 F) F (sqCode k) 0 ≤ 2 * k + 1 :=
        ih (F + 1)
      have h2 : EBexact2Step (EBexact2 F) F (.pair .succ .succ)
          (out0Val (sqCode k) 0 (F + 1)) = 2 := by
        rw [EBexact2Step_pair,
          (EBexact2Step_leaf _ _ (out0Val (sqCode k) 0 (F + 1))).2.1]
      omega

theorem altQ_gt_linear : ∀ k, 1 ≤ k → 2 * k + 2 < altQ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have heq : altQ (m + 1) = 3 * altQ m + 1 := rfl
    omega

/-- Witness comparison for EBexact2: comp of sqCode tower
into rfindNest 1 at its own product fuel. The tower
output value (sqVal) enters only through out0Val into
rfindNest 1, whose EBexact2Step is <=1 at every input;
sqCode itself costs <=2k+1. Total <=2k+2 < altQ k. -/
theorem EBexact2_comp_witness_lt_altQ : ∀ k, 1 ≤ k →
    EBexact2 (4 * k + 4) (.comp (rfindNest 1) (sqCode k)) 0 < altQ k := by
  intro k hk
  have hsize : codeSize (.comp (rfindNest 1) (sqCode k)) = 4 * k + 4 := by
    simp only [codeSize, codeSize_rfindNest, codeSize_sqCode_eq]
    omega
  show EBexact2 ((4 * k + 3) + 1) (.comp (rfindNest 1) (sqCode k)) 0 < altQ k
  rw [EBexact2_succ, EBexact2Step_comp]
  have h1 : EBexact2Step (EBexact2 (4 * k + 3)) (4 * k + 3) (sqCode k) 0
      ≤ 2 * k + 1 :=
    EBexact2_sqCode_le k (4 * k + 4)
  have h2 : EBexact2Step (EBexact2 (4 * k + 3)) (4 * k + 3) (rfindNest 1)
      (out0Val (sqCode k) 0 (4 * k + 4)) ≤ 1 :=
    EBexact2Step_rfindNest_le 1 _ _ _
  have h3 := altQ_gt_linear k hk
  calc EBexact2Step (EBexact2 (4 * k + 3)) (4 * k + 3) (sqCode k) 0
        + EBexact2Step (EBexact2 (4 * k + 3)) (4 * k + 3) (rfindNest 1)
          (out0Val (sqCode k) 0 (4 * k + 4))
      ≤ (2 * k + 1) + 1 := Nat.add_le_add h1 h2
    _ = 2 * k + 2 := by ring
    _ < altQ k := h3



/-! ## EBexact2 soundness (loop_collapse_11): comp at actual
output, prec over actual intermediate sequence

`eval_empty_le_EBexact2_aux`: comp cf bound at the actual
inner output yg = out0Val cg x (F+1) (out0Val_spec), no
range/min needed; prec cg term at the last round bounded
by the exact-sequence sum at j=snd-1
(seqVal = out0Val prec (pair a j) F = actual intermediate
i by out0Val_spec on the recursive eval); rfind' via the
loop_10 EBexact auxiliary (EBexact2Step rfind' uses
EBexactStep terms). No fuel monotonicity of EBexact2 is
needed or claimed (see EBexact2Step_mono_prev remark). -/

theorem eval_empty_le_EBexact2_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ EBexact2 G c x := by
  intro F
  induction F with
  | zero =>
    intro G hG c x y q h
    have hG0 : G = 0 := by omega
    subst hG0
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro G hG c
    by_cases hGF : G ≤ F
    · exact ihF G hGF c
    · have hGeq : G = F + 1 := by omega
      subst hGeq
      induction c with
      | zero =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBexact2_succ, (EBexact2Step_leaf (EBexact2 F) F x).1]
        exact Nat.zero_le 1
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBexact2_succ, (EBexact2Step_leaf (EBexact2 F) F x).2.1]
        exact Nat.zero_le 1
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBexact2_succ, (EBexact2Step_leaf (EBexact2 F) F x).2.2.1]
        exact Nat.zero_le 1
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBexact2_succ, (EBexact2Step_leaf (EBexact2 F) F x).2.2.2.1]
        exact Nat.zero_le 1
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [EBexact2_succ, (EBexact2Step_leaf (EBexact2 F) F x).2.2.2.2]
      | pair cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
            | none => simp [OEvalnQ, hx, hf, hg] at h
            | some pg =>
              obtain ⟨yf, qf⟩ := pf
              obtain ⟨yg, qg⟩ := pg
              simp [OEvalnQ, hx, hf, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EBexact2_succ, EBexact2Step_pair]
              exact Nat.add_le_add (ihf x yf qf hf) (ihg x yg qg hg)
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hg] at h
          | some pg =>
            obtain ⟨yg, qg⟩ := pg
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
            | none => simp [OEvalnQ, hx, hg, hf] at h
            | some pf =>
              obtain ⟨yf, qf⟩ := pf
              simp [OEvalnQ, hx, hg, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EBexact2_succ, EBexact2Step_comp]
              refine Nat.add_le_add (ihg x yg qg hg) ?_
              have hyg : yg = out0Val cg x (F + 1) :=
                out0Val_spec cg x (F + 1) yg qg hg
              have hcf := ihf yg yf qf hf
              rwa [hyg] at hcf
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        by_cases hx : Nat.pair a m ≤ F
        · cases m with
          | zero =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              simp [OEvalnQ, hx, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqb : qb ≤ EBexact2Step (EBexact2 F) F cf a := ihf a yf qb hf
              have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
              rw [EBexact2_succ, EBexact2Step_prec, hun1, hun2]
              omega
          | succ m =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg)
                  (Nat.pair a m) with
              | none => simp [OEvalnQ, hx, hf, hrec] at h
              | some pr =>
                obtain ⟨i, qi⟩ := pr
                cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                    (Nat.pair a (Nat.pair m i)) with
                | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
                | some pg =>
                  obtain ⟨z, qz⟩ := pg
                  simp [OEvalnQ, hx, hf, hrec, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hqb : qb ≤ EBexact2Step (EBexact2 F) F cf a := ihf a yf qb hf
                  have hqi : qi ≤ EBexact2 F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hqz1 : qz ≤ EBexact2Step (EBexact2 F) F cg
                      (Nat.pair a (Nat.pair m i)) := ihg _ z qz hg
                  have hseq : out0Val (.prec cf cg) (Nat.pair a m) F = i :=
                    (out0Val_spec (.prec cf cg) (Nat.pair a m) F i qi hrec).symm
                  have h1 : EBexact2Step (EBexact2 F) F cg
                        (Nat.pair a (Nat.pair m (out0Val (.prec cf cg) (Nat.pair a m) F)))
                      ≤ EBSumOfC (fun j => EBexact2Step (EBexact2 F) F cg
                          (Nat.pair a (Nat.pair j
                            (out0Val (.prec cf cg) (Nat.pair a j) F)))) m :=
                    le_EBSumOfC (g := fun j => EBexact2Step (EBexact2 F) F cg
                      (Nat.pair a (Nat.pair j
                        (out0Val (.prec cf cg) (Nat.pair a j) F)))) (le_refl m)
                  rw [hseq] at h1
                  have hqz : qz ≤ EBSumOfC (fun j => EBexact2Step (EBexact2 F) F cg
                        (Nat.pair a (Nat.pair j
                          (out0Val (.prec cf cg) (Nat.pair a j) F)))) m :=
                    le_trans hqz1 h1
                  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
                    rw [Nat.unpair_pair]
                  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
                    rw [Nat.unpair_pair]
                  rw [EBexact2_succ, EBexact2Step_prec, hun1, hun2]
                  have hsub1 : m + 1 - 1 = m := by omega
                  rw [hsub1]
                  have hm1 : EBexact2Step (EBexact2 F) F cf a
                      ≤ (m + 1 + 1) * EBexact2Step (EBexact2 F) F cf a :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  omega
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        have aux : ∀ (G : Nat), G ≤ F + 1 → ∀ (a m res qr : Nat),
            OEvalnQ (fun _ => false) G (.rfind' cf) (Nat.pair a m)
              = some (res, qr) →
            m ≤ res
              ∧ qr ≤ EBSumOfC (fun k => EBexact (F + 1) cf (Nat.pair a (m + k)))
                  (res - m) := by
          intro G
          induction G with
          | zero =>
            intro _ a m res qr h
            simp [OEvalnQ] at h
          | succ G ihG =>
            intro hG a m res qr h
            have hcfb : ∀ (z yv qv : Nat),
                OEvalnQ (fun _ => false) (G + 1) cf z = some (yv, qv) →
                qv ≤ EBexact (F + 1) cf z := by
              intro z yv qv hz
              exact le_trans (eval_empty_le_EBexact (G + 1) cf z yv qv hz)
                (EBexact_mono_le (by omega) cf z)
            by_cases hx2 : Nat.pair a m ≤ G
            · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
              | none => simp [OEvalnQ, hx2, hf] at h
              | some pf =>
                obtain ⟨yv, qx⟩ := pf
                have hqx := hcfb _ _ _ hf
                by_cases hy : yv = 0
                · simp [OEvalnQ, hx2, hf, hy] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨le_rfl, ?_⟩
                  have h0 : EBexact (F + 1) cf (Nat.pair a (m + 0))
                      ≤ EBSumOfC (fun k => EBexact (F + 1) cf (Nat.pair a (m + k)))
                          (m - m) :=
                    le_EBSumOfC (g := fun k => EBexact (F + 1) cf (Nat.pair a (m + k)))
                      (Nat.zero_le _)
                  rw [Nat.add_zero] at h0
                  exact le_trans hqx h0
                · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
                      (Nat.pair a (m + 1)) with
                  | none => simp [OEvalnQ, hx2, hf, hy, hrec] at h
                  | some pr =>
                    obtain ⟨res2, qr2⟩ := pr
                    simp [OEvalnQ, hx2, hf, hy, hrec] at h
                    obtain ⟨h1, h2⟩ := h
                    subst h1
                    rw [← h2]
                    obtain ⟨hmle, hqr⟩ :=
                      ihG (by omega) a (m + 1) res2 qr2 hrec
                    refine ⟨by omega, ?_⟩
                    have hsplit : EBSumOfC
                          (fun k => EBexact (F + 1) cf (Nat.pair a (m + k)))
                          (res2 - m)
                        = EBexact (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBexact (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) := by
                      have hB : res2 - m = (res2 - (m + 1)) + 1 := by omega
                      have hs := EBSumOfC_succ_split
                        (fun k => EBexact (F + 1) cf (Nat.pair a (m + k)))
                        (res2 - (m + 1))
                      rw [hB, hs]
                      show EBexact (F + 1) cf (Nat.pair a (m + 0))
                          + EBSumOfC (fun k => EBexact (F + 1) cf
                              (Nat.pair a (m + (k + 1)))) (res2 - (m + 1))
                        = EBexact (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBexact (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1))
                      have hcong : EBSumOfC
                            (fun k => EBexact (F + 1) cf (Nat.pair a (m + (k + 1))))
                            (res2 - (m + 1))
                          = EBSumOfC (fun k => EBexact (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        EBSumOfC_congr (fun k _ => by
                          have hidx : m + (k + 1) = m + 1 + k := by ring
                          rw [hidx])
                      rw [hcong, show m + 0 = m from Nat.add_zero m]
                    calc qx + qr2
                        ≤ EBexact (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBexact (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        Nat.add_le_add hqx hqr
                      _ = EBSumOfC (fun k => EBexact (F + 1) cf (Nat.pair a (m + k)))
                            (res2 - m) := hsplit.symm
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
        have hstop : stopIdx cf (Nat.pair a m) (F + 1) = y - m := by
          have hh := stopIdx_of_eval cf (Nat.pair a m) y q (F + 1) h
          rwa [hun2] at hh
        rw [EBexact2_succ, EBexact2Step_rfind, hun1, hun2, hstop]
        exact hqr

theorem eval_empty_le_EBexact2 (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ EBexact2 F c x :=
  eval_empty_le_EBexact2_aux F F le_rfl c x y q h

theorem tmCost_empty_le_EBexact2 (F : Nat) (c : OCode) (x q : Nat)
    (h : tmCost (fun _ => false) F c x = (F, q)) :
    q ≤ EBexact2 F c x := by
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he] at h
    omega
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact eval_empty_le_EBexact2 F c x y q he



/-! ## EBexact2 closed forms and tower instances (loop_collapse_12)

`out0Val_eq_match`: out0Val is the OEvalnQ value on
success and x on failure (via evalB_eq_OEvalnQ).
`stopIdx_le_sqrt_rfind`: stopIdx cf x F <= sqrt F
(rfind_out_le_sqrt on success, 0 on failure).
Per-constructor closed forms for EBexact2Step:
straight <= codeSize (loop_11), rfind' of straight
<= (sqrt(F+1)+1)*codeSize cf (sum of <=sqrt+1 terms each
<= size, via EBexactStep_straight_le with Bnd on
straight codes = codeSize since ranks vanish), prec
cf-copy factor (snd x + 1) <= sqrt x + 1
(EBexact2Step_prec_le). Tower instance: EBexact2Step
(prec query query) at pair t t is >= t+1 (cf copies),
and EBexact2 of comp (prec query query) (sqCode (k+1))
at fuel sqVal(k+1)+1 is >= sqVal k + 2 (bound-form
growth at tower inputs), while the actual evaluation
at a guard-failing tower input has tmCost (F,0)
(kernel instance at fuel 4): bound-form explosion at
failed trajectories, not saturation. -/

theorem out0Val_eq_match (c : OCode) (x F : Nat) :
    out0Val c x F = match OEvalnQ (fun _ => false) F c x with
      | some (y, _) => y
      | none => x := by
  unfold out0Val
  rw [evalB_eq_OEvalnQ (fun _ => false) (F + codeSize c + 1) F c x (by omega)]

theorem stopIdx_le_sqrt_rfind (cf : OCode) (x F : Nat) :
    stopIdx cf x F ≤ Nat.sqrt F := by
  obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
    ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
  cases hev : OEvalnQ (fun _ => false) F (.rfind' cf) (Nat.pair a m) with
  | none =>
    have h0 : stopIdx cf (Nat.pair a m) F = 0 := by simp [stopIdx, hev]
    rw [h0]
    exact Nat.zero_le _
  | some p =>
    obtain ⟨y, q⟩ := p
    have hy := rfind_out_le_sqrt (fun _ => false) F cf a m y q hev
    have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
    have h1 : stopIdx cf (Nat.pair a m) F = y - m := by
      simp [stopIdx, hev, hun2]
    rw [h1]
    omega

theorem rankR_straight_zero : ∀ (cf : OCode), straightB cf = true →
    rankR cf = 0 ∧ rankP cf = 0 := by
  intro cf
  induction cf with
  | zero => intro _; exact ⟨rfl, rfl⟩
  | succ => intro _; exact ⟨rfl, rfl⟩
  | left => intro _; exact ⟨rfl, rfl⟩
  | right => intro _; exact ⟨rfl, rfl⟩
  | query => intro _; exact ⟨rfl, rfl⟩
  | pair cf cg ihf ihg =>
    intro hst
    simp only [straightB, Bool.and_eq_true] at hst
    obtain ⟨h1, h2⟩ := ihf hst.1
    obtain ⟨h3, h4⟩ := ihg hst.2
    simp [rankR, rankP, h1, h2, h3, h4]
  | comp cf cg ihf ihg =>
    intro hst
    simp only [straightB, Bool.and_eq_true] at hst
    obtain ⟨h1, h2⟩ := ihf hst.1
    obtain ⟨h3, h4⟩ := ihg hst.2
    simp [rankR, rankP, h1, h2, h3, h4]
  | prec cf cg _ _ =>
    intro hst
    simp [straightB] at hst
  | rfind' cf _ =>
    intro hst
    simp [straightB] at hst

theorem Bnd_straight_eq (cf : OCode) (hst : straightB cf = true) (F : Nat) :
    Bnd cf F = codeSize cf := by
  obtain ⟨h1, h2⟩ := rankR_straight_zero cf hst
  simp [Bnd, h1, h2]

theorem EBexactStep_straight_le : ∀ (cf : OCode), straightB cf = true →
    ∀ (prev : OCode → Nat → Nat) (F z : Nat),
      EBexactStep prev F cf z ≤ codeSize cf := by
  intro cf
  induction cf with
  | zero =>
    intro _ prev F z
    exact le_of_eq (EBexactStep_leaf prev F z).1
  | succ =>
    intro _ prev F z
    exact le_of_eq (EBexactStep_leaf prev F z).2.1
  | left =>
    intro _ prev F z
    exact le_of_eq (EBexactStep_leaf prev F z).2.2.1
  | right =>
    intro _ prev F z
    exact le_of_eq (EBexactStep_leaf prev F z).2.2.2.1
  | query =>
    intro _ prev F z
    exact le_of_eq (EBexactStep_leaf prev F z).2.2.2.2
  | pair cf cg ihf ihg =>
    intro hst prev F z
    simp only [straightB, Bool.and_eq_true] at hst
    rw [EBexactStep_pair]
    have h1 := ihf hst.1 prev F z
    have h2 := ihg hst.2 prev F z
    have hsize : codeSize (.pair cf cg) = 1 + codeSize cf + codeSize cg := rfl
    omega
  | comp cf cg ihf ihg =>
    intro hst prev F z
    simp only [straightB, Bool.and_eq_true] at hst
    rw [EBexactStep_comp]
    have h1 := ihg hst.2 prev F z
    have hmin : min (EBSumOfC (EBexactStep prev F cf) (vBoundU (F + 1) cg z))
        (Bnd cf (F + 1)) ≤ codeSize cf :=
      le_trans (Nat.min_le_right _ _) (le_of_eq (Bnd_straight_eq cf hst.1 (F + 1)))
    have hsize : codeSize (.comp cf cg) = 1 + codeSize cf + codeSize cg := rfl
    omega
  | prec cf cg _ _ =>
    intro hst
    simp [straightB] at hst
  | rfind' cf _ =>
    intro hst
    simp [straightB] at hst

theorem EBexact2Step_rfind_straight_le (cf : OCode) (hst : straightB cf = true)
    (prev : OCode → Nat → Nat) (F x : Nat) :
    EBexact2Step prev F (.rfind' cf) x
      ≤ (Nat.sqrt (F + 1) + 1) * codeSize cf := by
  rw [EBexact2Step_rfind]
  refine le_trans (EBSumOfC_le (fun z _ =>
    EBexactStep_straight_le cf hst (EBexact F) F _)) ?_
  refine Nat.mul_le_mul_right _ ?_
  have hstop := stopIdx_le_sqrt_rfind cf x (F + 1)
  omega

/-- Prec cf-copy factor closed form: (snd x + 1) copies,
with snd x <= sqrt x (snd_unpair_le_sqrt_local). -/
theorem EBexact2Step_prec_le (prev : OCode → Nat → Nat) (F : Nat)
    (cf cg : OCode) (x : Nat) :
    EBexact2Step prev F (.prec cf cg) x
      ≤ (Nat.sqrt x + 1) * EBexact2Step prev F cf x.unpair.1
        + EBSumOfC (fun j => EBexact2Step prev F cg
            (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
            (x.unpair.2 - 1)
        + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)) := by
  rw [EBexact2Step_prec]
  refine Nat.add_le_add (Nat.add_le_add ?_ le_rfl) le_rfl
  refine Nat.mul_le_mul_right _ ?_
  have hsnd := snd_unpair_le_sqrt_local x
  omega

/-- Tower lower bound: EBexact2Step (prec query query)
at pair t t is at least t+1 (cf copies at fst). -/
theorem EBexact2Step_prec_query_ge (prev : OCode → Nat → Nat) (F t : Nat) :
    t + 1 ≤ EBexact2Step prev F (.prec .query .query) (Nat.pair t t) := by
  have hun1 : (Nat.pair t t).unpair.1 = t := by rw [Nat.unpair_pair]
  have hun2 : (Nat.pair t t).unpair.2 = t := by rw [Nat.unpair_pair]
  rw [EBexact2Step_prec, hun1, hun2, (EBexact2Step_leaf prev F t).2.2.2.2]
  omega

theorem EBexact2_comp_prec_tower_lower : ∀ k,
    sqVal k + 2 ≤ EBexact2 (sqVal (k + 1) + 1)
      (.comp (.prec .query .query) (sqCode (k + 1))) 0 := by
  intro k
  have hout : out0Val (sqCode (k + 1)) 0 (sqVal (k + 1) + 1)
      = Nat.pair (sqVal k + 1) (sqVal k + 1) := by
    have h1 : sqVal (k + 1)
        = out0Val (sqCode (k + 1)) 0 (sqVal (k + 1) + 1) :=
      out0Val_spec (sqCode (k + 1)) 0 (sqVal (k + 1) + 1) (sqVal (k + 1)) 0
        (sqCode_eval (k + 1) (sqVal (k + 1) + 1) (le_refl _))
    rw [sqVal_pair] at h1
    exact h1.symm
  calc sqVal k + 2
      ≤ EBexact2Step (EBexact2 (sqVal (k + 1))) (sqVal (k + 1))
          (.prec .query .query) (Nat.pair (sqVal k + 1) (sqVal k + 1)) :=
        EBexact2Step_prec_query_ge _ _ _
    _ = EBexact2Step (EBexact2 (sqVal (k + 1))) (sqVal (k + 1))
          (.prec .query .query) (out0Val (sqCode (k + 1)) 0 (sqVal (k + 1) + 1)) := by
        rw [hout]
    _ ≤ EBexact2Step (EBexact2 (sqVal (k + 1))) (sqVal (k + 1)) (sqCode (k + 1)) 0
          + EBexact2Step (EBexact2 (sqVal (k + 1))) (sqVal (k + 1))
              (.prec .query .query) (out0Val (sqCode (k + 1)) 0 (sqVal (k + 1) + 1)) :=
        Nat.le_add_left _ _
    _ = EBexact2 (sqVal (k + 1) + 1) (.comp (.prec .query .query) (sqCode (k + 1))) 0 := by
        rw [EBexact2_succ, EBexact2Step_comp]

/-- Actual evaluation at a guard-failing tower input:
prec at 8 with fuel 4 fails immediately, tmCost (4,0),
while EBexact2Step (prec query query) at 8 is >= 3. -/
theorem tmCost_prec_tower_guard_fail :
    tmCost (fun _ => false) 4
      (.comp (.prec .query .query) (.pair (.comp .succ .succ) (.comp .succ .succ))) 0
      = (4, 0) := by
  have hp22 : Nat.pair 2 2 = 8 := by rw [pair_eq_local]; norm_num
  have hcg : OEvalnQ (fun _ => false) 4
      (.pair (.comp .succ .succ) (.comp .succ .succ)) 0 = some (8, 0) := by
    simp [OEvalnQ, hp22]
  have hprec : OEvalnQ (fun _ => false) 4 (.prec .query .query) 8 = none :=
    OEvalnQ_none_of_gt (fun _ => false) 3 (.prec .query .query) 8 (by norm_num)
  have hcomp : OEvalnQ (fun _ => false) 4
      (.comp (.prec .query .query) (.pair (.comp .succ .succ) (.comp .succ .succ))) 0
      = none := by
    have hg0 : (0 : Nat) ≤ 3 := by norm_num
    simp [OEvalnQ, hg0, hcg, hprec]
  simp [tmCost, hcomp]

theorem EBexact2Step_prec_tower_ge (prev : OCode → Nat → Nat) (F : Nat) :
    3 ≤ EBexact2Step prev F (.prec .query .query) 8 := by
  have hp22 : Nat.pair 2 2 = 8 := by rw [pair_eq_local]; norm_num
  have h := EBexact2Step_prec_query_ge prev F 2
  rwa [hp22] at h



/-! ## Trajectory closed form ΨU (loop_collapse_13)

`ΨU c F` is the uniform-over-inputs<=F closed-form bound
for the trajectory bound EBT (next section): leaves are
query counts, pair/comp sum components, prec multiplies
by (F+sqrt F+1)*(sqrt F+2) (fuel-chain factor times
copy factor), rfind' multiplies by (sqrt F+1).
`ΨU_mono`: monotone in F. `ΨU_le_closed`:
ΨU c F <= codeSize c * (F+2)^(rankR+rankP) * (F+1)^rankP
* (sqrt F+2)^rankP. At F=K>=codeSize c this gives
Φtraj(K) <= K*(K+2)^(2K)*(K+1)^K*(sqrt K+2)^K, which
*exceeds* altQ d at K=3d+4 for all d>=1
(`altQ_lt_bound`, kernel): the uniform closed form
crosses altQ in bound-form (prec depth factor per
level), while EBT values on tested families stay
small (loop_10/11/12). -/

def ΨU : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, _ => 0
  | .left, _ => 0
  | .right, _ => 0
  | .query, _ => 1
  | .pair cf cg, F => ΨU cf F + ΨU cg F
  | .comp cf cg, F => ΨU cg F + ΨU cf F
  | .prec cf cg, F => (F + Nat.sqrt F + 1) * (Nat.sqrt F + 2)
      * (ΨU cf F + ΨU cg F)
  | .rfind' cf, F => (Nat.sqrt F + 1) * ΨU cf F

theorem ΨU_pair_eq (cf cg : OCode) (F : Nat) :
    ΨU (.pair cf cg) F = ΨU cf F + ΨU cg F := rfl

theorem ΨU_comp_eq (cf cg : OCode) (F : Nat) :
    ΨU (.comp cf cg) F = ΨU cg F + ΨU cf F := rfl

theorem ΨU_prec_eq (cf cg : OCode) (F : Nat) :
    ΨU (.prec cf cg) F = (F + Nat.sqrt F + 1) * (Nat.sqrt F + 2)
      * (ΨU cf F + ΨU cg F) := rfl

theorem ΨU_rfind_eq (cf : OCode) (F : Nat) :
    ΨU (.rfind' cf) F = (Nat.sqrt F + 1) * ΨU cf F := rfl

theorem ΨU_mono : ∀ (c : OCode) (F : Nat), ΨU c F ≤ ΨU c (F + 1) := by
  intro c
  induction c with
  | zero => intro F; exact le_rfl
  | succ => intro F; exact le_rfl
  | left => intro F; exact le_rfl
  | right => intro F; exact le_rfl
  | query => intro F; exact le_rfl
  | pair cf cg ihf ihg =>
    intro F
    rw [ΨU_pair_eq, ΨU_pair_eq]
    exact Nat.add_le_add (ihf F) (ihg F)
  | comp cf cg ihf ihg =>
    intro F
    rw [ΨU_comp_eq, ΨU_comp_eq]
    exact Nat.add_le_add (ihg F) (ihf F)
  | prec cf cg ihf ihg =>
    intro F
    rw [ΨU_prec_eq, ΨU_prec_eq]
    have hs : Nat.sqrt F ≤ Nat.sqrt (F + 1) := Nat.sqrt_le_sqrt (Nat.le_succ F)
    refine Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) ?_
    exact Nat.add_le_add (ihf F) (ihg F)
  | rfind' cf ihf =>
    intro F
    rw [ΨU_rfind_eq, ΨU_rfind_eq]
    refine Nat.mul_le_mul ?_ (ihf F)
    have hs : Nat.sqrt F ≤ Nat.sqrt (F + 1) := Nat.sqrt_le_sqrt (Nat.le_succ F)
    omega

theorem ranks_le_size : ∀ (c : OCode),
    rankR c ≤ codeSize c ∧ rankP c ≤ codeSize c := by
  intro c
  induction c with
  | zero => exact ⟨by simp [rankR, codeSize], by simp [rankP, codeSize]⟩
  | succ => exact ⟨by simp [rankR, codeSize], by simp [rankP, codeSize]⟩
  | left => exact ⟨by simp [rankR, codeSize], by simp [rankP, codeSize]⟩
  | right => exact ⟨by simp [rankR, codeSize], by simp [rankP, codeSize]⟩
  | query => exact ⟨by simp [rankR, codeSize], by simp [rankP, codeSize]⟩
  | pair cf cg ihf ihg =>
    obtain ⟨h1, h2⟩ := ihf
    obtain ⟨h3, h4⟩ := ihg
    constructor <;> simp [rankR, rankP, codeSize] <;> omega
  | comp cf cg ihf ihg =>
    obtain ⟨h1, h2⟩ := ihf
    obtain ⟨h3, h4⟩ := ihg
    constructor <;> simp [rankR, rankP, codeSize] <;> omega
  | prec cf cg ihf ihg =>
    obtain ⟨h1, h2⟩ := ihf
    obtain ⟨h3, h4⟩ := ihg
    constructor <;> simp [rankR, rankP, codeSize] <;> omega
  | rfind' cf ihf =>
    obtain ⟨h1, h2⟩ := ihf
    constructor <;> simp [rankR, rankP, codeSize] <;> omega

/-- Closed form: ΨU c F <= codeSize c * (F+2)^(rankR+rankP)
* (F+1)^rankP * (sqrt F+2)^rankP. -/
theorem ΨU_le_closed : ∀ (c : OCode) (F : Nat),
    ΨU c F ≤ codeSize c * (F + 2) ^ (rankR c + rankP c) * (F + 1) ^ (rankP c)
      * (Nat.sqrt F + 2) ^ (rankP c) := by
  intro c
  induction c with
  | zero =>
    intro F
    exact Nat.zero_le _
  | succ =>
    intro F
    exact Nat.zero_le _
  | left =>
    intro F
    exact Nat.zero_le _
  | right =>
    intro F
    exact Nat.zero_le _
  | query =>
    intro F
    simp [ΨU, rankR, rankP, codeSize]
  | pair cf cg ihf ihg =>
    intro F
    have hXf : ΨU cf F ≤ codeSize cf
        * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
          * (F + 1) ^ (max (rankP cf) (rankP cg))
          * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by
      refine le_trans (ihf F) ?_
      have e : codeSize cf * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))
          = codeSize cf * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by ring
      rw [e]
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hXg : ΨU cg F ≤ codeSize cg
        * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
          * (F + 1) ^ (max (rankP cf) (rankP cg))
          * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by
      refine le_trans (ihg F) ?_
      have e : codeSize cg * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))
          = codeSize cg * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by ring
      rw [e]
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    rw [ΨU_pair_eq]
    have hsize : codeSize (.pair cf cg) = 1 + codeSize cf + codeSize cg := rfl
    have hrank : rankR (.pair cf cg) + rankP (.pair cf cg)
        = max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg) := rfl
    have hrankP : rankP (.pair cf cg) = max (rankP cf) (rankP cg) := rfl
    rw [hsize, hrank, hrankP]
    calc ΨU cf F + ΨU cg F
        ≤ codeSize cf * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))
          + codeSize cg * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) :=
          Nat.add_le_add hXf hXg
      _ = (codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by ring
      _ ≤ (1 + codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1 + codeSize cf + codeSize cg)
          * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
          * (F + 1) ^ (max (rankP cf) (rankP cg))
          * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by ring
  | comp cf cg ihf ihg =>
    intro F
    have hXf : ΨU cf F ≤ codeSize cf
        * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
          * (F + 1) ^ (max (rankP cf) (rankP cg))
          * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by
      refine le_trans (ihf F) ?_
      have e : codeSize cf * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))
          = codeSize cf * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by ring
      rw [e]
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hXg : ΨU cg F ≤ codeSize cg
        * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
          * (F + 1) ^ (max (rankP cf) (rankP cg))
          * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by
      refine le_trans (ihg F) ?_
      have e : codeSize cg * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))
          = codeSize cg * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by ring
      rw [e]
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    rw [ΨU_comp_eq]
    have hsize : codeSize (.comp cf cg) = 1 + codeSize cf + codeSize cg := rfl
    have hrank : rankR (.comp cf cg) + rankP (.comp cf cg)
        = max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg) := rfl
    have hrankP : rankP (.comp cf cg) = max (rankP cf) (rankP cg) := rfl
    rw [hsize, hrank, hrankP]
    calc ΨU cg F + ΨU cf F
        ≤ codeSize cg * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))
          + codeSize cf * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) :=
          Nat.add_le_add hXg hXf
      _ = (codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by ring
      _ ≤ (1 + codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1 + codeSize cf + codeSize cg)
          * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
          * (F + 1) ^ (max (rankP cf) (rankP cg))
          * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by ring
  | prec cf cg ihf ihg =>
    intro F
    have hXf : ΨU cf F ≤ codeSize cf
        * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
        * (F + 1) ^ (max (rankP cf) (rankP cg))
        * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by
      refine le_trans (ihf F) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hXg : ΨU cg F ≤ codeSize cg
        * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
        * (F + 1) ^ (max (rankP cf) (rankP cg))
        * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by
      refine le_trans (ihg F) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    rw [ΨU_prec_eq]
    have hsize : codeSize (.prec cf cg) = 1 + codeSize cf + codeSize cg := rfl
    have hrank : rankR (.prec cf cg) + rankP (.prec cf cg)
        = max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg) + 1 := rfl
    have hrankP : rankP (.prec cf cg) = max (rankP cf) (rankP cg) + 1 := rfl
    rw [hsize, hrank, hrankP, pow_succ, pow_succ, pow_succ]
    have hsum : ΨU cf F + ΨU cg F
        ≤ (1 + codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by
      calc ΨU cf F + ΨU cg F
          ≤ codeSize cf * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
              * (F + 1) ^ (max (rankP cf) (rankP cg))
              * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))
            + codeSize cg * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
              * (F + 1) ^ (max (rankP cf) (rankP cg))
              * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) :=
            Nat.add_le_add hXf hXg
        _ = (codeSize cf + codeSize cg)
            * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
              * (F + 1) ^ (max (rankP cf) (rankP cg))
              * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by ring
        _ ≤ (1 + codeSize cf + codeSize cg)
            * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
              * (F + 1) ^ (max (rankP cf) (rankP cg))
              * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) :=
            Nat.mul_le_mul_right _ (by omega)
    have hcoeff : (F + Nat.sqrt F + 1) * (Nat.sqrt F + 2)
        ≤ (F + 2) * (F + 1) * (Nat.sqrt F + 2) := by
      refine Nat.mul_le_mul_right _ ?_
      have hsqrtF : Nat.sqrt F ≤ F := Nat.sqrt_le_self F
      nlinarith [Nat.zero_le (F * F)]
    calc (F + Nat.sqrt F + 1) * (Nat.sqrt F + 2) * (ΨU cf F + ΨU cg F)
        ≤ (F + 2) * (F + 1) * (Nat.sqrt F + 2)
          * ((1 + codeSize cf + codeSize cg)
            * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
              * (F + 1) ^ (max (rankP cf) (rankP cg))
              * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))) :=
          Nat.mul_le_mul hcoeff hsum
      _ = (1 + codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg)) * (F + 2))
          * ((F + 1) ^ (max (rankP cf) (rankP cg)) * (F + 1))
          * ((Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) * (Nat.sqrt F + 2)) := by ring
  | rfind' cf ihf =>
    intro F
    rw [ΨU_rfind_eq]
    have hsize : codeSize (.rfind' cf) = 1 + codeSize cf := rfl
    have hrank : rankR (.rfind' cf) + rankP (.rfind' cf)
        = (rankR cf + 1) + rankP cf := rfl
    have hrankP : rankP (.rfind' cf) = rankP cf := rfl
    rw [hsize, hrank, hrankP]
    have hexp : (rankR cf + 1) + rankP cf = (rankR cf + rankP cf) + 1 := by omega
    rw [hexp, pow_succ]
    calc (Nat.sqrt F + 1) * ΨU cf F
        ≤ (F + 2) * (codeSize cf * (F + 2) ^ (rankR cf + rankP cf)
            * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf)) := by
          refine Nat.mul_le_mul ?_ (ihf F)
          have hsqrtF : Nat.sqrt F ≤ F := Nat.sqrt_le_self F
          omega
      _ ≤ (1 + codeSize cf) * ((F + 2) ^ (rankR cf + rankP cf) * (F + 2))
          * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf) := by
          have hcoeff : (F + 2) * (codeSize cf) ≤ (1 + codeSize cf) * (F + 2) := by
            calc (F + 2) * (codeSize cf) ≤ (F + 2) * (1 + codeSize cf) :=
                  Nat.mul_le_mul_left _ (by omega)
              _ = (1 + codeSize cf) * (F + 2) := Nat.mul_comm _ _
          calc (F + 2) * (codeSize cf * (F + 2) ^ (rankR cf + rankP cf)
                * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf))
              = ((F + 2) * codeSize cf) * ((F + 2) ^ (rankR cf + rankP cf)
                * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf)) := by ring
            _ ≤ ((1 + codeSize cf) * (F + 2)) * ((F + 2) ^ (rankR cf + rankP cf)
                * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf)) :=
                Nat.mul_le_mul_right _ hcoeff
            _ = (1 + codeSize cf) * ((F + 2) ^ (rankR cf + rankP cf) * (F + 2))
                * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf) := by ring


theorem ΨU_K_bound (c : OCode) (F : Nat) (hc : codeSize c ≤ F) :
    ΨU c F ≤ F * (F + 2) ^ (2 * F) * (F + 1) ^ F * (Nat.sqrt F + 2) ^ F := by
  obtain ⟨hR, hP⟩ := ranks_le_size c
  refine le_trans (ΨU_le_closed c F) ?_
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc ?_) ?_) ?_
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)

/-- The uniform closed form at product fuel K=3d+4 exceeds
altQ d for all d>=1 (bound-form crossing): altQ d <
3^(3d+1) <= 5^(2K) <= K*(K+2)^(2K)*(K+1)^K*(sqrt K+2)^K. -/
theorem altQ_lt_ΨUbound : ∀ d, 1 ≤ d →
    altQ d < (3 * d + 4) * ((3 * d + 4) + 2) ^ (2 * (3 * d + 4))
      * ((3 * d + 4) + 1) ^ (3 * d + 4)
      * (Nat.sqrt (3 * d + 4) + 2) ^ (3 * d + 4) := by
  intro d hd
  have h27 : 27 * 3 ^ d ≤ 3 ^ (3 * d + 1) := by
    have hexp : 3 * d + 1 = d + (2 * d + 1) := by ring
    have hpow : (3 : Nat) ^ 3 ≤ 3 ^ (2 * d + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 27 * 3 ^ d = 3 ^ 3 * 3 ^ d := by norm_num
      _ ≤ 3 ^ (2 * d + 1) * 3 ^ d := Nat.mul_le_mul_right _ hpow
      _ = 3 ^ (3 * d + 1) := by
          rw [← pow_add]
          congr 1
          ring
  have halt : altQ d < 3 ^ (3 * d + 1) := by
    have h2 := altQ_eq d
    omega
  have hK : 5 ^ (2 * (3 * d + 4)) ≤ (3 * d + 4) * ((3 * d + 4) + 2) ^ (2 * (3 * d + 4))
      * ((3 * d + 4) + 1) ^ (3 * d + 4)
      * (Nat.sqrt (3 * d + 4) + 2) ^ (3 * d + 4) := by
    have h1 : (1 : Nat) ≤ 3 * d + 4 := by omega
    have h2 : (5 : Nat) ^ (2 * (3 * d + 4)) ≤ ((3 * d + 4) + 2) ^ (2 * (3 * d + 4)) :=
      Nat.pow_le_pow_left (by omega) _
    have h3 : (1 : Nat) ≤ ((3 * d + 4) + 1) ^ (3 * d + 4) :=
      Nat.one_le_pow _ _ (by omega)
    have h4 : (1 : Nat) ≤ (Nat.sqrt (3 * d + 4) + 2) ^ (3 * d + 4) :=
      Nat.one_le_pow _ _ (by omega)
    calc (5 : Nat) ^ (2 * (3 * d + 4))
        = 1 * 5 ^ (2 * (3 * d + 4)) * 1 * 1 := by ring
      _ ≤ (3 * d + 4) * ((3 * d + 4) + 2) ^ (2 * (3 * d + 4))
          * ((3 * d + 4) + 1) ^ (3 * d + 4)
          * (Nat.sqrt (3 * d + 4) + 2) ^ (3 * d + 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hle : 3 ^ (3 * d + 1) ≤ 5 ^ (2 * (3 * d + 4)) :=
    le_trans (Nat.pow_le_pow_left (by norm_num) _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact lt_of_lt_of_le halt (le_trans hle hK)



/-! ## EBT: trajectory bound with guard-only terms (loop_collapse_13)

`EBTStep prev F` mirrors EBexact2Step but every
trajectory-dependent term is replaced by a guard
quantity: comp cf term is ΨU cf (F+1) (no out0Val
input), prec cg sequence term is (snd x)*ΨU cg (F+1)
(no out0Val sequence), rfind' term is
(sqrt(F+1)+1)*ΨU cf (F+1) (no stopIdx). Hence EBT is
fuel-monotone (`EBT_mono_step`, via joint
prev/fuel monotonicity of EBTStep — no out0Val jump
exists here), unlike EBexact2. `EBT_le_ΨU`: for inputs
x<=F, EBT F c x <= ΨU c F (no success hypothesis
needed; prec snd=0 prev-chain bounded by an inline
fuel induction `key`). -/

theorem ΨU_mono_le {F F' : Nat} (h : F ≤ F') (c : OCode) :
    ΨU c F ≤ ΨU c F' := by
  induction F', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (ΨU_mono c m)

def EBTStep (prev : OCode → Nat → Nat) (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, _ => 0
  | .left, _ => 0
  | .right, _ => 0
  | .query, _ => 1
  | .pair cf cg, x => EBTStep prev F cf x + EBTStep prev F cg x
  | .comp cf cg, x => EBTStep prev F cg x + ΨU cf (F + 1)
  | .prec cf cg, x => (x.unpair.2 + 1) * EBTStep prev F cf x.unpair.1
      + x.unpair.2 * ΨU cg (F + 1)
      + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))
  | .rfind' cf, _ => (Nat.sqrt (F + 1) + 1) * ΨU cf (F + 1)

def EBT : Nat → OCode → Nat → Nat
  | 0 => fun _ _ => 0
  | F + 1 => EBTStep (EBT F) F

theorem EBT_succ (F : Nat) (c : OCode) (x : Nat) :
    EBT (F + 1) c x = EBTStep (EBT F) F c x := rfl

theorem EBTStep_pair (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBTStep prev F (.pair cf cg) x
      = EBTStep prev F cf x + EBTStep prev F cg x := rfl

theorem EBTStep_comp (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBTStep prev F (.comp cf cg) x = EBTStep prev F cg x + ΨU cf (F + 1) := rfl

theorem EBTStep_prec (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBTStep prev F (.prec cf cg) x
      = (x.unpair.2 + 1) * EBTStep prev F cf x.unpair.1
        + x.unpair.2 * ΨU cg (F + 1)
        + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)) := rfl

theorem EBTStep_rfind (prev : OCode → Nat → Nat) (F : Nat) (cf : OCode) (x : Nat) :
    EBTStep prev F (.rfind' cf) x
      = (Nat.sqrt (F + 1) + 1) * ΨU cf (F + 1) := rfl

theorem EBTStep_leaf (prev : OCode → Nat → Nat) (F : Nat) (x : Nat) :
    EBTStep prev F .zero x = 0 ∧ EBTStep prev F .succ x = 0 ∧
    EBTStep prev F .left x = 0 ∧ EBTStep prev F .right x = 0 ∧
    EBTStep prev F .query x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem EBTStep_mono {f g : OCode → Nat → Nat} {F F' : Nat}
    (hfg : ∀ c x, f c x ≤ g c x) (hFF : F ≤ F') :
    ∀ (c : OCode) (x : Nat), EBTStep f F c x ≤ EBTStep g F' c x := by
  intro c
  induction c with
  | zero => intro x; exact le_rfl
  | succ => intro x; exact le_rfl
  | left => intro x; exact le_rfl
  | right => intro x; exact le_rfl
  | query => intro x; exact le_rfl
  | pair cf cg ihf ihg =>
    intro x
    rw [EBTStep_pair, EBTStep_pair]
    exact Nat.add_le_add (ihf x) (ihg x)
  | comp cf cg ihf ihg =>
    intro x
    rw [EBTStep_comp, EBTStep_comp]
    exact Nat.add_le_add (ihg x) (ΨU_mono_le (by omega) cf)
  | prec cf cg ihf ihg =>
    intro x
    rw [EBTStep_prec, EBTStep_prec]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · exact Nat.mul_le_mul_left _ (ihf x.unpair.1)
    · exact Nat.mul_le_mul_left _ (ΨU_mono_le (by omega) cg)
    · exact hfg (.prec cf cg) _
  | rfind' cf ihf =>
    intro x
    rw [EBTStep_rfind, EBTStep_rfind]
    refine Nat.mul_le_mul ?_ (ΨU_mono_le (by omega) cf)
    have hs : Nat.sqrt (F + 1) ≤ Nat.sqrt (F' + 1) :=
      Nat.sqrt_le_sqrt (by omega)
    omega

theorem EBT_mono_step : ∀ (F : Nat) (c : OCode) (x : Nat),
    EBT F c x ≤ EBT (F + 1) c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c x
    rw [EBT_succ (F + 1), EBT_succ F]
    exact EBTStep_mono ihF (Nat.le_succ F) c x

theorem EBT_mono_le {F G : Nat} (h : F ≤ G) (c : OCode) (x : Nat) :
    EBT F c x ≤ EBT G c x := by
  induction G, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (EBT_mono_step m c x)

/-- EBT at inputs <= F is bounded by the uniform ΨU,
for every code (no success hypothesis: prec prev term
at snd=0 handled by the inline fuel induction `key`,
snd>=1 prev input < x <= F by pair monotonicity +
snd-injectivity). -/
theorem EBT_le_ΨU : ∀ (F : Nat) (c : OCode) (x : Nat), x ≤ F →
    EBT F c x ≤ ΨU c F := by
  intro F
  induction F with
  | zero =>
    intro c x _
    exact Nat.zero_le _
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x _
      rw [EBT_succ, (EBTStep_leaf (EBT F) F x).1]
      exact Nat.zero_le _
    | succ =>
      intro x _
      rw [EBT_succ, (EBTStep_leaf (EBT F) F x).2.1]
      exact Nat.zero_le _
    | left =>
      intro x _
      rw [EBT_succ, (EBTStep_leaf (EBT F) F x).2.2.1]
      exact Nat.zero_le _
    | right =>
      intro x _
      rw [EBT_succ, (EBTStep_leaf (EBT F) F x).2.2.2.1]
      exact Nat.zero_le _
    | query =>
      intro x _
      rw [EBT_succ, (EBTStep_leaf (EBT F) F x).2.2.2.2]
      exact le_rfl
    | pair cf cg ihf ihg =>
      intro x hx
      rw [EBT_succ, EBTStep_pair]
      exact Nat.add_le_add (ihf x hx) (ihg x hx)
    | comp cf cg ihf ihg =>
      intro x hx
      rw [EBT_succ, EBTStep_comp]
      exact Nat.add_le_add (ihg x hx) le_rfl
    | prec cf cg ihf ihg =>
      intro x hx
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      have ha_le : a ≤ Nat.pair a m := by
        rw [pair_eq_local]
        split_ifs with hh <;> omega
      have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
      have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
      cases m with
      | zero =>
        have key : ∀ t, t ≤ F + 1 →
            EBT t (.prec cf cg) (Nat.pair a 0) ≤ t * ΨU cf (F + 1) := by
          intro t
          induction t with
          | zero =>
            intro _
            exact Nat.zero_le _
          | succ t iht =>
            intro ht
            have hcf1 : EBTStep (EBT t) t cf a ≤ ΨU cf (F + 1) :=
              le_trans (EBT_mono_le (F := t + 1) (G := F + 1) (by omega) cf a)
                (ihf a (by omega))
            have hun1' : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
            have hun2' : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
            rw [EBT_succ, EBTStep_prec, hun1', hun2', Nat.zero_sub]
            have e : (t + 1) * ΨU cf (F + 1)
                = ΨU cf (F + 1) + t * ΨU cf (F + 1) := by ring
            rw [e]
            have hprev := iht (by omega)
            omega
        rw [EBT_succ, EBTStep_prec, hun1, hun2, Nat.zero_sub]
        have hcf1 : EBTStep (EBT F) F cf a ≤ ΨU cf (F + 1) :=
          le_trans (EBT_mono_le (F := F + 1) (G := F + 1) (le_refl _) cf a) (ihf a (by omega))
        have hprev := key F (by omega)
        have hle : (F + 1) * ΨU cf (F + 1) ≤ ΨU (.prec cf cg) (F + 1) := by
          rw [ΨU_prec_eq]
          refine Nat.mul_le_mul ?_ (Nat.le_add_right _ _)
          calc (F + 1) ≤ (F + 1) * (Nat.sqrt (F + 1) + 2) :=
                Nat.le_mul_of_pos_right _ (by omega)
            _ ≤ ((F + 1) + Nat.sqrt (F + 1) + 1) * (Nat.sqrt (F + 1) + 2) :=
                Nat.mul_le_mul_right _ (by omega)
        have heq : (F + 1) * ΨU cf (F + 1)
            = ΨU cf (F + 1) + F * ΨU cf (F + 1) := by ring
        rw [heq] at hle
        omega
      | succ m =>
        rw [EBT_succ, EBTStep_prec, hun1, hun2]
        have hsub1 : m + 1 - 1 = m := by omega
        rw [hsub1]
        have hpairmF : Nat.pair a m ≤ F := by
          have hlt : Nat.pair a m < Nat.pair a (m + 1) := by
            refine lt_of_le_of_ne (pair_mono_local (le_refl a) (Nat.le_succ m)) ?_
            intro heq
            have h2 := congrArg (fun z => z.unpair.2) heq
            rw [Nat.unpair_pair, Nat.unpair_pair] at h2
            omega
          omega
        have hsnd : m + 1 ≤ Nat.sqrt (F + 1) := by
          have h1 := snd_unpair_le_sqrt_local (Nat.pair a (m + 1))
          rw [hun2] at h1
          exact le_trans h1 (Nat.sqrt_le_sqrt hx)
        have hcf1 : EBTStep (EBT F) F cf a ≤ ΨU cf (F + 1) :=
          le_trans (EBT_mono_le (F := F + 1) (G := F + 1) (le_refl _) cf a) (ihf a (by omega))
        have hcfterm : (m + 1 + 1) * EBTStep (EBT F) F cf a
            ≤ (Nat.sqrt (F + 1) + 2) * ΨU cf (F + 1) :=
          Nat.mul_le_mul (by omega) hcf1
        have hseqterm : (m + 1) * ΨU cg (F + 1)
            ≤ Nat.sqrt (F + 1) * ΨU cg (F + 1) :=
          Nat.mul_le_mul_right _ hsnd
        have hΨmono : ΨU (.prec cf cg) F
            ≤ (F + Nat.sqrt (F + 1) + 1) * (Nat.sqrt (F + 1) + 2)
              * (ΨU cf (F + 1) + ΨU cg (F + 1)) := by
          rw [ΨU_prec_eq]
          refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_
          · have hs : Nat.sqrt F ≤ Nat.sqrt (F + 1) :=
              Nat.sqrt_le_sqrt (Nat.le_succ F)
            omega
          · have hs : Nat.sqrt F ≤ Nat.sqrt (F + 1) :=
              Nat.sqrt_le_sqrt (Nat.le_succ F)
            omega
          · exact Nat.add_le_add (ΨU_mono_le (by omega) cf)
              (ΨU_mono_le (by omega) cg)
        have hprevterm : EBT F (.prec cf cg) (Nat.pair a m)
            ≤ (F + Nat.sqrt (F + 1) + 1) * (Nat.sqrt (F + 1) + 2)
              * (ΨU cf (F + 1) + ΨU cg (F + 1)) :=
          le_trans (ihF (.prec cf cg) (Nat.pair a m) hpairmF) hΨmono
        calc (m + 1 + 1) * EBTStep (EBT F) F cf a
              + (m + 1) * ΨU cg (F + 1)
              + EBT F (.prec cf cg) (Nat.pair a m)
            ≤ (Nat.sqrt (F + 1) + 2) * ΨU cf (F + 1)
              + Nat.sqrt (F + 1) * ΨU cg (F + 1)
              + (F + Nat.sqrt (F + 1) + 1) * (Nat.sqrt (F + 1) + 2)
                * (ΨU cf (F + 1) + ΨU cg (F + 1)) :=
              Nat.add_le_add (Nat.add_le_add hcfterm hseqterm) hprevterm
          _ ≤ (F + Nat.sqrt (F + 1) + 2) * (Nat.sqrt (F + 1) + 2)
              * (ΨU cf (F + 1) + ΨU cg (F + 1)) := by
              nlinarith [Nat.zero_le (ΨU cg (F + 1)), Nat.zero_le (ΨU cf (F + 1)),
                Nat.zero_le (Nat.sqrt (F + 1))]
          _ = ΨU (.prec cf cg) (F + 1) := by rw [ΨU_prec_eq]; ring
    | rfind' cf ihf =>
      intro x _
      rw [EBT_succ, EBTStep_rfind, ΨU_rfind_eq]



/-! ## EBT soundness (loop_collapse_13)

`rfind_step_inputs_lt`: successful rfind' evaluations
visit only inputs pair a j < F (each step's predicate
eval guard). `eval_empty_le_EBT`: successful empty
evaluations at fuel G<=F satisfy q <= EBT G c x, by
fuel induction with code induction at top fuel; comp
cf term via EBT_le_ΨU at the actual output (guard
yg<=F), prec cg term via EBT_le_ΨU (guard input<=F),
rfind' via the shifted EBT sum auxiliary (stage
conversion by general EBT_mono_le, no restricted
monotonicity needed). `tmCost_empty_le_EBT`: the
same bound for (tmCost empty F c x).2 on all inputs
(failure case tmCost.2 = 0). -/

theorem rfind_step_inputs_lt : ∀ (F : Nat) (cf : OCode) (a m res qr : Nat),
    OEvalnQ (fun _ => false) F (.rfind' cf) (Nat.pair a m) = some (res, qr) →
    ∀ j, m ≤ j → j ≤ res → Nat.pair a j < F := by
  intro F
  induction F with
  | zero =>
    intro cf a m res qr h
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro cf a m res qr h j hj1 hj2
    by_cases hx : Nat.pair a m ≤ F
    · cases hf : OEvalnQ (fun _ => false) (F + 1) cf (Nat.pair a m) with
      | none => simp [OEvalnQ, hx, hf] at h
      | some pf =>
        obtain ⟨yv, qx⟩ := pf
        by_cases hy : yv = 0
        · simp [OEvalnQ, hx, hf, hy] at h
          obtain ⟨rfl, -⟩ := h
          have hjm : j = m := by omega
          subst hjm
          exact lt_of_le_of_lt hx (Nat.lt_succ_self F)
        · cases hrec : OEvalnQ (fun _ => false) F (.rfind' cf) (Nat.pair a (m + 1)) with
          | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
          | some pr =>
            obtain ⟨res2, qr2⟩ := pr
            simp [OEvalnQ, hx, hf, hy, hrec] at h
            obtain ⟨rfl, rfl⟩ := h
            by_cases hjm : j = m
            · subst hjm
              exact lt_of_le_of_lt hx (Nat.lt_succ_self F)
            · have hlt := ihF cf a (m + 1) res2 qr2 hrec j (by omega) hj2
              omega
    · simp [OEvalnQ, hx] at h

theorem eval_empty_le_EBT_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ EBT G c x := by
  intro F
  induction F with
  | zero =>
    intro G hG c x y q h
    have hG0 : G = 0 := by omega
    subst hG0
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro G hG c
    by_cases hGF : G ≤ F
    · exact ihF G hGF c
    · have hGeq : G = F + 1 := by omega
      subst hGeq
      induction c with
      | zero =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBT_succ, (EBTStep_leaf (EBT F) F x).1]
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBT_succ, (EBTStep_leaf (EBT F) F x).2.1]
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBT_succ, (EBTStep_leaf (EBT F) F x).2.2.1]
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBT_succ, (EBTStep_leaf (EBT F) F x).2.2.2.1]
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [EBT_succ, (EBTStep_leaf (EBT F) F x).2.2.2.2]
      | pair cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
            | none => simp [OEvalnQ, hx, hf, hg] at h
            | some pg =>
              obtain ⟨yf, qf⟩ := pf
              obtain ⟨yg, qg⟩ := pg
              simp [OEvalnQ, hx, hf, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EBT_succ, EBTStep_pair]
              exact Nat.add_le_add (ihf x yf qf hf) (ihg x yg qg hg)
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hg] at h
          | some pg =>
            obtain ⟨yg, qg⟩ := pg
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
            | none => simp [OEvalnQ, hx, hg, hf] at h
            | some pf =>
              obtain ⟨yf, qf⟩ := pf
              simp [OEvalnQ, hx, hg, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EBT_succ, EBTStep_comp]
              refine Nat.add_le_add (ihg x yg qg hg) ?_
              exact le_trans (ihf yg yf qf hf)
                (EBT_le_ΨU (F + 1) cf yg
                  (le_trans (eval_succ_guard_local hf) (Nat.le_succ F)))
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        by_cases hx : Nat.pair a m ≤ F
        · cases m with
          | zero =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              simp [OEvalnQ, hx, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqb : qb ≤ EBTStep (EBT F) F cf a := ihf a yf qb hf
              have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
              rw [EBT_succ, EBTStep_prec, hun1, hun2, Nat.zero_sub]
              omega
          | succ m =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg)
                  (Nat.pair a m) with
              | none => simp [OEvalnQ, hx, hf, hrec] at h
              | some pr =>
                obtain ⟨i, qi⟩ := pr
                cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                    (Nat.pair a (Nat.pair m i)) with
                | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
                | some pg =>
                  obtain ⟨z, qz⟩ := pg
                  simp [OEvalnQ, hx, hf, hrec, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hqb : qb ≤ EBTStep (EBT F) F cf a := ihf a yf qb hf
                  have hqi : qi ≤ EBT F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hqz : qz ≤ ΨU cg (F + 1) :=
                    le_trans (ihg _ z qz hg)
                      (EBT_le_ΨU (F + 1) cg _
                        (le_trans (eval_succ_guard_local hg) (Nat.le_succ F)))
                  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
                    rw [Nat.unpair_pair]
                  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
                    rw [Nat.unpair_pair]
                  rw [EBT_succ, EBTStep_prec, hun1, hun2]
                  have hsub1 : m + 1 - 1 = m := by omega
                  rw [hsub1]
                  have hm1 : EBTStep (EBT F) F cf a
                      ≤ (m + 1 + 1) * EBTStep (EBT F) F cf a :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  have hm2 : ΨU cg (F + 1) ≤ (m + 1) * ΨU cg (F + 1) :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  omega
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        have aux : ∀ (G : Nat), G ≤ F + 1 → ∀ (a m res qr : Nat),
            OEvalnQ (fun _ => false) G (.rfind' cf) (Nat.pair a m)
              = some (res, qr) →
            m ≤ res
              ∧ qr ≤ EBSumOfC (fun k => EBT (F + 1) cf (Nat.pair a (m + k)))
                  (res - m) := by
          intro G
          induction G with
          | zero =>
            intro _ a m res qr h
            simp [OEvalnQ] at h
          | succ G ihG =>
            intro hG a m res qr h
            have hcfb : ∀ (z yv qv : Nat),
                OEvalnQ (fun _ => false) (G + 1) cf z = some (yv, qv) →
                qv ≤ EBT (F + 1) cf z := by
              intro z yv qv hz
              by_cases hle : G + 1 ≤ F
              · exact le_trans (ihF (G + 1) hle cf z yv qv hz)
                  (EBT_mono_le (F := G + 1) (G := F + 1) (by omega) cf z)
              · have hGF : G = F := by omega
                subst hGF
                exact ihf z yv qv hz
            by_cases hx2 : Nat.pair a m ≤ G
            · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
              | none => simp [OEvalnQ, hx2, hf] at h
              | some pf =>
                obtain ⟨yv, qx⟩ := pf
                have hqx := hcfb _ _ _ hf
                by_cases hy : yv = 0
                · simp [OEvalnQ, hx2, hf, hy] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨le_rfl, ?_⟩
                  have h0 : EBT (F + 1) cf (Nat.pair a (m + 0))
                      ≤ EBSumOfC (fun k => EBT (F + 1) cf (Nat.pair a (m + k)))
                          (m - m) :=
                    le_EBSumOfC (g := fun k => EBT (F + 1) cf (Nat.pair a (m + k)))
                      (Nat.zero_le _)
                  rw [Nat.add_zero] at h0
                  exact le_trans hqx h0
                · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
                      (Nat.pair a (m + 1)) with
                  | none => simp [OEvalnQ, hx2, hf, hy, hrec] at h
                  | some pr =>
                    obtain ⟨res2, qr2⟩ := pr
                    simp [OEvalnQ, hx2, hf, hy, hrec] at h
                    obtain ⟨h1, h2⟩ := h
                    subst h1
                    rw [← h2]
                    obtain ⟨hmle, hqr⟩ :=
                      ihG (by omega) a (m + 1) res2 qr2 hrec
                    refine ⟨by omega, ?_⟩
                    have hsplit : EBSumOfC
                          (fun k => EBT (F + 1) cf (Nat.pair a (m + k)))
                          (res2 - m)
                        = EBT (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) := by
                      have hB : res2 - m = (res2 - (m + 1)) + 1 := by omega
                      have hs := EBSumOfC_succ_split
                        (fun k => EBT (F + 1) cf (Nat.pair a (m + k)))
                        (res2 - (m + 1))
                      rw [hB, hs]
                      show EBT (F + 1) cf (Nat.pair a (m + 0))
                          + EBSumOfC (fun k => EBT (F + 1) cf
                              (Nat.pair a (m + (k + 1)))) (res2 - (m + 1))
                        = EBT (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1))
                      have hcong : EBSumOfC
                            (fun k => EBT (F + 1) cf (Nat.pair a (m + (k + 1))))
                            (res2 - (m + 1))
                          = EBSumOfC (fun k => EBT (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        EBSumOfC_congr (fun k _ => by
                          have hidx : m + (k + 1) = m + 1 + k := by ring
                          rw [hidx])
                      rw [hcong, show m + 0 = m from Nat.add_zero m]
                    calc qx + qr2
                        ≤ EBT (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        Nat.add_le_add hqx hqr
                      _ = EBSumOfC (fun k => EBT (F + 1) cf (Nat.pair a (m + k)))
                            (res2 - m) := hsplit.symm
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
        rw [EBT_succ, EBTStep_rfind]
        refine le_trans hqr ?_
        refine le_trans (EBSumOfC_le (fun k hk =>
          EBT_le_ΨU (F + 1) cf (Nat.pair a (m + k))
            (le_of_lt (rfind_step_inputs_lt (F + 1) cf a m y q h (m + k)
              (by omega) (by omega))))) ?_
        refine Nat.mul_le_mul_right _ ?_
        have hres := rfind_out_le_sqrt (fun _ => false) (F + 1) cf a m y q h
        omega

theorem eval_empty_le_EBT (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ EBT F c x :=
  eval_empty_le_EBT_aux F F le_rfl c x y q h

/-- Trajectory bound for tmCost on all inputs: failure
case charges 0 by definition of tmCost. -/
theorem tmCost_empty_le_EBT (F : Nat) (c : OCode) (x : Nat) :
    (tmCost (fun _ => false) F c x).2 ≤ EBT F c x := by
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he]
  | some p =>
    obtain ⟨y, q⟩ := p
    have h1 := eval_empty_le_EBT F c x y q he
    simp [tmCost, he]
    exact h1



/-! ## precChain: EBT bound-form growth at snd=0 vs actual 1
(loop_collapse_13)

`precChain (d+1) = prec (precChain d) query`. At input
pair 0 0, actual empty evals stop at the cf base (m=0:
no rounds), giving exactly 1 query at every depth
(`precChain_eval_pair0`, `tmCost_precChain_pair0`).
EBT charges the prev term EBT (F-1) prec (pair 0 0) at
snd=0 although no recursion occurs there, giving
EBT F (precChain d) (pair 0 0) >= F for d>=1
(`EBT_precChain_ge`, kernel): bound-form growth at
snd=0 inputs, quantified against actual 1. The fix
(gating the prev term by snd>=1) is named in
loop_collapse_13; not applied here so the comparison
to loop_11/12 forms stays literal. -/

def precChain : Nat → OCode
  | 0 => .query
  | d + 1 => .prec (precChain d) .query

theorem precChain_eval_pair0 : ∀ (d F : Nat), 1 ≤ F →
    OEvalnQ (fun _ => false) F (precChain d) 0 = some (0, 1) := by
  intro d
  induction d with
  | zero =>
    intro F hF
    cases F with
    | zero => omega
    | succ F =>
      have hg : (0 : Nat) ≤ F := Nat.zero_le F
      simp [precChain, OEvalnQ, hg]
  | succ d ih =>
    intro F hF
    cases F with
    | zero => omega
    | succ F =>
      have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
      have hIH : OEvalnQ (fun _ => false) (F + 1) (precChain d) (Nat.pair 0 0)
          = some (0, 1) := by
        rw [hpair00]
        exact ih (F + 1) (by omega)
      have hun0 : (0 : Nat).unpair = (0, 0) := by
        rw [← hpair00]
        exact Nat.unpair_pair 0 0
      have hg0 : (0 : Nat) ≤ F := Nat.zero_le F
      have hg00 : Nat.pair 0 0 ≤ F := by rw [hpair00]; exact Nat.zero_le F
      show OEvalnQ (fun _ => false) (F + 1) (.prec (precChain d) .query) 0
        = some (0, 1)
      simp [OEvalnQ, hg0, hun0, hg00, hIH, hpair00]
      exact ih (F + 1) (by omega)

theorem tmCost_precChain_pair0 (d F : Nat) (hF : 1 ≤ F) :
    tmCost (fun _ => false) F (precChain d) 0 = (F, 1) := by
  have h := precChain_eval_pair0 d F hF
  simp [tmCost, h]

theorem EBT_precChain_ge : ∀ (F d : Nat), 1 ≤ d →
    F ≤ EBT F (precChain d) (Nat.pair 0 0) := by
  intro F
  induction F with
  | zero =>
    intro d _
    exact Nat.zero_le _
  | succ F ihF =>
    intro d hd
    induction d with
    | zero => omega
    | succ d ihd =>
      have hun1 : (Nat.pair 0 0).unpair.1 = 0 := by rw [Nat.unpair_pair]
      have hun2 : (Nat.pair 0 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
      show F + 1 ≤ EBT (F + 1) (.prec (precChain d) .query) (Nat.pair 0 0)
      rw [EBT_succ, EBTStep_prec, hun1, hun2, Nat.zero_sub]
      by_cases hd0 : d = 0
      · subst hd0
        have hleaf : EBTStep (EBT F) F (precChain 0) 0 = 1 :=
          (EBTStep_leaf (EBT F) F 0).2.2.2.2
        have hprev : F ≤ EBT F (.prec (precChain 0) .query) (Nat.pair 0 0) :=
          ihF 1 (by norm_num)
        omega
      · have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
        have hcf0 : F + 1 ≤ EBT (F + 1) (precChain d) (Nat.pair 0 0) :=
          ihd (by omega)
        rw [hpair00] at hcf0
        have hcf : F + 1 ≤ EBTStep (EBT F) F (precChain d) 0 := hcf0
        omega



/- Closed form for ΨUeff with effective ranks: at inputs
x <= F, ΨUeff c F x <= codeSize c * (F+2)^(effR+effP+1)
* (F+1)^(effP+1) * (sqrt F+2)^effP. Prec gating: snd=0
branch is ΨUeff cf at fst (effP prec = max(effP cf fst,
rankP cg) with gate 0); snd>=1 branch charges
(snd+F+1)*(sqrt F+2) factor absorbed into the
(F+2)*(F+1) exponents via gate effP >= effP cf fst + 1. -/
/-! ## Effective ranks and ΨUeff (loop_collapse_14)

`ΨU2 c F` is ΨU (loop_13) with prec coefficient
(F+sqrt F+2) instead of (F+sqrt F+1): the uniform cap
used in EBT2's comp term (ΨUeff <= ΨU2 at inputs <=F,
while ΨUeff <= ΨU fails by one in the prec coefficient
at snd = sqrt F). `effR c x` / `effP c x` are
trajectory-effective ranks at input x: prec contributes
its prec-rank only when snd x >= 1 (actual rounds);
prec cf effort is at fst x, cg effort at the guard
bound input pair (fst x) (pair (snd x) (x+F)) (rounds
i_j <= sqrt F <= x+F on successful trajectories,
prec_rec_le_sqrt); comp cf effort is the uniform
rankR/rankP of cf (its input is out0Val cg x, guarded
only by <=F on success, so eff ranks of cf are taken
uniformly); rfind' effort is rankR cf + 1 / rankP cf
(search iterates up to stopIdx <= sqrt F, charged
uniformly in ΨUeff's rfind' clause via ΨU). `ΨUeff c F x`
mirrors ΨU with prec gated at snd x = 0 (value =
ΨUeff cf F (fst x), matching prec-at-snd-0 = cf-at-fst
semantics) and comp term ΨU2 cf F. All definitions are
guard-only recursions on code (no out0Val/stopIdx). -/

def ΨU2 : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, _ => 0
  | .left, _ => 0
  | .right, _ => 0
  | .query, _ => 1
  | .pair cf cg, F => ΨU2 cf F + ΨU2 cg F
  | .comp cf cg, F => ΨU2 cg F + ΨU2 cf F
  | .prec cf cg, F => (F + Nat.sqrt F + 2) * (Nat.sqrt F + 2)
      * (ΨU2 cf F + ΨU2 cg F)
  | .rfind' cf, F => (Nat.sqrt F + 1) * ΨU2 cf F

theorem ΨU2_pair_eq (cf cg : OCode) (F : Nat) :
    ΨU2 (.pair cf cg) F = ΨU2 cf F + ΨU2 cg F := rfl

theorem ΨU2_comp_eq (cf cg : OCode) (F : Nat) :
    ΨU2 (.comp cf cg) F = ΨU2 cg F + ΨU2 cf F := rfl

theorem ΨU2_prec_eq (cf cg : OCode) (F : Nat) :
    ΨU2 (.prec cf cg) F = (F + Nat.sqrt F + 2) * (Nat.sqrt F + 2)
      * (ΨU2 cf F + ΨU2 cg F) := rfl

theorem ΨU2_rfind_eq (cf : OCode) (F : Nat) :
    ΨU2 (.rfind' cf) F = (Nat.sqrt F + 1) * ΨU2 cf F := rfl

theorem ΨU_le_ΨU2 : ∀ (c : OCode) (F : Nat), ΨU c F ≤ ΨU2 c F := by
  intro c
  induction c with
  | zero => intro F; exact le_rfl
  | succ => intro F; exact le_rfl
  | left => intro F; exact le_rfl
  | right => intro F; exact le_rfl
  | query => intro F; exact le_rfl
  | pair cf cg ihf ihg =>
    intro F
    rw [ΨU_pair_eq, ΨU2_pair_eq]
    exact Nat.add_le_add (ihf F) (ihg F)
  | comp cf cg ihf ihg =>
    intro F
    rw [ΨU_comp_eq, ΨU2_comp_eq]
    exact Nat.add_le_add (ihg F) (ihf F)
  | prec cf cg ihf ihg =>
    intro F
    rw [ΨU_prec_eq, ΨU2_prec_eq]
    refine Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) ?_
    exact Nat.add_le_add (ihf F) (ihg F)
  | rfind' cf ihf =>
    intro F
    rw [ΨU_rfind_eq, ΨU2_rfind_eq]
    exact Nat.mul_le_mul_left _ (ihf F)

theorem ΨU2_mono : ∀ (c : OCode) (F : Nat), ΨU2 c F ≤ ΨU2 c (F + 1) := by
  intro c
  induction c with
  | zero => intro F; exact le_rfl
  | succ => intro F; exact le_rfl
  | left => intro F; exact le_rfl
  | right => intro F; exact le_rfl
  | query => intro F; exact le_rfl
  | pair cf cg ihf ihg =>
    intro F
    rw [ΨU2_pair_eq, ΨU2_pair_eq]
    exact Nat.add_le_add (ihf F) (ihg F)
  | comp cf cg ihf ihg =>
    intro F
    rw [ΨU2_comp_eq, ΨU2_comp_eq]
    exact Nat.add_le_add (ihg F) (ihf F)
  | prec cf cg ihf ihg =>
    intro F
    rw [ΨU2_prec_eq, ΨU2_prec_eq]
    have hs : Nat.sqrt F ≤ Nat.sqrt (F + 1) := Nat.sqrt_le_sqrt (Nat.le_succ F)
    refine Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) ?_
    exact Nat.add_le_add (ihf F) (ihg F)
  | rfind' cf ihf =>
    intro F
    rw [ΨU2_rfind_eq, ΨU2_rfind_eq]
    refine Nat.mul_le_mul ?_ (ihf F)
    have hs : Nat.sqrt F ≤ Nat.sqrt (F + 1) := Nat.sqrt_le_sqrt (Nat.le_succ F)
    omega

theorem ΨU2_mono_le {F F' : Nat} (h : F ≤ F') (c : OCode) :
    ΨU2 c F ≤ ΨU2 c F' := by
  induction F', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (ΨU2_mono c m)

def effR : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, _ => 0
  | .left, _ => 0
  | .right, _ => 0
  | .query, _ => 0
  | .pair cf cg, x => max (effR cf x) (effR cg x)
  | .comp cf cg, x => effR cg x + rankR cf
  | .prec cf cg, x => max (effR cf x.unpair.1) (rankR cg)
  | .rfind' cf, _ => rankR cf + 1

def effP : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, _ => 0
  | .left, _ => 0
  | .right, _ => 0
  | .query, _ => 0
  | .pair cf cg, x => max (effP cf x) (effP cg x)
  | .comp cf cg, x => effP cg x + rankP cf
  | .prec cf cg, x => (if x.unpair.2 = 0 then 0 else 1)
      + max (effP cf x.unpair.1) (rankP cg)
  | .rfind' cf, _ => rankP cf

theorem effR_pair_eq (cf cg : OCode) (x : Nat) :
    effR (.pair cf cg) x = max (effR cf x) (effR cg x) := rfl

theorem effP_pair_eq (cf cg : OCode) (x : Nat) :
    effP (.pair cf cg) x = max (effP cf x) (effP cg x) := rfl

theorem effR_comp_eq (cf cg : OCode) (x : Nat) :
    effR (.comp cf cg) x = effR cg x + rankR cf := rfl

theorem effP_comp_eq (cf cg : OCode) (x : Nat) :
    effP (.comp cf cg) x = effP cg x + rankP cf := rfl

theorem effR_prec_eq (cf cg : OCode) (x : Nat) :
    effR (.prec cf cg) x = max (effR cf x.unpair.1) (rankR cg) := rfl

theorem effP_prec_eq (cf cg : OCode) (x : Nat) :
    effP (.prec cf cg) x = (if x.unpair.2 = 0 then 0 else 1)
      + max (effP cf x.unpair.1) (rankP cg) := rfl

theorem effR_rfind_eq (cf : OCode) (x : Nat) :
    effR (.rfind' cf) x = rankR cf + 1 := rfl

theorem effP_rfind_eq (cf : OCode) (x : Nat) :
    effP (.rfind' cf) x = rankP cf := rfl

theorem eff_le_size : ∀ (c : OCode) (x : Nat),
    effR c x ≤ codeSize c ∧ effP c x ≤ codeSize c := by
  intro c
  induction c with
  | zero =>
    intro x
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ =>
    intro x
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | left =>
    intro x
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | right =>
    intro x
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | query =>
    intro x
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | pair cf cg ihf ihg =>
    intro x
    obtain ⟨h1, h2⟩ := ihf x
    obtain ⟨h3, h4⟩ := ihg x
    constructor <;> simp [effR_pair_eq, effP_pair_eq, codeSize] <;> omega
  | comp cf cg ihf ihg =>
    intro x
    obtain ⟨h1, h2⟩ := ihg x
    obtain ⟨h3, h4⟩ := ranks_le_size cf
    constructor
    · show effR cg x + rankR cf ≤ codeSize (.comp cf cg)
      simp only [codeSize]
      omega
    · show effP cg x + rankP cf ≤ codeSize (.comp cf cg)
      simp only [codeSize]
      omega
  | prec cf cg ihf ihg =>
    intro x
    obtain ⟨h1, h2⟩ := ihf x.unpair.1
    obtain ⟨h3, h4⟩ := ranks_le_size cg
    constructor
    · show max (effR cf x.unpair.1) (rankR cg) ≤ codeSize (.prec cf cg)
      simp only [codeSize]
      omega
    · show (if x.unpair.2 = 0 then 0 else 1)
          + max (effP cf x.unpair.1) (rankP cg) ≤ codeSize (.prec cf cg)
      simp only [codeSize]
      split_ifs <;> omega
  | rfind' cf ihf =>
    intro x
    obtain ⟨h1, h2⟩ := ranks_le_size cf
    constructor
    · show rankR cf + 1 ≤ codeSize (.rfind' cf)
      simp only [codeSize]
      omega
    · show rankP cf ≤ codeSize (.rfind' cf)
      simp only [codeSize]
      omega

def ΨUeff : OCode → Nat → Nat → Nat
  | .zero, _, _ => 0
  | .succ, _, _ => 0
  | .left, _, _ => 0
  | .right, _, _ => 0
  | .query, _, _ => 1
  | .pair cf cg, F, x => ΨUeff cf F x + ΨUeff cg F x
  | .comp cf cg, F, x => ΨUeff cg F x + ΨU2 cf F
  | .prec cf cg, F, x =>
      if x.unpair.2 = 0 then ΨUeff cf F x.unpair.1
      else (x.unpair.2 + F + 1) * (Nat.sqrt F + 2)
        * (ΨUeff cf F x.unpair.1 + ΨU2 cg F)
  | .rfind' cf, F, _ => (Nat.sqrt F + 1) * ΨU2 cf F

theorem ΨUeff_pair_eq (cf cg : OCode) (F x : Nat) :
    ΨUeff (.pair cf cg) F x = ΨUeff cf F x + ΨUeff cg F x := rfl

theorem ΨUeff_comp_eq (cf cg : OCode) (F x : Nat) :
    ΨUeff (.comp cf cg) F x = ΨUeff cg F x + ΨU2 cf F := rfl

theorem ΨUeff_prec_eq (cf cg : OCode) (F x : Nat) :
    ΨUeff (.prec cf cg) F x
      = if x.unpair.2 = 0 then ΨUeff cf F x.unpair.1
        else (x.unpair.2 + F + 1) * (Nat.sqrt F + 2)
          * (ΨUeff cf F x.unpair.1 + ΨU2 cg F) := rfl

theorem ΨUeff_rfind_eq (cf : OCode) (F x : Nat) :
    ΨUeff (.rfind' cf) F x = (Nat.sqrt F + 1) * ΨU2 cf F := rfl

theorem ΨUeff_mono_step : ∀ (c : OCode) (F x : Nat),
    ΨUeff c F x ≤ ΨUeff c (F + 1) x := by
  intro c
  induction c with
  | zero => intro F x; exact le_rfl
  | succ => intro F x; exact le_rfl
  | left => intro F x; exact le_rfl
  | right => intro F x; exact le_rfl
  | query => intro F x; exact le_rfl
  | pair cf cg ihf ihg =>
    intro F x
    rw [ΨUeff_pair_eq, ΨUeff_pair_eq]
    exact Nat.add_le_add (ihf F x) (ihg F x)
  | comp cf cg ihf ihg =>
    intro F x
    rw [ΨUeff_comp_eq, ΨUeff_comp_eq]
    exact Nat.add_le_add (ihg F x) (ΨU2_mono_le (Nat.le_succ F) cf)
  | prec cf cg ihf ihg =>
    intro F x
    rw [ΨUeff_prec_eq, ΨUeff_prec_eq]
    by_cases hsnd : x.unpair.2 = 0
    · rw [if_pos hsnd, if_pos hsnd]
      exact ihf F x.unpair.1
    · rw [if_neg hsnd, if_neg hsnd]
      have hs : Nat.sqrt F ≤ Nat.sqrt (F + 1) :=
        Nat.sqrt_le_sqrt (Nat.le_succ F)
      refine Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) ?_
      exact Nat.add_le_add (ihf F x.unpair.1) (ΨU2_mono_le (Nat.le_succ F) cg)
  | rfind' cf ihf =>
    intro F x
    rw [ΨUeff_rfind_eq, ΨUeff_rfind_eq]
    refine Nat.mul_le_mul ?_ (ΨU2_mono_le (Nat.le_succ F) cf)
    have hs : Nat.sqrt F ≤ Nat.sqrt (F + 1) := Nat.sqrt_le_sqrt (Nat.le_succ F)
    omega

theorem ΨUeff_mono_le {F F' : Nat} (h : F ≤ F') (c : OCode) (x : Nat) :
    ΨUeff c F x ≤ ΨUeff c F' x := by
  induction F', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (ΨUeff_mono_step c m x)

/-- ΨUeff <= ΨU2 at inputs <= F (uniform cap). -/
theorem ΨUeff_le_ΨU2 : ∀ (c : OCode) (F x : Nat), x ≤ F →
    ΨUeff c F x ≤ ΨU2 c F := by
  intro c
  induction c with
  | zero => intro F x _; exact le_rfl
  | succ => intro F x _; exact le_rfl
  | left => intro F x _; exact le_rfl
  | right => intro F x _; exact le_rfl
  | query => intro F x _; exact le_rfl
  | pair cf cg ihf ihg =>
    intro F x hx
    rw [ΨUeff_pair_eq, ΨU2_pair_eq]
    exact Nat.add_le_add (ihf F x hx) (ihg F x hx)
  | comp cf cg ihf ihg =>
    intro F x hx
    rw [ΨUeff_comp_eq, ΨU2_comp_eq]
    exact Nat.add_le_add (ihg F x hx) le_rfl
  | prec cf cg ihf ihg =>
    intro F x hx
    rw [ΨUeff_prec_eq, ΨU2_prec_eq]
    by_cases hsnd : x.unpair.2 = 0
    · rw [if_pos hsnd]
      have h1 : ΨUeff cf F x.unpair.1 ≤ ΨU2 cf F :=
        ihf F x.unpair.1 (le_trans (le_trans (fst_unpair_le_sqrt_local x)
          (Nat.sqrt_le_sqrt hx)) (Nat.sqrt_le_self F))
      refine le_trans h1 ?_
      calc ΨU2 cf F ≤ ΨU2 cf F + ΨU2 cg F := Nat.le_add_right _ _
        _ ≤ (F + Nat.sqrt F + 2) * (Nat.sqrt F + 2) * (ΨU2 cf F + ΨU2 cg F) :=
            Nat.le_mul_of_pos_left _ (by positivity)
    · rw [if_neg hsnd]
      have hsndle : x.unpair.2 ≤ Nat.sqrt F :=
        le_trans (snd_unpair_le_sqrt_local x) (Nat.sqrt_le_sqrt hx)
      have hsum : ΨUeff cf F x.unpair.1 + ΨU2 cg F ≤ ΨU2 cf F + ΨU2 cg F :=
        Nat.add_le_add
          (ihf F x.unpair.1 (le_trans (le_trans (fst_unpair_le_sqrt_local x)
            (Nat.sqrt_le_sqrt hx)) (Nat.sqrt_le_self F))) le_rfl
      refine Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hsum
  | rfind' cf ihf =>
    intro F x _
    rw [ΨUeff_rfind_eq, ΨU2_rfind_eq]

theorem ΨU2_le_closed : ∀ (c : OCode) (F : Nat),
    ΨU2 c F ≤ codeSize c * (F + 2) ^ (rankR c + rankP c) * (F + 1) ^ (rankP c)
      * (Nat.sqrt F + 2) ^ (rankP c) := by
  intro c
  induction c with
  | zero =>
    intro F
    exact Nat.zero_le _
  | succ =>
    intro F
    exact Nat.zero_le _
  | left =>
    intro F
    exact Nat.zero_le _
  | right =>
    intro F
    exact Nat.zero_le _
  | query =>
    intro F
    simp [ΨU2, rankR, rankP, codeSize]
  | pair cf cg ihf ihg =>
    intro F
    have hXf : ΨU2 cf F ≤ codeSize cf
        * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
          * (F + 1) ^ (max (rankP cf) (rankP cg))
          * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by
      refine le_trans (ihf F) ?_
      have e : codeSize cf * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))
          = codeSize cf * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by ring
      rw [e]
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hXg : ΨU2 cg F ≤ codeSize cg
        * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
          * (F + 1) ^ (max (rankP cf) (rankP cg))
          * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by
      refine le_trans (ihg F) ?_
      have e : codeSize cg * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))
          = codeSize cg * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by ring
      rw [e]
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    rw [ΨU2_pair_eq]
    have hsize : codeSize (.pair cf cg) = 1 + codeSize cf + codeSize cg := rfl
    have hrank : rankR (.pair cf cg) + rankP (.pair cf cg)
        = max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg) := rfl
    have hrankP : rankP (.pair cf cg) = max (rankP cf) (rankP cg) := rfl
    rw [hsize, hrank, hrankP]
    calc ΨU2 cf F + ΨU2 cg F
        ≤ codeSize cf * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))
          + codeSize cg * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) :=
          Nat.add_le_add hXf hXg
      _ = (codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by ring
      _ ≤ (1 + codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1 + codeSize cf + codeSize cg)
          * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
          * (F + 1) ^ (max (rankP cf) (rankP cg))
          * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by ring
  | comp cf cg ihf ihg =>
    intro F
    have hXf : ΨU2 cf F ≤ codeSize cf
        * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
          * (F + 1) ^ (max (rankP cf) (rankP cg))
          * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by
      refine le_trans (ihf F) ?_
      have e : codeSize cf * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))
          = codeSize cf * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by ring
      rw [e]
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hXg : ΨU2 cg F ≤ codeSize cg
        * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
          * (F + 1) ^ (max (rankP cf) (rankP cg))
          * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by
      refine le_trans (ihg F) ?_
      have e : codeSize cg * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))
          = codeSize cg * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by ring
      rw [e]
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    rw [ΨU2_comp_eq]
    have hsize : codeSize (.comp cf cg) = 1 + codeSize cf + codeSize cg := rfl
    have hrank : rankR (.comp cf cg) + rankP (.comp cf cg)
        = max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg) := rfl
    have hrankP : rankP (.comp cf cg) = max (rankP cf) (rankP cg) := rfl
    rw [hsize, hrank, hrankP]
    calc ΨU2 cg F + ΨU2 cf F
        ≤ codeSize cg * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))
          + codeSize cf * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) :=
          Nat.add_le_add hXg hXf
      _ = (codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by ring
      _ ≤ (1 + codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1 + codeSize cf + codeSize cg)
          * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
          * (F + 1) ^ (max (rankP cf) (rankP cg))
          * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by ring
  | prec cf cg ihf ihg =>
    intro F
    have hXf : ΨU2 cf F ≤ codeSize cf
        * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
        * (F + 1) ^ (max (rankP cf) (rankP cg))
        * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by
      refine le_trans (ihf F) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hXg : ΨU2 cg F ≤ codeSize cg
        * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
        * (F + 1) ^ (max (rankP cf) (rankP cg))
        * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) := by
      refine le_trans (ihg F) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_max_right _ _))
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      · exact Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    rw [ΨU2_prec_eq]
    have hsize : codeSize (.prec cf cg) = 1 + codeSize cf + codeSize cg := rfl
    have hrank : rankR (.prec cf cg) + rankP (.prec cf cg)
        = max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg) + 1 := rfl
    have hrankP : rankP (.prec cf cg) = max (rankP cf) (rankP cg) + 1 := rfl
    rw [hsize, hrank, hrankP, pow_succ, pow_succ, pow_succ]
    have hsum : ΨU2 cf F + ΨU2 cg F
        ≤ (1 + codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
            * (F + 1) ^ (max (rankP cf) (rankP cg))
            * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by
      calc ΨU2 cf F + ΨU2 cg F
          ≤ codeSize cf * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
              * (F + 1) ^ (max (rankP cf) (rankP cg))
              * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))
            + codeSize cg * (F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
              * (F + 1) ^ (max (rankP cf) (rankP cg))
              * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) :=
            Nat.add_le_add hXf hXg
        _ = (codeSize cf + codeSize cg)
            * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
              * (F + 1) ^ (max (rankP cf) (rankP cg))
              * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) := by ring
        _ ≤ (1 + codeSize cf + codeSize cg)
            * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
              * (F + 1) ^ (max (rankP cf) (rankP cg))
              * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg))) :=
            Nat.mul_le_mul_right _ (by omega)
    have hcoeff : (F + Nat.sqrt F + 2) * (Nat.sqrt F + 2)
        ≤ (F + 2) * (F + 1) * (Nat.sqrt F + 2) := by
      refine Nat.mul_le_mul_right _ ?_
      have hsqrtF : Nat.sqrt F ≤ F := Nat.sqrt_le_self F
      nlinarith [Nat.zero_le (F * F)]
    calc (F + Nat.sqrt F + 2) * (Nat.sqrt F + 2) * (ΨU2 cf F + ΨU2 cg F)
        ≤ (F + 2) * (F + 1) * (Nat.sqrt F + 2)
          * ((1 + codeSize cf + codeSize cg)
            * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg))
              * (F + 1) ^ (max (rankP cf) (rankP cg))
              * (Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)))) :=
          Nat.mul_le_mul hcoeff hsum
      _ = (1 + codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (rankR cf) (rankR cg) + max (rankP cf) (rankP cg)) * (F + 2))
          * ((F + 1) ^ (max (rankP cf) (rankP cg)) * (F + 1))
          * ((Nat.sqrt F + 2) ^ (max (rankP cf) (rankP cg)) * (Nat.sqrt F + 2)) := by ring
  | rfind' cf ihf =>
    intro F
    rw [ΨU2_rfind_eq]
    have hsize : codeSize (.rfind' cf) = 1 + codeSize cf := rfl
    have hrank : rankR (.rfind' cf) + rankP (.rfind' cf)
        = (rankR cf + 1) + rankP cf := rfl
    have hrankP : rankP (.rfind' cf) = rankP cf := rfl
    rw [hsize, hrank, hrankP]
    have hexp : (rankR cf + 1) + rankP cf = (rankR cf + rankP cf) + 1 := by omega
    rw [hexp, pow_succ]
    calc (Nat.sqrt F + 1) * ΨU2 cf F
        ≤ (F + 2) * (codeSize cf * (F + 2) ^ (rankR cf + rankP cf)
            * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf)) := by
          refine Nat.mul_le_mul ?_ (ihf F)
          have hsqrtF : Nat.sqrt F ≤ F := Nat.sqrt_le_self F
          omega
      _ ≤ (1 + codeSize cf) * ((F + 2) ^ (rankR cf + rankP cf) * (F + 2))
          * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf) := by
          have hcoeff : (F + 2) * (codeSize cf) ≤ (1 + codeSize cf) * (F + 2) := by
            calc (F + 2) * (codeSize cf) ≤ (F + 2) * (1 + codeSize cf) :=
                  Nat.mul_le_mul_left _ (by omega)
              _ = (1 + codeSize cf) * (F + 2) := Nat.mul_comm _ _
          calc (F + 2) * (codeSize cf * (F + 2) ^ (rankR cf + rankP cf)
                * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf))
              = ((F + 2) * codeSize cf) * ((F + 2) ^ (rankR cf + rankP cf)
                * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf)) := by ring
            _ ≤ ((1 + codeSize cf) * (F + 2)) * ((F + 2) ^ (rankR cf + rankP cf)
                * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf)) :=
                Nat.mul_le_mul_right _ hcoeff
            _ = (1 + codeSize cf) * ((F + 2) ^ (rankR cf + rankP cf) * (F + 2))
                * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf) := by ring

theorem ΨUeff_le_closed : ∀ (c : OCode) (F x : Nat), x ≤ F →
    ΨUeff c F x ≤ codeSize c * (F + 2) ^ (effR c x + effP c x + 1)
      * (F + 1) ^ (effP c x + 1) * (Nat.sqrt F + 2) ^ (effP c x + 1) := by
  intro c
  induction c with
  | zero =>
    intro F x _
    exact Nat.zero_le _
  | succ =>
    intro F x _
    exact Nat.zero_le _
  | left =>
    intro F x _
    exact Nat.zero_le _
  | right =>
    intro F x _
    exact Nat.zero_le _
  | query =>
    intro F x _
    simp only [ΨUeff, effR, effP, codeSize, Nat.zero_add, pow_one, pow_zero, mul_one, one_mul]
    exact Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
  | pair cf cg ihf ihg =>
    intro F x hx
    have hXf : ΨUeff cf F x ≤ codeSize cf
        * (F + 2) ^ (max (effR cf x) (effR cg x) + max (effP cf x) (effP cg x) + 1)
        * (F + 1) ^ (max (effP cf x) (effP cg x) + 1)
        * (Nat.sqrt F + 2) ^ (max (effP cf x) (effP cg x) + 1) := by
      refine le_trans (ihf F x hx) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
    have hXg : ΨUeff cg F x ≤ codeSize cg
        * (F + 2) ^ (max (effR cf x) (effR cg x) + max (effP cf x) (effP cg x) + 1)
        * (F + 1) ^ (max (effP cf x) (effP cg x) + 1)
        * (Nat.sqrt F + 2) ^ (max (effP cf x) (effP cg x) + 1) := by
      refine le_trans (ihg F x hx) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [ΨUeff_pair_eq, effR_pair_eq, effP_pair_eq]
    have hsize : codeSize (.pair cf cg) = 1 + codeSize cf + codeSize cg := rfl
    rw [hsize]
    calc ΨUeff cf F x + ΨUeff cg F x
        ≤ codeSize cf * (F + 2) ^ (max (effR cf x) (effR cg x) + max (effP cf x) (effP cg x) + 1)
          * (F + 1) ^ (max (effP cf x) (effP cg x) + 1)
          * (Nat.sqrt F + 2) ^ (max (effP cf x) (effP cg x) + 1)
          + codeSize cg * (F + 2) ^ (max (effR cf x) (effR cg x) + max (effP cf x) (effP cg x) + 1)
          * (F + 1) ^ (max (effP cf x) (effP cg x) + 1)
          * (Nat.sqrt F + 2) ^ (max (effP cf x) (effP cg x) + 1) :=
          Nat.add_le_add hXf hXg
      _ = (codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (effR cf x) (effR cg x) + max (effP cf x) (effP cg x) + 1)
            * (F + 1) ^ (max (effP cf x) (effP cg x) + 1)
            * (Nat.sqrt F + 2) ^ (max (effP cf x) (effP cg x) + 1)) := by ring
      _ ≤ (1 + codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (effR cf x) (effR cg x) + max (effP cf x) (effP cg x) + 1)
            * (F + 1) ^ (max (effP cf x) (effP cg x) + 1)
            * (Nat.sqrt F + 2) ^ (max (effP cf x) (effP cg x) + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1 + codeSize cf + codeSize cg)
          * (F + 2) ^ (max (effR cf x) (effR cg x) + max (effP cf x) (effP cg x) + 1)
          * (F + 1) ^ (max (effP cf x) (effP cg x) + 1)
          * (Nat.sqrt F + 2) ^ (max (effP cf x) (effP cg x) + 1) := by ring
  | comp cf cg ihf ihg =>
    intro F x hx
    have hXg : ΨUeff cg F x ≤ codeSize cg
        * (F + 2) ^ (effR (.comp cf cg) x + effP (.comp cf cg) x + 1)
        * (F + 1) ^ (effP (.comp cf cg) x + 1)
        * (Nat.sqrt F + 2) ^ (effP (.comp cf cg) x + 1) := by
      refine le_trans (ihg F x hx) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (by rw [effR_comp_eq, effP_comp_eq]; omega)
      · exact Nat.pow_le_pow_right (by omega)
          (by rw [effP_comp_eq]; omega)
      · exact Nat.pow_le_pow_right (by omega)
          (by rw [effP_comp_eq]; omega)
    have hXf : ΨU2 cf F ≤ codeSize cf
        * (F + 2) ^ (effR (.comp cf cg) x + effP (.comp cf cg) x + 1)
        * (F + 1) ^ (effP (.comp cf cg) x + 1)
        * (Nat.sqrt F + 2) ^ (effP (.comp cf cg) x + 1) := by
      refine le_trans (ΨU2_le_closed cf F) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (by rw [effR_comp_eq, effP_comp_eq]; omega)
      · exact Nat.pow_le_pow_right (by omega)
          (by rw [effP_comp_eq]; omega)
      · exact Nat.pow_le_pow_right (by omega)
          (by rw [effP_comp_eq]; omega)
    rw [ΨUeff_comp_eq]
    have hsize : codeSize (.comp cf cg) = 1 + codeSize cf + codeSize cg := rfl
    rw [hsize]
    calc ΨUeff cg F x + ΨU2 cf F
        ≤ codeSize cg * (F + 2) ^ (effR (.comp cf cg) x + effP (.comp cf cg) x + 1)
            * (F + 1) ^ (effP (.comp cf cg) x + 1)
            * (Nat.sqrt F + 2) ^ (effP (.comp cf cg) x + 1)
          + codeSize cf * (F + 2) ^ (effR (.comp cf cg) x + effP (.comp cf cg) x + 1)
            * (F + 1) ^ (effP (.comp cf cg) x + 1)
            * (Nat.sqrt F + 2) ^ (effP (.comp cf cg) x + 1) :=
          Nat.add_le_add hXg hXf
      _ = (codeSize cf + codeSize cg)
          * ((F + 2) ^ (effR (.comp cf cg) x + effP (.comp cf cg) x + 1)
            * (F + 1) ^ (effP (.comp cf cg) x + 1)
            * (Nat.sqrt F + 2) ^ (effP (.comp cf cg) x + 1)) := by ring
      _ ≤ (1 + codeSize cf + codeSize cg)
          * ((F + 2) ^ (effR (.comp cf cg) x + effP (.comp cf cg) x + 1)
            * (F + 1) ^ (effP (.comp cf cg) x + 1)
            * (Nat.sqrt F + 2) ^ (effP (.comp cf cg) x + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1 + codeSize cf + codeSize cg)
          * (F + 2) ^ (effR (.comp cf cg) x + effP (.comp cf cg) x + 1)
          * (F + 1) ^ (effP (.comp cf cg) x + 1)
          * (Nat.sqrt F + 2) ^ (effP (.comp cf cg) x + 1) := by ring
  | prec cf cg ihf ihg =>
    intro F x hx
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
      ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
    have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
    have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
    have ha_le : a ≤ F := by
      have h1 : a ≤ Nat.pair a m := by
        rw [pair_eq_local]
        split_ifs with hh <;> omega
      omega
    have hsize : codeSize (.prec cf cg) = 1 + codeSize cf + codeSize cg := rfl
    rw [hsize]
    cases m with
    | zero =>
      rw [ΨUeff_prec_eq, hun2, if_pos rfl, hun1]
      have heffR : effR cf a ≤ effR (.prec cf cg) (Nat.pair a 0) := by
        rw [effR_prec_eq, hun1]
        exact Nat.le_max_left _ _
      have heffP : effP cf a ≤ effP (.prec cf cg) (Nat.pair a 0) := by
        rw [effP_prec_eq, hun2, hun1, if_pos rfl]
        omega
      refine le_trans (ihf F a ha_le) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
    | succ m =>
      rw [ΨUeff_prec_eq, hun2, if_neg (by omega), hun1]
      have hsnd : m + 1 ≤ Nat.sqrt F := by
        have h1 := snd_unpair_le_sqrt_local (Nat.pair a (m + 1))
        rw [hun2] at h1
        exact le_trans h1 (Nat.sqrt_le_sqrt hx)
      have heffR : effR cf a ≤ effR (.prec cf cg) (Nat.pair a (m + 1)) := by
        rw [effR_prec_eq, hun1]
        exact Nat.le_max_left _ _
      have heffRcg : rankR cg ≤ effR (.prec cf cg) (Nat.pair a (m + 1)) := by
        rw [effR_prec_eq, hun1]
        exact Nat.le_max_right _ _
      have heffPcf : effP cf a + 1 ≤ effP (.prec cf cg) (Nat.pair a (m + 1)) := by
        rw [effP_prec_eq, hun2, hun1, if_neg (by omega)]
        omega
      have heffPcg : rankP cg + 1 ≤ effP (.prec cf cg) (Nat.pair a (m + 1)) := by
        rw [effP_prec_eq, hun2, hun1, if_neg (by omega)]
        omega
      have hXf : ΨUeff cf F a ≤ codeSize cf
          * (F + 2) ^ (effR (.prec cf cg) (Nat.pair a (m + 1))
              + effP (.prec cf cg) (Nat.pair a (m + 1)))
          * (F + 1) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
          * (Nat.sqrt F + 2) ^ (effP (.prec cf cg) (Nat.pair a (m + 1))) := by
        refine le_trans (ihf F a ha_le) ?_
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact Nat.pow_le_pow_right (by omega) (by omega)
      have hXg : ΨU2 cg F ≤ codeSize cg
          * (F + 2) ^ (effR (.prec cf cg) (Nat.pair a (m + 1))
              + effP (.prec cf cg) (Nat.pair a (m + 1)))
          * (F + 1) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
          * (Nat.sqrt F + 2) ^ (effP (.prec cf cg) (Nat.pair a (m + 1))) := by
        refine le_trans (ΨU2_le_closed cg F) ?_
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact Nat.pow_le_pow_right (by omega) (by omega)
      have hsum : ΨUeff cf F a + ΨU2 cg F
          ≤ (codeSize cf + codeSize cg)
            * ((F + 2) ^ (effR (.prec cf cg) (Nat.pair a (m + 1))
                + effP (.prec cf cg) (Nat.pair a (m + 1)))
              * (F + 1) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
              * (Nat.sqrt F + 2) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))) := by
        calc ΨUeff cf F a + ΨU2 cg F
            ≤ codeSize cf * (F + 2) ^ (effR (.prec cf cg) (Nat.pair a (m + 1))
                + effP (.prec cf cg) (Nat.pair a (m + 1)))
              * (F + 1) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
              * (Nat.sqrt F + 2) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
              + codeSize cg * (F + 2) ^ (effR (.prec cf cg) (Nat.pair a (m + 1))
                + effP (.prec cf cg) (Nat.pair a (m + 1)))
              * (F + 1) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
              * (Nat.sqrt F + 2) ^ (effP (.prec cf cg) (Nat.pair a (m + 1))) :=
              Nat.add_le_add hXf hXg
          _ = (codeSize cf + codeSize cg)
              * ((F + 2) ^ (effR (.prec cf cg) (Nat.pair a (m + 1))
                  + effP (.prec cf cg) (Nat.pair a (m + 1)))
                * (F + 1) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
                * (Nat.sqrt F + 2) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))) := by ring
      have hcoeff : (m + 1 + F + 1) * (Nat.sqrt F + 2)
          ≤ (F + 2) * (F + 1) * (Nat.sqrt F + 2) := by
        refine Nat.mul_le_mul_right _ ?_
        have hsqrtF : Nat.sqrt F ≤ F := Nat.sqrt_le_self F
        nlinarith [hsnd, hsqrtF, Nat.zero_le (F * F)]
      calc (m + 1 + F + 1) * (Nat.sqrt F + 2) * (ΨUeff cf F a + ΨU2 cg F)
          ≤ (F + 2) * (F + 1) * (Nat.sqrt F + 2)
            * ((codeSize cf + codeSize cg)
              * ((F + 2) ^ (effR (.prec cf cg) (Nat.pair a (m + 1))
                  + effP (.prec cf cg) (Nat.pair a (m + 1)))
                * (F + 1) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
                * (Nat.sqrt F + 2) ^ (effP (.prec cf cg) (Nat.pair a (m + 1))))) :=
            Nat.mul_le_mul hcoeff hsum
        _ ≤ (1 + codeSize cf + codeSize cg)
            * ((F + 2) ^ (effR (.prec cf cg) (Nat.pair a (m + 1))
                + effP (.prec cf cg) (Nat.pair a (m + 1))) * (F + 2))
            * ((F + 1) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
              * (F + 1)
              * ((Nat.sqrt F + 2) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
                * (Nat.sqrt F + 2))) := by
            have hsizele : codeSize cf + codeSize cg ≤ 1 + codeSize cf + codeSize cg := by omega
            calc (F + 2) * (F + 1) * (Nat.sqrt F + 2)
                  * ((codeSize cf + codeSize cg)
                    * ((F + 2) ^ (effR (.prec cf cg) (Nat.pair a (m + 1))
                        + effP (.prec cf cg) (Nat.pair a (m + 1)))
                      * (F + 1) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
                      * (Nat.sqrt F + 2) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))))
                ≤ ((F + 2) * (F + 1) * (Nat.sqrt F + 2))
                  * ((1 + codeSize cf + codeSize cg)
                    * ((F + 2) ^ (effR (.prec cf cg) (Nat.pair a (m + 1))
                        + effP (.prec cf cg) (Nat.pair a (m + 1)))
                      * (F + 1) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
                      * (Nat.sqrt F + 2) ^ (effP (.prec cf cg) (Nat.pair a (m + 1))))) := by
                  refine Nat.mul_le_mul le_rfl ?_
                  exact Nat.mul_le_mul_right _ hsizele
              _ = (1 + codeSize cf + codeSize cg)
                  * ((F + 2) ^ (effR (.prec cf cg) (Nat.pair a (m + 1))
                      + effP (.prec cf cg) (Nat.pair a (m + 1))) * (F + 2))
                  * ((F + 1) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
                    * (F + 1)
                    * ((Nat.sqrt F + 2) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)))
                      * (Nat.sqrt F + 2))) := by ring
        _ = (1 + codeSize cf + codeSize cg)
            * (F + 2) ^ (effR (.prec cf cg) (Nat.pair a (m + 1))
                + effP (.prec cf cg) (Nat.pair a (m + 1)) + 1)
            * (F + 1) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)) + 1)
            * (Nat.sqrt F + 2) ^ (effP (.prec cf cg) (Nat.pair a (m + 1)) + 1) := by
            simp only [pow_succ]
            ring

  | rfind' cf ihf =>
    intro F x _
    rw [ΨUeff_rfind_eq, effR_rfind_eq, effP_rfind_eq]
    have hsize : codeSize (.rfind' cf) = 1 + codeSize cf := rfl
    rw [hsize]
    have hcoeff : Nat.sqrt F + 1 ≤ (F + 2) ^ 2 * (Nat.sqrt F + 2) := by
      calc Nat.sqrt F + 1 ≤ F + 2 := by
            have hsqrtF : Nat.sqrt F ≤ F := Nat.sqrt_le_self F
            omega
        _ ≤ (F + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ (F + 2) ^ 2 * (Nat.sqrt F + 2) :=
            Nat.le_mul_of_pos_right _ (by omega)
    have h1 : (F + 1) ^ (rankP cf) ≤ (F + 1) ^ (rankP cf + 1) :=
      Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero F)) (Nat.le_succ _)
    have h2 : (Nat.sqrt F + 2) ^ (rankP cf) ≤ (Nat.sqrt F + 2) ^ (rankP cf + 1) :=
      Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.mpr (by omega)) (Nat.le_succ _)
    have h3 : (F + 2) ^ (rankR cf + rankP cf) * (F + 2) * (F + 2)
        ≤ (F + 2) ^ (rankR cf + 1 + rankP cf + 1) := by
      rw [show rankR cf + 1 + rankP cf + 1 = (rankR cf + rankP cf) + 2 by omega]
      simp only [pow_succ]
      exact le_rfl
    calc (Nat.sqrt F + 1) * ΨU2 cf F
        ≤ ((F + 2) ^ 2 * (Nat.sqrt F + 2)) * (codeSize cf * (F + 2) ^ (rankR cf + rankP cf)
            * (F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf)) :=
          Nat.mul_le_mul hcoeff (ΨU2_le_closed cf F)
      _ = codeSize cf * ((F + 2) ^ (rankR cf + rankP cf) * (F + 2) * (F + 2))
          * ((F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf) * (Nat.sqrt F + 2)) := by ring
      _ ≤ (1 + codeSize cf) * ((F + 2) ^ (rankR cf + rankP cf) * (F + 2) * (F + 2))
          * ((F + 1) ^ (rankP cf) * (Nat.sqrt F + 2) ^ (rankP cf) * (Nat.sqrt F + 2)) :=
          Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (Nat.le.intro (Nat.add_comm (codeSize cf) 1)))
      _ ≤ (1 + codeSize cf) * ((F + 2) ^ (rankR cf + rankP cf) * (F + 2) * (F + 2))
          * ((F + 1) ^ (rankP cf + 1) * (Nat.sqrt F + 2) ^ (rankP cf) * (Nat.sqrt F + 2)) :=
          Nat.mul_le_mul le_rfl (Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) le_rfl)
      _ ≤ (1 + codeSize cf) * (F + 2) ^ (rankR cf + 1 + rankP cf + 1)
          * ((F + 1) ^ (rankP cf + 1) * (Nat.sqrt F + 2) ^ (rankP cf + 1)) := by
          have hs : (Nat.sqrt F + 2) ^ (rankP cf) * (Nat.sqrt F + 2)
              = (Nat.sqrt F + 2) ^ (rankP cf + 1) := by rw [pow_succ]
          refine Nat.mul_le_mul ?_ ?_
          · exact Nat.mul_le_mul_left _ h3
          · calc ((F + 1) ^ (rankP cf + 1) * (Nat.sqrt F + 2) ^ (rankP cf)) * (Nat.sqrt F + 2)
                = (F + 1) ^ (rankP cf + 1) * ((Nat.sqrt F + 2) ^ (rankP cf) * (Nat.sqrt F + 2)) := by ring
              _ ≤ (F + 1) ^ (rankP cf + 1) * (Nat.sqrt F + 2) ^ (rankP cf + 1) :=
                  Nat.mul_le_mul_left _ (le_of_eq hs)
      _ = (1 + codeSize cf) * (F + 2) ^ (rankR cf + 1 + rankP cf + 1)
          * (F + 1) ^ (rankP cf + 1) * (Nat.sqrt F + 2) ^ (rankP cf + 1) := by ring

theorem ΨUeff_K_bound (c : OCode) (F x : Nat) (hc : codeSize c ≤ F) (hx : x ≤ F) :
    ΨUeff c F x ≤ F * (F + 2) ^ (2 * F + 1) * (F + 1) ^ (F + 1)
      * (Nat.sqrt F + 2) ^ (F + 1) := by
  obtain ⟨hR, hP⟩ := eff_le_size c x
  refine le_trans (ΨUeff_le_closed c F x hx) ?_
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc ?_) ?_) ?_
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)

/-- The effective closed form at product fuel K=3d+4 still
exceeds altQ d for all d>=1 (bound-form crossing via
rank exponents up to size; altQ d < 3^(3d+1) <= 5^(2K)
<= K*(K+2)^(2K+1)*(K+1)^(K+1)*(sqrt K+2)^K). -/
theorem altQ_lt_Φeffbound : ∀ d, 1 ≤ d →
    altQ d < (3 * d + 4) * ((3 * d + 4) + 2) ^ (2 * (3 * d + 4) + 1)
      * ((3 * d + 4) + 1) ^ ((3 * d + 4) + 1)
      * (Nat.sqrt (3 * d + 4) + 2) ^ (3 * d + 4) := by
  intro d hd
  have h27 : 27 * 3 ^ d ≤ 3 ^ (3 * d + 1) := by
    have hexp : 3 * d + 1 = d + (2 * d + 1) := by ring
    have hpow : (3 : Nat) ^ 3 ≤ 3 ^ (2 * d + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 27 * 3 ^ d = 3 ^ 3 * 3 ^ d := by norm_num
      _ ≤ 3 ^ (2 * d + 1) * 3 ^ d := Nat.mul_le_mul_right _ hpow
      _ = 3 ^ (3 * d + 1) := by
          rw [← pow_add]
          congr 1
          ring
  have halt : altQ d < 3 ^ (3 * d + 1) := by
    have h2 := altQ_eq d
    omega
  have hK : 5 ^ (2 * (3 * d + 4)) ≤ (3 * d + 4) * ((3 * d + 4) + 2) ^ (2 * (3 * d + 4) + 1)
      * ((3 * d + 4) + 1) ^ ((3 * d + 4) + 1)
      * (Nat.sqrt (3 * d + 4) + 2) ^ (3 * d + 4) := by
    have h1 : (1 : Nat) ≤ 3 * d + 4 := by omega
    have h2 : (5 : Nat) ^ (2 * (3 * d + 4)) ≤ ((3 * d + 4) + 2) ^ (2 * (3 * d + 4) + 1) :=
      le_trans (Nat.pow_le_pow_left (by omega) _)
        (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : (1 : Nat) ≤ ((3 * d + 4) + 1) ^ ((3 * d + 4) + 1) :=
      Nat.one_le_pow _ _ (by omega)
    have h4 : (1 : Nat) ≤ (Nat.sqrt (3 * d + 4) + 2) ^ (3 * d + 4) :=
      Nat.one_le_pow _ _ (by omega)
    calc (5 : Nat) ^ (2 * (3 * d + 4))
        = 1 * 5 ^ (2 * (3 * d + 4)) * 1 * 1 := by ring
      _ ≤ (3 * d + 4) * ((3 * d + 4) + 2) ^ (2 * (3 * d + 4) + 1)
          * ((3 * d + 4) + 1) ^ ((3 * d + 4) + 1)
          * (Nat.sqrt (3 * d + 4) + 2) ^ (3 * d + 4) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hle : 3 ^ (3 * d + 1) ≤ 5 ^ (2 * (3 * d + 4)) :=
    le_trans (Nat.pow_le_pow_left (by norm_num) _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact lt_of_lt_of_le halt (le_trans hle hK)




#print axioms prodK16_oracle
#print axioms prodK16_oracleAttains
#print axioms prodK24_oracle
#print axioms prodK24_oracleAttains
#print axioms prodK36_oracle
#print axioms prodK36_oracleAttains

#print axioms query_bound_prod
#print axioms tmCost_query_bound_prod
#print axioms EmptyBoundProd
#print axioms OracleBoundProd
#print axioms prec_iter_le
#print axioms altCode_oracleAttains
#print axioms rfindAlt_eval
#print axioms tower1_empty
#print axioms tower16_empty
#print axioms phi_counterexample_eval

#print axioms rfind_prec_steps_le
#print axioms rfind_prec_bound
#print axioms prec_rec_le_sqrt
#print axioms towerInner_at_one
#print axioms towerInner_at_two
#print axioms towerCode_eval
#print axioms tower_pump_empty
#print axioms tower_rfindpump_empty
#print axioms tower_pumpQuery_empty
#print axioms tower_junk_empty
#print axioms tower_rfindq_junk_empty
#print axioms tower_pairqq_junk_empty
#print axioms tower_pairqq_empty

#print axioms spine_prec_eval
#print axioms rfind_steps_le_general
#print axioms rfind_spine_bound
#print axioms rfind_out_le_sqrt
#print axioms comp_mid_le
#print axioms gated_empty

#print axioms out0Val_spec
#print axioms spine_prec_eval_strong
#print axioms spine_depth_guard

#print axioms eval_empty_output_le_vBoundU
#print axioms sqCode_eval
#print axioms comp_potential_obstruction
#print axioms phiF_lt_altQ
#print axioms phiF_altQ_conditional

#print axioms eval_empty_output_le_vBoundU
#print axioms EB_sqCode_le
#print axioms EB_rfindNest_crossing

#print axioms eval_empty_le_EB
#print axioms tmCost_empty_le_EB

#print axioms EBsum_mono_le
#print axioms sum_j2_sqrt_le
#print axioms EBSumOfC_shift_le

#print axioms EBsum_rfindNest_eq
#print axioms EBsum_rfindNest_crossing
#print axioms rfindNest_empty_eval
#print axioms tmCost_rfindNest

#print axioms eval_empty_le_EBsum
#print axioms tmCost_empty_le_EBsum

#print axioms OEvalnQ_succ_persist
#print axioms stopIdx_mono_le
#print axioms eval_value_determined
#print axioms straight_stop_determined

#print axioms EBexact_mono_le
#print axioms EBexact_rfindNest_le
#print axioms EBexact_pair_rfindNest_lt_altQ
#print axioms eval_empty_le_EBexact
#print axioms tmCost_empty_le_EBexact

#print axioms straight_query_count
#print axioms EBexact2Step_straight_le
#print axioms stopIdx_rfindNest_zero
#print axioms EBexact2_sqCode_le
#print axioms EBexact2_comp_witness_lt_altQ

#print axioms eval_empty_le_EBexact2
#print axioms tmCost_empty_le_EBexact2
#print axioms EBexact2Step_mono_prev

#print axioms out0Val_eq_match
#print axioms stopIdx_le_sqrt_rfind
#print axioms EBexact2Step_rfind_straight_le
#print axioms EBexact2Step_prec_le
#print axioms EBexact2_comp_prec_tower_lower
#print axioms tmCost_prec_tower_guard_fail

#print axioms ΨU_le_closed
#print axioms ΨU_K_bound
#print axioms altQ_lt_ΨUbound
#print axioms ΨU_mono

#print axioms EBT_mono_le
#print axioms EBT_le_ΨU

#print axioms rfind_step_inputs_lt
#print axioms eval_empty_le_EBT
#print axioms tmCost_empty_le_EBT

#print axioms precChain_eval_pair0
#print axioms tmCost_precChain_pair0
#print axioms EBT_precChain_ge


/-! ## EBT2: trajectory-gated EBT (loop_collapse_14)

`EBT2Step` is `EBTStep` (loop_13) with three changes,
mixing guard-only caps and actual-trajectory terms in
the step (like EBexact2, loop_11): comp cf term is the
uniform cap `ΨU2 cf (F+1)`; prec prev term is gated to
0 at snd=0 (no actual recursion there; fixes the
loop_13 precChain bound-form growth) and prec cg term
is `ΨU2 cg (F+1)`; rfind' term is the stopIdx sum of
`EBT2Step prev F cf` over the actual visited inputs
pair (fst x) (snd x + k), k <= stopIdx cf x (F+1)
(loop_10 form), instead of the uniform
(sqrt+1)*ΨU cap. `EBT2_le_ΨUeff`: at inputs <=F,
EBT2 F c x <= ΨUeff c F x (prec snd=0 via the gated
prev term; snd>=1 via the ΨUeff prec coefficient
(snd+F+1)(sqrt F+2) absorbing cf+seq+prev). Soundness
`eval_empty_le_EBT2`/`tmCost_empty_le_EBT2` copied from
loop_13 with ΨU2 caps. `tmCost_le_ΨUeff` is the
composite at inputs <=F. -/

def EBT2Step (prev : OCode → Nat → Nat) (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, _ => 0
  | .left, _ => 0
  | .right, _ => 0
  | .query, _ => 1
  | .pair cf cg, x => EBT2Step prev F cf x + EBT2Step prev F cg x
  | .comp cf cg, x => EBT2Step prev F cg x + ΨU2 cf (F + 1)
  | .prec cf cg, x => (x.unpair.2 + 1) * EBT2Step prev F cf x.unpair.1
      + x.unpair.2 * ΨU2 cg (F + 1)
      + (if x.unpair.2 = 0 then 0
        else prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)))
  | .rfind' cf, x => EBSumOfC
      (fun k => EBT2Step prev F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1))

def EBT2 : Nat → OCode → Nat → Nat
  | 0 => fun _ _ => 0
  | F + 1 => EBT2Step (EBT2 F) F

theorem EBT2_succ (F : Nat) (c : OCode) (x : Nat) :
    EBT2 (F + 1) c x = EBT2Step (EBT2 F) F c x := rfl

theorem EBT2Step_pair (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBT2Step prev F (.pair cf cg) x
      = EBT2Step prev F cf x + EBT2Step prev F cg x := rfl

theorem EBT2Step_comp (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBT2Step prev F (.comp cf cg) x = EBT2Step prev F cg x + ΨU2 cf (F + 1) := rfl

theorem EBT2Step_prec (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBT2Step prev F (.prec cf cg) x
      = (x.unpair.2 + 1) * EBT2Step prev F cf x.unpair.1
        + x.unpair.2 * ΨU2 cg (F + 1)
        + (if x.unpair.2 = 0 then 0
          else prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))) := rfl

theorem EBT2Step_rfind (prev : OCode → Nat → Nat) (F : Nat) (cf : OCode) (x : Nat) :
    EBT2Step prev F (.rfind' cf) x
      = EBSumOfC
        (fun k => EBT2Step prev F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
        (stopIdx cf x (F + 1)) := rfl

theorem EBT2Step_leaf (prev : OCode → Nat → Nat) (F : Nat) (x : Nat) :
    EBT2Step prev F .zero x = 0 ∧ EBT2Step prev F .succ x = 0 ∧
    EBT2Step prev F .left x = 0 ∧ EBT2Step prev F .right x = 0 ∧
    EBT2Step prev F .query x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem EBT2Step_mono {f g : OCode → Nat → Nat} {F F' : Nat}
    (hfg : ∀ c x, f c x ≤ g c x) (hFF : F ≤ F') :
    ∀ (c : OCode) (x : Nat), EBT2Step f F c x ≤ EBT2Step g F' c x := by
  intro c
  induction c with
  | zero => intro x; exact le_rfl
  | succ => intro x; exact le_rfl
  | left => intro x; exact le_rfl
  | right => intro x; exact le_rfl
  | query => intro x; exact le_rfl
  | pair cf cg ihf ihg =>
    intro x
    rw [EBT2Step_pair, EBT2Step_pair]
    exact Nat.add_le_add (ihf x) (ihg x)
  | comp cf cg ihf ihg =>
    intro x
    rw [EBT2Step_comp, EBT2Step_comp]
    exact Nat.add_le_add (ihg x) (ΨU2_mono_le (by omega) cf)
  | prec cf cg ihf ihg =>
    intro x
    rw [EBT2Step_prec, EBT2Step_prec]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · exact Nat.mul_le_mul_left _ (ihf x.unpair.1)
    · exact Nat.mul_le_mul_left _ (ΨU2_mono_le (by omega) cg)
    · by_cases hsnd : x.unpair.2 = 0
      · rw [if_pos hsnd, if_pos hsnd]
      · rw [if_neg hsnd, if_neg hsnd]
        exact hfg (.prec cf cg) _
  | rfind' cf ihf =>
    intro x
    rw [EBT2Step_rfind, EBT2Step_rfind]
    refine le_trans (EBSumOfC_mono_f (fun k => ihf _) _) ?_
    exact EBSumOfC_mono_B (stopIdx_mono_le (by omega) cf x)

theorem EBT2_mono_step : ∀ (F : Nat) (c : OCode) (x : Nat),
    EBT2 F c x ≤ EBT2 (F + 1) c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c x
    rw [EBT2_succ (F + 1), EBT2_succ F]
    exact EBT2Step_mono ihF (Nat.le_succ F) c x

theorem EBT2_mono_le {F G : Nat} (h : F ≤ G) (c : OCode) (x : Nat) :
    EBT2 F c x ≤ EBT2 G c x := by
  induction G, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (EBT2_mono_step m c x)

/-- EBT2 at inputs <= F is bounded by ΨUeff, for every
code (no success hypothesis: prec snd=0 prev term is
gated to 0; snd>=1 prev term bounded by ΨUeff prec at
fuel F via the outer IH, then mono to fuel F+1 forms;
rfind' stopIdx sum bounded termwise by ΨU2 cf (F+1)
using rfind_step_inputs_lt at visited inputs). -/
theorem EBT2_le_ΨUeff : ∀ (F : Nat) (c : OCode) (x : Nat), x ≤ F →
    EBT2 F c x ≤ ΨUeff c F x := by
  intro F
  induction F with
  | zero =>
    intro c x _
    exact Nat.zero_le _
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x _
      rw [EBT2_succ, (EBT2Step_leaf (EBT2 F) F x).1]
      exact Nat.zero_le _
    | succ =>
      intro x _
      rw [EBT2_succ, (EBT2Step_leaf (EBT2 F) F x).2.1]
      exact Nat.zero_le _
    | left =>
      intro x _
      rw [EBT2_succ, (EBT2Step_leaf (EBT2 F) F x).2.2.1]
      exact Nat.zero_le _
    | right =>
      intro x _
      rw [EBT2_succ, (EBT2Step_leaf (EBT2 F) F x).2.2.2.1]
      exact Nat.zero_le _
    | query =>
      intro x _
      rw [EBT2_succ, (EBT2Step_leaf (EBT2 F) F x).2.2.2.2]
      exact le_rfl
    | pair cf cg ihf ihg =>
      intro x hx
      rw [EBT2_succ, EBT2Step_pair, ΨUeff_pair_eq]
      exact Nat.add_le_add (ihf x hx) (ihg x hx)
    | comp cf cg ihf ihg =>
      intro x hx
      rw [EBT2_succ, EBT2Step_comp, ΨUeff_comp_eq]
      exact Nat.add_le_add (ihg x hx) le_rfl
    | prec cf cg ihf ihg =>
      intro x hx
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      have haF : a ≤ F + 1 := by
        have h1 : a ≤ Nat.pair a m := by
          rw [pair_eq_local]
          split_ifs with hh <;> omega
        exact le_trans h1 hx
      have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
      have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
      cases m with
      | zero =>
        have hcf : EBT2Step (EBT2 F) F cf a ≤ ΨUeff cf (F + 1) a := by
          have h := ihf a haF
          rwa [EBT2_succ] at h
        rw [EBT2_succ, EBT2Step_prec, ΨUeff_prec_eq, if_pos hun2, if_pos hun2,
          hun1, hun2]
        omega
      | succ m =>
        have hun1s : (Nat.pair a (m + 1)).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2s : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by rw [Nat.unpair_pair]
        have hun1m : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2m : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
        have hpairmF : Nat.pair a m ≤ F := by
          have hlt : Nat.pair a m < Nat.pair a (m + 1) := by
            refine lt_of_le_of_ne (pair_mono_local (le_refl a) (Nat.le_succ m)) ?_
            intro heq
            have h2 := congrArg (fun z => z.unpair.2) heq
            rw [Nat.unpair_pair, Nat.unpair_pair] at h2
            omega
          omega
        have hsnd : m + 1 ≤ Nat.sqrt (F + 1) := by
          have h1 := snd_unpair_le_sqrt_local (Nat.pair a (m + 1))
          rw [hun2s] at h1
          exact le_trans h1 (Nat.sqrt_le_sqrt hx)
        have hcf1 : EBT2Step (EBT2 F) F cf a ≤ ΨUeff cf (F + 1) a := by
          have h := ihf a haF
          rwa [EBT2_succ] at h
        have hprevF : EBT2 F (.prec cf cg) (Nat.pair a m)
            ≤ ΨUeff (.prec cf cg) F (Nat.pair a m) :=
          ihF (.prec cf cg) (Nat.pair a m) hpairmF
        have hprevU : ΨUeff (.prec cf cg) F (Nat.pair a m)
            ≤ (m + F + 1) * (Nat.sqrt (F + 1) + 2)
              * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1)) := by
          rw [ΨUeff_prec_eq, hun1m, hun2m]
          by_cases hm0 : m = 0
          · subst hm0
            rw [if_pos rfl]
            calc ΨUeff cf F a ≤ ΨUeff cf (F + 1) a :=
                  ΨUeff_mono_le (Nat.le_succ F) cf a
              _ ≤ ΨUeff cf (F + 1) a + ΨU2 cg (F + 1) := Nat.le_add_right _ _
              _ ≤ ((0 + F + 1) * (Nat.sqrt (F + 1) + 2))
                  * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1)) :=
                  Nat.le_mul_of_pos_left _ (by positivity)
          · rw [if_neg hm0]
            refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_
            · omega
            · have hs : Nat.sqrt F ≤ Nat.sqrt (F + 1) :=
                Nat.sqrt_le_sqrt (Nat.le_succ F)
              omega
            · exact Nat.add_le_add (ΨUeff_mono_le (Nat.le_succ F) cf a)
                (ΨU2_mono_le (Nat.le_succ F) cg)
        have hsub1 : m + 1 - 1 = m := by omega
        rw [EBT2_succ, EBT2Step_prec, ΨUeff_prec_eq, hun1s, hun2s]
        rw [if_neg (by omega : (m + 1) ≠ 0), if_neg (by omega : (m + 1) ≠ 0),
          hsub1]
        calc (m + 1 + 1) * EBT2Step (EBT2 F) F cf a
              + (m + 1) * ΨU2 cg (F + 1)
              + EBT2 F (.prec cf cg) (Nat.pair a m)
            ≤ (m + 1 + 1) * ΨUeff cf (F + 1) a
              + (m + 1) * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1))
              + (m + F + 1) * (Nat.sqrt (F + 1) + 2)
                * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1)) :=
              Nat.add_le_add (Nat.add_le_add
                (Nat.mul_le_mul_left _ hcf1)
                (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
                (le_trans hprevF hprevU)
          _ ≤ ((m + 1 + 1) + (m + 1))
                * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1))
              + (m + F + 1) * (Nat.sqrt (F + 1) + 2)
                * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1)) := by
              refine Nat.add_le_add_right ?_ _
              calc (m + 1 + 1) * ΨUeff cf (F + 1) a
                    + (m + 1) * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1))
                  ≤ (m + 1 + 1) * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1))
                    + (m + 1) * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1)) :=
                    Nat.add_le_add_right
                      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _
                _ = ((m + 1 + 1) + (m + 1))
                    * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1)) := by ring
          _ ≤ (2 * (Nat.sqrt (F + 1) + 2))
                * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1))
              + (m + F + 1) * (Nat.sqrt (F + 1) + 2)
                * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1)) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
          _ = ((m + 1) + (F + 1) + 1) * (Nat.sqrt (F + 1) + 2)
              * (ΨUeff cf (F + 1) a + ΨU2 cg (F + 1)) := by ring
    | rfind' cf ihf =>
      intro x hx
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
      have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
      rw [EBT2_succ, EBT2Step_rfind, ΨUeff_rfind_eq, hun1, hun2]
      refine le_trans (EBSumOfC_le (g := fun k => EBT2Step (EBT2 F) F cf
        (Nat.pair a (m + k))) (B := stopIdx cf (Nat.pair a m) (F + 1))
        (M := ΨU2 cf (F + 1)) ?_) ?_
      · intro j hj
        have hjF : Nat.pair a (m + j) ≤ F + 1 := by
          cases hev : OEvalnQ (fun _ => false) (F + 1) (.rfind' cf)
              (Nat.pair a m) with
          | none =>
            have hs0 : stopIdx cf (Nat.pair a m) (F + 1) = 0 := by
              simp [stopIdx, hev]
            have hj0 : j = 0 := by omega
            subst hj0
            simpa using hx
          | some p =>
            obtain ⟨y, q⟩ := p
            have hstop : stopIdx cf (Nat.pair a m) (F + 1) = y - m := by
              have hh := stopIdx_of_eval cf (Nat.pair a m) y q (F + 1) hev
              rwa [hun2] at hh
            have hmy : m ≤ y :=
              ((query_bound_aux (fun _ => false) (F + 1)).2.2 cf a m y q hev).1
            have hlt := rfind_step_inputs_lt (F + 1) cf a m y q hev (m + j)
              (by omega) (by omega)
            omega
        have h1 : EBT2 (F + 1) cf (Nat.pair a (m + j))
            ≤ ΨUeff cf (F + 1) (Nat.pair a (m + j)) := ihf _ hjF
        rw [EBT2_succ] at h1
        exact le_trans h1 (ΨUeff_le_ΨU2 cf (F + 1) _ hjF)
      · exact Nat.mul_le_mul_right _
          (by have hh := stopIdx_le_sqrt_rfind cf (Nat.pair a m) (F + 1)
              omega)

/-! ## EBT2 soundness (loop_collapse_14)

`eval_empty_le_EBT2`: successful empty evaluations at
fuel G<=F satisfy q <= EBT2 G c x, by fuel induction
with code induction at top fuel (copied from loop_13
`eval_empty_le_EBT_aux`): comp cf term via
EBT2_le_ΨUeff + ΨUeff_le_ΨU2 at the actual output
(guard yg<=F), prec cg term likewise, rfind' via the
shifted EBT2 sum auxiliary with stopIdx_of_eval.
`tmCost_empty_le_EBT2`: same for (tmCost empty F c x).2
on all inputs. `tmCost_le_ΨUeff`: composite at inputs
<=F. -/

theorem eval_empty_le_EBT2_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ EBT2 G c x := by
  intro F
  induction F with
  | zero =>
    intro G hG c x y q h
    have hG0 : G = 0 := by omega
    subst hG0
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro G hG c
    by_cases hGF : G ≤ F
    · exact ihF G hGF c
    · have hGeq : G = F + 1 := by omega
      subst hGeq
      induction c with
      | zero =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBT2_succ, (EBT2Step_leaf (EBT2 F) F x).1]
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBT2_succ, (EBT2Step_leaf (EBT2 F) F x).2.1]
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBT2_succ, (EBT2Step_leaf (EBT2 F) F x).2.2.1]
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBT2_succ, (EBT2Step_leaf (EBT2 F) F x).2.2.2.1]
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [EBT2_succ, (EBT2Step_leaf (EBT2 F) F x).2.2.2.2]
      | pair cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
            | none => simp [OEvalnQ, hx, hf, hg] at h
            | some pg =>
              obtain ⟨yf, qf⟩ := pf
              obtain ⟨yg, qg⟩ := pg
              simp [OEvalnQ, hx, hf, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EBT2_succ, EBT2Step_pair]
              exact Nat.add_le_add (ihf x yf qf hf) (ihg x yg qg hg)
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hg] at h
          | some pg =>
            obtain ⟨yg, qg⟩ := pg
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
            | none => simp [OEvalnQ, hx, hg, hf] at h
            | some pf =>
              obtain ⟨yf, qf⟩ := pf
              simp [OEvalnQ, hx, hg, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EBT2_succ, EBT2Step_comp]
              refine Nat.add_le_add (ihg x yg qg hg) ?_
              have hgF : yg ≤ F + 1 :=
                le_trans (eval_succ_guard_local hf) (Nat.le_succ F)
              exact le_trans (le_trans (ihf yg yf qf hf)
                (EBT2_le_ΨUeff (F + 1) cf yg hgF))
                (ΨUeff_le_ΨU2 cf (F + 1) yg hgF)
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        by_cases hx : Nat.pair a m ≤ F
        · cases m with
          | zero =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              simp [OEvalnQ, hx, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqb : qb ≤ EBT2Step (EBT2 F) F cf a := ihf a yf qb hf
              have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
              rw [EBT2_succ, EBT2Step_prec, if_pos hun2, hun1, hun2]
              omega
          | succ m =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg)
                  (Nat.pair a m) with
              | none => simp [OEvalnQ, hx, hf, hrec] at h
              | some pr =>
                obtain ⟨i, qi⟩ := pr
                cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                    (Nat.pair a (Nat.pair m i)) with
                | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
                | some pg =>
                  obtain ⟨z, qz⟩ := pg
                  simp [OEvalnQ, hx, hf, hrec, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hqb : qb ≤ EBT2Step (EBT2 F) F cf a := ihf a yf qb hf
                  have hqi : qi ≤ EBT2 F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hgF : Nat.pair a (Nat.pair m i) ≤ F + 1 :=
                    le_trans (eval_succ_guard_local hg) (Nat.le_succ F)
                  have hqz : qz ≤ ΨU2 cg (F + 1) :=
                    le_trans (le_trans (ihg _ z qz hg)
                      (EBT2_le_ΨUeff (F + 1) cg _ hgF))
                      (ΨUeff_le_ΨU2 cg (F + 1) _ hgF)
                  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
                    rw [Nat.unpair_pair]
                  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
                    rw [Nat.unpair_pair]
                  rw [EBT2_succ, EBT2Step_prec, hun1, hun2,
                    if_neg (by omega : (m + 1) ≠ 0)]
                  have hsub1 : m + 1 - 1 = m := by omega
                  rw [hsub1]
                  have hm1 : EBT2Step (EBT2 F) F cf a
                      ≤ (m + 1 + 1) * EBT2Step (EBT2 F) F cf a :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  have hm2 : ΨU2 cg (F + 1) ≤ (m + 1) * ΨU2 cg (F + 1) :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  omega
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        have aux : ∀ (G : Nat), G ≤ F + 1 → ∀ (a m res qr : Nat),
            OEvalnQ (fun _ => false) G (.rfind' cf) (Nat.pair a m)
              = some (res, qr) →
            m ≤ res
              ∧ qr ≤ EBSumOfC (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                  (res - m) := by
          intro G
          induction G with
          | zero =>
            intro _ a m res qr h
            simp [OEvalnQ] at h
          | succ G ihG =>
            intro hG a m res qr h
            have hcfb : ∀ (z yv qv : Nat),
                OEvalnQ (fun _ => false) (G + 1) cf z = some (yv, qv) →
                qv ≤ EBT2 (F + 1) cf z := by
              intro z yv qv hz
              by_cases hle : G + 1 ≤ F
              · exact le_trans (ihF (G + 1) hle cf z yv qv hz)
                  (EBT2_mono_le (F := G + 1) (G := F + 1) (by omega) cf z)
              · have hGF : G = F := by omega
                subst hGF
                exact ihf z yv qv hz
            by_cases hx2 : Nat.pair a m ≤ G
            · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
              | none => simp [OEvalnQ, hx2, hf] at h
              | some pf =>
                obtain ⟨yv, qx⟩ := pf
                have hqx := hcfb _ _ _ hf
                by_cases hy : yv = 0
                · simp [OEvalnQ, hx2, hf, hy] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨le_rfl, ?_⟩
                  have h0 : EBT2 (F + 1) cf (Nat.pair a (m + 0))
                      ≤ EBSumOfC (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                          (m - m) :=
                    le_EBSumOfC (g := fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                      (Nat.zero_le _)
                  rw [Nat.add_zero] at h0
                  exact le_trans hqx h0
                · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
                      (Nat.pair a (m + 1)) with
                  | none => simp [OEvalnQ, hx2, hf, hy, hrec] at h
                  | some pr =>
                    obtain ⟨res2, qr2⟩ := pr
                    simp [OEvalnQ, hx2, hf, hy, hrec] at h
                    obtain ⟨h1, h2⟩ := h
                    subst h1
                    rw [← h2]
                    obtain ⟨hmle, hqr⟩ :=
                      ihG (by omega) a (m + 1) res2 qr2 hrec
                    refine ⟨by omega, ?_⟩
                    have hsplit : EBSumOfC
                          (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                          (res2 - m)
                        = EBT2 (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) := by
                      have hB : res2 - m = (res2 - (m + 1)) + 1 := by omega
                      have hs := EBSumOfC_succ_split
                        (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                        (res2 - (m + 1))
                      rw [hB, hs]
                      show EBT2 (F + 1) cf (Nat.pair a (m + 0))
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + (k + 1)))) (res2 - (m + 1))
                        = EBT2 (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1))
                      have hcong : EBSumOfC
                            (fun k => EBT2 (F + 1) cf (Nat.pair a (m + (k + 1))))
                            (res2 - (m + 1))
                          = EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        EBSumOfC_congr (fun k _ => by
                          have hidx : m + (k + 1) = m + 1 + k := by ring
                          rw [hidx])
                      rw [hcong, show m + 0 = m from Nat.add_zero m]
                    calc qx + qr2
                        ≤ EBT2 (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        Nat.add_le_add hqx hqr
                      _ = EBSumOfC (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                            (res2 - m) := hsplit.symm
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
        have hstop : stopIdx cf (Nat.pair a m) (F + 1) = y - m := by
          have hh := stopIdx_of_eval cf (Nat.pair a m) y q (F + 1) h
          rwa [hun2] at hh
        rw [EBT2_succ, EBT2Step_rfind, hun1, hun2, hstop]
        exact hqr

theorem eval_empty_le_EBT2 (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ EBT2 F c x :=
  eval_empty_le_EBT2_aux F F le_rfl c x y q h

/-- Trajectory bound for tmCost on all inputs: failure
case charges 0 by definition of tmCost. -/
theorem tmCost_empty_le_EBT2 (F : Nat) (c : OCode) (x : Nat) :
    (tmCost (fun _ => false) F c x).2 ≤ EBT2 F c x := by
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he]
  | some p =>
    obtain ⟨y, q⟩ := p
    have h1 := eval_empty_le_EBT2 F c x y q he
    simp [tmCost, he]
    exact h1

/-- Composite: at inputs x <= F, tmCost.2 <= ΨUeff. -/
theorem tmCost_le_ΨUeff (F : Nat) (c : OCode) (x : Nat) (hx : x ≤ F) :
    (tmCost (fun _ => false) F c x).2 ≤ ΨUeff c F x :=
  le_trans (tmCost_empty_le_EBT2 F c x) (EBT2_le_ΨUeff F c x hx)

/-! ## Loop_14 tests: precChain / rfindNest / sqCode / depth-3

precChain: effective ranks at 0 vanish, ΨUeff bound is
polynomial (quartic in d at F=2d+1), and EBT2 at 0 is
<=1 at every depth (gated prev), against actual 1
(loop_13) and EBT >= F (loop_13). rfindNest: effective
ranks are uniform (effR=k, effP=0), so the ΨUeff closed
form bound still grows like (F+2)^(k+1) (bound-form);
but EBT2Step/EBT2 on rfindNest are <=1 via
stopIdx_rfindNest_zero (loop_10), matching actual 1.
sqCode: EBT2 at 0 is exactly 0 (comp cg term recurses,
cf cap ΨU2 (pair succ succ)=0). depth3Code: the
loop_06 depth-3 family head; effR<=1, effP<=T+2
uniformly, ΨUeff bound F*(F+2)^(T+4)*(F+1)^(T+3)
*(sqrt F+2)^(T+3) under codeSize<=F. -/

theorem codeSize_precChain : ∀ d, codeSize (precChain d) = 2 * d + 1 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show codeSize (.prec (precChain d) .query) = 2 * (d + 1) + 1
    simp [codeSize, ih]
    omega

theorem eff_precChain_zero : ∀ d,
    effR (precChain d) 0 = 0 ∧ effP (precChain d) 0 = 0 := by
  intro d
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
    have hun0 : (0 : Nat).unpair = (0, 0) := by
      rw [← hpair00]
      exact Nat.unpair_pair 0 0
    have hun1 : (0 : Nat).unpair.1 = 0 := by rw [hun0]
    have hun2 : (0 : Nat).unpair.2 = 0 := by rw [hun0]
    constructor
    · show effR (.prec (precChain d) .query) 0 = 0
      rw [effR_prec_eq, hun1]
      simp [ih.1, rankR]
    · show effP (.prec (precChain d) .query) 0 = 0
      rw [effP_prec_eq, hun1, hun2, if_pos rfl, ih.2]
      simp [rankP]

theorem ΨUeff_precChain_bound : ∀ d,
    ΨUeff (precChain d) (2 * d + 1) 0
      ≤ (2 * d + 1) * (2 * d + 3) * (2 * d + 2) * (2 * d + 3) := by
  intro d
  have h1 := ΨUeff_le_closed (precChain d) (2 * d + 1) 0 (Nat.zero_le _)
  rw [codeSize_precChain, (eff_precChain_zero d).1,
    (eff_precChain_zero d).2] at h1
  simp only [Nat.zero_add, pow_one] at h1
  refine le_trans h1 ?_
  have hs : Nat.sqrt (2 * d + 1) ≤ 2 * d + 1 := Nat.sqrt_le_self _
  exact Nat.mul_le_mul le_rfl (by omega)

theorem EBT2_precChain_zero_le : ∀ (F d : Nat), EBT2 F (precChain d) 0 ≤ 1 := by
  intro F
  induction F with
  | zero =>
    intro d
    exact Nat.zero_le _
  | succ F ihF =>
    intro d
    induction d with
    | zero =>
      show EBT2 (F + 1) .query 0 ≤ 1
      rw [EBT2_succ]
      exact le_of_eq (EBT2Step_leaf (EBT2 F) F 0).2.2.2.2
    | succ d ihd =>
      have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
      have hun0 : (0 : Nat).unpair = (0, 0) := by
        rw [← hpair00]
        exact Nat.unpair_pair 0 0
      have hun1 : (0 : Nat).unpair.1 = 0 := by rw [hun0]
      have hun2 : (0 : Nat).unpair.2 = 0 := by rw [hun0]
      show EBT2 (F + 1) (.prec (precChain d) .query) 0 ≤ 1
      rw [EBT2_succ, EBT2Step_prec, hun1, hun2, if_pos rfl]
      have h := ihd
      rw [EBT2_succ] at h
      omega

theorem EBT2_precChain_pair0_le : ∀ (F d : Nat),
    EBT2 F (precChain d) (Nat.pair 0 0) ≤ 1 := by
  intro F d
  have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
  rw [hpair00]
  exact EBT2_precChain_zero_le F d

theorem rankR_rfindNest : ∀ k, rankR (rfindNest k) = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show rankR (.rfind' (rfindNest k)) = k + 1
    show rankR (rfindNest k) + 1 = k + 1
    rw [ih]

theorem rankP_rfindNest_zero : ∀ k, rankP (rfindNest k) = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show rankP (.rfind' (rfindNest k)) = 0
    show rankP (rfindNest k) = 0
    exact ih

theorem effR_rfindNest : ∀ (k x : Nat), effR (rfindNest k) x = k := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    show effR (.rfind' (rfindNest k)) x = k + 1
    rw [effR_rfind_eq, rankR_rfindNest]

theorem effP_rfindNest_zero : ∀ (k x : Nat), effP (rfindNest k) x = 0 := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    show effP (.rfind' (rfindNest k)) x = 0
    rw [effP_rfind_eq, rankP_rfindNest_zero]

theorem ΨUeff_rfindNest_bound : ∀ (k F x : Nat), x ≤ F →
    ΨUeff (rfindNest k) F x ≤ (k + 1) * (F + 2) ^ (k + 1) * (F + 1) * (F + 2) := by
  intro k F x hx
  have h1 := ΨUeff_le_closed (rfindNest k) F x hx
  rw [codeSize_rfindNest, effR_rfindNest, effP_rfindNest_zero] at h1
  simp only [Nat.add_zero, Nat.zero_add, pow_one] at h1
  refine le_trans h1 ?_
  exact Nat.mul_le_mul le_rfl (by
    have hs : Nat.sqrt F ≤ F := Nat.sqrt_le_self F
    omega)

theorem EBT2Step_rfindNest_le : ∀ (k : Nat) (prev : OCode → Nat → Nat)
    (F z : Nat), EBT2Step prev F (rfindNest k) z ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro prev F z
    show EBT2Step prev F .query z ≤ 1
    exact le_of_eq (EBT2Step_leaf prev F z).2.2.2.2
  | succ k ih =>
    intro prev F z
    show EBT2Step prev F (.rfind' (rfindNest k)) z ≤ 1
    rw [EBT2Step_rfind, stopIdx_rfindNest_zero]
    show EBT2Step prev F (rfindNest k)
      (Nat.pair z.unpair.1 (z.unpair.2 + 0)) ≤ 1
    rw [Nat.add_zero, Nat.pair_unpair]
    exact ih prev F z

theorem EBT2_rfindNest_le : ∀ (F k x : Nat), EBT2 F (rfindNest k) x ≤ 1 := by
  intro F k x
  cases F with
  | zero => exact Nat.zero_le _
  | succ F =>
    rw [EBT2_succ]
    exact EBT2Step_rfindNest_le k (EBT2 F) F x

theorem EBT2_sqCode_zero : ∀ (k F : Nat), EBT2 F (sqCode k) 0 = 0 := by
  intro k
  induction k with
  | zero =>
    intro F
    cases F with
    | zero => rfl
    | succ F =>
      rw [EBT2_succ]
      exact (EBT2Step_leaf (EBT2 F) F 0).2.1
  | succ k ih =>
    intro F
    cases F with
    | zero => rfl
    | succ F =>
      show EBT2 (F + 1) (.comp (.pair .succ .succ) (sqCode k)) 0 = 0
      rw [EBT2_succ, EBT2Step_comp]
      have h1 : EBT2Step (EBT2 F) F (sqCode k) 0 = 0 := by
        rw [← EBT2_succ]
        exact ih (F + 1)
      have h2 : ΨU2 (.pair .succ .succ) (F + 1) = 0 := rfl
      rw [h1, h2, Nat.add_zero]

theorem rankR_constCode_zero : ∀ n, rankR (constCode n) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show rankR (.comp .succ (constCode n)) = 0
    show max (rankR .succ) (rankR (constCode n)) = 0
    simp [rankR, ih]

theorem rankP_constCode_zero : ∀ n, rankP (constCode n) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show rankP (.comp .succ (constCode n)) = 0
    show max (rankP .succ) (rankP (constCode n)) = 0
    simp [rankP, ih]

theorem rankR_queryTree_zero : ∀ n, rankR (queryTree n) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show rankR (.pair .query (queryTree n)) = 0
    show max (rankR .query) (rankR (queryTree n)) = 0
    simp [rankR, ih]

theorem rankP_queryTree_zero : ∀ n, rankP (queryTree n) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show rankP (.pair .query (queryTree n)) = 0
    show max (rankP .query) (rankP (queryTree n)) = 0
    simp [rankP, ih]

theorem rankR_subFrom_zero : ∀ T, rankR (subFrom T) = 0 := by
  intro T
  induction T with
  | zero => rfl
  | succ T ih =>
    show rankR (.prec (constCode (T + 1))
      (.comp (subFrom T) (.pair (constCode T) (.comp .left .right)))) = 0
    show max (rankR (constCode (T + 1)))
      (rankR (.comp (subFrom T) (.pair (constCode T) (.comp .left .right)))) = 0
    show max (rankR (constCode (T + 1)))
      (max (rankR (subFrom T)) (rankR (.pair (constCode T) (.comp .left .right)))) = 0
    show max (rankR (constCode (T + 1)))
      (max (rankR (subFrom T))
        (max (rankR (constCode T)) (rankR (.comp .left .right)))) = 0
    simp [rankR, rankR_constCode_zero, ih]

theorem rankP_subFrom_eq : ∀ T, rankP (subFrom T) = T + 1 := by
  intro T
  induction T with
  | zero => rfl
  | succ T ih =>
    show rankP (.prec (constCode (T + 1))
      (.comp (subFrom T) (.pair (constCode T) (.comp .left .right)))) = T + 1 + 1
    show max (rankP (constCode (T + 1)))
        (rankP (.comp (subFrom T) (.pair (constCode T) (.comp .left .right)))) + 1
      = T + 1 + 1
    show max (rankP (constCode (T + 1)))
        (max (rankP (subFrom T)) (rankP (.pair (constCode T) (.comp .left .right)))) + 1
      = T + 1 + 1
    show max (rankP (constCode (T + 1)))
        (max (rankP (subFrom T))
          (max (rankP (constCode T)) (rankP (.comp .left .right)))) + 1
      = T + 1 + 1
    simp [rankP, rankP_constCode_zero, ih, Nat.max_eq_left]

/-- Depth-3 family head (loop_06 PL family):
prec (rfind' (pair (subFrom T) (prec succ (queryTree 3)))) query. -/
def depth3Code : Nat → OCode
  | T => .prec (.rfind' (.pair (subFrom T) (.prec .succ (queryTree 3)))) .query

theorem codeSize_depth3Code : ∀ T,
    codeSize (depth3Code T) = 2 * T * T + 8 * T + 16 := by
  intro T
  show codeSize (.prec (.rfind' (.pair (subFrom T)
    (.prec .succ (queryTree 3)))) .query) = 2 * T * T + 8 * T + 16
  simp [codeSize, codeSize_subFrom, codeSize_queryTree]
  ring

theorem eff_depth3Code_le : ∀ (T x : Nat),
    effR (depth3Code T) x ≤ 1 ∧ effP (depth3Code T) x ≤ T + 2 := by
  intro T x
  have hsubR := rankR_subFrom_zero T
  have hsubP := rankP_subFrom_eq T
  have htR := rankR_queryTree_zero 3
  have htP := rankP_queryTree_zero 3
  have hprecR : rankR (.prec .succ (queryTree 3)) = 0 := by
    show max (rankR .succ) (rankR (queryTree 3)) = 0
    simp [rankR, htR]
  have hprecP : rankP (.prec .succ (queryTree 3)) = 1 := by
    show max (rankP .succ) (rankP (queryTree 3)) + 1 = 1
    simp [rankP, htP]
  constructor
  · show effR (.prec (.rfind' (.pair (subFrom T)
      (.prec .succ (queryTree 3)))) .query) x ≤ 1
    rw [effR_prec_eq, effR_rfind_eq]
    have hpair : rankR (.pair (subFrom T) (.prec .succ (queryTree 3))) = 0 := by
      show max (rankR (subFrom T)) (rankR (.prec .succ (queryTree 3))) = 0
      simp [hsubR, hprecR]
    rw [hpair]
    exact (by decide : max (0 + 1) (0 : Nat) ≤ 1)
  · show effP (.prec (.rfind' (.pair (subFrom T)
      (.prec .succ (queryTree 3)))) .query) x ≤ T + 2
    rw [effP_prec_eq, effP_rfind_eq]
    have hpairP : rankP (.pair (subFrom T) (.prec .succ (queryTree 3))) ≤ T + 1 := by
      show max (rankP (subFrom T)) (rankP (.prec .succ (queryTree 3))) ≤ T + 1
      rw [hsubP, hprecP]
      omega
    have hq : rankP (.query : OCode) = 0 := rfl
    rw [hq]
    split_ifs with hh <;> omega

theorem ΨUeff_depth3_bound (T F x : Nat) (hx : x ≤ F)
    (hsz : codeSize (depth3Code T) ≤ F) :
    ΨUeff (depth3Code T) F x
      ≤ F * (F + 2) ^ (T + 4) * (F + 1) ^ (T + 3) * (Nat.sqrt F + 2) ^ (T + 3) := by
  obtain ⟨hR, hP⟩ := eff_depth3Code_le T x
  refine le_trans (ΨUeff_le_closed (depth3Code T) F x hx) ?_
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsz ?_) ?_) ?_
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)



/-! ## ΨU3: visited-input cap (loop_collapse_15)

`ΨU3 c F x` mirrors ΨUeff (loop_14) but evaluates
subterms at actually visited inputs: comp cf term at
`min (out0Val cg x F) F` (envelope clamp: actual
outputs can exceed F, e.g. pair-headed cg; the clamp
keeps closed-form inputs <=F and gates cf effort by
the envelope input's snd); prec cg sum over actual
rounds j<snd x at clamped guard inputs
`min (pair (fst x) (pair j (out0Val prec (pair (fst x) j) F))) F`
(drop the cg sum at snd=0 like ΨUeff's gate); rfind'
term is the sum over visited inputs
pair (fst x) (snd x+k), k<=stopIdx cf x F, of
`ΨU3 cf F` (loop_10 stopIdx form; no uniform
(sqrt F+1) factor and no uniform rank exponent).
`effR3`/`effP3` are the matching effective ranks:
comp cf effort at the clamped visited input; prec cf
effort at fst x with cg effort uniform rankR/rankP cg
(as loop_14); rfind' effort is EmaxR3F/EmaxP3F (max of
eff3 cf over the visited range k<=stopIdx, defined by
recursion on the range bound with a fuel auxiliary
`effR3aux`/`effP3aux` to avoid mutual recursion;
fuel irrelevance `effR3aux_eq` etc. kernel), effR3
charging +1 for the sum count. `ΨU3_le_closed3`:
at x<=F, ΨU3 c F x <= codeSize c*(F+2)^(effR3+effP3+1)
*(F+1)^(effP3+1)*(sqrt F+2)^(effP3+1) (kernel).
`ΨU3_K_bound` + `altQ_lt_Phi3bound`: the closed form
still crosses altQ bound-form (kernel, via the
loop_14 `altQ_lt_Φeffbound` RHS). -/

def ΨU3 : OCode → Nat → Nat → Nat
  | .zero, _, _ => 0
  | .succ, _, _ => 0
  | .left, _, _ => 0
  | .right, _, _ => 0
  | .query, _, _ => 1
  | .pair cf cg, F, x => ΨU3 cf F x + ΨU3 cg F x
  | .comp cf cg, F, x => ΨU3 cg F x + ΨU3 cf F (min (out0Val cg x F) F)
  | .prec cf cg, F, x =>
      if x.unpair.2 = 0 then ΨU3 cf F x.unpair.1
      else (x.unpair.2 + 1) * ΨU3 cf F x.unpair.1
        + EBSumOfC (fun j => ΨU3 cg F
            (min (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
            (x.unpair.2 - 1)
  | .rfind' cf, F, x => EBSumOfC
      (fun k => ΨU3 cf F (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F)

theorem ΨU3_pair_eq (cf cg : OCode) (F x : Nat) :
    ΨU3 (.pair cf cg) F x = ΨU3 cf F x + ΨU3 cg F x := rfl

theorem ΨU3_comp_eq (cf cg : OCode) (F x : Nat) :
    ΨU3 (.comp cf cg) F x
      = ΨU3 cg F x + ΨU3 cf F (min (out0Val cg x F) F) := rfl

theorem ΨU3_prec_eq (cf cg : OCode) (F x : Nat) :
    ΨU3 (.prec cf cg) F x
      = if x.unpair.2 = 0 then ΨU3 cf F x.unpair.1
        else (x.unpair.2 + 1) * ΨU3 cf F x.unpair.1
          + EBSumOfC (fun j => ΨU3 cg F
              (min (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
              (x.unpair.2 - 1) := rfl

theorem ΨU3_rfind_eq (cf : OCode) (F x : Nat) :
    ΨU3 (.rfind' cf) F x = EBSumOfC
      (fun k => ΨU3 cf F (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F) := rfl

theorem ΨU3_leaf (F x : Nat) :
    ΨU3 .zero F x = 0 ∧ ΨU3 .succ F x = 0 ∧
    ΨU3 .left F x = 0 ∧ ΨU3 .right F x = 0 ∧
    ΨU3 .query F x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Visited rfind inputs are <=F: success case by
`rfind_step_inputs_lt`, failure case stopIdx=0. -/
theorem rfind_visited_le (cf : OCode) (F a m k : Nat)
    (hk : k ≤ stopIdx cf (Nat.pair a m) F) (hx : Nat.pair a m ≤ F) :
    Nat.pair a (m + k) ≤ F := by
  cases hev : OEvalnQ (fun _ => false) F (.rfind' cf) (Nat.pair a m) with
  | none =>
    have hs0 : stopIdx cf (Nat.pair a m) F = 0 := by simp [stopIdx, hev]
    have hk0 : k = 0 := by omega
    subst hk0
    simpa using hx
  | some p =>
    obtain ⟨y, q⟩ := p
    have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
    have hstop : stopIdx cf (Nat.pair a m) F = y - m := by
      have hh := stopIdx_of_eval cf (Nat.pair a m) y q F hev
      rwa [hun2] at hh
    have hmy : m ≤ y :=
      ((query_bound_aux (fun _ => false) F).2.2 cf a m y q hev).1
    have hlt := rfind_step_inputs_lt F cf a m y q hev (m + k)
      (by omega) (by omega)
    omega

theorem ΨU3_le_ΨU2 : ∀ (c : OCode) (F x : Nat), x ≤ F →
    ΨU3 c F x ≤ ΨU2 c F := by
  intro c
  induction c with
  | zero => intro F x _; exact le_rfl
  | succ => intro F x _; exact le_rfl
  | left => intro F x _; exact le_rfl
  | right => intro F x _; exact le_rfl
  | query => intro F x _; exact le_rfl
  | pair cf cg ihf ihg =>
    intro F x hx
    rw [ΨU3_pair_eq, ΨU2_pair_eq]
    exact Nat.add_le_add (ihf F x hx) (ihg F x hx)
  | comp cf cg ihf ihg =>
    intro F x hx
    rw [ΨU3_comp_eq, ΨU2_comp_eq]
    exact Nat.add_le_add (ihg F x hx) (ihf F _ (Nat.min_le_right _ _))
  | prec cf cg ihf ihg =>
    intro F x hx
    rw [ΨU3_prec_eq, ΨU2_prec_eq]
    have hfst : x.unpair.1 ≤ F :=
      le_trans (le_trans (fst_unpair_le_sqrt_local x) (Nat.sqrt_le_sqrt hx))
        (Nat.sqrt_le_self F)
    by_cases hsnd : x.unpair.2 = 0
    · rw [if_pos hsnd]
      refine le_trans (le_trans (ihf F x.unpair.1 hfst)
        (Nat.le_add_right (ΨU2 cf F) (ΨU2 cg F))) ?_
      exact Nat.le_mul_of_pos_left _ (by positivity)
    · rw [if_neg hsnd]
      have hsndle : x.unpair.2 ≤ Nat.sqrt F :=
        le_trans (snd_unpair_le_sqrt_local x) (Nat.sqrt_le_sqrt hx)
      have hsum : EBSumOfC (fun j => ΨU3 cg F
            (min (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
            (x.unpair.2 - 1)
          ≤ x.unpair.2 * ΨU2 cg F := by
        have h1 := EBSumOfC_le (g := fun j => ΨU3 cg F
            (min (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
          (B := x.unpair.2 - 1) (M := ΨU2 cg F)
          (fun j _ => ihg F _ (Nat.min_le_right _ _))
        have h2 : x.unpair.2 - 1 + 1 = x.unpair.2 := by omega
        rwa [h2] at h1
      have hcoeff : 2 * x.unpair.2 + 1
          ≤ (F + Nat.sqrt F + 2) * (Nat.sqrt F + 2) := by
        have hs2 : (Nat.sqrt F + 2) * (Nat.sqrt F + 2)
            ≤ (F + Nat.sqrt F + 2) * (Nat.sqrt F + 2) :=
          Nat.mul_le_mul_right _ (by omega)
        have hexp : (Nat.sqrt F + 2) * (Nat.sqrt F + 2)
            = Nat.sqrt F * Nat.sqrt F + 4 * Nat.sqrt F + 4 := by ring
        omega
      calc (x.unpair.2 + 1) * ΨU3 cf F x.unpair.1
            + EBSumOfC (fun j => ΨU3 cg F
                (min (Nat.pair x.unpair.1
                  (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
                (x.unpair.2 - 1)
          ≤ (x.unpair.2 + 1) * ΨU2 cf F + x.unpair.2 * ΨU2 cg F :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (ihf F x.unpair.1 hfst)) hsum
        _ ≤ (x.unpair.2 + 1) * (ΨU2 cf F + ΨU2 cg F)
            + x.unpair.2 * (ΨU2 cf F + ΨU2 cg F) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
              (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
        _ = (2 * x.unpair.2 + 1) * (ΨU2 cf F + ΨU2 cg F) := by ring
        _ ≤ ((F + Nat.sqrt F + 2) * (Nat.sqrt F + 2))
            * (ΨU2 cf F + ΨU2 cg F) :=
            Nat.mul_le_mul_right _ hcoeff
  | rfind' cf ihf =>
    intro F x hx
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
      ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
    have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
    have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
    rw [ΨU3_rfind_eq, ΨU2_rfind_eq, hun1, hun2]
    refine le_trans (EBSumOfC_le (g := fun k => ΨU3 cf F (Nat.pair a (m + k)))
      (B := stopIdx cf (Nat.pair a m) F) (M := ΨU2 cf F)
      (fun k hk => ihf F _ (rfind_visited_le cf F a m k hk hx))) ?_
    refine Nat.mul_le_mul_right _ ?_
    have hh := stopIdx_le_sqrt_rfind cf (Nat.pair a m) F
    omega

/-- Max of an effective-rank function over a visited
range pair a (m+k), k<=B, by recursion on B. -/
def EmaxR3F (eff : OCode → Nat → Nat → Nat) (cf : OCode) (F a m : Nat) :
    Nat → Nat
  | 0 => eff cf F (Nat.pair a m)
  | B + 1 => max (EmaxR3F eff cf F a m B) (eff cf F (Nat.pair a (m + B + 1)))

theorem EmaxR3F_ge (eff : OCode → Nat → Nat → Nat) (cf : OCode) (F a m : Nat) :
    ∀ (B k : Nat), k ≤ B →
      eff cf F (Nat.pair a (m + k)) ≤ EmaxR3F eff cf F a m B := by
  intro B
  induction B with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact le_refl _
  | succ B ih =>
    intro k hk
    show eff cf F (Nat.pair a (m + k))
      ≤ max (EmaxR3F eff cf F a m B) (eff cf F (Nat.pair a (m + B + 1)))
    by_cases hkB : k ≤ B
    · exact le_trans (ih k hkB) (Nat.le_max_left _ _)
    · have hk1 : k = B + 1 := by omega
      subst hk1
      exact Nat.le_max_right _ _

theorem EmaxR3F_le_of_all (eff : OCode → Nat → Nat → Nat) (cf : OCode)
    (F a m : Nat) :
    ∀ (B M : Nat), (∀ k, k ≤ B → eff cf F (Nat.pair a (m + k)) ≤ M) →
      EmaxR3F eff cf F a m B ≤ M := by
  intro B
  induction B with
  | zero =>
    intro M hM
    exact hM 0 (Nat.zero_le _)
  | succ B ih =>
    intro M hM
    show max (EmaxR3F eff cf F a m B) (eff cf F (Nat.pair a (m + B + 1))) ≤ M
    refine Nat.max_le.mpr ⟨ih M (fun k hk => hM k (by omega)), ?_⟩
    exact hM (B + 1) (Nat.le_refl _)

theorem EmaxR3F_congr (eff1 eff2 : OCode → Nat → Nat → Nat) (cf : OCode)
    (F a m : Nat) (h : ∀ y, eff1 cf F y = eff2 cf F y) :
    ∀ B, EmaxR3F eff1 cf F a m B = EmaxR3F eff2 cf F a m B := by
  intro B
  induction B with
  | zero => exact h _
  | succ B ih =>
    show max (EmaxR3F eff1 cf F a m B) (eff1 cf F (Nat.pair a (m + B + 1)))
      = max (EmaxR3F eff2 cf F a m B) (eff2 cf F (Nat.pair a (m + B + 1)))
    rw [ih, h]

def effR3aux : Nat → OCode → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _, .zero, _, _ => 0
  | _, .succ, _, _ => 0
  | _, .left, _, _ => 0
  | _, .right, _, _ => 0
  | _, .query, _, _ => 0
  | d + 1, .pair cf cg, F, x =>
      max (effR3aux d cf F x) (effR3aux d cg F x)
  | d + 1, .comp cf cg, F, x =>
      effR3aux d cg F x + effR3aux d cf F (min (out0Val cg x F) F)
  | d + 1, .prec cf cg, F, x =>
      max (effR3aux d cf F x.unpair.1) (rankR cg)
  | d + 1, .rfind' cf, F, x =>
      EmaxR3F (effR3aux d) cf F x.unpair.1 x.unpair.2 (stopIdx cf x F) + 1

def effP3aux : Nat → OCode → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _, .zero, _, _ => 0
  | _, .succ, _, _ => 0
  | _, .left, _, _ => 0
  | _, .right, _, _ => 0
  | _, .query, _, _ => 0
  | d + 1, .pair cf cg, F, x =>
      max (effP3aux d cf F x) (effP3aux d cg F x)
  | d + 1, .comp cf cg, F, x =>
      effP3aux d cg F x + effP3aux d cf F (min (out0Val cg x F) F)
  | d + 1, .prec cf cg, F, x =>
      (if x.unpair.2 = 0 then 0 else 1)
        + max (effP3aux d cf F x.unpair.1) (rankP cg)
  | d + 1, .rfind' cf, F, x =>
      EmaxR3F (effP3aux d) cf F x.unpair.1 x.unpair.2 (stopIdx cf x F)

def effR3 (c : OCode) (F x : Nat) : Nat := effR3aux (codeSize c) c F x

def effP3 (c : OCode) (F x : Nat) : Nat := effP3aux (codeSize c) c F x

theorem effR3aux_irrel : ∀ (d e : Nat) (c : OCode) (F x : Nat),
    codeSize c ≤ d → codeSize c ≤ e →
    effR3aux d c F x = effR3aux e c F x := by
  intro d
  induction d with
  | zero =>
    intro e c F x hd _
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro e c F x hd he
    cases e with
    | zero =>
      have := codeSize_pos c
      omega
    | succ e =>
      cases c with
      | zero => rfl
      | succ => rfl
      | left => rfl
      | right => rfl
      | query => rfl
      | pair cf cg =>
        show max (effR3aux d cf F x) (effR3aux d cg F x)
          = max (effR3aux e cf F x) (effR3aux e cg F x)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf F x hcf hcfe, ih e cg F x hcg hcge]
      | comp cf cg =>
        show effR3aux d cg F x + effR3aux d cf F (min (out0Val cg x F) F)
          = effR3aux e cg F x + effR3aux e cf F (min (out0Val cg x F) F)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cg F x hcg hcge, ih e cf F _ hcf hcfe]
      | prec cf cg =>
        show max (effR3aux d cf F x.unpair.1) (rankR cg)
          = max (effR3aux e cf F x.unpair.1) (rankR cg)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf F _ hcf hcfe]
      | rfind' cf =>
        show EmaxR3F (effR3aux d) cf F x.unpair.1 x.unpair.2 (stopIdx cf x F) + 1
          = EmaxR3F (effR3aux e) cf F x.unpair.1 x.unpair.2 (stopIdx cf x F) + 1
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcong := EmaxR3F_congr (effR3aux d) (effR3aux e) cf F
          x.unpair.1 x.unpair.2 (fun y => ih e cf F y hcf hcfe) (stopIdx cf x F)
        rw [hcong]

theorem effP3aux_irrel : ∀ (d e : Nat) (c : OCode) (F x : Nat),
    codeSize c ≤ d → codeSize c ≤ e →
    effP3aux d c F x = effP3aux e c F x := by
  intro d
  induction d with
  | zero =>
    intro e c F x hd _
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro e c F x hd he
    cases e with
    | zero =>
      have := codeSize_pos c
      omega
    | succ e =>
      cases c with
      | zero => rfl
      | succ => rfl
      | left => rfl
      | right => rfl
      | query => rfl
      | pair cf cg =>
        show max (effP3aux d cf F x) (effP3aux d cg F x)
          = max (effP3aux e cf F x) (effP3aux e cg F x)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf F x hcf hcfe, ih e cg F x hcg hcge]
      | comp cf cg =>
        show effP3aux d cg F x + effP3aux d cf F (min (out0Val cg x F) F)
          = effP3aux e cg F x + effP3aux e cf F (min (out0Val cg x F) F)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cg F x hcg hcge, ih e cf F _ hcf hcfe]
      | prec cf cg =>
        show (if x.unpair.2 = 0 then 0 else 1)
            + max (effP3aux d cf F x.unpair.1) (rankP cg)
          = (if x.unpair.2 = 0 then 0 else 1)
            + max (effP3aux e cf F x.unpair.1) (rankP cg)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf F _ hcf hcfe]
      | rfind' cf =>
        show EmaxR3F (effP3aux d) cf F x.unpair.1 x.unpair.2 (stopIdx cf x F)
          = EmaxR3F (effP3aux e) cf F x.unpair.1 x.unpair.2 (stopIdx cf x F)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        exact EmaxR3F_congr (effP3aux d) (effP3aux e) cf F
          x.unpair.1 x.unpair.2 (fun y => ih e cf F y hcf hcfe) (stopIdx cf x F)

theorem effR3aux_eq_effR3 (d : Nat) (c : OCode) (F x : Nat)
    (h : codeSize c ≤ d) : effR3aux d c F x = effR3 c F x :=
  effR3aux_irrel d (codeSize c) c F x h (Nat.le_refl _)

theorem effP3aux_eq_effP3 (d : Nat) (c : OCode) (F x : Nat)
    (h : codeSize c ≤ d) : effP3aux d c F x = effP3 c F x :=
  effP3aux_irrel d (codeSize c) c F x h (Nat.le_refl _)

theorem effR3_pair_eq (cf cg : OCode) (F x : Nat) :
    effR3 (.pair cf cg) F x = max (effR3 cf F x) (effR3 cg F x) := by
  have h1 : effR3 (.pair cf cg) F x
      = effR3aux (codeSize cf + codeSize cg + 1) (.pair cf cg) F x :=
    (effR3aux_eq_effR3 _ _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show max (effR3aux (codeSize cf + codeSize cg) cf F x)
      (effR3aux (codeSize cf + codeSize cg) cg F x) = _
  rw [effR3aux_eq_effR3 _ _ _ _ (by omega), effR3aux_eq_effR3 _ _ _ _ (by omega)]

theorem effP3_pair_eq (cf cg : OCode) (F x : Nat) :
    effP3 (.pair cf cg) F x = max (effP3 cf F x) (effP3 cg F x) := by
  have h1 : effP3 (.pair cf cg) F x
      = effP3aux (codeSize cf + codeSize cg + 1) (.pair cf cg) F x :=
    (effP3aux_eq_effP3 _ _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show max (effP3aux (codeSize cf + codeSize cg) cf F x)
      (effP3aux (codeSize cf + codeSize cg) cg F x) = _
  rw [effP3aux_eq_effP3 _ _ _ _ (by omega), effP3aux_eq_effP3 _ _ _ _ (by omega)]

theorem effR3_comp_eq (cf cg : OCode) (F x : Nat) :
    effR3 (.comp cf cg) F x
      = effR3 cg F x + effR3 cf F (min (out0Val cg x F) F) := by
  have h1 : effR3 (.comp cf cg) F x
      = effR3aux (codeSize cf + codeSize cg + 1) (.comp cf cg) F x :=
    (effR3aux_eq_effR3 _ _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show effR3aux (codeSize cf + codeSize cg) cg F x
      + effR3aux (codeSize cf + codeSize cg) cf F (min (out0Val cg x F) F) = _
  rw [effR3aux_eq_effR3 _ _ _ _ (by omega), effR3aux_eq_effR3 _ _ _ _ (by omega)]

theorem effP3_comp_eq (cf cg : OCode) (F x : Nat) :
    effP3 (.comp cf cg) F x
      = effP3 cg F x + effP3 cf F (min (out0Val cg x F) F) := by
  have h1 : effP3 (.comp cf cg) F x
      = effP3aux (codeSize cf + codeSize cg + 1) (.comp cf cg) F x :=
    (effP3aux_eq_effP3 _ _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show effP3aux (codeSize cf + codeSize cg) cg F x
      + effP3aux (codeSize cf + codeSize cg) cf F (min (out0Val cg x F) F) = _
  rw [effP3aux_eq_effP3 _ _ _ _ (by omega), effP3aux_eq_effP3 _ _ _ _ (by omega)]

theorem effR3_prec_eq (cf cg : OCode) (F x : Nat) :
    effR3 (.prec cf cg) F x = max (effR3 cf F x.unpair.1) (rankR cg) := by
  have h1 : effR3 (.prec cf cg) F x
      = effR3aux (codeSize cf + codeSize cg + 1) (.prec cf cg) F x :=
    (effR3aux_eq_effR3 _ _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show max (effR3aux (codeSize cf + codeSize cg) cf F x.unpair.1) (rankR cg) = _
  rw [effR3aux_eq_effR3 _ _ _ _ (by omega)]

theorem effP3_prec_eq (cf cg : OCode) (F x : Nat) :
    effP3 (.prec cf cg) F x = (if x.unpair.2 = 0 then 0 else 1)
      + max (effP3 cf F x.unpair.1) (rankP cg) := by
  have h1 : effP3 (.prec cf cg) F x
      = effP3aux (codeSize cf + codeSize cg + 1) (.prec cf cg) F x :=
    (effP3aux_eq_effP3 _ _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show (if x.unpair.2 = 0 then 0 else 1)
      + max (effP3aux (codeSize cf + codeSize cg) cf F x.unpair.1) (rankP cg) = _
  rw [effP3aux_eq_effP3 _ _ _ _ (by omega)]

theorem effR3_rfind_eq (cf : OCode) (F x : Nat) :
    effR3 (.rfind' cf) F x
      = EmaxR3F effR3 cf F x.unpair.1 x.unpair.2 (stopIdx cf x F) + 1 := by
  have h1 : effR3 (.rfind' cf) F x
      = effR3aux (codeSize cf + 1) (.rfind' cf) F x :=
    (effR3aux_eq_effR3 _ _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show EmaxR3F (effR3aux (codeSize cf)) cf F x.unpair.1 x.unpair.2
      (stopIdx cf x F) + 1 = _
  have hcong := EmaxR3F_congr (effR3aux (codeSize cf)) effR3 cf F
    x.unpair.1 x.unpair.2
    (fun y => effR3aux_eq_effR3 _ _ _ _ (Nat.le_refl _)) (stopIdx cf x F)
  rw [hcong]

theorem effP3_rfind_eq (cf : OCode) (F x : Nat) :
    effP3 (.rfind' cf) F x
      = EmaxR3F effP3 cf F x.unpair.1 x.unpair.2 (stopIdx cf x F) := by
  have h1 : effP3 (.rfind' cf) F x
      = effP3aux (codeSize cf + 1) (.rfind' cf) F x :=
    (effP3aux_eq_effP3 _ _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show EmaxR3F (effP3aux (codeSize cf)) cf F x.unpair.1 x.unpair.2
      (stopIdx cf x F) = _
  exact EmaxR3F_congr (effP3aux (codeSize cf)) effP3 cf F
    x.unpair.1 x.unpair.2
    (fun y => effP3aux_eq_effP3 _ _ _ _ (Nat.le_refl _)) (stopIdx cf x F)

theorem effR3_leaf (F x : Nat) :
    effR3 .zero F x = 0 ∧ effR3 .succ F x = 0 ∧
    effR3 .left F x = 0 ∧ effR3 .right F x = 0 ∧
    effR3 .query F x = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem effP3_leaf (F x : Nat) :
    effP3 .zero F x = 0 ∧ effP3 .succ F x = 0 ∧
    effP3 .left F x = 0 ∧ effP3 .right F x = 0 ∧
    effP3 .query F x = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem eff3_le_size : ∀ (c : OCode) (F x : Nat),
    effR3 c F x ≤ codeSize c ∧ effP3 c F x ≤ codeSize c := by
  intro c
  induction c with
  | zero =>
    intro F x
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ =>
    intro F x
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | left =>
    intro F x
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | right =>
    intro F x
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | query =>
    intro F x
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | pair cf cg ihf ihg =>
    intro F x
    obtain ⟨h1, h2⟩ := ihf F x
    obtain ⟨h3, h4⟩ := ihg F x
    constructor
    · rw [effR3_pair_eq]
      simp only [codeSize]
      omega
    · rw [effP3_pair_eq]
      simp only [codeSize]
      omega
  | comp cf cg ihf ihg =>
    intro F x
    obtain ⟨h1, h2⟩ := ihf F (min (out0Val cg x F) F)
    obtain ⟨h3, h4⟩ := ihg F x
    constructor
    · rw [effR3_comp_eq]
      simp only [codeSize]
      omega
    · rw [effP3_comp_eq]
      simp only [codeSize]
      omega
  | prec cf cg ihf ihg =>
    intro F x
    obtain ⟨h1, h2⟩ := ihf F x.unpair.1
    obtain ⟨h3, h4⟩ := ranks_le_size cg
    constructor
    · rw [effR3_prec_eq]
      simp only [codeSize]
      omega
    · rw [effP3_prec_eq]
      simp only [codeSize]
      split_ifs <;> omega
  | rfind' cf ihf =>
    intro F x
    obtain ⟨h1, h2⟩ := ihf F x
    have hEmaxR : EmaxR3F effR3 cf F x.unpair.1 x.unpair.2 (stopIdx cf x F)
        ≤ codeSize cf :=
      EmaxR3F_le_of_all effR3 cf F x.unpair.1 x.unpair.2 _ _
        (fun k _ => (ihf F _).1)
    have hEmaxP : EmaxR3F effP3 cf F x.unpair.1 x.unpair.2 (stopIdx cf x F)
        ≤ codeSize cf :=
      EmaxR3F_le_of_all effP3 cf F x.unpair.1 x.unpair.2 _ _
        (fun k _ => (ihf F _).2)
    constructor
    · rw [effR3_rfind_eq]
      simp only [codeSize]
      omega
    · rw [effP3_rfind_eq]
      simp only [codeSize]
      omega



theorem ΨU3_le_closed3 : ∀ (c : OCode) (F x : Nat), x ≤ F →
    ΨU3 c F x ≤ codeSize c * (F + 2) ^ (effR3 c F x + effP3 c F x + 1)
      * (F + 1) ^ (effP3 c F x + 1) * (Nat.sqrt F + 2) ^ (effP3 c F x + 1) := by
  intro c
  induction c with
  | zero =>
    intro F x _
    exact Nat.zero_le _
  | succ =>
    intro F x _
    exact Nat.zero_le _
  | left =>
    intro F x _
    exact Nat.zero_le _
  | right =>
    intro F x _
    exact Nat.zero_le _
  | query =>
    intro F x _
    simp only [ΨU3, effR3, effP3, effR3aux, effP3aux, codeSize, Nat.zero_add, pow_one, pow_zero, mul_one, one_mul]
    exact Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega))
  | pair cf cg ihf ihg =>
    intro F x hx
    have hXf : ΨU3 cf F x ≤ codeSize cf
        * (F + 2) ^ (max (effR3 cf F x) (effR3 cg F x) + max (effP3 cf F x) (effP3 cg F x) + 1)
        * (F + 1) ^ (max (effP3 cf F x) (effP3 cg F x) + 1)
        * (Nat.sqrt F + 2) ^ (max (effP3 cf F x) (effP3 cg F x) + 1) := by
      refine le_trans (ihf F x hx) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
    have hXg : ΨU3 cg F x ≤ codeSize cg
        * (F + 2) ^ (max (effR3 cf F x) (effR3 cg F x) + max (effP3 cf F x) (effP3 cg F x) + 1)
        * (F + 1) ^ (max (effP3 cf F x) (effP3 cg F x) + 1)
        * (Nat.sqrt F + 2) ^ (max (effP3 cf F x) (effP3 cg F x) + 1) := by
      refine le_trans (ihg F x hx) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [ΨU3_pair_eq, effR3_pair_eq, effP3_pair_eq]
    have hsize : codeSize (.pair cf cg) = 1 + codeSize cf + codeSize cg := rfl
    rw [hsize]
    calc ΨU3 cf F x + ΨU3 cg F x
        ≤ codeSize cf * (F + 2) ^ (max (effR3 cf F x) (effR3 cg F x) + max (effP3 cf F x) (effP3 cg F x) + 1)
          * (F + 1) ^ (max (effP3 cf F x) (effP3 cg F x) + 1)
          * (Nat.sqrt F + 2) ^ (max (effP3 cf F x) (effP3 cg F x) + 1)
          + codeSize cg * (F + 2) ^ (max (effR3 cf F x) (effR3 cg F x) + max (effP3 cf F x) (effP3 cg F x) + 1)
          * (F + 1) ^ (max (effP3 cf F x) (effP3 cg F x) + 1)
          * (Nat.sqrt F + 2) ^ (max (effP3 cf F x) (effP3 cg F x) + 1) :=
          Nat.add_le_add hXf hXg
      _ = (codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (effR3 cf F x) (effR3 cg F x) + max (effP3 cf F x) (effP3 cg F x) + 1)
            * (F + 1) ^ (max (effP3 cf F x) (effP3 cg F x) + 1)
            * (Nat.sqrt F + 2) ^ (max (effP3 cf F x) (effP3 cg F x) + 1)) := by ring
      _ ≤ (1 + codeSize cf + codeSize cg)
          * ((F + 2) ^ (max (effR3 cf F x) (effR3 cg F x) + max (effP3 cf F x) (effP3 cg F x) + 1)
            * (F + 1) ^ (max (effP3 cf F x) (effP3 cg F x) + 1)
            * (Nat.sqrt F + 2) ^ (max (effP3 cf F x) (effP3 cg F x) + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1 + codeSize cf + codeSize cg)
          * (F + 2) ^ (max (effR3 cf F x) (effR3 cg F x) + max (effP3 cf F x) (effP3 cg F x) + 1)
          * (F + 1) ^ (max (effP3 cf F x) (effP3 cg F x) + 1)
          * (Nat.sqrt F + 2) ^ (max (effP3 cf F x) (effP3 cg F x) + 1) := by ring
  | comp cf cg ihf ihg =>
    intro F x hx
    have hXg : ΨU3 cg F x ≤ codeSize cg
        * (F + 2) ^ (effR3 (.comp cf cg) F x + effP3 (.comp cf cg) F x + 1)
        * (F + 1) ^ (effP3 (.comp cf cg) F x + 1)
        * (Nat.sqrt F + 2) ^ (effP3 (.comp cf cg) F x + 1) := by
      refine le_trans (ihg F x hx) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (by rw [effR3_comp_eq, effP3_comp_eq]; omega)
      · exact Nat.pow_le_pow_right (by omega)
          (by rw [effP3_comp_eq]; omega)
      · exact Nat.pow_le_pow_right (by omega)
          (by rw [effP3_comp_eq]; omega)
    have hXf : ΨU3 cf F (min (out0Val cg x F) F) ≤ codeSize cf
        * (F + 2) ^ (effR3 (.comp cf cg) F x + effP3 (.comp cf cg) F x + 1)
        * (F + 1) ^ (effP3 (.comp cf cg) F x + 1)
        * (Nat.sqrt F + 2) ^ (effP3 (.comp cf cg) F x + 1) := by
      refine le_trans (ihf F _ (Nat.min_le_right _ _)) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega)
          (by rw [effR3_comp_eq, effP3_comp_eq]; omega)
      · exact Nat.pow_le_pow_right (by omega)
          (by rw [effP3_comp_eq]; omega)
      · exact Nat.pow_le_pow_right (by omega)
          (by rw [effP3_comp_eq]; omega)
    rw [ΨU3_comp_eq]
    have hsize : codeSize (.comp cf cg) = 1 + codeSize cf + codeSize cg := rfl
    rw [hsize]
    calc ΨU3 cg F x + ΨU3 cf F (min (out0Val cg x F) F)
        ≤ codeSize cg * (F + 2) ^ (effR3 (.comp cf cg) F x + effP3 (.comp cf cg) F x + 1)
            * (F + 1) ^ (effP3 (.comp cf cg) F x + 1)
            * (Nat.sqrt F + 2) ^ (effP3 (.comp cf cg) F x + 1)
          + codeSize cf * (F + 2) ^ (effR3 (.comp cf cg) F x + effP3 (.comp cf cg) F x + 1)
            * (F + 1) ^ (effP3 (.comp cf cg) F x + 1)
            * (Nat.sqrt F + 2) ^ (effP3 (.comp cf cg) F x + 1) :=
          Nat.add_le_add hXg hXf
      _ = (codeSize cf + codeSize cg)
          * ((F + 2) ^ (effR3 (.comp cf cg) F x + effP3 (.comp cf cg) F x + 1)
            * (F + 1) ^ (effP3 (.comp cf cg) F x + 1)
            * (Nat.sqrt F + 2) ^ (effP3 (.comp cf cg) F x + 1)) := by ring
      _ ≤ (1 + codeSize cf + codeSize cg)
          * ((F + 2) ^ (effR3 (.comp cf cg) F x + effP3 (.comp cf cg) F x + 1)
            * (F + 1) ^ (effP3 (.comp cf cg) F x + 1)
            * (Nat.sqrt F + 2) ^ (effP3 (.comp cf cg) F x + 1)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1 + codeSize cf + codeSize cg)
          * (F + 2) ^ (effR3 (.comp cf cg) F x + effP3 (.comp cf cg) F x + 1)
          * (F + 1) ^ (effP3 (.comp cf cg) F x + 1)
          * (Nat.sqrt F + 2) ^ (effP3 (.comp cf cg) F x + 1) := by ring
  | prec cf cg ihf ihg =>
    intro F x hx
    have hfst : x.unpair.1 ≤ F :=
      le_trans (le_trans (fst_unpair_le_sqrt_local x) (Nat.sqrt_le_sqrt hx))
        (Nat.sqrt_le_self F)
    have hsize : codeSize (.prec cf cg) = 1 + codeSize cf + codeSize cg := rfl
    by_cases hsnd : x.unpair.2 = 0
    · rw [ΨU3_prec_eq, effR3_prec_eq, effP3_prec_eq, if_pos hsnd, if_pos hsnd, hsize]
      refine le_trans (ihf F x.unpair.1 hfst) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
      · omega
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
    · have hsndle : x.unpair.2 ≤ Nat.sqrt F :=
        le_trans (snd_unpair_le_sqrt_local x) (Nat.sqrt_le_sqrt hx)
      have hP1cf : ΨU3 cf F x.unpair.1 ≤ codeSize (.prec cf cg)
          * (F + 2) ^ (max (effR3 cf F x.unpair.1) (rankR cg)
            + (1 + max (effP3 cf F x.unpair.1) (rankP cg)))
          * (F + 1) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg))
          * (Nat.sqrt F + 2) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg)) := by
        refine le_trans (ihf F x.unpair.1 hfst) ?_
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
        · rw [hsize]; omega
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact Nat.pow_le_pow_right (by omega) (by omega)
      have hP1cg : ΨU2 cg F ≤ codeSize (.prec cf cg)
          * (F + 2) ^ (max (effR3 cf F x.unpair.1) (rankR cg)
            + (1 + max (effP3 cf F x.unpair.1) (rankP cg)))
          * (F + 1) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg))
          * (Nat.sqrt F + 2) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg)) := by
        refine le_trans (ΨU2_le_closed cg F) ?_
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
        · rw [hsize]; omega
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact Nat.pow_le_pow_right (by omega) (by omega)
        · exact Nat.pow_le_pow_right (by omega) (by omega)
      have hsum : EBSumOfC (fun j => ΨU3 cg F
            (min (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
            (x.unpair.2 - 1)
          ≤ x.unpair.2 * ΨU2 cg F := by
        have h1 := EBSumOfC_le (g := fun j => ΨU3 cg F
            (min (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
          (B := x.unpair.2 - 1) (M := ΨU2 cg F)
          (fun j _ => ΨU3_le_ΨU2 cg F _ (Nat.min_le_right _ _))
        have h2 : x.unpair.2 - 1 + 1 = x.unpair.2 := by omega
        rwa [h2] at h1
      rw [ΨU3_prec_eq, effR3_prec_eq, effP3_prec_eq, if_neg hsnd, if_neg hsnd, hsize]
      have hcoeff : 2 * x.unpair.2 + 1 ≤ (F + 2) * (F + 1) * (Nat.sqrt F + 2) := by
        have hsF : Nat.sqrt F ≤ F := Nat.sqrt_le_self F
        have hs2 : (Nat.sqrt F + 2) * (Nat.sqrt F + 2)
            ≤ (F + 2) * (F + 1) * (Nat.sqrt F + 2) :=
          calc (Nat.sqrt F + 2) * (Nat.sqrt F + 2)
              ≤ (F + 2) * (Nat.sqrt F + 2) :=
                Nat.mul_le_mul_right _ (by omega)
            _ ≤ ((F + 2) * (F + 1)) * (Nat.sqrt F + 2) :=
                Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
        have hexp : (Nat.sqrt F + 2) * (Nat.sqrt F + 2)
            = Nat.sqrt F * Nat.sqrt F + 4 * Nat.sqrt F + 4 := by ring
        omega
      calc (x.unpair.2 + 1) * ΨU3 cf F x.unpair.1
            + EBSumOfC (fun j => ΨU3 cg F
                (min (Nat.pair x.unpair.1
                  (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
                (x.unpair.2 - 1)
          ≤ (x.unpair.2 + 1) * (codeSize (.prec cf cg)
              * (F + 2) ^ (max (effR3 cf F x.unpair.1) (rankR cg)
                + (1 + max (effP3 cf F x.unpair.1) (rankP cg)))
              * (F + 1) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg))
              * (Nat.sqrt F + 2) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg)))
            + x.unpair.2 * (codeSize (.prec cf cg)
              * (F + 2) ^ (max (effR3 cf F x.unpair.1) (rankR cg)
                + (1 + max (effP3 cf F x.unpair.1) (rankP cg)))
              * (F + 1) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg))
              * (Nat.sqrt F + 2) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg))) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hP1cf)
              (le_trans hsum (Nat.mul_le_mul_left _ hP1cg))
        _ = (2 * x.unpair.2 + 1) * (codeSize (.prec cf cg)
              * (F + 2) ^ (max (effR3 cf F x.unpair.1) (rankR cg)
                + (1 + max (effP3 cf F x.unpair.1) (rankP cg)))
              * (F + 1) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg))
              * (Nat.sqrt F + 2) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg))) := by ring
        _ ≤ ((F + 2) * (F + 1) * (Nat.sqrt F + 2)) * (codeSize (.prec cf cg)
              * (F + 2) ^ (max (effR3 cf F x.unpair.1) (rankR cg)
                + (1 + max (effP3 cf F x.unpair.1) (rankP cg)))
              * (F + 1) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg))
              * (Nat.sqrt F + 2) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg))) :=
            Nat.mul_le_mul_right _ hcoeff
        _ = (1 + codeSize cf + codeSize cg)
            * (F + 2) ^ (max (effR3 cf F x.unpair.1) (rankR cg)
              + (1 + max (effP3 cf F x.unpair.1) (rankP cg)) + 1)
            * (F + 1) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg) + 1)
            * (Nat.sqrt F + 2) ^ (1 + max (effP3 cf F x.unpair.1) (rankP cg) + 1) := by
            rw [pow_succ, pow_succ, pow_succ, hsize]
            ring
  | rfind' cf ihf =>
    intro F x hx
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
      ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
    have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
    have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
    have hsize : codeSize (.rfind' cf) = 1 + codeSize cf := rfl
    have hterm : ∀ k, k ≤ stopIdx cf (Nat.pair a m) F →
        ΨU3 cf F (Nat.pair a (m + k)) ≤ codeSize cf
          * (F + 2) ^ (EmaxR3F effR3 cf F a m (stopIdx cf (Nat.pair a m) F)
            + EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)
          * (F + 1) ^ (EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)
          * (Nat.sqrt F + 2) ^ (EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1) := by
      intro k hk
      have hR := EmaxR3F_ge effR3 cf F a m (stopIdx cf (Nat.pair a m) F) k hk
      have hP := EmaxR3F_ge effP3 cf F a m (stopIdx cf (Nat.pair a m) F) k hk
      refine le_trans (ihf F _ (rfind_visited_le cf F a m k hk hx)) ?_
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
      · exact Nat.pow_le_pow_right (by omega) (by omega)
    rw [ΨU3_rfind_eq, effR3_rfind_eq, effP3_rfind_eq, hun1, hun2, hsize]
    have hAA : (F + 2)
        * (F + 2) ^ (EmaxR3F effR3 cf F a m (stopIdx cf (Nat.pair a m) F)
          + EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)
        = (F + 2) ^ (EmaxR3F effR3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1
          + EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1) := by
      rw [← pow_succ']
      congr 1
      ring
    calc EBSumOfC (fun k => ΨU3 cf F (Nat.pair a (m + k)))
          (stopIdx cf (Nat.pair a m) F)
        ≤ (stopIdx cf (Nat.pair a m) F + 1)
          * (codeSize cf
            * (F + 2) ^ (EmaxR3F effR3 cf F a m (stopIdx cf (Nat.pair a m) F)
              + EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)
            * (F + 1) ^ (EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)
            * (Nat.sqrt F + 2) ^ (EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)) :=
          EBSumOfC_le hterm
      _ ≤ (F + 2)
          * (codeSize cf
            * (F + 2) ^ (EmaxR3F effR3 cf F a m (stopIdx cf (Nat.pair a m) F)
              + EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)
            * (F + 1) ^ (EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)
            * (Nat.sqrt F + 2) ^ (EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)) :=
          Nat.mul_le_mul_right _
            (by have hh := stopIdx_le_sqrt_rfind cf (Nat.pair a m) F
                have hs := Nat.sqrt_le_self F
                omega)
      _ = codeSize cf
          * ((F + 2)
            * (F + 2) ^ (EmaxR3F effR3 cf F a m (stopIdx cf (Nat.pair a m) F)
              + EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1))
          * (F + 1) ^ (EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)
          * (Nat.sqrt F + 2) ^ (EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1) := by ring
      _ ≤ codeSize cf
          * (F + 2) ^ (EmaxR3F effR3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1
            + EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)
          * (F + 1) ^ (EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)
          * (Nat.sqrt F + 2) ^ (EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_of_eq hAA)) le_rfl) le_rfl
      _ ≤ (1 + codeSize cf)
          * (F + 2) ^ (EmaxR3F effR3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1
            + EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)
          * (F + 1) ^ (EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1)
          * (Nat.sqrt F + 2) ^ (EmaxR3F effP3 cf F a m (stopIdx cf (Nat.pair a m) F) + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) le_rfl) le_rfl

theorem ΨU3_K_bound (c : OCode) (F x : Nat) (hc : codeSize c ≤ F) (hx : x ≤ F) :
    ΨU3 c F x ≤ F * (F + 2) ^ (2 * F + 1) * (F + 1) ^ (F + 1)
      * (Nat.sqrt F + 2) ^ (F + 1) := by
  obtain ⟨hR, hP⟩ := eff3_le_size c F x
  refine le_trans (ΨU3_le_closed3 c F x hx) ?_
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hc ?_) ?_) ?_
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)

theorem altQ_lt_Phi3bound : ∀ d, 1 ≤ d →
    altQ d < (3 * d + 4) * ((3 * d + 4) + 2) ^ (2 * (3 * d + 4) + 1)
      * ((3 * d + 4) + 1) ^ ((3 * d + 4) + 1)
      * (Nat.sqrt (3 * d + 4) + 2) ^ ((3 * d + 4) + 1) := by
  intro d hd
  refine lt_of_lt_of_le (altQ_lt_Φeffbound d hd) ?_
  exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by omega) (by omega))



/-! ## EBT3: visited-input trajectory bound (loop_collapse_15)

`EBT3Step prev F` is EBexact2 (loop_11) with the prec
prev term gated at snd=0 (clause at snd=0 is exactly
`EBT3Step prev F cf (fst x)`, matching prec-at-snd-0
semantics), and rfind' terms taken from EBT2 (F+1)
(loop_14, fuel-monotone) over the actual stopIdx
range. Soundness `eval_empty_le_EBT3` is the EBexact2
proof (comp at actual out0Val via ihf, prec cg sum
over actual rounds via out0Val of the recursive prec,
rfind' via the shifted EBT2 sum auxiliary with
stopIdx_of_eval). `EBT3Step_mono_prev` holds at fixed
fuel (kernel); fuel monotonicity of EBT3 itself fails
in general by the EBexact2 out0Val obstruction, and
`EBT3 <= ΨU3` is NOT proved: the exact missing lemma
is ΨU3 fuel-monotonicity at prec prev terms
(ΨU3 cf F a <= ΨU3 cf (F+1) a fails at comp-headed cf
where the clamped out0Val input jumps between fuels).
ΨU3 (section above) is therefore used directly as a
cap definition in the tests, and actual tmCost bounds
route through EBT2/ΨUeff (loop_14). -/

def EBT3Step (prev : OCode → Nat → Nat) (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, _ => 0
  | .left, _ => 0
  | .right, _ => 0
  | .query, _ => 1
  | .pair cf cg, x => EBT3Step prev F cf x + EBT3Step prev F cg x
  | .comp cf cg, x => EBT3Step prev F cg x
      + EBT3Step prev F cf (out0Val cg x (F + 1))
  | .prec cf cg, x => if x.unpair.2 = 0 then EBT3Step prev F cf x.unpair.1
      else (x.unpair.2 + 1) * EBT3Step prev F cf x.unpair.1
        + EBSumOfC (fun j => EBT3Step prev F cg
            (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
            (x.unpair.2 - 1)
        + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))
  | .rfind' cf, x => EBSumOfC
      (fun k => EBT2 (F + 1) cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1))

def EBT3 : Nat → OCode → Nat → Nat
  | 0 => fun _ _ => 0
  | F + 1 => EBT3Step (EBT3 F) F

theorem EBT3_succ (F : Nat) (c : OCode) (x : Nat) :
    EBT3 (F + 1) c x = EBT3Step (EBT3 F) F c x := rfl

theorem EBT3Step_pair (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBT3Step prev F (.pair cf cg) x
      = EBT3Step prev F cf x + EBT3Step prev F cg x := rfl

theorem EBT3Step_comp (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBT3Step prev F (.comp cf cg) x = EBT3Step prev F cg x
      + EBT3Step prev F cf (out0Val cg x (F + 1)) := rfl

theorem EBT3Step_prec (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    EBT3Step prev F (.prec cf cg) x
      = if x.unpair.2 = 0 then EBT3Step prev F cf x.unpair.1
        else (x.unpair.2 + 1) * EBT3Step prev F cf x.unpair.1
          + EBSumOfC (fun j => EBT3Step prev F cg
              (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
              (x.unpair.2 - 1)
          + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)) := rfl

theorem EBT3Step_rfind (prev : OCode → Nat → Nat) (F : Nat) (cf : OCode) (x : Nat) :
    EBT3Step prev F (.rfind' cf) x
      = EBSumOfC (fun k => EBT2 (F + 1) cf
          (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x (F + 1)) := rfl

theorem EBT3Step_leaf (prev : OCode → Nat → Nat) (F : Nat) (x : Nat) :
    EBT3Step prev F .zero x = 0 ∧ EBT3Step prev F .succ x = 0 ∧
    EBT3Step prev F .left x = 0 ∧ EBT3Step prev F .right x = 0 ∧
    EBT3Step prev F .query x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem EBT3Step_mono_prev {f g : OCode → Nat → Nat}
    (hfg : ∀ c x, f c x ≤ g c x) (F : Nat) :
    ∀ (c : OCode) (x : Nat), EBT3Step f F c x ≤ EBT3Step g F c x := by
  intro c
  induction c with
  | zero => intro x; exact le_rfl
  | succ => intro x; exact le_rfl
  | left => intro x; exact le_rfl
  | right => intro x; exact le_rfl
  | query => intro x; exact le_rfl
  | pair cf cg ihf ihg =>
    intro x
    rw [EBT3Step_pair, EBT3Step_pair]
    exact Nat.add_le_add (ihf x) (ihg x)
  | comp cf cg ihf ihg =>
    intro x
    rw [EBT3Step_comp, EBT3Step_comp]
    exact Nat.add_le_add (ihg x) (ihf _)
  | prec cf cg ihf ihg =>
    intro x
    rw [EBT3Step_prec, EBT3Step_prec]
    by_cases hsnd : x.unpair.2 = 0
    · rw [if_pos hsnd, if_pos hsnd]
      exact ihf x.unpair.1
    · rw [if_neg hsnd, if_neg hsnd]
      refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
      · exact Nat.mul_le_mul_left _ (ihf x.unpair.1)
      · exact EBSumOfC_mono_f (fun j => ihg _) _
      · exact hfg (.prec cf cg) _
  | rfind' cf ihf =>
    intro x
    rw [EBT3Step_rfind, EBT3Step_rfind]


/-- EBT3 soundness auxiliary, transformed from the EBexact2 auxiliary
(loop_11): comp at actual out0Val, prec cg sum over actual rounds,
rfind' via the shifted EBT2 sum (EBT2 terms are fuel-monotone). -/
theorem eval_empty_le_EBT3_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ EBT3 G c x := by
  intro F
  induction F with
  | zero =>
    intro G hG c x y q h
    have hG0 : G = 0 := by omega
    subst hG0
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro G hG c
    by_cases hGF : G ≤ F
    · exact ihF G hGF c
    · have hGeq : G = F + 1 := by omega
      subst hGeq
      induction c with
      | zero =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).1]
              | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).2.1]
              | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).2.2.1]
              | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).2.2.2.1]
              | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).2.2.2.2]
      | pair cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
            | none => simp [OEvalnQ, hx, hf, hg] at h
            | some pg =>
              obtain ⟨yf, qf⟩ := pf
              obtain ⟨yg, qg⟩ := pg
              simp [OEvalnQ, hx, hf, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EBT3_succ, EBT3Step_pair]
              exact Nat.add_le_add (ihf x yf qf hf) (ihg x yg qg hg)
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hg] at h
          | some pg =>
            obtain ⟨yg, qg⟩ := pg
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
            | none => simp [OEvalnQ, hx, hg, hf] at h
            | some pf =>
              obtain ⟨yf, qf⟩ := pf
              simp [OEvalnQ, hx, hg, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [EBT3_succ, EBT3Step_comp]
              refine Nat.add_le_add (ihg x yg qg hg) ?_
              have hyg : yg = out0Val cg x (F + 1) :=
                out0Val_spec cg x (F + 1) yg qg hg
              have hcf := ihf yg yf qf hf
              rwa [hyg] at hcf
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        by_cases hx : Nat.pair a m ≤ F
        · cases m with
          | zero =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              simp [OEvalnQ, hx, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqb : qb ≤ EBT3Step (EBT3 F) F cf a := ihf a yf qb hf
              have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
              rw [EBT3_succ, EBT3Step_prec, hun1, hun2, if_pos rfl]
              exact hqb
          | succ m =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg)
                  (Nat.pair a m) with
              | none => simp [OEvalnQ, hx, hf, hrec] at h
              | some pr =>
                obtain ⟨i, qi⟩ := pr
                cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                    (Nat.pair a (Nat.pair m i)) with
                | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
                | some pg =>
                  obtain ⟨z, qz⟩ := pg
                  simp [OEvalnQ, hx, hf, hrec, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hqb : qb ≤ EBT3Step (EBT3 F) F cf a := ihf a yf qb hf
                  have hqi : qi ≤ EBT3 F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hqz1 : qz ≤ EBT3Step (EBT3 F) F cg
                      (Nat.pair a (Nat.pair m i)) := ihg _ z qz hg
                  have hseq : out0Val (.prec cf cg) (Nat.pair a m) F = i :=
                    (out0Val_spec (.prec cf cg) (Nat.pair a m) F i qi hrec).symm
                  have h1 : EBT3Step (EBT3 F) F cg
                        (Nat.pair a (Nat.pair m (out0Val (.prec cf cg) (Nat.pair a m) F)))
                      ≤ EBSumOfC (fun j => EBT3Step (EBT3 F) F cg
                          (Nat.pair a (Nat.pair j
                            (out0Val (.prec cf cg) (Nat.pair a j) F)))) m :=
                    le_EBSumOfC (g := fun j => EBT3Step (EBT3 F) F cg
                      (Nat.pair a (Nat.pair j
                        (out0Val (.prec cf cg) (Nat.pair a j) F)))) (le_refl m)
                  rw [hseq] at h1
                  have hqz : qz ≤ EBSumOfC (fun j => EBT3Step (EBT3 F) F cg
                        (Nat.pair a (Nat.pair j
                          (out0Val (.prec cf cg) (Nat.pair a j) F)))) m :=
                    le_trans hqz1 h1
                  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
                    rw [Nat.unpair_pair]
                  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
                    rw [Nat.unpair_pair]
                  rw [EBT3_succ, EBT3Step_prec, hun1, hun2,
                    if_neg (by omega : (m + 1) ≠ 0)]
                  have hsub1 : m + 1 - 1 = m := by omega
                  rw [hsub1]
                  have hm1 : EBT3Step (EBT3 F) F cf a
                      ≤ (m + 1 + 1) * EBT3Step (EBT3 F) F cf a :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  omega
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        have aux : ∀ (G : Nat), G ≤ F + 1 → ∀ (a m res qr : Nat),
            OEvalnQ (fun _ => false) G (.rfind' cf) (Nat.pair a m)
              = some (res, qr) →
            m ≤ res
              ∧ qr ≤ EBSumOfC (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                  (res - m) := by
          intro G
          induction G with
          | zero =>
            intro _ a m res qr h
            simp [OEvalnQ] at h
          | succ G ihG =>
            intro hG a m res qr h
            have hcfb : ∀ (z yv qv : Nat),
                OEvalnQ (fun _ => false) (G + 1) cf z = some (yv, qv) →
                qv ≤ EBT2 (F + 1) cf z := by
              intro z yv qv hz
              exact le_trans (eval_empty_le_EBT2 (G + 1) cf z yv qv hz)
                (EBT2_mono_le (by omega) cf z)
            by_cases hx2 : Nat.pair a m ≤ G
            · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
              | none => simp [OEvalnQ, hx2, hf] at h
              | some pf =>
                obtain ⟨yv, qx⟩ := pf
                have hqx := hcfb _ _ _ hf
                by_cases hy : yv = 0
                · simp [OEvalnQ, hx2, hf, hy] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨le_rfl, ?_⟩
                  have h0 : EBT2 (F + 1) cf (Nat.pair a (m + 0))
                      ≤ EBSumOfC (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                          (m - m) :=
                    le_EBSumOfC (g := fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                      (Nat.zero_le _)
                  rw [Nat.add_zero] at h0
                  exact le_trans hqx h0
                · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
                      (Nat.pair a (m + 1)) with
                  | none => simp [OEvalnQ, hx2, hf, hy, hrec] at h
                  | some pr =>
                    obtain ⟨res2, qr2⟩ := pr
                    simp [OEvalnQ, hx2, hf, hy, hrec] at h
                    obtain ⟨h1, h2⟩ := h
                    subst h1
                    rw [← h2]
                    obtain ⟨hmle, hqr⟩ :=
                      ihG (by omega) a (m + 1) res2 qr2 hrec
                    refine ⟨by omega, ?_⟩
                    have hsplit : EBSumOfC
                          (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                          (res2 - m)
                        = EBT2 (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) := by
                      have hB : res2 - m = (res2 - (m + 1)) + 1 := by omega
                      have hs := EBSumOfC_succ_split
                        (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                        (res2 - (m + 1))
                      rw [hB, hs]
                      show EBT2 (F + 1) cf (Nat.pair a (m + 0))
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + (k + 1)))) (res2 - (m + 1))
                        = EBT2 (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1))
                      have hcong : EBSumOfC
                            (fun k => EBT2 (F + 1) cf (Nat.pair a (m + (k + 1))))
                            (res2 - (m + 1))
                          = EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        EBSumOfC_congr (fun k _ => by
                          have hidx : m + (k + 1) = m + 1 + k := by ring
                          rw [hidx])
                      rw [hcong, show m + 0 = m from Nat.add_zero m]
                    calc qx + qr2
                        ≤ EBT2 (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        Nat.add_le_add hqx hqr
                      _ = EBSumOfC (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                            (res2 - m) := hsplit.symm
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
        have hstop : stopIdx cf (Nat.pair a m) (F + 1) = y - m := by
          have hh := stopIdx_of_eval cf (Nat.pair a m) y q (F + 1) h
          rwa [hun2] at hh
        rw [EBT3_succ, EBT3Step_rfind, hun1, hun2, hstop]
        exact hqr


theorem eval_empty_le_EBT3 (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ EBT3 F c x :=
  eval_empty_le_EBT3_aux F F le_rfl c x y q h

/-- Trajectory bound for tmCost on all inputs: failure
case charges 0 by definition of tmCost. -/
theorem tmCost_empty_le_EBT3 (F : Nat) (c : OCode) (x : Nat) :
    (tmCost (fun _ => false) F c x).2 ≤ EBT3 F c x := by
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he]
  | some p =>
    obtain ⟨y, q⟩ := p
    have h1 := eval_empty_le_EBT3 F c x y q he
    simp [tmCost, he]
    exact h1

/-! ## Loop_15 tests: rfindNest / precChain-under-comp

rfindNest: ΨU3 <= 1 directly (stopIdx=0 at every
level, kernel), while effR3 = k (the +1 count charge
per level in the closed form) and effP3 = 0 (kernel);
so ΨU3_le_closed3 is not sharp on the nest, the
direct ΨU3 recursion is. precChain-under-comp:
`comp (precChain d) succ` at 0: ΨU3 <= 3 and
effP3 <= 1 (visited cf input is 1, snd=1 gates one
prec level, then fst=0 gates the rest), against
loop_14 uniform effP = d (kernel contrast below).
EBT3 on precChain at pair 0 0 <= 1, on sqCode = 0,
on rfindNest <= 1 (all kernel). -/

theorem ΨU3_rfindNest_le : ∀ (k F x : Nat), ΨU3 (rfindNest k) F x ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro F x
    exact Nat.le_refl 1
  | succ k ih =>
    intro F x
    show ΨU3 (.rfind' (rfindNest k)) F x ≤ 1
    rw [ΨU3_rfind_eq, stopIdx_rfindNest_zero]
    show ΨU3 (rfindNest k) F (Nat.pair x.unpair.1 (x.unpair.2 + 0)) ≤ 1
    rw [Nat.add_zero, Nat.pair_unpair]
    exact ih F x

theorem eff3_rfindNest : ∀ (k F x : Nat),
    effR3 (rfindNest k) F x = k ∧ effP3 (rfindNest k) F x = 0 := by
  intro k
  induction k with
  | zero =>
    intro F x
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro F x
    constructor
    · show effR3 (.rfind' (rfindNest k)) F x = k + 1
      rw [effR3_rfind_eq, stopIdx_rfindNest_zero]
      show effR3 (rfindNest k) F (Nat.pair x.unpair.1 x.unpair.2) + 1 = k + 1
      rw [Nat.pair_unpair, (ih F x).1]
    · show effP3 (.rfind' (rfindNest k)) F x = 0
      rw [effP3_rfind_eq, stopIdx_rfindNest_zero]
      show effP3 (rfindNest k) F (Nat.pair x.unpair.1 x.unpair.2) = 0
      rw [Nat.pair_unpair]
      exact (ih F x).2

theorem ΨU3_precChain_zero : ∀ (d F : Nat), ΨU3 (precChain d) F 0 = 1 := by
  intro d
  induction d with
  | zero => intro F; rfl
  | succ d ih =>
    intro F
    have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
    have hun0 : (0 : Nat).unpair = (0, 0) := by
      rw [← hpair00]
      exact Nat.unpair_pair 0 0
    have hun1 : (0 : Nat).unpair.1 = 0 := by rw [hun0]
    have hun2 : (0 : Nat).unpair.2 = 0 := by rw [hun0]
    show ΨU3 (.prec (precChain d) .query) F 0 = 1
    rw [ΨU3_prec_eq, if_pos hun2, hun1]
    exact ih F

theorem ΨU3_precChain_one_le : ∀ (d F : Nat), ΨU3 (precChain d) F 1 ≤ 3 := by
  intro d
  induction d with
  | zero =>
    intro F
    exact (by norm_num : (1 : Nat) ≤ 3)
  | succ d ih =>
    intro F
    have hpair01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
    have hun0 : (1 : Nat).unpair = (0, 1) := by
      rw [← hpair01]
      exact Nat.unpair_pair 0 1
    have hun1 : (1 : Nat).unpair.1 = 0 := by rw [hun0]
    have hun2 : (1 : Nat).unpair.2 = 1 := by rw [hun0]
    show ΨU3 (.prec (precChain d) .query) F 1 ≤ 3
    rw [ΨU3_prec_eq, hun1, hun2, if_neg (by norm_num : (1 : Nat) ≠ 0),
      ΨU3_precChain_zero d F]
    have hsum : EBSumOfC (fun j => ΨU3 .query F
        (min (Nat.pair 0 (Nat.pair j
          (out0Val (.prec (precChain d) .query) (Nat.pair 0 j) F))) F))
        (1 - 1) = 1 := rfl
    rw [hsum]

theorem out0Val_succ_zero : ∀ F, out0Val .succ 0 (F + 1) = 1 := by
  intro F
  have h : OEvalnQ (fun _ => false) (F + 1) .succ 0 = some (1, 0) := by
    have hx : (0 : Nat) ≤ F := Nat.zero_le F
    simp [OEvalnQ, hx]
  rw [out0Val_eq_match, h]

theorem ΨU3_comp_precChain_succ_le : ∀ (d F : Nat),
    ΨU3 (.comp (precChain d) .succ) (F + 1) 0 ≤ 3 := by
  intro d F
  rw [ΨU3_comp_eq, out0Val_succ_zero, min_eq_left (by omega : (1 : Nat) ≤ F + 1)]
  have hs0 : ΨU3 .succ (F + 1) 0 = 0 := rfl
  rw [hs0, Nat.zero_add]
  exact ΨU3_precChain_one_le d (F + 1)

theorem effP3_precChain_zero : ∀ (d F : Nat), effP3 (precChain d) F 0 = 0 := by
  intro d
  induction d with
  | zero => intro F; rfl
  | succ d ih =>
    intro F
    have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
    have hun0 : (0 : Nat).unpair = (0, 0) := by
      rw [← hpair00]
      exact Nat.unpair_pair 0 0
    have hun1 : (0 : Nat).unpair.1 = 0 := by rw [hun0]
    have hun2 : (0 : Nat).unpair.2 = 0 := by rw [hun0]
    show effP3 (.prec (precChain d) .query) F 0 = 0
    rw [effP3_prec_eq, hun1, hun2, if_pos rfl, ih F]
    simp [rankP]

theorem effP3_precChain_one_le : ∀ (d F : Nat), effP3 (precChain d) F 1 ≤ 1 := by
  intro d
  induction d with
  | zero =>
    intro F
    exact Nat.zero_le _
  | succ d ih =>
    intro F
    have hpair01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
    have hun0 : (1 : Nat).unpair = (0, 1) := by
      rw [← hpair01]
      exact Nat.unpair_pair 0 1
    have hun1 : (1 : Nat).unpair.1 = 0 := by rw [hun0]
    have hun2 : (1 : Nat).unpair.2 = 1 := by rw [hun0]
    show effP3 (.prec (precChain d) .query) F 1 ≤ 1
    rw [effP3_prec_eq, hun1, hun2, if_neg (by norm_num : (1 : Nat) ≠ 0),
      effP3_precChain_zero d F]
    have hq : rankP (.query : OCode) = 0 := rfl
    rw [hq]
    simp

theorem effP3_comp_precChain_succ_le : ∀ (d F : Nat),
    effP3 (.comp (precChain d) .succ) (F + 1) 0 ≤ 1 := by
  intro d F
  rw [effP3_comp_eq, out0Val_succ_zero, min_eq_left (by omega : (1 : Nat) ≤ F + 1)]
  have hs0 : effP3 .succ (F + 1) 0 = 0 := rfl
  rw [hs0, Nat.zero_add]
  exact effP3_precChain_one_le d (F + 1)

theorem rankP_precChain : ∀ d, rankP (precChain d) = d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show rankP (.prec (precChain d) .query) = d + 1
    show max (rankP (precChain d)) (rankP .query) + 1 = d + 1
    rw [ih]
    have hq : rankP (.query : OCode) = 0 := rfl
    rw [hq]
    omega

theorem effP_comp_precChain_succ : ∀ (d x : Nat),
    effP (.comp (precChain d) .succ) x = d := by
  intro d x
  rw [effP_comp_eq, rankP_precChain]
  have hs0 : effP .succ x = 0 := rfl
  rw [hs0, Nat.zero_add]

theorem EBT3_precChain_zero_le : ∀ (F d : Nat), EBT3 F (precChain d) 0 ≤ 1 := by
  intro F
  induction F with
  | zero =>
    intro d
    exact Nat.zero_le _
  | succ F ihF =>
    intro d
    induction d with
    | zero =>
      show EBT3 (F + 1) .query 0 ≤ 1
      rw [EBT3_succ]
      exact le_of_eq (EBT3Step_leaf (EBT3 F) F 0).2.2.2.2
    | succ d ihd =>
      have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
      have hun0 : (0 : Nat).unpair = (0, 0) := by
        rw [← hpair00]
        exact Nat.unpair_pair 0 0
      have hun1 : (0 : Nat).unpair.1 = 0 := by rw [hun0]
      have hun2 : (0 : Nat).unpair.2 = 0 := by rw [hun0]
      show EBT3 (F + 1) (.prec (precChain d) .query) 0 ≤ 1
      rw [EBT3_succ, EBT3Step_prec, hun1, hun2, if_pos rfl]
      have h := ihd
      rw [EBT3_succ] at h
      exact h

theorem EBT3_precChain_pair0_le : ∀ (F d : Nat),
    EBT3 F (precChain d) (Nat.pair 0 0) ≤ 1 := by
  intro F d
  have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
  rw [hpair00]
  exact EBT3_precChain_zero_le F d

theorem EBT3_sqCode_zero : ∀ (k F : Nat), EBT3 F (sqCode k) 0 = 0 := by
  intro k
  induction k with
  | zero =>
    intro F
    cases F with
    | zero => rfl
    | succ F =>
      rw [EBT3_succ]
      exact (EBT3Step_leaf (EBT3 F) F 0).2.1
  | succ k ih =>
    intro F
    cases F with
    | zero => rfl
    | succ F =>
      show EBT3 (F + 1) (.comp (.pair .succ .succ) (sqCode k)) 0 = 0
      rw [EBT3_succ, EBT3Step_comp]
      have h1 : EBT3Step (EBT3 F) F (sqCode k) 0 = 0 := by
        rw [← EBT3_succ]
        exact ih (F + 1)
      have h2 : EBT3Step (EBT3 F) F (.pair .succ .succ)
          (out0Val (sqCode k) 0 (F + 1)) = 0 := by
        rw [EBT3Step_pair, (EBT3Step_leaf (EBT3 F) F _).2.1, Nat.add_zero]
      rw [h1, h2, Nat.add_zero]

theorem EBT3_rfindNest_le : ∀ (F k x : Nat), EBT3 F (rfindNest k) x ≤ 1 := by
  intro F k x
  cases F with
  | zero => exact Nat.zero_le _
  | succ F =>
    cases k with
    | zero =>
      show EBT3 (F + 1) .query x ≤ 1
      rw [EBT3_succ]
      exact le_of_eq (EBT3Step_leaf (EBT3 F) F x).2.2.2.2
    | succ k =>
      rw [EBT3_succ]
      show EBT3Step (EBT3 F) F (.rfind' (rfindNest k)) x ≤ 1
      rw [EBT3Step_rfind, stopIdx_rfindNest_zero]
      show EBT2 (F + 1) (rfindNest k) (Nat.pair x.unpair.1 (x.unpair.2 + 0)) ≤ 1
      exact EBT2_rfindNest_le (F + 1) k _

/-! ## Depth-3 kernel crossing (loop_collapse_15)

`eff3_depth3Code_le` (kernel): effR3 <= 1, effP3 <= T+2
for depth3Code T at every input/fuel (Emax over the
visited range bounded componentwise). `PsiU3_depth3_
bound` mirrors loop_14. `depth3_bound_lt_altQ`
(KERNEL): for T>=512 and F=2T^2+8T+16=codeSize
(depth3Code T) (loop_14 `codeSize_depth3Code`), the
bound form F*(F+2)^(T+4)*(F+1)^(T+3)*(sqrt F+2)^(T+3)
is < altQ ((F-4)/3): chain (F+2)^(3T+11) <= (T+4)^(9T+33)
<= 2^(T^2+4T) < 3^((F-4)/3) <= altQ, using
(F+2)<=(T+4)^3 (T>=6), (T+4)^9<=2^T (T>=512, induction
step (m+1)^9<=2m^9 for m>=516 via the binomial sum
<=511*m^8), and 2^19<3^12 with div/mod-19 decomposition.
Note codeSize (depth3Code T)=2T^2+8T+16 is never of
the form 3d+4 (mod 3 it is 2T^2+2T+1, values 1 or 2),
so the comparison fuel is d0=(F-4)/3 floor, stated
honestly. Corollaries: actual tmCost at (F,0) and
PsiU3 at (F,0) are both < altQ d0 for T>=512 (kernel,
via loop_14 tmCost_le_PsiUeff + PsiUeff_depth3_bound
for actual). No saturation from the depth-3 family. -/

theorem effR3_constCode_zero : ∀ (n F x : Nat), effR3 (constCode n) F x = 0 := by
  intro n
  induction n with
  | zero =>
    intro F x
    exact (effR3_leaf F x).1
  | succ n ih =>
    intro F x
    show effR3 (.comp .succ (constCode n)) F x = 0
    rw [effR3_comp_eq, ih, (effR3_leaf F _).2.1, Nat.add_zero]

theorem effP3_constCode_zero : ∀ (n F x : Nat), effP3 (constCode n) F x = 0 := by
  intro n
  induction n with
  | zero =>
    intro F x
    exact (effP3_leaf F x).1
  | succ n ih =>
    intro F x
    show effP3 (.comp .succ (constCode n)) F x = 0
    rw [effP3_comp_eq, ih, (effP3_leaf F _).2.1, Nat.add_zero]

theorem effR3_subFrom_zero : ∀ (T F x : Nat), effR3 (subFrom T) F x = 0 := by
  intro T
  induction T with
  | zero =>
    intro F x
    show effR3 (.prec .zero .zero) F x = 0
    rw [effR3_prec_eq, (effR3_leaf F _).1]
    simp [rankR]
  | succ T ih =>
    intro F x
    show effR3 (.prec (constCode (T + 1))
      (.comp (subFrom T) (.pair (constCode T) (.comp .left .right)))) F x = 0
    rw [effR3_prec_eq, effR3_constCode_zero]
    have hr : rankR (.comp (subFrom T)
        (.pair (constCode T) (.comp .left .right))) = 0 := by
      simp [rankR, rankR_subFrom_zero, rankR_constCode_zero]
    rw [hr]
    simp [rankR]

theorem effP3_subFrom_le : ∀ (T F x : Nat), effP3 (subFrom T) F x ≤ T + 1 := by
  intro T
  induction T with
  | zero =>
    intro F x
    show effP3 (.prec .zero .zero) F x ≤ 0 + 1
    rw [effP3_prec_eq, (effP3_leaf F _).1]
    have hq : rankP (.zero : OCode) = 0 := rfl
    rw [hq]
    split_ifs <;> omega
  | succ T ih =>
    intro F x
    show effP3 (.prec (constCode (T + 1))
      (.comp (subFrom T) (.pair (constCode T) (.comp .left .right)))) F x ≤ T + 1 + 1
    rw [effP3_prec_eq, effP3_constCode_zero]
    have hr : rankP (.comp (subFrom T)
        (.pair (constCode T) (.comp .left .right))) = T + 1 := by
      simp only [rankP, rankP_constCode_zero, rankP_subFrom_eq]
      omega
    rw [hr]
    split_ifs <;> omega

theorem effP3_prec_succ_queryTree_le : ∀ (F x : Nat),
    effP3 (.prec .succ (queryTree 3)) F x ≤ 1 := by
  intro F x
  rw [effP3_prec_eq, (effP3_leaf F _).2.1, rankP_queryTree_zero]
  split_ifs <;> omega

theorem effR3_prec_succ_queryTree_zero : ∀ (F x : Nat),
    effR3 (.prec .succ (queryTree 3)) F x = 0 := by
  intro F x
  rw [effR3_prec_eq, (effR3_leaf F _).2.1, rankR_queryTree_zero]
  omega

theorem eff3_depth3Code_le : ∀ (T F x : Nat),
    effR3 (depth3Code T) F x ≤ 1 ∧ effP3 (depth3Code T) F x ≤ T + 2 := by
  intro T F x
  have hqR : rankR (.query : OCode) = 0 := rfl
  have hqP : rankP (.query : OCode) = 0 := rfl
  constructor
  · show effR3 (.prec (.rfind' (.pair (subFrom T)
      (.prec .succ (queryTree 3)))) .query) F x ≤ 1
    rw [effR3_prec_eq, effR3_rfind_eq, hqR]
    have hEmax : EmaxR3F effR3 (.pair (subFrom T) (.prec .succ (queryTree 3)))
        F x.unpair.1.unpair.1 x.unpair.1.unpair.2
        (stopIdx (.pair (subFrom T) (.prec .succ (queryTree 3))) x.unpair.1 F) ≤ 0 :=
      EmaxR3F_le_of_all effR3 _ F x.unpair.1.unpair.1 x.unpair.1.unpair.2 _ 0
        (fun k _ => by
          simp [effR3_pair_eq, effR3_subFrom_zero, effR3_prec_succ_queryTree_zero])
    omega
  · show effP3 (.prec (.rfind' (.pair (subFrom T)
      (.prec .succ (queryTree 3)))) .query) F x ≤ T + 2
    rw [effP3_prec_eq, effP3_rfind_eq, hqP]
    have hEmax : EmaxR3F effP3 (.pair (subFrom T) (.prec .succ (queryTree 3)))
        F x.unpair.1.unpair.1 x.unpair.1.unpair.2
        (stopIdx (.pair (subFrom T) (.prec .succ (queryTree 3))) x.unpair.1 F) ≤ T + 1 := by
      refine EmaxR3F_le_of_all effP3 _ F x.unpair.1.unpair.1 x.unpair.1.unpair.2 _ (T + 1) ?_
      intro k _
      rw [effP3_pair_eq]
      have h1 := effP3_subFrom_le T F
        (Nat.pair x.unpair.1.unpair.1 (x.unpair.1.unpair.2 + k))
      have h2 := effP3_prec_succ_queryTree_le F
        (Nat.pair x.unpair.1.unpair.1 (x.unpair.1.unpair.2 + k))
      omega
    split_ifs <;> omega

theorem ΨU3_depth3_bound (T F x : Nat) (hx : x ≤ F)
    (hsz : codeSize (depth3Code T) ≤ F) :
    ΨU3 (depth3Code T) F x
      ≤ F * (F + 2) ^ (T + 4) * (F + 1) ^ (T + 3) * (Nat.sqrt F + 2) ^ (T + 3) := by
  obtain ⟨hR, hP⟩ := eff3_depth3Code_le T F x
  refine le_trans (ΨU3_le_closed3 (depth3Code T) F x hx) ?_
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsz ?_) ?_) ?_
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)

theorem pow9_le_two_pow : ∀ T, 512 ≤ T → (T + 4) ^ 9 ≤ 2 ^ T := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base =>
    calc (516 : Nat) ^ 9 ≤ (1024) ^ 9 := Nat.pow_le_pow_left (by norm_num) _
      _ = (2 ^ 10) ^ 9 := by norm_num
      _ = 2 ^ 90 := by rw [← pow_mul]
      _ ≤ 2 ^ 512 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  | succ m hm ih =>
    have hstep : ((m + 4) + 1) ^ 9 ≤ 2 * (m + 4) ^ 9 := by
      have hexp : ((m + 4) + 1) ^ 9 = (m + 4) ^ 9 + 9 * (m + 4) ^ 8
          + 36 * (m + 4) ^ 7 + 84 * (m + 4) ^ 6 + 126 * (m + 4) ^ 5
          + 126 * (m + 4) ^ 4 + 84 * (m + 4) ^ 3 + 36 * (m + 4) ^ 2
          + 9 * (m + 4) + 1 := by ring
      rw [hexp]
      have hm4 : 516 ≤ m + 4 := by omega
      have h8 : ∀ i, i ≤ 8 → (m + 4) ^ i ≤ (m + 4) ^ 8 :=
        fun i hi => Nat.pow_le_pow_right (by omega) hi
      have h7 := h8 7 (by norm_num)
      have h6 := h8 6 (by norm_num)
      have h5 := h8 5 (by norm_num)
      have h4 := h8 4 (by norm_num)
      have h3 := h8 3 (by norm_num)
      have h2 := h8 2 (by norm_num)
      have h1 : (m + 4) ≤ (m + 4) ^ 8 := by
        have hh := h8 1 (by norm_num)
        rwa [pow_one] at hh
      have h0 : (1 : Nat) ≤ (m + 4) ^ 8 := Nat.one_le_pow 8 _ (by omega)
      have h511 : 511 * (m + 4) ^ 8 ≤ (m + 4) ^ 9 := by
        calc 511 * (m + 4) ^ 8 ≤ (m + 4) * (m + 4) ^ 8 :=
              Nat.mul_le_mul_right _ (by omega)
          _ = (m + 4) ^ 9 := by rw [Nat.mul_comm, ← pow_succ]
      omega
    calc ((m + 1) + 4) ^ 9 = ((m + 4) + 1) ^ 9 := by
          congr 1
      _ ≤ 2 * (m + 4) ^ 9 := hstep
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (m + 1) := by rw [Nat.mul_comm, ← pow_succ]

theorem F2_le_cube : ∀ T, 6 ≤ T → 2 * T * T + 8 * T + 18 ≤ (T + 4) ^ 3 := by
  intro T hT
  induction T, hT using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsq : 4 * m + 12 ≤ 3 * (m + 4) ^ 2 := by
      have h1 : m ≤ m * m := by
        calc m ≤ m ^ 2 := Nat.le_self_pow (by norm_num) m
          _ = m * m := by rw [pow_two]
      have e2 : (m + 4) ^ 2 = m * m + 8 * m + 16 := by ring
      rw [e2]
      omega
    have e1 : ((m + 1) + 4) ^ 3
        = (m + 4) ^ 3 + 3 * (m + 4) ^ 2 + 3 * (m + 4) + 1 := by ring
    have e2 : 2 * (m + 1) * (m + 1) + 8 * (m + 1) + 18
        = (2 * m * m + 8 * m + 18) + (4 * m + 10) := by ring
    rw [e1, e2]
    omega

theorem depth3_bound_lt_altQ : ∀ (T F : Nat), 512 ≤ T → F = 2 * T * T + 8 * T + 16 →
    F * (F + 2) ^ (T + 4) * (F + 1) ^ (T + 3) * (Nat.sqrt F + 2) ^ (T + 3)
      < altQ ((F - 4) / 3) := by
  intro T F hT hF
  have hv : 1 ≤ 3 ^ (T * T + 4 * T) := Nat.one_le_pow _ _ (by norm_num)
  have hF2 : F + 2 ≤ (T + 4) ^ 3 := by
    have hh := F2_le_cube T (by omega)
    rw [hF]
    omega
  have hb1 : F * (F + 2) ^ (T + 4) * (F + 1) ^ (T + 3) * (Nat.sqrt F + 2) ^ (T + 3)
      ≤ (F + 2) ^ (3 * T + 11) := by
    calc F * (F + 2) ^ (T + 4) * (F + 1) ^ (T + 3) * (Nat.sqrt F + 2) ^ (T + 3)
        ≤ (F + 2) ^ 1 * (F + 2) ^ (T + 4) * (F + 2) ^ (T + 3) * (F + 2) ^ (T + 3) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul
              (Nat.mul_le_mul (by rw [pow_one]; omega) le_rfl)
              (Nat.pow_le_pow_left (by omega) _))
            (Nat.pow_le_pow_left
              (by have hs := Nat.sqrt_le_self F; omega) _)
      _ = (F + 2) ^ (3 * T + 11) := by
          simp only [← pow_add]
          congr 1
          ring
  have hb2 : (F + 2) ^ (3 * T + 11) ≤ 2 ^ (T * T + 4 * T) := by
    calc (F + 2) ^ (3 * T + 11) ≤ ((T + 4) ^ 3) ^ (3 * T + 11) :=
          Nat.pow_le_pow_left hF2 _
      _ = (T + 4) ^ (9 * T + 33) := by
          rw [← pow_mul]
          congr 1
          ring
      _ = ((T + 4) ^ 9) ^ (T + 3) * (T + 4) ^ 6 := by
          rw [show 9 * T + 33 = 9 * (T + 3) + 6 by ring, pow_add, pow_mul]
      _ ≤ (2 ^ T) ^ (T + 3) * 2 ^ T :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (pow9_le_two_pow T hT) _)
            (le_trans (Nat.pow_le_pow_right (by omega) (by norm_num))
              (pow9_le_two_pow T hT))
      _ = 2 ^ (T * T + 4 * T) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          ring
  have hb3 : 2 ^ (T * T + 4 * T) < 3 ^ ((F - 4) / 3) := by
    have hdecomp : T * T + 4 * T
        = 19 * ((T * T + 4 * T) / 19) + (T * T + 4 * T) % 19 := by omega
    have hr : (T * T + 4 * T) % 19 ≤ 18 := by
      have hh := Nat.mod_lt (T * T + 4 * T) (show 0 < 19 by norm_num)
      omega
    have hg : 512 * T ≤ T * T := Nat.mul_le_mul_right T hT
    have hs19 : 19 * ((T * T + 4 * T) / 19) ≤ T * T + 4 * T := Nat.mul_div_le _ _
    have hd3 : 2 * T * T + 8 * T + 16 - 4
        ≤ 3 * ((2 * T * T + 8 * T + 16 - 4) / 3) + 2 := by omega
    have hnum : 2 * T * T + 8 * T + 16 - 4 = 2 * (T * T) + 8 * T + 12 := by
      have e : 2 * T * T = 2 * (T * T) := by ring
      omega
    have hexp : 12 * ((T * T + 4 * T) / 19) + 13 ≤ (F - 4) / 3 := by
      rw [hF]
      omega
    have hlt : (3 : Nat) ^ (12 * ((T * T + 4 * T) / 19) + 12)
        < 3 ^ (12 * ((T * T + 4 * T) / 19) + 13) := by
      have hp : 0 < (3 : Nat) ^ (12 * ((T * T + 4 * T) / 19) + 12) :=
        Nat.pow_pos (by norm_num)
      have hle : (3 : Nat) ^ (12 * ((T * T + 4 * T) / 19) + 12)
          ≤ 3 ^ (12 * ((T * T + 4 * T) / 19) + 13) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have hne : (3 : Nat) ^ (12 * ((T * T + 4 * T) / 19) + 12)
          ≠ 3 ^ (12 * ((T * T + 4 * T) / 19) + 13) := by
        intro heq
        have e2 : (3 : Nat) ^ (12 * ((T * T + 4 * T) / 19) + 13)
            = 3 * 3 ^ (12 * ((T * T + 4 * T) / 19) + 12) := by
          rw [show 12 * ((T * T + 4 * T) / 19) + 13
            = (12 * ((T * T + 4 * T) / 19) + 12) + 1 by ring, pow_succ']
        omega
      exact lt_of_le_of_ne hle hne
    calc 2 ^ (T * T + 4 * T)
        = 2 ^ (19 * ((T * T + 4 * T) / 19)) * 2 ^ ((T * T + 4 * T) % 19) := by
          nth_rewrite 1 [hdecomp]
          rw [pow_add]
      _ ≤ 3 ^ (12 * ((T * T + 4 * T) / 19)) * 2 ^ 18 :=
          Nat.mul_le_mul
            (by calc 2 ^ (19 * ((T * T + 4 * T) / 19))
                  = (2 ^ 19) ^ ((T * T + 4 * T) / 19) := by rw [pow_mul]
                _ ≤ (3 ^ 12) ^ ((T * T + 4 * T) / 19) :=
                  Nat.pow_le_pow_left (by norm_num) _
                _ = 3 ^ (12 * ((T * T + 4 * T) / 19)) := by rw [← pow_mul])
            (Nat.pow_le_pow_right (by norm_num) hr)
      _ ≤ 3 ^ (12 * ((T * T + 4 * T) / 19)) * 3 ^ 12 :=
          Nat.mul_le_mul le_rfl (by norm_num)
      _ = 3 ^ (12 * ((T * T + 4 * T) / 19) + 12) := by rw [← pow_add]
      _ < 3 ^ (12 * ((T * T + 4 * T) / 19) + 13) := hlt
      _ ≤ 3 ^ ((F - 4) / 3) :=
          Nat.pow_le_pow_right (by norm_num) hexp
  have hb4 : 3 ^ ((F - 4) / 3) ≤ altQ ((F - 4) / 3) := by
    have h1 := altQ_eq ((F - 4) / 3)
    have hF1 : 1 ≤ (F - 4) / 3 := by
      have hnum2 : 2 * T * T + 8 * T + 16 - 4 = 2 * (T * T) + 8 * T + 12 := by
        have e : 2 * T * T = 2 * (T * T) := by ring
        omega
      have hg2 : T ≤ T * T := by
        calc T ≤ T ^ 2 := Nat.le_self_pow (by norm_num) T
          _ = T * T := by rw [pow_two]
      rw [hF]
      omega
    have hpos : 1 ≤ 3 ^ ((F - 4) / 3) := Nat.one_le_pow _ _ (by norm_num)
    omega
  exact lt_of_le_of_lt (le_trans hb1 hb2) (lt_of_lt_of_le hb3 hb4)

theorem depth3_actual_lt_altQ : ∀ T, 512 ≤ T →
    (tmCost (fun _ => false) (2 * T * T + 8 * T + 16) (depth3Code T) 0).2
      < altQ (((2 * T * T + 8 * T + 16) - 4) / 3) := by
  intro T hT
  refine lt_of_le_of_lt (tmCost_le_ΨUeff _ _ _ (Nat.zero_le _)) ?_
  refine lt_of_le_of_lt ?_
    (depth3_bound_lt_altQ T (2 * T * T + 8 * T + 16) hT rfl)
  exact ΨUeff_depth3_bound T _ _ (Nat.zero_le _) (by rw [codeSize_depth3Code])

theorem depth3_PsiU3_lt_altQ : ∀ T, 512 ≤ T →
    ΨU3 (depth3Code T) (2 * T * T + 8 * T + 16) 0
      < altQ (((2 * T * T + 8 * T + 16) - 4) / 3) := by
  intro T hT
  refine lt_of_le_of_lt ?_
    (depth3_bound_lt_altQ T (2 * T * T + 8 * T + 16) hT rfl)
  exact ΨU3_depth3_bound T _ _ (Nat.zero_le _) (by rw [codeSize_depth3Code])

theorem depth3_actual_bound_all : ∀ T,
    (tmCost (fun _ => false) (codeSize (depth3Code T)) (depth3Code T) 0).2
      ≤ codeSize (depth3Code T) * (codeSize (depth3Code T) + 2) ^ (T + 4)
        * (codeSize (depth3Code T) + 1) ^ (T + 3)
        * (Nat.sqrt (codeSize (depth3Code T)) + 2) ^ (T + 3) :=
  fun T => le_trans (tmCost_le_ΨUeff _ _ _ (Nat.zero_le _))
    (ΨUeff_depth3_bound T _ _ (Nat.zero_le _) (Nat.le_refl _))



/-! ## ΨU3m: max-prefix repair of ΨU3 (loop_collapse_16)

Diagnosis (probe, kernel #eval over small codes; see
`ΨU3_not_mono` below): ΨU3 fuel-monotonicity FAILS at
the comp term. Witness: c = comp (precChain 1) succ,
F=1, x=1: clamped cf input min (out0Val succ 1 1) 1
= 1 (eval fails at fuel 1, default output 1) with
snd 1 = 1, giving ΨU3 = 3; at F=2 the clamped input
is min (out0Val succ 1 2) 2 = 2 (eval succeeds) with
snd 2 = 0, giving ΨU3 = 1. The clamped visited input
jumps across the prec snd gate when cg suddenly
succeeds. Repair: `ΨU3m` is the max-prefix closure
of the ΨU3 step: `ΨU3step U F` is the ΨU3 clause with
subterms U (comp cf at min (out0Val cg x F) F, prec
cg at clamped guards, prec prev term U prec at fuel
F), and `ΨU3m (F+1) c x = max (ΨU3step (ΨU3m F) (F+1)
c x) (ΨU3m F c x)`, `ΨU3m 0 = ΨU3 · 0 ·`. Fuel
monotonicity is then by construction (tail max).
`Φ3form G c` is the closed-form bound shape
(size exponents); `ΨU3m_le_Phi3form_aux` proves
ΨU3m i c x <= Φ3form (F+1) c for i<=F, x<=F+2
(kernel; prec case via the snd-chain bound `hK`
inside, rfind' failure subterm via steps induction).
`ΨU3m_Kbound` + `altQ_lt_Phi3m_bound`: the resulting
Φ^exact3(K) closed form still exceeds altQ in
bound-form (kernel). -/

def ΨU3step (U : OCode → Nat → Nat → Nat) (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, _ => 0
  | .left, _ => 0
  | .right, _ => 0
  | .query, _ => 1
  | .pair cf cg, x => U cf F x + U cg F x
  | .comp cf cg, x => U cg F x + U cf F (min (out0Val cg x F) F)
  | .prec cf cg, x =>
      if x.unpair.2 = 0 then U cf F x.unpair.1
      else (x.unpair.2 + 1) * U cf F x.unpair.1
        + EBSumOfC (fun j => U cg F
            (min (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
            (x.unpair.2 - 1)
        + U (.prec cf cg) F (Nat.pair x.unpair.1 (x.unpair.2 - 1))
  | .rfind' cf, x => EBSumOfC
      (fun k => U cf F (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F)

def ΨU3m : Nat → OCode → Nat → Nat
  | 0, c, x => ΨU3 c 0 x
  | F + 1, c, x => max (ΨU3step (fun d _ y => ΨU3m F d y) (F + 1) c x) (ΨU3m F c x)

theorem ΨU3m_zero (c : OCode) (x : Nat) : ΨU3m 0 c x = ΨU3 c 0 x := rfl

theorem ΨU3m_succ (F : Nat) (c : OCode) (x : Nat) :
    ΨU3m (F + 1) c x
      = max (ΨU3step (fun d _ y => ΨU3m F d y) (F + 1) c x) (ΨU3m F c x) := rfl

theorem ΨU3m_mono_succ : ∀ (F : Nat) (c : OCode) (x : Nat),
    ΨU3m F c x ≤ ΨU3m (F + 1) c x := by
  intro F c x
  rw [ΨU3m_succ]
  exact Nat.le_max_right _ _

theorem ΨU3m_mono_le {F F' : Nat} (h : F ≤ F') (c : OCode) (x : Nat) :
    ΨU3m F c x ≤ ΨU3m F' c x := by
  induction F', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (ΨU3m_mono_succ m c x)

theorem ΨU3m_le_of_steps : ∀ (B : Nat) (i : Nat) (c : OCode) (x : Nat),
    ΨU3 c 0 x ≤ B →
    (∀ j, j < i → ΨU3step (fun d _ y => ΨU3m j d y) (j + 1) c x ≤ B) →
    ΨU3m i c x ≤ B := by
  intro B i
  induction i with
  | zero =>
    intro c x h0 _
    exact h0
  | succ i ih =>
    intro c x h0 hsteps
    rw [ΨU3m_succ]
    refine Nat.max_le.mpr ⟨?_, ?_⟩
    · exact hsteps i (Nat.lt_succ_self i)
    · exact ih c x h0 (fun j hj => hsteps j (by omega))

theorem ΨU3step_mono_U {U1 U2 : OCode → Nat → Nat → Nat}
    (h : ∀ c F x, U1 c F x ≤ U2 c F x) (F : Nat) :
    ∀ (c : OCode) (x : Nat), ΨU3step U1 F c x ≤ ΨU3step U2 F c x := by
  intro c
  induction c with
  | zero => intro x; exact le_rfl
  | succ => intro x; exact le_rfl
  | left => intro x; exact le_rfl
  | right => intro x; exact le_rfl
  | query => intro x; exact le_rfl
  | pair cf cg ihf ihg =>
    intro x
    show U1 cf F x + U1 cg F x ≤ U2 cf F x + U2 cg F x
    exact Nat.add_le_add (h cf F x) (h cg F x)
  | comp cf cg ihf ihg =>
    intro x
    show U1 cg F x + U1 cf F (min (out0Val cg x F) F)
      ≤ U2 cg F x + U2 cf F (min (out0Val cg x F) F)
    exact Nat.add_le_add (h cg F x) (h cf F _)
  | prec cf cg ihf ihg =>
    intro x
    show (if x.unpair.2 = 0 then U1 cf F x.unpair.1
        else (x.unpair.2 + 1) * U1 cf F x.unpair.1
          + EBSumOfC (fun j => U1 cg F
              (min (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
              (x.unpair.2 - 1)
          + U1 (.prec cf cg) F (Nat.pair x.unpair.1 (x.unpair.2 - 1)))
      ≤ (if x.unpair.2 = 0 then U2 cf F x.unpair.1
        else (x.unpair.2 + 1) * U2 cf F x.unpair.1
          + EBSumOfC (fun j => U2 cg F
              (min (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
              (x.unpair.2 - 1)
          + U2 (.prec cf cg) F (Nat.pair x.unpair.1 (x.unpair.2 - 1)))
    by_cases hsnd : x.unpair.2 = 0
    · rw [if_pos hsnd, if_pos hsnd]
      exact h cf F _
    · rw [if_neg hsnd, if_neg hsnd]
      refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
      · exact Nat.mul_le_mul_left _ (h cf F _)
      · exact EBSumOfC_mono_f (fun j => h cg F _) _
      · exact h (.prec cf cg) F _
  | rfind' cf ihf =>
    intro x
    show EBSumOfC (fun k => U1 cf F (Nat.pair x.unpair.1 (x.unpair.2 + k)))
        (stopIdx cf x F)
      ≤ EBSumOfC (fun k => U2 cf F (Nat.pair x.unpair.1 (x.unpair.2 + k)))
        (stopIdx cf x F)
    exact EBSumOfC_mono_f (fun k => h cf F _) _

/-- Closed-form bound shape for ΨU3m (size exponents). -/
def Φ3form (G : Nat) (c : OCode) : Nat :=
  codeSize c * (G + 2) ^ (2 * codeSize c + 1) * (G + 1) ^ (codeSize c + 1)
    * (Nat.sqrt G + 2) ^ (codeSize c + 1)

theorem Φ3form_mono {G G' : Nat} (h : G ≤ G') (c : OCode) :
    Φ3form G c ≤ Φ3form G' c := by
  unfold Φ3form
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_) ?_) ?_
  · exact Nat.pow_le_pow_left (by omega) _
  · exact Nat.pow_le_pow_left (by omega) _
  · exact Nat.pow_le_pow_left (by have hs := Nat.sqrt_le_sqrt h; omega) _

theorem Φ3form_mono_size {G : Nat} {c d : OCode} (h : codeSize c ≤ codeSize d) :
    Φ3form G c ≤ Φ3form G d := by
  unfold Φ3form
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h ?_) ?_) ?_
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)

theorem coeff_le_phi3 : ∀ (F m : Nat), m ≤ F + 2 →
    (m + 1) * (2 * m + 1) ≤ (F + 3) * (F + 2) * (Nat.sqrt (F + 1) + 2) := by
  intro F m hm
  have hs1 : (1 : Nat) ≤ Nat.sqrt (F + 1) := by
    have hh := Nat.sqrt_le_sqrt (show 1 ≤ F + 1 by omega)
    rwa [Nat.sqrt_one] at hh
  calc (m + 1) * (2 * m + 1) ≤ (F + 3) * (2 * F + 5) :=
        Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (F + 3) * ((F + 2) * (Nat.sqrt (F + 1) + 2)) := by
        refine Nat.mul_le_mul_left _ ?_
        calc 2 * F + 5 ≤ 3 * (F + 2) := by omega
          _ ≤ (F + 2) * (Nat.sqrt (F + 1) + 2) := by
              rw [Nat.mul_comm 3 (F + 2)]
              exact Nat.mul_le_mul_left _ (by omega)
    _ = (F + 3) * (F + 2) * (Nat.sqrt (F + 1) + 2) := by ring

theorem Φ3form_pair_add_le (G : Nat) (cf cg : OCode) :
    Φ3form G cf + Φ3form G cg ≤ Φ3form G (.pair cf cg) := by
  have hPmono : (G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
        * (G + 1) ^ (codeSize cf + codeSize cg + 1)
        * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)
      ≤ (G + 2) ^ (2 * (1 + codeSize cf + codeSize cg) + 1)
        * (G + 1) ^ (1 + codeSize cf + codeSize cg + 1)
        * (Nat.sqrt G + 2) ^ (1 + codeSize cf + codeSize cg + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega)))
      (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : Φ3form G cf ≤ codeSize cf
      * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
        * (G + 1) ^ (codeSize cf + codeSize cg + 1)
        * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) := by
    unfold Φ3form
    calc codeSize cf * (G + 2) ^ (2 * codeSize cf + 1)
          * (G + 1) ^ (codeSize cf + 1) * (Nat.sqrt G + 2) ^ (codeSize cf + 1)
        = codeSize cf * ((G + 2) ^ (2 * codeSize cf + 1)
          * (G + 1) ^ (codeSize cf + 1)
          * (Nat.sqrt G + 2) ^ (codeSize cf + 1)) := by ring
      _ ≤ codeSize cf * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
          * (G + 1) ^ (codeSize cf + codeSize cg + 1)
          * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_right (by omega) (by omega)))
            (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2 : Φ3form G cg ≤ codeSize cg
      * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
        * (G + 1) ^ (codeSize cf + codeSize cg + 1)
        * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) := by
    unfold Φ3form
    calc codeSize cg * (G + 2) ^ (2 * codeSize cg + 1)
          * (G + 1) ^ (codeSize cg + 1) * (Nat.sqrt G + 2) ^ (codeSize cg + 1)
        = codeSize cg * ((G + 2) ^ (2 * codeSize cg + 1)
          * (G + 1) ^ (codeSize cg + 1)
          * (Nat.sqrt G + 2) ^ (codeSize cg + 1)) := by ring
      _ ≤ codeSize cg * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
          * (G + 1) ^ (codeSize cf + codeSize cg + 1)
          * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_right (by omega) (by omega)))
            (Nat.pow_le_pow_right (by omega) (by omega)))
  calc Φ3form G cf + Φ3form G cg
      ≤ (codeSize cf + codeSize cg)
        * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
          * (G + 1) ^ (codeSize cf + codeSize cg + 1)
          * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) := by
        have e : codeSize cf * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
              * (G + 1) ^ (codeSize cf + codeSize cg + 1)
              * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1))
            + codeSize cg * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
              * (G + 1) ^ (codeSize cf + codeSize cg + 1)
              * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1))
            = (codeSize cf + codeSize cg)
              * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
                * (G + 1) ^ (codeSize cf + codeSize cg + 1)
                * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) := by ring
        rw [← e]
        exact Nat.add_le_add h1 h2
    _ ≤ (1 + codeSize cf + codeSize cg)
        * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
          * (G + 1) ^ (codeSize cf + codeSize cg + 1)
          * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ (1 + codeSize cf + codeSize cg)
        * ((G + 2) ^ (2 * (1 + codeSize cf + codeSize cg) + 1)
          * (G + 1) ^ (1 + codeSize cf + codeSize cg + 1)
          * (Nat.sqrt G + 2) ^ (1 + codeSize cf + codeSize cg + 1)) :=
        Nat.mul_le_mul_left _ hPmono
    _ = Φ3form G (.pair cf cg) := by
        unfold Φ3form
        simp only [codeSize]
        ring

theorem Φ3form_comp_add_le (G : Nat) (cf cg : OCode) :
    Φ3form G cf + Φ3form G cg ≤ Φ3form G (.comp cf cg) := by
  have hPmono : (G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
        * (G + 1) ^ (codeSize cf + codeSize cg + 1)
        * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)
      ≤ (G + 2) ^ (2 * (1 + codeSize cf + codeSize cg) + 1)
        * (G + 1) ^ (1 + codeSize cf + codeSize cg + 1)
        * (Nat.sqrt G + 2) ^ (1 + codeSize cf + codeSize cg + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_right (by omega) (by omega)))
      (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : Φ3form G cf ≤ codeSize cf
      * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
        * (G + 1) ^ (codeSize cf + codeSize cg + 1)
        * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) := by
    unfold Φ3form
    calc codeSize cf * (G + 2) ^ (2 * codeSize cf + 1)
          * (G + 1) ^ (codeSize cf + 1) * (Nat.sqrt G + 2) ^ (codeSize cf + 1)
        = codeSize cf * ((G + 2) ^ (2 * codeSize cf + 1)
          * (G + 1) ^ (codeSize cf + 1)
          * (Nat.sqrt G + 2) ^ (codeSize cf + 1)) := by ring
      _ ≤ codeSize cf * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
          * (G + 1) ^ (codeSize cf + codeSize cg + 1)
          * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_right (by omega) (by omega)))
            (Nat.pow_le_pow_right (by omega) (by omega)))
  have h2 : Φ3form G cg ≤ codeSize cg
      * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
        * (G + 1) ^ (codeSize cf + codeSize cg + 1)
        * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) := by
    unfold Φ3form
    calc codeSize cg * (G + 2) ^ (2 * codeSize cg + 1)
          * (G + 1) ^ (codeSize cg + 1) * (Nat.sqrt G + 2) ^ (codeSize cg + 1)
        = codeSize cg * ((G + 2) ^ (2 * codeSize cg + 1)
          * (G + 1) ^ (codeSize cg + 1)
          * (Nat.sqrt G + 2) ^ (codeSize cg + 1)) := by ring
      _ ≤ codeSize cg * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
          * (G + 1) ^ (codeSize cf + codeSize cg + 1)
          * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_right (by omega) (by omega)))
            (Nat.pow_le_pow_right (by omega) (by omega)))
  calc Φ3form G cf + Φ3form G cg
      ≤ (codeSize cf + codeSize cg)
        * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
          * (G + 1) ^ (codeSize cf + codeSize cg + 1)
          * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) := by
        have e : codeSize cf * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
              * (G + 1) ^ (codeSize cf + codeSize cg + 1)
              * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1))
            + codeSize cg * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
              * (G + 1) ^ (codeSize cf + codeSize cg + 1)
              * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1))
            = (codeSize cf + codeSize cg)
              * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
                * (G + 1) ^ (codeSize cf + codeSize cg + 1)
                * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) := by ring
        rw [← e]
        exact Nat.add_le_add h1 h2
    _ ≤ (1 + codeSize cf + codeSize cg)
        * ((G + 2) ^ (2 * (codeSize cf + codeSize cg) + 1)
          * (G + 1) ^ (codeSize cf + codeSize cg + 1)
          * (Nat.sqrt G + 2) ^ (codeSize cf + codeSize cg + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ (1 + codeSize cf + codeSize cg)
        * ((G + 2) ^ (2 * (1 + codeSize cf + codeSize cg) + 1)
          * (G + 1) ^ (1 + codeSize cf + codeSize cg + 1)
          * (Nat.sqrt G + 2) ^ (1 + codeSize cf + codeSize cg + 1)) :=
        Nat.mul_le_mul_left _ hPmono
    _ = Φ3form G (.comp cf cg) := by
        unfold Φ3form
        simp only [codeSize]
        ring

theorem ΨU3_zero_le_phi3form : ∀ (c : OCode) (F x : Nat), x ≤ F + 2 →
    ΨU3 c 0 x ≤ Φ3form (F + 1) c := by
  intro c
  induction c with
  | zero =>
    intro F x _
    exact Nat.zero_le _
  | succ =>
    intro F x _
    exact Nat.zero_le _
  | left =>
    intro F x _
    exact Nat.zero_le _
  | right =>
    intro F x _
    exact Nat.zero_le _
  | query =>
    intro F x _
    show (1 : Nat) ≤ Φ3form (F + 1) .query
    unfold Φ3form
    simp only [codeSize]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | pair cf cg ihf ihg =>
    intro F x hx
    rw [ΨU3_pair_eq]
    exact le_trans (Nat.add_le_add (ihf F x hx) (ihg F x hx))
      (Φ3form_pair_add_le (F + 1) cf cg)
  | comp cf cg ihf ihg =>
    intro F x hx
    rw [ΨU3_comp_eq]
    have hmin : min (out0Val cg x 0) 0 = 0 := Nat.min_eq_right (Nat.zero_le _)
    rw [hmin]
    have hswap : Φ3form (F + 1) cg + Φ3form (F + 1) cf
        ≤ Φ3form (F + 1) (.comp cf cg) := by
      rw [Nat.add_comm (Φ3form (F + 1) cg) (Φ3form (F + 1) cf)]
      exact Φ3form_comp_add_le (F + 1) cf cg
    exact le_trans (Nat.add_le_add (ihg F x hx) (ihf F 0 (by omega))) hswap
  | prec cf cg ihf ihg =>
    intro F x hx
    have hsqrtF2 : Nat.sqrt (F + 2) ≤ F + 2 := Nat.sqrt_le_self _
    have hfst : x.unpair.1 ≤ F + 2 :=
      le_trans (le_trans (fst_unpair_le_sqrt_local x) (Nat.sqrt_le_sqrt hx)) hsqrtF2
    have hsnd : x.unpair.2 ≤ F + 2 :=
      le_trans (le_trans (snd_unpair_le_sqrt_local x) (Nat.sqrt_le_sqrt hx)) hsqrtF2
    rw [ΨU3_prec_eq]
    by_cases hsnd0 : x.unpair.2 = 0
    · rw [if_pos hsnd0]
      exact le_trans (ihf F x.unpair.1 hfst)
        (Φ3form_mono_size (by simp only [codeSize]; omega))
    · rw [if_neg hsnd0]
      have hP1cf : Φ3form (F + 1) cf ≤ codeSize (.prec cf cg)
          * ((F + 1) + 2) ^ (2 * codeSize (.prec cf cg))
          * ((F + 1) + 1) ^ (codeSize (.prec cf cg))
          * (Nat.sqrt (F + 1) + 2) ^ (codeSize (.prec cf cg)) := by
        unfold Φ3form
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
        · simp only [codeSize]; omega
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
      have hP1cg : Φ3form (F + 1) cg ≤ codeSize (.prec cf cg)
          * ((F + 1) + 2) ^ (2 * codeSize (.prec cf cg))
          * ((F + 1) + 1) ^ (codeSize (.prec cf cg))
          * (Nat.sqrt (F + 1) + 2) ^ (codeSize (.prec cf cg)) := by
        unfold Φ3form
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
        · simp only [codeSize]; omega
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
      have hcf1 : ΨU3 cf 0 x.unpair.1 ≤ codeSize (.prec cf cg)
          * ((F + 1) + 2) ^ (2 * codeSize (.prec cf cg))
          * ((F + 1) + 1) ^ (codeSize (.prec cf cg))
          * (Nat.sqrt (F + 1) + 2) ^ (codeSize (.prec cf cg)) :=
        le_trans (ihf F x.unpair.1 hfst) hP1cf
      have hsum : EBSumOfC (fun j => ΨU3 cg 0
            (min (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) 0))) 0))
            (x.unpair.2 - 1)
          ≤ x.unpair.2 * (codeSize (.prec cf cg)
            * ((F + 1) + 2) ^ (2 * codeSize (.prec cf cg))
            * ((F + 1) + 1) ^ (codeSize (.prec cf cg))
            * (Nat.sqrt (F + 1) + 2) ^ (codeSize (.prec cf cg))) := by
        have h1 := EBSumOfC_le (g := fun j => ΨU3 cg 0
            (min (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) 0))) 0))
          (B := x.unpair.2 - 1)
          (M := codeSize (.prec cf cg)
            * ((F + 1) + 2) ^ (2 * codeSize (.prec cf cg))
            * ((F + 1) + 1) ^ (codeSize (.prec cf cg))
            * (Nat.sqrt (F + 1) + 2) ^ (codeSize (.prec cf cg)))
          (fun j _ => by
            rw [Nat.min_eq_right (Nat.zero_le _)]
            exact le_trans (ihg F 0 (by omega)) hP1cg)
        have h2 : x.unpair.2 - 1 + 1 = x.unpair.2 := by omega
        rwa [h2] at h1
      have hcoeff : 2 * x.unpair.2 + 1
          ≤ (F + 3) * (F + 2) * (Nat.sqrt (F + 1) + 2) := by
        calc 2 * x.unpair.2 + 1 ≤ (x.unpair.2 + 1) * (2 * x.unpair.2 + 1) :=
              Nat.le_mul_of_pos_left _ (by omega)
          _ ≤ (F + 3) * (F + 2) * (Nat.sqrt (F + 1) + 2) :=
              coeff_le_phi3 F x.unpair.2 hsnd
      calc (x.unpair.2 + 1) * ΨU3 cf 0 x.unpair.1
            + EBSumOfC (fun j => ΨU3 cg 0
                (min (Nat.pair x.unpair.1
                  (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) 0))) 0))
                (x.unpair.2 - 1)
          ≤ (x.unpair.2 + 1) * (codeSize (.prec cf cg)
              * ((F + 1) + 2) ^ (2 * codeSize (.prec cf cg))
              * ((F + 1) + 1) ^ (codeSize (.prec cf cg))
              * (Nat.sqrt (F + 1) + 2) ^ (codeSize (.prec cf cg)))
            + x.unpair.2 * (codeSize (.prec cf cg)
              * ((F + 1) + 2) ^ (2 * codeSize (.prec cf cg))
              * ((F + 1) + 1) ^ (codeSize (.prec cf cg))
              * (Nat.sqrt (F + 1) + 2) ^ (codeSize (.prec cf cg))) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ hcf1) hsum
        _ = (2 * x.unpair.2 + 1) * (codeSize (.prec cf cg)
              * ((F + 1) + 2) ^ (2 * codeSize (.prec cf cg))
              * ((F + 1) + 1) ^ (codeSize (.prec cf cg))
              * (Nat.sqrt (F + 1) + 2) ^ (codeSize (.prec cf cg))) := by ring
        _ ≤ ((F + 3) * (F + 2) * (Nat.sqrt (F + 1) + 2)) * (codeSize (.prec cf cg)
              * ((F + 1) + 2) ^ (2 * codeSize (.prec cf cg))
              * ((F + 1) + 1) ^ (codeSize (.prec cf cg))
              * (Nat.sqrt (F + 1) + 2) ^ (codeSize (.prec cf cg))) :=
            Nat.mul_le_mul_right _ hcoeff
        _ = Φ3form (F + 1) (.prec cf cg) := by
            unfold Φ3form
            simp only [codeSize]
            rw [pow_succ, pow_succ, pow_succ]
            ring
  | rfind' cf ihf =>
    intro F x hx
    have hstop0 : stopIdx cf x 0 = 0 := by simp [stopIdx, OEvalnQ]
    rw [ΨU3_rfind_eq, hstop0]
    show ΨU3 cf 0 (Nat.pair x.unpair.1 x.unpair.2)
      ≤ Φ3form (F + 1) (.rfind' cf)
    rw [Nat.pair_unpair]
    exact le_trans (ihf F x hx)
      (Φ3form_mono_size (by simp only [codeSize]; omega))



theorem ΨU3step_pair (U : OCode → Nat → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    ΨU3step U F (.pair cf cg) x = U cf F x + U cg F x := rfl

theorem ΨU3step_comp (U : OCode → Nat → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    ΨU3step U F (.comp cf cg) x
      = U cg F x + U cf F (min (out0Val cg x F) F) := rfl

theorem ΨU3step_prec (U : OCode → Nat → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    ΨU3step U F (.prec cf cg) x
      = if x.unpair.2 = 0 then U cf F x.unpair.1
        else (x.unpair.2 + 1) * U cf F x.unpair.1
          + EBSumOfC (fun j => U cg F
              (min (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
              (x.unpair.2 - 1)
          + U (.prec cf cg) F (Nat.pair x.unpair.1 (x.unpair.2 - 1)) := rfl

theorem ΨU3step_rfind (U : OCode → Nat → Nat → Nat) (F : Nat) (cf : OCode) (x : Nat) :
    ΨU3step U F (.rfind' cf) x = EBSumOfC
      (fun k => U cf F (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F) := rfl

theorem ΨU3m_le_phi3form_aux : ∀ F, ∀ i, i ≤ F → ∀ (c : OCode) (x : Nat),
    x ≤ F + 2 → ΨU3m i c x ≤ Φ3form (F + 1) c := by
  intro F
  induction F with
  | zero =>
    intro i hi c x hx
    have hi0 : i = 0 := by omega
    subst hi0
    exact ΨU3_zero_le_phi3form c 0 x hx
  | succ F ihF =>
    have hsqrtF3 : Nat.sqrt (F + 3) ≤ F + 2 := by
      by_contra hc
      push_neg at hc
      have h1 : (F + 3) * (F + 3)
          ≤ Nat.sqrt (F + 3) * Nat.sqrt (F + 3) := Nat.mul_le_mul hc hc
      have h2 : Nat.sqrt (F + 3) * Nat.sqrt (F + 3) ≤ F + 3 :=
        Nat.sqrt_le _
      nlinarith [Nat.zero_le (F * F)]
    have hS : ∀ k, 1 ≤ k → k ≤ F + 1 → ∀ (c : OCode) (x : Nat), x ≤ F + 3 →
        ΨU3step (fun d _ y => ΨU3m (k - 1) d y) k c x ≤ Φ3form (F + 2) c := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k IHk =>
        intro hk1 hkF c x hx
        have hsub : ∀ (i : Nat), i < k → ∀ (d : OCode) (y : Nat), y ≤ F + 3 →
            ΨU3m i d y ≤ Φ3form (F + 2) d := by
          intro i hi d y hy
          cases i with
          | zero => exact ΨU3_zero_le_phi3form d (F + 1) y (by omega)
          | succ i =>
            refine ΨU3m_le_of_steps (Φ3form (F + 2) d) (i + 1) d y
              (ΨU3_zero_le_phi3form d (F + 1) y (by omega)) ?_
            intro j hj
            exact IHk (j + 1) (by omega) (by omega) (by omega) d y hy
        have hkle : k - 1 < k := by omega
        induction c with
        | zero => exact Nat.zero_le _
        | succ => exact Nat.zero_le _
        | left => exact Nat.zero_le _
        | right => exact Nat.zero_le _
        | query =>
          show (1 : Nat) ≤ Φ3form (F + 2) .query
          unfold Φ3form
          simp only [codeSize]
          exact Nat.one_le_iff_ne_zero.mpr (by positivity)
        | pair cf cg ihf ihg =>
          show ΨU3m (k - 1) cf x + ΨU3m (k - 1) cg x ≤ Φ3form (F + 2) (.pair cf cg)
          exact le_trans (Nat.add_le_add (hsub (k - 1) hkle cf x hx)
            (hsub (k - 1) hkle cg x hx)) (Φ3form_pair_add_le _ cf cg)
        | comp cf cg ihf ihg =>
          show ΨU3m (k - 1) cg x
            + ΨU3m (k - 1) cf (min (out0Val cg x k) k) ≤ Φ3form (F + 2) (.comp cf cg)
          have hswap : Φ3form (F + 2) cg + Φ3form (F + 2) cf
              ≤ Φ3form (F + 2) (.comp cf cg) := by
            rw [Nat.add_comm (Φ3form (F + 2) cg) (Φ3form (F + 2) cf)]
            exact Φ3form_comp_add_le _ cf cg
          exact le_trans (Nat.add_le_add (hsub (k - 1) hkle cg x hx)
            (hsub (k - 1) hkle cf _
              (by have hh := Nat.min_le_right (out0Val cg x k) k; omega))) hswap
        | prec cf cg ihf ihg =>
          obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
          have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
          have haF : a ≤ F + 2 := by
            have hh := fst_unpair_le_sqrt_local (Nat.pair a m)
            rw [hun1] at hh
            exact le_trans hh (le_trans (Nat.sqrt_le_sqrt hx) hsqrtF3)
          have hmF : m ≤ F + 2 := by
            have hh := snd_unpair_le_sqrt_local (Nat.pair a m)
            rw [hun2] at hh
            exact le_trans hh (le_trans (Nat.sqrt_le_sqrt hx) hsqrtF3)
          have hK : ∀ (N t mm : Nat) (a : Nat), t + mm = N → t < k →
              a ≤ F + 2 → mm ≤ F + 2 →
              ΨU3m t (.prec cf cg) (Nat.pair a mm)
                ≤ (mm + 1) * ((mm + 1) * Φ3form (F + 2) cf
                  + mm * Φ3form (F + 2) cg) := by
            intro N
            induction N using Nat.strong_induction_on with
            | _ N IHN =>
              intro t mm a hN ht ha hm
              have hun1a : (Nat.pair a mm).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2a : (Nat.pair a mm).unpair.2 = mm := by rw [Nat.unpair_pair]
              cases t with
              | zero =>
                show ΨU3 (.prec cf cg) 0 (Nat.pair a mm) ≤ _
                rw [ΨU3_prec_eq, hun1a, hun2a]
                by_cases hm0 : mm = 0
                · subst hm0
                  rw [if_pos rfl]
                  have h1 := ΨU3_zero_le_phi3form cf (F + 1) a (by omega)
                  simpa using h1
                · rw [if_neg hm0]
                  have hcf1 : ΨU3 cf 0 a ≤ Φ3form (F + 2) cf :=
                    ΨU3_zero_le_phi3form cf (F + 1) a (by omega)
                  have hsum : EBSumOfC (fun j => ΨU3 cg 0
                        (min (Nat.pair a
                          (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) 0))) 0))
                        (mm - 1)
                      ≤ mm * Φ3form (F + 2) cg := by
                    have h1 := EBSumOfC_le (g := fun j => ΨU3 cg 0
                        (min (Nat.pair a
                          (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) 0))) 0))
                      (B := mm - 1) (M := Φ3form (F + 2) cg)
                      (fun j _ => by
                        rw [Nat.min_eq_right (Nat.zero_le _)]
                        exact ΨU3_zero_le_phi3form cg (F + 1) 0 (by omega))
                    have h2 : mm - 1 + 1 = mm := by omega
                    rwa [h2] at h1
                  calc (mm + 1) * ΨU3 cf 0 a
                        + EBSumOfC (fun j => ΨU3 cg 0
                            (min (Nat.pair a
                              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) 0))) 0))
                            (mm - 1)
                      ≤ (mm + 1) * Φ3form (F + 2) cf + mm * Φ3form (F + 2) cg :=
                        Nat.add_le_add (Nat.mul_le_mul_left _ hcf1) hsum
                    _ ≤ (mm + 1) * ((mm + 1) * Φ3form (F + 2) cf
                        + mm * Φ3form (F + 2) cg) := by
                        have e1 : (mm + 1) * Φ3form (F + 2) cf
                            ≤ (mm + 1) * ((mm + 1) * Φ3form (F + 2) cf) :=
                          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
                        have e2 : mm * Φ3form (F + 2) cg
                            ≤ (mm + 1) * (mm * Φ3form (F + 2) cg) :=
                          Nat.le_mul_of_pos_left _ (by omega)
                        calc (mm + 1) * Φ3form (F + 2) cf + mm * Φ3form (F + 2) cg
                            ≤ (mm + 1) * ((mm + 1) * Φ3form (F + 2) cf)
                              + (mm + 1) * (mm * Φ3form (F + 2) cg) :=
                              Nat.add_le_add e1 e2
                          _ = (mm + 1) * ((mm + 1) * Φ3form (F + 2) cf
                              + mm * Φ3form (F + 2) cg) := by ring
              | succ t =>
                rw [ΨU3m_succ]
                refine Nat.max_le.mpr ⟨?_, ?_⟩
                · rw [ΨU3step_prec, hun1a, hun2a]
                  by_cases hm0 : mm = 0
                  · subst hm0
                    rw [if_pos rfl]
                    have h1 : ΨU3m t cf a ≤ Φ3form (F + 2) cf :=
                      hsub t (by omega) cf a (by omega)
                    simpa using h1
                  · obtain ⟨m', rfl⟩ : ∃ m', mm = m' + 1 := ⟨mm - 1, by omega⟩
                    rw [if_neg (by omega : ¬ ((m' + 1 : Nat) = 0))]
                    have hcf1 : ΨU3m t cf a ≤ Φ3form (F + 2) cf :=
                      hsub t (by omega) cf a (by omega)
                    have hsum : EBSumOfC (fun j => ΨU3m t cg
                          (min (Nat.pair a
                            (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) (t + 1)))) (t + 1)))
                          (m' + 1 - 1)
                        ≤ (m' + 1) * Φ3form (F + 2) cg := by
                      have h1 := EBSumOfC_le (g := fun j => ΨU3m t cg
                          (min (Nat.pair a
                            (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) (t + 1)))) (t + 1)))
                        (B := m' + 1 - 1) (M := Φ3form (F + 2) cg)
                        (fun j _ => hsub t (by omega) cg _
                          (by have hh := Nat.min_le_right (Nat.pair a (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) (t + 1)))) (t + 1); omega))
                      have h2 : m' + 1 - 1 + 1 = m' + 1 := by omega
                      rwa [h2] at h1
                    have hprev : ΨU3m t (.prec cf cg) (Nat.pair a m')
                        ≤ (m' + 1) * ((m' + 1) * Φ3form (F + 2) cf
                          + m' * Φ3form (F + 2) cg) :=
                      IHN (t + m') (by omega) t m' a rfl (by omega) (by omega) (by omega)
                    have hprev' : ΨU3m t (.prec cf cg) (Nat.pair a (m' + 1 - 1))
                        ≤ (m' + 1) * ((m' + 1) * Φ3form (F + 2) cf
                          + m' * Φ3form (F + 2) cg) := by
                      rw [show m' + 1 - 1 = m' by omega]
                      exact hprev
                    calc (m' + 1 + 1) * ΨU3m t cf a
                          + EBSumOfC (fun j => ΨU3m t cg
                              (min (Nat.pair a
                                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) (t + 1)))) (t + 1)))
                              (m' + 1 - 1)
                          + ΨU3m t (.prec cf cg) (Nat.pair a (m' + 1 - 1))
                        ≤ (m' + 1 + 1) * Φ3form (F + 2) cf
                          + (m' + 1) * Φ3form (F + 2) cg
                          + (m' + 1) * ((m' + 1) * Φ3form (F + 2) cf
                            + m' * Φ3form (F + 2) cg) :=
                          Nat.add_le_add
                            (Nat.add_le_add (Nat.mul_le_mul_left _ hcf1) hsum) hprev'
                      _ ≤ (m' + 1 + 1) * ((m' + 1 + 1) * Φ3form (F + 2) cf
                          + (m' + 1) * Φ3form (F + 2) cg) := by
                          have hprev2 : (m' + 1) * ((m' + 1) * Φ3form (F + 2) cf
                                + m' * Φ3form (F + 2) cg)
                              ≤ (m' + 1)
                                * ((m' + 1 + 1) * Φ3form (F + 2) cf
                                  + (m' + 1) * Φ3form (F + 2) cg) :=
                            Nat.mul_le_mul_left _
                              (Nat.add_le_add
                                (Nat.mul_le_mul (by omega) le_rfl)
                                (Nat.mul_le_mul (by omega) le_rfl))
                          calc (m' + 1 + 1) * Φ3form (F + 2) cf
                                + (m' + 1) * Φ3form (F + 2) cg
                                + (m' + 1) * ((m' + 1) * Φ3form (F + 2) cf
                                  + m' * Φ3form (F + 2) cg)
                              ≤ (m' + 1 + 1) * Φ3form (F + 2) cf
                                + (m' + 1) * Φ3form (F + 2) cg
                                + (m' + 1) * ((m' + 1 + 1) * Φ3form (F + 2) cf
                                  + (m' + 1) * Φ3form (F + 2) cg) :=
                                Nat.add_le_add_left hprev2 _
                            _ = (m' + 1 + 1) * ((m' + 1 + 1) * Φ3form (F + 2) cf
                                + (m' + 1) * Φ3form (F + 2) cg) := by ring
                · exact IHN (t + mm) (by omega) t mm a rfl (by omega) (by omega)
                    (by omega)
          rw [ΨU3step_prec, hun1, hun2]
          by_cases hm0 : m = 0
          · subst hm0
            rw [if_pos rfl]
            exact le_trans (hsub (k - 1) hkle cf a (by omega))
              (Φ3form_mono_size (by simp only [codeSize]; omega))
          · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            rw [if_neg (by omega : ¬ ((m' + 1 : Nat) = 0))]
            have hcf1 : ΨU3m (k - 1) cf a ≤ Φ3form (F + 2) cf :=
              hsub (k - 1) hkle cf a (by omega)
            have hsum : EBSumOfC (fun j => ΨU3m (k - 1) cg
                  (min (Nat.pair a
                    (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) k))) k))
                  (m' + 1 - 1)
                ≤ (m' + 1) * Φ3form (F + 2) cg := by
              have h1 := EBSumOfC_le (g := fun j => ΨU3m (k - 1) cg
                  (min (Nat.pair a
                    (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) k))) k))
                (B := m' + 1 - 1) (M := Φ3form (F + 2) cg)
                (fun j _ => hsub (k - 1) hkle cg _
                  (by have hh := Nat.min_le_right (Nat.pair a (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) k))) k; omega))
              have h2 : m' + 1 - 1 + 1 = m' + 1 := by omega
              rwa [h2] at h1
            have hprev : ΨU3m (k - 1) (.prec cf cg) (Nat.pair a m')
                ≤ (m' + 1) * ((m' + 1) * Φ3form (F + 2) cf
                  + m' * Φ3form (F + 2) cg) :=
              hK ((k - 1) + m') (k - 1) m' a rfl (by omega) (by omega) (by omega)
            have hprev' : ΨU3m (k - 1) (.prec cf cg) (Nat.pair a (m' + 1 - 1))
                ≤ (m' + 1) * ((m' + 1) * Φ3form (F + 2) cf
                  + m' * Φ3form (F + 2) cg) := by
              rw [show m' + 1 - 1 = m' by omega]
              exact hprev
            have hP1cf : Φ3form (F + 2) cf ≤ codeSize (.prec cf cg)
                * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)) := by
              unfold Φ3form
              refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
              · simp only [codeSize]; omega
              · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
              · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
              · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
            have hP1cg : Φ3form (F + 2) cg ≤ codeSize (.prec cf cg)
                * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)) := by
              unfold Φ3form
              refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
              · simp only [codeSize]; omega
              · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
              · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
              · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
            have hcoeff : (m' + 1 + 1) * (2 * (m' + 1) + 1)
                ≤ (F + 4) * (F + 3) * (Nat.sqrt (F + 2) + 2) := by
              have hs1 : (1 : Nat) ≤ Nat.sqrt (F + 2) := by
                have hh := Nat.sqrt_le_sqrt (show 1 ≤ F + 2 by omega)
                rwa [Nat.sqrt_one] at hh
              calc (m' + 1 + 1) * (2 * (m' + 1) + 1)
                  ≤ (F + 4) * (2 * F + 7) :=
                    Nat.mul_le_mul (by omega) (by omega)
                _ ≤ (F + 4) * ((F + 3) * (Nat.sqrt (F + 2) + 2)) := by
                    refine Nat.mul_le_mul_left _ ?_
                    calc 2 * F + 7 ≤ 3 * (F + 3) := by omega
                      _ ≤ (F + 3) * (Nat.sqrt (F + 2) + 2) := by
                          rw [Nat.mul_comm 3 (F + 3)]
                          exact Nat.mul_le_mul_left _ (by omega)
                _ = (F + 4) * (F + 3) * (Nat.sqrt (F + 2) + 2) := by ring
            calc (m' + 1 + 1) * ΨU3m (k - 1) cf a
                  + EBSumOfC (fun j => ΨU3m (k - 1) cg
                      (min (Nat.pair a
                        (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) k))) k))
                      (m' + 1 - 1)
                  + ΨU3m (k - 1) (.prec cf cg) (Nat.pair a (m' + 1 - 1))
                ≤ (m' + 1 + 1) * Φ3form (F + 2) cf
                  + (m' + 1) * Φ3form (F + 2) cg
                  + (m' + 1) * ((m' + 1) * Φ3form (F + 2) cf
                    + m' * Φ3form (F + 2) cg) :=
                  Nat.add_le_add
                    (Nat.add_le_add (Nat.mul_le_mul_left _ hcf1) hsum) hprev'
              _ ≤ (m' + 1 + 1) * (codeSize (.prec cf cg)
                    * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                    * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                    * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                  + (m' + 1) * (codeSize (.prec cf cg)
                    * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                    * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                    * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                  + (m' + 1) * ((m' + 1) * (codeSize (.prec cf cg)
                      * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                      * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                      * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                    + m' * (codeSize (.prec cf cg)
                      * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                      * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                      * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))) := by
                  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
                  · exact Nat.mul_le_mul_left _ hP1cf
                  · exact Nat.mul_le_mul_left _ hP1cg
                  · exact Nat.mul_le_mul_left _
                      (Nat.add_le_add (Nat.mul_le_mul_left _ hP1cf)
                        (Nat.mul_le_mul_left _ hP1cg))
              _ ≤ (m' + 1 + 1) * ((m' + 1 + 1) * (codeSize (.prec cf cg)
                    * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                    * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                    * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                  + (m' + 1) * (codeSize (.prec cf cg)
                    * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                    * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                    * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))) := by
                  have hprev2 : (m' + 1) * ((m' + 1) * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                      + m' * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg))))
                    ≤ (m' + 1) * ((m' + 1 + 1) * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                      + (m' + 1) * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))) :=
                    Nat.mul_le_mul_left _
                      (Nat.add_le_add
                        (Nat.mul_le_mul (by omega) le_rfl)
                        (Nat.mul_le_mul (by omega) le_rfl))
                  calc (m' + 1 + 1) * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                      + (m' + 1) * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                      + (m' + 1) * ((m' + 1) * (codeSize (.prec cf cg)
                          * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                          * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                          * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                        + m' * (codeSize (.prec cf cg)
                          * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                          * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                          * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg))))
                    ≤ (m' + 1 + 1) * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                      + (m' + 1) * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                      + (m' + 1) * ((m' + 1 + 1) * (codeSize (.prec cf cg)
                          * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                          * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                          * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                        + (m' + 1) * (codeSize (.prec cf cg)
                          * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                          * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                          * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))) :=
                      Nat.add_le_add_left hprev2 _
                  _ = (m' + 1 + 1) * ((m' + 1 + 1) * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                      + (m' + 1) * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))) := by ring
              _ ≤ ((F + 4) * (F + 3) * (Nat.sqrt (F + 2) + 2)) * (codeSize (.prec cf cg)
                    * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                    * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                    * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg))) := by
                  have e1 : (m' + 1 + 1) * ((m' + 1 + 1) * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
                      + (m' + 1) * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg))))
                    = ((m' + 1 + 1) * (2 * (m' + 1) + 1)) * (codeSize (.prec cf cg)
                        * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
                        * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
                        * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg))) := by ring
                  rw [e1]
                  exact Nat.mul_le_mul_right _ hcoeff
              _ = Φ3form (F + 2) (.prec cf cg) := by
                  unfold Φ3form
                  simp only [codeSize]
                  rw [pow_succ, pow_succ, pow_succ]
                  ring
        | rfind' cf ihf =>
          obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
          have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
          rw [ΨU3step_rfind, hun1, hun2]
          have hterm : ∀ j, j ≤ stopIdx cf (Nat.pair a m) k →
              ΨU3m (k - 1) cf (Nat.pair a (m + j)) ≤ Φ3form (F + 2) cf := by
            intro j hj
            cases hev : OEvalnQ (fun _ => false) k (.rfind' cf) (Nat.pair a m) with
            | none =>
              have hs0 : stopIdx cf (Nat.pair a m) k = 0 := by
                simp [stopIdx, hev]
              have hj0 : j = 0 := by omega
              subst hj0
              exact hsub (k - 1) hkle cf _ hx
            | some p =>
              obtain ⟨y, q⟩ := p
              have hmy : m ≤ y :=
                ((query_bound_aux (fun _ => false) k).2.2 cf a m y q hev).1
              have hstop : stopIdx cf (Nat.pair a m) k = y - m := by
                have hh := stopIdx_of_eval cf (Nat.pair a m) y q k hev
                rwa [hun2] at hh
              have hlt := rfind_step_inputs_lt k cf a m y q hev (m + j)
                (by omega) (by omega)
              exact hsub (k - 1) hkle cf _ (by omega)
          refine le_trans (EBSumOfC_le hterm) ?_
          have hP1 : Φ3form (F + 2) cf ≤ codeSize (.rfind' cf)
              * ((F + 2) + 2) ^ (2 * codeSize (.rfind' cf))
              * ((F + 2) + 1) ^ (codeSize (.rfind' cf))
              * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.rfind' cf)) := by
            unfold Φ3form
            refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
            · simp only [codeSize]; omega
            · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
            · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
            · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
          calc (stopIdx cf (Nat.pair a m) k + 1) * Φ3form (F + 2) cf
              ≤ (F + 4) * (codeSize (.rfind' cf)
                  * ((F + 2) + 2) ^ (2 * codeSize (.rfind' cf))
                  * ((F + 2) + 1) ^ (codeSize (.rfind' cf))
                  * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.rfind' cf))) :=
                Nat.mul_le_mul (by
                  have hh := stopIdx_le_sqrt_rfind cf (Nat.pair a m) k
                  have hs := Nat.sqrt_le_self k
                  omega) hP1
            _ ≤ ((F + 4) * (F + 3) * (Nat.sqrt (F + 2) + 2)) * (codeSize (.rfind' cf)
                  * ((F + 2) + 2) ^ (2 * codeSize (.rfind' cf))
                  * ((F + 2) + 1) ^ (codeSize (.rfind' cf))
                  * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.rfind' cf))) :=
                Nat.mul_le_mul_right _ (by
                  calc (F + 4) ≤ (F + 4) * (F + 3) :=
                        Nat.le_mul_of_pos_right _ (by omega)
                    _ ≤ ((F + 4) * (F + 3)) * (Nat.sqrt (F + 2) + 2) :=
                        Nat.le_mul_of_pos_right _ (by omega))
            _ = Φ3form (F + 2) (.rfind' cf) := by
                unfold Φ3form
                simp only [codeSize]
                rw [pow_succ, pow_succ, pow_succ]
                ring
    intro i hi c x hx
    refine ΨU3m_le_of_steps (Φ3form (F + 2) c) i c x ?_ ?_
    · exact ΨU3_zero_le_phi3form c (F + 1) x (by omega)
    · intro j hj
      exact hS (j + 1) (by omega) (by omega) c x (by omega)

theorem ΨU3m_le_phi3form (c : OCode) (F x : Nat) (hx : x ≤ F) :
    ΨU3m F c x ≤ Φ3form (F + 1) c :=
  ΨU3m_le_phi3form_aux F F (Nat.le_refl F) c x (by omega)

theorem ΨU3m_Kbound (c : OCode) (F x : Nat) (hc : codeSize c ≤ F) (hx : x ≤ F) :
    ΨU3m F c x ≤ (F + 1) * ((F + 1) + 2) ^ (2 * (F + 1) + 1)
      * ((F + 1) + 1) ^ ((F + 1) + 1) * (Nat.sqrt (F + 1) + 2) ^ ((F + 1) + 1) := by
  refine le_trans (ΨU3m_le_phi3form c F x hx) ?_
  unfold Φ3form
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
  · omega
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)

theorem altQ_lt_Phi3m_bound : ∀ d, 1 ≤ d →
    altQ d < (3 * d + 5) * ((3 * d + 5) + 2) ^ (2 * (3 * d + 5) + 1)
      * ((3 * d + 5) + 1) ^ ((3 * d + 5) + 1)
      * (Nat.sqrt (3 * d + 5) + 2) ^ ((3 * d + 5) + 1) := by
  intro d hd
  refine lt_of_lt_of_le (altQ_lt_Phi3bound d hd) ?_
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
  · omega
  · refine le_trans (Nat.pow_le_pow_left (show (3 * d + 4) + 2 ≤ (3 * d + 5) + 2 by omega) (2 * (3 * d + 4) + 1)) ?_
    exact Nat.pow_le_pow_right (show (1 : Nat) ≤ (3 * d + 5) + 2 by omega) (show 2 * (3 * d + 4) + 1 ≤ 2 * (3 * d + 5) + 1 by omega)
  · refine le_trans (Nat.pow_le_pow_left (show (3 * d + 4) + 1 ≤ (3 * d + 5) + 1 by omega) ((3 * d + 4) + 1)) ?_
    exact Nat.pow_le_pow_right (show (1 : Nat) ≤ (3 * d + 5) + 1 by omega) (show (3 * d + 4) + 1 ≤ (3 * d + 5) + 1 by omega)
  · refine le_trans (Nat.pow_le_pow_left (show Nat.sqrt (3 * d + 4) + 2 ≤ Nat.sqrt (3 * d + 5) + 2 by have hs := Nat.sqrt_le_sqrt (show 3 * d + 4 ≤ 3 * d + 5 by omega); omega) ((3 * d + 4) + 1)) ?_
    exact Nat.pow_le_pow_right (show (1 : Nat) ≤ Nat.sqrt (3 * d + 5) + 2 by omega) (show (3 * d + 4) + 1 ≤ (3 * d + 5) + 1 by omega)



/-! ## Loop_16 counterexamples and nest actuals

`ΨU3_not_mono` (KERNEL): ΨU3 fuel-monotonicity fails
at c = comp (precChain 1) succ, F=1, x=1: ΨU3 c 1 1
= 3 (clamped cf input min (out0Val succ 1 1) 1 = 1,
snd 1 = 1 gate open) but ΨU3 c 2 1 = 1 (clamped input
min (out0Val succ 1 2) 2 = 2, snd 2 = 0 gate closed):
the comp term's clamped visited input jumps across
the prec snd gate when succ suddenly succeeds.
`EBT3_not_le_ΨU3m` (KERNEL): EBT3 <= ΨU3m also fails,
at c = comp (precChain 2) succ, F=3, x=3: EBT3 = 13
> ΨU3m = 12 (prec cf term at fuel F vs ΨU3step
subterm at fuel F-1 through the wrapper; and comp
clamp). Precise terms named in each proof below.
nestInput d = iterated pair (nestInput (d-1)) 1:
EBT3/ΨU3m at (precChain d, nestInput d) are
<= 2*3^d - 1 (kernel bounded induction), hence
actual tmCost queries there are < altQ d0 at
product fuel K_d = (2d+1)(nestInput d + 1) for
d >= 2 (kernel): the precChain-nested crossing
family is GAP-side, no saturation from it. -/

theorem unpair_of_pair (a b v : Nat) (h : Nat.pair a b = v) :
    v.unpair.1 = a ∧ v.unpair.2 = b := by
  rw [← h, Nat.unpair_pair]
  exact ⟨rfl, rfl⟩

theorem out0Val_succ_fail : ∀ (x F : Nat), F ≤ x →
    out0Val .succ x F = x := by
  intro x F hFx
  rw [out0Val_eq_match]
  cases F with
  | zero => simp [OEvalnQ]
  | succ F =>
    have h : OEvalnQ (fun _ => false) (F + 1) .succ x = none := by
      by_cases hx : x ≤ F
      · exact absurd hx (by omega)
      · simp [OEvalnQ, hx]
    rw [h]

theorem out0Val_succ_one_two : out0Val .succ 1 2 = 2 := by
  have h : OEvalnQ (fun _ => false) 2 .succ 1 = some (2, 0) := by
    have hx : (1 : Nat) ≤ 1 := Nat.le_refl 1
    simp [OEvalnQ, hx]
  rw [out0Val_eq_match, h]

theorem ΨU3_chain1_one_one : ΨU3 (precChain 1) 1 1 = 3 := by
  have hpair01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
  have hun1 : (1 : Nat).unpair.1 = 0 := (unpair_of_pair 0 1 1 hpair01).1
  have hun2 : (1 : Nat).unpair.2 = 1 := (unpair_of_pair 0 1 1 hpair01).2
  have hq : ∀ F x, ΨU3 .query F x = 1 := fun F x => (ΨU3_leaf F x).2.2.2.2
  show ΨU3 (.prec .query .query) 1 1 = 3
  rw [ΨU3_prec_eq, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
  norm_num [hq, EBSumOfC]

theorem ΨU3_chain1_two_two : ΨU3 (precChain 1) 2 2 = 1 := by
  have hpair10 : Nat.pair 1 0 = 2 := by rw [pair_eq_local]; norm_num
  have hun1 : (2 : Nat).unpair.1 = 1 := (unpair_of_pair 1 0 2 hpair10).1
  have hun2 : (2 : Nat).unpair.2 = 0 := (unpair_of_pair 1 0 2 hpair10).2
  show ΨU3 (.prec .query .query) 2 2 = 1
  rw [ΨU3_prec_eq, hun1, hun2, if_pos rfl]
  exact (ΨU3_leaf 2 1).2.2.2.2

theorem ΨU3_comp_chain1_succ_one : ΨU3 (.comp (precChain 1) .succ) 1 1 = 3 := by
  rw [ΨU3_comp_eq, out0Val_succ_fail 1 1 (Nat.le_refl 1), min_eq_left (Nat.le_refl 1),
    (ΨU3_leaf 1 1).2.1, ΨU3_chain1_one_one]

theorem ΨU3_comp_chain1_succ_two : ΨU3 (.comp (precChain 1) .succ) 2 1 = 1 := by
  rw [ΨU3_comp_eq, out0Val_succ_one_two, min_eq_left (Nat.le_refl 2),
    (ΨU3_leaf 2 1).2.1, ΨU3_chain1_two_two]

/-- ΨU3 is NOT fuel-monotone: comp term at
F=1 vs F=2, x=1 (clamped visited input 1 -> 2
crosses snd gate 1 -> 0). -/
theorem ΨU3_not_mono : ¬ ∀ (c : OCode) (F x : Nat),
    ΨU3 c F x ≤ ΨU3 c (F + 1) x := by
  intro h
  have hh := h (.comp (precChain 1) .succ) 1 1
  rw [ΨU3_comp_chain1_succ_one, ΨU3_comp_chain1_succ_two] at hh
  norm_num at hh

theorem EBT3_chain1_zero : ∀ F, 1 ≤ F → EBT3 F (precChain 1) 0 = 1 := by
  intro F hF
  cases F with
  | zero => omega
  | succ F =>
    have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
    have hun1 : (0 : Nat).unpair.1 = 0 := (unpair_of_pair 0 0 0 hpair00).1
    have hun2 : (0 : Nat).unpair.2 = 0 := (unpair_of_pair 0 0 0 hpair00).2
    show EBT3 (F + 1) (.prec .query .query) 0 = 1
    rw [EBT3_succ, EBT3Step_prec, hun1, hun2, if_pos rfl]
    exact (EBT3Step_leaf (EBT3 F) F 0).2.2.2.2

theorem EBT3_chain1_one : ∀ F, 1 ≤ F → EBT3 (F + 1) (precChain 1) 1 = 4 := by
  intro F hF
  have hpair01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
  have hun1 : (1 : Nat).unpair.1 = 0 := (unpair_of_pair 0 1 1 hpair01).1
  have hun2 : (1 : Nat).unpair.2 = 1 := (unpair_of_pair 0 1 1 hpair01).2
  have hq : ∀ (prev : OCode → Nat → Nat) (x : Nat),
      EBT3Step prev F .query x = 1 :=
    fun prev x => (EBT3Step_leaf prev F x).2.2.2.2
  show EBT3 (F + 1) (.prec .query .query) 1 = 4
  rw [EBT3_succ, EBT3Step_prec, hun1, hun2,
    if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
  simp only [hq]
  show (1 + 1) * (1 : Nat) + 1 + EBT3 F (precChain 1) 0 = 4
  cases F with
  | zero => exact absurd hF (by norm_num)
  | succ F =>
    show (1 + 1) * (1 : Nat) + 1 + EBT3 (F + 1) (precChain 1) 0 = 4
    norm_num [EBT3_chain1_zero (F + 1) (by omega)]

theorem EBT3_chain2_two : EBT3 2 (precChain 2) 2 = 4 := by
  have hpair10 : Nat.pair 1 0 = 2 := by rw [pair_eq_local]; norm_num
  have hun1 : (2 : Nat).unpair.1 = 1 := (unpair_of_pair 1 0 2 hpair10).1
  have hun2 : (2 : Nat).unpair.2 = 0 := (unpair_of_pair 1 0 2 hpair10).2
  show EBT3 2 (.prec (precChain 1) .query) 2 = 4
  rw [EBT3_succ, EBT3Step_prec, hun1, hun2, if_pos rfl]
  exact EBT3_chain1_one 1 (by norm_num)

theorem EBT3_comp_chain2_succ_three : EBT3 3 (.comp (precChain 2) .succ) 3 = 13 := by
  have hpair11 : Nat.pair 1 1 = 3 := by rw [pair_eq_local]; norm_num
  have hun1 : (3 : Nat).unpair.1 = 1 := (unpair_of_pair 1 1 3 hpair11).1
  have hun2 : (3 : Nat).unpair.2 = 1 := (unpair_of_pair 1 1 3 hpair11).2
  have hq : ∀ (prev : OCode → Nat → Nat) (x : Nat),
      EBT3Step prev 2 .query x = 1 :=
    fun prev x => (EBT3Step_leaf prev 2 x).2.2.2.2
  rw [EBT3_succ, EBT3Step_comp, out0Val_succ_fail 3 3 (Nat.le_refl 3),
    (EBT3Step_leaf (EBT3 2) 2 3).2.1, Nat.zero_add]
  show EBT3Step (EBT3 2) 2 (.prec (precChain 1) .query) 3 = 13
  rw [EBT3Step_prec, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
  simp only [hq]
  have hcf1 : EBT3Step (EBT3 2) 2 (precChain 1) 1 = 4 := EBT3_chain1_one 2 (by norm_num)
  have hpair10 : Nat.pair 1 0 = 2 := by rw [pair_eq_local]; norm_num
  rw [hcf1]
  show (1 + 1) * (4 : Nat) + 1 + EBT3 2 (precChain 2) 2 = 13
  norm_num [EBT3_chain2_two]

theorem ΨU3m_query : ∀ (F x : Nat), ΨU3m F .query x = 1 := by
  intro F
  induction F with
  | zero =>
    intro x
    rw [ΨU3m_zero]
    exact (ΨU3_leaf 0 x).2.2.2.2
  | succ F ih =>
    intro x
    rw [ΨU3m_succ]
    show max (1 : Nat) (ΨU3m F .query x) = 1
    norm_num [ih]

theorem ΨU3m_succ_leaf : ∀ (F x : Nat), ΨU3m F .succ x = 0 := by
  intro F
  induction F with
  | zero =>
    intro x
    rw [ΨU3m_zero]
    exact (ΨU3_leaf 0 x).2.1
  | succ F ih =>
    intro x
    rw [ΨU3m_succ]
    show max (0 : Nat) (ΨU3m F .succ x) = 0
    norm_num [ih]

theorem ΨU3_chain1_zero_one : ΨU3 (precChain 1) 0 1 = 3 := by
  have hpair01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
  have hun1 : (1 : Nat).unpair.1 = 0 := (unpair_of_pair 0 1 1 hpair01).1
  have hun2 : (1 : Nat).unpair.2 = 1 := (unpair_of_pair 0 1 1 hpair01).2
  have hq : ∀ F x, ΨU3 .query F x = 1 := fun F x => (ΨU3_leaf F x).2.2.2.2
  show ΨU3 (.prec .query .query) 0 1 = 3
  rw [ΨU3_prec_eq, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
  norm_num [hq, EBSumOfC]

theorem ΨU3m_one_chain1_one : ΨU3m 1 (precChain 1) 1 = 4 := by
  have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
  have hpair01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
  have hun1 : (1 : Nat).unpair.1 = 0 := (unpair_of_pair 0 1 1 hpair01).1
  have hun2 : (1 : Nat).unpair.2 = 1 := (unpair_of_pair 0 1 1 hpair01).2
  have hstep : ΨU3step (fun d _ y => ΨU3m 0 d y) 1 (precChain 1) 1 = 4 := by
    show ΨU3step (fun d _ y => ΨU3m 0 d y) 1 (.prec .query .query) 1 = 4
    rw [ΨU3step_prec, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
    show (1 + 1) * ΨU3m 0 .query 0 + ΨU3m 0 .query
        (min (Nat.pair 0 (Nat.pair 0
          (out0Val (.prec .query .query) (Nat.pair 0 0) 1))) 1)
      + ΨU3m 0 (.prec .query .query) (Nat.pair 0 0) = 4
    norm_num [ΨU3m_query, ΨU3m_zero, hpair00, ΨU3_prec_eq,
      (ΨU3_leaf 0 0).2.2.2.2, hun1, hun2]
  rw [ΨU3m_succ, hstep, ΨU3m_zero, ΨU3_chain1_zero_one]
  norm_num

theorem ΨU3m_one_chain2_three : ΨU3m 1 (precChain 2) 3 = 10 := by
  have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
  have hpair10 : Nat.pair 1 0 = 2 := by rw [pair_eq_local]; norm_num
  have hpair11 : Nat.pair 1 1 = 3 := by rw [pair_eq_local]; norm_num
  have hun1 : (3 : Nat).unpair.1 = 1 := (unpair_of_pair 1 1 3 hpair11).1
  have hun2 : (3 : Nat).unpair.2 = 1 := (unpair_of_pair 1 1 3 hpair11).2
  have hstep : ΨU3step (fun d _ y => ΨU3m 0 d y) 1 (precChain 2) 3 = 10 := by
    show ΨU3step (fun d _ y => ΨU3m 0 d y) 1 (.prec (precChain 1) .query) 3 = 10
    rw [ΨU3step_prec, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
    show (1 + 1) * ΨU3m 0 (precChain 1) 1 + ΨU3m 0 .query
        (min (Nat.pair 1 (Nat.pair 0
          (out0Val (.prec (precChain 1) .query) (Nat.pair 1 0) 1))) 1)
      + ΨU3m 0 (.prec (precChain 1) .query) (Nat.pair 1 0) = 10
    rw [ΨU3m_query, ΨU3m_zero, ΨU3m_zero, ΨU3_chain1_zero_one, hpair10]
    have hun1' : (2 : Nat).unpair.1 = 1 := (unpair_of_pair 1 0 2 hpair10).1
    have hun2' : (2 : Nat).unpair.2 = 0 := (unpair_of_pair 1 0 2 hpair10).2
    norm_num [ΨU3_prec_eq, hun2', hun1', ΨU3_chain1_zero_one]
  rw [ΨU3m_succ, hstep]
  show max (10 : Nat) (ΨU3m 0 (precChain 2) 3) = 10
  rw [ΨU3m_zero]
  show max (10 : Nat) (ΨU3 (.prec (precChain 1) .query) 0 3) = 10
  rw [ΨU3_prec_eq, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0)),
    ΨU3_chain1_zero_one]
  have hq : ∀ F x, ΨU3 .query F x = 1 := fun F x => (ΨU3_leaf F x).2.2.2.2
  norm_num [hq, EBSumOfC]

theorem ΨU3m_two_chain2_two : ΨU3m 2 (precChain 2) 2 = 4 := by
  have hpair10 : Nat.pair 1 0 = 2 := by rw [pair_eq_local]; norm_num
  have hun1 : (2 : Nat).unpair.1 = 1 := (unpair_of_pair 1 0 2 hpair10).1
  have hun2 : (2 : Nat).unpair.2 = 0 := (unpair_of_pair 1 0 2 hpair10).2
  have hstep : ΨU3step (fun d _ y => ΨU3m 1 d y) 2 (precChain 2) 2 = 4 := by
    show ΨU3step (fun d _ y => ΨU3m 1 d y) 2 (.prec (precChain 1) .query) 2 = 4
    rw [ΨU3step_prec, hun1, hun2, if_pos rfl]
    show ΨU3m 1 (precChain 1) 1 = 4
    exact ΨU3m_one_chain1_one
  rw [ΨU3m_succ, hstep]
  show max (4 : Nat) (ΨU3m 1 (precChain 2) 2) = 4
  have hle : ΨU3m 1 (precChain 2) 2 ≤ 4 := by
    rw [ΨU3m_succ]
    show max (ΨU3step (fun d _ y => ΨU3m 0 d y) 1 (precChain 2) 2)
      (ΨU3m 0 (precChain 2) 2) ≤ 4
    refine Nat.max_le.mpr ⟨?_, ?_⟩
    · show ΨU3step (fun d _ y => ΨU3m 0 d y) 1 (.prec (precChain 1) .query) 2 ≤ 4
      rw [ΨU3step_prec, hun1, hun2, if_pos rfl]
      show ΨU3m 0 (precChain 1) 1 ≤ 4
      rw [ΨU3m_zero, ΨU3_chain1_zero_one]
      norm_num
    · rw [ΨU3m_zero]
      show ΨU3 (.prec (precChain 1) .query) 0 2 ≤ 4
      rw [ΨU3_prec_eq, hun1, hun2, if_pos rfl]
      show ΨU3 (precChain 1) 0 1 ≤ 4
      norm_num [ΨU3_chain1_zero_one]
  omega

theorem ΨU3m_one_chain2_two : ΨU3m 1 (precChain 2) 2 = 3 := by
  have hpair10 : Nat.pair 1 0 = 2 := by rw [pair_eq_local]; norm_num
  have hun1 : (2 : Nat).unpair.1 = 1 := (unpair_of_pair 1 0 2 hpair10).1
  have hun2 : (2 : Nat).unpair.2 = 0 := (unpair_of_pair 1 0 2 hpair10).2
  have hstep : ΨU3step (fun d _ y => ΨU3m 0 d y) 1 (precChain 2) 2 = 3 := by
    show ΨU3step (fun d _ y => ΨU3m 0 d y) 1 (.prec (precChain 1) .query) 2 = 3
    rw [ΨU3step_prec, hun1, hun2, if_pos rfl]
    show ΨU3m 0 (precChain 1) 1 = 3
    rw [ΨU3m_zero]
    exact ΨU3_chain1_zero_one
  rw [ΨU3m_succ, hstep]
  show max (3 : Nat) (ΨU3m 0 (precChain 2) 2) = 3
  rw [ΨU3m_zero]
  show max (3 : Nat) (ΨU3 (.prec (precChain 1) .query) 0 2) = 3
  rw [ΨU3_prec_eq, hun1, hun2, if_pos rfl]
  show max (3 : Nat) (ΨU3 (precChain 1) 0 1) = 3
  rw [ΨU3_chain1_zero_one]
  norm_num

theorem ΨU3m_two_chain2_three : ΨU3m 2 (precChain 2) 3 = 12 := by
  have hpair10 : Nat.pair 1 0 = 2 := by rw [pair_eq_local]; norm_num
  have hpair11 : Nat.pair 1 1 = 3 := by rw [pair_eq_local]; norm_num
  have hun1 : (3 : Nat).unpair.1 = 1 := (unpair_of_pair 1 1 3 hpair11).1
  have hun2 : (3 : Nat).unpair.2 = 1 := (unpair_of_pair 1 1 3 hpair11).2
  have hstep : ΨU3step (fun d _ y => ΨU3m 1 d y) 2 (precChain 2) 3 = 12 := by
    show ΨU3step (fun d _ y => ΨU3m 1 d y) 2 (.prec (precChain 1) .query) 3 = 12
    rw [ΨU3step_prec, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
    show (1 + 1) * ΨU3m 1 (precChain 1) 1 + ΨU3m 1 .query
        (min (Nat.pair 1 (Nat.pair 0
          (out0Val (.prec (precChain 1) .query) (Nat.pair 1 0) 2))) 2)
      + ΨU3m 1 (.prec (precChain 1) .query) (Nat.pair 1 0) = 12
    rw [ΨU3m_one_chain1_one, ΨU3m_query, hpair10]
    show (1 + 1) * (4 : Nat) + 1 + ΨU3m 1 (precChain 2) 2 = 12
    norm_num [ΨU3m_one_chain2_two]
  rw [ΨU3m_succ, hstep]
  show max (12 : Nat) (ΨU3m 1 (precChain 2) 3) = 12
  rw [ΨU3m_one_chain2_three]
  norm_num

theorem ΨU3m_three_comp_chain2_succ : ΨU3m 3 (.comp (precChain 2) .succ) 3 = 12 := by
  have hstep : ΨU3step (fun d _ y => ΨU3m 2 d y) 3 (.comp (precChain 2) .succ) 3
      = 12 := by
    rw [ΨU3step_comp, ΨU3m_succ_leaf, out0Val_succ_fail 3 3 (Nat.le_refl 3),
      min_eq_left (Nat.le_refl 3), ΨU3m_two_chain2_three]
  rw [ΨU3m_succ, hstep]
  show max (12 : Nat) (ΨU3m 2 (.comp (precChain 2) .succ) 3) = 12
  have hle : ΨU3m 2 (.comp (precChain 2) .succ) 3 ≤ 12 := by
    rw [ΨU3m_succ]
    show max (ΨU3step (fun d _ y => ΨU3m 1 d y) 2 (.comp (precChain 2) .succ) 3)
      (ΨU3m 1 (.comp (precChain 2) .succ) 3) ≤ 12
    refine Nat.max_le.mpr ⟨?_, ?_⟩
    · rw [ΨU3step_comp, ΨU3m_succ_leaf, out0Val_succ_fail 3 2 (by norm_num),
        Nat.min_eq_right (by norm_num : (2 : Nat) ≤ 3)]
      have hle2 : ΨU3m 1 (precChain 2) 2 ≤ 12 := by
        rw [ΨU3m_one_chain2_two]
        norm_num
      omega
    · rw [ΨU3m_succ]
      show max (ΨU3step (fun d _ y => ΨU3m 0 d y) 1 (.comp (precChain 2) .succ) 3)
        (ΨU3m 0 (.comp (precChain 2) .succ) 3) ≤ 12
      refine Nat.max_le.mpr ⟨?_, ?_⟩
      · rw [ΨU3step_comp, ΨU3m_succ_leaf, out0Val_succ_fail 3 1 (by norm_num),
          Nat.min_eq_right (by norm_num : (1 : Nat) ≤ 3)]
        rw [ΨU3m_zero]
        show ΨU3 (.prec (precChain 1) .query) 0 1 ≤ 12
        have hpair01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
        have hun1 : (1 : Nat).unpair.1 = 0 := (unpair_of_pair 0 1 1 hpair01).1
        have hun2 : (1 : Nat).unpair.2 = 1 := (unpair_of_pair 0 1 1 hpair01).2
        rw [ΨU3_prec_eq, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
        have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
        have hun10 : (0 : Nat).unpair.1 = 0 := (unpair_of_pair 0 0 0 hpair00).1
        have hun20 : (0 : Nat).unpair.2 = 0 := (unpair_of_pair 0 0 0 hpair00).2
        have h00 : ΨU3 (precChain 1) 0 0 = 1 := by
          show ΨU3 (.prec .query .query) 0 0 = 1
          rw [ΨU3_prec_eq, hun10, hun20, if_pos rfl]
          exact (ΨU3_leaf 0 0).2.2.2.2
        have hq : ∀ F x, ΨU3 .query F x = 1 := fun F x => (ΨU3_leaf F x).2.2.2.2
        norm_num [hq, EBSumOfC, h00]
      · rw [ΨU3m_zero, ΨU3_comp_eq]
        have hmin : min (out0Val .succ 3 0) 0 = 0 :=
          Nat.min_eq_right (Nat.zero_le _)
        rw [hmin, (ΨU3_leaf 0 3).2.1, Nat.zero_add]
        show ΨU3 (precChain 2) 0 0 ≤ 12
        have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
        have hun2 : (0 : Nat).unpair.2 = 0 := (unpair_of_pair 0 0 0 hpair00).2
        show ΨU3 (.prec (precChain 1) .query) 0 0 ≤ 12
        have hun1 : (0 : Nat).unpair.1 = 0 := (unpair_of_pair 0 0 0 hpair00).1
        rw [ΨU3_prec_eq, hun1, hun2, if_pos rfl]
        show ΨU3 (precChain 1) 0 0 ≤ 12
        show ΨU3 (.prec .query .query) 0 0 ≤ 12
        rw [ΨU3_prec_eq, hun1, hun2, if_pos rfl]
        exact le_trans (le_of_eq (ΨU3_leaf 0 0).2.2.2.2) (by norm_num)
  omega

/-- EBT3 <= ΨU3m also fails: comp (precChain 2) succ
at F=3, x=3 (EBT3=13 > ΨU3m=12; prec cf step at
fuel F vs ΨU3step subterm at fuel F-1). -/
theorem EBT3_not_le_ΨU3m : ¬ ∀ (c : OCode) (F x : Nat), x ≤ F →
    EBT3 F c x ≤ ΨU3m F c x := by
  intro h
  have hh := h (.comp (precChain 2) .succ) 3 3 (Nat.le_refl 3)
  rw [EBT3_comp_chain2_succ_three, ΨU3m_three_comp_chain2_succ] at hh
  norm_num at hh

/-- Iterated pair (nestInput (d-1)) 1: snd=1, fst
steps down the nest. -/
def nestInput : Nat → Nat
  | 0 => 0
  | d + 1 => Nat.pair (nestInput d) 1

theorem nestInput_ge : ∀ d, 2 ≤ d → d + 1 ≤ nestInput d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => norm_num [nestInput, pair_eq_local]
  | succ m hm ih =>
    show m + 1 + 1 ≤ Nat.pair (nestInput m) 1
    rw [pair_eq_local]
    split_ifs with hlt
    · have hm1 : 1 ≤ nestInput m := by omega
      nlinarith [Nat.zero_le (nestInput m * nestInput m)]
    · nlinarith [Nat.zero_le (nestInput m * nestInput m)]

theorem altQ_ge_pow3 : ∀ d, 3 ^ d ≤ altQ d := by
  intro d
  have h1 := altQ_eq d
  have hp : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  omega

theorem ΨU3_precChain_nest_zero_le : ∀ d,
    ΨU3 (precChain d) 0 (nestInput d) ≤ 2 * 3 ^ d - 1 := by
  intro d
  induction d with
  | zero =>
    show ΨU3 .query 0 0 ≤ 2 * 3 ^ 0 - 1
    rw [(ΨU3_leaf 0 0).2.2.2.2]
    norm_num
  | succ d ih =>
    have hun1 : (nestInput (d + 1)).unpair.1 = nestInput d := by
      show (Nat.pair (nestInput d) 1).unpair.1 = nestInput d
      rw [Nat.unpair_pair]
    have hun2 : (nestInput (d + 1)).unpair.2 = 1 := by
      show (Nat.pair (nestInput d) 1).unpair.2 = 1
      rw [Nat.unpair_pair]
    have hq : ∀ F x, ΨU3 .query F x = 1 := fun F x => (ΨU3_leaf F x).2.2.2.2
    show ΨU3 (.prec (precChain d) .query) 0 (nestInput (d + 1)) ≤ _
    rw [ΨU3_prec_eq, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
    simp only [hq]
    have h3 : (3 : Nat) ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
    have hp : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    show (1 + 1) * ΨU3 (precChain d) 0 (nestInput d) + 1 ≤ 2 * 3 ^ (d + 1) - 1
    omega

theorem EBT3_precChain_nest_le_aux : ∀ (N F d : Nat), F + d ≤ N →
    EBT3 F (precChain d) (nestInput d) ≤ 2 * 3 ^ d - 1
      ∧ EBT3 F (precChain (d + 1)) (Nat.pair (nestInput d) 0) ≤ 2 * 3 ^ d - 1 := by
  intro N
  induction N with
  | zero =>
    intro F d hFd
    have hF : F = 0 := by omega
    have hd : d = 0 := by omega
    subst hF; subst hd
    constructor <;> exact Nat.zero_le _
  | succ N ihN =>
    intro F d hFd
    have hall1 : ∀ (F' d' : Nat), F' + d' ≤ N + 1 →
        EBT3 F' (precChain d') (nestInput d') ≤ 2 * 3 ^ d' - 1 := by
      intro F' d' hFd'
      have h3' : (3 : Nat) ^ (d' + 1) = 3 * 3 ^ d' := by rw [pow_succ]; ring
      have hp' : 1 ≤ 3 ^ d' := Nat.one_le_pow _ _ (by norm_num)
      cases F' with
      | zero => exact Nat.zero_le _
      | succ F' =>
        cases d' with
        | zero =>
          show EBT3 (F' + 1) .query 0 ≤ 2 * 3 ^ 0 - 1
          rw [EBT3_succ, (EBT3Step_leaf (EBT3 F') F' 0).2.2.2.2]
          norm_num
        | succ d' =>
          have hun1 : (nestInput (d' + 1)).unpair.1 = nestInput d' := by
            show (Nat.pair (nestInput d') 1).unpair.1 = nestInput d'
            rw [Nat.unpair_pair]
          have hun2 : (nestInput (d' + 1)).unpair.2 = 1 := by
            show (Nat.pair (nestInput d') 1).unpair.2 = 1
            rw [Nat.unpair_pair]
          have hq : ∀ (prev : OCode → Nat → Nat) (x : Nat),
              EBT3Step prev F' .query x = 1 :=
            fun prev x => (EBT3Step_leaf prev F' x).2.2.2.2
          show EBT3 (F' + 1) (.prec (precChain d') .query) (nestInput (d' + 1)) ≤ _
          rw [EBT3_succ, EBT3Step_prec, hun1, hun2,
            if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
          simp only [hq]
          have hcf1 : EBT3Step (EBT3 F') F' (precChain d') (nestInput d')
              ≤ 2 * 3 ^ d' - 1 := by
            rw [← EBT3_succ]
            exact (ihN (F' + 1) d' (by omega)).1
          have hprev : EBT3 F' (.prec (precChain d') .query)
                (Nat.pair (nestInput d') 0) ≤ 2 * 3 ^ d' - 1 :=
            (ihN F' d' (by omega)).2
          show (1 + 1) * EBT3Step (EBT3 F') F' (precChain d') (nestInput d') + 1
            + EBT3 F' (.prec (precChain d') .query) (Nat.pair (nestInput d') 0)
            ≤ 2 * 3 ^ (d' + 1) - 1
          omega
    constructor
    · exact hall1 F d hFd
    · cases F with
      | zero => exact Nat.zero_le _
      | succ F =>
        have hun1 : (Nat.pair (nestInput d) 0).unpair.1 = nestInput d := by
          rw [Nat.unpair_pair]
        have hun2 : (Nat.pair (nestInput d) 0).unpair.2 = 0 := by
          rw [Nat.unpair_pair]
        show EBT3 (F + 1) (.prec (precChain d) .query) (Nat.pair (nestInput d) 0)
          ≤ 2 * 3 ^ d - 1
        rw [EBT3_succ, EBT3Step_prec, hun1, hun2, if_pos rfl, ← EBT3_succ]
        exact hall1 (F + 1) d hFd

theorem EBT3_precChain_nest_le : ∀ (F d : Nat),
    EBT3 F (precChain d) (nestInput d) ≤ 2 * 3 ^ d - 1 :=
  fun F d => (EBT3_precChain_nest_le_aux (F + d) F d (Nat.le_refl _)).1

theorem ΨU3m_precChain_nest_le_aux : ∀ (N F d : Nat), F + d ≤ N →
    ΨU3m F (precChain d) (nestInput d) ≤ 2 * 3 ^ d - 1
      ∧ ΨU3m F (precChain (d + 1)) (Nat.pair (nestInput d) 0) ≤ 2 * 3 ^ d - 1 := by
  intro N
  induction N with
  | zero =>
    intro F d hFd
    have hF : F = 0 := by omega
    have hd : d = 0 := by omega
    subst hF; subst hd
    constructor
    · show ΨU3m 0 .query 0 ≤ 2 * 3 ^ 0 - 1
      norm_num [ΨU3m_zero, (ΨU3_leaf 0 0).2.2.2.2]
    · show ΨU3m 0 (.prec .query .query) (Nat.pair 0 0) ≤ 2 * 3 ^ 0 - 1
      have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
      have hun1 : (0 : Nat).unpair.1 = 0 := (unpair_of_pair 0 0 0 hpair00).1
      have hun2 : (0 : Nat).unpair.2 = 0 := (unpair_of_pair 0 0 0 hpair00).2
      norm_num [ΨU3m_zero, hpair00, ΨU3_prec_eq, hun1, hun2,
        (ΨU3_leaf 0 0).2.2.2.2]
  | succ N ihN =>
    intro F d hFd
    have h3 : (3 : Nat) ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
    have hp : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    constructor
    · cases F with
      | zero =>
        show ΨU3m 0 (precChain d) (nestInput d) ≤ 2 * 3 ^ d - 1
        rw [ΨU3m_zero]
        exact ΨU3_precChain_nest_zero_le d
      | succ F =>
        cases d with
        | zero =>
          show ΨU3m (F + 1) .query 0 ≤ 2 * 3 ^ 0 - 1
          rw [ΨU3m_query]
          norm_num
        | succ d =>
          have hun1 : (nestInput (d + 1)).unpair.1 = nestInput d := by
            show (Nat.pair (nestInput d) 1).unpair.1 = nestInput d
            rw [Nat.unpair_pair]
          have hun2 : (nestInput (d + 1)).unpair.2 = 1 := by
            show (Nat.pair (nestInput d) 1).unpair.2 = 1
            rw [Nat.unpair_pair]
          rw [ΨU3m_succ]
          refine Nat.max_le.mpr ⟨?_, ?_⟩
          · show ΨU3step (fun dd _ y => ΨU3m F dd y) (F + 1)
              (.prec (precChain d) .query) (nestInput (d + 1)) ≤ _
            rw [ΨU3step_prec, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
            have hcf1 : ΨU3m F (precChain d) (nestInput d) ≤ 2 * 3 ^ d - 1 :=
              (ihN F d (by omega)).1
            have hsum : EBSumOfC (fun j => ΨU3m F .query
                  (min (Nat.pair (nestInput d)
                    (Nat.pair j (out0Val (.prec (precChain d) .query)
                      (Nat.pair (nestInput d) j) (F + 1)))) (F + 1))) (1 - 1)
                = 1 := ΨU3m_query F _
            have hprev : ΨU3m F (.prec (precChain d) .query)
                  (Nat.pair (nestInput d) 0) ≤ 2 * 3 ^ d - 1 :=
              (ihN F d (by omega)).2
            change (1 + 1) * ΨU3m F (precChain d) (nestInput d)
              + EBSumOfC (fun j => ΨU3m F .query
                  (min (Nat.pair (nestInput d)
                    (Nat.pair j (out0Val (.prec (precChain d) .query)
                      (Nat.pair (nestInput d) j) (F + 1)))) (F + 1))) (1 - 1)
              + ΨU3m F (.prec (precChain d) .query) (Nat.pair (nestInput d) 0)
              ≤ 2 * 3 ^ (d + 1) - 1
            rw [hsum]
            omega
          · exact (ihN F (d + 1) (by omega)).1
    · refine ΨU3m_le_of_steps (2 * 3 ^ d - 1) F (precChain (d + 1))
        (Nat.pair (nestInput d) 0) ?_ ?_
      · show ΨU3 (precChain (d + 1)) 0 (Nat.pair (nestInput d) 0) ≤ 2 * 3 ^ d - 1
        have hun1 : (Nat.pair (nestInput d) 0).unpair.1 = nestInput d := by
          rw [Nat.unpair_pair]
        have hun2 : (Nat.pair (nestInput d) 0).unpair.2 = 0 := by
          rw [Nat.unpair_pair]
        show ΨU3 (.prec (precChain d) .query) 0 (Nat.pair (nestInput d) 0)
          ≤ 2 * 3 ^ d - 1
        rw [ΨU3_prec_eq, hun1, hun2, if_pos rfl]
        exact ΨU3_precChain_nest_zero_le d
      · intro j hj
        have hun1 : (Nat.pair (nestInput d) 0).unpair.1 = nestInput d := by
          rw [Nat.unpair_pair]
        have hun2 : (Nat.pair (nestInput d) 0).unpair.2 = 0 := by
          rw [Nat.unpair_pair]
        show ΨU3step (fun dd _ y => ΨU3m j dd y) (j + 1)
            (.prec (precChain d) .query) (Nat.pair (nestInput d) 0) ≤ 2 * 3 ^ d - 1
        rw [ΨU3step_prec, hun1, hun2, if_pos rfl]
        show ΨU3m j (precChain d) (nestInput d) ≤ 2 * 3 ^ d - 1
        exact (ihN j d (by omega)).1

theorem ΨU3m_precChain_nest_le : ∀ (F d : Nat),
    ΨU3m F (precChain d) (nestInput d) ≤ 2 * 3 ^ d - 1 :=
  fun F d => (ΨU3m_precChain_nest_le_aux (F + d) F d (Nat.le_refl _)).1

theorem tmCost_precChain_nest_lt_altQ : ∀ d, 2 ≤ d →
    (tmCost (fun _ => false) ((2 * d + 1) * (nestInput d + 1))
      (precChain d) (nestInput d)).2
      < altQ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) := by
  intro d hd
  have hK : (2 * d + 1) * (d + 2) ≤ (2 * d + 1) * (nestInput d + 1) :=
    Nat.mul_le_mul_left _ (by have hh := nestInput_ge d hd; omega)
  have hd2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
  have hd0 : d + 1 ≤ (((2 * d + 1) * (nestInput d + 1)) - 4) / 3 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : (0 : Nat) < 3)]
    have e : (2 * d + 1) * (d + 2) = 2 * (d * d) + 5 * d + 2 := by ring
    omega
  have h3 : (3 : Nat) ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
  have hp : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  refine lt_of_le_of_lt (tmCost_empty_le_EBT3 _ _ _) ?_
  refine lt_of_le_of_lt (EBT3_precChain_nest_le _ d) ?_
  calc 2 * 3 ^ d - 1 < 2 * 3 ^ d := by omega
    _ ≤ 3 * 3 ^ d := Nat.mul_le_mul_right _ (by norm_num)
    _ = 3 ^ (d + 1) := by ring
    _ ≤ 3 ^ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) :=
        Nat.pow_le_pow_right (by norm_num) hd0
    _ ≤ altQ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) := altQ_ge_pow3 _

theorem ΨU3m_precChain_nest_lt_altQ : ∀ (F d : Nat), 2 ≤ d →
    ΨU3m F (precChain d) (nestInput d)
      < altQ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) := by
  intro F d hd
  have hK : (2 * d + 1) * (d + 2) ≤ (2 * d + 1) * (nestInput d + 1) :=
    Nat.mul_le_mul_left _ (by have hh := nestInput_ge d hd; omega)
  have hd2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
  have hd0 : d + 1 ≤ (((2 * d + 1) * (nestInput d + 1)) - 4) / 3 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : (0 : Nat) < 3)]
    have e : (2 * d + 1) * (d + 2) = 2 * (d * d) + 5 * d + 2 := by ring
    omega
  have hp : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  refine lt_of_le_of_lt (ΨU3m_precChain_nest_le F d) ?_
  calc 2 * 3 ^ d - 1 < 2 * 3 ^ d := by omega
    _ ≤ 3 * 3 ^ d := Nat.mul_le_mul_right _ (by norm_num)
    _ = 3 ^ (d + 1) := by ring
    _ ≤ 3 ^ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) :=
        Nat.pow_le_pow_right (by norm_num) hd0
    _ ≤ altQ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) := altQ_ge_pow3 _



/-! ## ΨU3m2: same-fuel repaired cap (loop_collapse_17)

`ΨU3prec U F cf cg a m` recurses on snd m (prec
prev chain at the SAME fuel F, loop_14 gating form:
m=0 gives U cf F a; m+1 gives (m+2)*U cf F a + sum
over rounds j<=m of U cg F at clamped guards + prev
at m). `ΨU3m2aux d c F x` is ΨU3m2 with fuel d for
structural recursion (comp cf at clamped
min (out0Val cg x F) F as in ΨU3 — the clamp is
load-bearing for the closed form; prec via
ΨU3prec (ΨU3m2aux d); rfind' stopIdx sum at visited
inputs). `ΨU3m2 c F x = ΨU3m2aux (codeSize c) c F x`
with fuel irrelevance (kernel). Same-fuel prec cf
term repairs the loop_16 EBT3≤ΨU3m failure (D3
there); comp clamp still defeats EBT3≤ΨU3m2 at
outputs >F (kernel counterexample below). Mono is
via wrapper `ΨU3m2m` (max-prefix, kernel).
`ΨU3m2_le_phi3form_aux`/`ΨU3m2_le_phi3form`:
ΨU3m2 c i x <= Φ3form (F+1) c for i<=F, x<=F+2
(kernel; prec case via snd-chain bound hK, comp
clamped, rfind' visited<=F+1). `ΨU3m2m_le_phi3form`,
`ΨU3m2m_Kbound`, `altQ_lt_Phi3m2_bound` (kernel):
Φ^exact3m2(K) closed form still crosses altQ
bound-form. -/

def ΨU3prec (U : OCode → Nat → Nat → Nat) (F : Nat) (cf cg : OCode)
    (a : Nat) : Nat → Nat
  | 0 => U cf F a
  | m + 1 => (m + 2) * U cf F a
      + EBSumOfC (fun j => U cg F
          (min (Nat.pair a (Nat.pair j
            (out0Val (.prec cf cg) (Nat.pair a j) F))) F)) m
      + ΨU3prec U F cf cg a m

theorem ΨU3prec_congr {U1 U2 : OCode → Nat → Nat → Nat} (F : Nat)
    (cf cg : OCode) (a : Nat)
    (hf : ∀ y, U1 cf F y = U2 cf F y) (hg : ∀ y, U1 cg F y = U2 cg F y) :
    ∀ m, ΨU3prec U1 F cf cg a m = ΨU3prec U2 F cf cg a m := by
  intro m
  induction m with
  | zero => exact hf a
  | succ m ih =>
    show (m + 2) * U1 cf F a
        + EBSumOfC (fun j => U1 cg F
            (min (Nat.pair a (Nat.pair j
              (out0Val (.prec cf cg) (Nat.pair a j) F))) F)) m
        + ΨU3prec U1 F cf cg a m
      = (m + 2) * U2 cf F a
        + EBSumOfC (fun j => U2 cg F
            (min (Nat.pair a (Nat.pair j
              (out0Val (.prec cf cg) (Nat.pair a j) F))) F)) m
        + ΨU3prec U2 F cf cg a m
    rw [hf a, ih]
    congr 1
    congr 1
    exact EBSumOfC_congr (fun j _ => hg _)

def ΨU3m2aux : Nat → OCode → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _, .zero, _, _ => 0
  | _, .succ, _, _ => 0
  | _, .left, _, _ => 0
  | _, .right, _, _ => 0
  | _, .query, _, _ => 1
  | d + 1, .pair cf cg, F, x =>
      ΨU3m2aux d cf F x + ΨU3m2aux d cg F x
  | d + 1, .comp cf cg, F, x =>
      ΨU3m2aux d cg F x + ΨU3m2aux d cf F (min (out0Val cg x F) F)
  | d + 1, .prec cf cg, F, x =>
      ΨU3prec (ΨU3m2aux d) F cf cg x.unpair.1 x.unpair.2
  | d + 1, .rfind' cf, F, x => EBSumOfC
      (fun k => ΨU3m2aux d cf F (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F)

def ΨU3m2 (c : OCode) (F x : Nat) : Nat := ΨU3m2aux (codeSize c) c F x

theorem ΨU3m2aux_irrel : ∀ (d e : Nat) (c : OCode) (F x : Nat),
    codeSize c ≤ d → codeSize c ≤ e →
    ΨU3m2aux d c F x = ΨU3m2aux e c F x := by
  intro d
  induction d with
  | zero =>
    intro e c F x hd _
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro e c F x hd he
    cases e with
    | zero =>
      have := codeSize_pos c
      omega
    | succ e =>
      cases c with
      | zero => rfl
      | succ => rfl
      | left => rfl
      | right => rfl
      | query => rfl
      | pair cf cg =>
        show ΨU3m2aux d cf F x + ΨU3m2aux d cg F x
          = ΨU3m2aux e cf F x + ΨU3m2aux e cg F x
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf F x hcf hcfe, ih e cg F x hcg hcge]
      | comp cf cg =>
        show ΨU3m2aux d cg F x + ΨU3m2aux d cf F (min (out0Val cg x F) F)
          = ΨU3m2aux e cg F x + ΨU3m2aux e cf F (min (out0Val cg x F) F)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cg F x hcg hcge, ih e cf F _ hcf hcfe]
      | prec cf cg =>
        show ΨU3prec (ΨU3m2aux d) F cf cg x.unpair.1 x.unpair.2
          = ΨU3prec (ΨU3m2aux e) F cf cg x.unpair.1 x.unpair.2
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        exact ΨU3prec_congr F cf cg x.unpair.1
          (fun y => ih e cf F y hcf hcfe) (fun y => ih e cg F y hcg hcge) x.unpair.2
      | rfind' cf =>
        show EBSumOfC (fun k => ΨU3m2aux d cf F (Nat.pair x.unpair.1 (x.unpair.2 + k)))
            (stopIdx cf x F)
          = EBSumOfC (fun k => ΨU3m2aux e cf F (Nat.pair x.unpair.1 (x.unpair.2 + k)))
            (stopIdx cf x F)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        exact EBSumOfC_congr (fun k _ => ih e cf F _ hcf hcfe)

theorem ΨU3m2aux_eq (d : Nat) (c : OCode) (F x : Nat) (h : codeSize c ≤ d) :
    ΨU3m2aux d c F x = ΨU3m2 c F x :=
  ΨU3m2aux_irrel d (codeSize c) c F x h (Nat.le_refl _)

theorem ΨU3m2_pair_eq (cf cg : OCode) (F x : Nat) :
    ΨU3m2 (.pair cf cg) F x = ΨU3m2 cf F x + ΨU3m2 cg F x := by
  have h1 : ΨU3m2 (.pair cf cg) F x
      = ΨU3m2aux (codeSize cf + codeSize cg + 1) (.pair cf cg) F x :=
    (ΨU3m2aux_eq _ _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show ΨU3m2aux (codeSize cf + codeSize cg) cf F x
      + ΨU3m2aux (codeSize cf + codeSize cg) cg F x = _
  rw [ΨU3m2aux_eq _ _ _ _ (by omega), ΨU3m2aux_eq _ _ _ _ (by omega)]

theorem ΨU3m2_comp_eq (cf cg : OCode) (F x : Nat) :
    ΨU3m2 (.comp cf cg) F x
      = ΨU3m2 cg F x + ΨU3m2 cf F (min (out0Val cg x F) F) := by
  have h1 : ΨU3m2 (.comp cf cg) F x
      = ΨU3m2aux (codeSize cf + codeSize cg + 1) (.comp cf cg) F x :=
    (ΨU3m2aux_eq _ _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show ΨU3m2aux (codeSize cf + codeSize cg) cg F x
      + ΨU3m2aux (codeSize cf + codeSize cg) cf F (min (out0Val cg x F) F) = _
  rw [ΨU3m2aux_eq _ _ _ _ (by omega), ΨU3m2aux_eq _ _ _ _ (by omega)]

theorem ΨU3m2_rfind_eq (cf : OCode) (F x : Nat) :
    ΨU3m2 (.rfind' cf) F x = EBSumOfC
      (fun k => ΨU3m2 cf F (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F) := by
  have h1 : ΨU3m2 (.rfind' cf) F x
      = ΨU3m2aux (codeSize cf + 1) (.rfind' cf) F x :=
    (ΨU3m2aux_eq _ _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show EBSumOfC (fun k => ΨU3m2aux (codeSize cf) cf F
      (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x F) = _
  exact EBSumOfC_congr (fun k _ => ΨU3m2aux_eq _ _ _ _ (Nat.le_refl _))

theorem ΨU3m2_prec_eq (cf cg : OCode) (F x : Nat) :
    ΨU3m2 (.prec cf cg) F x
      = if x.unpair.2 = 0 then ΨU3m2 cf F x.unpair.1
        else (x.unpair.2 + 1) * ΨU3m2 cf F x.unpair.1
          + EBSumOfC (fun j => ΨU3m2 cg F
              (min (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F))
              (x.unpair.2 - 1)
          + ΨU3m2 (.prec cf cg) F (Nat.pair x.unpair.1 (x.unpair.2 - 1)) := by
  have h1 : ΨU3m2 (.prec cf cg) F x
      = ΨU3m2aux (codeSize cf + codeSize cg + 1) (.prec cf cg) F x :=
    (ΨU3m2aux_eq _ _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show ΨU3prec (ΨU3m2aux (codeSize cf + codeSize cg)) F cf cg
      x.unpair.1 x.unpair.2 = _
  cases hsnd : x.unpair.2 with
  | zero =>
    show ΨU3m2aux (codeSize cf + codeSize cg) cf F x.unpair.1 = _
    rw [ΨU3m2aux_eq _ _ _ _ (by omega), if_pos rfl]
  | succ m' =>
    show (m' + 2) * ΨU3m2aux (codeSize cf + codeSize cg) cf F x.unpair.1
        + EBSumOfC (fun j => ΨU3m2aux (codeSize cf + codeSize cg) cg F
            (min (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) F)) m'
        + ΨU3prec (ΨU3m2aux (codeSize cf + codeSize cg)) F cf cg x.unpair.1 m' = _
    have hprev : ΨU3prec (ΨU3m2aux (codeSize cf + codeSize cg)) F cf cg
          x.unpair.1 m'
        = ΨU3m2 (.prec cf cg) F (Nat.pair x.unpair.1 m') := by
      show ΨU3prec (ΨU3m2aux (codeSize cf + codeSize cg)) F cf cg
          x.unpair.1 m'
        = ΨU3m2aux (codeSize (.prec cf cg)) (.prec cf cg) F
          (Nat.pair x.unpair.1 m')
      rw [show codeSize (.prec cf cg) = (codeSize cf + codeSize cg) + 1 by
        simp only [codeSize]; ring]
      show ΨU3prec (ΨU3m2aux (codeSize cf + codeSize cg)) F cf cg
          x.unpair.1 m'
        = ΨU3prec (ΨU3m2aux (codeSize cf + codeSize cg)) F cf cg
          (Nat.pair x.unpair.1 m').unpair.1 (Nat.pair x.unpair.1 m').unpair.2
      rw [Nat.unpair_pair]
    rw [ΨU3m2aux_eq _ _ _ _ (by omega), hprev, if_neg (by omega)]
    congr 1
    · congr 1
      exact EBSumOfC_congr (fun j _ => ΨU3m2aux_eq _ _ _ _ (by omega))

theorem ΨU3m2_leaf (F x : Nat) :
    ΨU3m2 .zero F x = 0 ∧ ΨU3m2 .succ F x = 0 ∧
    ΨU3m2 .left F x = 0 ∧ ΨU3m2 .right F x = 0 ∧
    ΨU3m2 .query F x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ΨU3m2_query : ∀ (F x : Nat), ΨU3m2 .query F x = 1 :=
  fun F x => (ΨU3m2_leaf F x).2.2.2.2

theorem ΨU3m2_succ_leaf : ∀ (F x : Nat), ΨU3m2 .succ F x = 0 :=
  fun F x => (ΨU3m2_leaf F x).2.1

theorem ΨU3m2_prec_snd0 (cf cg : OCode) (F a : Nat) :
    ΨU3m2 (.prec cf cg) F (Nat.pair a 0) = ΨU3m2 cf F a := by
  rw [ΨU3m2_prec_eq]
  have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
  have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
  rw [hun1, hun2, if_pos rfl]



theorem ΨU3m2_zero_le_phi3form : ∀ (c : OCode) (x : Nat), x ≤ 2 →
    ΨU3m2 c 0 x ≤ Φ3form 1 c := by
  intro c
  induction c with
  | zero =>
    intro x _
    exact Nat.zero_le _
  | succ =>
    intro x _
    exact Nat.zero_le _
  | left =>
    intro x _
    exact Nat.zero_le _
  | right =>
    intro x _
    exact Nat.zero_le _
  | query =>
    intro x _
    show (1 : Nat) ≤ Φ3form 1 .query
    unfold Φ3form
    simp only [codeSize]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | pair cf cg ihf ihg =>
    intro x hx
    rw [ΨU3m2_pair_eq]
    exact le_trans (Nat.add_le_add (ihf x hx) (ihg x hx))
      (Φ3form_pair_add_le 1 cf cg)
  | comp cf cg ihf ihg =>
    intro x hx
    rw [ΨU3m2_comp_eq]
    have hmin : min (out0Val cg x 0) 0 = 0 := Nat.min_eq_right (Nat.zero_le _)
    rw [hmin]
    have hswap : Φ3form 1 cg + Φ3form 1 cf ≤ Φ3form 1 (.comp cf cg) := by
      rw [Nat.add_comm (Φ3form 1 cg) (Φ3form 1 cf)]
      exact Φ3form_comp_add_le 1 cf cg
    exact le_trans (Nat.add_le_add (ihg x hx) (ihf 0 (by omega))) hswap
  | prec cf cg ihf ihg =>
    intro x hx
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
      ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
    have ha2 : a ≤ 2 := le_trans (by
      have hh := fst_unpair_le_sqrt_local (Nat.pair a m)
      rw [Nat.unpair_pair] at hh
      exact hh) (le_trans (Nat.sqrt_le_sqrt hx) (by norm_num))
    have hm2 : m ≤ 2 := le_trans (by
      have hh := snd_unpair_le_sqrt_local (Nat.pair a m)
      rw [Nat.unpair_pair] at hh
      exact hh) (le_trans (Nat.sqrt_le_sqrt hx) (by norm_num))
    have hK : ∀ mm, mm ≤ 2 →
        ΨU3m2 (.prec cf cg) 0 (Nat.pair a mm)
          ≤ (mm + 1) * ((mm + 1) * Φ3form 1 cf + mm * Φ3form 1 cg) := by
      intro mm
      induction mm with
      | zero =>
        intro _
        rw [ΨU3m2_prec_snd0]
        have h1 : ΨU3m2 cf 0 a ≤ Φ3form 1 cf := ihf a ha2
        simpa using h1
      | succ mm ihmm =>
        intro hm
        have hun1 : (Nat.pair a (mm + 1)).unpair.1 = a := by
          rw [Nat.unpair_pair]
        have hun2 : (Nat.pair a (mm + 1)).unpair.2 = mm + 1 := by
          rw [Nat.unpair_pair]
        rw [ΨU3m2_prec_eq, hun1, hun2, if_neg (by omega)]
        have hcf1 : ΨU3m2 cf 0 a ≤ Φ3form 1 cf := ihf a ha2
        have hsum : EBSumOfC (fun j => ΨU3m2 cg 0
              (min (Nat.pair a (Nat.pair j
                (out0Val (.prec cf cg) (Nat.pair a j) 0))) 0)) (mm + 1 - 1)
            ≤ (mm + 1) * Φ3form 1 cg := by
          have h1 := EBSumOfC_le (g := fun j => ΨU3m2 cg 0
              (min (Nat.pair a (Nat.pair j
                (out0Val (.prec cf cg) (Nat.pair a j) 0))) 0))
            (B := mm + 1 - 1) (M := Φ3form 1 cg)
            (fun j _ => by
              rw [Nat.min_eq_right (Nat.zero_le _)]
              exact ihg 0 (by omega))
          have h2 : mm + 1 - 1 + 1 = mm + 1 := by omega
          rwa [h2] at h1
        have hprev : ΨU3m2 (.prec cf cg) 0 (Nat.pair a mm)
            ≤ (mm + 1) * ((mm + 1) * Φ3form 1 cf + mm * Φ3form 1 cg) :=
          ihmm (by omega)
        have hprev' : ΨU3m2 (.prec cf cg) 0 (Nat.pair a (mm + 1 - 1))
            ≤ (mm + 1) * ((mm + 1) * Φ3form 1 cf + mm * Φ3form 1 cg) := by
          rw [show mm + 1 - 1 = mm by omega]
          exact hprev
        calc (mm + 1 + 1) * ΨU3m2 cf 0 a
              + EBSumOfC (fun j => ΨU3m2 cg 0
                  (min (Nat.pair a (Nat.pair j
                    (out0Val (.prec cf cg) (Nat.pair a j) 0))) 0)) (mm + 1 - 1)
              + ΨU3m2 (.prec cf cg) 0 (Nat.pair a (mm + 1 - 1))
            ≤ (mm + 1 + 1) * Φ3form 1 cf + (mm + 1) * Φ3form 1 cg
              + (mm + 1) * ((mm + 1) * Φ3form 1 cf + mm * Φ3form 1 cg) :=
              Nat.add_le_add
                (Nat.add_le_add (Nat.mul_le_mul_left _ hcf1) hsum) hprev'
          _ ≤ (mm + 1 + 1) * ((mm + 1 + 1) * Φ3form 1 cf
              + (mm + 1) * Φ3form 1 cg) := by
              have hprev2 : (mm + 1) * ((mm + 1) * Φ3form 1 cf
                    + mm * Φ3form 1 cg)
                  ≤ (mm + 1) * ((mm + 1 + 1) * Φ3form 1 cf
                    + (mm + 1) * Φ3form 1 cg) :=
                Nat.mul_le_mul_left _
                  (Nat.add_le_add
                    (Nat.mul_le_mul (by omega) le_rfl)
                    (Nat.mul_le_mul (by omega) le_rfl))
              calc (mm + 1 + 1) * Φ3form 1 cf + (mm + 1) * Φ3form 1 cg
                    + (mm + 1) * ((mm + 1) * Φ3form 1 cf + mm * Φ3form 1 cg)
                  ≤ (mm + 1 + 1) * Φ3form 1 cf + (mm + 1) * Φ3form 1 cg
                    + (mm + 1) * ((mm + 1 + 1) * Φ3form 1 cf
                      + (mm + 1) * Φ3form 1 cg) :=
                    Nat.add_le_add_left hprev2 _
                _ = (mm + 1 + 1) * ((mm + 1 + 1) * Φ3form 1 cf
                    + (mm + 1) * Φ3form 1 cg) := by ring
    have hbound := hK m hm2
    have hP1cf : Φ3form 1 cf ≤ codeSize (.prec cf cg)
        * ((1) + 2) ^ (2 * codeSize (.prec cf cg))
        * ((1) + 1) ^ (codeSize (.prec cf cg))
        * (Nat.sqrt 1 + 2) ^ (codeSize (.prec cf cg)) := by
      unfold Φ3form
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
      · simp only [codeSize]; omega
      · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
      · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
      · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
    have hP1cg : Φ3form 1 cg ≤ codeSize (.prec cf cg)
        * ((1) + 2) ^ (2 * codeSize (.prec cf cg))
        * ((1) + 1) ^ (codeSize (.prec cf cg))
        * (Nat.sqrt 1 + 2) ^ (codeSize (.prec cf cg)) := by
      unfold Φ3form
      refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
      · simp only [codeSize]; omega
      · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
      · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
      · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
    refine le_trans hbound ?_
    calc (m + 1) * ((m + 1) * Φ3form 1 cf + m * Φ3form 1 cg)
        ≤ (m + 1) * ((m + 1) * (codeSize (.prec cf cg)
            * ((1) + 2) ^ (2 * codeSize (.prec cf cg))
            * ((1) + 1) ^ (codeSize (.prec cf cg))
            * (Nat.sqrt 1 + 2) ^ (codeSize (.prec cf cg)))
          + m * (codeSize (.prec cf cg)
            * ((1) + 2) ^ (2 * codeSize (.prec cf cg))
            * ((1) + 1) ^ (codeSize (.prec cf cg))
            * (Nat.sqrt 1 + 2) ^ (codeSize (.prec cf cg)))) :=
          Nat.mul_le_mul_left _
            (Nat.add_le_add (Nat.mul_le_mul_left _ hP1cf)
              (Nat.mul_le_mul_left _ hP1cg))
      _ = ((m + 1) * (2 * m + 1)) * (codeSize (.prec cf cg)
          * ((1) + 2) ^ (2 * codeSize (.prec cf cg))
          * ((1) + 1) ^ (codeSize (.prec cf cg))
          * (Nat.sqrt 1 + 2) ^ (codeSize (.prec cf cg))) := by ring
      _ ≤ (((1) + 2) * ((1) + 1) * (Nat.sqrt 1 + 2)) * (codeSize (.prec cf cg)
          * ((1) + 2) ^ (2 * codeSize (.prec cf cg))
          * ((1) + 1) ^ (codeSize (.prec cf cg))
          * (Nat.sqrt 1 + 2) ^ (codeSize (.prec cf cg))) :=
          Nat.mul_le_mul_right _ (by
            calc (m + 1) * (2 * m + 1) ≤ 3 * 5 :=
                  Nat.mul_le_mul (by omega) (by omega)
              _ ≤ ((1) + 2) * ((1) + 1) * (Nat.sqrt 1 + 2) := by decide)
      _ = Φ3form 1 (.prec cf cg) := by
          unfold Φ3form
          simp only [codeSize]
          rw [pow_succ, pow_succ, pow_succ]
          ring
  | rfind' cf ihf =>
    intro x hx
    have hstop0 : stopIdx cf x 0 = 0 := by simp [stopIdx, OEvalnQ]
    rw [ΨU3m2_rfind_eq, hstop0]
    show ΨU3m2 cf 0 (Nat.pair x.unpair.1 x.unpair.2) ≤ Φ3form 1 (.rfind' cf)
    rw [Nat.pair_unpair]
    exact le_trans (ihf x hx)
      (Φ3form_mono_size (by simp only [codeSize]; omega))

theorem ΨU3m2_le_phi3form_aux : ∀ F, ∀ i, i ≤ F → ∀ (c : OCode) (x : Nat),
    x ≤ F + 2 → ΨU3m2 c i x ≤ Φ3form (F + 1) c := by
  intro F
  induction F with
  | zero =>
    intro i hi c x hx
    have hi0 : i = 0 := by omega
    subst hi0
    exact ΨU3m2_zero_le_phi3form c x hx
  | succ F ihF =>
    intro i hi c
    induction c generalizing i with
    | zero =>
      intro x _
      exact Nat.zero_le _
    | succ =>
      intro x _
      exact Nat.zero_le _
    | left =>
      intro x _
      exact Nat.zero_le _
    | right =>
      intro x _
      exact Nat.zero_le _
    | query =>
      intro x _
      show (1 : Nat) ≤ Φ3form (F + 2) .query
      unfold Φ3form
      simp only [codeSize]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    | pair cf cg ihf ihg =>
      intro x hx
      rw [ΨU3m2_pair_eq]
      exact le_trans (Nat.add_le_add
        (le_trans (ihf (i := i) (by omega) x hx) (Φ3form_mono (show F + 1 + 1 ≤ F + 2 by omega) cf))
        (le_trans (ihg (i := i) (by omega) x hx) (Φ3form_mono (show F + 1 + 1 ≤ F + 2 by omega) cg)))
        (Φ3form_pair_add_le (F + 2) cf cg)
    | comp cf cg ihf ihg =>
      intro x hx
      rw [ΨU3m2_comp_eq]
      have hswap : Φ3form (F + 2) cg + Φ3form (F + 2) cf
          ≤ Φ3form (F + 2) (.comp cf cg) := by
        rw [Nat.add_comm (Φ3form (F + 2) cg) (Φ3form (F + 2) cf)]
        exact Φ3form_comp_add_le (F + 2) cf cg
      refine le_trans (Nat.add_le_add
        (le_trans (ihg (i := i) (by omega) x hx) (Φ3form_mono (show F + 1 + 1 ≤ F + 2 by omega) cg))
        (le_trans (ihf (i := i) (by omega) _
          (by have hh := Nat.min_le_right (out0Val cg x i) i; omega))
          (Φ3form_mono (show F + 1 + 1 ≤ F + 2 by omega) cf))) hswap
    | prec cf cg ihf ihg =>
      intro x hx
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      have hsqrtF2 : Nat.sqrt (F + 3) ≤ F + 2 := by
        by_contra hc
        push_neg at hc
        have h1 : (F + 3) * (F + 3)
            ≤ Nat.sqrt (F + 3) * Nat.sqrt (F + 3) := Nat.mul_le_mul hc hc
        have h2 : Nat.sqrt (F + 3) * Nat.sqrt (F + 3) ≤ F + 3 :=
          Nat.sqrt_le _
        nlinarith [Nat.zero_le (F * F)]
      have haF : a ≤ F + 2 := by
        have hh := fst_unpair_le_sqrt_local (Nat.pair a m)
        rw [Nat.unpair_pair] at hh
        exact le_trans hh (le_trans (Nat.sqrt_le_sqrt hx) hsqrtF2)
      have hmF : m ≤ F + 2 := by
        have hh := snd_unpair_le_sqrt_local (Nat.pair a m)
        rw [Nat.unpair_pair] at hh
        exact le_trans hh (le_trans (Nat.sqrt_le_sqrt hx) hsqrtF2)
      have hK : ∀ mm, mm ≤ F + 2 →
          ΨU3m2 (.prec cf cg) i (Nat.pair a mm)
            ≤ (mm + 1) * ((mm + 1) * Φ3form (F + 2) cf
              + mm * Φ3form (F + 2) cg) := by
        intro mm
        induction mm with
        | zero =>
          intro _
          rw [ΨU3m2_prec_snd0]
          have h1 : ΨU3m2 cf i a ≤ Φ3form (F + 2) cf :=
            le_trans (ihf (i := i) (by omega) a (by omega))
              (Φ3form_mono (show F + 1 + 1 ≤ F + 2 by omega) cf)
          simpa using h1
        | succ mm ihmm =>
          intro hm
          have hun1 : (Nat.pair a (mm + 1)).unpair.1 = a := by
            rw [Nat.unpair_pair]
          have hun2 : (Nat.pair a (mm + 1)).unpair.2 = mm + 1 := by
            rw [Nat.unpair_pair]
          rw [ΨU3m2_prec_eq, hun1, hun2, if_neg (by omega)]
          have hcf1 : ΨU3m2 cf i a ≤ Φ3form (F + 2) cf :=
            le_trans (ihf (i := i) (by omega) a (by omega))
              (Φ3form_mono (show F + 1 + 1 ≤ F + 2 by omega) cf)
          have hsum : EBSumOfC (fun j => ΨU3m2 cg i
                (min (Nat.pair a (Nat.pair j
                  (out0Val (.prec cf cg) (Nat.pair a j) i))) i)) (mm + 1 - 1)
              ≤ (mm + 1) * Φ3form (F + 2) cg := by
            have h1 := EBSumOfC_le (g := fun j => ΨU3m2 cg i
                (min (Nat.pair a (Nat.pair j
                  (out0Val (.prec cf cg) (Nat.pair a j) i))) i))
              (B := mm + 1 - 1) (M := Φ3form (F + 2) cg)
              (fun j _ => le_trans (ihg (i := i) (by omega) _
                (by have hh := Nat.min_le_right (Nat.pair a (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) i))) i; omega))
                (Φ3form_mono (show F + 1 + 1 ≤ F + 2 by omega) cg))
            have h2 : mm + 1 - 1 + 1 = mm + 1 := by omega
            rwa [h2] at h1
          have hprev : ΨU3m2 (.prec cf cg) i (Nat.pair a mm)
              ≤ (mm + 1) * ((mm + 1) * Φ3form (F + 2) cf
                + mm * Φ3form (F + 2) cg) :=
            ihmm (by omega)
          have hprev' : ΨU3m2 (.prec cf cg) i (Nat.pair a (mm + 1 - 1))
              ≤ (mm + 1) * ((mm + 1) * Φ3form (F + 2) cf
                + mm * Φ3form (F + 2) cg) := by
            rw [show mm + 1 - 1 = mm by omega]
            exact hprev
          calc (mm + 1 + 1) * ΨU3m2 cf i a
                + EBSumOfC (fun j => ΨU3m2 cg i
                    (min (Nat.pair a (Nat.pair j
                      (out0Val (.prec cf cg) (Nat.pair a j) i))) i)) (mm + 1 - 1)
                + ΨU3m2 (.prec cf cg) i (Nat.pair a (mm + 1 - 1))
              ≤ (mm + 1 + 1) * Φ3form (F + 2) cf + (mm + 1) * Φ3form (F + 2) cg
                + (mm + 1) * ((mm + 1) * Φ3form (F + 2) cf
                  + mm * Φ3form (F + 2) cg) :=
                Nat.add_le_add
                  (Nat.add_le_add (Nat.mul_le_mul_left _ hcf1) hsum) hprev'
            _ ≤ (mm + 1 + 1) * ((mm + 1 + 1) * Φ3form (F + 2) cf
                + (mm + 1) * Φ3form (F + 2) cg) := by
                have hprev2 : (mm + 1) * ((mm + 1) * Φ3form (F + 2) cf
                      + mm * Φ3form (F + 2) cg)
                    ≤ (mm + 1) * ((mm + 1 + 1) * Φ3form (F + 2) cf
                      + (mm + 1) * Φ3form (F + 2) cg) :=
                  Nat.mul_le_mul_left _
                    (Nat.add_le_add
                      (Nat.mul_le_mul (by omega) le_rfl)
                      (Nat.mul_le_mul (by omega) le_rfl))
                calc (mm + 1 + 1) * Φ3form (F + 2) cf + (mm + 1) * Φ3form (F + 2) cg
                      + (mm + 1) * ((mm + 1) * Φ3form (F + 2) cf
                        + mm * Φ3form (F + 2) cg)
                    ≤ (mm + 1 + 1) * Φ3form (F + 2) cf + (mm + 1) * Φ3form (F + 2) cg
                      + (mm + 1) * ((mm + 1 + 1) * Φ3form (F + 2) cf
                        + (mm + 1) * Φ3form (F + 2) cg) :=
                      Nat.add_le_add_left hprev2 _
                  _ = (mm + 1 + 1) * ((mm + 1 + 1) * Φ3form (F + 2) cf
                      + (mm + 1) * Φ3form (F + 2) cg) := by ring
      have hbound := hK m hmF
      have hP1cf : Φ3form (F + 2) cf ≤ codeSize (.prec cf cg)
          * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
          * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
          * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)) := by
        unfold Φ3form
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
        · simp only [codeSize]; omega
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
      have hP1cg : Φ3form (F + 2) cg ≤ codeSize (.prec cf cg)
          * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
          * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
          * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)) := by
        unfold Φ3form
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
        · simp only [codeSize]; omega
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
      refine le_trans hbound ?_
      calc (m + 1) * ((m + 1) * Φ3form (F + 2) cf + m * Φ3form (F + 2) cg)
          ≤ (m + 1) * ((m + 1) * (codeSize (.prec cf cg)
              * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
              * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
              * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))
            + m * (codeSize (.prec cf cg)
              * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
              * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
              * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg)))) :=
            Nat.mul_le_mul_left _
              (Nat.add_le_add (Nat.mul_le_mul_left _ hP1cf)
                (Nat.mul_le_mul_left _ hP1cg))
        _ = ((m + 1) * (2 * m + 1)) * (codeSize (.prec cf cg)
            * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
            * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
            * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg))) := by ring
        _ ≤ ((F + 4) * (F + 3) * (Nat.sqrt (F + 2) + 2)) * (codeSize (.prec cf cg)
            * ((F + 2) + 2) ^ (2 * codeSize (.prec cf cg))
            * ((F + 2) + 1) ^ (codeSize (.prec cf cg))
            * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.prec cf cg))) :=
            Nat.mul_le_mul_right _ (le_trans (coeff_le_phi3 F m (by omega))
              (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
                (by have hs := Nat.sqrt_le_sqrt (show F + 1 ≤ F + 2 by omega); omega)))
        _ = Φ3form (F + 2) (.prec cf cg) := by
            unfold Φ3form
            simp only [codeSize]
            rw [pow_succ, pow_succ, pow_succ]
            ring
    | rfind' cf ihf =>
      intro x hx
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
      have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
      rw [ΨU3m2_rfind_eq, hun1, hun2]
      have hterm : ∀ j, j ≤ stopIdx cf (Nat.pair a m) i →
          ΨU3m2 cf i (Nat.pair a (m + j)) ≤ Φ3form (F + 2) cf := by
        intro j hj
        cases hev : OEvalnQ (fun _ => false) i (.rfind' cf) (Nat.pair a m) with
        | none =>
          have hs0 : stopIdx cf (Nat.pair a m) i = 0 := by
            simp [stopIdx, hev]
          have hj0 : j = 0 := by omega
          subst hj0
          exact le_trans (ihf (i := i) (by omega) _ hx)
            (Φ3form_mono (show F + 1 + 1 ≤ F + 2 by omega) cf)
        | some p =>
          obtain ⟨y, q⟩ := p
          have hmy : m ≤ y :=
            ((query_bound_aux (fun _ => false) i).2.2 cf a m y q hev).1
          have hstop : stopIdx cf (Nat.pair a m) i = y - m := by
            have hh := stopIdx_of_eval cf (Nat.pair a m) y q i hev
            rwa [hun2] at hh
          have hlt := rfind_step_inputs_lt i cf a m y q hev (m + j)
            (by omega) (by omega)
          exact le_trans (ihf (i := i) (by omega) _ (by omega))
            (Φ3form_mono (show F + 1 + 1 ≤ F + 2 by omega) cf)
      refine le_trans (EBSumOfC_le hterm) ?_
      have hP1 : Φ3form (F + 2) cf ≤ codeSize (.rfind' cf)
          * ((F + 2) + 2) ^ (2 * codeSize (.rfind' cf))
          * ((F + 2) + 1) ^ (codeSize (.rfind' cf))
          * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.rfind' cf)) := by
        unfold Φ3form
        refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
        · simp only [codeSize]; omega
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
        · exact Nat.pow_le_pow_right (by omega) (by simp only [codeSize]; omega)
      calc (stopIdx cf (Nat.pair a m) i + 1) * Φ3form (F + 2) cf
          ≤ (F + 4) * (codeSize (.rfind' cf)
              * ((F + 2) + 2) ^ (2 * codeSize (.rfind' cf))
              * ((F + 2) + 1) ^ (codeSize (.rfind' cf))
              * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.rfind' cf))) :=
            Nat.mul_le_mul (by
              have hh := stopIdx_le_sqrt_rfind cf (Nat.pair a m) i
              have hs := Nat.sqrt_le_self i
              omega) hP1
        _ ≤ ((F + 4) * (F + 3) * (Nat.sqrt (F + 2) + 2)) * (codeSize (.rfind' cf)
              * ((F + 2) + 2) ^ (2 * codeSize (.rfind' cf))
              * ((F + 2) + 1) ^ (codeSize (.rfind' cf))
              * (Nat.sqrt (F + 2) + 2) ^ (codeSize (.rfind' cf))) :=
            Nat.mul_le_mul_right _ (by
              calc (F + 4) ≤ (F + 4) * (F + 3) :=
                    Nat.le_mul_of_pos_right _ (by omega)
                _ ≤ ((F + 4) * (F + 3)) * (Nat.sqrt (F + 2) + 2) :=
                    Nat.le_mul_of_pos_right _ (by omega))
        _ = Φ3form (F + 2) (.rfind' cf) := by
            unfold Φ3form
            simp only [codeSize]
            rw [pow_succ, pow_succ, pow_succ]
            ring

theorem ΨU3m2_le_phi3form (c : OCode) (F x : Nat) (hx : x ≤ F) :
    ΨU3m2 c F x ≤ Φ3form (F + 1) c :=
  ΨU3m2_le_phi3form_aux F F (Nat.le_refl F) c x (by omega)

/-- Max-prefix wrapper around ΨU3m2: fuel-monotone
by construction. -/
def ΨU3m2m : Nat → OCode → Nat → Nat
  | 0, c, x => ΨU3m2 c 0 x
  | F + 1, c, x => max (ΨU3m2 c (F + 1) x) (ΨU3m2m F c x)

theorem ΨU3m2m_succ (F : Nat) (c : OCode) (x : Nat) :
    ΨU3m2m (F + 1) c x = max (ΨU3m2 c (F + 1) x) (ΨU3m2m F c x) := rfl

theorem ΨU3m2m_mono_succ : ∀ (F : Nat) (c : OCode) (x : Nat),
    ΨU3m2m F c x ≤ ΨU3m2m (F + 1) c x := by
  intro F c x
  rw [ΨU3m2m_succ]
  exact Nat.le_max_right _ _

theorem ΨU3m2m_mono_le {F F' : Nat} (h : F ≤ F') (c : OCode) (x : Nat) :
    ΨU3m2m F c x ≤ ΨU3m2m F' c x := by
  induction F', h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (ΨU3m2m_mono_succ m c x)

theorem ΨU3m2m_le_of_all : ∀ (F B : Nat) (c : OCode) (x : Nat),
    (∀ i, i ≤ F → ΨU3m2 c i x ≤ B) → ΨU3m2m F c x ≤ B := by
  intro F
  induction F with
  | zero =>
    intro B c x hB
    exact hB 0 (Nat.le_refl 0)
  | succ F ihF =>
    intro B c x hB
    rw [ΨU3m2m_succ]
    refine Nat.max_le.mpr ⟨hB (F + 1) (Nat.le_refl (F + 1)), ?_⟩
    exact ihF B c x (fun i hi => hB i (by omega))

theorem ΨU3m2m_le_phi3form : ∀ (F : Nat) (c : OCode) (x : Nat), x ≤ F + 2 →
    ΨU3m2m F c x ≤ Φ3form (F + 1) c := by
  intro F
  induction F with
  | zero =>
    intro c x hx
    exact ΨU3m2_zero_le_phi3form c x hx
  | succ F ihF =>
    intro c x hx
    rw [ΨU3m2m_succ]
    refine Nat.max_le.mpr ⟨?_, ?_⟩
    · exact ΨU3m2_le_phi3form_aux (F + 1) (F + 1) (Nat.le_refl _) c x hx
    · exact ΨU3m2m_le_of_all F (Φ3form (F + 2) c) c x
        (fun i hi => ΨU3m2_le_phi3form_aux (F + 1) i (by omega) c x hx)

theorem ΨU3m2m_Kbound (c : OCode) (F x : Nat) (hc : codeSize c ≤ F) (hx : x ≤ F) :
    ΨU3m2m F c x ≤ (F + 1) * ((F + 1) + 2) ^ (2 * (F + 1) + 1)
      * ((F + 1) + 1) ^ ((F + 1) + 1) * (Nat.sqrt (F + 1) + 2) ^ ((F + 1) + 1) := by
  refine le_trans (ΨU3m2m_le_phi3form F c x (by omega)) ?_
  unfold Φ3form
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
  · omega
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)
  · exact Nat.pow_le_pow_right (by omega) (by omega)

theorem altQ_lt_Phi3m2_bound : ∀ d, 1 ≤ d →
    altQ d < (3 * d + 5) * ((3 * d + 5) + 2) ^ (2 * (3 * d + 5) + 1)
      * ((3 * d + 5) + 1) ^ ((3 * d + 5) + 1)
      * (Nat.sqrt (3 * d + 5) + 2) ^ ((3 * d + 5) + 1) := by
  intro d hd
  refine lt_of_lt_of_le (altQ_lt_Phi3bound d hd) ?_
  refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_
  · omega
  · refine le_trans (Nat.pow_le_pow_left (show (3 * d + 4) + 2 ≤ (3 * d + 5) + 2 by omega) (2 * (3 * d + 4) + 1)) ?_
    exact Nat.pow_le_pow_right (show (1 : Nat) ≤ (3 * d + 5) + 2 by omega) (show 2 * (3 * d + 4) + 1 ≤ 2 * (3 * d + 5) + 1 by omega)
  · refine le_trans (Nat.pow_le_pow_left (show (3 * d + 4) + 1 ≤ (3 * d + 5) + 1 by omega) ((3 * d + 4) + 1)) ?_
    exact Nat.pow_le_pow_right (show (1 : Nat) ≤ (3 * d + 5) + 1 by omega) (show (3 * d + 4) + 1 ≤ (3 * d + 5) + 1 by omega)
  · refine le_trans (Nat.pow_le_pow_left (show Nat.sqrt (3 * d + 4) + 2 ≤ Nat.sqrt (3 * d + 5) + 2 by have hs := Nat.sqrt_le_sqrt (show 3 * d + 4 ≤ 3 * d + 5 by omega); omega) ((3 * d + 4) + 1)) ?_
    exact Nat.pow_le_pow_right (show (1 : Nat) ≤ Nat.sqrt (3 * d + 5) + 2 by omega) (show (3 * d + 4) + 1 ≤ (3 * d + 5) + 1 by omega)



/-! ## Loop_17 counterexamples and nest actuals

`EBT3_not_le_ΨU3m2` (KERNEL): EBT3 <= ΨU3m2 fails at
c = comp (precChain 1) succ, F=1, x=4: EBT3 = 5
(step prec at snd 4 = 2: 3*1 + 2 + 0) but ΨU3m2 = 4
(comp clamp min (out0Val succ 4 1) 1 = 1 loses the
snd=2 cf effort). Same instance refutes
EBT3 <= ΨU3m2m (max-prefix wrapper value 4).
Prec cf term IS repaired: at loop_16's instance
(comp (precChain 2) succ, F=3, x=3) now
ΨU3m2 = 13 = EBT3 (`ΨU3m2_comp_chain2_succ_three_eq`,
kernel). `ΨU3m2_precChain_nest_le` (KERNEL):
ΨU3m2 F (precChain d) (nestInput d) <= 2*3^d-1
(same-fuel prec prev via ΨU3m2_prec_snd0 reduction
to (i) at smaller sum); hence ΨU3m2 there is
< altQ d0 at K_d for d>=2 (kernel corollary,
GAP-side for the nested family, as loop_16). -/

theorem ΨU3m2_chain1_one_one : ΨU3m2 (precChain 1) 1 1 = 4 := by
  have hpair01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
  have hun1 : (1 : Nat).unpair.1 = 0 := (unpair_of_pair 0 1 1 hpair01).1
  have hun2 : (1 : Nat).unpair.2 = 1 := (unpair_of_pair 0 1 1 hpair01).2
  show ΨU3m2 (.prec .query .query) 1 1 = 4
  rw [ΨU3m2_prec_eq, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
  simp only [ΨU3m2_query]
  show (1 + 1) * (1 : Nat) + 1 + ΨU3m2 (.prec .query .query) 1 (Nat.pair 0 0) = 4
  norm_num [ΨU3m2_prec_snd0, ΨU3m2_query]

theorem out0Val_pairss_fail : ∀ (x F : Nat), F ≤ x →
    out0Val (.pair .succ .succ) x F = x := by
  intro x F hFx
  rw [out0Val_eq_match]
  cases F with
  | zero => simp [OEvalnQ]
  | succ F =>
    have h : OEvalnQ (fun _ => false) (F + 1) (.pair .succ .succ) x = none := by
      by_cases hx : x ≤ F
      · exact absurd hx (by omega)
      · simp [OEvalnQ, hx]
    rw [h]

theorem out0Val_pairss_three_four :
    out0Val (.pair .succ .succ) 3 4 = 24 := by
  have hpair44 : Nat.pair 4 4 = 24 := by rw [pair_eq_local]; norm_num
  have h : OEvalnQ (fun _ => false) 4 (.pair .succ .succ) 3 = some (24, 0) := by
    have hx : (3 : Nat) ≤ 3 := Nat.le_refl 3
    simp [OEvalnQ, hx, hpair44]
  rw [out0Val_eq_match, h]

theorem ΨU3m2_chain1_four_four : ΨU3m2 (precChain 1) 4 4 = 9 := by
  have hpair02 : Nat.pair 0 2 = 4 := by rw [pair_eq_local]; norm_num
  have hun1 : (4 : Nat).unpair.1 = 0 := (unpair_of_pair 0 2 4 hpair02).1
  have hun2 : (4 : Nat).unpair.2 = 2 := (unpair_of_pair 0 2 4 hpair02).2
  have hprev : ΨU3m2 (.prec .query .query) 4 (Nat.pair 0 1) = 4 := by
    have hpair01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
    have hun11 : (1 : Nat).unpair.1 = 0 := (unpair_of_pair 0 1 1 hpair01).1
    have hun21 : (1 : Nat).unpair.2 = 1 := (unpair_of_pair 0 1 1 hpair01).2
    show ΨU3m2 (.prec .query .query) 4 1 = 4
    rw [ΨU3m2_prec_eq, hun11, hun21, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
    simp only [ΨU3m2_query]
    show (1 + 1) * (1 : Nat) + 1 + ΨU3m2 (.prec .query .query) 4 (Nat.pair 0 0) = 4
    norm_num [ΨU3m2_prec_snd0, ΨU3m2_query]
  show ΨU3m2 (.prec .query .query) 4 4 = 9
  rw [ΨU3m2_prec_eq, hun1, hun2, if_neg (by norm_num : ¬ ((2 : Nat) = 0))]
  simp only [ΨU3m2_query]
  show (2 + 1) * (1 : Nat) + (1 + 1)
    + ΨU3m2 (.prec .query .query) 4 (Nat.pair 0 1) = 9
  norm_num [hprev]

theorem ΨU3m2_comp_chain1_pairss_four_three :
    ΨU3m2 (.comp (precChain 1) (.pair .succ .succ)) 4 3 = 9 := by
  rw [ΨU3m2_comp_eq, ΨU3m2_pair_eq, ΨU3m2_succ_leaf,
    out0Val_pairss_three_four, Nat.min_eq_right (by norm_num : (4 : Nat) ≤ 24)]
  simp only [Nat.zero_add]
  exact ΨU3m2_chain1_four_four

theorem EBT3_comp_chain1_pairss_four_three :
    EBT3 4 (.comp (precChain 1) (.pair .succ .succ)) 3 = 24 := by
  have hpair44 : Nat.pair 4 4 = 24 := by rw [pair_eq_local]; norm_num
  have hun124 : (24 : Nat).unpair.1 = 4 := (unpair_of_pair 4 4 24 hpair44).1
  have hun224 : (24 : Nat).unpair.2 = 4 := (unpair_of_pair 4 4 24 hpair44).2
  have hq3 : ∀ (prev : OCode → Nat → Nat) (x : Nat),
      EBT3Step prev 3 .query x = 1 :=
    fun prev x => (EBT3Step_leaf prev 3 x).2.2.2.2
  have h21 : EBT3 1 (precChain 1) 21 = 3 := by
    have hpair41 : Nat.pair 4 1 = 21 := by rw [pair_eq_local]; norm_num
    have hun121 : (21 : Nat).unpair.1 = 4 := (unpair_of_pair 4 1 21 hpair41).1
    have hun221 : (21 : Nat).unpair.2 = 1 := (unpair_of_pair 4 1 21 hpair41).2
    have hq0 : ∀ (prev : OCode → Nat → Nat) (x : Nat),
        EBT3Step prev 0 .query x = 1 :=
      fun prev x => (EBT3Step_leaf prev 0 x).2.2.2.2
    show EBT3Step (EBT3 0) 0 (.prec .query .query) 21 = 3
    rw [EBT3Step_prec, hun121, hun221, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
    simp only [hq0]
    show (1 + 1) * (1 : Nat) + 1 + 0 = 3
    norm_num
  have h22 : EBT3 2 (precChain 1) 22 = 8 := by
    have hpair42 : Nat.pair 4 2 = 22 := by rw [pair_eq_local]; norm_num
    have hun122 : (22 : Nat).unpair.1 = 4 := (unpair_of_pair 4 2 22 hpair42).1
    have hun222 : (22 : Nat).unpair.2 = 2 := (unpair_of_pair 4 2 22 hpair42).2
    have hq1 : ∀ (prev : OCode → Nat → Nat) (x : Nat),
        EBT3Step prev 1 .query x = 1 :=
      fun prev x => (EBT3Step_leaf prev 1 x).2.2.2.2
    show EBT3Step (EBT3 1) 1 (.prec .query .query) 22 = 8
    rw [EBT3Step_prec, hun122, hun222, if_neg (by norm_num : ¬ ((2 : Nat) = 0))]
    simp only [hq1]
    show (2 + 1) * (1 : Nat) + (1 + 1) + EBT3 1 (precChain 1) 21 = 8
    norm_num [h21]
  have h23 : EBT3 3 (precChain 1) 23 = 15 := by
    have hpair43 : Nat.pair 4 3 = 23 := by rw [pair_eq_local]; norm_num
    have hun123 : (23 : Nat).unpair.1 = 4 := (unpair_of_pair 4 3 23 hpair43).1
    have hun223 : (23 : Nat).unpair.2 = 3 := (unpair_of_pair 4 3 23 hpair43).2
    have hq2 : ∀ (prev : OCode → Nat → Nat) (x : Nat),
        EBT3Step prev 2 .query x = 1 :=
      fun prev x => (EBT3Step_leaf prev 2 x).2.2.2.2
    show EBT3Step (EBT3 2) 2 (.prec .query .query) 23 = 15
    rw [EBT3Step_prec, hun123, hun223, if_neg (by norm_num : ¬ ((3 : Nat) = 0))]
    simp only [hq2]
    show (3 + 1) * (1 : Nat) + (1 + 1 + 1) + EBT3 2 (precChain 1) 22 = 15
    norm_num [h22]
  rw [EBT3_succ, EBT3Step_comp, out0Val_pairss_three_four, EBT3Step_pair,
    (EBT3Step_leaf (EBT3 3) 3 3).2.1]
  simp only [Nat.zero_add]
  show EBT3Step (EBT3 3) 3 (.prec .query .query) 24 = 24
  rw [EBT3Step_prec, hun124, hun224, if_neg (by norm_num : ¬ ((4 : Nat) = 0))]
  simp only [hq3]
  show (4 + 1) * (1 : Nat) + (1 + 1 + 1 + 1) + EBT3 3 (precChain 1) 23 = 24
  norm_num [h23]

theorem ΨU3m2_le_ΨU3m2m : ∀ (c : OCode) (F x : Nat),
    ΨU3m2 c F x ≤ ΨU3m2m F c x := by
  intro c F x
  cases F with
  | zero => exact Nat.le_refl _
  | succ F =>
    rw [ΨU3m2m_succ]
    exact Nat.le_max_left _ _

theorem ΨU3m2m_four_comp_chain1_pairss :
    ΨU3m2m 4 (.comp (precChain 1) (.pair .succ .succ)) 3 = 9 := by
  have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
  have hun0_1 : (0 : Nat).unpair.1 = 0 := (unpair_of_pair 0 0 0 hpair00).1
  have hun0_2 : (0 : Nat).unpair.2 = 0 := (unpair_of_pair 0 0 0 hpair00).2
  have hpair01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
  have hun1_1 : (1 : Nat).unpair.1 = 0 := (unpair_of_pair 0 1 1 hpair01).1
  have hun1_2 : (1 : Nat).unpair.2 = 1 := (unpair_of_pair 0 1 1 hpair01).2
  have hpair10 : Nat.pair 1 0 = 2 := by rw [pair_eq_local]; norm_num
  have hun2_1 : (2 : Nat).unpair.1 = 1 := (unpair_of_pair 1 0 2 hpair10).1
  have hun2_2 : (2 : Nat).unpair.2 = 0 := (unpair_of_pair 1 0 2 hpair10).2
  have hpair11 : Nat.pair 1 1 = 3 := by rw [pair_eq_local]; norm_num
  have hun3_1 : (3 : Nat).unpair.1 = 1 := (unpair_of_pair 1 1 3 hpair11).1
  have hun3_2 : (3 : Nat).unpair.2 = 1 := (unpair_of_pair 1 1 3 hpair11).2
  have hle3 : ΨU3m2m 3 (.comp (precChain 1) (.pair .succ .succ)) 3 ≤ 9 := by
    refine ΨU3m2m_le_of_all 3 9 _ _ (fun i hi => ?_)
    interval_cases i
    · norm_num [ΨU3m2_comp_eq, ΨU3m2_pair_eq, ΨU3m2_succ_leaf,
        out0Val_pairss_fail, ΨU3m2_prec_snd0, ΨU3m2_query,
        show ΨU3m2 (precChain 1) 0 0 = 1 from by
          show ΨU3m2 (.prec .query .query) 0 (Nat.pair 0 0) = 1
          rw [ΨU3m2_prec_snd0, ΨU3m2_query]]
    · norm_num [ΨU3m2_comp_eq, ΨU3m2_pair_eq, ΨU3m2_succ_leaf,
        out0Val_pairss_fail, ΨU3m2_chain1_one_one]
    · norm_num [ΨU3m2_comp_eq, ΨU3m2_pair_eq, ΨU3m2_succ_leaf,
        out0Val_pairss_fail]
      show ΨU3m2 (.prec .query .query) 2 2 ≤ 9
      norm_num [ΨU3m2_prec_eq, hun2_1, hun2_2, ΨU3m2_query]
    · norm_num [ΨU3m2_comp_eq, ΨU3m2_pair_eq, ΨU3m2_succ_leaf,
        out0Val_pairss_fail]
      show ΨU3m2 (.prec .query .query) 3 3 ≤ 9
      norm_num [ΨU3m2_prec_eq, hun3_1, hun3_2, ΨU3m2_query,
        ΨU3m2_prec_snd0, EBSumOfC]
  rw [ΨU3m2m_succ, ΨU3m2_comp_chain1_pairss_four_three]
  show max (9 : Nat) (ΨU3m2m 3 (.comp (precChain 1) (.pair .succ .succ)) 3) = 9
  omega

/-- EBT3 <= ΨU3m2 fails at the comp clamp term:
EBT3 4 (comp (precChain 1) (pair succ succ)) 3 = 24
> ΨU3m2 = 9 (clamped cf input min 24 4 = 4 loses the
snd=4 prec effort at the pair output 24). -/
theorem EBT3_not_le_ΨU3m2 : ¬ ∀ (c : OCode) (F x : Nat), x ≤ F →
    EBT3 F c x ≤ ΨU3m2 c F x := by
  intro h
  have hh := h (.comp (precChain 1) (.pair .succ .succ)) 4 3 (by norm_num)
  rw [EBT3_comp_chain1_pairss_four_three,
    ΨU3m2_comp_chain1_pairss_four_three] at hh
  omega

/-- EBT3 <= ΨU3m2m also fails at the same instance
(max-prefix wrapper value 9 < 24). -/
theorem EBT3_not_le_ΨU3m2m : ¬ ∀ (c : OCode) (F x : Nat), x ≤ F →
    EBT3 F c x ≤ ΨU3m2m F c x := by
  intro h
  have hh := h (.comp (precChain 1) (.pair .succ .succ)) 4 3 (by norm_num)
  rw [EBT3_comp_chain1_pairss_four_three,
    ΨU3m2m_four_comp_chain1_pairss] at hh
  omega


theorem ΨU3m2_chain1_three_one : ΨU3m2 (precChain 1) 3 1 = 4 := by
  have hpair01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
  have hun1 : (1 : Nat).unpair.1 = 0 := (unpair_of_pair 0 1 1 hpair01).1
  have hun2 : (1 : Nat).unpair.2 = 1 := (unpair_of_pair 0 1 1 hpair01).2
  show ΨU3m2 (.prec .query .query) 3 1 = 4
  rw [ΨU3m2_prec_eq, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
  simp only [ΨU3m2_query]
  show (1 + 1) * (1 : Nat) + 1 + ΨU3m2 (.prec .query .query) 3 (Nat.pair 0 0) = 4
  norm_num [ΨU3m2_prec_snd0, ΨU3m2_query]

theorem ΨU3m2_chain2_three_two : ΨU3m2 (precChain 2) 3 2 = 4 := by
  have hpair10 : Nat.pair 1 0 = 2 := by rw [pair_eq_local]; norm_num
  show ΨU3m2 (.prec (precChain 1) .query) 3 2 = 4
  rw [← hpair10, ΨU3m2_prec_snd0]
  exact ΨU3m2_chain1_three_one

theorem ΨU3m2_comp_chain2_succ_three_eq :
    ΨU3m2 (.comp (precChain 2) .succ) 3 3 = 13 := by
  have hpair11 : Nat.pair 1 1 = 3 := by rw [pair_eq_local]; norm_num
  have hun1 : (3 : Nat).unpair.1 = 1 := (unpair_of_pair 1 1 3 hpair11).1
  have hun2 : (3 : Nat).unpair.2 = 1 := (unpair_of_pair 1 1 3 hpair11).2
  rw [ΨU3m2_comp_eq, ΨU3m2_succ_leaf, out0Val_succ_fail 3 3 (Nat.le_refl 3),
    min_eq_left (Nat.le_refl 3), Nat.zero_add]
  show ΨU3m2 (.prec (precChain 1) .query) 3 3 = 13
  rw [ΨU3m2_prec_eq, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
  simp only [ΨU3m2_query]
  have hcf1 : ΨU3m2 (precChain 1) 3 1 = 4 := ΨU3m2_chain1_three_one
  have hpair10 : Nat.pair 1 0 = 2 := by rw [pair_eq_local]; norm_num
  rw [hcf1]
  show (1 + 1) * (4 : Nat) + 1 + ΨU3m2 (precChain 2) 3 2 = 13
  norm_num [ΨU3m2_chain2_three_two]

theorem ΨU3m2_precChain_nest_zero_le : ∀ d,
    ΨU3m2 (precChain d) 0 (nestInput d) ≤ 2 * 3 ^ d - 1 := by
  intro d
  induction d with
  | zero =>
    show ΨU3m2 .query 0 0 ≤ 2 * 3 ^ 0 - 1
    rw [ΨU3m2_query]
    norm_num
  | succ d ih =>
    have hun1 : (nestInput (d + 1)).unpair.1 = nestInput d := by
      show (Nat.pair (nestInput d) 1).unpair.1 = nestInput d
      rw [Nat.unpair_pair]
    have hun2 : (nestInput (d + 1)).unpair.2 = 1 := by
      show (Nat.pair (nestInput d) 1).unpair.2 = 1
      rw [Nat.unpair_pair]
    have h3 : (3 : Nat) ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
    have hp : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    show ΨU3m2 (.prec (precChain d) .query) 0 (nestInput (d + 1)) ≤ _
    rw [ΨU3m2_prec_eq, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
    simp only [ΨU3m2_query]
    have hprev : ΨU3m2 (.prec (precChain d) .query) 0 (Nat.pair (nestInput d) 0)
        ≤ 2 * 3 ^ d - 1 := by
      rw [ΨU3m2_prec_snd0]
      exact ih
    have hprev' : ΨU3m2 (.prec (precChain d) .query) 0
          (Nat.pair (nestInput d) (1 - 1)) ≤ 2 * 3 ^ d - 1 := by
      rw [show (1 : Nat) - 1 = 0 from rfl]
      exact hprev
    show (1 + 1) * ΨU3m2 (precChain d) 0 (nestInput d) + 1
      + ΨU3m2 (.prec (precChain d) .query) 0 (Nat.pair (nestInput d) (1 - 1))
      ≤ 2 * 3 ^ (d + 1) - 1
    omega

theorem ΨU3m2_precChain_nest_le_aux : ∀ (N F d : Nat), F + d ≤ N →
    ΨU3m2 (precChain d) F (nestInput d) ≤ 2 * 3 ^ d - 1 := by
  intro N
  induction N with
  | zero =>
    intro F d hFd
    have hF : F = 0 := by omega
    have hd : d = 0 := by omega
    subst hF; subst hd
    show ΨU3m2 .query 0 0 ≤ 2 * 3 ^ 0 - 1
    rw [ΨU3m2_query]
    norm_num
  | succ N ihN =>
    intro F d hFd
    have h3 : (3 : Nat) ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
    have hp : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
    cases F with
    | zero =>
      show ΨU3m2 (precChain d) 0 (nestInput d) ≤ 2 * 3 ^ d - 1
      exact ΨU3m2_precChain_nest_zero_le d
    | succ F =>
      cases d with
      | zero =>
        show ΨU3m2 .query (F + 1) 0 ≤ 2 * 3 ^ 0 - 1
        rw [ΨU3m2_query]
        norm_num
      | succ d =>
        have hun1 : (nestInput (d + 1)).unpair.1 = nestInput d := by
          show (Nat.pair (nestInput d) 1).unpair.1 = nestInput d
          rw [Nat.unpair_pair]
        have hun2 : (nestInput (d + 1)).unpair.2 = 1 := by
          show (Nat.pair (nestInput d) 1).unpair.2 = 1
          rw [Nat.unpair_pair]
        show ΨU3m2 (.prec (precChain d) .query) (F + 1) (nestInput (d + 1)) ≤ _
        rw [ΨU3m2_prec_eq, hun1, hun2, if_neg (by norm_num : ¬ ((1 : Nat) = 0))]
        simp only [ΨU3m2_query]
        have hcf1 : ΨU3m2 (precChain d) (F + 1) (nestInput d)
            ≤ 2 * 3 ^ d - 1 :=
          ihN (F + 1) d (by omega)
        have hprev : ΨU3m2 (.prec (precChain d) .query) (F + 1)
              (Nat.pair (nestInput d) 0) ≤ 2 * 3 ^ d - 1 := by
          rw [ΨU3m2_prec_snd0]
          exact ihN (F + 1) d (by omega)
        have hprev' : ΨU3m2 (.prec (precChain d) .query) (F + 1)
              (Nat.pair (nestInput d) (1 - 1)) ≤ 2 * 3 ^ d - 1 := by
          rw [show (1 : Nat) - 1 = 0 from rfl]
          exact hprev
        show (1 + 1) * ΨU3m2 (precChain d) (F + 1) (nestInput d) + 1
          + ΨU3m2 (.prec (precChain d) .query) (F + 1)
            (Nat.pair (nestInput d) (1 - 1))
          ≤ 2 * 3 ^ (d + 1) - 1
        omega

theorem ΨU3m2_precChain_nest_le : ∀ (F d : Nat),
    ΨU3m2 (precChain d) F (nestInput d) ≤ 2 * 3 ^ d - 1 :=
  fun F d => ΨU3m2_precChain_nest_le_aux (F + d) F d (Nat.le_refl _)

theorem ΨU3m2_precChain_nest_lt_altQ : ∀ (F d : Nat), 2 ≤ d →
    ΨU3m2 (precChain d) F (nestInput d)
      < altQ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) := by
  intro F d hd
  have hK : (2 * d + 1) * (d + 2) ≤ (2 * d + 1) * (nestInput d + 1) :=
    Nat.mul_le_mul_left _ (by have hh := nestInput_ge d hd; omega)
  have hd2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
  have hd0 : d + 1 ≤ (((2 * d + 1) * (nestInput d + 1)) - 4) / 3 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : (0 : Nat) < 3)]
    have e : (2 * d + 1) * (d + 2) = 2 * (d * d) + 5 * d + 2 := by ring
    omega
  have hp : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  refine lt_of_le_of_lt (ΨU3m2_precChain_nest_le F d) ?_
  calc 2 * 3 ^ d - 1 < 2 * 3 ^ d := by omega
    _ ≤ 3 * 3 ^ d := Nat.mul_le_mul_right _ (by norm_num)
    _ = 3 ^ (d + 1) := by ring
    _ ≤ 3 ^ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) :=
        Nat.pow_le_pow_right (by norm_num) hd0
    _ ≤ altQ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) := altQ_ge_pow3 _



#print axioms ΨU3m2_le_phi3form_aux
#print axioms ΨU3m2_le_phi3form
#print axioms ΨU3m2m_mono_le
#print axioms ΨU3m2m_le_phi3form
#print axioms ΨU3m2m_Kbound
#print axioms altQ_lt_Phi3m2_bound

#print axioms EBT3_not_le_ΨU3m2
#print axioms EBT3_not_le_ΨU3m2m
#print axioms ΨU3m2_comp_chain2_succ_three_eq
#print axioms ΨU3m2_precChain_nest_le
/-! ## Loop_collapse_19: vBoundU-snd envelope and ΨU3m2-v2

Comp-envelope term (loop_18 D5): EBT3 charges cf at the
unclamped actual `out0Val cg x F`, ΨU3m2 charges at the clamp
`min (out0Val cg x F) F` and loses prec effort at snd>√F
outputs (kernel counterexample loop_18: out=24, snd=4, F=4).
Here: (i) `out0Val_le_max_vBoundU`/`snd_out0Val_le` replay the
`vBoundU` empty-output envelope (SquaredBoundShadow sqbound_05,
attribution) and bound fst/snd coordinates of the actual output
by `sqrt (max x (vBoundU F cg x))`; (ii) `Ψv2` is the unclamped
same-fuel cap (comp at actual out0Val, prec cg sum at unclamped
inputs `out0Val prec · (F-1)` matching EBT3Step, prec prev term
`max (prev-fuel) (same-fuel)` so EBT3 domination closes);
(iii) uniform envelope `U` (below) charges cf by the envelope
input `max x (vBoundU F cg x)` only. -/

theorem out0Val_le_max_vBoundU (c : OCode) (x F : Nat) :
    out0Val c x F ≤ max x (vBoundU F c x) := by
  rw [out0Val_eq_match]
  cases h : OEvalnQ (fun _ => false) F c x with
  | none => exact Nat.le_max_left _ _
  | some p =>
    obtain ⟨y, q⟩ := p
    exact le_trans (eval_empty_output_le_vBoundU F c x y q h)
      (Nat.le_max_right _ _)

theorem snd_out0Val_le_sqrt_env (c : OCode) (x F : Nat) :
    (out0Val c x F).unpair.2 ≤ Nat.sqrt (max x (vBoundU F c x)) :=
  le_trans (snd_unpair_le_sqrt_local _)
    (Nat.sqrt_le_sqrt (out0Val_le_max_vBoundU c x F))

theorem fst_out0Val_le_sqrt_env (c : OCode) (x F : Nat) :
    (out0Val c x F).unpair.1 ≤ Nat.sqrt (max x (vBoundU F c x)) :=
  le_trans (fst_unpair_le_sqrt_local _)
    (Nat.sqrt_le_sqrt (out0Val_le_max_vBoundU c x F))

/-- Ψv2 prec recursion on snd at fixed fuel `F` (the fuel
argument of Ψv2): cf term same-fuel, cg sum at unclamped inputs
with `out0Val prec · (F-1)` (matching EBT3Step at step `F-1`),
prev term `max (prev prec (pair a m)) (same-fuel prec at m)`. -/
def Ψv2prec (U : OCode → Nat → Nat) (prev : OCode → Nat → Nat)
    (F : Nat) (cf cg : OCode) (a : Nat) : Nat → Nat
  | 0 => U cf a
  | m + 1 => (m + 2) * U cf a
      + EBSumOfC (fun j => U cg
          (Nat.pair a (Nat.pair j
            (out0Val (.prec cf cg) (Nat.pair a j) (F - 1))))) m
      + max (prev (.prec cf cg) (Nat.pair a m))
          (Ψv2prec U prev F cf cg a m)

theorem Ψv2prec_congr {U1 U2 : OCode → Nat → Nat}
    (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (a : Nat)
    (hf : ∀ y, U1 cf y = U2 cf y) (hg : ∀ y, U1 cg y = U2 cg y) :
    ∀ m, Ψv2prec U1 prev F cf cg a m = Ψv2prec U2 prev F cf cg a m := by
  intro m
  induction m with
  | zero => exact hf a
  | succ m ih =>
    show (m + 2) * U1 cf a
        + EBSumOfC (fun j => U1 cg
            (Nat.pair a (Nat.pair j
              (out0Val (.prec cf cg) (Nat.pair a j) (F - 1))))) m
        + max (prev (.prec cf cg) (Nat.pair a m)) (Ψv2prec U1 prev F cf cg a m)
      = (m + 2) * U2 cf a
        + EBSumOfC (fun j => U2 cg
            (Nat.pair a (Nat.pair j
              (out0Val (.prec cf cg) (Nat.pair a j) (F - 1))))) m
        + max (prev (.prec cf cg) (Nat.pair a m)) (Ψv2prec U2 prev F cf cg a m)
    rw [hf a, ih]
    congr 1
    congr 1
    exact EBSumOfC_congr (fun j _ => hg _)

/-- Ψv2 code recursion at fixed fuel-step `(prev, F)`: comp at
unclamped `out0Val cg x F`, rfind' clause literally EBT3Step's
EBT2 sum (so EBT3 domination at rfind' is equality). -/
def Ψv2aux (prev : OCode → Nat → Nat) (F : Nat) : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | _, .zero, _ => 0
  | _, .succ, _ => 0
  | _, .left, _ => 0
  | _, .right, _ => 0
  | _, .query, _ => 1
  | d + 1, .pair cf cg, x =>
      Ψv2aux prev F d cf x + Ψv2aux prev F d cg x
  | d + 1, .comp cf cg, x =>
      Ψv2aux prev F d cg x + Ψv2aux prev F d cf (out0Val cg x F)
  | d + 1, .prec cf cg, x =>
      Ψv2prec (Ψv2aux prev F d) prev F cf cg x.unpair.1 x.unpair.2
  | d + 1, .rfind' cf, x => EBSumOfC
      (fun k => EBT2 F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F)

/-- Ψv2: unclamped same-fuel cap, fuel recursion with prec prev
term supplied by Ψv2prec's max (prev-fuel term is `Ψv2 F`). -/
def Ψv2 : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | F + 1, c, x => Ψv2aux (Ψv2 F) (F + 1) (codeSize c) c x

theorem Ψv2aux_irrel (prev : OCode → Nat → Nat) (F : Nat) :
    ∀ (d e : Nat) (c : OCode) (x : Nat),
      codeSize c ≤ d → codeSize c ≤ e →
      Ψv2aux prev F d c x = Ψv2aux prev F e c x := by
  intro d
  induction d with
  | zero =>
    intro e c x hd _
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro e c x hd he
    cases e with
    | zero =>
      have := codeSize_pos c
      omega
    | succ e =>
      cases c with
      | zero => rfl
      | succ => rfl
      | left => rfl
      | right => rfl
      | query => rfl
      | pair cf cg =>
        show Ψv2aux prev F d cf x + Ψv2aux prev F d cg x
          = Ψv2aux prev F e cf x + Ψv2aux prev F e cg x
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf x hcf hcfe, ih e cg x hcg hcge]
      | comp cf cg =>
        show Ψv2aux prev F d cg x + Ψv2aux prev F d cf (out0Val cg x F)
          = Ψv2aux prev F e cg x + Ψv2aux prev F e cf (out0Val cg x F)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cg x hcg hcge, ih e cf _ hcf hcfe]
      | prec cf cg =>
        show Ψv2prec (Ψv2aux prev F d) prev F cf cg x.unpair.1 x.unpair.2
          = Ψv2prec (Ψv2aux prev F e) prev F cf cg x.unpair.1 x.unpair.2
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        exact Ψv2prec_congr prev F cf cg x.unpair.1
          (fun y => ih e cf y hcf hcfe) (fun y => ih e cg y hcg hcge) x.unpair.2
      | rfind' cf => rfl

theorem Ψv2aux_eq (F d : Nat) (c : OCode) (x : Nat) (h : codeSize c ≤ d) :
    Ψv2aux (Ψv2 F) (F + 1) d c x = Ψv2 (F + 1) c x :=
  Ψv2aux_irrel (Ψv2 F) (F + 1) d (codeSize c) c x h (Nat.le_refl _)

theorem Ψv2_pair_eq (cf cg : OCode) (F x : Nat) :
    Ψv2 (F + 1) (.pair cf cg) x = Ψv2 (F + 1) cf x + Ψv2 (F + 1) cg x := by
  have h1 : Ψv2 (F + 1) (.pair cf cg) x
      = Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg + 1) (.pair cf cg) x :=
    (Ψv2aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg) cf x
      + Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg) cg x = _
  rw [Ψv2aux_eq F _ _ _ (by omega), Ψv2aux_eq F _ _ _ (by omega)]

theorem Ψv2_comp_eq (cf cg : OCode) (F x : Nat) :
    Ψv2 (F + 1) (.comp cf cg) x
      = Ψv2 (F + 1) cg x + Ψv2 (F + 1) cf (out0Val cg x (F + 1)) := by
  have h1 : Ψv2 (F + 1) (.comp cf cg) x
      = Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg + 1) (.comp cf cg) x :=
    (Ψv2aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg) cg x
      + Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg) cf (out0Val cg x (F + 1)) = _
  rw [Ψv2aux_eq F _ _ _ (by omega), Ψv2aux_eq F _ _ _ (by omega)]

theorem Ψv2_rfind_eq (cf : OCode) (F x : Nat) :
    Ψv2 (F + 1) (.rfind' cf) x = EBSumOfC
      (fun k => EBT2 (F + 1) cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1)) := by
  have h1 : Ψv2 (F + 1) (.rfind' cf) x
      = Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + 1) (.rfind' cf) x :=
    (Ψv2aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  rfl

theorem Ψv2_prec_eq (cf cg : OCode) (F x : Nat) :
    Ψv2 (F + 1) (.prec cf cg) x
      = if x.unpair.2 = 0 then Ψv2 (F + 1) cf x.unpair.1
        else (x.unpair.2 + 1) * Ψv2 (F + 1) cf x.unpair.1
          + EBSumOfC (fun j => Ψv2 (F + 1) cg
              (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
              (x.unpair.2 - 1)
          + max (Ψv2 F (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)))
              (Ψv2 (F + 1) (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))) := by
  have h1 : Ψv2 (F + 1) (.prec cf cg) x
      = Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg + 1) (.prec cf cg) x :=
    (Ψv2aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Ψv2prec (Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg)) (Ψv2 F)
      (F + 1) cf cg x.unpair.1 x.unpair.2 = _
  cases hsnd : x.unpair.2 with
  | zero =>
    show Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg) cf x.unpair.1 = _
    rw [Ψv2aux_eq F _ _ _ (by omega), if_pos rfl]
  | succ m' =>
    show (m' + 2) * Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg) cf x.unpair.1
        + EBSumOfC (fun j => Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg) cg
            (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F)))) m'
        + max (Ψv2 F (.prec cf cg) (Nat.pair x.unpair.1 m'))
            (Ψv2prec (Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg)) (Ψv2 F)
              (F + 1) cf cg x.unpair.1 m') = _
    have hprev : Ψv2prec (Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg))
          (Ψv2 F) (F + 1) cf cg x.unpair.1 m'
        = Ψv2 (F + 1) (.prec cf cg) (Nat.pair x.unpair.1 m') := by
      show Ψv2prec (Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg)) (Ψv2 F)
          (F + 1) cf cg x.unpair.1 m'
        = Ψv2aux (Ψv2 F) (F + 1) (codeSize (.prec cf cg)) (.prec cf cg)
          (Nat.pair x.unpair.1 m')
      rw [show codeSize (.prec cf cg) = (codeSize cf + codeSize cg) + 1 by
        simp only [codeSize]; ring]
      show Ψv2prec (Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg)) (Ψv2 F)
          (F + 1) cf cg x.unpair.1 m'
        = Ψv2prec (Ψv2aux (Ψv2 F) (F + 1) (codeSize cf + codeSize cg)) (Ψv2 F)
          (F + 1) cf cg (Nat.pair x.unpair.1 m').unpair.1 (Nat.pair x.unpair.1 m').unpair.2
      rw [Nat.unpair_pair]
    rw [Ψv2aux_eq F _ _ _ (by omega), hprev, if_neg (by omega)]
    congr 1
    · congr 1
      exact EBSumOfC_congr (fun j _ => Ψv2aux_eq F _ _ _ (by omega))

theorem Ψv2_query_succ : ∀ (F x : Nat), Ψv2 (F + 1) .query x = 1 :=
  fun F x => rfl

theorem Ψv2_succ_leaf_succ : ∀ (F x : Nat), Ψv2 (F + 1) .succ x = 0 :=
  fun F x => rfl

theorem Ψv2_zero_leaf_succ : ∀ (F x : Nat), Ψv2 (F + 1) .zero x = 0 :=
  fun F x => rfl

theorem Ψv2_prec_snd0_succ (cf cg : OCode) (F a : Nat) :
    Ψv2 (F + 1) (.prec cf cg) (Nat.pair a 0) = Ψv2 (F + 1) cf a := by
  rw [Ψv2_prec_eq]
  have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
  have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
  rw [hun1, hun2, if_pos rfl]

/-- EBT3 <= Ψv2 for all fuels/codes/inputs (kernel): comp at
actual out0Val (matches EBT3Step), prec cf same-fuel (code IH),
prec cg sum at matching unclamped inputs, prec prev at fuel-1
dominated by the max term (fuel IH), rfind' equality. -/
theorem EBT3_le_Ψv2 : ∀ (F : Nat) (c : OCode) (x : Nat),
    EBT3 F c x ≤ Ψv2 F c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x
      rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).1, Ψv2_zero_leaf_succ]
    | succ =>
      intro x
      rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).2.1, Ψv2_succ_leaf_succ]
    | left =>
      intro x
      rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).2.2.1]
      show (0 : Nat) ≤ Ψv2 (F + 1) .left x
      exact Nat.zero_le _
    | right =>
      intro x
      rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).2.2.2.1]
      show (0 : Nat) ≤ Ψv2 (F + 1) .right x
      exact Nat.zero_le _
    | query =>
      intro x
      rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).2.2.2.2, Ψv2_query_succ]
    | pair cf cg ihf ihg =>
      intro x
      rw [EBT3_succ, EBT3Step_pair, Ψv2_pair_eq]
      exact Nat.add_le_add (ihf x) (ihg x)
    | comp cf cg ihf ihg =>
      intro x
      rw [EBT3_succ, EBT3Step_comp, Ψv2_comp_eq]
      exact Nat.add_le_add (ihg x) (ihf _)
    | prec cf cg ihf ihg =>
      intro x
      rw [EBT3_succ, EBT3Step_prec, Ψv2_prec_eq]
      by_cases hsnd : x.unpair.2 = 0
      · rw [if_pos hsnd, if_pos hsnd]
        exact ihf _
      · rw [if_neg hsnd, if_neg hsnd]
        refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
        · exact Nat.mul_le_mul_left _ (ihf _)
        · exact EBSumOfC_mono_f (fun j => ihg _) _
        · exact le_trans (ihF (.prec cf cg) _) (Nat.le_max_left _ _)
    | rfind' cf _ =>
      intro x
      rw [EBT3_succ, EBT3Step_rfind, Ψv2_rfind_eq]

/-- Ψv2 precChain-1 lower bound (kernel): at fuel ≥1,
Ψv2 (prec query query) at pair a m is at least (m+1)^2
(cf term (m+1)·1, cg sum m·1, prev same-fuel chain). -/
theorem Ψv2_precChain1_ge_sq : ∀ (F a m : Nat), 1 ≤ F →
    (m + 1) * (m + 1) ≤ Ψv2 F (precChain 1) (Nat.pair a m) := by
  intro F
  cases F with
  | zero => intro a m hF; omega
  | succ F =>
    intro a m _
    induction m with
    | zero =>
      show (0 + 1) * (0 + 1) ≤ Ψv2 (F + 1) (.prec .query .query) (Nat.pair a 0)
      rw [Ψv2_prec_snd0_succ, Ψv2_query_succ]
    | succ m ih =>
      have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by rw [Nat.unpair_pair]
      have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by rw [Nat.unpair_pair]
      show (m + 1 + 1) * (m + 1 + 1)
        ≤ Ψv2 (F + 1) (.prec .query .query) (Nat.pair a (m + 1))
      rw [Ψv2_prec_eq, hun1, hun2, if_neg (by omega : ¬ ((m + 1 : Nat) = 0))]
      have hsum : EBSumOfC (fun j => Ψv2 (F + 1) .query
            (Nat.pair a (Nat.pair j
              (out0Val (.prec .query .query) (Nat.pair a j) F)))) (m + 1 - 1)
          = m + 1 := by
        have e1 : EBSumOfC (fun j => Ψv2 (F + 1) .query
              (Nat.pair a (Nat.pair j
                (out0Val (.prec .query .query) (Nat.pair a j) F)))) (m + 1 - 1)
            = EBSumOfC (fun _ => (1 : Nat)) (m + 1 - 1) :=
          EBSumOfC_congr (fun j _ => Ψv2_query_succ F _)
        rw [e1, EBSumOfC_const]
        simp
      have hprev : (m + 1) * (m + 1)
          ≤ max (Ψv2 F (.prec .query .query) (Nat.pair a (m + 1 - 1)))
              (Ψv2 (F + 1) (.prec .query .query) (Nat.pair a (m + 1 - 1))) := by
        refine le_trans ih ?_
        have e2 : m + 1 - 1 = m := by omega
        rw [e2]
        exact Nat.le_max_right _ _
      rw [Ψv2_query_succ, hsum]
      have e3 : (m + 1 + 1) * (m + 1 + 1) = (m + 1) * (m + 1) + (2 * m + 3) := by ring
      rw [e3]
      omega

/-- Uniform envelope prec recursion: `aB`/`m` bound the fst/snd
coordinates of any visited input; cg inputs are charged at the
envelope `pair aB (pair j (max (pair aB j) (vBoundU F prec (pair aB j))))`;
prev term is `max prevCap (same-recursion prev)`. -/
def Uprec (U : OCode → Nat → Nat) (prevCap : Nat) (F : Nat)
    (cf cg : OCode) (aB : Nat) : Nat → Nat
  | 0 => U cf aB
  | m + 1 => (m + 2) * U cf aB
      + EBSumOfC (fun j => U cg (Nat.pair aB (Nat.pair j
          (max (Nat.pair aB j) (vBoundU F (.prec cf cg) (Nat.pair aB j)))))) m
      + max prevCap (Uprec U prevCap F cf cg aB m)

theorem Uprec_congr {U1 U2 : OCode → Nat → Nat} (prevCap : Nat) (F : Nat)
    (cf cg : OCode) (aB : Nat)
    (hf : ∀ y, U1 cf y = U2 cf y) (hg : ∀ y, U1 cg y = U2 cg y) :
    ∀ m, Uprec U1 prevCap F cf cg aB m = Uprec U2 prevCap F cf cg aB m := by
  intro m
  induction m with
  | zero => exact hf aB
  | succ m ih =>
    show (m + 2) * U1 cf aB
        + EBSumOfC (fun j => U1 cg (Nat.pair aB (Nat.pair j
            (max (Nat.pair aB j) (vBoundU F (.prec cf cg) (Nat.pair aB j)))))) m
        + max prevCap (Uprec U1 prevCap F cf cg aB m)
      = (m + 2) * U2 cf aB
        + EBSumOfC (fun j => U2 cg (Nat.pair aB (Nat.pair j
            (max (Nat.pair aB j) (vBoundU F (.prec cf cg) (Nat.pair aB j)))))) m
        + max prevCap (Uprec U2 prevCap F cf cg aB m)
    rw [hf aB, ih]
    congr 1
    congr 1
    exact EBSumOfC_congr (fun j _ => hg _)

/-- Uniform envelope code recursion at fixed `(prevU, F)`: `B`
bounds every visited input; comp feeds cf the envelope input
`max B (vBoundU F cg B)`; rfind' charges `(sqrt F + 2)` copies of
the max of the ΨU2 uniform cap and the envelope at visited
inputs `pair (sqrt B) (sqrt B + sqrt F)`. -/
def Uaux (prevU : OCode → Nat → Nat) (F : Nat) :
    Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | _, .zero, _ => 0
  | _, .succ, _ => 0
  | _, .left, _ => 0
  | _, .right, _ => 0
  | _, .query, _ => 1
  | d + 1, .pair cf cg, B =>
      Uaux prevU F d cf B + Uaux prevU F d cg B
  | d + 1, .comp cf cg, B =>
      Uaux prevU F d cg B + Uaux prevU F d cf (max B (vBoundU F cg B))
  | d + 1, .prec cf cg, B =>
      Uprec (Uaux prevU F d)
        (prevU (.prec cf cg) (Nat.pair (Nat.sqrt B) (Nat.sqrt B)))
        F cf cg (Nat.sqrt B) (Nat.sqrt B)
  | d + 1, .rfind' cf, B => (Nat.sqrt F + 2) * max
      (ΨU2 cf (max F (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt F))))
      (Uaux prevU F d cf (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt F)))

/-- Uniform envelope `U F c B`: bounds Ψv2/ΨU3m2 effort of `c`
at any input `≤ B` (kernel, below). Fuel recursion supplies the
prec prev-fuel cap. -/
def U : Nat → OCode → Nat → Nat
  | 0, c, B => Uaux (fun _ _ => 0) 0 (codeSize c) c B
  | F + 1, c, B => Uaux (U F) (F + 1) (codeSize c) c B

theorem Uaux_irrel (prevU : OCode → Nat → Nat) (F : Nat) :
    ∀ (d e : Nat) (c : OCode) (B : Nat),
      codeSize c ≤ d → codeSize c ≤ e →
      Uaux prevU F d c B = Uaux prevU F e c B := by
  intro d
  induction d with
  | zero =>
    intro e c B hd _
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro e c B hd he
    cases e with
    | zero =>
      have := codeSize_pos c
      omega
    | succ e =>
      cases c with
      | zero => rfl
      | succ => rfl
      | left => rfl
      | right => rfl
      | query => rfl
      | pair cf cg =>
        show Uaux prevU F d cf B + Uaux prevU F d cg B
          = Uaux prevU F e cf B + Uaux prevU F e cg B
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf B hcf hcfe, ih e cg B hcg hcge]
      | comp cf cg =>
        show Uaux prevU F d cg B + Uaux prevU F d cf (max B (vBoundU F cg B))
          = Uaux prevU F e cg B + Uaux prevU F e cf (max B (vBoundU F cg B))
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cg B hcg hcge, ih e cf _ hcf hcfe]
      | prec cf cg =>
        show Uprec (Uaux prevU F d)
            (prevU (.prec cf cg) (Nat.pair (Nat.sqrt B) (Nat.sqrt B)))
            F cf cg (Nat.sqrt B) (Nat.sqrt B)
          = Uprec (Uaux prevU F e)
            (prevU (.prec cf cg) (Nat.pair (Nat.sqrt B) (Nat.sqrt B)))
            F cf cg (Nat.sqrt B) (Nat.sqrt B)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        exact Uprec_congr _ F cf cg (Nat.sqrt B)
          (fun y => ih e cf y hcf hcfe) (fun y => ih e cg y hcg hcge) (Nat.sqrt B)
      | rfind' cf =>
        show (Nat.sqrt F + 2) * max
            (ΨU2 cf (max F (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt F))))
            (Uaux prevU F d cf (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt F)))
          = (Nat.sqrt F + 2) * max
            (ΨU2 cf (max F (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt F))))
            (Uaux prevU F e cf (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt F)))
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf _ hcf hcfe]

theorem Uaux_eq (F d : Nat) (c : OCode) (B : Nat) (h : codeSize c ≤ d) :
    Uaux (U F) (F + 1) d c B = U (F + 1) c B :=
  Uaux_irrel (U F) (F + 1) d (codeSize c) c B h (Nat.le_refl _)

theorem U_pair_eq (cf cg : OCode) (F B : Nat) :
    U (F + 1) (.pair cf cg) B = U (F + 1) cf B + U (F + 1) cg B := by
  have h1 : U (F + 1) (.pair cf cg) B
      = Uaux (U F) (F + 1) (codeSize cf + codeSize cg + 1) (.pair cf cg) B :=
    (Uaux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Uaux (U F) (F + 1) (codeSize cf + codeSize cg) cf B
      + Uaux (U F) (F + 1) (codeSize cf + codeSize cg) cg B = _
  rw [Uaux_eq F _ _ _ (by omega), Uaux_eq F _ _ _ (by omega)]

theorem U_comp_eq (cf cg : OCode) (F B : Nat) :
    U (F + 1) (.comp cf cg) B
      = U (F + 1) cg B + U (F + 1) cf (max B (vBoundU (F + 1) cg B)) := by
  have h1 : U (F + 1) (.comp cf cg) B
      = Uaux (U F) (F + 1) (codeSize cf + codeSize cg + 1) (.comp cf cg) B :=
    (Uaux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Uaux (U F) (F + 1) (codeSize cf + codeSize cg) cg B
      + Uaux (U F) (F + 1) (codeSize cf + codeSize cg) cf (max B (vBoundU (F + 1) cg B)) = _
  rw [Uaux_eq F _ _ _ (by omega), Uaux_eq F _ _ _ (by omega)]

theorem U_rfind_eq (cf : OCode) (F B : Nat) :
    U (F + 1) (.rfind' cf) B = (Nat.sqrt (F + 1) + 2) * max
      (ΨU2 cf (max (F + 1) (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt (F + 1)))))
      (U (F + 1) cf (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt (F + 1)))) := by
  have h1 : U (F + 1) (.rfind' cf) B
      = Uaux (U F) (F + 1) (codeSize cf + 1) (.rfind' cf) B :=
    (Uaux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show (Nat.sqrt (F + 1) + 2) * max
      (ΨU2 cf (max (F + 1) (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt (F + 1)))))
      (Uaux (U F) (F + 1) (codeSize cf) cf (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt (F + 1)))) = _
  rw [Uaux_eq F _ _ _ (Nat.le_refl _)]

theorem U_prec_eq (cf cg : OCode) (F B : Nat) :
    U (F + 1) (.prec cf cg) B
      = Uprec (U (F + 1))
          (U F (.prec cf cg) (Nat.pair (Nat.sqrt B) (Nat.sqrt B)))
          (F + 1) cf cg (Nat.sqrt B) (Nat.sqrt B) := by
  have h1 : U (F + 1) (.prec cf cg) B
      = Uaux (U F) (F + 1) (codeSize cf + codeSize cg + 1) (.prec cf cg) B :=
    (Uaux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Uprec (Uaux (U F) (F + 1) (codeSize cf + codeSize cg))
      (U F (.prec cf cg) (Nat.pair (Nat.sqrt B) (Nat.sqrt B)))
      (F + 1) cf cg (Nat.sqrt B) (Nat.sqrt B) = _
  exact Uprec_congr _ (F + 1) cf cg (Nat.sqrt B)
    (fun y => Uaux_eq F _ cf y (by omega)) (fun y => Uaux_eq F _ cg y (by omega))
    (Nat.sqrt B)

theorem U_query_succ : ∀ (F B : Nat), U (F + 1) .query B = 1 :=
  fun F B => rfl

theorem Uprec_mono {U : OCode → Nat → Nat} (hU : ∀ c, Monotone (U c))
    (F : Nat) (cf cg : OCode) :
    ∀ (prevCap prevCap' aB aB' m m' : Nat), prevCap ≤ prevCap' → aB ≤ aB' →
      m ≤ m' → Uprec U prevCap F cf cg aB m ≤ Uprec U prevCap' F cf cg aB' m' := by
  intro prevCap prevCap' aB aB' m
  induction m generalizing prevCap prevCap' aB aB' with
  | zero =>
    intro m' hprev ha _
    show U cf aB ≤ Uprec U prevCap' F cf cg aB' m'
    cases m' with
    | zero => exact hU cf ha
    | succ m'' =>
      show U cf aB ≤ (m'' + 2) * U cf aB'
        + EBSumOfC (fun j => U cg (Nat.pair aB' (Nat.pair j
            (max (Nat.pair aB' j) (vBoundU F (.prec cf cg) (Nat.pair aB' j)))))) m''
        + max prevCap' (Uprec U prevCap' F cf cg aB' m'')
      have hle1 : U cf aB' ≤ (m'' + 2) * U cf aB' := by
        conv_lhs => rw [← one_mul (U cf aB')]
        exact Nat.mul_le_mul_right _ (by omega)
      refine le_trans (le_trans (hU cf ha) hle1) ?_
      exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | succ m ihm =>
    intro m' hprev ha hm
    cases m' with
    | zero => omega
    | succ m'' =>
      have hmm : m ≤ m'' := by omega
      show (m + 2) * U cf aB
          + EBSumOfC (fun j => U cg (Nat.pair aB (Nat.pair j
              (max (Nat.pair aB j) (vBoundU F (.prec cf cg) (Nat.pair aB j)))))) m
          + max prevCap (Uprec U prevCap F cf cg aB m)
        ≤ (m'' + 2) * U cf aB'
          + EBSumOfC (fun j => U cg (Nat.pair aB' (Nat.pair j
              (max (Nat.pair aB' j) (vBoundU F (.prec cf cg) (Nat.pair aB' j)))))) m''
          + max prevCap' (Uprec U prevCap' F cf cg aB' m'')
      refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
      · exact Nat.mul_le_mul (by omega) (hU cf ha)
      · refine le_trans (EBSumOfC_mono_B hmm) (EBSumOfC_mono_f (fun j => ?_) m'')
        exact hU cg (pair_mono_local ha (pair_mono_local le_rfl
          (max_le_max (pair_mono_local ha le_rfl)
            ((vBoundU_mono F (.prec cf cg)) (pair_mono_local ha le_rfl)))))
      · exact max_le_max hprev (ihm prevCap prevCap' aB aB' m'' hprev ha hmm)

theorem Uaux_mono_B (prevU : OCode → Nat → Nat) (F : Nat)
    (hprev : ∀ c, Monotone (prevU c)) :
    ∀ (d : Nat) (c : OCode) (B B' : Nat), B ≤ B' →
      Uaux prevU F d c B ≤ Uaux prevU F d c B' := by
  intro d
  induction d with
  | zero =>
    intro c B B' _
    exact Nat.zero_le _
  | succ d ih =>
    intro c B B' hBB
    have hsqrt : Nat.sqrt B ≤ Nat.sqrt B' := Nat.sqrt_le_sqrt hBB
    cases c with
    | zero => exact le_rfl
    | succ => exact le_rfl
    | left => exact le_rfl
    | right => exact le_rfl
    | query => exact le_rfl
    | pair cf cg =>
      show Uaux prevU F d cf B + Uaux prevU F d cg B
        ≤ Uaux prevU F d cf B' + Uaux prevU F d cg B'
      exact Nat.add_le_add (ih cf B B' hBB) (ih cg B B' hBB)
    | comp cf cg =>
      show Uaux prevU F d cg B + Uaux prevU F d cf (max B (vBoundU F cg B))
        ≤ Uaux prevU F d cg B' + Uaux prevU F d cf (max B' (vBoundU F cg B'))
      exact Nat.add_le_add (ih cg B B' hBB)
        (ih cf _ _ (max_le_max hBB ((vBoundU_mono F cg) hBB)))
    | prec cf cg =>
      show Uprec (Uaux prevU F d)
            (prevU (.prec cf cg) (Nat.pair (Nat.sqrt B) (Nat.sqrt B)))
            F cf cg (Nat.sqrt B) (Nat.sqrt B)
        ≤ Uprec (Uaux prevU F d)
            (prevU (.prec cf cg) (Nat.pair (Nat.sqrt B') (Nat.sqrt B')))
            F cf cg (Nat.sqrt B') (Nat.sqrt B')
      exact Uprec_mono (fun c => fun B B' h => ih c B B' h) F cf cg _ _ _ _ _ _
        (hprev (.prec cf cg) (pair_mono_local hsqrt hsqrt)) hsqrt hsqrt
    | rfind' cf =>
      show (Nat.sqrt F + 2) * max
            (ΨU2 cf (max F (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt F))))
            (Uaux prevU F d cf (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt F)))
        ≤ (Nat.sqrt F + 2) * max
            (ΨU2 cf (max F (Nat.pair (Nat.sqrt B') (Nat.sqrt B' + Nat.sqrt F))))
            (Uaux prevU F d cf (Nat.pair (Nat.sqrt B') (Nat.sqrt B' + Nat.sqrt F)))
      refine Nat.mul_le_mul_left _ (max_le_max ?_ ?_)
      · exact ΨU2_mono_le (max_le_max le_rfl
          (pair_mono_local hsqrt (Nat.add_le_add_right hsqrt _))) cf
      · exact ih cf _ _ (pair_mono_local hsqrt (Nat.add_le_add_right hsqrt _))

theorem U_mono_B : ∀ (F : Nat) (c : OCode), Monotone (U F c) := by
  intro F
  induction F with
  | zero =>
    intro c B B' hBB
    show Uaux (fun _ _ => 0) 0 (codeSize c) c B
      ≤ Uaux (fun _ _ => 0) 0 (codeSize c) c B'
    exact Uaux_mono_B (fun _ _ => 0) 0
      (fun c B B' _ => le_rfl) (codeSize c) c B B' hBB
  | succ F ihF =>
    intro c B B' hBB
    show Uaux (U F) (F + 1) (codeSize c) c B
      ≤ Uaux (U F) (F + 1) (codeSize c) c B'
    exact Uaux_mono_B (U F) (F + 1) ihF (codeSize c) c B B' hBB

theorem EBT2_le_ΨU2_max : ∀ (F : Nat) (c : OCode) (x : Nat),
    EBT2 F c x ≤ ΨU2 c (max F x) := by
  intro F c x
  exact le_trans (EBT2_mono_le (Nat.le_max_left F x) c x)
    (le_trans (EBT2_le_ΨUeff (max F x) c x (Nat.le_max_right F x))
      (ΨUeff_le_ΨU2 c (max F x) x (Nat.le_max_right F x)))

/-- Ψv2 <= U envelope (kernel): comp cf term via out0Val envelope
+ U mono; prec via snd-chain hK (cg envelope inputs by pair/vBoundU
mono, prevFuel term by fuel IH into prevCap); rfind' via
EBT2 <= ΨU2(max) termwise. -/
theorem Ψv2_le_U : ∀ (F : Nat) (c : OCode) (x : Nat),
    Ψv2 F c x ≤ U F c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x
      rw [Ψv2_zero_leaf_succ]
      exact Nat.zero_le _
    | succ =>
      intro x
      rw [Ψv2_succ_leaf_succ]
      exact Nat.zero_le _
    | left =>
      intro x
      exact Nat.zero_le _
    | right =>
      intro x
      exact Nat.zero_le _
    | query =>
      intro x
      rw [Ψv2_query_succ, U_query_succ]
    | pair cf cg ihf ihg =>
      intro x
      rw [Ψv2_pair_eq, U_pair_eq]
      exact Nat.add_le_add (ihf x) (ihg x)
    | comp cf cg ihf ihg =>
      intro x
      rw [Ψv2_comp_eq, U_comp_eq]
      refine Nat.add_le_add (ihg x) ?_
      exact le_trans (ihf _) ((U_mono_B (F + 1) cf)
        (out0Val_le_max_vBoundU cg x (F + 1)))
    | prec cf cg ihf ihg =>
      intro x
      have hfst : x.unpair.1 ≤ Nat.sqrt x := fst_unpair_le_sqrt_local x
      have hsnd : x.unpair.2 ≤ Nat.sqrt x := snd_unpair_le_sqrt_local x
      have hK : ∀ mm, mm ≤ x.unpair.2 →
          Ψv2 (F + 1) (.prec cf cg) (Nat.pair x.unpair.1 mm)
            ≤ Uprec (U (F + 1))
                (U F (.prec cf cg) (Nat.pair (Nat.sqrt x) (Nat.sqrt x)))
                (F + 1) cf cg (Nat.sqrt x) mm := by
        intro mm
        induction mm with
        | zero =>
          intro _
          rw [Ψv2_prec_snd0_succ]
          show Ψv2 (F + 1) cf x.unpair.1 ≤ U (F + 1) cf (Nat.sqrt x)
          exact le_trans (ihf _) ((U_mono_B (F + 1) cf) hfst)
        | succ mm ihmm =>
          intro hm
          have hun1 : (Nat.pair x.unpair.1 (mm + 1)).unpair.1 = x.unpair.1 := by
            rw [Nat.unpair_pair]
          have hun2 : (Nat.pair x.unpair.1 (mm + 1)).unpair.2 = mm + 1 := by
            rw [Nat.unpair_pair]
          have hmm_sqrt : mm ≤ Nat.sqrt x := by omega
          rw [Ψv2_prec_eq, hun1, hun2, if_neg (by omega : ¬ ((mm + 1 : Nat) = 0))]
          show (mm + 1 + 1) * Ψv2 (F + 1) cf x.unpair.1
              + EBSumOfC (fun j => Ψv2 (F + 1) cg
                  (Nat.pair x.unpair.1
                    (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
                  (mm + 1 - 1)
              + max (Ψv2 F (.prec cf cg) (Nat.pair x.unpair.1 (mm + 1 - 1)))
                  (Ψv2 (F + 1) (.prec cf cg) (Nat.pair x.unpair.1 (mm + 1 - 1)))
            ≤ (mm + 2) * U (F + 1) cf (Nat.sqrt x)
              + EBSumOfC (fun j => U (F + 1) cg (Nat.pair (Nat.sqrt x) (Nat.pair j
                  (max (Nat.pair (Nat.sqrt x) j)
                    (vBoundU (F + 1) (.prec cf cg) (Nat.pair (Nat.sqrt x) j)))))) mm
              + max (U F (.prec cf cg) (Nat.pair (Nat.sqrt x) (Nat.sqrt x)))
                  (Uprec (U (F + 1))
                    (U F (.prec cf cg) (Nat.pair (Nat.sqrt x) (Nat.sqrt x)))
                    (F + 1) cf cg (Nat.sqrt x) mm)
          have e_sub : mm + 1 - 1 = mm := by omega
          rw [e_sub]
          refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
          · exact Nat.mul_le_mul_left _ (le_trans (ihf _) ((U_mono_B (F + 1) cf) hfst))
          · refine EBSumOfC_mono_f (fun j => ?_) mm
            refine le_trans (ihg _) ((U_mono_B (F + 1) cg) ?_)
            refine pair_mono_local hfst (pair_mono_local le_rfl ?_)
            refine le_trans (out0Val_le_max_vBoundU (.prec cf cg)
              (Nat.pair x.unpair.1 j) F) ?_
            exact max_le_max (pair_mono_local hfst le_rfl)
              (le_trans ((vBoundU_mono F (.prec cf cg)) (pair_mono_local hfst le_rfl))
                (vBoundU_mono_F (Nat.le_succ F) (.prec cf cg) _))
          · refine max_le_max ?_ ?_
            · refine le_trans (ihF (.prec cf cg) _) ((U_mono_B F (.prec cf cg)) ?_)
              exact pair_mono_local hfst hmm_sqrt
            · exact ihmm (by omega)
      rw [U_prec_eq]
      have hxpair : Ψv2 (F + 1) (.prec cf cg) x
          = Ψv2 (F + 1) (.prec cf cg) (Nat.pair x.unpair.1 x.unpair.2) := by
        rw [Nat.pair_unpair]
      rw [hxpair]
      refine le_trans (hK x.unpair.2 le_rfl) ?_
      exact Uprec_mono (fun c => U_mono_B (F + 1) c) (F + 1) cf cg _ _ _ _ _ _
        le_rfl le_rfl (snd_unpair_le_sqrt_local x)
    | rfind' cf ihf =>
      intro x
      have hfst : x.unpair.1 ≤ Nat.sqrt x := fst_unpair_le_sqrt_local x
      rw [Ψv2_rfind_eq, U_rfind_eq]
      refine le_trans (EBSumOfC_le (M := max
        (ΨU2 cf (max (F + 1) (Nat.pair (Nat.sqrt x) (Nat.sqrt x + Nat.sqrt (F + 1)))))
        (U (F + 1) cf (Nat.pair (Nat.sqrt x) (Nat.sqrt x + Nat.sqrt (F + 1)))))
        (fun k hk => ?_)) ?_
      · refine le_trans (EBT2_le_ΨU2_max (F + 1) cf _) ?_
        refine le_trans (ΨU2_mono_le (max_le_max le_rfl
          (pair_mono_local hfst (Nat.add_le_add (snd_unpair_le_sqrt_local x)
            (le_trans hk (stopIdx_le_sqrt_rfind cf x (F + 1)))))) cf) ?_
        exact Nat.le_max_left _ _
      · exact Nat.mul_le_mul_right _
          (by have hh := stopIdx_le_sqrt_rfind cf x (F + 1); omega)

theorem Uaux0_eq (d : Nat) (c : OCode) (B : Nat) (h : codeSize c ≤ d) :
    Uaux (fun _ _ => 0) 0 d c B = U 0 c B :=
  Uaux_irrel (fun _ _ => 0) 0 d (codeSize c) c B h (Nat.le_refl _)

theorem U0_pair_eq (cf cg : OCode) (B : Nat) :
    U 0 (.pair cf cg) B = U 0 cf B + U 0 cg B := by
  have h1 : U 0 (.pair cf cg) B
      = Uaux (fun _ _ => 0) 0 (codeSize cf + codeSize cg + 1) (.pair cf cg) B :=
    (Uaux0_eq _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Uaux (fun _ _ => 0) 0 (codeSize cf + codeSize cg) cf B
      + Uaux (fun _ _ => 0) 0 (codeSize cf + codeSize cg) cg B = _
  rw [Uaux0_eq _ _ _ (by omega), Uaux0_eq _ _ _ (by omega)]

theorem U0_comp_eq (cf cg : OCode) (B : Nat) :
    U 0 (.comp cf cg) B
      = U 0 cg B + U 0 cf (max B (vBoundU 0 cg B)) := by
  have h1 : U 0 (.comp cf cg) B
      = Uaux (fun _ _ => 0) 0 (codeSize cf + codeSize cg + 1) (.comp cf cg) B :=
    (Uaux0_eq _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Uaux (fun _ _ => 0) 0 (codeSize cf + codeSize cg) cg B
      + Uaux (fun _ _ => 0) 0 (codeSize cf + codeSize cg) cf (max B (vBoundU 0 cg B)) = _
  rw [Uaux0_eq _ _ _ (by omega), Uaux0_eq _ _ _ (by omega)]

theorem U0_rfind_eq (cf : OCode) (B : Nat) :
    U 0 (.rfind' cf) B = (Nat.sqrt 0 + 2) * max
      (ΨU2 cf (max 0 (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt 0))))
      (U 0 cf (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt 0))) := by
  have h1 : U 0 (.rfind' cf) B
      = Uaux (fun _ _ => 0) 0 (codeSize cf + 1) (.rfind' cf) B :=
    (Uaux0_eq _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show (Nat.sqrt 0 + 2) * max
      (ΨU2 cf (max 0 (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt 0))))
      (Uaux (fun _ _ => 0) 0 (codeSize cf) cf (Nat.pair (Nat.sqrt B) (Nat.sqrt B + Nat.sqrt 0))) = _
  rw [Uaux0_eq _ _ _ (Nat.le_refl _)]

theorem U0_prec_eq (cf cg : OCode) (B : Nat) :
    U 0 (.prec cf cg) B
      = Uprec (U 0) 0 0 cf cg (Nat.sqrt B) (Nat.sqrt B) := by
  have h1 : U 0 (.prec cf cg) B
      = Uaux (fun _ _ => 0) 0 (codeSize cf + codeSize cg + 1) (.prec cf cg) B :=
    (Uaux0_eq _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Uprec (Uaux (fun _ _ => 0) 0 (codeSize cf + codeSize cg)) 0 0 cf cg
      (Nat.sqrt B) (Nat.sqrt B) = _
  exact Uprec_congr 0 0 cf cg (Nat.sqrt B)
    (fun y => Uaux0_eq _ cf y (by omega)) (fun y => Uaux0_eq _ cg y (by omega))
    (Nat.sqrt B)

/-- ΨU3m2 <= U envelope (kernel): same envelope charges the
clamped ΨU3m2 (clamped inputs ≤ envelope inputs; prec prev
same-fuel by snd IH; rfind' visited inputs ≤ envelope input). -/
theorem ΨU3m2_le_U : ∀ (F : Nat) (c : OCode) (x : Nat),
    ΨU3m2 c F x ≤ U F c x := by
  intro F
  induction F with
  | zero =>
    intro c
    induction c with
    | zero =>
      intro x
      rw [(ΨU3m2_leaf 0 x).1]
      exact Nat.zero_le _
    | succ =>
      intro x
      rw [(ΨU3m2_leaf 0 x).2.1]
      exact Nat.zero_le _
    | left =>
      intro x
      rw [(ΨU3m2_leaf 0 x).2.2.1]
      exact Nat.zero_le _
    | right =>
      intro x
      rw [(ΨU3m2_leaf 0 x).2.2.2.1]
      exact Nat.zero_le _
    | query =>
      intro x
      rw [ΨU3m2_query]
      exact le_rfl
    | pair cf cg ihf ihg =>
      intro x
      rw [ΨU3m2_pair_eq, U0_pair_eq]
      exact Nat.add_le_add (ihf x) (ihg x)
    | comp cf cg ihf ihg =>
      intro x
      rw [ΨU3m2_comp_eq, U0_comp_eq]
      refine Nat.add_le_add (ihg x) ?_
      exact le_trans (ihf _) ((U_mono_B 0 cf)
        (le_trans (Nat.min_le_left _ _) (out0Val_le_max_vBoundU cg x 0)))
    | prec cf cg ihf ihg =>
      intro x
      have hfst : x.unpair.1 ≤ Nat.sqrt x := fst_unpair_le_sqrt_local x
      have hK : ∀ mm, mm ≤ x.unpair.2 →
          ΨU3m2 (.prec cf cg) 0 (Nat.pair x.unpair.1 mm)
            ≤ Uprec (U 0) 0 0 cf cg (Nat.sqrt x) mm := by
        intro mm
        induction mm with
        | zero =>
          intro _
          rw [ΨU3m2_prec_snd0]
          show ΨU3m2 cf 0 x.unpair.1 ≤ U 0 cf (Nat.sqrt x)
          exact le_trans (ihf _) ((U_mono_B 0 cf) hfst)
        | succ mm ihmm =>
          intro hm
          have hun1 : (Nat.pair x.unpair.1 (mm + 1)).unpair.1 = x.unpair.1 := by
            rw [Nat.unpair_pair]
          have hun2 : (Nat.pair x.unpair.1 (mm + 1)).unpair.2 = mm + 1 := by
            rw [Nat.unpair_pair]
          rw [ΨU3m2_prec_eq, hun1, hun2, if_neg (by omega : ¬ ((mm + 1 : Nat) = 0))]
          show (mm + 1 + 1) * ΨU3m2 cf 0 x.unpair.1
              + EBSumOfC (fun j => ΨU3m2 cg 0
                  (min (Nat.pair x.unpair.1
                    (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) 0))) 0))
                  (mm + 1 - 1)
              + ΨU3m2 (.prec cf cg) 0 (Nat.pair x.unpair.1 (mm + 1 - 1))
            ≤ (mm + 2) * U 0 cf (Nat.sqrt x)
              + EBSumOfC (fun j => U 0 cg (Nat.pair (Nat.sqrt x) (Nat.pair j
                  (max (Nat.pair (Nat.sqrt x) j)
                    (vBoundU 0 (.prec cf cg) (Nat.pair (Nat.sqrt x) j)))))) mm
              + max 0 (Uprec (U 0) 0 0 cf cg (Nat.sqrt x) mm)
          have e_sub : mm + 1 - 1 = mm := by omega
          rw [e_sub]
          refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
          · exact Nat.mul_le_mul_left _ (le_trans (ihf _) ((U_mono_B 0 cf) hfst))
          · refine EBSumOfC_mono_f (fun j => ?_) mm
            refine le_trans (ihg _) ((U_mono_B 0 cg) ?_)
            refine le_trans (Nat.min_le_left _ _) ?_
            refine pair_mono_local hfst (pair_mono_local le_rfl ?_)
            refine le_trans (out0Val_le_max_vBoundU (.prec cf cg)
              (Nat.pair x.unpair.1 j) 0) ?_
            exact max_le_max (pair_mono_local hfst le_rfl)
              ((vBoundU_mono 0 (.prec cf cg)) (pair_mono_local hfst le_rfl))
          · exact le_trans (ihmm (by omega)) (Nat.le_max_right _ _)
      rw [U0_prec_eq]
      have hxpair : ΨU3m2 (.prec cf cg) 0 x
          = ΨU3m2 (.prec cf cg) 0 (Nat.pair x.unpair.1 x.unpair.2) := by
        rw [Nat.pair_unpair]
      rw [hxpair]
      refine le_trans (hK x.unpair.2 le_rfl) ?_
      exact Uprec_mono (fun c => U_mono_B 0 c) 0 cf cg _ _ _ _ _ _
        le_rfl le_rfl (snd_unpair_le_sqrt_local x)
    | rfind' cf ihf =>
      intro x
      have hfst : x.unpair.1 ≤ Nat.sqrt x := fst_unpair_le_sqrt_local x
      rw [ΨU3m2_rfind_eq, U0_rfind_eq]
      refine le_trans (EBSumOfC_le (M := max
        (ΨU2 cf (max 0 (Nat.pair (Nat.sqrt x) (Nat.sqrt x + Nat.sqrt 0))))
        (U 0 cf (Nat.pair (Nat.sqrt x) (Nat.sqrt x + Nat.sqrt 0))))
        (fun k hk => ?_)) ?_
      · refine le_trans (ihf _) ?_
        refine le_trans ((U_mono_B 0 cf) ?_) (Nat.le_max_right _ _)
        exact pair_mono_local hfst (Nat.add_le_add (snd_unpair_le_sqrt_local x)
          (le_trans hk (stopIdx_le_sqrt_rfind cf x 0)))
      · exact Nat.mul_le_mul_right _
          (by have hh := stopIdx_le_sqrt_rfind cf x 0; omega)
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x
      rw [(ΨU3m2_leaf (F + 1) x).1]
      exact Nat.zero_le _
    | succ =>
      intro x
      rw [(ΨU3m2_leaf (F + 1) x).2.1]
      exact Nat.zero_le _
    | left =>
      intro x
      rw [(ΨU3m2_leaf (F + 1) x).2.2.1]
      exact Nat.zero_le _
    | right =>
      intro x
      rw [(ΨU3m2_leaf (F + 1) x).2.2.2.1]
      exact Nat.zero_le _
    | query =>
      intro x
      rw [ΨU3m2_query, U_query_succ]
    | pair cf cg ihf ihg =>
      intro x
      rw [ΨU3m2_pair_eq, U_pair_eq]
      exact Nat.add_le_add (ihf x) (ihg x)
    | comp cf cg ihf ihg =>
      intro x
      rw [ΨU3m2_comp_eq, U_comp_eq]
      refine Nat.add_le_add (ihg x) ?_
      exact le_trans (ihf _) ((U_mono_B (F + 1) cf)
        (le_trans (Nat.min_le_left _ _) (out0Val_le_max_vBoundU cg x (F + 1))))
    | prec cf cg ihf ihg =>
      intro x
      have hfst : x.unpair.1 ≤ Nat.sqrt x := fst_unpair_le_sqrt_local x
      have hK : ∀ mm, mm ≤ x.unpair.2 →
          ΨU3m2 (.prec cf cg) (F + 1) (Nat.pair x.unpair.1 mm)
            ≤ Uprec (U (F + 1))
                (U F (.prec cf cg) (Nat.pair (Nat.sqrt x) (Nat.sqrt x)))
                (F + 1) cf cg (Nat.sqrt x) mm := by
        intro mm
        induction mm with
        | zero =>
          intro _
          rw [ΨU3m2_prec_snd0]
          show ΨU3m2 cf (F + 1) x.unpair.1 ≤ U (F + 1) cf (Nat.sqrt x)
          exact le_trans (ihf _) ((U_mono_B (F + 1) cf) hfst)
        | succ mm ihmm =>
          intro hm
          have hun1 : (Nat.pair x.unpair.1 (mm + 1)).unpair.1 = x.unpair.1 := by
            rw [Nat.unpair_pair]
          have hun2 : (Nat.pair x.unpair.1 (mm + 1)).unpair.2 = mm + 1 := by
            rw [Nat.unpair_pair]
          rw [ΨU3m2_prec_eq, hun1, hun2, if_neg (by omega : ¬ ((mm + 1 : Nat) = 0))]
          show (mm + 1 + 1) * ΨU3m2 cf (F + 1) x.unpair.1
              + EBSumOfC (fun j => ΨU3m2 cg (F + 1)
                  (min (Nat.pair x.unpair.1
                    (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) (F + 1)))) (F + 1)))
                  (mm + 1 - 1)
              + ΨU3m2 (.prec cf cg) (F + 1) (Nat.pair x.unpair.1 (mm + 1 - 1))
            ≤ (mm + 2) * U (F + 1) cf (Nat.sqrt x)
              + EBSumOfC (fun j => U (F + 1) cg (Nat.pair (Nat.sqrt x) (Nat.pair j
                  (max (Nat.pair (Nat.sqrt x) j)
                    (vBoundU (F + 1) (.prec cf cg) (Nat.pair (Nat.sqrt x) j)))))) mm
              + max (U F (.prec cf cg) (Nat.pair (Nat.sqrt x) (Nat.sqrt x)))
                  (Uprec (U (F + 1))
                    (U F (.prec cf cg) (Nat.pair (Nat.sqrt x) (Nat.sqrt x)))
                    (F + 1) cf cg (Nat.sqrt x) mm)
          have e_sub : mm + 1 - 1 = mm := by omega
          rw [e_sub]
          refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
          · exact Nat.mul_le_mul_left _ (le_trans (ihf _) ((U_mono_B (F + 1) cf) hfst))
          · refine EBSumOfC_mono_f (fun j => ?_) mm
            refine le_trans (ihg _) ((U_mono_B (F + 1) cg) ?_)
            refine le_trans (Nat.min_le_left _ _) ?_
            refine pair_mono_local hfst (pair_mono_local le_rfl ?_)
            refine le_trans (out0Val_le_max_vBoundU (.prec cf cg)
              (Nat.pair x.unpair.1 j) (F + 1)) ?_
            exact max_le_max (pair_mono_local hfst le_rfl)
              ((vBoundU_mono (F + 1) (.prec cf cg)) (pair_mono_local hfst le_rfl))
          · exact le_trans (ihmm (by omega)) (Nat.le_max_right _ _)
      rw [U_prec_eq]
      have hxpair : ΨU3m2 (.prec cf cg) (F + 1) x
          = ΨU3m2 (.prec cf cg) (F + 1) (Nat.pair x.unpair.1 x.unpair.2) := by
        rw [Nat.pair_unpair]
      rw [hxpair]
      refine le_trans (hK x.unpair.2 le_rfl) ?_
      exact Uprec_mono (fun c => U_mono_B (F + 1) c) (F + 1) cf cg _ _ _ _ _ _
        le_rfl le_rfl (snd_unpair_le_sqrt_local x)
    | rfind' cf ihf =>
      intro x
      have hfst : x.unpair.1 ≤ Nat.sqrt x := fst_unpair_le_sqrt_local x
      rw [ΨU3m2_rfind_eq, U_rfind_eq]
      refine le_trans (EBSumOfC_le (M := max
        (ΨU2 cf (max (F + 1) (Nat.pair (Nat.sqrt x) (Nat.sqrt x + Nat.sqrt (F + 1)))))
        (U (F + 1) cf (Nat.pair (Nat.sqrt x) (Nat.sqrt x + Nat.sqrt (F + 1)))))
        (fun k hk => ?_)) ?_
      · refine le_trans (ihf _) ?_
        refine le_trans ((U_mono_B (F + 1) cf) ?_) (Nat.le_max_right _ _)
        exact pair_mono_local hfst (Nat.add_le_add (snd_unpair_le_sqrt_local x)
          (le_trans hk (stopIdx_le_sqrt_rfind cf x (F + 1))))
      · exact Nat.mul_le_mul_right _
          (by have hh := stopIdx_le_sqrt_rfind cf x (F + 1); omega)

/-- Comp-clause envelope (kernel): ΨU3m2 cf effort at the
unclamped actual output is charged by the uniform envelope at
`max x (vBoundU F cg x)` — terms of `(cg, x, F)` only. -/
theorem ΨU3m2_comp_envelope (cf cg : OCode) (F x : Nat) :
    ΨU3m2 cf F (out0Val cg x F) ≤ U F cf (max x (vBoundU F cg x)) :=
  le_trans (ΨU3m2_le_U F cf _) ((U_mono_B F cf) (out0Val_le_max_vBoundU cg x F))

/-- Comp-clause envelope for Ψv2 (kernel). -/
theorem Ψv2_comp_envelope (cf cg : OCode) (F x : Nat) :
    Ψv2 F cf (out0Val cg x F) ≤ U F cf (max x (vBoundU F cg x)) :=
  le_trans (Ψv2_le_U F cf _) ((U_mono_B F cf) (out0Val_le_max_vBoundU cg x F))

/-- Loop_18 comp instance now charged (kernel): EBT3 = 24 ≤
Ψv2 = (≥25 by the (snd+1)^2 precChain-1 bound at snd 24 = 4). -/
theorem Ψv2_comp_pairss_instance :
    EBT3 4 (.comp (precChain 1) (.pair .succ .succ)) 3
      ≤ Ψv2 4 (.comp (precChain 1) (.pair .succ .succ)) 3
    ∧ 24 ≤ Ψv2 4 (.comp (precChain 1) (.pair .succ .succ)) 3 := by
  have hpair44 : Nat.pair 4 4 = 24 := by rw [pair_eq_local]; norm_num
  have hcomp : Ψv2 4 (.comp (precChain 1) (.pair .succ .succ)) 3
      = Ψv2 4 (precChain 1) (out0Val (.pair .succ .succ) 3 4) := by
    have hh := Ψv2_comp_eq (precChain 1) (.pair .succ .succ) 3 3
    rw [Ψv2_pair_eq, Ψv2_succ_leaf_succ] at hh
    simpa using hh
  refine ⟨EBT3_le_Ψv2 4 _ 3, ?_⟩
  rw [hcomp, out0Val_pairss_three_four, ← hpair44]
  have h25 : (25 : Nat) ≤ Ψv2 4 (precChain 1) (Nat.pair 4 4) :=
    Ψv2_precChain1_ge_sq 4 4 4 (by norm_num)
  omega

/-- Pair-tower code `tpCode`: `pair succ tpCode` iterated;
at input 0 every guard is `0 ≤ fuel`, so it evaluates at any
fuel `≥ t+1` to the iterated-pairing tower `tpVal t`. -/
def tpCode : Nat → OCode
  | 0 => .succ
  | t + 1 => .pair .succ (tpCode t)

def tpVal : Nat → Nat
  | 0 => 1
  | t + 1 => Nat.pair 1 (tpVal t)

theorem codeSize_tpCode : ∀ t, codeSize (tpCode t) = 2 * t + 1 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show 1 + 1 + codeSize (tpCode t) = 2 * (t + 1) + 1
    rw [ih]
    omega

theorem tpCode_eval : ∀ (t F : Nat), t + 1 ≤ F →
    OEvalnQ (fun _ => false) F (tpCode t) 0 = some (tpVal t, 0) := by
  intro t
  induction t with
  | zero =>
    intro F hF
    cases F with
    | zero => omega
    | succ G => simp [tpCode, tpVal, OEvalnQ]
  | succ t ih =>
    intro F hF
    cases F with
    | zero => omega
    | succ G =>
      have htp : OEvalnQ (fun _ => false) (G + 1) (tpCode t) 0
          = some (tpVal t, 0) := ih (G + 1) (by omega)
      have hs : OEvalnQ (fun _ => false) (G + 1) .succ 0 = some (1, 0) := by
        simp [OEvalnQ]
      show OEvalnQ (fun _ => false) (G + 1) (tpCode (t + 1)) 0
        = some (tpVal (t + 1), 0)
      simp [tpCode, tpVal, OEvalnQ, hs, htp]

theorem tpVal_ge_pow : ∀ t, 2 ^ (2 ^ t) ≤ tpVal (t + 1) := by
  intro t
  induction t with
  | zero =>
    show (2 : Nat) ^ (2 ^ 0) ≤ Nat.pair 1 1
    rw [pair_eq_local]
    norm_num
  | succ t ih =>
    have hsq : tpVal (t + 1) * tpVal (t + 1) ≤ tpVal (t + 1 + 1) :=
      sq_le_pair_right 1 (tpVal (t + 1))
    have hpow : (2 : Nat) ^ (2 ^ (t + 1)) = (2 ^ (2 ^ t)) * (2 ^ (2 ^ t)) := by
      rw [← pow_add]
      congr 1
      rw [pow_succ]
      ring
    calc (2 : Nat) ^ (2 ^ (t + 1)) = (2 ^ (2 ^ t)) * (2 ^ (2 ^ t)) := hpow
      _ ≤ tpVal (t + 1) * tpVal (t + 1) := Nat.mul_le_mul ih ih
      _ ≤ tpVal (t + 1 + 1) := hsq

theorem snd_tpVal_succ : ∀ t, (tpVal (t + 1)).unpair.2 = tpVal t :=
  fun t => by
    show (Nat.pair 1 (tpVal t)).unpair.2 = tpVal t
    rw [Nat.unpair_pair]

/-- Saturation code: precChain-1 (paired with zero, for parity)
composed over the pair tower. Size `6s+7` at `t = 3s`. -/
def satCode (s : Nat) : OCode :=
  .comp (.pair (precChain 1) .zero) (tpCode (3 * s))

theorem codeSize_satCode : ∀ s, codeSize (satCode s) = 6 * s + 7 := by
  intro s
  have h1 : codeSize (precChain 1) = 3 := by
    have hh := codeSize_precChain 1
    omega
  show codeSize (.comp (.pair (precChain 1) .zero) (tpCode (3 * s))) = 6 * s + 7
  simp only [codeSize, codeSize_tpCode, h1]
  omega

theorem clockProd_satCode : ∀ s, clockProd (satCode s, 0) = 6 * s + 7 := by
  intro s
  show codeSize (satCode s) * (0 + 1) = 6 * s + 7
  rw [codeSize_satCode]
  simp

theorem aux_pow_le_exp19 : ∀ k, 6 * k + 19 ≤ 2 ^ (3 * k + 5) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    have e2 : (2 : Nat) ^ (3 * (k + 1) + 5) = 8 * 2 ^ (3 * k + 5) := by
      rw [show 3 * (k + 1) + 5 = (3 * k + 5) + 3 by ring, pow_add]
      norm_num
      ring
    rw [e2]
    omega

theorem aux_pow_le_exp : ∀ k, 4 * (k + 2) + 4 ≤ 2 ^ (3 * k + 4) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    have e2 : (2 : Nat) ^ (3 * (k + 1) + 4) = 8 * 2 ^ (3 * k + 4) := by
      rw [show 3 * (k + 1) + 4 = (3 * k + 4) + 3 by ring, pow_add]
      norm_num
      ring
    rw [e2]
    omega

theorem pow3_le_pow2_tower : ∀ s, 2 ≤ s → 3 ^ (2 * s + 2) ≤ 2 ^ (2 ^ (3 * s - 2)) := by
  intro s hs
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  have h1 : (3 : Nat) ^ (2 * (k + 2) + 2) ≤ 2 ^ (2 * (2 * (k + 2) + 2)) := by
    calc (3 : Nat) ^ (2 * (k + 2) + 2) ≤ 4 ^ (2 * (k + 2) + 2) :=
          Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (2 * (k + 2) + 2)) := by
          rw [show (4 : Nat) = 2 ^ 2 by norm_num, pow_mul]
  have h2 : 2 * (2 * (k + 2) + 2) ≤ 2 ^ (3 * k + 4) := by
    have hh := aux_pow_le_exp k
    omega
  have h3 : 3 * (k + 2) - 2 = 3 * k + 4 := by omega
  rw [h3]
  exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)

theorem altQ_lt_pow3_succ : ∀ d, altQ d < 3 ^ (d + 1) := by
  intro d
  have h := altQ_eq d
  have e : (3 : Nat) ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
  omega

/-- Ψv2 saturation (kernel): on `satCode s` at clock
`K = 3(2s+1)+4`, Ψv2 attains `≥ altQ (2s+1)` for all `s ≥ 2`
(comp at the tower output `tpVal (3s)`, snd `= tpVal (3s-1)`,
precChain-1 (snd+1)^2 charge). -/
theorem Ψv2_satCode_ge : ∀ s, 2 ≤ s →
    altQ (2 * s + 1) ≤ Ψv2 (6 * s + 7) (satCode s) 0 := by
  intro s hs
  have hout : out0Val (tpCode (3 * s)) 0 ((6 * s + 6) + 1) = tpVal (3 * s) := by
    rw [out0Val_eq_match, tpCode_eval (3 * s) ((6 * s + 6) + 1) (by omega)]
  have hcomp : Ψv2 (6 * s + 7) (satCode s) 0
      = Ψv2 (6 * s + 7) (tpCode (3 * s)) 0
        + Ψv2 (6 * s + 7) (.pair (precChain 1) .zero) (tpVal (3 * s)) := by
    calc Ψv2 (6 * s + 7) (satCode s) 0
        = Ψv2 ((6 * s + 6) + 1)
            (.comp (.pair (precChain 1) .zero) (tpCode (3 * s))) 0 := rfl
      _ = Ψv2 ((6 * s + 6) + 1) (tpCode (3 * s)) 0
            + Ψv2 ((6 * s + 6) + 1) (.pair (precChain 1) .zero)
                (out0Val (tpCode (3 * s)) 0 ((6 * s + 6) + 1)) :=
          Ψv2_comp_eq _ _ _ _
      _ = Ψv2 (6 * s + 7) (tpCode (3 * s)) 0
            + Ψv2 (6 * s + 7) (.pair (precChain 1) .zero) (tpVal (3 * s)) := by
          rw [hout]
  have hpair : Ψv2 (6 * s + 7) (.pair (precChain 1) .zero) (tpVal (3 * s))
      = Ψv2 (6 * s + 7) (precChain 1) (tpVal (3 * s)) := by
    have hh := Ψv2_pair_eq (precChain 1) .zero (6 * s + 6) (tpVal (3 * s))
    rw [Ψv2_zero_leaf_succ] at hh
    simpa using hh
  have hsnd : (tpVal (3 * s)).unpair.2 = tpVal (3 * s - 1) := by
    have e2 : tpVal (3 * s) = tpVal ((3 * s - 1) + 1) := by
      rw [show (3 * s - 1) + 1 = 3 * s by omega]
    rw [e2]
    exact snd_tpVal_succ (3 * s - 1)
  have hge1 : (tpVal (3 * s - 1) + 1) * (tpVal (3 * s - 1) + 1)
      ≤ Ψv2 (6 * s + 7) (precChain 1) (tpVal (3 * s)) := by
    calc (tpVal (3 * s - 1) + 1) * (tpVal (3 * s - 1) + 1)
        ≤ Ψv2 (6 * s + 7) (precChain 1)
            (Nat.pair (tpVal (3 * s)).unpair.1 (tpVal (3 * s)).unpair.2) := by
          rw [hsnd]
          exact Ψv2_precChain1_ge_sq (6 * s + 7) _ (tpVal (3 * s - 1)) (by omega)
      _ = Ψv2 (6 * s + 7) (precChain 1) (tpVal (3 * s)) := by
          rw [Nat.pair_unpair]
  have hge2 : 2 ^ (2 ^ (3 * s - 2)) ≤ tpVal (3 * s - 1) + 1 := by
    have hh := tpVal_ge_pow (3 * s - 2)
    rw [show 3 * s - 2 + 1 = 3 * s - 1 by omega] at hh
    omega
  calc altQ (2 * s + 1) ≤ 3 ^ (2 * s + 2) := le_of_lt (altQ_lt_pow3_succ _)
    _ ≤ 2 ^ (2 ^ (3 * s - 2)) := pow3_le_pow2_tower s hs
    _ ≤ tpVal (3 * s - 1) + 1 := hge2
    _ ≤ (tpVal (3 * s - 1) + 1) * (tpVal (3 * s - 1) + 1) := by
        conv_lhs => rw [← one_mul (tpVal (3 * s - 1) + 1)]
        exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ Ψv2 (6 * s + 7) (precChain 1) (tpVal (3 * s)) := hge1
    _ ≤ Ψv2 (6 * s + 7) (.pair (precChain 1) .zero) (tpVal (3 * s)) := by
        rw [hpair]
    _ ≤ Ψv2 (6 * s + 7) (satCode s) 0 := by
        rw [hcomp]
        exact Nat.le_add_left _ _

/-- Actual tmCost on the saturation family is `(K, 0)` (kernel):
the tower output `tpVal (3s) > K` fails the cf guard, so the
comp evaluation is `none`. Cap saturation ≠ actual saturation. -/
theorem satCode_tmCost_zero : ∀ s, 2 ≤ s →
    tmCost (fun _ => false) (6 * s + 7) (satCode s) 0 = (6 * s + 7, 0) := by
  intro s hs
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  have htp : OEvalnQ (fun _ => false) (6 * (k + 2) + 7) (tpCode (3 * (k + 2))) 0
      = some (tpVal (3 * (k + 2)), 0) :=
    tpCode_eval _ _ (by omega)
  have hlin : 6 * (k + 2) + 7 ≤ 2 ^ (3 * k + 5) := by
    have hh := aux_pow_le_exp19 k
    omega
  have htp_le : 2 ^ (3 * (k + 2) - 1) ≤ tpVal (3 * (k + 2)) := by
    have hh := tpVal_ge_pow (3 * (k + 2) - 1)
    rw [show 3 * (k + 2) - 1 + 1 = 3 * (k + 2) by omega] at hh
    refine le_trans ?_ hh
    exact Nat.pow_le_pow_right (by norm_num) (by
      have h3 : 3 * (k + 2) - 1 = 3 * k + 5 := by omega
      rw [h3]
      omega)
  have hgt : ¬ tpVal (3 * (k + 2)) ≤ 6 * (k + 2) + 6 := by
    have h3 : 3 * (k + 2) - 1 = 3 * k + 5 := by omega
    rw [h3] at htp_le
    omega
  have hnone : OEvalnQ (fun _ => false) (6 * (k + 2) + 7) (satCode (k + 2)) 0
      = none := by
    show OEvalnQ (fun _ => false) ((6 * (k + 2) + 6) + 1)
      (.comp (.pair (precChain 1) .zero) (tpCode (3 * (k + 2)))) 0 = none
    simp [OEvalnQ, htp, hgt]
  simp [tmCost, hnone]

/-- Φ^exact_v2 saturation form (kernel): Ψv2 attains `≥ altQ d`
at clock `K = 3d+4` for all odd `d = 2s+1 ≥ 5` (`s ≥ 2`). -/
theorem Ψv2_saturation : ∀ s, 2 ≤ s →
    altQ (2 * s + 1) ≤ Ψv2 (3 * (2 * s + 1) + 4) (satCode s) 0
    ∧ clockProd (satCode s, 0) = 3 * (2 * s + 1) + 4 := by
  intro s hs
  have e : 3 * (2 * s + 1) + 4 = 6 * s + 7 := by ring
  rw [e]
  exact ⟨Ψv2_satCode_ge s hs, clockProd_satCode s⟩

/-- No Φ^exact_v2 < altQ bound for all codes: refuted at `s = 2`
(kernel instance of the saturation family). -/
theorem Ψv2_not_lt_altQ_all : ¬ ∀ (d : Nat), 2 ≤ d → ∀ (c : OCode) (x : Nat),
    clockProd (c, x) = 3 * d + 4 → Ψv2 (3 * d + 4) c x < altQ d := by
  intro h
  have hh := h 5 (by norm_num) (satCode 2) 0 (by rw [clockProd_satCode])
  have hge : altQ 5 ≤ Ψv2 (3 * 5 + 4) (satCode 2) 0 :=
    Ψv2_satCode_ge 2 (by norm_num)
  omega

#print axioms ΨU3m2_precChain_nest_lt_altQ

#print axioms out0Val_le_max_vBoundU
#print axioms snd_out0Val_le_sqrt_env
#print axioms EBT3_le_Ψv2
#print axioms Ψv2_precChain1_ge_sq
#print axioms Ψv2_le_U
#print axioms ΨU3m2_le_U
#print axioms ΨU3m2_comp_envelope
#print axioms Ψv2_comp_envelope
#print axioms Ψv2_comp_pairss_instance
#print axioms Ψv2_satCode_ge
#print axioms satCode_tmCost_zero
#print axioms Ψv2_saturation
#print axioms Ψv2_not_lt_altQ_all

/-! ## Φ^sharp := Ψv2 (loop_collapse_20)

Sharp trajectory bound: Φ^sharp c x F := Ψv2 F c x
(loop_19: same-fuel prec via Ψv2prec (cf term
(m+2) copies at visited snd, cg sum at actual
rounds out0Val prec · (F−1), prev max of fuel-(F−1)
and same-fuel prec), comp at unclamped actual
out0Val, rfind' EBT2 stopIdx sum). Soundness chain:
tmCost ≤ EBT3 (loop_15) ≤ Ψv2 (loop_19
EBT3_le_Ψv2), hence `tmCost_le_Ψv2` (kernel).
Closed-form comparison: Φ^sharp bound-form crosses
altQ on satCode pair-tower family at odd d=2s+1≥5
(loop_19 Ψv2_saturation, kernel) while actual
tmCost there is 0 (satCode_tmCost_zero, guard
failure) — bound-form saturation ≠ attainment,
as in clockfree prod_cross_d7 (altQ 7 < Phi 25
crossCode 0 ∧ tmCost = (25,0), ClockFreePhiShadow
slices 4–6, read-only cross-check; their Phi/PhiPsi
lineage is parallel, not imported). Sharp side:
straight codes Ψv2 ≤ codeSize (kernel below,
mirroring clockfree prod_straight_persistence);
rfindNest Ψv2 ≤ 1 and precChain at 0 Ψv2 ≤ 1
(kernel below, mirroring clockfree Phi_rfindNest_le
/ Phi_precChain_zero_le). General Φ^sharp < altQ
for all codes is NOT proved: remaining exact term
is Ψv2prec's (m+2) cf copies + Σ_{j≤m} cg sum at
visited snd≥1 prec levels (factor (√F+2) per level
in any (F+2)^poly(size) closed form; cf-once
EBsharp variant named in record). Minimum stays 7. -/

theorem tmCost_le_Ψv2 : ∀ (c : OCode) (F x : Nat),
    (tmCost (fun _ => false) F c x).2 ≤ Ψv2 F c x :=
  fun c F x => le_trans (tmCost_empty_le_EBT3 F c x) (EBT3_le_Ψv2 F c x)

theorem Ψv2_left_right_zero : ∀ (F x : Nat),
    Ψv2 (F + 1) .left x = 0 ∧ Ψv2 (F + 1) .right x = 0 :=
  fun F x => ⟨rfl, rfl⟩

theorem Ψv2_straight_le : ∀ (F : Nat) (c : OCode) (x : Nat),
    straightB c = true → Ψv2 F c x ≤ codeSize c := by
  intro F
  induction F with
  | zero =>
    intro c x _
    exact Nat.zero_le _
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x _
      rw [Ψv2_zero_leaf_succ]
      exact Nat.zero_le _
    | succ =>
      intro x _
      rw [Ψv2_succ_leaf_succ]
      exact Nat.zero_le _
    | left =>
      intro x _
      rw [(Ψv2_left_right_zero F x).1]
      exact Nat.zero_le _
    | right =>
      intro x _
      rw [(Ψv2_left_right_zero F x).2]
      exact Nat.zero_le _
    | query =>
      intro x _
      exact le_of_eq (Ψv2_query_succ F x)
    | pair cf cg ihf ihg =>
      intro x hst
      simp only [straightB, Bool.and_eq_true] at hst
      rw [Ψv2_pair_eq]
      have h1 := ihf x hst.1
      have h2 := ihg x hst.2
      simp only [codeSize]
      omega
    | comp cf cg ihf ihg =>
      intro x hst
      simp only [straightB, Bool.and_eq_true] at hst
      rw [Ψv2_comp_eq]
      have h1 := ihg x hst.2
      have h2 := ihf (out0Val cg x (F + 1)) hst.1
      simp only [codeSize]
      omega
    | prec cf cg _ _ =>
      intro x hst
      simp [straightB] at hst
    | rfind' cf _ =>
      intro x hst
      simp [straightB] at hst

theorem three_d_add_four_le_altQ : ∀ d, 1 ≤ d → 3 * d + 4 ≤ altQ d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    show 3 * (m + 1) + 4 ≤ altQ (m + 1)
    have hrec : altQ (m + 1) = 3 * altQ m + 1 := rfl
    omega

theorem prod_straight_Ψv2 {c : OCode} {x d : Nat}
    (hst : straightB c = true) (hrep : codeSize c * (x + 1) = 3 * d + 4)
    (hd : 1 ≤ d) :
    Ψv2 (codeSize c * (x + 1)) c x ≤ altQ d := by
  have h1 : Ψv2 (codeSize c * (x + 1)) c x ≤ codeSize c :=
    Ψv2_straight_le _ c x hst
  have hsz : codeSize c ≤ codeSize c * (x + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 := three_d_add_four_le_altQ d hd
  omega

theorem Ψv2_rfindNest_le : ∀ (F k x : Nat), Ψv2 F (rfindNest k) x ≤ 1 := by
  intro F k x
  cases F with
  | zero => exact Nat.zero_le _
  | succ F =>
    cases k with
    | zero =>
      show Ψv2 (F + 1) .query x ≤ 1
      exact le_of_eq (Ψv2_query_succ F x)
    | succ k =>
      show Ψv2 (F + 1) (.rfind' (rfindNest k)) x ≤ 1
      rw [Ψv2_rfind_eq, stopIdx_rfindNest_zero]
      show EBT2 (F + 1) (rfindNest k) (Nat.pair x.unpair.1 (x.unpair.2 + 0)) ≤ 1
      exact EBT2_rfindNest_le (F + 1) k _

theorem Ψv2_precChain_zero_le : ∀ (d F : Nat), Ψv2 F (precChain d) 0 ≤ 1 := by
  intro d
  induction d with
  | zero =>
    intro F
    cases F with
    | zero => exact Nat.zero_le _
    | succ F =>
      show Ψv2 (F + 1) .query 0 ≤ 1
      exact le_of_eq (Ψv2_query_succ F 0)
  | succ d ih =>
    intro F
    cases F with
    | zero => exact Nat.zero_le _
    | succ F =>
      have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
      have hun1 : (0 : Nat).unpair.1 = 0 := (unpair_of_pair 0 0 0 hpair00).1
      have hun2 : (0 : Nat).unpair.2 = 0 := (unpair_of_pair 0 0 0 hpair00).2
      show Ψv2 (F + 1) (.prec (precChain d) .query) 0 ≤ 1
      rw [Ψv2_prec_eq, hun1, hun2, if_pos rfl]
      exact ih (F + 1)

/-- Φ^sharp bound-form crossing at odd d≥5 (kernel,
loop_19 satCode saturation restated at K=3d+4). -/
theorem altQ_Φsharp_cross_odd : ∀ s, 2 ≤ s →
    altQ (2 * s + 1) ≤ Ψv2 (3 * (2 * s + 1) + 4) (satCode s) 0 :=
  fun s hs => (Ψv2_saturation s hs).1




/-! ## EBsharp: cf-once-per-level prec (loop_collapse_21)

EBprec charges cf ONCE per snd level (coefficient 1 in
the aux recursion at each level, total m+1 copies across
the snd chain — matching OEvalnQ prec semantics, which
re-evaluates cf a at every recursion level,
SlotIIAtom:533-540), cg once per round at actual
out0Val rounds, prev (fuel-(F) prec) once per level.
Contrast Ψv2prec (loop_19): coefficient (m+2) at EACH
level, i.e. (m+1)(m+2)/2 cf copies unfolded — quadratic
inflation. Size-accounting invariant (kernel
`EBprec_le_linear` below): at snd level m, cf copies
≤ m+1, cg rounds ≤ m, prev terms ≤ m; total linear in m
with unit coefficients, no per-level (√F+2) multiplier
on cf. The literal cf-once-TOTAL reading (cf charged
once for the whole prec node) is UNSOUND: kernel/native
counterexample `EBonce_not_sound` below (prec query zero
at pair 1 2, actual tmCost 2 > once-form 1; disclosed
native_decide). Soundness: tmCost ≤ EBT3 (loop_15) ≤
EBsharp (kernel `EBT3_le_EBsharp` below, prec case by
snd induction `EBT3prec_le_EBprec`). Comparison:
EBsharp bound-form still crosses altQ on satCode at
odd d≥5 (kernel `EBsharp_satCode_ge`: linear-in-snd
lower bound (m+1) ≤ EBprec at tower snd, which still
dominates altQ), while actuals stay GAP-side
(satCode actual 0 loop_19; straight ≤ altQ kernel
below). GAP-PERSISTS for EBsharp is therefore false as
a bound; saturation remains unattained; minimum
stays 7. Remaining exact term: comp unclamped
out0Val tower inputs (cf charged at guard-failing
visited inputs) + prev-per-level sum. -/

def EBprec (U : OCode → Nat → Nat) (prev : OCode → Nat → Nat)
    (F : Nat) (cf cg : OCode) (a : Nat) : Nat → Nat
  | 0 => U cf a
  | m + 1 => U cf a
      + U cg (Nat.pair a (Nat.pair m
          (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
      + prev (.prec cf cg) (Nat.pair a m)
      + EBprec U prev F cf cg a m

theorem EBprec_congr {U1 U2 : OCode → Nat → Nat}
    (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (a : Nat)
    (hf : ∀ y, U1 cf y = U2 cf y) (hg : ∀ y, U1 cg y = U2 cg y) :
    ∀ m, EBprec U1 prev F cf cg a m = EBprec U2 prev F cf cg a m := by
  intro m
  induction m with
  | zero => exact hf a
  | succ m ih =>
    show U1 cf a
        + U1 cg (Nat.pair a (Nat.pair m
            (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
        + prev (.prec cf cg) (Nat.pair a m)
        + EBprec U1 prev F cf cg a m
      = U2 cf a
        + U2 cg (Nat.pair a (Nat.pair m
            (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
        + prev (.prec cf cg) (Nat.pair a m)
        + EBprec U2 prev F cf cg a m
    rw [hf a, hg _, ih]

/-- Size-accounting invariant (kernel): EBprec at snd
level `m` is at most `(m+1)` copies of the per-level
unit budget `Bf+Bg+Bp` — cf coefficient 1 per level. -/
theorem EBprec_le_linear {U : OCode → Nat → Nat}
    {prev : OCode → Nat → Nat} {F : Nat} {cf cg : OCode} {a Bf Bg Bp : Nat}
    (hf : ∀ y, U cf y ≤ Bf) (hg : ∀ y, U cg y ≤ Bg)
    (hp : ∀ y, prev (.prec cf cg) y ≤ Bp) :
    ∀ m, EBprec U prev F cf cg a m ≤ (m + 1) * (Bf + Bg + Bp) := by
  intro m
  induction m with
  | zero =>
    show U cf a ≤ (0 + 1) * (Bf + Bg + Bp)
    have h := hf a
    omega
  | succ m ih =>
    show U cf a
        + U cg (Nat.pair a (Nat.pair m
            (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
        + prev (.prec cf cg) (Nat.pair a m)
        + EBprec U prev F cf cg a m
      ≤ (m + 1 + 1) * (Bf + Bg + Bp)
    have h1 := hf a
    have h2 := hg (Nat.pair a (Nat.pair m
      (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
    have h3 := hp (Nat.pair a m)
    have hstep : (m + 1 + 1) * (Bf + Bg + Bp)
        = (Bf + Bg + Bp) + (m + 1) * (Bf + Bg + Bp) := by ring
    omega

def EBsharpaux (prev : OCode → Nat → Nat) (F : Nat) : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | _, .zero, _ => 0
  | _, .succ, _ => 0
  | _, .left, _ => 0
  | _, .right, _ => 0
  | _, .query, _ => 1
  | d + 1, .pair cf cg, x =>
      EBsharpaux prev F d cf x + EBsharpaux prev F d cg x
  | d + 1, .comp cf cg, x =>
      EBsharpaux prev F d cg x + EBsharpaux prev F d cf (out0Val cg x F)
  | d + 1, .prec cf cg, x =>
      EBprec (EBsharpaux prev F d) prev F cf cg x.unpair.1 x.unpair.2
  | d + 1, .rfind' cf, x => EBSumOfC
      (fun k => EBT2 F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F)

def EBsharp : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | F + 1, c, x => EBsharpaux (EBsharp F) (F + 1) (codeSize c) c x

theorem EBsharpaux_irrel (prev : OCode → Nat → Nat) (F : Nat) :
    ∀ (d e : Nat) (c : OCode) (x : Nat),
      codeSize c ≤ d → codeSize c ≤ e →
      EBsharpaux prev F d c x = EBsharpaux prev F e c x := by
  intro d
  induction d with
  | zero =>
    intro e c x hd _
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro e c x hd he
    cases e with
    | zero =>
      have := codeSize_pos c
      omega
    | succ e =>
      cases c with
      | zero => rfl
      | succ => rfl
      | left => rfl
      | right => rfl
      | query => rfl
      | pair cf cg =>
        show EBsharpaux prev F d cf x + EBsharpaux prev F d cg x
          = EBsharpaux prev F e cf x + EBsharpaux prev F e cg x
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf x hcf hcfe, ih e cg x hcg hcge]
      | comp cf cg =>
        show EBsharpaux prev F d cg x + EBsharpaux prev F d cf (out0Val cg x F)
          = EBsharpaux prev F e cg x + EBsharpaux prev F e cf (out0Val cg x F)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cg x hcg hcge, ih e cf _ hcf hcfe]
      | prec cf cg =>
        show EBprec (EBsharpaux prev F d) prev F cf cg x.unpair.1 x.unpair.2
          = EBprec (EBsharpaux prev F e) prev F cf cg x.unpair.1 x.unpair.2
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        exact EBprec_congr prev F cf cg x.unpair.1
          (fun y => ih e cf y hcf hcfe) (fun y => ih e cg y hcg hcge) x.unpair.2
      | rfind' cf => rfl

theorem EBsharpaux_eq (F d : Nat) (c : OCode) (x : Nat) (h : codeSize c ≤ d) :
    EBsharpaux (EBsharp F) (F + 1) d c x = EBsharp (F + 1) c x :=
  EBsharpaux_irrel (EBsharp F) (F + 1) d (codeSize c) c x h (Nat.le_refl _)

theorem EBsharp_succ (F : Nat) (c : OCode) (x : Nat) :
    EBsharp (F + 1) c x
      = EBsharpaux (EBsharp F) (F + 1) (codeSize c) c x := rfl

theorem EBsharp_pair_eq (cf cg : OCode) (F x : Nat) :
    EBsharp (F + 1) (.pair cf cg) x = EBsharp (F + 1) cf x + EBsharp (F + 1) cg x := by
  have h1 : EBsharp (F + 1) (.pair cf cg) x
      = EBsharpaux (EBsharp F) (F + 1) (codeSize cf + codeSize cg + 1) (.pair cf cg) x :=
    (EBsharpaux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show EBsharpaux (EBsharp F) (F + 1) (codeSize cf + codeSize cg) cf x
      + EBsharpaux (EBsharp F) (F + 1) (codeSize cf + codeSize cg) cg x = _
  rw [EBsharpaux_eq F _ _ _ (by omega), EBsharpaux_eq F _ _ _ (by omega)]

theorem EBsharp_comp_eq (cf cg : OCode) (F x : Nat) :
    EBsharp (F + 1) (.comp cf cg) x
      = EBsharp (F + 1) cg x + EBsharp (F + 1) cf (out0Val cg x (F + 1)) := by
  have h1 : EBsharp (F + 1) (.comp cf cg) x
      = EBsharpaux (EBsharp F) (F + 1) (codeSize cf + codeSize cg + 1) (.comp cf cg) x :=
    (EBsharpaux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show EBsharpaux (EBsharp F) (F + 1) (codeSize cf + codeSize cg) cg x
      + EBsharpaux (EBsharp F) (F + 1) (codeSize cf + codeSize cg) cf (out0Val cg x (F + 1)) = _
  rw [EBsharpaux_eq F _ _ _ (by omega), EBsharpaux_eq F _ _ _ (by omega)]

theorem EBsharp_rfind_eq (cf : OCode) (F x : Nat) :
    EBsharp (F + 1) (.rfind' cf) x = EBSumOfC
      (fun k => EBT2 (F + 1) cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1)) := by
  have h1 : EBsharp (F + 1) (.rfind' cf) x
      = EBsharpaux (EBsharp F) (F + 1) (codeSize cf + 1) (.rfind' cf) x :=
    (EBsharpaux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  rfl

theorem EBsharp_prec_aux (cf cg : OCode) (F x : Nat) :
    EBsharp (F + 1) (.prec cf cg) x
      = EBprec (EBsharpaux (EBsharp F) (F + 1) (codeSize cf + codeSize cg))
          (EBsharp F) (F + 1) cf cg x.unpair.1 x.unpair.2 := by
  have h1 : EBsharp (F + 1) (.prec cf cg) x
      = EBsharpaux (EBsharp F) (F + 1) (codeSize cf + codeSize cg + 1) (.prec cf cg) x :=
    (EBsharpaux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  rfl

theorem EBsharp_query_succ : ∀ (F x : Nat), EBsharp (F + 1) .query x = 1 :=
  fun F x => rfl

theorem EBsharp_zero_leaf_succ : ∀ (F x : Nat), EBsharp (F + 1) .zero x = 0 :=
  fun F x => rfl

theorem EBsharp_succ_leaf_succ : ∀ (F x : Nat), EBsharp (F + 1) .succ x = 0 :=
  fun F x => rfl

theorem EBsharp_left_right_zero : ∀ (F x : Nat),
    EBsharp (F + 1) .left x = 0 ∧ EBsharp (F + 1) .right x = 0 :=
  fun F x => ⟨rfl, rfl⟩

/-- Prec snd induction (kernel): EBT3Step prec form at
snd `m` is ≤ EBprec (cf once per level, cg rounds at
actual out0Val, prev per level). -/
theorem EBT3prec_le_EBprec {U : OCode → Nat → Nat}
    {prevE prevS : OCode → Nat → Nat} {F : Nat} (cf cg : OCode) (a : Nat)
    (hcf : ∀ y, EBT3Step prevE F cf y ≤ U cf y)
    (hcg : ∀ y, EBT3Step prevE F cg y ≤ U cg y)
    (hprev : ∀ y, prevE (.prec cf cg) y ≤ prevS (.prec cf cg) y) :
    ∀ m, (if m = 0 then EBT3Step prevE F cf a
        else (m + 1) * EBT3Step prevE F cf a
          + EBSumOfC (fun j => EBT3Step prevE F cg
              (Nat.pair a (Nat.pair j
                (out0Val (.prec cf cg) (Nat.pair a j) F)))) (m - 1)
          + prevE (.prec cf cg) (Nat.pair a (m - 1)))
      ≤ EBprec U prevS (F + 1) cf cg a m := by
  intro m
  induction m with
  | zero =>
    rw [if_pos rfl]
    exact hcf a
  | succ m ih =>
    cases m with
    | zero =>
      rw [if_neg (by omega : ¬ ((0 + 1 : Nat) = 0))]
      have h1 := hcf a
      have h2 := hcg (Nat.pair a (Nat.pair 0
        (out0Val (.prec cf cg) (Nat.pair a 0) F)))
      have h3 := hprev (Nat.pair a 0)
      rw [if_pos rfl] at ih
      have hih : EBT3Step prevE F cf a
          ≤ EBprec U prevS (F + 1) cf cg a 0 := ih
      show (0 + 1 + 1) * EBT3Step prevE F cf a
          + EBSumOfC (fun j => EBT3Step prevE F cg
              (Nat.pair a (Nat.pair j
                (out0Val (.prec cf cg) (Nat.pair a j) F)))) 0
          + prevE (.prec cf cg) (Nat.pair a 0)
        ≤ U cf a
          + U cg (Nat.pair a (Nat.pair 0
              (out0Val (.prec cf cg) (Nat.pair a 0) ((F + 1) - 1))))
          + prevS (.prec cf cg) (Nat.pair a 0)
          + EBprec U prevS (F + 1) cf cg a 0
      have hsum0 : EBSumOfC (fun j => EBT3Step prevE F cg
            (Nat.pair a (Nat.pair j
              (out0Val (.prec cf cg) (Nat.pair a j) F)))) 0
          = EBT3Step prevE F cg (Nat.pair a (Nat.pair 0
              (out0Val (.prec cf cg) (Nat.pair a 0) F))) := rfl
      rw [hsum0]
      have hF1 : (F + 1) - 1 = F := by omega
      rw [hF1]
      omega
    | succ m =>
      rw [if_neg (by omega : ¬ ((m + 1 + 1 : Nat) = 0))]
      have h1 := hcf a
      have h2 := hcg (Nat.pair a (Nat.pair (m + 1)
        (out0Val (.prec cf cg) (Nat.pair a (m + 1)) F)))
      have h3 := hprev (Nat.pair a (m + 1))
      have hih : (m + 1 + 1) * EBT3Step prevE F cf a
          + EBSumOfC (fun j => EBT3Step prevE F cg
              (Nat.pair a (Nat.pair j
                (out0Val (.prec cf cg) (Nat.pair a j) F)))) (m + 1 - 1)
          + prevE (.prec cf cg) (Nat.pair a (m + 1 - 1))
        ≤ EBprec U prevS (F + 1) cf cg a (m + 1) := by
        have hh := ih
        rw [if_neg (by omega : ¬ ((m + 1 : Nat) = 0))] at hh
        exact hh
      show (m + 1 + 1 + 1) * EBT3Step prevE F cf a
          + EBSumOfC (fun j => EBT3Step prevE F cg
              (Nat.pair a (Nat.pair j
                (out0Val (.prec cf cg) (Nat.pair a j) F)))) (m + 1 + 1 - 1)
          + prevE (.prec cf cg) (Nat.pair a (m + 1 + 1 - 1))
        ≤ U cf a
          + U cg (Nat.pair a (Nat.pair (m + 1)
              (out0Val (.prec cf cg) (Nat.pair a (m + 1)) ((F + 1) - 1))))
          + prevS (.prec cf cg) (Nat.pair a (m + 1))
          + EBprec U prevS (F + 1) cf cg a (m + 1)
      have hF1 : (F + 1) - 1 = F := by omega
      rw [hF1]
      have hsplit : EBSumOfC (fun j => EBT3Step prevE F cg
            (Nat.pair a (Nat.pair j
              (out0Val (.prec cf cg) (Nat.pair a j) F)))) (m + 1 + 1 - 1)
          = EBSumOfC (fun j => EBT3Step prevE F cg
              (Nat.pair a (Nat.pair j
                (out0Val (.prec cf cg) (Nat.pair a j) F)))) (m + 1 - 1)
            + EBT3Step prevE F cg (Nat.pair a (Nat.pair (m + 1)
                (out0Val (.prec cf cg) (Nat.pair a (m + 1)) F))) := rfl
      rw [hsplit]
      have hmul : (m + 1 + 1 + 1) * EBT3Step prevE F cf a
          = EBT3Step prevE F cf a + (m + 1 + 1) * EBT3Step prevE F cf a := by ring
      rw [hmul]
      have e1 : m + 1 + 1 - 1 = m + 1 := by omega
      have e2 : m + 1 - 1 = m := by omega
      rw [e1] 
      omega

/-- EBT3 ≤ EBsharp for all fuels/codes/inputs (kernel):
pair/comp/rfind by code IH (comp at actual out0Val,
rfind' equality), prec by snd induction
`EBT3prec_le_EBprec`. -/
theorem EBT3_le_EBsharp : ∀ (F : Nat) (c : OCode) (x : Nat),
    EBT3 F c x ≤ EBsharp F c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x
      rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).1, EBsharp_zero_leaf_succ]
    | succ =>
      intro x
      rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).2.1, EBsharp_succ_leaf_succ]
    | left =>
      intro x
      rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).2.2.1]
      show (0 : Nat) ≤ EBsharp (F + 1) .left x
      exact Nat.zero_le _
    | right =>
      intro x
      rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).2.2.2.1]
      show (0 : Nat) ≤ EBsharp (F + 1) .right x
      exact Nat.zero_le _
    | query =>
      intro x
      rw [EBT3_succ, (EBT3Step_leaf (EBT3 F) F x).2.2.2.2, EBsharp_query_succ]
    | pair cf cg ihf ihg =>
      intro x
      rw [EBT3_succ, EBT3Step_pair, EBsharp_pair_eq]
      exact Nat.add_le_add (ihf x) (ihg x)
    | comp cf cg ihf ihg =>
      intro x
      rw [EBT3_succ, EBT3Step_comp, EBsharp_comp_eq]
      exact Nat.add_le_add (ihg x) (ihf _)
    | prec cf cg ihf ihg =>
      intro x
      rw [EBT3_succ, EBT3Step_prec, EBsharp_prec_aux]
      have hcf : ∀ y, EBT3Step (EBT3 F) F cf y
          ≤ EBsharpaux (EBsharp F) (F + 1) (codeSize cf + codeSize cg) cf y := by
        intro y
        rw [EBsharpaux_eq F _ _ _ (by omega)]
        exact ihf y
      have hcg : ∀ y, EBT3Step (EBT3 F) F cg y
          ≤ EBsharpaux (EBsharp F) (F + 1) (codeSize cf + codeSize cg) cg y := by
        intro y
        rw [EBsharpaux_eq F _ _ _ (by omega)]
        exact ihg y
      exact EBT3prec_le_EBprec cf cg x.unpair.1 hcf hcg
        (fun y => ihF (.prec cf cg) y) x.unpair.2
    | rfind' cf _ =>
      intro x
      rw [EBT3_succ, EBT3Step_rfind, EBsharp_rfind_eq]

/-- Sharp soundness (kernel): tmCost ≤ EBT3 (loop_15)
≤ EBsharp. Failure case 0 as before. -/
theorem tmCost_le_EBsharp : ∀ (c : OCode) (F x : Nat),
    (tmCost (fun _ => false) F c x).2 ≤ EBsharp F c x :=
  fun c F x => le_trans (tmCost_empty_le_EBT3 F c x) (EBT3_le_EBsharp F c x)

/-- Literal cf-once-TOTAL prec form (for refutation):
cf charged once for the whole prec node. -/
def EBprecOnce (U : OCode → Nat → Nat) (prev : OCode → Nat → Nat)
    (F : Nat) (cf cg : OCode) (a : Nat) : Nat → Nat
  | 0 => U cf a
  | m + 1 => U cg (Nat.pair a (Nat.pair m
        (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
      + EBprecOnce U prev F cf cg a m

def EBonceaux (prev : OCode → Nat → Nat) (F : Nat) : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | _, .zero, _ => 0
  | _, .succ, _ => 0
  | _, .left, _ => 0
  | _, .right, _ => 0
  | _, .query, _ => 1
  | d + 1, .pair cf cg, x =>
      EBonceaux prev F d cf x + EBonceaux prev F d cg x
  | d + 1, .comp cf cg, x =>
      EBonceaux prev F d cg x + EBonceaux prev F d cf (out0Val cg x F)
  | d + 1, .prec cf cg, x =>
      EBprecOnce (EBonceaux prev F d) prev F cf cg x.unpair.1 x.unpair.2
  | d + 1, .rfind' cf, x => EBSumOfC
      (fun k => EBT2 F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F)

def EBonce : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | F + 1, c, x => EBonceaux (EBonce F) (F + 1) (codeSize c) c x

/-- Literal cf-once-total is UNSOUND (native_decide
instance, disclosed): actual tmCost of prec query zero
at pair 1 2, fuel 10, is 3 (cf evaluated at the
snd=2, snd=1 levels and the recursive snd=0 level),
while the once-total form charges 1. Hence cf must be charged
once PER LEVEL (EBprec), not once total. -/
theorem EBonce_not_sound : ¬ ∀ (F : Nat) (c : OCode) (x : Nat),
    (tmCost (fun _ => false) F c x).2 ≤ EBonce F c x := by
  intro h
  have h1 := h 10 (.prec .query .zero) (Nat.pair 1 2)
  have htm : tmCost (fun _ => false) 10 (.prec .query .zero) (Nat.pair 1 2)
      = (10, 3) := by native_decide
  have honce : EBonce 10 (.prec .query .zero) (Nat.pair 1 2) = 1 := by
    native_decide
  rw [htm, honce] at h1
  exact (by norm_num : ¬ ((10, 3) : Nat × Nat).2 ≤ 1) h1

theorem EBsharp_straight_le : ∀ (F : Nat) (c : OCode) (x : Nat),
    straightB c = true → EBsharp F c x ≤ codeSize c := by
  intro F
  induction F with
  | zero =>
    intro c x _
    exact Nat.zero_le _
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x _
      rw [EBsharp_zero_leaf_succ]
      exact Nat.zero_le _
    | succ =>
      intro x _
      rw [EBsharp_succ_leaf_succ]
      exact Nat.zero_le _
    | left =>
      intro x _
      rw [(EBsharp_left_right_zero F x).1]
      exact Nat.zero_le _
    | right =>
      intro x _
      rw [(EBsharp_left_right_zero F x).2]
      exact Nat.zero_le _
    | query =>
      intro x _
      exact le_of_eq (EBsharp_query_succ F x)
    | pair cf cg ihf ihg =>
      intro x hst
      simp only [straightB, Bool.and_eq_true] at hst
      rw [EBsharp_pair_eq]
      have h1 := ihf x hst.1
      have h2 := ihg x hst.2
      simp only [codeSize]
      omega
    | comp cf cg ihf ihg =>
      intro x hst
      simp only [straightB, Bool.and_eq_true] at hst
      rw [EBsharp_comp_eq]
      have h1 := ihg x hst.2
      have h2 := ihf (out0Val cg x (F + 1)) hst.1
      simp only [codeSize]
      omega
    | prec cf cg _ _ =>
      intro x hst
      simp [straightB] at hst
    | rfind' cf _ =>
      intro x hst
      simp [straightB] at hst

theorem prod_straight_EBsharp {c : OCode} {x d : Nat}
    (hst : straightB c = true) (hrep : codeSize c * (x + 1) = 3 * d + 4)
    (hd : 1 ≤ d) :
    EBsharp (codeSize c * (x + 1)) c x ≤ altQ d := by
  have h1 : EBsharp (codeSize c * (x + 1)) c x ≤ codeSize c :=
    EBsharp_straight_le _ c x hst
  have hsz : codeSize c ≤ codeSize c * (x + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 := three_d_add_four_le_altQ d hd
  omega

theorem EBprec_query_ge {U : OCode → Nat → Nat}
    {prev : OCode → Nat → Nat} {F' a : Nat}
    (hU : ∀ y, U .query y = 1) :
    ∀ m, m + 1 ≤ EBprec U prev F' .query .query a m := by
  intro m
  induction m with
  | zero =>
    show 0 + 1 ≤ U .query a
    rw [hU a]
  | succ m ih =>
    show m + 1 + 1 ≤ U .query a
        + U .query (Nat.pair a (Nat.pair m
            (out0Val (.prec .query .query) (Nat.pair a m) (F' - 1))))
        + prev (.prec .query .query) (Nat.pair a m)
        + EBprec U prev F' .query .query a m
    rw [hU a, hU _]
    omega

theorem EBsharp_precChain1_ge : ∀ (F a m : Nat),
    m + 1 ≤ EBsharp (F + 1) (precChain 1) (Nat.pair a m) := by
  intro F a m
  have h1 : EBsharp (F + 1) (precChain 1) (Nat.pair a m)
      = EBprec (EBsharpaux (EBsharp F) (F + 1) (codeSize .query + codeSize .query))
          (EBsharp F) (F + 1) .query .query a m := by
    have hh := EBsharp_prec_aux .query .query F (Nat.pair a m)
    rw [Nat.unpair_pair] at hh
    exact hh
  rw [h1]
  exact EBprec_query_ge (fun y => rfl) m

/-- EBsharp bound-form crossing (kernel): EBsharp ≥ altQ
at product clock K=3d+4 for odd d=2s+1≥5, via the
linear-in-snd lower bound at tower snd (still ≫ altQ).
Bound-form crossing ≠ attainment (satCode actual 0,
loop_19 `satCode_tmCost_zero`). -/
theorem EBsharp_satCode_ge : ∀ s, 2 ≤ s →
    altQ (2 * s + 1) ≤ EBsharp (6 * s + 7) (satCode s) 0 := by
  intro s hs
  have hout : out0Val (tpCode (3 * s)) 0 ((6 * s + 6) + 1) = tpVal (3 * s) := by
    rw [out0Val_eq_match, tpCode_eval (3 * s) ((6 * s + 6) + 1) (by omega)]
  have hcomp : EBsharp (6 * s + 7) (satCode s) 0
      = EBsharp (6 * s + 7) (tpCode (3 * s)) 0
        + EBsharp (6 * s + 7) (.pair (precChain 1) .zero) (tpVal (3 * s)) := by
    calc EBsharp (6 * s + 7) (satCode s) 0
        = EBsharp ((6 * s + 6) + 1)
            (.comp (.pair (precChain 1) .zero) (tpCode (3 * s))) 0 := rfl
      _ = EBsharp ((6 * s + 6) + 1) (tpCode (3 * s)) 0
            + EBsharp ((6 * s + 6) + 1) (.pair (precChain 1) .zero)
                (out0Val (tpCode (3 * s)) 0 ((6 * s + 6) + 1)) :=
          EBsharp_comp_eq _ _ _ _
      _ = EBsharp (6 * s + 7) (tpCode (3 * s)) 0
            + EBsharp (6 * s + 7) (.pair (precChain 1) .zero) (tpVal (3 * s)) := by
          rw [hout]
  have hpair : EBsharp (6 * s + 7) (.pair (precChain 1) .zero) (tpVal (3 * s))
      = EBsharp (6 * s + 7) (precChain 1) (tpVal (3 * s)) := by
    have hh := EBsharp_pair_eq (precChain 1) .zero (6 * s + 6) (tpVal (3 * s))
    rw [EBsharp_zero_leaf_succ] at hh
    simpa using hh
  have hsnd : (tpVal (3 * s)).unpair.2 = tpVal (3 * s - 1) := by
    have e2 : tpVal (3 * s) = tpVal ((3 * s - 1) + 1) := by
      rw [show (3 * s - 1) + 1 = 3 * s by omega]
    rw [e2]
    exact snd_tpVal_succ (3 * s - 1)
  have hge1 : tpVal (3 * s - 1) + 1
      ≤ EBsharp (6 * s + 7) (precChain 1) (tpVal (3 * s)) := by
    calc tpVal (3 * s - 1) + 1
        ≤ EBsharp (6 * s + 7) (precChain 1)
            (Nat.pair (tpVal (3 * s)).unpair.1 (tpVal (3 * s)).unpair.2) := by
          rw [hsnd]
          exact EBsharp_precChain1_ge (6 * s + 6) _ (tpVal (3 * s - 1))
      _ = EBsharp (6 * s + 7) (precChain 1) (tpVal (3 * s)) := by
          rw [Nat.pair_unpair]
  have hge2 : 2 ^ (2 ^ (3 * s - 2)) ≤ tpVal (3 * s - 1) + 1 := by
    have hh := tpVal_ge_pow (3 * s - 2)
    rw [show 3 * s - 2 + 1 = 3 * s - 1 by omega] at hh
    omega
  calc altQ (2 * s + 1) ≤ 3 ^ (2 * s + 2) := le_of_lt (altQ_lt_pow3_succ _)
    _ ≤ 2 ^ (2 ^ (3 * s - 2)) := pow3_le_pow2_tower s hs
    _ ≤ tpVal (3 * s - 1) + 1 := hge2
    _ ≤ EBsharp (6 * s + 7) (precChain 1) (tpVal (3 * s)) := hge1
    _ ≤ EBsharp (6 * s + 7) (.pair (precChain 1) .zero) (tpVal (3 * s)) := by
        rw [hpair]
    _ ≤ EBsharp (6 * s + 7) (satCode s) 0 := by
        rw [hcomp]
        exact Nat.le_add_left _ _

theorem EBsharp_saturation : ∀ s, 2 ≤ s →
    altQ (2 * s + 1) ≤ EBsharp (3 * (2 * s + 1) + 4) (satCode s) 0
    ∧ clockProd (satCode s, 0) = 3 * (2 * s + 1) + 4 := by
  intro s hs
  have e : 3 * (2 * s + 1) + 4 = 6 * s + 7 := by ring
  rw [e]
  exact ⟨EBsharp_satCode_ge s hs, clockProd_satCode s⟩

theorem EBsharp_not_lt_altQ_all : ¬ ∀ (d : Nat), 2 ≤ d → ∀ (c : OCode) (x : Nat),
    clockProd (c, x) = 3 * d + 4 → EBsharp (3 * d + 4) c x < altQ d := by
  intro h
  have hh := h 5 (by norm_num) (satCode 2) 0 (by rw [clockProd_satCode])
  have hge : altQ 5 ≤ EBsharp (3 * 5 + 4) (satCode 2) 0 :=
    EBsharp_satCode_ge 2 (by norm_num)
  omega



/-! ## Ψv3: guard-clamped comp (loop_collapse_22)

Ψv3aux mirrors EBsharpaux (loop_21) except comp: cf
charged at `min (out0Val cg x F, F - 1)` — the
successful-trajectory guard cap at clause fuel F
(OEvalnQ entry guard at fuel F+1 is input ≤ F in
stepParam terms; at clause fuel F+1 the cap is F).
Prec clause is EBprec unchanged (cf once per snd
level, cg actual rounds, prev per level); rfind'
EBT2 stopIdx sum unchanged. Soundness is DIRECT
against tmCost (`eval_empty_le_Ψv3_aux` below,
mirroring loop_15 `eval_empty_le_EBT3_aux`):
- comp: on successful cg output yg, `eval_succ_guard_local`
  (file) gives yg ≤ F from cf success, so the clamp
  is the identity on every actually-visited cf input;
  guard-failing inputs never arise in a successful
  trajectory (whole eval is none, tmCost 0). The clamp
  therefore upper-bounds every actual cf query charge
  while charging tower outputs (satCode) only at the
  cap. This avoids the loop_18 obstruction:
  EBT3 ≤ clamped forms is false in general, but
  tmCost ≤ Ψv3 holds by the guard argument.
- prec: per-level charge matches the one-level
  trajectory decomposition q = qb + qi + qz exactly
  (EBprec level = cf base + cg round + prev-fuel
  recursion term `Ψv3 F prec (pair a m)` bounding qi
  by fuel IH, plus EBprec m ≥ 0 slack).
- rfind': loop_15 aux verbatim (EBT2 sums, stopIdx).
`tmCost_le_Ψv3` ∀c F x kernel below. Comparison in
record loop_collapse_22. -/

def Ψv3aux (prev : OCode → Nat → Nat) (F : Nat) : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | _, .zero, _ => 0
  | _, .succ, _ => 0
  | _, .left, _ => 0
  | _, .right, _ => 0
  | _, .query, _ => 1
  | d + 1, .pair cf cg, x =>
      Ψv3aux prev F d cf x + Ψv3aux prev F d cg x
  | d + 1, .comp cf cg, x =>
      Ψv3aux prev F d cg x + Ψv3aux prev F d cf (min (out0Val cg x F) (F - 1))
  | d + 1, .prec cf cg, x =>
      EBprec (Ψv3aux prev F d) prev F cf cg x.unpair.1 x.unpair.2
  | d + 1, .rfind' cf, x => EBSumOfC
      (fun k => EBT2 F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F)

def Ψv3 : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | F + 1, c, x => Ψv3aux (Ψv3 F) (F + 1) (codeSize c) c x

theorem Ψv3aux_irrel (prev : OCode → Nat → Nat) (F : Nat) :
    ∀ (d e : Nat) (c : OCode) (x : Nat),
      codeSize c ≤ d → codeSize c ≤ e →
      Ψv3aux prev F d c x = Ψv3aux prev F e c x := by
  intro d
  induction d with
  | zero =>
    intro e c x hd _
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro e c x hd he
    cases e with
    | zero =>
      have := codeSize_pos c
      omega
    | succ e =>
      cases c with
      | zero => rfl
      | succ => rfl
      | left => rfl
      | right => rfl
      | query => rfl
      | pair cf cg =>
        show Ψv3aux prev F d cf x + Ψv3aux prev F d cg x
          = Ψv3aux prev F e cf x + Ψv3aux prev F e cg x
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf x hcf hcfe, ih e cg x hcg hcge]
      | comp cf cg =>
        show Ψv3aux prev F d cg x
            + Ψv3aux prev F d cf (min (out0Val cg x F) (F - 1))
          = Ψv3aux prev F e cg x
            + Ψv3aux prev F e cf (min (out0Val cg x F) (F - 1))
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cg x hcg hcge, ih e cf _ hcf hcfe]
      | prec cf cg =>
        show EBprec (Ψv3aux prev F d) prev F cf cg x.unpair.1 x.unpair.2
          = EBprec (Ψv3aux prev F e) prev F cf cg x.unpair.1 x.unpair.2
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        exact EBprec_congr prev F cf cg x.unpair.1
          (fun y => ih e cf y hcf hcfe) (fun y => ih e cg y hcg hcge) x.unpair.2
      | rfind' cf => rfl

theorem Ψv3aux_eq (F d : Nat) (c : OCode) (x : Nat) (h : codeSize c ≤ d) :
    Ψv3aux (Ψv3 F) (F + 1) d c x = Ψv3 (F + 1) c x :=
  Ψv3aux_irrel (Ψv3 F) (F + 1) d (codeSize c) c x h (Nat.le_refl _)

theorem Ψv3_pair_eq (cf cg : OCode) (F x : Nat) :
    Ψv3 (F + 1) (.pair cf cg) x = Ψv3 (F + 1) cf x + Ψv3 (F + 1) cg x := by
  have h1 : Ψv3 (F + 1) (.pair cf cg) x
      = Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + codeSize cg + 1) (.pair cf cg) x :=
    (Ψv3aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + codeSize cg) cf x
      + Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + codeSize cg) cg x = _
  rw [Ψv3aux_eq F _ _ _ (by omega), Ψv3aux_eq F _ _ _ (by omega)]

theorem Ψv3_comp_eq (cf cg : OCode) (F x : Nat) :
    Ψv3 (F + 1) (.comp cf cg) x
      = Ψv3 (F + 1) cg x + Ψv3 (F + 1) cf (min (out0Val cg x (F + 1)) F) := by
  have h1 : Ψv3 (F + 1) (.comp cf cg) x
      = Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + codeSize cg + 1) (.comp cf cg) x :=
    (Ψv3aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + codeSize cg) cg x
      + Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + codeSize cg) cf
          (min (out0Val cg x (F + 1)) ((F + 1) - 1)) = _
  rw [Ψv3aux_eq F _ _ _ (by omega), Ψv3aux_eq F _ _ _ (by omega),
    show (F + 1) - 1 = F by omega]

theorem Ψv3_rfind_eq (cf : OCode) (F x : Nat) :
    Ψv3 (F + 1) (.rfind' cf) x = EBSumOfC
      (fun k => EBT2 (F + 1) cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1)) := by
  have h1 : Ψv3 (F + 1) (.rfind' cf) x
      = Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + 1) (.rfind' cf) x :=
    (Ψv3aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  rfl

theorem Ψv3_prec_aux (cf cg : OCode) (F x : Nat) :
    Ψv3 (F + 1) (.prec cf cg) x
      = EBprec (Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + codeSize cg))
          (Ψv3 F) (F + 1) cf cg x.unpair.1 x.unpair.2 := by
  have h1 : Ψv3 (F + 1) (.prec cf cg) x
      = Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + codeSize cg + 1) (.prec cf cg) x :=
    (Ψv3aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  rfl

theorem Ψv3_query_succ : ∀ (F x : Nat), Ψv3 (F + 1) .query x = 1 :=
  fun F x => rfl

theorem Ψv3_zero_leaf_succ : ∀ (F x : Nat), Ψv3 (F + 1) .zero x = 0 :=
  fun F x => rfl

theorem Ψv3_succ_leaf_succ : ∀ (F x : Nat), Ψv3 (F + 1) .succ x = 0 :=
  fun F x => rfl

theorem Ψv3_left_right_zero : ∀ (F x : Nat),
    Ψv3 (F + 1) .left x = 0 ∧ Ψv3 (F + 1) .right x = 0 :=
  fun F x => ⟨rfl, rfl⟩

/-- Direct trajectory soundness for Ψv3 (kernel):
successful empty evaluation cost ≤ Ψv3, by fuel
induction mirroring loop_15 `eval_empty_le_EBT3_aux`
with guard-clamped comp (clamp is identity on
successful cf inputs by `eval_succ_guard_local`) and
per-level prec charge. -/
theorem eval_empty_le_Ψv3_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ Ψv3 G c x := by
  intro F
  induction F with
  | zero =>
    intro G hG c x y q h
    have hG0 : G = 0 := by omega
    subst hG0
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro G hG c
    by_cases hGF : G ≤ F
    · exact ihF G hGF c
    · have hGeq : G = F + 1 := by omega
      subst hGeq
      induction c with
      | zero =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [Ψv3_zero_leaf_succ]
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [Ψv3_succ_leaf_succ]
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [(Ψv3_left_right_zero F x).1]
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [(Ψv3_left_right_zero F x).2]
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [Ψv3_query_succ]
      | pair cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
            | none => simp [OEvalnQ, hx, hf, hg] at h
            | some pg =>
              obtain ⟨yf, qf⟩ := pf
              obtain ⟨yg, qg⟩ := pg
              simp [OEvalnQ, hx, hf, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [Ψv3_pair_eq]
              exact Nat.add_le_add (ihf x yf qf hf) (ihg x yg qg hg)
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hg] at h
          | some pg =>
            obtain ⟨yg, qg⟩ := pg
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
            | none => simp [OEvalnQ, hx, hg, hf] at h
            | some pf =>
              obtain ⟨yf, qf⟩ := pf
              simp [OEvalnQ, hx, hg, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [Ψv3_comp_eq]
              have hyg : yg = out0Val cg x (F + 1) :=
                out0Val_spec cg x (F + 1) yg qg hg
              have hygF : yg ≤ F := eval_succ_guard_local hf
              rw [← hyg, Nat.min_eq_left hygF]
              exact Nat.add_le_add (ihg x yg qg hg) (ihf yg yf qf hf)
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        by_cases hx : Nat.pair a m ≤ F
        · cases m with
          | zero =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              simp [OEvalnQ, hx, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqb : qb ≤ Ψv3aux (Ψv3 F) (F + 1)
                    (codeSize cf + codeSize cg) cf a := by
                rw [Ψv3aux_eq F _ _ _ (by omega)]
                exact ihf a yf qb hf
              have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
              rw [Ψv3_prec_aux, hun1, hun2]
              exact hqb
          | succ m =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg)
                  (Nat.pair a m) with
              | none => simp [OEvalnQ, hx, hf, hrec] at h
              | some pr =>
                obtain ⟨i, qi⟩ := pr
                cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                    (Nat.pair a (Nat.pair m i)) with
                | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
                | some pg =>
                  obtain ⟨z, qz⟩ := pg
                  simp [OEvalnQ, hx, hf, hrec, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hqb : qb ≤ Ψv3aux (Ψv3 F) (F + 1)
                        (codeSize cf + codeSize cg) cf a := by
                    rw [Ψv3aux_eq F _ _ _ (by omega)]
                    exact ihf a yf qb hf
                  have hqi : qi ≤ Ψv3 F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hqz : qz ≤ Ψv3aux (Ψv3 F) (F + 1)
                        (codeSize cf + codeSize cg) cg
                        (Nat.pair a (Nat.pair m i)) := by
                    rw [Ψv3aux_eq F _ _ _ (by omega)]
                    exact ihg _ z qz hg
                  have hseq : out0Val (.prec cf cg) (Nat.pair a m) F = i :=
                    (out0Val_spec (.prec cf cg) (Nat.pair a m) F i qi hrec).symm
                  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
                    rw [Nat.unpair_pair]
                  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
                    rw [Nat.unpair_pair]
                  rw [Ψv3_prec_aux, hun1, hun2]
                  show Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + codeSize cg) cf a
                      + Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + codeSize cg) cg
                        (Nat.pair a (Nat.pair m
                          (out0Val (.prec cf cg) (Nat.pair a m) ((F + 1) - 1))))
                      + Ψv3 F (.prec cf cg) (Nat.pair a m)
                      + EBprec (Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + codeSize cg))
                        (Ψv3 F) (F + 1) cf cg a m
                    ≥ qb + qi + qz
                  have hF1 : (F + 1) - 1 = F := by omega
                  rw [hF1, hseq]
                  omega
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        have aux : ∀ (G : Nat), G ≤ F + 1 → ∀ (a m res qr : Nat),
            OEvalnQ (fun _ => false) G (.rfind' cf) (Nat.pair a m)
              = some (res, qr) →
            m ≤ res
              ∧ qr ≤ EBSumOfC (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                  (res - m) := by
          intro G
          induction G with
          | zero =>
            intro _ a m res qr h
            simp [OEvalnQ] at h
          | succ G ihG =>
            intro hG a m res qr h
            have hcfb : ∀ (z yv qv : Nat),
                OEvalnQ (fun _ => false) (G + 1) cf z = some (yv, qv) →
                qv ≤ EBT2 (F + 1) cf z := by
              intro z yv qv hz
              exact le_trans (eval_empty_le_EBT2 (G + 1) cf z yv qv hz)
                (EBT2_mono_le (by omega) cf z)
            by_cases hx2 : Nat.pair a m ≤ G
            · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
              | none => simp [OEvalnQ, hx2, hf] at h
              | some pf =>
                obtain ⟨yv, qx⟩ := pf
                have hqx := hcfb _ _ _ hf
                by_cases hy : yv = 0
                · simp [OEvalnQ, hx2, hf, hy] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨le_rfl, ?_⟩
                  have h0 : EBT2 (F + 1) cf (Nat.pair a (m + 0))
                      ≤ EBSumOfC (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                          (m - m) :=
                    le_EBSumOfC (g := fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                      (Nat.zero_le _)
                  rw [Nat.add_zero] at h0
                  exact le_trans hqx h0
                · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
                      (Nat.pair a (m + 1)) with
                  | none => simp [OEvalnQ, hx2, hf, hy, hrec] at h
                  | some pr =>
                    obtain ⟨res2, qr2⟩ := pr
                    simp [OEvalnQ, hx2, hf, hy, hrec] at h
                    obtain ⟨h1, h2⟩ := h
                    subst h1
                    rw [← h2]
                    obtain ⟨hmle, hqr⟩ :=
                      ihG (by omega) a (m + 1) res2 qr2 hrec
                    refine ⟨by omega, ?_⟩
                    have hsplit : EBSumOfC
                          (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                          (res2 - m)
                        = EBT2 (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) := by
                      have hB : res2 - m = (res2 - (m + 1)) + 1 := by omega
                      have hs := EBSumOfC_succ_split
                        (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                        (res2 - (m + 1))
                      rw [hB, hs]
                      show EBT2 (F + 1) cf (Nat.pair a (m + 0))
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + (k + 1)))) (res2 - (m + 1))
                        = EBT2 (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1))
                      have hcong : EBSumOfC
                            (fun k => EBT2 (F + 1) cf (Nat.pair a (m + (k + 1))))
                            (res2 - (m + 1))
                          = EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        EBSumOfC_congr (fun k _ => by
                          have hidx : m + (k + 1) = m + 1 + k := by ring
                          rw [hidx])
                      rw [hcong, show m + 0 = m from Nat.add_zero m]
                    calc qx + qr2
                        ≤ EBT2 (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        Nat.add_le_add hqx hqr
                      _ = EBSumOfC (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                            (res2 - m) := hsplit.symm
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
        have hstop : stopIdx cf (Nat.pair a m) (F + 1) = y - m := by
          have hh := stopIdx_of_eval cf (Nat.pair a m) y q (F + 1) h
          rwa [hun2] at hh
        rw [Ψv3_rfind_eq, hun1, hun2, hstop]
        exact hqr

theorem eval_empty_le_Ψv3 (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ Ψv3 F c x :=
  eval_empty_le_Ψv3_aux F F le_rfl c x y q h

/-- Guard-clamped soundness (kernel): tmCost ≤ Ψv3 on
all inputs; failure case 0 by tmCost definition. The
comp clamp is the identity on successful trajectories
(`eval_succ_guard_local`), so no EBT3 intermediate is
needed or available (loop_18 clamp counterexample). -/
theorem tmCost_le_Ψv3 : ∀ (c : OCode) (F x : Nat),
    (tmCost (fun _ => false) F c x).2 ≤ Ψv3 F c x := by
  intro c F x
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he]
  | some p =>
    obtain ⟨y, q⟩ := p
    have hle := eval_empty_le_Ψv3 F c x y q he
    simp [tmCost, he]
    exact hle

/-! ## Ψv3 vs altQ comparison (loop_collapse_23): the comp
clamp kills the satCode crossing (cf charged at
`min (tpVal, F)`, snd `≤ F`), but the prec cg round term
at snd ≥ 1 resurrects bound-form crossing: Ψv3 charges
cg at `pair a (pair m (out0Val prec (pair a m) (F-1)))`
UNCLAMPED, so a tower `i₀ = out0Val prec (pair 0 0)` from
a tpCode cf feeds `precChain 1` a snd of tower size.
Family `precSatCode s = .prec (tpCode (3s)) (precChain 1)`
at `x = pair 0 1`, clock `12s+10 = 3(4s+2)+4`: Ψv3 bound
≥ altQ (4s+2) ∀s ≥ 2 (kernel below), while actual tmCost
= (K, 0) (cg guard fails at the tower pair input).
Bound-form crossing alone = UNKNOWN (exact remaining
term: guard-clamped prec cg term, cf. loop_22 comp term);
minimum stays 7. Straight/rfindNest/precChain-0 sharpness
for Ψv3 below (kernel). -/

theorem Ψv3_straight_le : ∀ (F : Nat) (c : OCode) (x : Nat),
    straightB c = true → Ψv3 F c x ≤ codeSize c := by
  intro F
  induction F with
  | zero =>
    intro c x _
    exact Nat.zero_le _
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x _
      rw [Ψv3_zero_leaf_succ]
      exact Nat.zero_le _
    | succ =>
      intro x _
      rw [Ψv3_succ_leaf_succ]
      exact Nat.zero_le _
    | left =>
      intro x _
      rw [(Ψv3_left_right_zero F x).1]
      exact Nat.zero_le _
    | right =>
      intro x _
      rw [(Ψv3_left_right_zero F x).2]
      exact Nat.zero_le _
    | query =>
      intro x _
      exact le_of_eq (Ψv3_query_succ F x)
    | pair cf cg ihf ihg =>
      intro x hst
      simp only [straightB, Bool.and_eq_true] at hst
      rw [Ψv3_pair_eq]
      have h1 := ihf x hst.1
      have h2 := ihg x hst.2
      simp only [codeSize]
      omega
    | comp cf cg ihf ihg =>
      intro x hst
      simp only [straightB, Bool.and_eq_true] at hst
      rw [Ψv3_comp_eq]
      have h1 := ihg x hst.2
      have h2 := ihf (min (out0Val cg x (F + 1)) F) hst.1
      simp only [codeSize]
      omega
    | prec cf cg _ _ =>
      intro x hst
      simp [straightB] at hst
    | rfind' cf _ =>
      intro x hst
      simp [straightB] at hst

theorem prod_straight_Ψv3 {c : OCode} {x d : Nat}
    (hst : straightB c = true) (hrep : codeSize c * (x + 1) = 3 * d + 4)
    (hd : 1 ≤ d) :
    Ψv3 (codeSize c * (x + 1)) c x ≤ altQ d := by
  have h1 : Ψv3 (codeSize c * (x + 1)) c x ≤ codeSize c :=
    Ψv3_straight_le _ c x hst
  have hsz : codeSize c ≤ codeSize c * (x + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 := three_d_add_four_le_altQ d hd
  omega

theorem Ψv3_rfindNest_le : ∀ (F k x : Nat), Ψv3 F (rfindNest k) x ≤ 1 := by
  intro F k x
  cases F with
  | zero => exact Nat.zero_le _
  | succ F =>
    cases k with
    | zero =>
      show Ψv3 (F + 1) .query x ≤ 1
      exact le_of_eq (Ψv3_query_succ F x)
    | succ k =>
      show Ψv3 (F + 1) (.rfind' (rfindNest k)) x ≤ 1
      rw [Ψv3_rfind_eq, stopIdx_rfindNest_zero]
      show EBT2 (F + 1) (rfindNest k) (Nat.pair x.unpair.1 (x.unpair.2 + 0)) ≤ 1
      exact EBT2_rfindNest_le (F + 1) k _

theorem Ψv3_precChain_zero_le : ∀ (d F : Nat), Ψv3 F (precChain d) 0 ≤ 1 := by
  intro d
  induction d with
  | zero =>
    intro F
    cases F with
    | zero => exact Nat.zero_le _
    | succ F =>
      show Ψv3 (F + 1) .query 0 ≤ 1
      exact le_of_eq (Ψv3_query_succ F 0)
  | succ d ih =>
    intro F
    cases F with
    | zero => exact Nat.zero_le _
    | succ F =>
      have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
      have hun1 : (0 : Nat).unpair.1 = 0 := (unpair_of_pair 0 0 0 hpair00).1
      have hun2 : (0 : Nat).unpair.2 = 0 := (unpair_of_pair 0 0 0 hpair00).2
      show Ψv3 (F + 1) (.prec (precChain d) .query) 0 ≤ 1
      rw [Ψv3_prec_aux, hun1, hun2]
      show Ψv3aux (Ψv3 F) (F + 1) (codeSize (precChain d) + codeSize .query)
          (precChain d) 0 ≤ 1
      rw [Ψv3aux_eq F _ _ _ (by omega)]
      exact ih (F + 1)

theorem Ψv3_precChain1_ge : ∀ (F a m : Nat),
    m + 1 ≤ Ψv3 (F + 1) (precChain 1) (Nat.pair a m) := by
  intro F a m
  have h1 : Ψv3 (F + 1) (precChain 1) (Nat.pair a m)
      = EBprec (Ψv3aux (Ψv3 F) (F + 1) (codeSize .query + codeSize .query))
          (Ψv3 F) (F + 1) .query .query a m := by
    have hh := Ψv3_prec_aux .query .query F (Nat.pair a m)
    rw [Nat.unpair_pair] at hh
    exact hh
  rw [h1]
  exact EBprec_query_ge (fun y => rfl) m

/-- Prec-tower saturation code for Ψv3: cf = tpCode tower
feeds the prec cg round at snd level 1 a tower-sized
`i₀`; cg = precChain 1 charges linearly in that snd. -/
def precSatCode (s : Nat) : OCode :=
  .prec (tpCode (3 * s)) (precChain 1)

theorem codeSize_precSatCode : ∀ s, codeSize (precSatCode s) = 6 * s + 5 := by
  intro s
  have h1 : codeSize (precChain 1) = 3 := by
    have hh := codeSize_precChain 1
    omega
  show codeSize (.prec (tpCode (3 * s)) (precChain 1)) = 6 * s + 5
  simp only [codeSize, codeSize_tpCode, h1]
  omega

theorem clockProd_precSatCode : ∀ s,
    clockProd (precSatCode s, Nat.pair 0 1) = 12 * s + 10 := by
  intro s
  have hp01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
  show codeSize (precSatCode s) * (Nat.pair 0 1 + 1) = 12 * s + 10
  rw [codeSize_precSatCode, hp01]
  ring

theorem aux_pow8_exp : ∀ k, 8 * k + 22 ≤ 2 ^ (3 * k + 5) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    have e2 : (2 : Nat) ^ (3 * (k + 1) + 5) = 8 * 2 ^ (3 * k + 5) := by
      rw [show 3 * (k + 1) + 5 = (3 * k + 5) + 3 by ring, pow_add]
      norm_num
      ring
    rw [e2]
    omega

theorem aux_pow12_exp : ∀ k, 12 * k + 34 ≤ 2 ^ (3 * k + 6) := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    have e2 : (2 : Nat) ^ (3 * (k + 1) + 6) = 8 * 2 ^ (3 * k + 6) := by
      rw [show 3 * (k + 1) + 6 = (3 * k + 6) + 3 by ring, pow_add]
      norm_num
      ring
    rw [e2]
    omega

theorem precSatCode_eval_pair00 : ∀ s,
    OEvalnQ (fun _ => false) (12 * s + 9)
      (.prec (tpCode (3 * s)) (precChain 1)) (Nat.pair 0 0)
    = some (tpVal (3 * s), 0) := by
  intro s
  have hcf : OEvalnQ (fun _ => false) (12 * s + 9) (tpCode (3 * s)) 0
      = some (tpVal (3 * s), 0) :=
    tpCode_eval (3 * s) (12 * s + 9) (by omega)
  have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
  have hun0 : (0 : Nat).unpair = (0, 0) := by
    rw [← hpair00]
    exact Nat.unpair_pair 0 0
  have hg0 : (0 : Nat) ≤ 12 * s + 8 := Nat.zero_le _
  rw [show 12 * s + 9 = (12 * s + 8) + 1 by ring, hpair00]
  simp [OEvalnQ, hun0, hg0, hcf]

/-- Ψv3 bound-form crossing via the prec cg driver
(kernel): at `K = 3(4s+2)+4`, Ψv3 ≥ altQ (4s+2) on
precSatCode — the snd=1 EBprec cg term at tower `i₀`. -/
theorem Ψv3_precSatCode_ge : ∀ s, 2 ≤ s →
    altQ (4 * s + 2) ≤ Ψv3 (12 * s + 10) (precSatCode s) (Nat.pair 0 1) := by
  intro s hs
  have hout : out0Val (.prec (tpCode (3 * s)) (precChain 1)) (Nat.pair 0 0)
      ((12 * s + 10) - 1) = tpVal (3 * s) := by
    rw [show (12 * s + 10) - 1 = 12 * s + 9 by omega, out0Val_eq_match,
      precSatCode_eval_pair00 s]
  have hprec : Ψv3 (12 * s + 10) (precSatCode s) (Nat.pair 0 1)
      = EBprec (Ψv3aux (Ψv3 (12 * s + 9)) (12 * s + 10)
          (codeSize (tpCode (3 * s)) + codeSize (precChain 1)))
          (Ψv3 (12 * s + 9)) (12 * s + 10) (tpCode (3 * s)) (precChain 1) 0 1 := by
    have hh := Ψv3_prec_aux (tpCode (3 * s)) (precChain 1) (12 * s + 9)
      (Nat.pair 0 1)
    rw [Nat.unpair_pair, show (12 * s + 9) + 1 = 12 * s + 10 by ring] at hh
    exact hh
  have hcgterm : Ψv3 (12 * s + 10) (precChain 1)
        (Nat.pair 0 (Nat.pair 0 (tpVal (3 * s))))
      ≤ Ψv3 (12 * s + 10) (precSatCode s) (Nat.pair 0 1) := by
    rw [hprec]
    show Ψv3 (12 * s + 10) (precChain 1)
          (Nat.pair 0 (Nat.pair 0 (tpVal (3 * s))))
        ≤ Ψv3aux (Ψv3 (12 * s + 9)) (12 * s + 10)
            (codeSize (tpCode (3 * s)) + codeSize (precChain 1))
            (tpCode (3 * s)) 0
          + Ψv3aux (Ψv3 (12 * s + 9)) (12 * s + 10)
            (codeSize (tpCode (3 * s)) + codeSize (precChain 1))
            (precChain 1)
            (Nat.pair 0 (Nat.pair 0
              (out0Val (.prec (tpCode (3 * s)) (precChain 1)) (Nat.pair 0 0)
                ((12 * s + 10) - 1))))
          + Ψv3 (12 * s + 9) (.prec (tpCode (3 * s)) (precChain 1))
            (Nat.pair 0 0)
          + EBprec (Ψv3aux (Ψv3 (12 * s + 9)) (12 * s + 10)
              (codeSize (tpCode (3 * s)) + codeSize (precChain 1)))
              (Ψv3 (12 * s + 9)) (12 * s + 10) (tpCode (3 * s))
              (precChain 1) 0 0
    rw [hout]
    have hU := Ψv3aux_eq (12 * s + 9)
      (codeSize (tpCode (3 * s)) + codeSize (precChain 1)) (precChain 1)
      (Nat.pair 0 (Nat.pair 0 (tpVal (3 * s)))) (by omega)
    rw [show (12 * s + 9) + 1 = 12 * s + 10 by ring] at hU
    rw [hU]
    omega
  have hge1 : Nat.pair 0 (tpVal (3 * s)) + 1
      ≤ Ψv3 (12 * s + 10) (precChain 1)
          (Nat.pair 0 (Nat.pair 0 (tpVal (3 * s)))) := by
    have hh := Ψv3_precChain1_ge (12 * s + 9) 0 (Nat.pair 0 (tpVal (3 * s)))
    rw [show (12 * s + 9) + 1 = 12 * s + 10 by ring] at hh
    exact hh
  have htp : (2 : Nat) ^ (2 ^ (3 * s - 1)) ≤ tpVal (3 * s) := by
    have hh := tpVal_ge_pow (3 * s - 1)
    rw [show 3 * s - 1 + 1 = 3 * s by omega] at hh
    exact hh
  have hexp : 8 * s + 6 ≤ 2 ^ (3 * s - 1) := by
    have h8 := aux_pow8_exp (s - 2)
    rw [show 3 * (s - 2) + 5 = 3 * s - 1 by omega] at h8
    omega
  have hpow : (3 : Nat) ^ (4 * s + 3) ≤ 2 ^ (8 * s + 6) := by
    calc (3 : Nat) ^ (4 * s + 3) ≤ 4 ^ (4 * s + 3) :=
          Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (4 * s + 3)) := by
          show (2 ^ 2) ^ (4 * s + 3) = 2 ^ (2 * (4 * s + 3))
          exact (pow_mul 2 2 _).symm
      _ = 2 ^ (8 * s + 6) := by
          congr 1
          ring
  calc altQ (4 * s + 2) ≤ 3 ^ (4 * s + 3) := le_of_lt (altQ_lt_pow3_succ _)
    _ ≤ 2 ^ (8 * s + 6) := hpow
    _ ≤ 2 ^ (2 ^ (3 * s - 1)) :=
        Nat.pow_le_pow_right (by norm_num) hexp
    _ ≤ tpVal (3 * s) := htp
    _ ≤ Nat.pair 0 (tpVal (3 * s)) := le_pair_right 0 _
    _ ≤ Nat.pair 0 (tpVal (3 * s)) + 1 := by omega
    _ ≤ Ψv3 (12 * s + 10) (precChain 1)
          (Nat.pair 0 (Nat.pair 0 (tpVal (3 * s)))) := hge1
    _ ≤ Ψv3 (12 * s + 10) (precSatCode s) (Nat.pair 0 1) := hcgterm

theorem Ψv3_precSatCode_saturation : ∀ s, 2 ≤ s →
    altQ (4 * s + 2) ≤ Ψv3 (3 * (4 * s + 2) + 4) (precSatCode s) (Nat.pair 0 1)
    ∧ clockProd (precSatCode s, Nat.pair 0 1) = 3 * (4 * s + 2) + 4 := by
  intro s hs
  have e : 3 * (4 * s + 2) + 4 = 12 * s + 10 := by ring
  rw [e]
  exact ⟨Ψv3_precSatCode_ge s hs, clockProd_precSatCode s⟩

theorem Ψv3_not_lt_altQ_all : ¬ ∀ (d : Nat), 2 ≤ d → ∀ (c : OCode) (x : Nat),
    clockProd (c, x) = 3 * d + 4 → Ψv3 (3 * d + 4) c x < altQ d := by
  intro h
  have hh := h 10 (by norm_num) (precSatCode 2) (Nat.pair 0 1)
    (by rw [clockProd_precSatCode])
  have hge : altQ 10 ≤ Ψv3 (3 * 10 + 4) (precSatCode 2) (Nat.pair 0 1) :=
    Ψv3_precSatCode_ge 2 (by norm_num)
  omega

/-- Actual tmCost on the Ψv3 crossing family is `(K, 0)`
(kernel): the snd=1 cg round input `pair 0 (pair 0 tpVal)`
fails its guard, so the prec evaluation is `none`.
Ψv3 bound-crossing ≠ actual saturation. -/
theorem precSatCode_tmCost_zero : ∀ s, 2 ≤ s →
    tmCost (fun _ => false) (12 * s + 10) (precSatCode s) (Nat.pair 0 1)
    = (12 * s + 10, 0) := by
  intro s hs
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
  have hcf : OEvalnQ (fun _ => false) (12 * (k + 2) + 10) (tpCode (3 * (k + 2))) 0
      = some (tpVal (3 * (k + 2)), 0) :=
    tpCode_eval _ _ (by omega)
  have hrec := precSatCode_eval_pair00 (k + 2)
  have hgt : ¬ Nat.pair 0 (Nat.pair 0 (tpVal (3 * (k + 2))))
      ≤ 12 * (k + 2) + 9 := by
    have h1 : tpVal (3 * (k + 2))
        ≤ Nat.pair 0 (Nat.pair 0 (tpVal (3 * (k + 2)))) :=
      le_trans (le_pair_right 0 _) (le_pair_right 0 _)
    have h2 : (2 : Nat) ^ (2 ^ (3 * k + 5)) ≤ tpVal (3 * (k + 2)) := by
      have hh := tpVal_ge_pow (3 * k + 5)
      rw [show 3 * k + 5 + 1 = 3 * (k + 2) by ring] at hh
      exact hh
    have h3 : (2 : Nat) ^ (3 * k + 6) ≤ 2 ^ (2 ^ (3 * k + 5)) :=
      Nat.pow_le_pow_right (by norm_num)
        (by have hh := aux_pow_le_exp19 k; omega)
    have h4 := aux_pow12_exp k
    omega
  have hp01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
  have hg1 : Nat.pair 0 1 ≤ 12 * (k + 2) + 9 := by
    rw [hp01]
    omega
  have hcf' : OEvalnQ (fun _ => false) ((12 * (k + 2) + 9) + 1)
      (tpCode (3 * (k + 2))) 0 = some (tpVal (3 * (k + 2)), 0) :=
    tpCode_eval _ _ (by omega)
  have hcg' : OEvalnQ (fun _ => false) ((12 * (k + 2) + 9) + 1)
      (precChain 1) (Nat.pair 0 (Nat.pair 0 (tpVal (3 * (k + 2))))) = none := by
    simp [OEvalnQ, precChain, hgt]
  have hnone : OEvalnQ (fun _ => false) (12 * (k + 2) + 10)
      (precSatCode (k + 2)) (Nat.pair 0 1) = none := by
    show OEvalnQ (fun _ => false) ((12 * (k + 2) + 9) + 1)
      (.prec (tpCode (3 * (k + 2))) (precChain 1)) (Nat.pair 0 1) = none
    simp [OEvalnQ, Nat.unpair_pair, hg1, hcf', hrec, hcg']
    intro a b hab a_2 b_2 hcgx
    have hg00 : Nat.pair 0 0 ≤ 12 * (k + 2) + 8 := by
      have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
      rw [hpair00]
      omega
    have hcf8 : OEvalnQ (fun _ => false) ((12 * (k + 2) + 8) + 1)
        (tpCode (3 * (k + 2))) 0 = some (tpVal (3 * (k + 2)), 0) :=
      tpCode_eval _ _ (by omega)
    simp [hg00, hcf8] at hab
    obtain ⟨rfl, -⟩ := hab
    rw [hcg'] at hcgx
    cases hcgx
  simp [tmCost, hnone]

#print axioms tmCost_le_Ψv2
#print axioms Ψv2_straight_le
#print axioms prod_straight_Ψv2
#print axioms Ψv2_rfindNest_le
#print axioms Ψv2_precChain_zero_le
#print axioms altQ_Φsharp_cross_odd

#print axioms EBprec_le_linear
#print axioms EBT3prec_le_EBprec
#print axioms EBT3_le_EBsharp
#print axioms tmCost_le_EBsharp
#print axioms EBonce_not_sound
#print axioms EBsharp_straight_le
#print axioms prod_straight_EBsharp
#print axioms EBsharp_satCode_ge
#print axioms EBsharp_saturation
#print axioms EBsharp_not_lt_altQ_all


/-! ## Ψv3 comparison (loop_collapse_22 continued)

Kernel bounds: Ψv3 precChain1 at snd m ≤ 3·2^m − 2
(prev-sum exact cancellation: EBprec unfold charges
(2m+1) unit query terms plus Σ_{j<m} prev_j, and
Σ_{j<m}(3·2^j − 2) = 3·(2^m − 1) − 2m); Ψv3
precChain-nested ≤ 2·3^d − 1 ∀F d (snd=1 chain:
2·cf + 1·cg + prev ≤ 2(2·3^d−1)+1+(2·3^d−1)
≤ 2·3^{d+1}−1), hence < altQ at its clock ∀d≥2
(loop_18 calc shape); Ψv3 satCode < altQ (2s+1)
∀s≥2 (comp clamp min(tpVal, 6s+6) = 6s+6, snd ≤ s+3,
precChain1 ≤ 3·2^{s+3}−2, tpCode straight ≤ 6s+1;
arithmetic 6s+1+(3·2^{s+3}−2) < 3^{2s+1} ≤ altQ).
Straight codes: Ψv3 ≤ codeSize ≤ altQ ∀d≥1.
Loop_18 instance recomputed: EBT3 = 24, Ψv3 = 4
(disclosed native_decide below; clamp at F−1=3 vs
ΨU3m2 clamp at F=4 giving 9). General ∀codes
Φ^v3 < altQ is NOT proved: remaining term is
EBprec's prev-per-level sum at unbounded snd inside
cf positions of arbitrary codes (fuel-prev chain);
minimum stays 7. -/

theorem Ψv3_prec_snd0_succ (cf cg : OCode) (F a : Nat) :
    Ψv3 (F + 1) (.prec cf cg) (Nat.pair a 0) = Ψv3 (F + 1) cf a := by
  rw [Ψv3_prec_aux]
  have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
  have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
  rw [hun1, hun2]
  show Ψv3aux (Ψv3 F) (F + 1) (codeSize cf + codeSize cg) cf a = _
  exact Ψv3aux_eq F _ _ _ (by omega)

theorem Ψv3_straight_le22 : ∀ (F : Nat) (c : OCode) (x : Nat),
    straightB c = true → Ψv3 F c x ≤ codeSize c := by
  intro F
  induction F with
  | zero =>
    intro c x _
    exact Nat.zero_le _
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x _
      rw [Ψv3_zero_leaf_succ]
      exact Nat.zero_le _
    | succ =>
      intro x _
      rw [Ψv3_succ_leaf_succ]
      exact Nat.zero_le _
    | left =>
      intro x _
      rw [(Ψv3_left_right_zero F x).1]
      exact Nat.zero_le _
    | right =>
      intro x _
      rw [(Ψv3_left_right_zero F x).2]
      exact Nat.zero_le _
    | query =>
      intro x _
      exact le_of_eq (Ψv3_query_succ F x)
    | pair cf cg ihf ihg =>
      intro x hst
      simp only [straightB, Bool.and_eq_true] at hst
      rw [Ψv3_pair_eq]
      have h1 := ihf x hst.1
      have h2 := ihg x hst.2
      simp only [codeSize]
      omega
    | comp cf cg ihf ihg =>
      intro x hst
      simp only [straightB, Bool.and_eq_true] at hst
      rw [Ψv3_comp_eq]
      have h1 := ihg x hst.2
      have h2 := ihf (min (out0Val cg x (F + 1)) F) hst.1
      simp only [codeSize]
      omega
    | prec cf cg _ _ =>
      intro x hst
      simp [straightB] at hst
    | rfind' cf _ =>
      intro x hst
      simp [straightB] at hst

theorem prod_straight_Ψv3_22 {c : OCode} {x d : Nat}
    (hst : straightB c = true) (hrep : codeSize c * (x + 1) = 3 * d + 4)
    (hd : 1 ≤ d) :
    Ψv3 (codeSize c * (x + 1)) c x ≤ altQ d := by
  have h1 : Ψv3 (codeSize c * (x + 1)) c x ≤ codeSize c :=
    Ψv3_straight_le _ c x hst
  have hsz : codeSize c ≤ codeSize c * (x + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 := three_d_add_four_le_altQ d hd
  omega

theorem straightB_tpCode : ∀ t, straightB (tpCode t) = true := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show straightB (.pair .succ (tpCode t)) = true
    simp [straightB, ih]

theorem Ψv3_tpCode_le : ∀ (F t x : Nat), Ψv3 F (tpCode t) x ≤ 2 * t + 1 := by
  intro F t x
  have hh := Ψv3_straight_le F (tpCode t) x (straightB_tpCode t)
  rwa [codeSize_tpCode] at hh

/-- EBprec query unfold bound (kernel): cf/cg query
terms contribute exactly 2m+1; prev terms are the
fuel-prev prec values at snd levels 0..m−1. -/
theorem EBprec_query_le_sum {U : OCode → Nat → Nat}
    {prev : OCode → Nat → Nat} {F' a : Nat}
    (hU : ∀ y, U .query y = 1) :
    ∀ m, EBprec U prev F' .query .query a m
      ≤ (2 * m + 1)
        + EBSumOfC (fun j => prev (.prec .query .query) (Nat.pair a j)) (m - 1) := by
  intro m
  induction m with
  | zero =>
    show U .query a ≤ (2 * 0 + 1)
      + EBSumOfC (fun j => prev (.prec .query .query) (Nat.pair a j)) 0
    rw [hU a]
    omega
  | succ m ih =>
    cases m with
    | zero =>
      show U .query a
          + U .query (Nat.pair a (Nat.pair 0
              (out0Val (.prec .query .query) (Nat.pair a 0) (F' - 1))))
          + prev (.prec .query .query) (Nat.pair a 0)
          + U .query a
        ≤ (2 * (0 + 1) + 1)
          + EBSumOfC (fun j => prev (.prec .query .query) (Nat.pair a j)) 0
      rw [hU a, hU _]
      show (1 : Nat) + 1
          + prev (.prec .query .query) (Nat.pair a 0) + 1
        ≤ 3 + prev (.prec .query .query) (Nat.pair a 0)
      omega
    | succ m =>
      show U .query a
          + U .query (Nat.pair a (Nat.pair (m + 1)
              (out0Val (.prec .query .query) (Nat.pair a (m + 1)) (F' - 1))))
          + prev (.prec .query .query) (Nat.pair a (m + 1))
          + EBprec U prev F' .query .query a (m + 1)
        ≤ (2 * (m + 1 + 1) + 1)
          + EBSumOfC (fun j => prev (.prec .query .query) (Nat.pair a j))
              (m + 1 + 1 - 1)
      rw [hU a, hU _, show m + 1 + 1 - 1 = m + 1 by omega]
      rw [show m + 1 - 1 = m by omega] at ih
      have hsplit : EBSumOfC
            (fun j => prev (.prec .query .query) (Nat.pair a j)) (m + 1)
          = EBSumOfC (fun j => prev (.prec .query .query) (Nat.pair a j)) m
            + prev (.prec .query .query) (Nat.pair a (m + 1)) := rfl
      rw [hsplit]
      omega

theorem EBSumOfC_three_mul_pow_sub_two : ∀ m, 1 ≤ m →
    EBSumOfC (fun j => 3 * 2 ^ j - 2) (m - 1) + 2 * m = 3 * (2 ^ m - 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num [EBSumOfC]
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [show k + 1 + 1 - 1 = k + 1 by omega]
    rw [show k + 1 - 1 = k by omega] at ih
    have hsplit : EBSumOfC (fun j => 3 * 2 ^ j - 2) (k + 1)
        = EBSumOfC (fun j => 3 * 2 ^ j - 2) k + (3 * 2 ^ (k + 1) - 2) := rfl
    rw [hsplit]
    have e : (2 : Nat) ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [e]
    have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- Ψv3 precChain1 exact-cancellation bound (kernel):
Ψv3 F (precChain 1) at snd m ≤ 3·2^m − 2 for all
fuel F (fuel-stabilized in F). -/
theorem Ψv3_precChain1_le : ∀ (F a m : Nat),
    Ψv3 F (precChain 1) (Nat.pair a m) ≤ 3 * 2 ^ m - 2 := by
  intro F
  induction F with
  | zero =>
    intro a m
    exact Nat.zero_le _
  | succ F ih =>
    intro a m
    have hpre : Ψv3 (F + 1) (precChain 1) (Nat.pair a m)
        = EBprec (Ψv3aux (Ψv3 F) (F + 1) (codeSize .query + codeSize .query))
            (Ψv3 F) (F + 1) .query .query a m := by
      have hh := Ψv3_prec_aux .query .query F (Nat.pair a m)
      rw [Nat.unpair_pair] at hh
      exact hh
    rw [hpre]
    cases m with
    | zero =>
      show Ψv3aux (Ψv3 F) (F + 1) (codeSize .query + codeSize .query) .query a
        ≤ 3 * 2 ^ 0 - 2
      show (1 : Nat) ≤ 3 * 2 ^ 0 - 2
      norm_num
    | succ m =>
      refine le_trans (EBprec_query_le_sum (fun y => rfl) (m + 1)) ?_
      have hmono : EBSumOfC
            (fun j => Ψv3 F (.prec .query .query) (Nat.pair a j)) ((m + 1) - 1)
          ≤ EBSumOfC (fun j => 3 * 2 ^ j - 2) ((m + 1) - 1) :=
        EBSumOfC_mono_f (fun j => ih a j) _
      have hsum := EBSumOfC_three_mul_pow_sub_two (m + 1) (by omega)
      have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      omega

/-- Ψv3 precChain-nested calibration (kernel):
Ψv3 F (precChain d) (nestInput d) ≤ 2·3^d − 1. -/
theorem Ψv3_precChain_nest_le : ∀ (F d : Nat),
    Ψv3 F (precChain d) (nestInput d) ≤ 2 * 3 ^ d - 1 := by
  intro F d
  induction d generalizing F with
  | zero =>
    cases F with
    | zero => exact Nat.zero_le _
    | succ F =>
      show Ψv3 (F + 1) .query 0 ≤ 2 * 3 ^ 0 - 1
      rw [Ψv3_query_succ]
      norm_num
  | succ d ih =>
    cases F with
    | zero => exact Nat.zero_le _
    | succ F =>
      show Ψv3 (F + 1) (.prec (precChain d) .query)
          (Nat.pair (nestInput d) 1) ≤ 2 * 3 ^ (d + 1) - 1
      rw [Ψv3_prec_aux]
      have hun1 : (Nat.pair (nestInput d) 1).unpair.1 = nestInput d := by
        rw [Nat.unpair_pair]
      have hun2 : (Nat.pair (nestInput d) 1).unpair.2 = 1 := by
        rw [Nat.unpair_pair]
      rw [hun1, hun2]
      show Ψv3aux (Ψv3 F) (F + 1) (codeSize (precChain d) + codeSize .query)
            (precChain d) (nestInput d)
          + Ψv3aux (Ψv3 F) (F + 1) (codeSize (precChain d) + codeSize .query)
            .query (Nat.pair (nestInput d) (Nat.pair 0
              (out0Val (.prec (precChain d) .query)
                (Nat.pair (nestInput d) 0) F)))
          + Ψv3 F (.prec (precChain d) .query) (Nat.pair (nestInput d) 0)
          + Ψv3aux (Ψv3 F) (F + 1) (codeSize (precChain d) + codeSize .query)
            (precChain d) (nestInput d)
        ≤ 2 * 3 ^ (d + 1) - 1
      have hcf1 : Ψv3aux (Ψv3 F) (F + 1)
            (codeSize (precChain d) + codeSize .query)
            (precChain d) (nestInput d)
          = Ψv3 (F + 1) (precChain d) (nestInput d) :=
        Ψv3aux_eq F _ _ _ (by omega)
      have hcg1 : Ψv3aux (Ψv3 F) (F + 1)
            (codeSize (precChain d) + codeSize .query) .query
            (Nat.pair (nestInput d) (Nat.pair 0
              (out0Val (.prec (precChain d) .query)
                (Nat.pair (nestInput d) 0) F))) = 1 := by
        rw [Ψv3aux_eq F _ _ _ (by omega)]
        exact Ψv3_query_succ F _
      have hprev : Ψv3 F (.prec (precChain d) .query)
            (Nat.pair (nestInput d) 0) ≤ 2 * 3 ^ d - 1 := by
        cases F with
        | zero => exact Nat.zero_le _
        | succ F =>
          rw [Ψv3_prec_snd0_succ]
          exact ih (F + 1)
      have hih1 : Ψv3 (F + 1) (precChain d) (nestInput d) ≤ 2 * 3 ^ d - 1 :=
        ih (F + 1)
      have hp3 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
      have hpow : (3 : Nat) ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
      rw [hcf1, hcg1, hpow]
      omega

theorem Ψv3_precChain_nest_lt_altQ : ∀ (F d : Nat), 2 ≤ d →
    Ψv3 F (precChain d) (nestInput d)
      < altQ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) := by
  intro F d hd
  have hK : (2 * d + 1) * (d + 2) ≤ (2 * d + 1) * (nestInput d + 1) :=
    Nat.mul_le_mul_left _ (by have hh := nestInput_ge d hd; omega)
  have hd2 : 2 * d ≤ d * d := Nat.mul_le_mul_right d hd
  have hd0 : d + 1 ≤ (((2 * d + 1) * (nestInput d + 1)) - 4) / 3 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : (0 : Nat) < 3)]
    have e : (2 * d + 1) * (d + 2) = 2 * (d * d) + 5 * d + 2 := by ring
    omega
  have hp : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  refine lt_of_le_of_lt (Ψv3_precChain_nest_le F d) ?_
  calc 2 * 3 ^ d - 1 < 2 * 3 ^ d := by omega
    _ ≤ 3 * 3 ^ d := Nat.mul_le_mul_right _ (by norm_num)
    _ = 3 ^ (d + 1) := by ring
    _ ≤ 3 ^ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) :=
        Nat.pow_le_pow_right (by norm_num) hd0
    _ ≤ altQ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) := altQ_ge_pow3 _

theorem snd_sq_le_pair : ∀ (z : Nat), z.unpair.2 * z.unpair.2 ≤ z := by
  intro z
  obtain ⟨a, b, rfl⟩ : ∃ a b, Nat.pair a b = z :=
    ⟨z.unpair.1, z.unpair.2, Nat.pair_unpair z⟩
  rw [Nat.unpair_pair]
  show b * b ≤ Nat.pair a b
  rw [pair_eq_local]
  by_cases hab : a < b
  · rw [if_pos hab]
    omega
  · rw [if_neg hab]
    have hbb : b * b ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
    omega

theorem aux_arith_sat : ∀ s, 2 ≤ s →
    6 * s + 1 + (3 * 2 ^ (s + 3) - 2) < 3 ^ (2 * s + 1) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
    have e1 : (2 : Nat) ^ (s + 1 + 3) = 2 * 2 ^ (s + 3) := by
      rw [show s + 1 + 3 = (s + 3) + 1 by omega, pow_succ]; ring
    have e2 : (3 : Nat) ^ (2 * (s + 1) + 1) = 9 * 3 ^ (2 * s + 1) := by
      rw [show 2 * (s + 1) + 1 = (2 * s + 1) + 2 by omega, pow_add]
      norm_num
      ring
    rw [e1, e2]
    have hp2 : 1 ≤ 2 ^ (s + 3) := Nat.one_le_pow _ _ (by norm_num)
    have hp3 : 1 ≤ 3 ^ (2 * s + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

/-- Ψv3 satCode (kernel): bound-form < altQ at odd
d=2s+1≥5 — the loop_21 EBsharp crossing is closed by
the guard clamp on this family. -/
theorem Ψv3_satCode_lt_altQ : ∀ s, 2 ≤ s →
    Ψv3 (6 * s + 7) (satCode s) 0 < altQ (2 * s + 1) := by
  intro s hs
  have hout : out0Val (tpCode (3 * s)) 0 ((6 * s + 6) + 1) = tpVal (3 * s) := by
    rw [out0Val_eq_match, tpCode_eval (3 * s) ((6 * s + 6) + 1) (by omega)]
  have hgt : 6 * s + 6 < tpVal (3 * s) := by
    have hh := tpVal_ge_pow (3 * s - 1)
    rw [show 3 * s - 1 + 1 = 3 * s by omega] at hh
    have hlin : 6 * s + 7 ≤ 2 ^ (3 * s - 1) := by
      have h19 := aux_pow_le_exp19 (s - 2)
      rw [show 3 * (s - 2) + 5 = 3 * s - 1 by omega] at h19
      omega
    have hle : 3 * s - 1 ≤ 2 ^ (3 * s - 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have hpow2 : (2 : Nat) ^ (3 * s - 1) ≤ 2 ^ (2 ^ (3 * s - 1)) :=
      Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hmin : min (out0Val (tpCode (3 * s)) 0 ((6 * s + 6) + 1)) (6 * s + 6)
      = 6 * s + 6 := by
    rw [hout]
    exact Nat.min_eq_right (by omega : 6 * s + 6 ≤ tpVal (3 * s))
  have hcomp : Ψv3 (6 * s + 7) (satCode s) 0
      = Ψv3 (6 * s + 7) (tpCode (3 * s)) 0
        + Ψv3 (6 * s + 7) (.pair (precChain 1) .zero) (6 * s + 6) := by
    calc Ψv3 (6 * s + 7) (satCode s) 0
        = Ψv3 ((6 * s + 6) + 1)
            (.comp (.pair (precChain 1) .zero) (tpCode (3 * s))) 0 := rfl
      _ = Ψv3 ((6 * s + 6) + 1) (tpCode (3 * s)) 0
            + Ψv3 ((6 * s + 6) + 1) (.pair (precChain 1) .zero)
                (min (out0Val (tpCode (3 * s)) 0 ((6 * s + 6) + 1)) (6 * s + 6)) :=
          Ψv3_comp_eq _ _ _ _
      _ = Ψv3 (6 * s + 7) (tpCode (3 * s)) 0
            + Ψv3 (6 * s + 7) (.pair (precChain 1) .zero) (6 * s + 6) := by
          rw [hmin]
  have htp : Ψv3 (6 * s + 7) (tpCode (3 * s)) 0 ≤ 6 * s + 1 := by
    have hh := Ψv3_tpCode_le (6 * s + 7) (3 * s) 0
    omega
  have hpair : Ψv3 (6 * s + 7) (.pair (precChain 1) .zero) (6 * s + 6)
      = Ψv3 (6 * s + 7) (precChain 1) (6 * s + 6) := by
    have hh := Ψv3_pair_eq (precChain 1) .zero (6 * s + 6) (6 * s + 6)
    rw [Ψv3_zero_leaf_succ] at hh
    simpa using hh
  have hsndle : (6 * s + 6).unpair.2 ≤ s + 3 := by
    have h1 : (6 * s + 6).unpair.2 ≤ Nat.sqrt (6 * s + 6) :=
      Nat.le_sqrt.mpr (snd_sq_le_pair (6 * s + 6))
    have h2 : Nat.sqrt (6 * s + 6) ≤ s + 3 := by
      apply Nat.le_of_not_lt
      intro hlt
      have hle1 : (s + 3 + 1) * (s + 3 + 1)
          ≤ Nat.sqrt (6 * s + 6) * Nat.sqrt (6 * s + 6) :=
        Nat.mul_le_mul hlt hlt
      have hle2 := Nat.sqrt_le (6 * s + 6)
      have hexp : (s + 3 + 1) * (s + 3 + 1) = s * s + 8 * s + 16 := by ring
      rw [hexp] at hle1
      omega
    omega
  have hpre : Ψv3 (6 * s + 7) (precChain 1) (6 * s + 6) ≤ 3 * 2 ^ (s + 3) - 2 := by
    have h1 : Ψv3 (6 * s + 7) (precChain 1) (6 * s + 6)
        = Ψv3 (6 * s + 7) (precChain 1)
            (Nat.pair (6 * s + 6).unpair.1 (6 * s + 6).unpair.2) := by
      rw [Nat.pair_unpair]
    rw [h1]
    refine le_trans (Ψv3_precChain1_le _ _ _) ?_
    exact Nat.sub_le_sub_right
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by norm_num) hsndle)) 2
  calc Ψv3 (6 * s + 7) (satCode s) 0
      = Ψv3 (6 * s + 7) (tpCode (3 * s)) 0
        + Ψv3 (6 * s + 7) (.pair (precChain 1) .zero) (6 * s + 6) := hcomp
    _ ≤ (6 * s + 1) + (3 * 2 ^ (s + 3) - 2) := by
        rw [hpair]
        exact Nat.add_le_add htp hpre
    _ < 3 ^ (2 * s + 1) := aux_arith_sat s hs
    _ ≤ altQ (2 * s + 1) := altQ_ge_pow3 _

theorem Ψv3_satCode_lt : ∀ s, 2 ≤ s →
    Ψv3 (3 * (2 * s + 1) + 4) (satCode s) 0 < altQ (2 * s + 1)
    ∧ clockProd (satCode s, 0) = 3 * (2 * s + 1) + 4 := by
  intro s hs
  have e : 3 * (2 * s + 1) + 4 = 6 * s + 7 := by ring
  rw [e]
  exact ⟨Ψv3_satCode_lt_altQ s hs, clockProd_satCode s⟩

/-- Loop_18 instance recomputed (kernel, loop_24
replaces the loop_23 native_decide): EBT3 = 24, Ψv3 = 4
at comp (precChain 1) (pair succ succ), fuel 4, input 3
(clamp min(24,3)=3; ΨU3m2 there was 9 with clamp
at F=4, loop_18). -/
theorem Ψv3_comp_witness_val :
    EBT3 4 (.comp (precChain 1) (.pair .succ .succ)) 3 = 24
    ∧ Ψv3 4 (.comp (precChain 1) (.pair .succ .succ)) 3 = 4 := by
  refine ⟨EBT3_comp_chain1_pairss_four_three, ?_⟩
  have hpair11 : Nat.pair 1 1 = 3 := by rw [pair_eq_local]; norm_num
  have hout : out0Val (.prec .query .query) (Nat.pair 1 0) 3 = 0 := by
    rw [out0Val_eq_match]
    have h00 : Nat.pair 1 0 = 2 := by rw [pair_eq_local]; norm_num
    have hg : Nat.pair 1 0 ≤ 2 := by rw [h00]
    have hun : (Nat.pair 1 0).unpair = (1, 0) := Nat.unpair_pair 1 0
    simp [OEvalnQ, hun, hg]
  have hpre : Ψv3 4 (precChain 1) (Nat.pair 1 1)
      = EBprec (Ψv3aux (Ψv3 3) 4 (codeSize .query + codeSize .query))
          (Ψv3 3) 4 .query .query 1 1 := by
    have hh := Ψv3_prec_aux .query .query 3 (Nat.pair 1 1)
    rw [Nat.unpair_pair] at hh
    exact hh
  calc Ψv3 4 (.comp (precChain 1) (.pair .succ .succ)) 3
      = Ψv3 4 (.pair .succ .succ) 3
        + Ψv3 4 (precChain 1) (min (out0Val (.pair .succ .succ) 3 4) 3) :=
        Ψv3_comp_eq _ _ _ _
    _ = Ψv3 4 (precChain 1) 3 := by
        rw [Ψv3_pair_eq, Ψv3_succ_leaf_succ, out0Val_pairss_three_four]
        norm_num
    _ = 4 := by
        rw [← hpair11, hpre]
        show Ψv3aux (Ψv3 3) 4 (codeSize .query + codeSize .query) .query 1
            + Ψv3aux (Ψv3 3) 4 (codeSize .query + codeSize .query) .query
              (Nat.pair 1 (Nat.pair 0
                (out0Val (.prec .query .query) (Nat.pair 1 0) (4 - 1))))
            + Ψv3 3 (.prec .query .query) (Nat.pair 1 0)
            + Ψv3aux (Ψv3 3) 4 (codeSize .query + codeSize .query) .query 1
          = 4
        rw [show (4 : Nat) - 1 = 3 by norm_num, hout,
          Ψv3_prec_snd0_succ, Ψv3_query_succ]
        have hU : ∀ y, Ψv3aux (Ψv3 3) 4 (codeSize .query + codeSize .query)
            .query y = 1 := fun y => rfl
        rw [hU 1, hU _]

/-! ## Ψv4: guard-clamped prec cg (loop_collapse_24)

ZOOM decision (structural blocker, not constants): Ψv3's
prec cg round charges cg at unclamped pair inputs that
guard-fail on every actual successful trajectory (loop_23
precSatCode). Ψv4 = Ψv3 (comp clamp, rfind EBT2 sum,
EBprec cf/prev shape) except the prec cg term is guarded:
charged only when the round input
`pair a (pair m (out0Val prec (pair a m) (F-1))) ≤ F-1` —
exactly cg's entry guard at clause fuel F — else 0.
On successful trajectories the guard always holds
(`eval_succ_guard_local`), so the bound is the identity
there; on guard-failing bound-form inputs (tower i0) the
charge drops. Soundness DIRECT vs tmCost
(`eval_empty_le_Ψv4_aux`, mirroring Ψv3's, prec case by
the guard fact), not via EBT3 (loop_18 obstruction).
`Ψv4 ≤ Ψv3` pointwise (kernel, guarded ≤ unguarded
termwise), so loop_23 upper bounds transfer; the
precSatCode bound collapses to ≤18s+3 < altQ (kernel
below). General ∀codes Ψv4 < altQ at K=3d+4 is NOT
proved here: exact remaining terms are the prev-chain
joint (snd,fuel) envelope at cf positions and the rfind
EBT2 visited-input envelope. Minimum stays 7. -/

def EBprecG (U : OCode → Nat → Nat) (prev : OCode → Nat → Nat)
    (F : Nat) (cf cg : OCode) (a : Nat) : Nat → Nat
  | 0 => U cf a
  | m + 1 => U cf a
      + (if Nat.pair a (Nat.pair m
            (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))) ≤ F - 1
        then U cg (Nat.pair a (Nat.pair m
            (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
        else 0)
      + prev (.prec cf cg) (Nat.pair a m)
      + EBprecG U prev F cf cg a m

theorem EBprecG_congr {U1 U2 : OCode → Nat → Nat}
    (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (a : Nat)
    (hf : ∀ y, U1 cf y = U2 cf y) (hg : ∀ y, U1 cg y = U2 cg y) :
    ∀ m, EBprecG U1 prev F cf cg a m = EBprecG U2 prev F cf cg a m := by
  intro m
  induction m with
  | zero => exact hf a
  | succ m ih =>
    show U1 cf a
        + (if Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))) ≤ F - 1
          then U1 cg (Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
          else 0)
        + prev (.prec cf cg) (Nat.pair a m)
        + EBprecG U1 prev F cf cg a m
      = U2 cf a
        + (if Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))) ≤ F - 1
          then U2 cg (Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
          else 0)
        + prev (.prec cf cg) (Nat.pair a m)
        + EBprecG U2 prev F cf cg a m
    rw [hf a, hg _, ih]

theorem EBprecG_le_EBprec {U U' : OCode → Nat → Nat}
    {prev prev' : OCode → Nat → Nat} {F : Nat} {cf cg : OCode} {a : Nat}
    (hU : ∀ c y, U c y ≤ U' c y) (hp : ∀ c y, prev c y ≤ prev' c y) :
    ∀ m, EBprecG U prev F cf cg a m ≤ EBprec U' prev' F cf cg a m := by
  intro m
  induction m with
  | zero =>
    show U cf a ≤ U' cf a
    exact hU cf a
  | succ m ih =>
    show U cf a
        + (if Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))) ≤ F - 1
          then U cg (Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
          else 0)
        + prev (.prec cf cg) (Nat.pair a m)
        + EBprecG U prev F cf cg a m
      ≤ U' cf a
        + U' cg (Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
        + prev' (.prec cf cg) (Nat.pair a m)
        + EBprec U' prev' F cf cg a m
    have h1 := hU cf a
    have h2 : (if Nat.pair a (Nat.pair m
            (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))) ≤ F - 1
          then U cg (Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
          else 0)
        ≤ U' cg (Nat.pair a (Nat.pair m
            (out0Val (.prec cf cg) (Nat.pair a m) (F - 1)))) := by
      split_ifs
      · exact hU cg _
      · exact Nat.zero_le _
    have h3 := hp (.prec cf cg) (Nat.pair a m)
    omega

theorem EBprecG_query_ge {U : OCode → Nat → Nat}
    {prev : OCode → Nat → Nat} {F' a : Nat}
    (hU : ∀ y, U .query y = 1) :
    ∀ m, m + 1 ≤ EBprecG U prev F' .query .query a m := by
  intro m
  induction m with
  | zero =>
    show 0 + 1 ≤ U .query a
    rw [hU a]
  | succ m ih =>
    show m + 1 + 1 ≤ U .query a
        + (if Nat.pair a (Nat.pair m
              (out0Val (.prec .query .query) (Nat.pair a m) (F' - 1))) ≤ F' - 1
          then U .query (Nat.pair a (Nat.pair m
              (out0Val (.prec .query .query) (Nat.pair a m) (F' - 1))))
          else 0)
        + prev (.prec .query .query) (Nat.pair a m)
        + EBprecG U prev F' .query .query a m
    rw [hU a]
    omega

def Ψv4aux (prev : OCode → Nat → Nat) (F : Nat) : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | _, .zero, _ => 0
  | _, .succ, _ => 0
  | _, .left, _ => 0
  | _, .right, _ => 0
  | _, .query, _ => 1
  | d + 1, .pair cf cg, x =>
      Ψv4aux prev F d cf x + Ψv4aux prev F d cg x
  | d + 1, .comp cf cg, x =>
      Ψv4aux prev F d cg x + Ψv4aux prev F d cf (min (out0Val cg x F) (F - 1))
  | d + 1, .prec cf cg, x =>
      EBprecG (Ψv4aux prev F d) prev F cf cg x.unpair.1 x.unpair.2
  | d + 1, .rfind' cf, x => EBSumOfC
      (fun k => EBT2 F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F)

def Ψv4 : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | F + 1, c, x => Ψv4aux (Ψv4 F) (F + 1) (codeSize c) c x

theorem Ψv4aux_irrel (prev : OCode → Nat → Nat) (F : Nat) :
    ∀ (d e : Nat) (c : OCode) (x : Nat),
      codeSize c ≤ d → codeSize c ≤ e →
      Ψv4aux prev F d c x = Ψv4aux prev F e c x := by
  intro d
  induction d with
  | zero =>
    intro e c x hd _
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro e c x hd he
    cases e with
    | zero =>
      have := codeSize_pos c
      omega
    | succ e =>
      cases c with
      | zero => rfl
      | succ => rfl
      | left => rfl
      | right => rfl
      | query => rfl
      | pair cf cg =>
        show Ψv4aux prev F d cf x + Ψv4aux prev F d cg x
          = Ψv4aux prev F e cf x + Ψv4aux prev F e cg x
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf x hcf hcfe, ih e cg x hcg hcge]
      | comp cf cg =>
        show Ψv4aux prev F d cg x
            + Ψv4aux prev F d cf (min (out0Val cg x F) (F - 1))
          = Ψv4aux prev F e cg x
            + Ψv4aux prev F e cf (min (out0Val cg x F) (F - 1))
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cg x hcg hcge, ih e cf _ hcf hcfe]
      | prec cf cg =>
        show EBprecG (Ψv4aux prev F d) prev F cf cg x.unpair.1 x.unpair.2
          = EBprecG (Ψv4aux prev F e) prev F cf cg x.unpair.1 x.unpair.2
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        exact EBprecG_congr prev F cf cg x.unpair.1
          (fun y => ih e cf y hcf hcfe) (fun y => ih e cg y hcg hcge) x.unpair.2
      | rfind' cf => rfl

theorem Ψv4aux_eq (F d : Nat) (c : OCode) (x : Nat) (h : codeSize c ≤ d) :
    Ψv4aux (Ψv4 F) (F + 1) d c x = Ψv4 (F + 1) c x :=
  Ψv4aux_irrel (Ψv4 F) (F + 1) d (codeSize c) c x h (Nat.le_refl _)

theorem Ψv4_pair_eq (cf cg : OCode) (F x : Nat) :
    Ψv4 (F + 1) (.pair cf cg) x = Ψv4 (F + 1) cf x + Ψv4 (F + 1) cg x := by
  have h1 : Ψv4 (F + 1) (.pair cf cg) x
      = Ψv4aux (Ψv4 F) (F + 1) (codeSize cf + codeSize cg + 1) (.pair cf cg) x :=
    (Ψv4aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Ψv4aux (Ψv4 F) (F + 1) (codeSize cf + codeSize cg) cf x
      + Ψv4aux (Ψv4 F) (F + 1) (codeSize cf + codeSize cg) cg x = _
  rw [Ψv4aux_eq F _ _ _ (by omega), Ψv4aux_eq F _ _ _ (by omega)]

theorem Ψv4_comp_eq (cf cg : OCode) (F x : Nat) :
    Ψv4 (F + 1) (.comp cf cg) x
      = Ψv4 (F + 1) cg x + Ψv4 (F + 1) cf (min (out0Val cg x (F + 1)) F) := by
  have h1 : Ψv4 (F + 1) (.comp cf cg) x
      = Ψv4aux (Ψv4 F) (F + 1) (codeSize cf + codeSize cg + 1) (.comp cf cg) x :=
    (Ψv4aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Ψv4aux (Ψv4 F) (F + 1) (codeSize cf + codeSize cg) cg x
      + Ψv4aux (Ψv4 F) (F + 1) (codeSize cf + codeSize cg) cf
          (min (out0Val cg x (F + 1)) ((F + 1) - 1)) = _
  rw [Ψv4aux_eq F _ _ _ (by omega), Ψv4aux_eq F _ _ _ (by omega),
    show (F + 1) - 1 = F by omega]

theorem Ψv4_rfind_eq (cf : OCode) (F x : Nat) :
    Ψv4 (F + 1) (.rfind' cf) x = EBSumOfC
      (fun k => EBT2 (F + 1) cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1)) := by
  have h1 : Ψv4 (F + 1) (.rfind' cf) x
      = Ψv4aux (Ψv4 F) (F + 1) (codeSize cf + 1) (.rfind' cf) x :=
    (Ψv4aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  rfl

theorem Ψv4_prec_aux (cf cg : OCode) (F x : Nat) :
    Ψv4 (F + 1) (.prec cf cg) x
      = EBprecG (Ψv4aux (Ψv4 F) (F + 1) (codeSize cf + codeSize cg))
          (Ψv4 F) (F + 1) cf cg x.unpair.1 x.unpair.2 := by
  have h1 : Ψv4 (F + 1) (.prec cf cg) x
      = Ψv4aux (Ψv4 F) (F + 1) (codeSize cf + codeSize cg + 1) (.prec cf cg) x :=
    (Ψv4aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  rfl

theorem Ψv4_prec_snd0_succ (cf cg : OCode) (F a : Nat) :
    Ψv4 (F + 1) (.prec cf cg) (Nat.pair a 0) = Ψv4 (F + 1) cf a := by
  rw [Ψv4_prec_aux]
  have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
  have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
  rw [hun1, hun2]
  show Ψv4aux (Ψv4 F) (F + 1) (codeSize cf + codeSize cg) cf a = _
  exact Ψv4aux_eq F _ _ _ (by omega)

theorem Ψv4_query_succ : ∀ (F x : Nat), Ψv4 (F + 1) .query x = 1 :=
  fun F x => rfl

theorem Ψv4_zero_leaf_succ : ∀ (F x : Nat), Ψv4 (F + 1) .zero x = 0 :=
  fun F x => rfl

theorem Ψv4_succ_leaf_succ : ∀ (F x : Nat), Ψv4 (F + 1) .succ x = 0 :=
  fun F x => rfl

theorem Ψv4_left_right_zero : ∀ (F x : Nat),
    Ψv4 (F + 1) .left x = 0 ∧ Ψv4 (F + 1) .right x = 0 :=
  fun F x => ⟨rfl, rfl⟩

theorem Ψv4aux_le_Ψv3aux {prev4 prev3 : OCode → Nat → Nat}
    (hp : ∀ c y, prev4 c y ≤ prev3 c y) (F : Nat) :
    ∀ (d : Nat) (c : OCode) (x : Nat),
      Ψv4aux prev4 F d c x ≤ Ψv3aux prev3 F d c x := by
  intro d
  induction d with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ d ih =>
    intro c x
    cases c with
    | zero => exact le_refl _
    | succ => exact le_refl _
    | left => exact le_refl _
    | right => exact le_refl _
    | query => exact le_refl _
    | pair cf cg =>
      exact Nat.add_le_add (ih cf x) (ih cg x)
    | comp cf cg =>
      exact Nat.add_le_add (ih cg x) (ih cf _)
    | prec cf cg =>
      exact EBprecG_le_EBprec (fun c y => ih c y) hp _
    | rfind' cf => exact le_refl _

theorem Ψv4_le_Ψv3 : ∀ (F : Nat) (c : OCode) (x : Nat),
    Ψv4 F c x ≤ Ψv3 F c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c x
    exact Ψv4aux_le_Ψv3aux (fun c y => ihF c y) (F + 1) _ c x

theorem Ψv4_straight_le : ∀ (F : Nat) (c : OCode) (x : Nat),
    straightB c = true → Ψv4 F c x ≤ codeSize c := by
  intro F
  induction F with
  | zero =>
    intro c x _
    exact Nat.zero_le _
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x _
      rw [Ψv4_zero_leaf_succ]
      exact Nat.zero_le _
    | succ =>
      intro x _
      rw [Ψv4_succ_leaf_succ]
      exact Nat.zero_le _
    | left =>
      intro x _
      rw [(Ψv4_left_right_zero F x).1]
      exact Nat.zero_le _
    | right =>
      intro x _
      rw [(Ψv4_left_right_zero F x).2]
      exact Nat.zero_le _
    | query =>
      intro x _
      exact le_of_eq (Ψv4_query_succ F x)
    | pair cf cg ihf ihg =>
      intro x hst
      simp only [straightB, Bool.and_eq_true] at hst
      rw [Ψv4_pair_eq]
      have h1 := ihf x hst.1
      have h2 := ihg x hst.2
      simp only [codeSize]
      omega
    | comp cf cg ihf ihg =>
      intro x hst
      simp only [straightB, Bool.and_eq_true] at hst
      rw [Ψv4_comp_eq]
      have h1 := ihg x hst.2
      have h2 := ihf (min (out0Val cg x (F + 1)) F) hst.1
      simp only [codeSize]
      omega
    | prec cf cg _ _ =>
      intro x hst
      simp [straightB] at hst
    | rfind' cf _ =>
      intro x hst
      simp [straightB] at hst

theorem prod_straight_Ψv4 {c : OCode} {x d : Nat}
    (hst : straightB c = true) (hrep : codeSize c * (x + 1) = 3 * d + 4)
    (hd : 1 ≤ d) :
    Ψv4 (codeSize c * (x + 1)) c x ≤ altQ d := by
  have h1 : Ψv4 (codeSize c * (x + 1)) c x ≤ codeSize c :=
    Ψv4_straight_le _ c x hst
  have hsz : codeSize c ≤ codeSize c * (x + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 := three_d_add_four_le_altQ d hd
  omega

theorem Ψv4_rfindNest_le : ∀ (F k x : Nat), Ψv4 F (rfindNest k) x ≤ 1 := by
  intro F k x
  cases F with
  | zero => exact Nat.zero_le _
  | succ F =>
    cases k with
    | zero =>
      show Ψv4 (F + 1) .query x ≤ 1
      exact le_of_eq (Ψv4_query_succ F x)
    | succ k =>
      show Ψv4 (F + 1) (.rfind' (rfindNest k)) x ≤ 1
      rw [Ψv4_rfind_eq, stopIdx_rfindNest_zero]
      show EBT2 (F + 1) (rfindNest k) (Nat.pair x.unpair.1 (x.unpair.2 + 0)) ≤ 1
      exact EBT2_rfindNest_le (F + 1) k _

theorem Ψv4_precChain_zero_le : ∀ (d F : Nat), Ψv4 F (precChain d) 0 ≤ 1 := by
  intro d
  induction d with
  | zero =>
    intro F
    cases F with
    | zero => exact Nat.zero_le _
    | succ F =>
      show Ψv4 (F + 1) .query 0 ≤ 1
      exact le_of_eq (Ψv4_query_succ F 0)
  | succ d ih =>
    intro F
    cases F with
    | zero => exact Nat.zero_le _
    | succ F =>
      have hpair00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
      have hun1 : (0 : Nat).unpair.1 = 0 := (unpair_of_pair 0 0 0 hpair00).1
      have hun2 : (0 : Nat).unpair.2 = 0 := (unpair_of_pair 0 0 0 hpair00).2
      show Ψv4 (F + 1) (.prec (precChain d) .query) 0 ≤ 1
      rw [Ψv4_prec_aux, hun1, hun2]
      show Ψv4aux (Ψv4 F) (F + 1) (codeSize (precChain d) + codeSize .query)
          (precChain d) 0 ≤ 1
      rw [Ψv4aux_eq F _ _ _ (by omega)]
      exact ih (F + 1)

theorem Ψv4_precChain1_ge : ∀ (F a m : Nat),
    m + 1 ≤ Ψv4 (F + 1) (precChain 1) (Nat.pair a m) := by
  intro F a m
  have h1 : Ψv4 (F + 1) (precChain 1) (Nat.pair a m)
      = EBprecG (Ψv4aux (Ψv4 F) (F + 1) (codeSize .query + codeSize .query))
          (Ψv4 F) (F + 1) .query .query a m := by
    have hh := Ψv4_prec_aux .query .query F (Nat.pair a m)
    rw [Nat.unpair_pair] at hh
    exact hh
  rw [h1]
  exact EBprecG_query_ge (fun y => rfl) m

theorem Ψv4_precChain1_le : ∀ (F a m : Nat),
    Ψv4 F (precChain 1) (Nat.pair a m) ≤ 3 * 2 ^ m - 2 :=
  fun F a m => le_trans (Ψv4_le_Ψv3 F _ _) (Ψv3_precChain1_le F a m)

theorem Ψv4_precChain_nest_lt_altQ : ∀ (F d : Nat), 2 ≤ d →
    Ψv4 F (precChain d) (nestInput d)
      < altQ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) :=
  fun F d hd => lt_of_le_of_lt (Ψv4_le_Ψv3 F _ _)
    (Ψv3_precChain_nest_lt_altQ F d hd)

theorem Ψv4_satCode_lt_altQ : ∀ s, 2 ≤ s →
    Ψv4 (6 * s + 7) (satCode s) 0 < altQ (2 * s + 1) :=
  fun s hs => lt_of_le_of_lt (Ψv4_le_Ψv3 _ _ _) (Ψv3_satCode_lt_altQ s hs)

/-- Direct trajectory soundness for Ψv4 (kernel):
successful empty evaluation cost ≤ Ψv4, by fuel
induction mirroring `eval_empty_le_Ψv3_aux`; prec cg
guard is the identity on successful cg rounds
(`eval_succ_guard_local` on the cg success). -/
theorem eval_empty_le_Ψv4_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ Ψv4 G c x := by
  intro F
  induction F with
  | zero =>
    intro G hG c x y q h
    have hG0 : G = 0 := by omega
    subst hG0
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro G hG c
    by_cases hGF : G ≤ F
    · exact ihF G hGF c
    · have hGeq : G = F + 1 := by omega
      subst hGeq
      induction c with
      | zero =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [Ψv4_zero_leaf_succ]
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [Ψv4_succ_leaf_succ]
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [(Ψv4_left_right_zero F x).1]
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [(Ψv4_left_right_zero F x).2]
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [Ψv4_query_succ]
      | pair cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
            | none => simp [OEvalnQ, hx, hf, hg] at h
            | some pg =>
              obtain ⟨yf, qf⟩ := pf
              obtain ⟨yg, qg⟩ := pg
              simp [OEvalnQ, hx, hf, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [Ψv4_pair_eq]
              exact Nat.add_le_add (ihf x yf qf hf) (ihg x yg qg hg)
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hg] at h
          | some pg =>
            obtain ⟨yg, qg⟩ := pg
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
            | none => simp [OEvalnQ, hx, hg, hf] at h
            | some pf =>
              obtain ⟨yf, qf⟩ := pf
              simp [OEvalnQ, hx, hg, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [Ψv4_comp_eq]
              have hyg : yg = out0Val cg x (F + 1) :=
                out0Val_spec cg x (F + 1) yg qg hg
              have hygF : yg ≤ F := eval_succ_guard_local hf
              rw [← hyg, Nat.min_eq_left hygF]
              exact Nat.add_le_add (ihg x yg qg hg) (ihf yg yf qf hf)
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        by_cases hx : Nat.pair a m ≤ F
        · cases m with
          | zero =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              simp [OEvalnQ, hx, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqb : qb ≤ Ψv4aux (Ψv4 F) (F + 1)
                    (codeSize cf + codeSize cg) cf a := by
                rw [Ψv4aux_eq F _ _ _ (by omega)]
                exact ihf a yf qb hf
              have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
              rw [Ψv4_prec_aux, hun1, hun2]
              exact hqb
          | succ m =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg)
                  (Nat.pair a m) with
              | none => simp [OEvalnQ, hx, hf, hrec] at h
              | some pr =>
                obtain ⟨i, qi⟩ := pr
                cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                    (Nat.pair a (Nat.pair m i)) with
                | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
                | some pg =>
                  obtain ⟨z, qz⟩ := pg
                  simp [OEvalnQ, hx, hf, hrec, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hqb : qb ≤ Ψv4aux (Ψv4 F) (F + 1)
                        (codeSize cf + codeSize cg) cf a := by
                    rw [Ψv4aux_eq F _ _ _ (by omega)]
                    exact ihf a yf qb hf
                  have hqi : qi ≤ Ψv4 F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hqz : qz ≤ Ψv4aux (Ψv4 F) (F + 1)
                        (codeSize cf + codeSize cg) cg
                        (Nat.pair a (Nat.pair m i)) := by
                    rw [Ψv4aux_eq F _ _ _ (by omega)]
                    exact ihg _ z qz hg
                  have hseq : out0Val (.prec cf cg) (Nat.pair a m) F = i :=
                    (out0Val_spec (.prec cf cg) (Nat.pair a m) F i qi hrec).symm
                  have hgF : Nat.pair a (Nat.pair m i) ≤ F :=
                    eval_succ_guard_local hg
                  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
                    rw [Nat.unpair_pair]
                  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
                    rw [Nat.unpair_pair]
                  rw [Ψv4_prec_aux, hun1, hun2]
                  show Ψv4aux (Ψv4 F) (F + 1) (codeSize cf + codeSize cg) cf a
                      + (if Nat.pair a (Nat.pair m
                            (out0Val (.prec cf cg) (Nat.pair a m) ((F + 1) - 1)))
                            ≤ (F + 1) - 1
                        then Ψv4aux (Ψv4 F) (F + 1)
                            (codeSize cf + codeSize cg) cg
                            (Nat.pair a (Nat.pair m
                              (out0Val (.prec cf cg) (Nat.pair a m) ((F + 1) - 1))))
                        else 0)
                      + Ψv4 F (.prec cf cg) (Nat.pair a m)
                      + EBprecG (Ψv4aux (Ψv4 F) (F + 1)
                          (codeSize cf + codeSize cg))
                          (Ψv4 F) (F + 1) cf cg a m
                    ≥ qb + qi + qz
                  have hF1 : (F + 1) - 1 = F := by omega
                  rw [hF1, hseq, if_pos hgF]
                  omega
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        have aux : ∀ (G : Nat), G ≤ F + 1 → ∀ (a m res qr : Nat),
            OEvalnQ (fun _ => false) G (.rfind' cf) (Nat.pair a m)
              = some (res, qr) →
            m ≤ res
              ∧ qr ≤ EBSumOfC (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                  (res - m) := by
          intro G
          induction G with
          | zero =>
            intro _ a m res qr h
            simp [OEvalnQ] at h
          | succ G ihG =>
            intro hG a m res qr h
            have hcfb : ∀ (z yv qv : Nat),
                OEvalnQ (fun _ => false) (G + 1) cf z = some (yv, qv) →
                qv ≤ EBT2 (F + 1) cf z := by
              intro z yv qv hz
              exact le_trans (eval_empty_le_EBT2 (G + 1) cf z yv qv hz)
                (EBT2_mono_le (by omega) cf z)
            by_cases hx2 : Nat.pair a m ≤ G
            · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
              | none => simp [OEvalnQ, hx2, hf] at h
              | some pf =>
                obtain ⟨yv, qx⟩ := pf
                have hqx := hcfb _ _ _ hf
                by_cases hy : yv = 0
                · simp [OEvalnQ, hx2, hf, hy] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨le_rfl, ?_⟩
                  have h0 : EBT2 (F + 1) cf (Nat.pair a (m + 0))
                      ≤ EBSumOfC (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                          (m - m) :=
                    le_EBSumOfC (g := fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                      (Nat.zero_le _)
                  rw [Nat.add_zero] at h0
                  exact le_trans hqx h0
                · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
                      (Nat.pair a (m + 1)) with
                  | none => simp [OEvalnQ, hx2, hf, hy, hrec] at h
                  | some pr =>
                    obtain ⟨res2, qr2⟩ := pr
                    simp [OEvalnQ, hx2, hf, hy, hrec] at h
                    obtain ⟨h1, h2⟩ := h
                    subst h1
                    rw [← h2]
                    obtain ⟨hmle, hqr⟩ :=
                      ihG (by omega) a (m + 1) res2 qr2 hrec
                    refine ⟨by omega, ?_⟩
                    have hsplit : EBSumOfC
                          (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                          (res2 - m)
                        = EBT2 (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) := by
                      have hB : res2 - m = (res2 - (m + 1)) + 1 := by omega
                      have hs := EBSumOfC_succ_split
                        (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                        (res2 - (m + 1))
                      rw [hB, hs]
                      show EBT2 (F + 1) cf (Nat.pair a (m + 0))
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + (k + 1)))) (res2 - (m + 1))
                        = EBT2 (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1))
                      have hcong : EBSumOfC
                            (fun k => EBT2 (F + 1) cf (Nat.pair a (m + (k + 1))))
                            (res2 - (m + 1))
                          = EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        EBSumOfC_congr (fun k _ => by
                          have hidx : m + (k + 1) = m + 1 + k := by ring
                          rw [hidx])
                      rw [hcong, show m + 0 = m from Nat.add_zero m]
                    calc qx + qr2
                        ≤ EBT2 (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => EBT2 (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        Nat.add_le_add hqx hqr
                      _ = EBSumOfC (fun k => EBT2 (F + 1) cf (Nat.pair a (m + k)))
                          (res2 - m) := hsplit.symm
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
        have hstop : stopIdx cf (Nat.pair a m) (F + 1) = y - m := by
          have hh := stopIdx_of_eval cf (Nat.pair a m) y q (F + 1) h
          rwa [hun2] at hh
        rw [Ψv4_rfind_eq, hun1, hun2, hstop]
        exact hqr

theorem eval_empty_le_Ψv4 (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ Ψv4 F c x :=
  eval_empty_le_Ψv4_aux F F le_rfl c x y q h

/-- Guard-clamped prec soundness (kernel): tmCost ≤ Ψv4
on all inputs; failure case 0 by tmCost definition. -/
theorem tmCost_le_Ψv4 : ∀ (c : OCode) (F x : Nat),
    (tmCost (fun _ => false) F c x).2 ≤ Ψv4 F c x := by
  intro c F x
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he]
  | some p =>
    obtain ⟨y, q⟩ := p
    have hle := eval_empty_le_Ψv4 F c x y q he
    simp [tmCost, he]
    exact hle

theorem aux18_lt_pow3 : ∀ t, 18 * t + 3 < 3 ^ (4 * t + 2) := by
  intro t
  induction t with
  | zero => norm_num
  | succ t ih =>
    have e : (3 : Nat) ^ (4 * (t + 1) + 2) = 81 * 3 ^ (4 * t + 2) := by
      rw [show 4 * (t + 1) + 2 = (4 * t + 2) + 4 by ring, pow_add]
      norm_num
      ring
    rw [e]
    omega

/-- Ψv4 precSatCode collapse (kernel): the guarded cg
term drops (tower pair input > guard), leaving three
tpCode straight charges ≤ 6s+1 each; total ≤ 18s+3
< altQ (4s+2). The loop_23 Ψv3 crossing is closed. -/
theorem Ψv4_precSatCode_lt_altQ : ∀ s, 2 ≤ s →
    Ψv4 (12 * s + 10) (precSatCode s) (Nat.pair 0 1) < altQ (4 * s + 2) := by
  intro s hs
  have hout : out0Val (.prec (tpCode (3 * s)) (precChain 1)) (Nat.pair 0 0)
      ((12 * s + 10) - 1) = tpVal (3 * s) := by
    rw [show (12 * s + 10) - 1 = 12 * s + 9 by omega, out0Val_eq_match,
      precSatCode_eval_pair00 s]
  have hgt : ¬ Nat.pair 0 (Nat.pair 0 (tpVal (3 * s))) ≤ 12 * s + 9 := by
    have h1 : tpVal (3 * s)
        ≤ Nat.pair 0 (Nat.pair 0 (tpVal (3 * s))) :=
      le_trans (le_pair_right 0 _) (le_pair_right 0 _)
    have h2 : (2 : Nat) ^ (2 ^ (3 * s - 1)) ≤ tpVal (3 * s) := by
      have hh := tpVal_ge_pow (3 * s - 1)
      rw [show 3 * s - 1 + 1 = 3 * s by omega] at hh
      exact hh
    have h3 : (2 : Nat) ^ (3 * s) ≤ 2 ^ (2 ^ (3 * s - 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by
        have hh := aux_pow_le_exp19 (s - 2)
        rw [show 3 * (s - 2) + 5 = 3 * s - 1 by omega] at hh
        omega)
    have h4 := aux_pow12_exp (s - 2)
    rw [show 3 * (s - 2) + 6 = 3 * s by omega] at h4
    omega
  have hprec : Ψv4 (12 * s + 10) (precSatCode s) (Nat.pair 0 1)
      = EBprecG (Ψv4aux (Ψv4 (12 * s + 9)) (12 * s + 10)
          (codeSize (tpCode (3 * s)) + codeSize (precChain 1)))
          (Ψv4 (12 * s + 9)) (12 * s + 10) (tpCode (3 * s)) (precChain 1) 0 1 := by
    have hh := Ψv4_prec_aux (tpCode (3 * s)) (precChain 1) (12 * s + 9)
      (Nat.pair 0 1)
    rw [Nat.unpair_pair, show (12 * s + 9) + 1 = 12 * s + 10 by ring] at hh
    exact hh
  have htp : ∀ F : Nat, Ψv4 F (tpCode (3 * s)) 0 ≤ 6 * s + 1 := by
    intro F
    have hh := Ψv4_straight_le F (tpCode (3 * s)) 0 (straightB_tpCode (3 * s))
    rw [codeSize_tpCode] at hh
    omega
  have hle : Ψv4 (12 * s + 10) (precSatCode s) (Nat.pair 0 1) ≤ 18 * s + 3 := by
    rw [hprec]
    show Ψv4aux (Ψv4 (12 * s + 9)) (12 * s + 10)
          (codeSize (tpCode (3 * s)) + codeSize (precChain 1))
          (tpCode (3 * s)) 0
        + (if Nat.pair 0 (Nat.pair 0
              (out0Val (.prec (tpCode (3 * s)) (precChain 1)) (Nat.pair 0 0)
                ((12 * s + 10) - 1))) ≤ (12 * s + 10) - 1
          then Ψv4aux (Ψv4 (12 * s + 9)) (12 * s + 10)
              (codeSize (tpCode (3 * s)) + codeSize (precChain 1))
              (precChain 1)
              (Nat.pair 0 (Nat.pair 0
                (out0Val (.prec (tpCode (3 * s)) (precChain 1)) (Nat.pair 0 0)
                  ((12 * s + 10) - 1))))
          else 0)
        + Ψv4 (12 * s + 9) (.prec (tpCode (3 * s)) (precChain 1)) (Nat.pair 0 0)
        + Ψv4aux (Ψv4 (12 * s + 9)) (12 * s + 10)
          (codeSize (tpCode (3 * s)) + codeSize (precChain 1))
          (tpCode (3 * s)) 0
      ≤ 18 * s + 3
    rw [hout, show (12 * s + 10) - 1 = 12 * s + 9 by omega, if_neg hgt]
    have hU := Ψv4aux_eq (12 * s + 9)
      (codeSize (tpCode (3 * s)) + codeSize (precChain 1)) (tpCode (3 * s)) 0
      (by omega)
    rw [show (12 * s + 9) + 1 = 12 * s + 10 by ring] at hU
    rw [hU]
    have hprev : Ψv4 (12 * s + 9) (.prec (tpCode (3 * s)) (precChain 1))
        (Nat.pair 0 0) = Ψv4 (12 * s + 9) (tpCode (3 * s)) 0 :=
      Ψv4_prec_snd0_succ _ _ _ _
    rw [hprev]
    have h1 := htp (12 * s + 10)
    have h2 := htp (12 * s + 9)
    omega
  exact lt_of_le_of_lt hle
    (lt_of_lt_of_le (aux18_lt_pow3 s) (altQ_ge_pow3 _))

theorem Ψv4_precSatCode_lt : ∀ s, 2 ≤ s →
    Ψv4 (3 * (4 * s + 2) + 4) (precSatCode s) (Nat.pair 0 1)
    < altQ (4 * s + 2)
    ∧ clockProd (precSatCode s, Nat.pair 0 1) = 3 * (4 * s + 2) + 4 := by
  intro s hs
  have e : 3 * (4 * s + 2) + 4 = 12 * s + 10 := by ring
  rw [e]
  exact ⟨Ψv4_precSatCode_lt_altQ s hs, clockProd_precSatCode s⟩

/-! ## Ψv4 prev-chain joint envelope + rfind visited
envelope (loop_collapse_25)

ZOOM (structural, successful-trajectory stratum):
`EBprecG_le_sum` (kernel): EBprecG at snd m is at most
`(m+1)*(Bf+Bg)` cf/cg level charges plus the prev sum
`Σ_{j<m} prev (pair a j)` — the exact prev-chain
decomposition (guarded cg ≤ Bg termwise). `EnvPrec Bf Bg F m`
is the joint (fuel, snd) envelope: fuel F+1, snd m+1
costs `(m+2)*(Bf+Bg) + Σ_{j≤m} EnvPrec .. F j` (prev at
fuel F with smaller snd). `Ψv4_prec_le_EnvPrec` (kernel):
uniform cf/cg budgets ∀F y bound every prec node by
EnvPrec, by fuel induction (prev IH at fuel F, snd j).
Closed form (kernel): `EnvPrec_le_pow`
`EnvPrec Bf Bg F m ≤ 2^(2m+3)*(Bf+Bg)` — exponential in
snd only, via the geometric prev sum
`EBSumOfC_pow4_add_le`. Straight cf/cg corollary
(kernel): `Ψv4_prec_straight_le_pow`.
Rfind visited envelope (kernel): `Ψv4_rfind_le` —
Ψv4 rfind' ≤ `(√F+1)*B` given EBT2 cf ≤ B at visited
inputs `pair a (snd+k)`, k ≤ √F (banked
`stopIdx_le_sqrt_rfind` + `EBSumOfC_le`); visited pair
inputs satisfy `pair a j ≤ (a+j+1)^2` and components
`a, j ≤ √B` when `pair a j ≤ B` (kernel lemmas below).
NOT proved: recursion of budgets Bf/Bg for nested
prec cf/cg from EnvPrec itself at clock scale, and
EBT2 visited budgets B at clock scale. Minimum stays 7. -/

theorem EBprecG_le_sum {U : OCode → Nat → Nat}
    {prev : OCode → Nat → Nat} {F' : Nat} {cf cg : OCode} {a Bf Bg : Nat}
    (hf : ∀ y, U cf y ≤ Bf) (hg : ∀ y, U cg y ≤ Bg) :
    ∀ m, EBprecG U prev F' cf cg a m
      ≤ (m + 1) * (Bf + Bg)
        + EBSumOfC (fun j => prev (.prec cf cg) (Nat.pair a j)) (m - 1) := by
  intro m
  induction m with
  | zero =>
    show U cf a ≤ (0 + 1) * (Bf + Bg)
      + EBSumOfC (fun j => prev (.prec cf cg) (Nat.pair a j)) 0
    have h1 := hf a
    omega
  | succ m ih =>
    cases m with
    | zero =>
      show U cf a
          + (if Nat.pair a (Nat.pair 0
                (out0Val (.prec cf cg) (Nat.pair a 0) (F' - 1))) ≤ F' - 1
            then U cg (Nat.pair a (Nat.pair 0
                (out0Val (.prec cf cg) (Nat.pair a 0) (F' - 1))))
            else 0)
          + prev (.prec cf cg) (Nat.pair a 0)
          + U cf a
        ≤ (0 + 1 + 1) * (Bf + Bg)
          + EBSumOfC (fun j => prev (.prec cf cg) (Nat.pair a j)) 0
      have h1 := hf a
      have h2 : (if Nat.pair a (Nat.pair 0
              (out0Val (.prec cf cg) (Nat.pair a 0) (F' - 1))) ≤ F' - 1
            then U cg (Nat.pair a (Nat.pair 0
                (out0Val (.prec cf cg) (Nat.pair a 0) (F' - 1))))
            else 0) ≤ Bg := by
        split_ifs
        · exact hg _
        · exact Nat.zero_le _
      show U cf a
          + (if Nat.pair a (Nat.pair 0
                (out0Val (.prec cf cg) (Nat.pair a 0) (F' - 1))) ≤ F' - 1
            then U cg (Nat.pair a (Nat.pair 0
                (out0Val (.prec cf cg) (Nat.pair a 0) (F' - 1))))
            else 0)
          + prev (.prec cf cg) (Nat.pair a 0)
          + U cf a
        ≤ (0 + 1 + 1) * (Bf + Bg) + prev (.prec cf cg) (Nat.pair a 0)
      omega
    | succ m =>
      show U cf a
          + (if Nat.pair a (Nat.pair (m + 1)
                (out0Val (.prec cf cg) (Nat.pair a (m + 1)) (F' - 1))) ≤ F' - 1
            then U cg (Nat.pair a (Nat.pair (m + 1)
                (out0Val (.prec cf cg) (Nat.pair a (m + 1)) (F' - 1))))
            else 0)
          + prev (.prec cf cg) (Nat.pair a (m + 1))
          + EBprecG U prev F' cf cg a (m + 1)
        ≤ (m + 1 + 1 + 1) * (Bf + Bg)
          + EBSumOfC (fun j => prev (.prec cf cg) (Nat.pair a j))
              (m + 1 + 1 - 1)
      have h1 := hf a
      have h2 : (if Nat.pair a (Nat.pair (m + 1)
              (out0Val (.prec cf cg) (Nat.pair a (m + 1)) (F' - 1))) ≤ F' - 1
            then U cg (Nat.pair a (Nat.pair (m + 1)
                (out0Val (.prec cf cg) (Nat.pair a (m + 1)) (F' - 1))))
            else 0) ≤ Bg := by
        split_ifs
        · exact hg _
        · exact Nat.zero_le _
      rw [show m + 1 + 1 - 1 = m + 1 by omega]
      rw [show m + 1 - 1 = m by omega] at ih
      have hsplit : EBSumOfC
            (fun j => prev (.prec cf cg) (Nat.pair a j)) (m + 1)
          = EBSumOfC (fun j => prev (.prec cf cg) (Nat.pair a j)) m
            + prev (.prec cf cg) (Nat.pair a (m + 1)) := rfl
      rw [hsplit]
      have hcoef : (m + 1 + 1 + 1) * (Bf + Bg)
          = (m + 1 + 1) * (Bf + Bg) + (Bf + Bg) := by ring
      rw [hcoef]
      omega

/-- Joint (fuel, snd) prec envelope: prev term at
fuel F with snd j < m (fuel and snd both decrease
along the prev chain). -/
def EnvPrec (Bf Bg : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => Bf
  | F + 1, m + 1 => (m + 2) * (Bf + Bg)
      + EBSumOfC (fun j => EnvPrec Bf Bg F j) m

theorem EBSumOfC_pow4_add_le : ∀ (m U : Nat),
    EBSumOfC (fun j => 2 ^ (2 * j + 3) * U) m + (m + 2) * U
      ≤ 2 ^ (2 * m + 5) * U := by
  intro m U
  induction m with
  | zero =>
    show 2 ^ (2 * 0 + 3) * U + (0 + 2) * U ≤ 2 ^ (2 * 0 + 5) * U
    show (8 : Nat) * U + 2 * U ≤ 32 * U
    omega
  | succ m ih =>
    have hsplit : EBSumOfC (fun j => 2 ^ (2 * j + 3) * U) (m + 1)
        = EBSumOfC (fun j => 2 ^ (2 * j + 3) * U) m
          + 2 ^ (2 * m + 5) * U := rfl
    have hmU : (m + 2) * U ≤ 2 ^ (2 * m + 5) * U :=
      Nat.mul_le_mul_right U
        (le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hU2 : U ≤ (m + 2) * U :=
      Nat.le_mul_of_pos_left U (by omega)
    have e5 : (2 : Nat) ^ (2 * (m + 1) + 5) = 4 * 2 ^ (2 * m + 5) := by
      rw [show 2 * (m + 1) + 5 = (2 * m + 5) + 2 by ring, pow_add]
      norm_num
      ring
    have h3 : (m + 1 + 2) * U = (m + 2) * U + U := by ring
    rw [hsplit, e5, h3]
    have h4 : (4 * 2 ^ (2 * m + 5)) * U = 4 * (2 ^ (2 * m + 5) * U) := by ring
    rw [h4]
    omega

theorem EnvPrec_le_pow : ∀ (Bf Bg F m : Nat),
    EnvPrec Bf Bg F m ≤ 2 ^ (2 * m + 3) * (Bf + Bg) := by
  intro Bf Bg F
  induction F with
  | zero =>
    intro m
    exact Nat.zero_le _
  | succ F ihF =>
    intro m
    cases m with
    | zero =>
      show Bf ≤ 8 * (Bf + Bg)
      omega
    | succ m =>
      have hsum : EBSumOfC (fun j => EnvPrec Bf Bg F j) m
          ≤ EBSumOfC (fun j => 2 ^ (2 * j + 3) * (Bf + Bg)) m :=
        EBSumOfC_mono_f (fun j => ihF j) m
      have hpow := EBSumOfC_pow4_add_le m (Bf + Bg)
      show (m + 2) * (Bf + Bg)
          + EBSumOfC (fun j => EnvPrec Bf Bg F j) m
        ≤ 2 ^ (2 * m + 5) * (Bf + Bg)
      omega

theorem Ψv4_prec_le_EnvPrec {cf cg : OCode} {Bf Bg : Nat}
    (hf : ∀ F y, Ψv4 F cf y ≤ Bf) (hg : ∀ F y, Ψv4 F cg y ≤ Bg) :
    ∀ (F a m : Nat), Ψv4 F (.prec cf cg) (Nat.pair a m)
      ≤ EnvPrec Bf Bg F m := by
  intro F
  induction F with
  | zero =>
    intro a m
    exact Nat.zero_le _
  | succ F ihF =>
    intro a m
    cases m with
    | zero =>
      rw [Ψv4_prec_snd0_succ]
      show Ψv4 (F + 1) cf a ≤ Bf
      exact hf (F + 1) a
    | succ m =>
      have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
        rw [Nat.unpair_pair]
      have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
        rw [Nat.unpair_pair]
      rw [Ψv4_prec_aux, hun1, hun2]
      have hf' : ∀ y, Ψv4aux (Ψv4 F) (F + 1)
          (codeSize cf + codeSize cg) cf y ≤ Bf := by
        intro y
        rw [Ψv4aux_eq F _ _ _ (by omega)]
        exact hf (F + 1) y
      have hg' : ∀ y, Ψv4aux (Ψv4 F) (F + 1)
          (codeSize cf + codeSize cg) cg y ≤ Bg := by
        intro y
        rw [Ψv4aux_eq F _ _ _ (by omega)]
        exact hg (F + 1) y
      refine le_trans (EBprecG_le_sum hf' hg' (m + 1)) ?_
      show (m + 2) * (Bf + Bg)
          + EBSumOfC (fun j => Ψv4 F (.prec cf cg) (Nat.pair a j)) m
        ≤ (m + 2) * (Bf + Bg)
          + EBSumOfC (fun j => EnvPrec Bf Bg F j) m
      exact Nat.add_le_add_left (EBSumOfC_mono_f (fun j => ihF a j) m) _

theorem Ψv4_prec_straight_le_pow {cf cg : OCode}
    (hcf : straightB cf = true) (hcg : straightB cg = true)
    (F a m : Nat) :
    Ψv4 F (.prec cf cg) (Nat.pair a m)
      ≤ 2 ^ (2 * m + 3) * (codeSize cf + codeSize cg) :=
  le_trans
    (Ψv4_prec_le_EnvPrec (fun F y => Ψv4_straight_le F cf y hcf)
      (fun F y => Ψv4_straight_le F cg y hcg) F a m)
    (EnvPrec_le_pow _ _ F m)

theorem Ψv4_tpCode_le : ∀ (F t x : Nat), Ψv4 F (tpCode t) x ≤ 2 * t + 1 := by
  intro F t x
  have hh := Ψv4_straight_le F (tpCode t) x (straightB_tpCode t)
  rwa [codeSize_tpCode] at hh

theorem fst_le_sqrt_of_pair_le {a m B : Nat} (h : Nat.pair a m ≤ B) :
    a ≤ Nat.sqrt B :=
  Nat.le_sqrt.mpr (le_trans (sq_le_pair_left a m) h)

theorem snd_le_sqrt_of_pair_le {a m B : Nat} (h : Nat.pair a m ≤ B) :
    m ≤ Nat.sqrt B :=
  Nat.le_sqrt.mpr (le_trans (sq_le_pair_right a m) h)

theorem pair_le_sq_add (a j : Nat) : Nat.pair a j ≤ (a + j + 1) ^ 2 := by
  rw [pair_eq_local, pow_two]
  split_ifs with h
  · have hexp : (a + j + 1) * (a + j + 1)
        = j * j + (a * a + 2 * a * j + 2 * a + 2 * j + 1) := by ring
    rw [hexp]
    omega
  · have hexp : (a + j + 1) * (a + j + 1)
        = a * a + (j * j + 2 * a * j + 2 * a + 2 * j + 1) := by ring
    rw [hexp]
    omega

/-- Rfind visited envelope (kernel): Ψv4 rfind' cost
≤ `(√F+1)*B` whenever EBT2 cf ≤ B at all visited
inputs `pair a (snd+k)`, k ≤ √F (stopIdx bound). -/
theorem Ψv4_rfind_le (cf : OCode) (F x B : Nat)
    (hB : ∀ k, k ≤ Nat.sqrt F →
      EBT2 F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)) ≤ B) :
    Ψv4 F (.rfind' cf) x ≤ (Nat.sqrt F + 1) * B := by
  cases F with
  | zero => exact Nat.zero_le _
  | succ F =>
    rw [Ψv4_rfind_eq]
    refine le_trans (EBSumOfC_le (M := B) ?_) ?_
    · intro z hz
      exact hB z (le_trans hz (stopIdx_le_sqrt_rfind cf x (F + 1)))
    · exact Nat.mul_le_mul_right B
        (by have hh := stopIdx_le_sqrt_rfind cf x (F + 1); omega)

/-! ## Nested budget recursion + EBT2 visited budget
(loop_collapse_26)

ZOOM: budgets are now computed recursively along cf
chains at visited inputs. `EBprecG_le_sum_at` needs
only the cf budget at the single visited input
`a = fst x` and cg budgets at guarded inputs
(≤ F-1) — no uniform ∀y assumption.
`Env4aux/Env4` is the full Ψv4 envelope recursing on
codeSize budget d (aux) and fuel (prev): pair same
(B,m); comp cf at (F-1, √(F-1)) (clamp); prec cf at
(√B, √√B) (fst/snd descent: a ≤ √B, snd a ≤ √√B),
cg at (F-1, √(F-1)) (guard), prev sum over snd levels
j<m at fuel F-1 via prevE; rfind via `(√F+1) *
EnvE2 F cf Bv (m+√F)`, Bv = (√B+m+√F+1)^2 visited
pair bound. `Ψv4_le_Env4` (kernel, fuel+code
induction) eliminates loop_25's uniform-budget
assumption for pair/comp/prec/rfind clauses.
`EnvE2aux/EnvE2` is the joint (fuel,snd) EBT2
envelope mirroring EBT2Step exactly (ΨU2 terms kept
exact: comp `ΨU2 cf (F+1)`, prec `snd * ΨU2 cg (F+1)`);
`EBT2_le_EnvE2` (kernel). Comparison: Env4's rfind
clause inherits ΨU2 growth ((F+2)^depth), and Ψv4's
bound-form indeed crosses altQ at product clock on
the rfind family below (kernel lower bound via
ΨU2_precChain_ge_pow + EBT2 prec ΨU2 term), while
actual tmCost there is (K,3) (kernel eval). Bound
crossing ≠ saturation: verdict UNKNOWN, exact term
= EBT2 rfind sum inherited verbatim by Ψv4 (its prec
clause charges snd·ΨU2 cg uniformly at visited
inputs); Ψv5 candidate (Ψv4-recursive rfind charges)
named, not built here. Minimum stays 7. -/

theorem EBprecG_le_sum_at {U : OCode → Nat → Nat}
    {prev : OCode → Nat → Nat} {F' : Nat} {cf cg : OCode} {a Bf Bg : Nat}
    (hf : U cf a ≤ Bf) (hg : ∀ y, y ≤ F' - 1 → U cg y ≤ Bg) :
    ∀ m, EBprecG U prev F' cf cg a m
      ≤ (m + 1) * (Bf + Bg)
        + EBSumOfC (fun j => prev (.prec cf cg) (Nat.pair a j)) (m - 1) := by
  intro m
  induction m with
  | zero =>
    show U cf a ≤ (0 + 1) * (Bf + Bg)
      + EBSumOfC (fun j => prev (.prec cf cg) (Nat.pair a j)) 0
    omega
  | succ m ih =>
    cases m with
    | zero =>
      show U cf a
          + (if Nat.pair a (Nat.pair 0
                (out0Val (.prec cf cg) (Nat.pair a 0) (F' - 1))) ≤ F' - 1
            then U cg (Nat.pair a (Nat.pair 0
                (out0Val (.prec cf cg) (Nat.pair a 0) (F' - 1))))
            else 0)
          + prev (.prec cf cg) (Nat.pair a 0)
          + U cf a
        ≤ (0 + 1 + 1) * (Bf + Bg)
          + EBSumOfC (fun j => prev (.prec cf cg) (Nat.pair a j)) 0
      have h2 : (if Nat.pair a (Nat.pair 0
              (out0Val (.prec cf cg) (Nat.pair a 0) (F' - 1))) ≤ F' - 1
            then U cg (Nat.pair a (Nat.pair 0
                (out0Val (.prec cf cg) (Nat.pair a 0) (F' - 1))))
            else 0) ≤ Bg := by
        split_ifs with hcond
        · exact hg _ hcond
        · exact Nat.zero_le _
      show U cf a
          + (if Nat.pair a (Nat.pair 0
                (out0Val (.prec cf cg) (Nat.pair a 0) (F' - 1))) ≤ F' - 1
            then U cg (Nat.pair a (Nat.pair 0
                (out0Val (.prec cf cg) (Nat.pair a 0) (F' - 1))))
            else 0)
          + prev (.prec cf cg) (Nat.pair a 0)
          + U cf a
        ≤ (0 + 1 + 1) * (Bf + Bg) + prev (.prec cf cg) (Nat.pair a 0)
      omega
    | succ m =>
      show U cf a
          + (if Nat.pair a (Nat.pair (m + 1)
                (out0Val (.prec cf cg) (Nat.pair a (m + 1)) (F' - 1))) ≤ F' - 1
            then U cg (Nat.pair a (Nat.pair (m + 1)
                (out0Val (.prec cf cg) (Nat.pair a (m + 1)) (F' - 1))))
            else 0)
          + prev (.prec cf cg) (Nat.pair a (m + 1))
          + EBprecG U prev F' cf cg a (m + 1)
        ≤ (m + 1 + 1 + 1) * (Bf + Bg)
          + EBSumOfC (fun j => prev (.prec cf cg) (Nat.pair a j))
              (m + 1 + 1 - 1)
      have h2 : (if Nat.pair a (Nat.pair (m + 1)
              (out0Val (.prec cf cg) (Nat.pair a (m + 1)) (F' - 1))) ≤ F' - 1
            then U cg (Nat.pair a (Nat.pair (m + 1)
                (out0Val (.prec cf cg) (Nat.pair a (m + 1)) (F' - 1))))
            else 0) ≤ Bg := by
        split_ifs with hcond
        · exact hg _ hcond
        · exact Nat.zero_le _
      rw [show m + 1 + 1 - 1 = m + 1 by omega]
      rw [show m + 1 - 1 = m by omega] at ih
      have hsplit : EBSumOfC
            (fun j => prev (.prec cf cg) (Nat.pair a j)) (m + 1)
          = EBSumOfC (fun j => prev (.prec cf cg) (Nat.pair a j)) m
            + prev (.prec cf cg) (Nat.pair a (m + 1)) := rfl
      rw [hsplit]
      have hcoef : (m + 1 + 1 + 1) * (Bf + Bg)
          = (m + 1 + 1) * (Bf + Bg) + (Bf + Bg) := by ring
      rw [hcoef]
      omega

theorem EBSumOfC_mono_f_le {g h : Nat → Nat} {n : Nat}
    (hfg : ∀ z, z ≤ n → g z ≤ h z) :
    EBSumOfC g n ≤ EBSumOfC h n := by
  induction n with
  | zero => exact hfg 0 (Nat.zero_le _)
  | succ n ih =>
    exact Nat.add_le_add
      (ih (fun z hz => hfg z (by omega))) (hfg (n + 1) le_rfl)

def EnvE2aux (prevE : OCode → Nat → Nat → Nat) (F : Nat) :
    Nat → OCode → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _, .zero, _, _ => 0
  | _, .succ, _, _ => 0
  | _, .left, _, _ => 0
  | _, .right, _, _ => 0
  | _, .query, _, _ => 1
  | d + 1, .pair cf cg, B, m =>
      EnvE2aux prevE F d cf B m + EnvE2aux prevE F d cg B m
  | d + 1, .comp cf cg, B, m =>
      EnvE2aux prevE F d cg B m + ΨU2 cf (F + 1)
  | d + 1, .prec cf cg, B, m =>
      (m + 1) * EnvE2aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
      + m * ΨU2 cg (F + 1)
      + (if m = 0 then 0 else prevE (.prec cf cg) B (m - 1))
  | d + 1, .rfind' cf, B, m =>
      (Nat.sqrt (F + 1) + 1)
      * EnvE2aux prevE F d cf
          ((Nat.sqrt B + m + Nat.sqrt (F + 1) + 1) ^ 2)
          (m + Nat.sqrt (F + 1))

def EnvE2 : Nat → OCode → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | F + 1, c, B, m => EnvE2aux (fun c B m => EnvE2 F c B m) F (codeSize c) c B m

theorem EBT2aux_le_EnvE2aux {prevS : OCode → Nat → Nat}
    {prevE : OCode → Nat → Nat → Nat} {F : Nat}
    (hp : ∀ c B m x, x ≤ B → x.unpair.2 ≤ m → prevS c x ≤ prevE c B m) :
    ∀ (d : Nat) (c : OCode) (B m x : Nat), x ≤ B → x.unpair.2 ≤ m →
      codeSize c ≤ d → EBT2Step prevS F c x ≤ EnvE2aux prevE F d c B m := by
  intro d
  induction d with
  | zero =>
    intro c B m x _ _ hd
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro c B m x hx hm hd
    cases c with
    | zero => exact le_refl _
    | succ => exact le_refl _
    | left => exact le_refl _
    | right => exact le_refl _
    | query => exact le_refl _
    | pair cf cg =>
      rw [EBT2Step_pair]
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      exact Nat.add_le_add (ih cf B m x hx hm hcf) (ih cg B m x hx hm hcg)
    | comp cf cg =>
      rw [EBT2Step_comp]
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      exact Nat.add_le_add (ih cg B m x hx hm hcg) le_rfl
    | prec cf cg =>
      rw [EBT2Step_prec]
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hfst : x.unpair.1 ≤ Nat.sqrt B := by
        have h1 : Nat.pair x.unpair.1 x.unpair.2 ≤ B := by
          rwa [Nat.pair_unpair]
        exact fst_le_sqrt_of_pair_le h1
      have hsndfst : (x.unpair.1).unpair.2 ≤ Nat.sqrt (Nat.sqrt B) := by
        have h1 : Nat.pair (x.unpair.1).unpair.1 (x.unpair.1).unpair.2
            ≤ Nat.sqrt B := by
          rwa [Nat.pair_unpair]
        exact snd_le_sqrt_of_pair_le h1
      have h1 : (x.unpair.2 + 1) * EBT2Step prevS F cf x.unpair.1
          ≤ (m + 1)
            * EnvE2aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)) :=
        Nat.mul_le_mul (by omega) (ih cf _ _ _ hfst hsndfst hcf)
      have h2 : x.unpair.2 * ΨU2 cg (F + 1) ≤ m * ΨU2 cg (F + 1) :=
        Nat.mul_le_mul_right _ hm
      have h3 : (if x.unpair.2 = 0 then 0
            else prevS (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)))
          ≤ (if m = 0 then 0 else prevE (.prec cf cg) B (m - 1)) := by
        by_cases hs : x.unpair.2 = 0
        · rw [if_pos hs]
          exact Nat.zero_le _
        · have hmnz : m ≠ 0 := by omega
          rw [if_neg hs, if_neg hmnz]
          have hpair : Nat.pair x.unpair.1 (x.unpair.2 - 1) ≤ B := by
            have hle : Nat.pair x.unpair.1 (x.unpair.2 - 1)
                ≤ Nat.pair x.unpair.1 x.unpair.2 :=
              pair_mono_local le_rfl (by omega)
            rw [Nat.pair_unpair] at hle
            exact le_trans hle hx
          have hsnd2 : (Nat.pair x.unpair.1 (x.unpair.2 - 1)).unpair.2
              ≤ m - 1 := by
            rw [Nat.unpair_pair]
            omega
          exact hp _ B (m - 1) _ hpair hsnd2
      show (x.unpair.2 + 1) * EBT2Step prevS F cf x.unpair.1
          + x.unpair.2 * ΨU2 cg (F + 1)
          + (if x.unpair.2 = 0 then 0
            else prevS (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)))
        ≤ (m + 1)
            * EnvE2aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
          + m * ΨU2 cg (F + 1)
          + (if m = 0 then 0 else prevE (.prec cf cg) B (m - 1))
      omega
    | rfind' cf =>
      rw [EBT2Step_rfind]
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hfst : x.unpair.1 ≤ Nat.sqrt B := by
        have h1 : Nat.pair x.unpair.1 x.unpair.2 ≤ B := by
          rwa [Nat.pair_unpair]
        exact fst_le_sqrt_of_pair_le h1
      refine le_trans (EBSumOfC_le (M := EnvE2aux prevE F d cf
        ((Nat.sqrt B + m + Nat.sqrt (F + 1) + 1) ^ 2)
        (m + Nat.sqrt (F + 1))) ?_) ?_
      · intro k hk
        have hk2 : k ≤ Nat.sqrt (F + 1) :=
          le_trans hk (stopIdx_le_sqrt_rfind cf x (F + 1))
        have hpair : Nat.pair x.unpair.1 (x.unpair.2 + k)
            ≤ (Nat.sqrt B + m + Nat.sqrt (F + 1) + 1) ^ 2 := by
          refine le_trans (pair_le_sq_add _ _) ?_
          exact Nat.pow_le_pow_left (by omega) 2
        have hsnd2 : (Nat.pair x.unpair.1 (x.unpair.2 + k)).unpair.2
            ≤ m + Nat.sqrt (F + 1) := by
          rw [Nat.unpair_pair]
          omega
        exact ih cf _ _ _ hpair hsnd2 hcf
      · show (stopIdx cf x (F + 1) + 1)
            * EnvE2aux prevE F d cf
              ((Nat.sqrt B + m + Nat.sqrt (F + 1) + 1) ^ 2)
              (m + Nat.sqrt (F + 1))
          ≤ (Nat.sqrt (F + 1) + 1)
            * EnvE2aux prevE F d cf
              ((Nat.sqrt B + m + Nat.sqrt (F + 1) + 1) ^ 2)
              (m + Nat.sqrt (F + 1))
        exact Nat.mul_le_mul_right _
          (by have hh := stopIdx_le_sqrt_rfind cf x (F + 1); omega)

theorem EBT2_le_EnvE2 : ∀ (F : Nat) (c : OCode) (B m x : Nat),
    x ≤ B → x.unpair.2 ≤ m → EBT2 F c x ≤ EnvE2 F c B m := by
  intro F
  induction F with
  | zero =>
    intro c B m x _ _
    exact Nat.zero_le _
  | succ F ihF =>
    intro c B m x hx hm
    exact EBT2aux_le_EnvE2aux (fun c B m x hx hm => ihF c B m x hx hm)
      (codeSize c) c B m x hx hm le_rfl

def Env4aux (prevE : OCode → Nat → Nat → Nat) (F : Nat) :
    Nat → OCode → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _, .zero, _, _ => 0
  | _, .succ, _, _ => 0
  | _, .left, _, _ => 0
  | _, .right, _, _ => 0
  | _, .query, _, _ => 1
  | d + 1, .pair cf cg, B, m =>
      Env4aux prevE F d cf B m + Env4aux prevE F d cg B m
  | d + 1, .comp cf cg, B, m =>
      Env4aux prevE F d cg B m
      + Env4aux prevE F d cf (F - 1) (Nat.sqrt (F - 1))
  | d + 1, .prec cf cg, B, m =>
      (m + 1) * (Env4aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
        + Env4aux prevE F d cg (F - 1) (Nat.sqrt (F - 1)))
      + EBSumOfC (fun j => prevE (.prec cf cg) B j) (m - 1)
  | d + 1, .rfind' cf, B, m =>
      (Nat.sqrt F + 1)
      * EnvE2 F cf ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
          (m + Nat.sqrt F)

def Env4 : Nat → OCode → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | F + 1, c, B, m => Env4aux (fun c B m => Env4 F c B m) (F + 1)
      (codeSize c) c B m

theorem Ψv4aux_le_Env4aux {prevS : OCode → Nat → Nat}
    {prevE : OCode → Nat → Nat → Nat} {F : Nat}
    (hp : ∀ c B m x, x ≤ B → x.unpair.2 ≤ m → prevS c x ≤ prevE c B m) :
    ∀ (d : Nat) (c : OCode) (B m x : Nat), x ≤ B → x.unpair.2 ≤ m →
      codeSize c ≤ d → Ψv4aux prevS F d c x ≤ Env4aux prevE F d c B m := by
  intro d
  induction d with
  | zero =>
    intro c B m x _ _ hd
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro c B m x hx hm hd
    cases c with
    | zero => exact le_refl _
    | succ => exact le_refl _
    | left => exact le_refl _
    | right => exact le_refl _
    | query => exact le_refl _
    | pair cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      exact Nat.add_le_add (ih cf B m x hx hm hcf) (ih cg B m x hx hm hcg)
    | comp cf cg =>
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hmin : min (out0Val cg x F) (F - 1) ≤ F - 1 := Nat.min_le_right _ _
      have hsndmin : (min (out0Val cg x F) (F - 1)).unpair.2
          ≤ Nat.sqrt (F - 1) :=
        Nat.le_sqrt.mpr (le_trans (snd_sq_le_pair _) hmin)
      exact Nat.add_le_add (ih cg B m x hx hm hcg)
        (ih cf _ _ _ hmin hsndmin hcf)
    | prec cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have hfst : x.unpair.1 ≤ Nat.sqrt B := by
        have h1 : Nat.pair x.unpair.1 x.unpair.2 ≤ B := by
          rwa [Nat.pair_unpair]
        exact fst_le_sqrt_of_pair_le h1
      have hsndfst : (x.unpair.1).unpair.2 ≤ Nat.sqrt (Nat.sqrt B) := by
        have h1 : Nat.pair (x.unpair.1).unpair.1 (x.unpair.1).unpair.2
            ≤ Nat.sqrt B := by
          rwa [Nat.pair_unpair]
        exact snd_le_sqrt_of_pair_le h1
      have hfbound : Ψv4aux prevS F d cf x.unpair.1
          ≤ Env4aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)) :=
        ih cf _ _ _ hfst hsndfst hcf
      have hgbound : ∀ y, y ≤ F - 1 →
          Ψv4aux prevS F d cg y
            ≤ Env4aux prevE F d cg (F - 1) (Nat.sqrt (F - 1)) := by
        intro y hy
        have hsndy : y.unpair.2 ≤ Nat.sqrt (F - 1) :=
          Nat.le_sqrt.mpr (le_trans (snd_sq_le_pair y) hy)
        exact ih cg _ _ _ hy hsndy hcg
      refine le_trans (EBprecG_le_sum_at hfbound hgbound x.unpair.2) ?_
      have hsum : EBSumOfC (fun j => prevS (.prec cf cg)
            (Nat.pair x.unpair.1 j)) (x.unpair.2 - 1)
          ≤ EBSumOfC (fun j => prevE (.prec cf cg) B j) (x.unpair.2 - 1) := by
        apply EBSumOfC_mono_f_le
        intro j hj
        have hpair : Nat.pair x.unpair.1 j ≤ B := by
          have hle : Nat.pair x.unpair.1 j
              ≤ Nat.pair x.unpair.1 x.unpair.2 :=
            pair_mono_local le_rfl (by omega)
          rw [Nat.pair_unpair] at hle
          exact le_trans hle hx
        have hsnd2 : (Nat.pair x.unpair.1 j).unpair.2 ≤ j := by
          rw [Nat.unpair_pair]
        exact hp _ B j _ hpair hsnd2
      have hsum' : EBSumOfC (fun j => prevE (.prec cf cg) B j)
            (x.unpair.2 - 1)
          ≤ EBSumOfC (fun j => prevE (.prec cf cg) B j) (m - 1) :=
        EBSumOfC_mono_B (by omega)
      show (x.unpair.2 + 1)
            * (Env4aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env4aux prevE F d cg (F - 1) (Nat.sqrt (F - 1)))
          + EBSumOfC (fun j => prevS (.prec cf cg) (Nat.pair x.unpair.1 j))
              (x.unpair.2 - 1)
        ≤ (m + 1)
            * (Env4aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env4aux prevE F d cg (F - 1) (Nat.sqrt (F - 1)))
          + EBSumOfC (fun j => prevE (.prec cf cg) B j) (m - 1)
      exact Nat.add_le_add
        (Nat.mul_le_mul_right _ (by omega)) (le_trans hsum hsum')
    | rfind' cf =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hfst : x.unpair.1 ≤ Nat.sqrt B := by
        have h1 : Nat.pair x.unpair.1 x.unpair.2 ≤ B := by
          rwa [Nat.pair_unpair]
        exact fst_le_sqrt_of_pair_le h1
      refine le_trans (EBSumOfC_le (M := EnvE2 F cf
        ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) (m + Nat.sqrt F)) ?_) ?_
      · intro k hk
        have hk2 : k ≤ Nat.sqrt F :=
          le_trans hk (stopIdx_le_sqrt_rfind cf x F)
        have hpair : Nat.pair x.unpair.1 (x.unpair.2 + k)
            ≤ (Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2 := by
          refine le_trans (pair_le_sq_add _ _) ?_
          exact Nat.pow_le_pow_left (by omega) 2
        have hsnd2 : (Nat.pair x.unpair.1 (x.unpair.2 + k)).unpair.2
            ≤ m + Nat.sqrt F := by
          rw [Nat.unpair_pair]
          omega
        exact EBT2_le_EnvE2 F cf _ _ _ hpair hsnd2
      · show (stopIdx cf x F + 1)
            * EnvE2 F cf ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
              (m + Nat.sqrt F)
          ≤ (Nat.sqrt F + 1)
            * EnvE2 F cf ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
              (m + Nat.sqrt F)
        exact Nat.mul_le_mul_right _
          (by have hh := stopIdx_le_sqrt_rfind cf x F; omega)

theorem Ψv4_le_Env4 : ∀ (F : Nat) (c : OCode) (B m x : Nat),
    x ≤ B → x.unpair.2 ≤ m → Ψv4 F c x ≤ Env4 F c B m := by
  intro F
  induction F with
  | zero =>
    intro c B m x _ _
    exact Nat.zero_le _
  | succ F ihF =>
    intro c B m x hx hm
    exact Ψv4aux_le_Env4aux (fun c B m x hx hm => ihF c B m x hx hm)
      (codeSize c) c B m x hx hm le_rfl

theorem ΨU2_precChain_ge_pow : ∀ (d F : Nat),
    (F + 2) ^ d ≤ ΨU2 (precChain d) F := by
  intro d
  induction d with
  | zero =>
    intro F
    exact le_refl _
  | succ d ih =>
    intro F
    have h1 : ΨU2 (precChain (d + 1)) F
        = (F + Nat.sqrt F + 2) * (Nat.sqrt F + 2)
          * (ΨU2 (precChain d) F + 1) := rfl
    rw [h1]
    have hA : F + 2 ≤ F + Nat.sqrt F + 2 := by omega
    have hB : 1 ≤ Nat.sqrt F + 2 := by omega
    calc (F + 2) ^ (d + 1) = (F + 2) * (F + 2) ^ d := by
          rw [pow_succ]; ring
      _ ≤ (F + 2) * (ΨU2 (precChain d) F + 1) :=
          Nat.mul_le_mul_left _ (by have hh := ih F; omega)
      _ ≤ (F + Nat.sqrt F + 2) * (ΨU2 (precChain d) F + 1) :=
          Nat.mul_le_mul_right _ hA
      _ ≤ (F + Nat.sqrt F + 2) * (Nat.sqrt F + 2)
            * (ΨU2 (precChain d) F + 1) :=
          Nat.mul_le_mul_right _
            (Nat.le_mul_of_pos_right _ (by omega))

theorem EBT2_prec_ge_snd_mul (cf cg : OCode) (F a m : Nat) :
    m * ΨU2 cg (F + 1) ≤ EBT2 (F + 1) (.prec cf cg) (Nat.pair a m) := by
  rw [EBT2_succ, EBT2Step_prec]
  simp only [Nat.unpair_pair]
  omega

theorem codeSize_rfindPrecPair : ∀ (d : Nat),
    codeSize (.rfind' (.prec .query (precChain d))) = 2 * d + 4 := by
  intro d
  simp only [codeSize, codeSize_precChain]
  omega

theorem clockProd_rfindPrecPair :
    ∀ t : Nat, clockProd (.rfind' (.prec .query (precChain (3 * t + 2))),
      Nat.pair 0 1) = 3 * (4 * t + 4) + 4 := by
  intro t
  have hp01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
  show codeSize (.rfind' (.prec .query (precChain (3 * t + 2))))
      * (Nat.pair 0 1 + 1) = 3 * (4 * t + 4) + 4
  rw [codeSize_rfindPrecPair, hp01]
  ring

/-- Ψv4 bound-form crossing via the inherited EBT2
rfind term (kernel lower bound): at clock
`K=12t+16=3(4t+4)+4`, Ψv4 ≥ altQ (4t+4) for t ≥ 1.
Driver: EBT2 prec clause `snd * ΨU2 cg` at the k=0
visited input, ΨU2 (precChain d) ≥ (K+2)^d. -/
theorem Ψv4_rfindPrecChain_ge : ∀ t : Nat, 1 ≤ t →
    altQ (4 * t + 4)
      ≤ Ψv4 (12 * t + 16)
          (.rfind' (.prec .query (precChain (3 * t + 2)))) (Nat.pair 0 1) := by
  intro t ht
  have hpow : (3 : Nat) ^ (4 * t + 5) ≤ (12 * t + 18) ^ (3 * t + 2) := by
    calc (3 : Nat) ^ (4 * t + 5) ≤ 3 ^ (6 * t + 4) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 9 ^ (3 * t + 2) := by
          rw [show (9 : Nat) = 3 ^ 2 by norm_num, ← pow_mul]
          congr 1
          ring
      _ ≤ (12 * t + 18) ^ (3 * t + 2) :=
          Nat.pow_le_pow_left (by omega) _
  have hU2 : (12 * t + 18) ^ (3 * t + 2)
      ≤ ΨU2 (precChain (3 * t + 2)) (12 * t + 16) := by
    have hh := ΨU2_precChain_ge_pow (3 * t + 2) (12 * t + 16)
    rwa [show 12 * t + 16 + 2 = 12 * t + 18 by ring] at hh
  have hEBT2 : ΨU2 (precChain (3 * t + 2)) (12 * t + 16)
      ≤ EBT2 (12 * t + 16) (.prec .query (precChain (3 * t + 2)))
          (Nat.pair 0 1) := by
    have hh := EBT2_prec_ge_snd_mul .query (precChain (3 * t + 2))
      (12 * t + 15) 0 1
    rw [show 12 * t + 15 + 1 = 12 * t + 16 by ring] at hh
    simpa using hh
  have hle : EBT2 (12 * t + 16) (.prec .query (precChain (3 * t + 2)))
        (Nat.pair 0 1)
      ≤ Ψv4 (12 * t + 16)
          (.rfind' (.prec .query (precChain (3 * t + 2)))) (Nat.pair 0 1) := by
    show EBT2 ((12 * t + 15) + 1) (.prec .query (precChain (3 * t + 2)))
        (Nat.pair 0 1)
      ≤ Ψv4 ((12 * t + 15) + 1)
          (.rfind' (.prec .query (precChain (3 * t + 2)))) (Nat.pair 0 1)
    rw [Ψv4_rfind_eq]
    simp only [Nat.unpair_pair]
    exact le_EBSumOfC
      (g := fun k => EBT2 (12 * t + 15 + 1)
        (.prec .query (precChain (3 * t + 2))) (Nat.pair 0 (1 + k)))
      (B := stopIdx (.prec .query (precChain (3 * t + 2))) (Nat.pair 0 1)
        (12 * t + 15 + 1)) (z := 0) (Nat.zero_le _)
  have hlt : altQ (4 * t + 4) < Ψv4 (12 * t + 16)
      (.rfind' (.prec .query (precChain (3 * t + 2)))) (Nat.pair 0 1) := by
    calc altQ (4 * t + 4) < 3 ^ (4 * t + 5) := altQ_lt_pow3_succ _
      _ ≤ (12 * t + 18) ^ (3 * t + 2) := hpow
      _ ≤ ΨU2 (precChain (3 * t + 2)) (12 * t + 16) := hU2
      _ ≤ EBT2 (12 * t + 16) (.prec .query (precChain (3 * t + 2)))
            (Nat.pair 0 1) := hEBT2
      _ ≤ Ψv4 (12 * t + 16)
            (.rfind' (.prec .query (precChain (3 * t + 2)))) (Nat.pair 0 1) :=
          hle
  exact le_of_lt hlt

theorem Ψv4_not_lt_altQ_all_rfind : ¬ ∀ (d : Nat), 2 ≤ d →
    ∀ (c : OCode) (x : Nat),
      clockProd (c, x) = 3 * d + 4 → Ψv4 (3 * d + 4) c x < altQ d := by
  intro h
  have hh := h 8 (by norm_num)
    (.rfind' (.prec .query (precChain (3 * 1 + 2)))) (Nat.pair 0 1)
    (by rw [clockProd_rfindPrecPair])
  have hge : altQ 8 ≤ Ψv4 (3 * 8 + 4)
      (.rfind' (.prec .query (precChain (3 * 1 + 2)))) (Nat.pair 0 1) :=
    Ψv4_rfindPrecChain_ge 1 (by norm_num)
  omega

theorem query_eval_zero : ∀ (F : Nat), 1 ≤ F →
    OEvalnQ (fun _ => false) F .query 0 = some (0, 1) := by
  intro F hF
  cases F with
  | zero => omega
  | succ F => simp [OEvalnQ]

/-- Actual tmCost on the Ψv4 rfind crossing family
is `(K, 3)` (kernel): cf=.prec query (precChain d)
at pair 0 1 outputs 0 with cost 3, rfind stops at
m=1. Bound crossing ≠ actual saturation. -/
theorem rfindPrecChain_tmCost : ∀ t : Nat,
    tmCost (fun _ => false) (12 * t + 16)
      (.rfind' (.prec .query (precChain (3 * t + 2)))) (Nat.pair 0 1)
    = (12 * t + 16, 3) := by
  intro t
  have h00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
  have hun00 : (Nat.pair 0 0).unpair = (0, 0) := Nat.unpair_pair 0 0
  have hg00 : Nat.pair 0 0 ≤ 12 * t + 14 := by omega
  have hrec0 : OEvalnQ (fun _ => false) (12 * t + 15)
      (.prec .query (precChain (3 * t + 2))) (Nat.pair 0 0)
      = some (0, 1) := by
    rw [show 12 * t + 15 = (12 * t + 14) + 1 by ring]
    simp [OEvalnQ, hun00, hg00, query_eval_zero (12 * t + 15) (by omega)]
  have hcg : OEvalnQ (fun _ => false) ((12 * t + 15) + 1)
      (precChain (3 * t + 2)) (Nat.pair 0 (Nat.pair 0 0))
      = some (0, 1) := by
    simpa [h00] using precChain_eval_pair0 (3 * t + 2) (12 * t + 16) (by omega)
  have hun01 : (Nat.pair 0 1).unpair = (0, 1) := Nat.unpair_pair 0 1
  have hg01 : Nat.pair 0 1 ≤ 12 * t + 15 := by
    have hp01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
    omega
  have hcf01 : OEvalnQ (fun _ => false) (12 * t + 16)
      (.prec .query (precChain (3 * t + 2))) (Nat.pair 0 1)
      = some (0, 3) := by
    rw [show 12 * t + 16 = (12 * t + 15) + 1 by ring]
    simp [OEvalnQ, hun01, hg01, hg00, query_eval_zero (12 * t + 16) (by omega),
      hrec0, hcg]
  have heval : OEvalnQ (fun _ => false) (12 * t + 16)
      (.rfind' (.prec .query (precChain (3 * t + 2)))) (Nat.pair 0 1)
      = some (1, 3) := by
    rw [show 12 * t + 16 = (12 * t + 15) + 1 by ring]
    simp [OEvalnQ, hun01, hg01, hcf01]
  simp [tmCost, heval]

/-! ## Ψv5: recursive-rfind variant (loop_collapse_27)

Ψv5aux mirrors Ψv4aux except the rfind' clause charges
cf recursively at visited inputs:
`EBSumOfC (fun k => Ψv5aux prev F d cf (pair fst (snd+k)))
(stopIdx cf x F)` (structural recursion on codeSize
budget d, EBT2Step pattern). Comp/prec clauses are
Ψv4's (guard-clamped). Results this loop:
`Ψv5_precChain1_eq_Ψv4` (kernel: prev-chain values
identical, rfind-free), `Ψv4_precChain1_ge_pow`
(kernel: 2^m ≤ Ψv4 precChain1 at snd m, fuel ≥ m),
`EBT2_precChain1_le_quad` (kernel: ≤ (m+1)(m+2)),
`Ψv5_not_le_Ψv4` (kernel instance: Ψv5 > Ψv4 at
rfind' precChain1, pair 0 6, fuel 8: 64 ≤ Ψv5,
Ψv4 ≤ 56), and fuel-monotonicity counterexamples
(kernel: Ψv5/Ψv4 at comp precChain1 succ, x=29:
value ≥32 at fuel 30 but =1 at fuel 31 — the comp
clamp min(out0Val,F-1) makes bound-form values
fuel-nonmonotone, blocking naive Ψv5 soundness via
fuel mono at the rfind cf step; guarded-mono route
in the next section). -/

def Ψv5aux (prev : OCode → Nat → Nat) (F : Nat) : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | _, .zero, _ => 0
  | _, .succ, _ => 0
  | _, .left, _ => 0
  | _, .right, _ => 0
  | _, .query, _ => 1
  | d + 1, .pair cf cg, x =>
      Ψv5aux prev F d cf x + Ψv5aux prev F d cg x
  | d + 1, .comp cf cg, x =>
      Ψv5aux prev F d cg x + Ψv5aux prev F d cf (min (out0Val cg x F) (F - 1))
  | d + 1, .prec cf cg, x =>
      EBprecG (Ψv5aux prev F d) prev F cf cg x.unpair.1 x.unpair.2
  | d + 1, .rfind' cf, x => EBSumOfC
      (fun k => Ψv5aux prev F d cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F)

def Ψv5 : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | F + 1, c, x => Ψv5aux (Ψv5 F) (F + 1) (codeSize c) c x

theorem Ψv5aux_irrel (prev : OCode → Nat → Nat) (F : Nat) :
    ∀ (d e : Nat) (c : OCode) (x : Nat),
      codeSize c ≤ d → codeSize c ≤ e →
      Ψv5aux prev F d c x = Ψv5aux prev F e c x := by
  intro d
  induction d with
  | zero =>
    intro e c x hd _
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro e c x hd he
    cases e with
    | zero =>
      have := codeSize_pos c
      omega
    | succ e =>
      cases c with
      | zero => rfl
      | succ => rfl
      | left => rfl
      | right => rfl
      | query => rfl
      | pair cf cg =>
        show Ψv5aux prev F d cf x + Ψv5aux prev F d cg x
          = Ψv5aux prev F e cf x + Ψv5aux prev F e cg x
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf x hcf hcfe, ih e cg x hcg hcge]
      | comp cf cg =>
        show Ψv5aux prev F d cg x
            + Ψv5aux prev F d cf (min (out0Val cg x F) (F - 1))
          = Ψv5aux prev F e cg x
            + Ψv5aux prev F e cf (min (out0Val cg x F) (F - 1))
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cg x hcg hcge, ih e cf _ hcf hcfe]
      | prec cf cg =>
        show EBprecG (Ψv5aux prev F d) prev F cf cg x.unpair.1 x.unpair.2
          = EBprecG (Ψv5aux prev F e) prev F cf cg x.unpair.1 x.unpair.2
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        exact EBprecG_congr prev F cf cg x.unpair.1
          (fun y => ih e cf y hcf hcfe) (fun y => ih e cg y hcg hcge) x.unpair.2
      | rfind' cf =>
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        exact EBSumOfC_congr (fun k _ => ih e cf _ hcf hcfe)

theorem Ψv5aux_eq (F d : Nat) (c : OCode) (x : Nat) (h : codeSize c ≤ d) :
    Ψv5aux (Ψv5 F) (F + 1) d c x = Ψv5 (F + 1) c x :=
  Ψv5aux_irrel (Ψv5 F) (F + 1) d (codeSize c) c x h (Nat.le_refl _)

theorem Ψv5_pair_eq (cf cg : OCode) (F x : Nat) :
    Ψv5 (F + 1) (.pair cf cg) x = Ψv5 (F + 1) cf x + Ψv5 (F + 1) cg x := by
  have h1 : Ψv5 (F + 1) (.pair cf cg) x
      = Ψv5aux (Ψv5 F) (F + 1) (codeSize cf + codeSize cg + 1) (.pair cf cg) x :=
    (Ψv5aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Ψv5aux (Ψv5 F) (F + 1) (codeSize cf + codeSize cg) cf x
      + Ψv5aux (Ψv5 F) (F + 1) (codeSize cf + codeSize cg) cg x = _
  rw [Ψv5aux_eq F _ _ _ (by omega), Ψv5aux_eq F _ _ _ (by omega)]

theorem Ψv5_comp_eq (cf cg : OCode) (F x : Nat) :
    Ψv5 (F + 1) (.comp cf cg) x
      = Ψv5 (F + 1) cg x + Ψv5 (F + 1) cf (min (out0Val cg x (F + 1)) F) := by
  have h1 : Ψv5 (F + 1) (.comp cf cg) x
      = Ψv5aux (Ψv5 F) (F + 1) (codeSize cf + codeSize cg + 1) (.comp cf cg) x :=
    (Ψv5aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  show Ψv5aux (Ψv5 F) (F + 1) (codeSize cf + codeSize cg) cg x
      + Ψv5aux (Ψv5 F) (F + 1) (codeSize cf + codeSize cg) cf
          (min (out0Val cg x (F + 1)) ((F + 1) - 1)) = _
  rw [Ψv5aux_eq F _ _ _ (by omega), Ψv5aux_eq F _ _ _ (by omega),
    show (F + 1) - 1 = F by omega]

theorem Ψv5_rfind_eq (cf : OCode) (F x : Nat) :
    Ψv5 (F + 1) (.rfind' cf) x = EBSumOfC
      (fun k => Ψv5aux (Ψv5 F) (F + 1) (codeSize cf) cf
        (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1)) := by
  have h1 : Ψv5 (F + 1) (.rfind' cf) x
      = Ψv5aux (Ψv5 F) (F + 1) (codeSize cf + 1) (.rfind' cf) x :=
    (Ψv5aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  rfl

theorem Ψv5_prec_aux (cf cg : OCode) (F x : Nat) :
    Ψv5 (F + 1) (.prec cf cg) x
      = EBprecG (Ψv5aux (Ψv5 F) (F + 1) (codeSize cf + codeSize cg))
          (Ψv5 F) (F + 1) cf cg x.unpair.1 x.unpair.2 := by
  have h1 : Ψv5 (F + 1) (.prec cf cg) x
      = Ψv5aux (Ψv5 F) (F + 1) (codeSize cf + codeSize cg + 1) (.prec cf cg) x :=
    (Ψv5aux_eq F _ _ _ (by simp only [codeSize]; omega)).symm
  rw [h1]
  rfl

theorem Ψv5_prec_snd0_succ (cf cg : OCode) (F a : Nat) :
    Ψv5 (F + 1) (.prec cf cg) (Nat.pair a 0) = Ψv5 (F + 1) cf a := by
  rw [Ψv5_prec_aux]
  have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
  have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
  rw [hun1, hun2]
  show Ψv5aux (Ψv5 F) (F + 1) (codeSize cf + codeSize cg) cf a = _
  exact Ψv5aux_eq F _ _ _ (by omega)

theorem Ψv5_query_succ : ∀ (F x : Nat), Ψv5 (F + 1) .query x = 1 :=
  fun F x => rfl

theorem Ψv5_zero_leaf_succ : ∀ (F x : Nat), Ψv5 (F + 1) .zero x = 0 :=
  fun F x => rfl

theorem Ψv5_succ_leaf_succ : ∀ (F x : Nat), Ψv5 (F + 1) .succ x = 0 :=
  fun F x => rfl

theorem Ψv5_left_right_zero : ∀ (F x : Nat),
    Ψv5 (F + 1) .left x = 0 ∧ Ψv5 (F + 1) .right x = 0 :=
  fun F x => ⟨rfl, rfl⟩

theorem Ψv5_straight_le : ∀ (F : Nat) (c : OCode) (x : Nat),
    straightB c = true → Ψv5 F c x ≤ codeSize c := by
  intro F
  induction F with
  | zero =>
    intro c x _
    exact Nat.zero_le _
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x _
      rw [Ψv5_zero_leaf_succ]
      exact Nat.zero_le _
    | succ =>
      intro x _
      rw [Ψv5_succ_leaf_succ]
      exact Nat.zero_le _
    | left =>
      intro x _
      rw [(Ψv5_left_right_zero F x).1]
      exact Nat.zero_le _
    | right =>
      intro x _
      rw [(Ψv5_left_right_zero F x).2]
      exact Nat.zero_le _
    | query =>
      intro x _
      exact le_of_eq (Ψv5_query_succ F x)
    | pair cf cg ihf ihg =>
      intro x hst
      simp only [straightB, Bool.and_eq_true] at hst
      rw [Ψv5_pair_eq]
      have h1 := ihf x hst.1
      have h2 := ihg x hst.2
      simp only [codeSize]
      omega
    | comp cf cg ihf ihg =>
      intro x hst
      simp only [straightB, Bool.and_eq_true] at hst
      rw [Ψv5_comp_eq]
      have h1 := ihg x hst.2
      have h2 := ihf (min (out0Val cg x (F + 1)) F) hst.1
      simp only [codeSize]
      omega
    | prec cf cg _ _ =>
      intro x hst
      simp [straightB] at hst
    | rfind' cf _ =>
      intro x hst
      simp [straightB] at hst

theorem EBprecG_congr2 {U1 U2 prev1 prev2 : OCode → Nat → Nat}
    {F : Nat} {cf cg : OCode} {a : Nat}
    (hp : ∀ j, prev1 (.prec cf cg) (Nat.pair a j)
      = prev2 (.prec cf cg) (Nat.pair a j))
    (hf : ∀ y, U1 cf y = U2 cf y) (hg : ∀ y, U1 cg y = U2 cg y) :
    ∀ m, EBprecG U1 prev1 F cf cg a m = EBprecG U2 prev2 F cf cg a m := by
  intro m
  induction m with
  | zero => exact hf a
  | succ m ih =>
    show U1 cf a
        + (if Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))) ≤ F - 1
          then U1 cg (Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
          else 0)
        + prev1 (.prec cf cg) (Nat.pair a m)
        + EBprecG U1 prev1 F cf cg a m
      = U2 cf a
        + (if Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))) ≤ F - 1
          then U2 cg (Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
          else 0)
        + prev2 (.prec cf cg) (Nat.pair a m)
        + EBprecG U2 prev2 F cf cg a m
    rw [hf a, hg _, hp m, ih]

theorem Ψv5_precChain1_eq_Ψv4 : ∀ (F a m : Nat),
    Ψv5 F (precChain 1) (Nat.pair a m) = Ψv4 F (precChain 1) (Nat.pair a m) := by
  intro F
  induction F with
  | zero =>
    intro a m
    rfl
  | succ F ihF =>
    intro a m
    have h5 : Ψv5 (F + 1) (precChain 1) (Nat.pair a m)
        = EBprecG (Ψv5aux (Ψv5 F) (F + 1) (codeSize .query + codeSize .query))
            (Ψv5 F) (F + 1) .query .query a m := by
      have hh := Ψv5_prec_aux .query .query F (Nat.pair a m)
      rw [Nat.unpair_pair] at hh
      exact hh
    have h4 : Ψv4 (F + 1) (precChain 1) (Nat.pair a m)
        = EBprecG (Ψv4aux (Ψv4 F) (F + 1) (codeSize .query + codeSize .query))
            (Ψv4 F) (F + 1) .query .query a m := by
      have hh := Ψv4_prec_aux .query .query F (Nat.pair a m)
      rw [Nat.unpair_pair] at hh
      exact hh
    rw [h5, h4]
    have hp : ∀ j, Ψv5 F (.prec .query .query) (Nat.pair a j)
        = Ψv4 F (.prec .query .query) (Nat.pair a j) :=
      fun j => ihF a j
    have hfU : ∀ y, Ψv5aux (Ψv5 F) (F + 1)
          (codeSize .query + codeSize .query) .query y
        = Ψv4aux (Ψv4 F) (F + 1) (codeSize .query + codeSize .query)
          .query y :=
      fun y => rfl
    exact EBprecG_congr2 hp hfU hfU m

theorem Ψv4_precChain1_ge_pow : ∀ (m F a : Nat), 1 ≤ F → m ≤ F →
    2 ^ m ≤ Ψv4 F (precChain 1) (Nat.pair a m) := by
  intro m
  induction m with
  | zero =>
    intro F a hF _
    cases F with
    | zero => omega
    | succ F =>
      show (2 : Nat) ^ 0 ≤ Ψv4 (F + 1) (.prec .query .query) (Nat.pair a 0)
      rw [Ψv4_prec_snd0_succ, Ψv4_query_succ]
      exact Nat.le_refl 1
  | succ m ih =>
    intro F a hF hm
    cases F with
    | zero => omega
    | succ F =>
      by_cases hm0 : m = 0
      · subst hm0
        have hpre : Ψv4 (F + 1) (precChain 1) (Nat.pair a (0 + 1))
            = EBprecG (Ψv4aux (Ψv4 F) (F + 1)
                (codeSize .query + codeSize .query))
                (Ψv4 F) (F + 1) .query .query a (0 + 1) := by
          have hh := Ψv4_prec_aux .query .query F (Nat.pair a (0 + 1))
          rw [Nat.unpair_pair] at hh
          exact hh
        rw [hpre, pow_succ]
        show 2 ^ 0 * 2 ≤ Ψv4aux (Ψv4 F) (F + 1)
              (codeSize .query + codeSize .query) .query a
            + (if Nat.pair a (Nat.pair 0
                  (out0Val (.prec .query .query) (Nat.pair a 0)
                    ((F + 1) - 1))) ≤ (F + 1) - 1
              then Ψv4aux (Ψv4 F) (F + 1)
                  (codeSize .query + codeSize .query) .query
                  (Nat.pair a (Nat.pair 0
                    (out0Val (.prec .query .query) (Nat.pair a 0)
                      ((F + 1) - 1))))
              else 0)
            + Ψv4 F (.prec .query .query) (Nat.pair a 0)
            + EBprecG (Ψv4aux (Ψv4 F) (F + 1)
                (codeSize .query + codeSize .query))
                (Ψv4 F) (F + 1) .query .query a 0
        have hcf1 : Ψv4aux (Ψv4 F) (F + 1)
            (codeSize .query + codeSize .query) .query a = 1 := rfl
        have htail0 : EBprecG (Ψv4aux (Ψv4 F) (F + 1)
              (codeSize .query + codeSize .query))
              (Ψv4 F) (F + 1) .query .query a 0 = 1 := rfl
        omega
      · have hpre : Ψv4 (F + 1) (precChain 1) (Nat.pair a (m + 1))
            = EBprecG (Ψv4aux (Ψv4 F) (F + 1)
                (codeSize .query + codeSize .query))
                (Ψv4 F) (F + 1) .query .query a (m + 1) := by
          have hh := Ψv4_prec_aux .query .query F (Nat.pair a (m + 1))
          rw [Nat.unpair_pair] at hh
          exact hh
        have hprev : 2 ^ m ≤ Ψv4 F (.prec .query .query) (Nat.pair a m) :=
          ih F a (by omega) (by omega)
        have htail : 2 ^ m ≤ EBprecG (Ψv4aux (Ψv4 F) (F + 1)
              (codeSize .query + codeSize .query))
              (Ψv4 F) (F + 1) .query .query a m := by
          have hh := Ψv4_prec_aux .query .query F (Nat.pair a m)
          rw [Nat.unpair_pair] at hh
          have h0 : 2 ^ m ≤ Ψv4 (F + 1) (.prec .query .query) (Nat.pair a m) :=
            ih (F + 1) a (by omega) (by omega)
          rwa [hh] at h0
        rw [hpre, pow_succ]
        show 2 ^ m * 2 ≤ Ψv4aux (Ψv4 F) (F + 1)
              (codeSize .query + codeSize .query) .query a
            + (if Nat.pair a (Nat.pair m
                  (out0Val (.prec .query .query) (Nat.pair a m)
                    ((F + 1) - 1))) ≤ (F + 1) - 1
              then Ψv4aux (Ψv4 F) (F + 1)
                  (codeSize .query + codeSize .query) .query
                  (Nat.pair a (Nat.pair m
                    (out0Val (.prec .query .query) (Nat.pair a m)
                      ((F + 1) - 1))))
              else 0)
            + Ψv4 F (.prec .query .query) (Nat.pair a m)
            + EBprecG (Ψv4aux (Ψv4 F) (F + 1)
                (codeSize .query + codeSize .query))
                (Ψv4 F) (F + 1) .query .query a m
        have hcf1 : Ψv4aux (Ψv4 F) (F + 1)
            (codeSize .query + codeSize .query) .query a = 1 := rfl
        omega

theorem EBT2_precChain1_le_quad : ∀ (F a m : Nat),
    EBT2 F (precChain 1) (Nat.pair a m) ≤ (m + 1) * (m + 2) := by
  intro F
  induction F with
  | zero =>
    intro a m
    exact Nat.zero_le _
  | succ F ihF =>
    intro a m
    cases m with
    | zero =>
      rw [EBT2_succ]
      show EBT2Step (EBT2 F) F (.prec .query .query) (Nat.pair a 0)
        ≤ (0 + 1) * (0 + 2)
      rw [EBT2Step_prec]
      simp only [Nat.unpair_pair]
      have h1 : EBT2Step (EBT2 F) F .query a = 1 := rfl
      rw [h1]
      norm_num
    | succ m =>
      rw [EBT2_succ]
      show EBT2Step (EBT2 F) F (.prec .query .query) (Nat.pair a (m + 1))
        ≤ (m + 1 + 1) * (m + 1 + 2)
      rw [EBT2Step_prec]
      simp only [Nat.unpair_pair]
      have h1 : EBT2Step (EBT2 F) F .query a = 1 := rfl
      have h2 : ΨU2 .query (F + 1) = 1 := rfl
      rw [h1, h2, if_neg (by omega : ¬ (m + 1 = 0))]
      have hh : EBT2 F (.prec .query .query) (Nat.pair a (m + 1 - 1))
          ≤ (m + 1) * (m + 2) := ihF a m
      have hexp : (m + 1 + 1) * (m + 1 + 2)
          = (m + 1) * (m + 2) + (2 * m + 4) := by ring
      rw [hexp]
      omega

theorem Ψv5_not_le_Ψv4 :
    ¬ Ψv5 8 (.rfind' (precChain 1)) (Nat.pair 0 6)
      ≤ Ψv4 8 (.rfind' (precChain 1)) (Nat.pair 0 6) := by
  have hstop : stopIdx (precChain 1) (Nat.pair 0 6) (7 + 1) = 0 := by
    have hg : ¬ Nat.pair 0 6 ≤ 7 := by rw [pair_eq_local]; norm_num
    simp [stopIdx, OEvalnQ, hg]
  have h5eq : Ψv5 8 (.rfind' (precChain 1)) (Nat.pair 0 6)
      = Ψv5 8 (precChain 1) (Nat.pair 0 6) := by
    show Ψv5 (7 + 1) (.rfind' (precChain 1)) (Nat.pair 0 6)
      = Ψv5 (7 + 1) (precChain 1) (Nat.pair 0 6)
    rw [Ψv5_rfind_eq, hstop]
    show Ψv5aux (Ψv5 7) (7 + 1) (codeSize (precChain 1)) (precChain 1)
        (Nat.pair (Nat.pair 0 6).unpair.1 ((Nat.pair 0 6).unpair.2 + 0))
      = Ψv5 (7 + 1) (precChain 1) (Nat.pair 0 6)
    simp only [Nat.unpair_pair]
    exact Ψv5aux_eq 7 _ _ _ le_rfl
  have h4eq : Ψv4 8 (.rfind' (precChain 1)) (Nat.pair 0 6)
      = EBT2 8 (precChain 1) (Nat.pair 0 6) := by
    show Ψv4 (7 + 1) (.rfind' (precChain 1)) (Nat.pair 0 6)
      = EBT2 (7 + 1) (precChain 1) (Nat.pair 0 6)
    rw [Ψv4_rfind_eq, hstop]
    simp only [Nat.unpair_pair]
    rfl
  intro hle
  rw [h5eq, h4eq] at hle
  have hge : (2 : Nat) ^ 6 ≤ Ψv5 8 (precChain 1) (Nat.pair 0 6) := by
    rw [Ψv5_precChain1_eq_Ψv4]
    exact Ψv4_precChain1_ge_pow 6 8 0 (by norm_num) (by norm_num)
  have hle2 := EBT2_precChain1_le_quad 8 0 6
  omega

theorem Ψv5_comp29_val : Ψv5 31 (.comp (precChain 1) .succ) 29 = 1
    ∧ 32 ≤ Ψv5 30 (.comp (precChain 1) .succ) 29 := by
  have hout31 : out0Val .succ 29 31 = 30 := by
    rw [out0Val_eq_match]
    simp [OEvalnQ]
  have hout30 : out0Val .succ 29 30 = 30 := by
    rw [out0Val_eq_match]
    simp [OEvalnQ]
  have h30 : Nat.pair 5 0 = 30 := by rw [pair_eq_local]; norm_num
  have h29 : Nat.pair 4 5 = 29 := by rw [pair_eq_local]; norm_num
  refine ⟨?_, ?_⟩
  · calc Ψv5 31 (.comp (precChain 1) .succ) 29
        = Ψv5 31 (precChain 1) 30 := by
          rw [show (31 : Nat) = 30 + 1 by norm_num, Ψv5_comp_eq,
            Ψv5_succ_leaf_succ, hout31]
          norm_num
      _ = 1 := by
          rw [← h30, Ψv5_precChain1_eq_Ψv4]
          show Ψv4 31 (.prec .query .query) (Nat.pair 5 0) = 1
          rw [Ψv4_prec_snd0_succ, Ψv4_query_succ]
  · calc (32 : Nat) = 2 ^ 5 := by norm_num
      _ ≤ Ψv4 30 (precChain 1) (Nat.pair 4 5) :=
          Ψv4_precChain1_ge_pow 5 30 4 (by norm_num) (by norm_num)
      _ = Ψv5 30 (precChain 1) 29 := by
          rw [← h29, Ψv5_precChain1_eq_Ψv4]
      _ ≤ Ψv5 30 (.comp (precChain 1) .succ) 29 := by
          rw [show (30 : Nat) = 29 + 1 by norm_num, Ψv5_comp_eq,
            Ψv5_succ_leaf_succ, hout30,
            Nat.min_eq_right (by norm_num : (29 : Nat) ≤ 30)]
          exact Nat.le_add_left _ _

theorem Ψv4_comp29_val : Ψv4 31 (.comp (precChain 1) .succ) 29 = 1
    ∧ 32 ≤ Ψv4 30 (.comp (precChain 1) .succ) 29 := by
  have hout31 : out0Val .succ 29 31 = 30 := by
    rw [out0Val_eq_match]
    simp [OEvalnQ]
  have hout30 : out0Val .succ 29 30 = 30 := by
    rw [out0Val_eq_match]
    simp [OEvalnQ]
  have h30 : Nat.pair 5 0 = 30 := by rw [pair_eq_local]; norm_num
  have h29 : Nat.pair 4 5 = 29 := by rw [pair_eq_local]; norm_num
  refine ⟨?_, ?_⟩
  · calc Ψv4 31 (.comp (precChain 1) .succ) 29
        = Ψv4 31 (precChain 1) 30 := by
          rw [show (31 : Nat) = 30 + 1 by norm_num, Ψv4_comp_eq,
            Ψv4_succ_leaf_succ, hout31]
          norm_num
      _ = 1 := by
          rw [← h30]
          show Ψv4 31 (.prec .query .query) (Nat.pair 5 0) = 1
          rw [Ψv4_prec_snd0_succ, Ψv4_query_succ]
  · calc (32 : Nat) = 2 ^ 5 := by norm_num
      _ ≤ Ψv4 30 (precChain 1) (Nat.pair 4 5) :=
          Ψv4_precChain1_ge_pow 5 30 4 (by norm_num) (by norm_num)
      _ ≤ Ψv4 30 (.comp (precChain 1) .succ) 29 := by
          rw [show (30 : Nat) = 29 + 1 by norm_num, Ψv4_comp_eq,
            Ψv4_succ_leaf_succ, hout30,
            Nat.min_eq_right (by norm_num : (29 : Nat) ≤ 30), h29]
          exact Nat.le_add_left _ _

theorem Ψv5_not_mono : ¬ Ψv5 30 (.comp (precChain 1) .succ) 29
    ≤ Ψv5 31 (.comp (precChain 1) .succ) 29 := by
  intro hle
  have h1 := Ψv5_comp29_val.1
  have h2 := Ψv5_comp29_val.2
  omega

theorem Ψv4_not_mono : ¬ Ψv4 30 (.comp (precChain 1) .succ) 29
    ≤ Ψv4 31 (.comp (precChain 1) .succ) 29 := by
  intro hle
  have h1 := Ψv4_comp29_val.1
  have h2 := Ψv4_comp29_val.2
  omega

theorem OEvalnQ_persist_le {O : Nat → Bool} {F F' : Nat} (h : F ≤ F') :
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ O F c x = some (y, q) → OEvalnQ O F' c x = some (y, q) := by
  induction F', h using Nat.le_induction with
  | base => intro c x y q h0; exact h0
  | succ m _ ih =>
    intro c x y q h0
    exact OEvalnQ_succ_persist O m c x y q (ih c x y q h0)

theorem eval_guard_le {O : Nat → Bool} {f : Nat} {c : OCode}
    {x y q : Nat} (h : OEvalnQ O f c x = some (y, q)) : x ≤ f - 1 := by
  cases f with
  | zero => simp [OEvalnQ] at h
  | succ f => exact eval_succ_guard_local h

/-- Prec eval decomposition package (kernel): at every
snd level j ≤ M of a successful prec eval at fuel F,
cf evaluates at a (fuel F-(M-j)), prec evaluates at
(pair a j) (same fuel), and (j<M) cg evaluates at the
round input pair a (pair j i) whenever prec at
(pair a j) evaluates to i at that fuel. -/
theorem prec_eval_levels {cf cg : OCode} : ∀ (M F a z q : Nat),
    OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a M) = some (z, q) →
    ∀ j, j ≤ M →
      (∃ zc qc, OEvalnQ (fun _ => false) (F - (M - j)) cf a = some (zc, qc)) ∧
      (∃ zp qp, OEvalnQ (fun _ => false) (F - (M - j)) (.prec cf cg)
        (Nat.pair a j) = some (zp, qp)) ∧
      (∀ i qi, OEvalnQ (fun _ => false) (F - (M - j)) (.prec cf cg)
          (Nat.pair a j) = some (i, qi) →
        j < M → ∃ zg qg, OEvalnQ (fun _ => false) (F - (M - (j + 1))) cg
          (Nat.pair a (Nat.pair j i)) = some (zg, qg)) := by
  intro M
  induction M with
  | zero =>
    intro F a z q h j hj
    have hj0 : j = 0 := by omega
    subst hj0
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ G =>
      have hun00 : (Nat.pair a 0).unpair = (a, 0) := Nat.unpair_pair a 0
      by_cases hg : Nat.pair a 0 ≤ G
      · have hfex : ∃ zc qc, OEvalnQ (fun _ => false) (G + 1) cf a
            = some (zc, qc) := by
          cases htmp : OEvalnQ (fun _ => false) (G + 1) cf a with
          | none => simp [OEvalnQ, hun00, hg, htmp] at h
          | some p => exact ⟨p.1, p.2, rfl⟩
        obtain ⟨zc, qc, hf⟩ := hfex
        have hprec0 := h
        simp [OEvalnQ, hun00, hg, hf] at h
        obtain ⟨h1, h2⟩ := h
        refine ⟨⟨zc, qc, ?_⟩, ⟨z, q, hprec0⟩,
          fun i qi _ hjlt => absurd hjlt (by omega)⟩
        exact hf
      · simp [OEvalnQ, hg] at h
  | succ M ihM =>
    intro F a z q h j hj
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ G =>
      have hun : (Nat.pair a (M + 1)).unpair = (a, M + 1) :=
        Nat.unpair_pair a (M + 1)
      by_cases hgF : Nat.pair a (M + 1) ≤ G
      · cases hf : OEvalnQ (fun _ => false) (G + 1) cf a with
        | none => simp [OEvalnQ, hun, hgF, hf] at h
        | some pf =>
          obtain ⟨zc, qc⟩ := pf
          cases hrec : OEvalnQ (fun _ => false) G (.prec cf cg)
              (Nat.pair a M) with
          | none => simp [OEvalnQ, hun, hgF, hf, hrec] at h
          | some pr =>
            obtain ⟨i0, qi0⟩ := pr
            cases hg : OEvalnQ (fun _ => false) (G + 1) cg
                (Nat.pair a (Nat.pair M i0)) with
            | none => simp [OEvalnQ, hun, hgF, hf, hrec, hg] at h
            | some pg =>
              obtain ⟨zg0, qg0⟩ := pg
              have hprec0 := h
              simp [OEvalnQ, hun, hgF, hf, hrec, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              have hpackM := ihM G a i0 qi0 hrec
              by_cases hjM : j = M + 1
              · subst hjM
                refine ⟨?_, ?_, fun i qi _ hjlt => absurd hjlt (by omega)⟩
                · rw [Nat.sub_self, Nat.sub_zero]
                  exact ⟨zc, qc, hf⟩
                · rw [Nat.sub_self, Nat.sub_zero]
                  exact ⟨zg0, qc + qi0 + qg0, hprec0⟩
              · have hjM' : j ≤ M := by omega
                obtain ⟨hcfM, hprecM, hcgM⟩ := hpackM j hjM'
                have e1 : (G + 1) - (M + 1 - j) = G - (M - j) := by omega
                refine ⟨?_, ?_, ?_⟩
                · obtain ⟨zc', qc', hc'⟩ := hcfM
                  refine ⟨zc', qc', ?_⟩
                  rwa [e1]
                · obtain ⟨zp', qp', hp'⟩ := hprecM
                  refine ⟨zp', qp', ?_⟩
                  rwa [e1]
                · intro i qi hi hjlt
                  rw [e1] at hi
                  by_cases hjM2 : j = M
                  · subst hjM2
                    have e0 : G - (j - j) = G := by
                      rw [Nat.sub_self, Nat.sub_zero]
                    rw [e0] at hi
                    have hii : i = i0 := by
                      have h2 : (i, qi) = (i0, qi0) :=
                        Option.some.inj (by rw [← hi, ← hrec])
                      exact congrArg Prod.fst h2
                    subst hii
                    refine ⟨zg0, qg0, ?_⟩
                    rw [Nat.sub_self, Nat.sub_zero]
                    exact hg
                  · obtain ⟨zg, qg, hzg⟩ := hcgM i qi hi (by omega)
                    refine ⟨zg, qg, ?_⟩
                    have e2 : (G + 1) - (M + 1 - (j + 1)) = G - (M - (j + 1)) := by
                      omega
                    rwa [e2]
      · simp [OEvalnQ, hgF] at h

theorem rfind_eval_cf_levels {cf : OCode} : ∀ (G a m res qr : Nat),
    OEvalnQ (fun _ => false) G (.rfind' cf) (Nat.pair a m) = some (res, qr) →
    ∀ k, k ≤ res - m →
      ∃ z q, OEvalnQ (fun _ => false) (G - k) cf (Nat.pair a (m + k))
        = some (z, q) := by
  intro G
  induction G with
  | zero =>
    intro a m res qr h
    simp [OEvalnQ] at h
  | succ G ihG =>
    intro a m res qr h k hk
    have hun : (Nat.pair a m).unpair = (a, m) := Nat.unpair_pair a m
    by_cases hgF : Nat.pair a m ≤ G
    · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
      | none => simp [OEvalnQ, hun, hgF, hf] at h
      | some pf =>
        obtain ⟨yv, qx⟩ := pf
        by_cases hy : yv = 0
        · simp [OEvalnQ, hun, hgF, hf, hy] at h
          obtain ⟨rfl, rfl⟩ := h
          have hk0 : k = 0 := by omega
          subst hk0
          exact ⟨yv, qx, by simpa using hf⟩
        · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
              (Nat.pair a (m + 1)) with
          | none => simp [OEvalnQ, hun, hgF, hf, hy, hrec] at h
          | some pr =>
            obtain ⟨res2, qr2⟩ := pr
            simp [OEvalnQ, hun, hgF, hf, hy, hrec] at h
            obtain ⟨h1, h2⟩ := h
            subst h1
            cases k with
            | zero => exact ⟨yv, qx, by simpa using hf⟩
            | succ k' =>
              have hk' : k' ≤ res2 - (m + 1) := by omega
              obtain ⟨z, q, hz⟩ := ihG a (m + 1) res2 qr2 hrec k' hk'
              refine ⟨z, q, ?_⟩
              rw [show (G + 1) - (k' + 1) = G - k' by omega,
                show m + (k' + 1) = m + 1 + k' by ring]
              exact hz
    · simp [OEvalnQ, hgF] at h

/-- Guarded fuel monotonicity, aux form (kernel):
Ψv5aux at clause fuel F1 ≤ at F2 ≥ F1 on inputs where
evaluation succeeds at F1, given prev1 ≤ prev2 on
inputs where evaluation succeeds at F1-1. Prec case
by EBprecG level induction using `prec_eval_levels`
(persisted evals give identical round inputs at both
fuels via out0Val_spec); rfind case by visited-levels
(`rfind_eval_cf_levels`) + stopIdx equality from
persistence. -/
theorem Ψv5aux_guard_mono {prev1 prev2 : OCode → Nat → Nat} {F1 F2 : Nat}
    (hF : F1 ≤ F2)
    (hp : ∀ c x y q, OEvalnQ (fun _ => false) (F1 - 1) c x = some (y, q) →
      prev1 c x ≤ prev2 c x) :
    ∀ (d : Nat) (c : OCode) (x y q : Nat), codeSize c ≤ d →
      OEvalnQ (fun _ => false) F1 c x = some (y, q) →
      Ψv5aux prev1 F1 d c x ≤ Ψv5aux prev2 F2 d c x := by
  intro d
  induction d with
  | zero =>
    intro c x y q hd _
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro c x y q hd h
    cases F1 with
    | zero => simp [OEvalnQ] at h
    | succ G =>
      cases c with
      | zero => exact le_refl _
      | succ => exact le_refl _
      | left => exact le_refl _
      | right => exact le_refl _
      | query => exact le_refl _
      | pair cf cg =>
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        by_cases hx : x ≤ G
        · cases hf : OEvalnQ (fun _ => false) (G + 1) cf x with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            cases hg : OEvalnQ (fun _ => false) (G + 1) cg x with
            | none => simp [OEvalnQ, hx, hf, hg] at h
            | some pg =>
              obtain ⟨yg, qg⟩ := pg
              simp [OEvalnQ, hx, hf, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              exact Nat.add_le_add (ih cf x yf qf hcf hf) (ih cg x yg qg hcg hg)
        · simp [OEvalnQ, hx] at h
      | comp cf cg =>
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        by_cases hx : x ≤ G
        · cases hg : OEvalnQ (fun _ => false) (G + 1) cg x with
          | none => simp [OEvalnQ, hx, hg] at h
          | some pg =>
            obtain ⟨y1, q1⟩ := pg
            cases hf : OEvalnQ (fun _ => false) (G + 1) cf y1 with
            | none => simp [OEvalnQ, hx, hg, hf] at h
            | some pf =>
              obtain ⟨y2, q2⟩ := pf
              simp [OEvalnQ, hx, hg, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have hyg : y1 = out0Val cg x (G + 1) :=
                out0Val_spec cg x (G + 1) y1 q1 hg
              have hyg2 : y1 = out0Val cg x F2 :=
                out0Val_spec cg x F2 y1 q1
                  (OEvalnQ_persist_le hF cg x y1 q1 hg)
              have hy1le : y1 ≤ G := eval_succ_guard_local hf
              show Ψv5aux prev1 (G + 1) d cg x
                  + Ψv5aux prev1 (G + 1) d cf
                    (min (out0Val cg x (G + 1)) ((G + 1) - 1))
                ≤ Ψv5aux prev2 F2 d cg x
                  + Ψv5aux prev2 F2 d cf (min (out0Val cg x F2) (F2 - 1))
              have hy1le' : y1 ≤ (G + 1) - 1 := by omega
              rw [← hyg, ← hyg2, Nat.min_eq_left hy1le',
                Nat.min_eq_left (le_trans hy1le (by omega))]
              exact Nat.add_le_add (ih cg x y1 q1 hcg hg)
                (ih cf y1 y2 q2 hcf hf)
        · simp [OEvalnQ, hx] at h
      | prec cf cg =>
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        obtain ⟨a, M, rfl⟩ : ∃ a M, Nat.pair a M = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        have hpack := prec_eval_levels M (G + 1) a y q h
        have hEB : ∀ j, j ≤ M →
            EBprecG (Ψv5aux prev1 (G + 1) d) prev1 (G + 1) cf cg a j
            ≤ EBprecG (Ψv5aux prev2 F2 d) prev2 F2 cf cg a j := by
          intro j
          induction j with
          | zero =>
            intro _
            show Ψv5aux prev1 (G + 1) d cf a ≤ Ψv5aux prev2 F2 d cf a
            obtain ⟨zc, qc, hc⟩ := (hpack 0 (by omega)).1
            exact ih cf a zc qc hcf
              (OEvalnQ_persist_le (by omega) cf a zc qc hc)
          | succ j ihj =>
            intro hjM
            have ihj' := ihj (by omega)
            obtain ⟨zp, qp, hpre⟩ := (hpack j (by omega)).2.1
            have hcfb : Ψv5aux prev1 (G + 1) d cf a
                ≤ Ψv5aux prev2 F2 d cf a := by
              obtain ⟨zc, qc, hc⟩ := (hpack j (by omega)).1
              exact ih cf a zc qc hcf
                (OEvalnQ_persist_le (by omega) cf a zc qc hc)
            have hprevb : prev1 (.prec cf cg) (Nat.pair a j)
                ≤ prev2 (.prec cf cg) (Nat.pair a j) := by
              have hp1 : OEvalnQ (fun _ => false) ((G + 1) - 1)
                  (.prec cf cg) (Nat.pair a j) = some (zp, qp) :=
                OEvalnQ_persist_le (by omega) _ _ _ _ hpre
              exact hp _ _ _ _ hp1
            show Ψv5aux prev1 (G + 1) d cf a
                + (if Nat.pair a (Nat.pair j
                      (out0Val (.prec cf cg) (Nat.pair a j) ((G + 1) - 1)))
                      ≤ (G + 1) - 1
                  then Ψv5aux prev1 (G + 1) d cg
                    (Nat.pair a (Nat.pair j
                      (out0Val (.prec cf cg) (Nat.pair a j) ((G + 1) - 1))))
                  else 0)
                + prev1 (.prec cf cg) (Nat.pair a j)
                + EBprecG (Ψv5aux prev1 (G + 1) d) prev1 (G + 1) cf cg a j
              ≤ Ψv5aux prev2 F2 d cf a
                + (if Nat.pair a (Nat.pair j
                      (out0Val (.prec cf cg) (Nat.pair a j) (F2 - 1)))
                      ≤ F2 - 1
                  then Ψv5aux prev2 F2 d cg
                    (Nat.pair a (Nat.pair j
                      (out0Val (.prec cf cg) (Nat.pair a j) (F2 - 1))))
                  else 0)
                + prev2 (.prec cf cg) (Nat.pair a j)
                + EBprecG (Ψv5aux prev2 F2 d) prev2 F2 cf cg a j
            by_cases hg1 : Nat.pair a (Nat.pair j
                  (out0Val (.prec cf cg) (Nat.pair a j) ((G + 1) - 1)))
                ≤ (G + 1) - 1
            · rw [if_pos hg1]
              have hspec1 : zp = out0Val (.prec cf cg) (Nat.pair a j)
                  ((G + 1) - 1) :=
                out0Val_spec _ _ _ _ _
                  (OEvalnQ_persist_le (by omega) _ _ _ _ hpre)
              have hspec2 : zp = out0Val (.prec cf cg) (Nat.pair a j) (F2 - 1) :=
                out0Val_spec _ _ _ _ _
                  (OEvalnQ_persist_le (by omega) _ _ _ _ hpre)
              have hout : out0Val (.prec cf cg) (Nat.pair a j) (F2 - 1)
                  = out0Val (.prec cf cg) (Nat.pair a j) ((G + 1) - 1) :=
                hspec2.symm.trans hspec1
              rw [hout, if_pos (le_trans hg1 (by omega))]
              obtain ⟨zg, qg, hcgEv⟩ :=
                (hpack j (by omega)).2.2 zp qp hpre (by omega)
              rw [hspec1] at hcgEv
              have hcgB : Ψv5aux prev1 (G + 1) d cg
                    (Nat.pair a (Nat.pair j
                      (out0Val (.prec cf cg) (Nat.pair a j) ((G + 1) - 1))))
                  ≤ Ψv5aux prev2 F2 d cg
                    (Nat.pair a (Nat.pair j
                      (out0Val (.prec cf cg) (Nat.pair a j) ((G + 1) - 1)))) :=
                ih cg _ zg qg hcg
                  (OEvalnQ_persist_le (by omega) _ _ _ _ hcgEv)
              omega
            · rw [if_neg hg1]
              omega
        have haux1 : Ψv5aux prev1 (G + 1) (d + 1) (.prec cf cg) (Nat.pair a M)
            = EBprecG (Ψv5aux prev1 (G + 1) d) prev1 (G + 1) cf cg a M := by
          show EBprecG (Ψv5aux prev1 (G + 1) d) prev1 (G + 1) cf cg
              (Nat.pair a M).unpair.1 (Nat.pair a M).unpair.2 = _
          rw [Nat.unpair_pair]
        have haux2 : Ψv5aux prev2 F2 (d + 1) (.prec cf cg) (Nat.pair a M)
            = EBprecG (Ψv5aux prev2 F2 d) prev2 F2 cf cg a M := by
          show EBprecG (Ψv5aux prev2 F2 d) prev2 F2 cf cg
              (Nat.pair a M).unpair.1 (Nat.pair a M).unpair.2 = _
          rw [Nat.unpair_pair]
        rw [haux1, haux2]
        exact hEB M le_rfl
      | rfind' cf =>
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        have hres1 : stopIdx cf (Nat.pair a m) (G + 1) = y - m := by
          have hh := stopIdx_of_eval cf (Nat.pair a m) y q (G + 1) h
          rwa [Nat.unpair_pair] at hh
        have hres2 : stopIdx cf (Nat.pair a m) F2 = y - m := by
          have hh := stopIdx_of_eval cf (Nat.pair a m) y q F2
            (OEvalnQ_persist_le hF _ _ _ _ h)
          rwa [Nat.unpair_pair] at hh
        show EBSumOfC (fun k => Ψv5aux prev1 (G + 1) d cf
              (Nat.pair (Nat.pair a m).unpair.1 ((Nat.pair a m).unpair.2 + k)))
            (stopIdx cf (Nat.pair a m) (G + 1))
          ≤ EBSumOfC (fun k => Ψv5aux prev2 F2 d cf
              (Nat.pair (Nat.pair a m).unpair.1 ((Nat.pair a m).unpair.2 + k)))
            (stopIdx cf (Nat.pair a m) F2)
        rw [hres1, hres2]
        simp only [Nat.unpair_pair]
        apply EBSumOfC_mono_f_le
        intro k hk
        obtain ⟨z, q', hz⟩ :=
          rfind_eval_cf_levels (G + 1) a m y q h k hk
        exact ih cf (Nat.pair a (m + k)) z q' hcf
          (OEvalnQ_persist_le (by omega) _ _ _ _ hz)

theorem Ψv5_step_mono : ∀ (F : Nat) (c : OCode) (x y q : Nat),
    OEvalnQ (fun _ => false) (F + 1) c x = some (y, q) →
    Ψv5 (F + 1) c x ≤ Ψv5 (F + 2) c x := by
  intro F
  induction F with
  | zero =>
    intro c x y q h
    exact Ψv5aux_guard_mono (F1 := 1) (F2 := 2) (by norm_num)
      (by intro c x y q h0; simp [OEvalnQ] at h0)
      (codeSize c) c x y q le_rfl h
  | succ F ihF =>
    intro c x y q h
    exact Ψv5aux_guard_mono (F1 := F + 1 + 1) (F2 := F + 1 + 2) (by omega)
      (fun c x y q h0 => ihF c x y q h0)
      (codeSize c) c x y q le_rfl h

theorem Ψv5_guard_mono : ∀ (F1 F2 : Nat) (c : OCode) (x y q : Nat),
    F1 ≤ F2 → OEvalnQ (fun _ => false) F1 c x = some (y, q) →
    Ψv5 F1 c x ≤ Ψv5 F2 c x := by
  intro F1 F2 c x y q hF h
  induction F2, hF using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ih ?_
    cases m with
    | zero =>
      have hF10 : F1 = 0 := by omega
      subst hF10
      simp [OEvalnQ] at h
    | succ m =>
      exact Ψv5_step_mono m c x y q
        (OEvalnQ_persist_le hm c x y q h)

/-- Direct trajectory soundness for Ψv5 (kernel):
mirrors `eval_empty_le_Ψv4_aux`; the rfind case bounds
cf costs at visited inputs by Ψv5aux charges via
`Ψv5_guard_mono` (cf eval at fuel G+1 ≤ clause fuel
F+1 on success), replacing loop_15's EBT2 route. -/
theorem eval_empty_le_Ψv5_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ Ψv5 G c x := by
  intro F
  induction F with
  | zero =>
    intro G hG c x y q h
    have hG0 : G = 0 := by omega
    subst hG0
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro G hG c
    by_cases hGF : G ≤ F
    · exact ihF G hGF c
    · have hGeq : G = F + 1 := by omega
      subst hGeq
      induction c with
      | zero =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [Ψv5_zero_leaf_succ]
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [Ψv5_succ_leaf_succ]
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [(Ψv5_left_right_zero F x).1]
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [(Ψv5_left_right_zero F x).2]
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [Ψv5_query_succ]
      | pair cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hf : OEvalnQ (fun _ => false) (F + 1) cf x with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
            | none => simp [OEvalnQ, hx, hf, hg] at h
            | some pg =>
              obtain ⟨yf, qf⟩ := pf
              obtain ⟨yg, qg⟩ := pg
              simp [OEvalnQ, hx, hf, hg] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [Ψv5_pair_eq]
              exact Nat.add_le_add (ihf x yf qf hf) (ihg x yg qg hg)
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x y q h
        by_cases hx : x ≤ F
        · cases hg : OEvalnQ (fun _ => false) (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hg] at h
          | some pg =>
            obtain ⟨yg, qg⟩ := pg
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
            | none => simp [OEvalnQ, hx, hg, hf] at h
            | some pf =>
              obtain ⟨yf, qf⟩ := pf
              simp [OEvalnQ, hx, hg, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [Ψv5_comp_eq]
              have hyg : yg = out0Val cg x (F + 1) :=
                out0Val_spec cg x (F + 1) yg qg hg
              have hygF : yg ≤ F := eval_succ_guard_local hf
              rw [← hyg, Nat.min_eq_left hygF]
              exact Nat.add_le_add (ihg x yg qg hg) (ihf yg yf qf hf)
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        by_cases hx : Nat.pair a m ≤ F
        · cases m with
          | zero =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              simp [OEvalnQ, hx, hf] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqb : qb ≤ Ψv5aux (Ψv5 F) (F + 1)
                    (codeSize cf + codeSize cg) cf a := by
                rw [Ψv5aux_eq F _ _ _ (by omega)]
                exact ihf a yf qb hf
              have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
              rw [Ψv5_prec_aux, hun1, hun2]
              exact hqb
          | succ m =>
            cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
            | none => simp [OEvalnQ, hx, hf] at h
            | some pf =>
              obtain ⟨yf, qb⟩ := pf
              cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg)
                  (Nat.pair a m) with
              | none => simp [OEvalnQ, hx, hf, hrec] at h
              | some pr =>
                obtain ⟨i, qi⟩ := pr
                cases hg : OEvalnQ (fun _ => false) (F + 1) cg
                    (Nat.pair a (Nat.pair m i)) with
                | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
                | some pg =>
                  obtain ⟨z, qz⟩ := pg
                  simp [OEvalnQ, hx, hf, hrec, hg] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have hqb : qb ≤ Ψv5aux (Ψv5 F) (F + 1)
                        (codeSize cf + codeSize cg) cf a := by
                    rw [Ψv5aux_eq F _ _ _ (by omega)]
                    exact ihf a yf qb hf
                  have hqi : qi ≤ Ψv5 F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hqz : qz ≤ Ψv5aux (Ψv5 F) (F + 1)
                        (codeSize cf + codeSize cg) cg
                        (Nat.pair a (Nat.pair m i)) := by
                    rw [Ψv5aux_eq F _ _ _ (by omega)]
                    exact ihg _ z qz hg
                  have hseq : out0Val (.prec cf cg) (Nat.pair a m) F = i :=
                    (out0Val_spec (.prec cf cg) (Nat.pair a m) F i qi hrec).symm
                  have hgF : Nat.pair a (Nat.pair m i) ≤ F :=
                    eval_succ_guard_local hg
                  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
                    rw [Nat.unpair_pair]
                  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
                    rw [Nat.unpair_pair]
                  rw [Ψv5_prec_aux, hun1, hun2]
                  show Ψv5aux (Ψv5 F) (F + 1) (codeSize cf + codeSize cg) cf a
                      + (if Nat.pair a (Nat.pair m
                            (out0Val (.prec cf cg) (Nat.pair a m) ((F + 1) - 1)))
                            ≤ (F + 1) - 1
                        then Ψv5aux (Ψv5 F) (F + 1)
                            (codeSize cf + codeSize cg) cg
                            (Nat.pair a (Nat.pair m
                              (out0Val (.prec cf cg) (Nat.pair a m) ((F + 1) - 1))))
                        else 0)
                      + Ψv5 F (.prec cf cg) (Nat.pair a m)
                      + EBprecG (Ψv5aux (Ψv5 F) (F + 1)
                          (codeSize cf + codeSize cg))
                          (Ψv5 F) (F + 1) cf cg a m
                    ≥ qb + qi + qz
                  have hF1 : (F + 1) - 1 = F := by omega
                  rw [hF1, hseq, if_pos hgF]
                  omega
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x y q h
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        have aux : ∀ (G : Nat), G ≤ F + 1 → ∀ (a m res qr : Nat),
            OEvalnQ (fun _ => false) G (.rfind' cf) (Nat.pair a m)
              = some (res, qr) →
            m ≤ res
              ∧ qr ≤ EBSumOfC (fun k => Ψv5aux (Ψv5 F) (F + 1)
                  (codeSize cf) cf (Nat.pair a (m + k)))
                  (res - m) := by
          intro G
          induction G with
          | zero =>
            intro _ a m res qr h
            simp [OEvalnQ] at h
          | succ G ihG =>
            intro hG a m res qr h
            have hcfb : ∀ (z yv qv : Nat),
                OEvalnQ (fun _ => false) (G + 1) cf z = some (yv, qv) →
                qv ≤ Ψv5aux (Ψv5 F) (F + 1) (codeSize cf) cf z := by
              intro z yv qv hz
              rw [Ψv5aux_eq F _ _ _ (Nat.le_refl _)]
              by_cases hGF' : G = F
              · subst hGF'
                exact ihf z yv qv hz
              · exact le_trans (ihF (G + 1) (by omega) cf z yv qv hz)
                  (Ψv5_guard_mono (G + 1) (F + 1) cf z yv qv (by omega) hz)
            by_cases hx2 : Nat.pair a m ≤ G
            · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
              | none => simp [OEvalnQ, hx2, hf] at h
              | some pf =>
                obtain ⟨yv, qx⟩ := pf
                have hqx := hcfb _ _ _ hf
                by_cases hy : yv = 0
                · simp [OEvalnQ, hx2, hf, hy] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine ⟨le_rfl, ?_⟩
                  have h0 : Ψv5aux (Ψv5 F) (F + 1) (codeSize cf) cf
                        (Nat.pair a (m + 0))
                      ≤ EBSumOfC (fun k => Ψv5aux (Ψv5 F) (F + 1)
                          (codeSize cf) cf (Nat.pair a (m + k)))
                          (m - m) :=
                    le_EBSumOfC (g := fun k => Ψv5aux (Ψv5 F) (F + 1)
                      (codeSize cf) cf (Nat.pair a (m + k)))
                      (Nat.zero_le _)
                  rw [Nat.add_zero] at h0
                  exact le_trans hqx h0
                · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
                      (Nat.pair a (m + 1)) with
                  | none => simp [OEvalnQ, hx2, hf, hy, hrec] at h
                  | some pr =>
                    obtain ⟨res2, qr2⟩ := pr
                    simp [OEvalnQ, hx2, hf, hy, hrec] at h
                    obtain ⟨h1, h2⟩ := h
                    subst h1
                    rw [← h2]
                    obtain ⟨hmle, hqr⟩ :=
                      ihG (by omega) a (m + 1) res2 qr2 hrec
                    refine ⟨by omega, ?_⟩
                    have hsplit : EBSumOfC
                          (fun k => Ψv5aux (Ψv5 F) (F + 1) (codeSize cf) cf
                            (Nat.pair a (m + k)))
                          (res2 - m)
                        = Ψv5aux (Ψv5 F) (F + 1) (codeSize cf) cf
                            (Nat.pair a m)
                          + EBSumOfC (fun k => Ψv5aux (Ψv5 F) (F + 1)
                              (codeSize cf) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) := by
                      have hB : res2 - m = (res2 - (m + 1)) + 1 := by omega
                      have hs := EBSumOfC_succ_split
                        (fun k => Ψv5aux (Ψv5 F) (F + 1) (codeSize cf) cf
                          (Nat.pair a (m + k)))
                        (res2 - (m + 1))
                      rw [hB, hs]
                      show Ψv5aux (Ψv5 F) (F + 1) (codeSize cf) cf
                            (Nat.pair a (m + 0))
                          + EBSumOfC (fun k => Ψv5aux (Ψv5 F) (F + 1)
                              (codeSize cf) cf
                              (Nat.pair a (m + (k + 1)))) (res2 - (m + 1))
                        = Ψv5aux (Ψv5 F) (F + 1) (codeSize cf) cf
                            (Nat.pair a m)
                          + EBSumOfC (fun k => Ψv5aux (Ψv5 F) (F + 1)
                              (codeSize cf) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1))
                      have hcong : EBSumOfC
                            (fun k => Ψv5aux (Ψv5 F) (F + 1) (codeSize cf) cf
                              (Nat.pair a (m + (k + 1))))
                            (res2 - (m + 1))
                          = EBSumOfC (fun k => Ψv5aux (Ψv5 F) (F + 1)
                              (codeSize cf) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        EBSumOfC_congr (fun k _ => by
                          have hidx : m + (k + 1) = m + 1 + k := by ring
                          rw [hidx])
                      rw [hcong, show m + 0 = m from Nat.add_zero m]
                    calc qx + qr2
                        ≤ Ψv5aux (Ψv5 F) (F + 1) (codeSize cf) cf
                            (Nat.pair a m)
                          + EBSumOfC (fun k => Ψv5aux (Ψv5 F) (F + 1)
                              (codeSize cf) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        Nat.add_le_add hqx hqr
                      _ = EBSumOfC (fun k => Ψv5aux (Ψv5 F) (F + 1)
                            (codeSize cf) cf (Nat.pair a (m + k)))
                          (res2 - m) := hsplit.symm
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
        have hstop : stopIdx cf (Nat.pair a m) (F + 1) = y - m := by
          have hh := stopIdx_of_eval cf (Nat.pair a m) y q (F + 1) h
          rwa [hun2] at hh
        rw [Ψv5_rfind_eq, hun1, hun2, hstop]
        exact hqr

theorem eval_empty_le_Ψv5 (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ Ψv5 F c x :=
  eval_empty_le_Ψv5_aux F F le_rfl c x y q h

theorem tmCost_le_Ψv5 : ∀ (c : OCode) (F x : Nat),
    (tmCost (fun _ => false) F c x).2 ≤ Ψv5 F c x := by
  intro c F x
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he]
  | some p =>
    obtain ⟨y, q⟩ := p
    have hle := eval_empty_le_Ψv5 F c x y q he
    simp [tmCost, he]
    exact hle

def Env5aux (prevE : OCode → Nat → Nat → Nat) (F : Nat) :
    Nat → OCode → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _, .zero, _, _ => 0
  | _, .succ, _, _ => 0
  | _, .left, _, _ => 0
  | _, .right, _, _ => 0
  | _, .query, _, _ => 1
  | d + 1, .pair cf cg, B, m =>
      Env5aux prevE F d cf B m + Env5aux prevE F d cg B m
  | d + 1, .comp cf cg, B, m =>
      Env5aux prevE F d cg B m
      + Env5aux prevE F d cf (F - 1) (Nat.sqrt (F - 1))
  | d + 1, .prec cf cg, B, m =>
      (m + 1) * (Env5aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
        + Env5aux prevE F d cg (F - 1) (Nat.sqrt (F - 1)))
      + EBSumOfC (fun j => prevE (.prec cf cg) B j) (m - 1)
  | d + 1, .rfind' cf, B, m =>
      (Nat.sqrt F + 1)
      * Env5aux prevE F d cf ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
          (m + Nat.sqrt F)

def Env5 : Nat → OCode → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | F + 1, c, B, m => Env5aux (fun c B m => Env5 F c B m) (F + 1)
      (codeSize c) c B m

theorem Ψv5aux_le_Env5aux {prevS : OCode → Nat → Nat}
    {prevE : OCode → Nat → Nat → Nat} {F : Nat}
    (hp : ∀ c B m x, x ≤ B → x.unpair.2 ≤ m → prevS c x ≤ prevE c B m) :
    ∀ (d : Nat) (c : OCode) (B m x : Nat), x ≤ B → x.unpair.2 ≤ m →
      codeSize c ≤ d → Ψv5aux prevS F d c x ≤ Env5aux prevE F d c B m := by
  intro d
  induction d with
  | zero =>
    intro c B m x _ _ hd
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro c B m x hx hm hd
    cases c with
    | zero => exact le_refl _
    | succ => exact le_refl _
    | left => exact le_refl _
    | right => exact le_refl _
    | query => exact le_refl _
    | pair cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      exact Nat.add_le_add (ih cf B m x hx hm hcf) (ih cg B m x hx hm hcg)
    | comp cf cg =>
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hmin : min (out0Val cg x F) (F - 1) ≤ F - 1 := Nat.min_le_right _ _
      have hsndmin : (min (out0Val cg x F) (F - 1)).unpair.2
          ≤ Nat.sqrt (F - 1) :=
        Nat.le_sqrt.mpr (le_trans (snd_sq_le_pair _) hmin)
      exact Nat.add_le_add (ih cg B m x hx hm hcg)
        (ih cf _ _ _ hmin hsndmin hcf)
    | prec cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have hfst : x.unpair.1 ≤ Nat.sqrt B := by
        have h1 : Nat.pair x.unpair.1 x.unpair.2 ≤ B := by
          rwa [Nat.pair_unpair]
        exact fst_le_sqrt_of_pair_le h1
      have hsndfst : (x.unpair.1).unpair.2 ≤ Nat.sqrt (Nat.sqrt B) := by
        have h1 : Nat.pair (x.unpair.1).unpair.1 (x.unpair.1).unpair.2
            ≤ Nat.sqrt B := by
          rwa [Nat.pair_unpair]
        exact snd_le_sqrt_of_pair_le h1
      have hfbound : Ψv5aux prevS F d cf x.unpair.1
          ≤ Env5aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)) :=
        ih cf _ _ _ hfst hsndfst hcf
      have hgbound : ∀ y, y ≤ F - 1 →
          Ψv5aux prevS F d cg y
            ≤ Env5aux prevE F d cg (F - 1) (Nat.sqrt (F - 1)) := by
        intro y hy
        have hsndy : y.unpair.2 ≤ Nat.sqrt (F - 1) :=
          Nat.le_sqrt.mpr (le_trans (snd_sq_le_pair y) hy)
        exact ih cg _ _ _ hy hsndy hcg
      refine le_trans (EBprecG_le_sum_at hfbound hgbound x.unpair.2) ?_
      have hsum : EBSumOfC (fun j => prevS (.prec cf cg)
            (Nat.pair x.unpair.1 j)) (x.unpair.2 - 1)
          ≤ EBSumOfC (fun j => prevE (.prec cf cg) B j) (x.unpair.2 - 1) := by
        apply EBSumOfC_mono_f_le
        intro j hj
        have hpair : Nat.pair x.unpair.1 j ≤ B := by
          have hle : Nat.pair x.unpair.1 j
              ≤ Nat.pair x.unpair.1 x.unpair.2 :=
            pair_mono_local le_rfl (by omega)
          rw [Nat.pair_unpair] at hle
          exact le_trans hle hx
        have hsnd2 : (Nat.pair x.unpair.1 j).unpair.2 ≤ j := by
          rw [Nat.unpair_pair]
        exact hp _ B j _ hpair hsnd2
      have hsum' : EBSumOfC (fun j => prevE (.prec cf cg) B j)
            (x.unpair.2 - 1)
          ≤ EBSumOfC (fun j => prevE (.prec cf cg) B j) (m - 1) :=
        EBSumOfC_mono_B (by omega)
      show (x.unpair.2 + 1)
            * (Env5aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5aux prevE F d cg (F - 1) (Nat.sqrt (F - 1)))
          + EBSumOfC (fun j => prevS (.prec cf cg) (Nat.pair x.unpair.1 j))
              (x.unpair.2 - 1)
        ≤ (m + 1)
            * (Env5aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5aux prevE F d cg (F - 1) (Nat.sqrt (F - 1)))
          + EBSumOfC (fun j => prevE (.prec cf cg) B j) (m - 1)
      exact Nat.add_le_add
        (Nat.mul_le_mul_right _ (by omega)) (le_trans hsum hsum')
    | rfind' cf =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hfst : x.unpair.1 ≤ Nat.sqrt B := by
        have h1 : Nat.pair x.unpair.1 x.unpair.2 ≤ B := by
          rwa [Nat.pair_unpair]
        exact fst_le_sqrt_of_pair_le h1
      refine le_trans (EBSumOfC_le (M := Env5aux prevE F d cf
        ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) (m + Nat.sqrt F)) ?_) ?_
      · intro k hk
        have hk2 : k ≤ Nat.sqrt F :=
          le_trans hk (stopIdx_le_sqrt_rfind cf x F)
        have hpair : Nat.pair x.unpair.1 (x.unpair.2 + k)
            ≤ (Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2 := by
          refine le_trans (pair_le_sq_add _ _) ?_
          exact Nat.pow_le_pow_left (by omega) 2
        have hsnd2 : (Nat.pair x.unpair.1 (x.unpair.2 + k)).unpair.2
            ≤ m + Nat.sqrt F := by
          rw [Nat.unpair_pair]
          omega
        exact ih cf _ _ _ hpair hsnd2 hcf
      · show (stopIdx cf x F + 1)
            * Env5aux prevE F d cf ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
              (m + Nat.sqrt F)
          ≤ (Nat.sqrt F + 1)
            * Env5aux prevE F d cf ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
              (m + Nat.sqrt F)
        exact Nat.mul_le_mul_right _
          (by have hh := stopIdx_le_sqrt_rfind cf x F; omega)

theorem Ψv5_le_Env5 : ∀ (F : Nat) (c : OCode) (B m x : Nat),
    x ≤ B → x.unpair.2 ≤ m → Ψv5 F c x ≤ Env5 F c B m := by
  intro F
  induction F with
  | zero =>
    intro c B m x _ _
    exact Nat.zero_le _
  | succ F ihF =>
    intro c B m x hx hm
    exact Ψv5aux_le_Env5aux (fun c B m x hx hm => ihF c B m x hx hm)
      (codeSize c) c B m x hx hm le_rfl

theorem Ψv5_tpCode_eq : ∀ (F t x : Nat),
    Ψv5 F (tpCode t) x = Ψv4 F (tpCode t) x := by
  intro F t
  induction t generalizing F with
  | zero =>
    intro x
    cases F with
    | zero => rfl
    | succ F =>
      show Ψv5 (F + 1) .succ x = Ψv4 (F + 1) .succ x
      rw [Ψv5_succ_leaf_succ, Ψv4_succ_leaf_succ]
  | succ t ih =>
    intro x
    cases F with
    | zero => rfl
    | succ F =>
      show Ψv5 (F + 1) (.pair .succ (tpCode t)) x
        = Ψv4 (F + 1) (.pair .succ (tpCode t)) x
      rw [Ψv5_pair_eq, Ψv4_pair_eq, Ψv5_succ_leaf_succ, Ψv4_succ_leaf_succ,
        ih (F + 1) x]

theorem Ψv5_precChain_eq : ∀ (F d x : Nat),
    Ψv5 F (precChain d) x = Ψv4 F (precChain d) x := by
  intro F
  induction F with
  | zero =>
    intro d x
    rfl
  | succ F ihF =>
    intro d
    induction d with
    | zero =>
      intro x
      show Ψv5 (F + 1) .query x = Ψv4 (F + 1) .query x
      rw [Ψv5_query_succ, Ψv4_query_succ]
    | succ d ihd =>
      intro x
      have h5 : Ψv5 (F + 1) (.prec (precChain d) .query) x
          = EBprecG (Ψv5aux (Ψv5 F) (F + 1)
              (codeSize (precChain d) + codeSize .query))
              (Ψv5 F) (F + 1) (precChain d) .query x.unpair.1 x.unpair.2 :=
        Ψv5_prec_aux _ _ _ _
      have h4 : Ψv4 (F + 1) (.prec (precChain d) .query) x
          = EBprecG (Ψv4aux (Ψv4 F) (F + 1)
              (codeSize (precChain d) + codeSize .query))
              (Ψv4 F) (F + 1) (precChain d) .query x.unpair.1 x.unpair.2 :=
        Ψv4_prec_aux _ _ _ _
      have hp : ∀ j, Ψv5 F (.prec (precChain d) .query)
            (Nat.pair x.unpair.1 j)
          = Ψv4 F (.prec (precChain d) .query) (Nat.pair x.unpair.1 j) :=
        fun j => ihF (d + 1) _
      have hfU : ∀ y, Ψv5aux (Ψv5 F) (F + 1)
            (codeSize (precChain d) + codeSize .query) (precChain d) y
          = Ψv4aux (Ψv4 F) (F + 1)
            (codeSize (precChain d) + codeSize .query) (precChain d) y := by
        intro y
        rw [Ψv5aux_eq F _ _ _ (by omega), Ψv4aux_eq F _ _ _ (by omega)]
        exact ihd y
      have hgU : ∀ y, Ψv5aux (Ψv5 F) (F + 1)
            (codeSize (precChain d) + codeSize .query) .query y
          = Ψv4aux (Ψv4 F) (F + 1)
            (codeSize (precChain d) + codeSize .query) .query y :=
        fun y => rfl
      show Ψv5 (F + 1) (.prec (precChain d) .query) x
        = Ψv4 (F + 1) (.prec (precChain d) .query) x
      rw [h5, h4]
      exact EBprecG_congr2 hp hfU hgU x.unpair.2

theorem Ψv5_precChain1_eq_all : ∀ (F x : Nat),
    Ψv5 F (precChain 1) x = Ψv4 F (precChain 1) x :=
  fun F x => Ψv5_precChain_eq F 1 x

theorem Ψv5_precSatCode_eq : ∀ (F s x : Nat),
    Ψv5 F (precSatCode s) x = Ψv4 F (precSatCode s) x := by
  intro F
  induction F with
  | zero =>
    intro s x
    rfl
  | succ F ihF =>
    intro s x
    have h5 : Ψv5 (F + 1) (precSatCode s) x
        = EBprecG (Ψv5aux (Ψv5 F) (F + 1)
            (codeSize (tpCode (3 * s)) + codeSize (precChain 1)))
            (Ψv5 F) (F + 1) (tpCode (3 * s)) (precChain 1)
            x.unpair.1 x.unpair.2 := by
      show Ψv5 (F + 1) (.prec (tpCode (3 * s)) (precChain 1)) x = _
      exact Ψv5_prec_aux _ _ _ _
    have h4 : Ψv4 (F + 1) (precSatCode s) x
        = EBprecG (Ψv4aux (Ψv4 F) (F + 1)
            (codeSize (tpCode (3 * s)) + codeSize (precChain 1)))
            (Ψv4 F) (F + 1) (tpCode (3 * s)) (precChain 1)
            x.unpair.1 x.unpair.2 := by
      show Ψv4 (F + 1) (.prec (tpCode (3 * s)) (precChain 1)) x = _
      exact Ψv4_prec_aux _ _ _ _
    rw [h5, h4]
    have hp : ∀ j, Ψv5 F (.prec (tpCode (3 * s)) (precChain 1))
          (Nat.pair x.unpair.1 j)
        = Ψv4 F (.prec (tpCode (3 * s)) (precChain 1))
          (Nat.pair x.unpair.1 j) :=
      fun j => ihF s _
    have hfU : ∀ y, Ψv5aux (Ψv5 F) (F + 1)
          (codeSize (tpCode (3 * s)) + codeSize (precChain 1))
          (tpCode (3 * s)) y
        = Ψv4aux (Ψv4 F) (F + 1)
          (codeSize (tpCode (3 * s)) + codeSize (precChain 1))
          (tpCode (3 * s)) y := by
      intro y
      rw [Ψv5aux_eq F _ _ _ (by omega), Ψv4aux_eq F _ _ _ (by omega)]
      exact Ψv5_tpCode_eq (F + 1) _ y
    have hgU : ∀ y, Ψv5aux (Ψv5 F) (F + 1)
          (codeSize (tpCode (3 * s)) + codeSize (precChain 1))
          (precChain 1) y
        = Ψv4aux (Ψv4 F) (F + 1)
          (codeSize (tpCode (3 * s)) + codeSize (precChain 1))
          (precChain 1) y := by
      intro y
      rw [Ψv5aux_eq F _ _ _ (by omega), Ψv4aux_eq F _ _ _ (by omega)]
      exact Ψv5_precChain1_eq_all (F + 1) y
    exact EBprecG_congr2 hp hfU hgU x.unpair.2

theorem Ψv5_precSatCode_lt_altQ : ∀ s, 2 ≤ s →
    Ψv5 (12 * s + 10) (precSatCode s) (Nat.pair 0 1) < altQ (4 * s + 2) := by
  intro s hs
  rw [Ψv5_precSatCode_eq]
  exact Ψv4_precSatCode_lt_altQ s hs

theorem Ψv5_precChain_nest_lt_altQ : ∀ (F d : Nat), 2 ≤ d →
    Ψv5 F (precChain d) (nestInput d)
      < altQ ((((2 * d + 1) * (nestInput d + 1)) - 4) / 3) := by
  intro F d hd
  rw [Ψv5_precChain_eq]
  exact Ψv4_precChain_nest_lt_altQ F d hd

theorem Ψv5_rfindNest_le : ∀ (F k x : Nat), Ψv5 F (rfindNest k) x ≤ 1 := by
  intro F k
  induction k generalizing F with
  | zero =>
    intro x
    cases F with
    | zero => exact Nat.zero_le _
    | succ F =>
      show Ψv5 (F + 1) .query x ≤ 1
      exact le_of_eq (Ψv5_query_succ F x)
  | succ k ih =>
    intro x
    cases F with
    | zero => exact Nat.zero_le _
    | succ F =>
      show Ψv5 (F + 1) (.rfind' (rfindNest k)) x ≤ 1
      rw [Ψv5_rfind_eq, stopIdx_rfindNest_zero]
      show Ψv5aux (Ψv5 F) (F + 1) (codeSize (rfindNest k)) (rfindNest k)
          (Nat.pair x.unpair.1 (x.unpair.2 + 0)) ≤ 1
      rw [Ψv5aux_eq F _ _ _ (Nat.le_refl _)]
      exact ih (F + 1) _

theorem Ψv5_satCode_lt_altQ : ∀ s, 2 ≤ s →
    Ψv5 (6 * s + 7) (satCode s) 0 < altQ (2 * s + 1) := by
  intro s hs
  have heq : Ψv5 (6 * s + 7) (satCode s) 0 = Ψv4 (6 * s + 7) (satCode s) 0 := by
    calc Ψv5 (6 * s + 7) (satCode s) 0
        = Ψv5 (6 * s + 6 + 1) (tpCode (3 * s)) 0
          + Ψv5 (6 * s + 6 + 1) (precChain 1)
            (min (out0Val (tpCode (3 * s)) 0 (6 * s + 6 + 1)) (6 * s + 6)) := by
          show Ψv5 (6 * s + 6 + 1)
              (.comp (.pair (precChain 1) .zero) (tpCode (3 * s))) 0 = _
          rw [Ψv5_comp_eq, Ψv5_pair_eq, Ψv5_zero_leaf_succ]
          simp
      _ = Ψv4 (6 * s + 7) (satCode s) 0 := by
          show Ψv5 (6 * s + 6 + 1) (tpCode (3 * s)) 0
              + Ψv5 (6 * s + 6 + 1) (precChain 1)
                (min (out0Val (tpCode (3 * s)) 0 (6 * s + 6 + 1)) (6 * s + 6))
            = Ψv4 (6 * s + 6 + 1)
              (.comp (.pair (precChain 1) .zero) (tpCode (3 * s))) 0
          rw [Ψv4_comp_eq, Ψv4_pair_eq, Ψv4_zero_leaf_succ]
          simp [Ψv5_tpCode_eq, Ψv5_precChain1_eq_all]
  rw [heq]
  exact Ψv4_satCode_lt_altQ s hs

theorem rfindPrecChain_eval : ∀ t : Nat,
    OEvalnQ (fun _ => false) (12 * t + 16)
      (.rfind' (.prec .query (precChain (3 * t + 2)))) (Nat.pair 0 1)
    = some (1, 3) := by
  intro t
  have h00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
  have hun00 : (Nat.pair 0 0).unpair = (0, 0) := Nat.unpair_pair 0 0
  have hg00 : Nat.pair 0 0 ≤ 12 * t + 14 := by omega
  have hrec0 : OEvalnQ (fun _ => false) (12 * t + 15)
      (.prec .query (precChain (3 * t + 2))) (Nat.pair 0 0)
      = some (0, 1) := by
    rw [show 12 * t + 15 = (12 * t + 14) + 1 by ring]
    simp [OEvalnQ, hun00, hg00, query_eval_zero (12 * t + 15) (by omega)]
  have hcg : OEvalnQ (fun _ => false) ((12 * t + 15) + 1)
      (precChain (3 * t + 2)) (Nat.pair 0 (Nat.pair 0 0))
      = some (0, 1) := by
    simpa [h00] using precChain_eval_pair0 (3 * t + 2) (12 * t + 16) (by omega)
  have hun01 : (Nat.pair 0 1).unpair = (0, 1) := Nat.unpair_pair 0 1
  have hg01 : Nat.pair 0 1 ≤ 12 * t + 15 := by
    have hp01 : Nat.pair 0 1 = 1 := by rw [pair_eq_local]; norm_num
    omega
  have hcf01 : OEvalnQ (fun _ => false) (12 * t + 16)
      (.prec .query (precChain (3 * t + 2))) (Nat.pair 0 1)
      = some (0, 3) := by
    rw [show 12 * t + 16 = (12 * t + 15) + 1 by ring]
    simp [OEvalnQ, hun01, hg01, hg00, query_eval_zero (12 * t + 16) (by omega),
      hrec0, hcg]
  rw [show 12 * t + 16 = (12 * t + 15) + 1 by ring]
  simp [OEvalnQ, hun01, hg01, hcf01]

/-- Ψv5 collapses the loop_26 rfind crossing family
(kernel): Ψv5 (12t+16) R_t (pair 0 1) ≤ 4, since
stopIdx = 0 and the k=0 term is the precChain-cg
value at guarded input 0. -/
theorem Ψv5_rfindPrecChain_le : ∀ t : Nat,
    Ψv5 (12 * t + 16)
      (.rfind' (.prec .query (precChain (3 * t + 2)))) (Nat.pair 0 1) ≤ 4 := by
  intro t
  have hstop : stopIdx (.prec .query (precChain (3 * t + 2))) (Nat.pair 0 1)
      ((12 * t + 15) + 1) = 0 := by
    have hh := stopIdx_of_eval (.prec .query (precChain (3 * t + 2)))
      (Nat.pair 0 1) 1 3 ((12 * t + 15) + 1) (rfindPrecChain_eval t)
    simpa using hh
  have hout0 : out0Val (.prec .query (precChain (3 * t + 2))) (Nat.pair 0 0)
      ((12 * t + 16) - 1) = 0 := by
    rw [out0Val_eq_match]
    have h00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
    have hun00 : (Nat.pair 0 0).unpair = (0, 0) := Nat.unpair_pair 0 0
    have hg00 : Nat.pair 0 0 ≤ 12 * t + 14 := by omega
    have hq : OEvalnQ (fun _ => false) (12 * t + 15) .query 0
        = some (0, 1) := query_eval_zero _ (by omega)
    simp [OEvalnQ, hun00, hg00, hq]
  have hpre : Ψv5 (12 * t + 16)
        (.prec .query (precChain (3 * t + 2))) (Nat.pair 0 1)
      = EBprecG (Ψv5aux (Ψv5 (12 * t + 15)) (12 * t + 16)
          (codeSize .query + codeSize (precChain (3 * t + 2))))
          (Ψv5 (12 * t + 15)) (12 * t + 16) .query (precChain (3 * t + 2))
          0 1 := by
    have hh := Ψv5_prec_aux .query (precChain (3 * t + 2)) (12 * t + 15)
      (Nat.pair 0 1)
    rw [Nat.unpair_pair] at hh
    have e : 12 * t + 15 + 1 = 12 * t + 16 := by ring
    rwa [e] at hh
  have hterm : Ψv5 (12 * t + 16)
        (.prec .query (precChain (3 * t + 2))) (Nat.pair 0 1) ≤ 4 := by
    rw [hpre]
    show Ψv5aux (Ψv5 (12 * t + 15)) (12 * t + 16)
          (codeSize .query + codeSize (precChain (3 * t + 2))) .query 0
        + (if Nat.pair 0 (Nat.pair 0
              (out0Val (.prec .query (precChain (3 * t + 2)))
                (Nat.pair 0 0) ((12 * t + 16) - 1))) ≤ (12 * t + 16) - 1
          then Ψv5aux (Ψv5 (12 * t + 15)) (12 * t + 16)
              (codeSize .query + codeSize (precChain (3 * t + 2)))
              (precChain (3 * t + 2))
              (Nat.pair 0 (Nat.pair 0
                (out0Val (.prec .query (precChain (3 * t + 2)))
                  (Nat.pair 0 0) ((12 * t + 16) - 1))))
          else 0)
        + Ψv5 (12 * t + 15) (.prec .query (precChain (3 * t + 2)))
          (Nat.pair 0 0)
        + Ψv5aux (Ψv5 (12 * t + 15)) (12 * t + 16)
          (codeSize .query + codeSize (precChain (3 * t + 2))) .query 0
      ≤ 4
    rw [hout0]
    have h00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
    simp only [h00]
    rw [if_pos (by omega : (0 : Nat) ≤ 12 * t + 16 - 1)]
    have hUq : Ψv5aux (Ψv5 (12 * t + 15)) (12 * t + 16)
        (codeSize .query + codeSize (precChain (3 * t + 2))) .query 0 = 1 :=
      rfl
    rw [hUq]
    have hcg0 : Ψv5aux (Ψv5 (12 * t + 15)) (12 * t + 16)
          (codeSize .query + codeSize (precChain (3 * t + 2)))
          (precChain (3 * t + 2)) 0 ≤ 1 := by
      rw [Ψv5aux_eq (12 * t + 15) _ _ _ (by omega)]
      have e : 12 * t + 15 + 1 = 12 * t + 16 := by ring
      rw [e, Ψv5_precChain_eq]
      exact Ψv4_precChain_zero_le _ _
    have hprev : Ψv5 (12 * t + 15)
          (.prec .query (precChain (3 * t + 2))) 0 = 1 := by
      rw [← h00]
      show Ψv5 ((12 * t + 14) + 1) (.prec .query (precChain (3 * t + 2)))
        (Nat.pair 0 0) = 1
      rw [Ψv5_prec_snd0_succ]
      exact Ψv5_query_succ _ _
    rw [hprev]
    omega
  show Ψv5 ((12 * t + 15) + 1)
      (.rfind' (.prec .query (precChain (3 * t + 2)))) (Nat.pair 0 1) ≤ 4
  rw [Ψv5_rfind_eq, hstop]
  show Ψv5aux (Ψv5 (12 * t + 15)) ((12 * t + 15) + 1)
      (codeSize (.prec .query (precChain (3 * t + 2))))
      (.prec .query (precChain (3 * t + 2)))
      (Nat.pair (Nat.pair 0 1).unpair.1 ((Nat.pair 0 1).unpair.2 + 0)) ≤ 4
  simp only [Nat.unpair_pair]
  rw [Ψv5aux_eq (12 * t + 15) _ _ _ (Nat.le_refl _)]
  exact hterm

theorem Ψv5_rfindPrecChain_lt : ∀ t : Nat,
    Ψv5 (3 * (4 * t + 4) + 4)
      (.rfind' (.prec .query (precChain (3 * t + 2)))) (Nat.pair 0 1)
    < altQ (4 * t + 4)
    ∧ clockProd (.rfind' (.prec .query (precChain (3 * t + 2))),
        Nat.pair 0 1) = 3 * (4 * t + 4) + 4 := by
  intro t
  have e : 3 * (4 * t + 4) + 4 = 12 * t + 16 := by ring
  rw [e]
  refine ⟨lt_of_le_of_lt (Ψv5_rfindPrecChain_le t) ?_,
    by have hh := clockProd_rfindPrecPair t; rwa [e] at hh⟩
  have h1 : (81 : Nat) ≤ 3 ^ (4 * t + 4) := by
    calc (81 : Nat) = 3 ^ 4 := by norm_num
      _ ≤ 3 ^ (4 * t + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 := altQ_ge_pow3 (4 * t + 4)
  omega

def nestedRfind : Nat → OCode → OCode
  | 0, c => c
  | δ + 1, c => .rfind' (nestedRfind δ c)

theorem codeSize_nestedRfind : ∀ (δ : Nat) (c : OCode),
    codeSize (nestedRfind δ c) = δ + codeSize c := by
  intro δ
  induction δ with
  | zero => intro c; simp [nestedRfind]
  | succ δ ih =>
    intro c
    show codeSize (.rfind' (nestedRfind δ c)) = δ + 1 + codeSize c
    simp only [codeSize, ih]
    omega

theorem nestedRfind_eval_zero : ∀ (δ F : Nat), 1 ≤ F →
    ∃ q, OEvalnQ (fun _ => false) F (nestedRfind δ (precChain 1)) 0
      = some (0, q) := by
  intro δ
  induction δ with
  | zero =>
    intro F hF
    exact ⟨1, precChain_eval_pair0 1 F hF⟩
  | succ δ ih =>
    intro F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    obtain ⟨q, hq⟩ := ih (F' + 1) (by omega)
    refine ⟨q, ?_⟩
    have hun0 : (0 : Nat).unpair = (0, 0) := by
      have h00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
      rw [← h00]
      exact Nat.unpair_pair 0 0
    show OEvalnQ (fun _ => false) (F' + 1)
        (.rfind' (nestedRfind δ (precChain 1))) 0 = some (0, q)
    have h00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
    simp [OEvalnQ, hun0, h00, hq]

theorem Ψv5_nestedRfind_le_one : ∀ (F δ : Nat),
    Ψv5 F (nestedRfind δ (precChain 1)) 0 ≤ 1 := by
  intro F δ
  induction δ generalizing F with
  | zero =>
    show Ψv5 F (precChain 1) 0 ≤ 1
    rw [Ψv5_precChain_eq]
    exact Ψv4_precChain_zero_le 1 F
  | succ δ ih =>
    cases F with
    | zero => exact Nat.zero_le _
    | succ F =>
      have hun0 : (0 : Nat).unpair = (0, 0) := by
        have h00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
        rw [← h00]
        exact Nat.unpair_pair 0 0
      have hstop : stopIdx (nestedRfind δ (precChain 1)) 0 (F + 1) = 0 := by
        obtain ⟨q, hq⟩ := nestedRfind_eval_zero (δ + 1) (F + 1) (by omega)
        have hh := stopIdx_of_eval (nestedRfind δ (precChain 1)) 0 0 q (F + 1) hq
        rwa [hun0] at hh
      show Ψv5 (F + 1) (.rfind' (nestedRfind δ (precChain 1))) 0 ≤ 1
      rw [Ψv5_rfind_eq, hstop]
      show Ψv5aux (Ψv5 F) (F + 1) (codeSize (nestedRfind δ (precChain 1)))
          (nestedRfind δ (precChain 1))
          (Nat.pair (0 : Nat).unpair.1 ((0 : Nat).unpair.2 + 0)) ≤ 1
      simp only [hun0]
      rw [Ψv5aux_eq F _ _ _ (Nat.le_refl _)]
      exact ih (F + 1)

theorem Env5aux_nestedRfind_ge : ∀ (prevE : OCode → Nat → Nat → Nat)
    (F d δ B m : Nat), δ + 3 ≤ d →
    (Nat.sqrt F + 1) ^ δ
      ≤ Env5aux prevE F d (nestedRfind δ (precChain 1)) B m := by
  intro prevE F d δ
  induction δ generalizing d with
  | zero =>
    intro B m _
    obtain ⟨d'', rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
    show (Nat.sqrt F + 1) ^ 0
      ≤ (m + 1) * (Env5aux prevE F (d'' + 2) .query
            (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
          + Env5aux prevE F (d'' + 2) .query
            (F - 1) (Nat.sqrt (F - 1)))
        + EBSumOfC (fun j => prevE (.prec .query .query) B j) (m - 1)
    have hq1 : Env5aux prevE F (d'' + 2) .query
        (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)) = 1 := rfl
    have hq2 : Env5aux prevE F (d'' + 2) .query
        (F - 1) (Nat.sqrt (F - 1)) = 1 := rfl
    rw [hq1, hq2, pow_zero]
    omega
  | succ δ ih =>
    intro B m hd
    obtain ⟨d'', rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    show (Nat.sqrt F + 1) ^ (δ + 1)
      ≤ (Nat.sqrt F + 1)
        * Env5aux prevE F d'' (nestedRfind δ (precChain 1))
          ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) (m + Nat.sqrt F)
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (ih _ _ _ (by omega))

theorem Env5_nestedRfind_ge : ∀ (F δ B m : Nat), 1 ≤ F →
    (Nat.sqrt (F - 1) + 1) ^ δ
      ≤ Env5 F (nestedRfind δ (precChain 1)) B m := by
  intro F δ B m hF
  obtain ⟨F', rfl⟩ : ∃ k, F = k + 1 := ⟨F - 1, by omega⟩
  show (Nat.sqrt (F' + 1 - 1) + 1) ^ δ
    ≤ Env5aux (fun c B m => Env5 F' c B m) (F' + 1)
      (codeSize (nestedRfind δ (precChain 1)))
      (nestedRfind δ (precChain 1)) B m
  refine le_trans ?_
    (Env5aux_nestedRfind_ge _ (F' + 1)
      (codeSize (nestedRfind δ (precChain 1))) δ B m ?_)
  · exact Nat.pow_le_pow_left (by
      rw [show F' + 1 - 1 = F' by omega]
      have hh := Nat.sqrt_le_sqrt (by omega : F' ≤ F' + 1)
      omega) δ
  · rw [codeSize_nestedRfind]
    have hh : codeSize (precChain 1) = 3 := by
      have h1 := codeSize_precChain 1
      omega
    omega

theorem Env5_nestedRfind_clock_ge : ∀ d : Nat, 2 ≤ d →
    altQ d ≤ Env5 (3 * d + 4) (nestedRfind (3 * d + 1) (precChain 1)) 0 0 := by
  intro d hd
  have hδ := Env5_nestedRfind_ge (3 * d + 4) (3 * d + 1) 0 0 (by omega)
  have hsqrt : (3 : Nat) ≤ Nat.sqrt (3 * d + 4 - 1) :=
    Nat.le_sqrt.mpr (by omega)
  have hlt : altQ d < Env5 (3 * d + 4) (nestedRfind (3 * d + 1) (precChain 1))
      0 0 := by
    calc altQ d < 3 ^ (d + 1) := altQ_lt_pow3_succ _
      _ ≤ 4 ^ (d + 1) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 4 ^ (3 * d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ (Nat.sqrt (3 * d + 4 - 1) + 1) ^ (3 * d + 1) :=
          Nat.pow_le_pow_left (by omega) _
      _ ≤ Env5 (3 * d + 4) (nestedRfind (3 * d + 1) (precChain 1)) 0 0 := hδ
  exact le_of_lt hlt

theorem Ψv5_nestedRfind_clock_lt : ∀ d : Nat, 2 ≤ d →
    Ψv5 (3 * d + 4) (nestedRfind (3 * d + 1) (precChain 1)) 0 < altQ d
    ∧ clockProd (nestedRfind (3 * d + 1) (precChain 1), 0) = 3 * d + 4 := by
  intro d hd
  have hle := Ψv5_nestedRfind_le_one (3 * d + 4) (3 * d + 1)
  have h9 : (9 : Nat) ≤ 3 ^ d := by
    calc (9 : Nat) = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have h2 := altQ_ge_pow3 d
  have hclock : clockProd (nestedRfind (3 * d + 1) (precChain 1), 0)
      = 3 * d + 4 := by
    show codeSize (nestedRfind (3 * d + 1) (precChain 1)) * (0 + 1) = 3 * d + 4
    rw [codeSize_nestedRfind]
    have hh : codeSize (precChain 1) = 3 := by
      have h1 := codeSize_precChain 1
      omega
    omega
  exact ⟨by omega, hclock⟩

def EnvBase (F B : Nat) : Nat :=
  (B + F + 2) * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)

def EnvX (F B : Nat) : Nat :=
  4 * EnvBase F B * (F + 2) * (B + F + 2)

def EnvY (F B : Nat) : Nat :=
  EnvX F B * (Nat.sqrt F + 1)

theorem EnvBase_pos : ∀ F B : Nat, 0 < EnvBase F B := by
  intro F B
  unfold EnvBase
  positivity

theorem EnvBase_ge_pow : ∀ F B : Nat, 2 ^ (Nat.sqrt B + F) ≤ EnvBase F B := by
  intro F B
  unfold EnvBase
  exact Nat.le_mul_of_pos_left _ (by positivity)

theorem EnvBase_ge_mid : ∀ F B : Nat,
    Nat.sqrt B + Nat.sqrt F + 1 ≤ EnvBase F B := by
  intro F B
  unfold EnvBase
  refine le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < B + F + 2)) ?_
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))

theorem EnvBase_ge_lin : ∀ F B : Nat, B + F + 2 ≤ EnvBase F B := by
  intro F B
  unfold EnvBase
  refine le_trans (Nat.le_mul_of_pos_right _
    (by omega : (0 : Nat) < Nat.sqrt B + Nat.sqrt F + 1)) ?_
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))

theorem EnvBase_mono : ∀ {F1 F2 B1 B2 : Nat}, F1 ≤ F2 → B1 ≤ B2 →
    EnvBase F1 B1 ≤ EnvBase F2 B2 := by
  intro F1 F2 B1 B2 hF hB
  unfold EnvBase
  refine Nat.mul_le_mul (Nat.mul_le_mul (by omega) ?_) ?_
  · have h1 := Nat.sqrt_le_sqrt hB
    have h2 := Nat.sqrt_le_sqrt hF
    omega
  · exact Nat.pow_le_pow_right (by norm_num) (by
      have h1 := Nat.sqrt_le_sqrt hB
      omega)

theorem EnvX_ge_base : ∀ F B : Nat, EnvBase F B ≤ EnvX F B := by
  intro F B
  unfold EnvX
  calc EnvBase F B ≤ 4 * EnvBase F B :=
        Nat.le_mul_of_pos_left _ (by norm_num)
    _ ≤ (4 * EnvBase F B) * (F + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ ((4 * EnvBase F B) * (F + 2)) * (B + F + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)

theorem EnvX_ge_four : ∀ F B : Nat, 4 ≤ EnvX F B := by
  intro F B
  unfold EnvX
  have h1 : (1 : Nat) ≤ EnvBase F B := EnvBase_pos F B
  calc (4 : Nat) ≤ 4 * EnvBase F B := by
        conv_lhs => rw [← mul_one 4]
        exact Nat.mul_le_mul_left 4 h1
    _ ≤ (4 * EnvBase F B) * (F + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ ((4 * EnvBase F B) * (F + 2)) * (B + F + 2) :=
        Nat.le_mul_of_pos_right _ (by omega)

theorem EnvY_ge_X : ∀ F B : Nat, EnvX F B ≤ EnvY F B := by
  intro F B
  unfold EnvY
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem EnvY_ge_four : ∀ F B : Nat, 4 ≤ EnvY F B :=
  fun F B => le_trans (EnvX_ge_four F B) (EnvY_ge_X F B)

theorem EnvY_ge_base : ∀ F B : Nat, EnvBase F B ≤ EnvY F B :=
  fun F B => le_trans (EnvX_ge_base F B) (EnvY_ge_X F B)

theorem EnvY_mono : ∀ {F1 F2 B1 B2 : Nat}, F1 ≤ F2 → B1 ≤ B2 →
    EnvY F1 B1 ≤ EnvY F2 B2 := by
  intro F1 F2 B1 B2 hF hB
  unfold EnvY EnvX
  refine Nat.mul_le_mul ?_ ?_
  · refine Nat.mul_le_mul ?_ ?_
    · exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl
        (EnvBase_mono hF hB)) (by omega)
    · omega
  · have hh := Nat.sqrt_le_sqrt hF
    omega

theorem sqrt_sq_le : ∀ (S B : Nat), B ≤ S * S → Nat.sqrt B ≤ S := by
  intro S B hB
  by_contra h
  have h1 : S < Nat.sqrt B := Nat.lt_of_not_le h
  have h2 : (S + 1) * (S + 1) ≤ Nat.sqrt B * Nat.sqrt B :=
    Nat.mul_le_mul h1 h1
  have h3 := Nat.sqrt_le B
  have hexp : (S + 1) * (S + 1) = S * S + (2 * S + 1) := by ring
  omega

theorem sqrt_add_le : ∀ B F : Nat,
    Nat.sqrt (B + F) ≤ Nat.sqrt B + Nat.sqrt F + 1 := by
  intro B F
  apply sqrt_sq_le
  have hB : B < (Nat.sqrt B + 1) * (Nat.sqrt B + 1) := by
    by_contra h
    have hle : Nat.sqrt B + 1 ≤ Nat.sqrt B :=
      Nat.le_sqrt.mpr (by omega)
    omega
  have hF : F < (Nat.sqrt F + 1) * (Nat.sqrt F + 1) := by
    by_contra h
    have hle : Nat.sqrt F + 1 ≤ Nat.sqrt F :=
      Nat.le_sqrt.mpr (by omega)
    omega
  have hexp : (Nat.sqrt B + Nat.sqrt F + 1) * (Nat.sqrt B + Nat.sqrt F + 1) + 1
      = (Nat.sqrt B + 1) * (Nat.sqrt B + 1)
        + (Nat.sqrt F + 1) * (Nat.sqrt F + 1)
        + 2 * Nat.sqrt B * Nat.sqrt F := by ring
  omega

theorem EnvY_ge_sqrtBF : ∀ F B : Nat, Nat.sqrt B + F + 1 ≤ EnvY F B := by
  intro F B
  have hpow : Nat.sqrt B + F + 1 ≤ 2 ^ (Nat.sqrt B + F) := by
    have hh : Nat.sqrt B + F < 2 ^ (Nat.sqrt B + F) := Nat.lt_two_pow_self
    omega
  have hstep : Nat.sqrt B + F + 1
      ≤ (Nat.sqrt B + Nat.sqrt F + 1) * (F + 2) := by
    have e : (Nat.sqrt B + Nat.sqrt F + 1) * (F + 2)
        = Nat.sqrt B * F + Nat.sqrt F * F + 2 * Nat.sqrt B
          + 2 * Nat.sqrt F + F + 2 := by ring
    have hFF : Nat.sqrt F ≤ Nat.sqrt F * F ∨ F = 0 := by
      by_cases hF0 : F = 0
      · exact Or.inr hF0
      · exact Or.inl (Nat.le_mul_of_pos_right _ (by omega))
    omega
  refine le_trans hstep ?_
  calc (Nat.sqrt B + Nat.sqrt F + 1) * (F + 2)
      ≤ EnvBase F B * (F + 2) :=
        Nat.mul_le_mul_right _ (EnvBase_ge_mid F B)
    _ ≤ EnvX F B := by
        unfold EnvX
        calc EnvBase F B * (F + 2) ≤ (4 * EnvBase F B) * (F + 2) :=
              Nat.mul_le_mul_right _
                (Nat.le_mul_of_pos_left _ (by norm_num))
          _ ≤ ((4 * EnvBase F B) * (F + 2)) * (B + F + 2) :=
              Nat.le_mul_of_pos_right _ (by omega : (0 : Nat) < B + F + 2)
    _ ≤ EnvY F B := EnvY_ge_X F B

theorem EnvY_ge_Fm : ∀ F B m : Nat, m ≤ Nat.sqrt B + F → F + m + 1 ≤ EnvY F B := by
  intro F B m hm
  have hsqrtB : Nat.sqrt B ≤ B := Nat.sqrt_le_self B
  have h1 : F + m + 1 ≤ 2 * (B + F + 2) := by omega
  refine le_trans h1 ?_
  calc 2 * (B + F + 2) ≤ 4 * (B + F + 2) :=
        Nat.mul_le_mul_right _ (by norm_num)
    _ ≤ (4 * EnvBase F B) * (F + 2) * (B + F + 2) := by
        calc (4 : Nat) * (B + F + 2) ≤ (4 * EnvBase F B) * (B + F + 2) := by
              have hbase : (1 : Nat) ≤ EnvBase F B := EnvBase_pos F B
              exact Nat.mul_le_mul_right _ (by omega)
          _ ≤ ((4 * EnvBase F B) * (F + 2)) * (B + F + 2) :=
              Nat.mul_le_mul_right _
                (Nat.le_mul_of_pos_right _ (by omega : (0 : Nat) < F + 2))
    _ ≤ EnvY F B := by
        unfold EnvY EnvX
        exact Nat.le_mul_of_pos_right _ (by omega)

theorem EnvY_reset_comp : ∀ F B : Nat, EnvY F (F - 1) ≤ EnvY F B ^ 8 := by
  intro F B
  have h4 : (4 : Nat) ≤ EnvY F B := EnvY_ge_four F B
  have hA : (F - 1) + F + 2 ≤ EnvY F B := by
    have hsqrtB : Nat.sqrt B ≤ B := Nat.sqrt_le_self B
    have h1 : (F - 1) + F + 2 ≤ 2 * (B + F + 2) := by omega
    refine le_trans h1 ?_
    calc 2 * (B + F + 2) ≤ 4 * (B + F + 2) :=
          Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ EnvY F B := by
          unfold EnvY EnvX
          calc 4 * (B + F + 2) ≤ (4 * EnvBase F B) * (B + F + 2) := by
                have hbase : (1 : Nat) ≤ EnvBase F B := EnvBase_pos F B
                exact Nat.mul_le_mul_right _ (by omega)
            _ ≤ ((4 * EnvBase F B) * (F + 2)) * (B + F + 2) :=
                Nat.mul_le_mul_right _
                  (Nat.le_mul_of_pos_right _ (by omega : (0 : Nat) < F + 2))
            _ ≤ (((4 * EnvBase F B) * (F + 2)) * (B + F + 2))
                * (Nat.sqrt F + 1) :=
                Nat.le_mul_of_pos_right _ (by omega)
  have hBfac : Nat.sqrt (F - 1) + Nat.sqrt F + 1 ≤ EnvY F B := by
    have h1 : Nat.sqrt (F - 1) ≤ Nat.sqrt B + Nat.sqrt F + 1 := by
      refine le_trans (Nat.sqrt_le_sqrt (by omega : F - 1 ≤ B + F)) ?_
      exact sqrt_add_le B F
    have h2 : 2 * (Nat.sqrt B + Nat.sqrt F + 1) ≤ EnvY F B := by
      calc 2 * (Nat.sqrt B + Nat.sqrt F + 1)
          ≤ 4 * (Nat.sqrt B + Nat.sqrt F + 1) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ 4 * EnvBase F B := Nat.mul_le_mul_left 4 (EnvBase_ge_mid F B)
        _ ≤ EnvY F B := by
            unfold EnvY EnvX
            calc (4 : Nat) * EnvBase F B
                ≤ ((4 * EnvBase F B) * (F + 2)) * (B + F + 2) := by
                  refine le_trans
                    (Nat.le_mul_of_pos_right _ (by omega : (0 : Nat) < F + 2)) ?_
                  exact Nat.le_mul_of_pos_right _ (by omega : (0 : Nat) < B + F + 2)
              _ ≤ (((4 * EnvBase F B) * (F + 2)) * (B + F + 2))
                  * (Nat.sqrt F + 1) :=
                  Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hC : 2 ^ (Nat.sqrt (F - 1) + F) ≤ EnvY F B ^ 2 := by
    have h1 : Nat.sqrt (F - 1) ≤ Nat.sqrt B + Nat.sqrt F + 1 := by
      refine le_trans (Nat.sqrt_le_sqrt (by omega : F - 1 ≤ B + F)) ?_
      exact sqrt_add_le B F
    have h2 : (2 : Nat) ^ (Nat.sqrt B + F) ≤ EnvBase F B := EnvBase_ge_pow F B
    have h3 : (2 : Nat) ^ (Nat.sqrt F + 1) ≤ EnvBase F B := by
      have hh := Nat.sqrt_le_self F
      calc (2 : Nat) ^ (Nat.sqrt F + 1)
          ≤ 2 ^ (Nat.sqrt B + F + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 * 2 ^ (Nat.sqrt B + F) := by rw [pow_succ']
        _ ≤ (B + F + 2) * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F) := by
            refine Nat.mul_le_mul_right _ ?_
            calc (2 : Nat) ≤ 2 * 1 := by norm_num
              _ ≤ (B + F + 2) * (Nat.sqrt B + Nat.sqrt F + 1) :=
                  Nat.mul_le_mul (by omega) (by omega)
        _ = EnvBase F B := rfl
    calc 2 ^ (Nat.sqrt (F - 1) + F)
        ≤ 2 ^ (Nat.sqrt B + F) * 2 ^ (Nat.sqrt F + 1) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ EnvBase F B * EnvBase F B := Nat.mul_le_mul h2 h3
      _ ≤ EnvY F B * EnvY F B :=
          Nat.mul_le_mul (EnvY_ge_base F B) (EnvY_ge_base F B)
      _ = EnvY F B ^ 2 := by rw [pow_two]
  have hEnvBase : EnvBase F (F - 1) ≤ EnvY F B ^ 4 := by
    unfold EnvBase
    calc ((F - 1) + F + 2) * (Nat.sqrt (F - 1) + Nat.sqrt F + 1)
          * 2 ^ (Nat.sqrt (F - 1) + F)
        ≤ (EnvY F B * EnvY F B) * 2 ^ (Nat.sqrt (F - 1) + F) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hA hBfac)
      _ ≤ (EnvY F B * EnvY F B) * (EnvY F B ^ 2) :=
          Nat.mul_le_mul_left _ hC
      _ = EnvY F B ^ 4 := by ring
  have hF2 : (F + 2 : Nat) ≤ EnvY F B := by
    refine le_trans ?_ (EnvY_ge_X F B)
    unfold EnvX
    calc (F + 2 : Nat) ≤ (4 * EnvBase F B) * (F + 2) :=
          Nat.le_mul_of_pos_left _
            (Nat.mul_pos (by norm_num) (EnvBase_pos F B))
      _ ≤ ((4 * EnvBase F B) * (F + 2)) * (B + F + 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
  have hsqrtF1 : Nat.sqrt F + 1 ≤ EnvY F B := by
    refine le_trans ?_ (EnvY_ge_X F B)
    refine le_trans (by omega : Nat.sqrt F + 1 ≤ Nat.sqrt B + Nat.sqrt F + 1) ?_
    refine le_trans (EnvBase_ge_mid F B) ?_
    unfold EnvX
    calc EnvBase F B ≤ 4 * EnvBase F B :=
          Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ (4 * EnvBase F B) * (F + 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ ((4 * EnvBase F B) * (F + 2)) * (B + F + 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
  unfold EnvY EnvX at *
  calc 4 * EnvBase F (F - 1) * (F + 2) * ((F - 1) + F + 2)
        * (Nat.sqrt F + 1)
      ≤ EnvY F B * (EnvY F B ^ 4) * EnvY F B * EnvY F B * EnvY F B := by
        refine Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_) ?_
        · exact h4
        · exact hEnvBase
        · exact hF2
        · exact hA
        · exact hsqrtF1
    _ = EnvY F B ^ 8 := by ring

/- ZOOM: visited-envelope stratum with joint invariant
through Env5 resets. `EnvPrec_mono_budgets` +
sharper `EnvPrec_le_pow2` ((m+1)·2^m via sum identity),
corrected envelope `EnvPrec2` (EnvPrec + (F+m+1)·2^m·U,
matching Env5's snd0 prev term), `Env5_prec_le_EnvPrec2`
(Env5 prec node ≤ EnvPrec2 of its cf/cg budgets at
visited inputs), and `Env5_mono` (fuel/B/m monotonicity
of Env5, via Env5aux_mono). Part 2 (Env5 clock bound +
nested-rfind separation Env5 vs Ψv5) follows. -/

theorem EnvPrec_mono_budgets {Bf Bg Bf' Bg' : Nat}
    (hf : Bf ≤ Bf') (hg : Bg ≤ Bg') :
    ∀ (F m : Nat), EnvPrec Bf Bg F m ≤ EnvPrec Bf' Bg' F m := by
  intro F
  induction F with
  | zero => intro m; exact Nat.zero_le _
  | succ F ihF =>
    intro m
    cases m with
    | zero =>
      show Bf ≤ Bf'
      exact hf
    | succ m =>
      show (m + 2) * (Bf + Bg) + EBSumOfC (fun j => EnvPrec Bf Bg F j) m
        ≤ (m + 2) * (Bf' + Bg') + EBSumOfC (fun j => EnvPrec Bf' Bg' F j) m
      exact Nat.add_le_add
        (Nat.mul_le_mul_left _ (by omega))
        (EBSumOfC_mono_f (fun j => ihF j) m)

theorem EBSumOfC_add_distrib (g h : Nat → Nat) :
    ∀ n, EBSumOfC (fun j => g j + h j) n = EBSumOfC g n + EBSumOfC h n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [EBSumOfC]
    rw [ih]
    omega

theorem EBSumOfC_mul_right (g : Nat → Nat) (U : Nat) :
    ∀ n, EBSumOfC (fun j => g j * U) n = EBSumOfC g n * U := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [EBSumOfC]
    rw [ih]
    ring

theorem EBSumOfC_lin_pow_le : ∀ (F m : Nat),
    EBSumOfC (fun j => (F + j + 1) * 2 ^ j) m ≤ (F + m + 2) * 2 ^ (m + 1) := by
  intro F m
  induction m with
  | zero =>
    show (F + 0 + 1) * 2 ^ 0 ≤ (F + 0 + 2) * 2 ^ (0 + 1)
    omega
  | succ m ih =>
    show EBSumOfC (fun j => (F + j + 1) * 2 ^ j) m
        + (F + (m + 1) + 1) * 2 ^ (m + 1)
      ≤ (F + (m + 1) + 2) * 2 ^ (m + 1 + 1)
    have e : (2 : Nat) ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by
      rw [pow_succ]; ring
    rw [e]
    have h2 : (F + (m + 1) + 1) * 2 ^ (m + 1)
        ≤ (F + m + 2) * 2 ^ (m + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    calc EBSumOfC (fun j => (F + j + 1) * 2 ^ j) m
          + (F + (m + 1) + 1) * 2 ^ (m + 1)
        ≤ (F + m + 2) * 2 ^ (m + 1) + (F + m + 2) * 2 ^ (m + 1) := by omega
      _ = (F + m + 2) * (2 * 2 ^ (m + 1)) := by ring
      _ ≤ (F + (m + 1) + 2) * (2 * 2 ^ (m + 1)) :=
          Nat.mul_le_mul_right _ (by omega)

theorem EBSumOfC_succ_mul_pow : ∀ m,
    EBSumOfC (fun j => (j + 1) * 2 ^ j) m = m * 2 ^ (m + 1) + 1 := by
  intro m
  induction m with
  | zero => norm_num [EBSumOfC]
  | succ m ih =>
    show EBSumOfC (fun j => (j + 1) * 2 ^ j) m + (m + 1 + 1) * 2 ^ (m + 1)
      = (m + 1) * 2 ^ (m + 1 + 1) + 1
    rw [ih, pow_succ]
    ring

theorem EnvPrec_le_pow2 : ∀ (Bf Bg F m : Nat),
    EnvPrec Bf Bg F m ≤ (m + 1) * 2 ^ m * (Bf + Bg) := by
  intro Bf Bg F
  induction F with
  | zero => intro m; exact Nat.zero_le _
  | succ F ihF =>
    intro m
    cases m with
    | zero =>
      show Bf ≤ (0 + 1) * 2 ^ 0 * (Bf + Bg)
      omega
    | succ m =>
      show (m + 2) * (Bf + Bg) + EBSumOfC (fun j => EnvPrec Bf Bg F j) m
        ≤ (m + 1 + 1) * 2 ^ (m + 1) * (Bf + Bg)
      have hsum : EBSumOfC (fun j => EnvPrec Bf Bg F j) m
          ≤ EBSumOfC (fun j => (j + 1) * 2 ^ j * (Bf + Bg)) m :=
        EBSumOfC_mono_f (fun j => ihF j) m
      rw [EBSumOfC_mul_right, EBSumOfC_succ_mul_pow] at hsum
      have hcoef : (m + 2) + (m * 2 ^ (m + 1) + 1)
          ≤ (m + 2) * 2 ^ (m + 1) := by
        have e : (m + 2) * 2 ^ (m + 1) = m * 2 ^ (m + 1) + 2 * 2 ^ (m + 1) := by
          rw [pow_succ]; ring
        have h2m : m + 3 ≤ 2 * 2 ^ (m + 1) := by
          have hh : m + 2 < 2 ^ (m + 2) := Nat.lt_two_pow_self
          rw [pow_succ] at hh
          omega
        omega
      calc (m + 2) * (Bf + Bg)
            + EBSumOfC (fun j => EnvPrec Bf Bg F j) m
          ≤ (m + 2) * (Bf + Bg) + (m * 2 ^ (m + 1) + 1) * (Bf + Bg) := by
            exact Nat.add_le_add_left hsum _
        _ = ((m + 2) + (m * 2 ^ (m + 1) + 1)) * (Bf + Bg) := by ring
        _ ≤ ((m + 2) * 2 ^ (m + 1)) * (Bf + Bg) :=
            Nat.mul_le_mul_right _ hcoef

def EnvPrec2 (Bf Bg F m : Nat) : Nat :=
  EnvPrec Bf Bg F m + (F + m + 1) * 2 ^ m * (Bf + Bg)

theorem EnvPrec2_mono_budgets {Bf Bg Bf' Bg' : Nat}
    (hf : Bf ≤ Bf') (hg : Bg ≤ Bg') :
    ∀ (F m : Nat), EnvPrec2 Bf Bg F m ≤ EnvPrec2 Bf' Bg' F m := by
  intro F m
  unfold EnvPrec2
  exact Nat.add_le_add (EnvPrec_mono_budgets hf hg F m)
    (Nat.mul_le_mul_left _ (Nat.add_le_add hf hg))

theorem Env5aux_irrel (prevE : OCode → Nat → Nat → Nat) (F : Nat) :
    ∀ (d e : Nat) (c : OCode) (B m : Nat),
      codeSize c ≤ d → codeSize c ≤ e →
      Env5aux prevE F d c B m = Env5aux prevE F e c B m := by
  intro d
  induction d with
  | zero =>
    intro e c B m hd _
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro e c B m hd he
    cases e with
    | zero =>
      have := codeSize_pos c
      omega
    | succ e =>
      cases c with
      | zero => rfl
      | succ => rfl
      | left => rfl
      | right => rfl
      | query => rfl
      | pair cf cg =>
        show Env5aux prevE F d cf B m + Env5aux prevE F d cg B m
          = Env5aux prevE F e cf B m + Env5aux prevE F e cg B m
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf B m hcf hcfe, ih e cg B m hcg hcge]
      | comp cf cg =>
        show Env5aux prevE F d cg B m
            + Env5aux prevE F d cf (F - 1) (Nat.sqrt (F - 1))
          = Env5aux prevE F e cg B m
            + Env5aux prevE F e cf (F - 1) (Nat.sqrt (F - 1))
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cg B m hcg hcge, ih e cf _ _ hcf hcfe]
      | prec cf cg =>
        show (m + 1) * (Env5aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
            + Env5aux prevE F d cg (F - 1) (Nat.sqrt (F - 1)))
          + EBSumOfC (fun j => prevE (.prec cf cg) B j) (m - 1)
          = (m + 1) * (Env5aux prevE F e cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
            + Env5aux prevE F e cg (F - 1) (Nat.sqrt (F - 1)))
          + EBSumOfC (fun j => prevE (.prec cf cg) B j) (m - 1)
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        have hcge : codeSize cg ≤ e := by simp only [codeSize] at he; omega
        rw [ih e cf _ _ hcf hcfe, ih e cg _ _ hcg hcge]
      | rfind' cf =>
        have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
        have hcfe : codeSize cf ≤ e := by simp only [codeSize] at he; omega
        show (Nat.sqrt F + 1) * Env5aux prevE F d cf
            ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) (m + Nat.sqrt F)
          = (Nat.sqrt F + 1) * Env5aux prevE F e cf
            ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) (m + Nat.sqrt F)
        rw [ih e cf _ _ hcf hcfe]

theorem Env5aux_eq (F d : Nat) (c : OCode) (B m : Nat)
    (h : codeSize c ≤ d) :
    Env5aux (fun c B m => Env5 F c B m) (F + 1) d c B m
      = Env5 (F + 1) c B m :=
  Env5aux_irrel _ (F + 1) d (codeSize c) c B m h (Nat.le_refl _)

theorem Env5aux_mono {prevE1 prevE2 : OCode → Nat → Nat → Nat} {F1 F2 : Nat}
    (hF : F1 ≤ F2)
    (hp : ∀ c B m B' m', B ≤ B' → m ≤ m' → prevE1 c B m ≤ prevE2 c B' m') :
    ∀ (d : Nat) (c : OCode) (B m B' m' : Nat), B ≤ B' → m ≤ m' →
      Env5aux prevE1 F1 d c B m ≤ Env5aux prevE2 F2 d c B' m' := by
  intro d
  induction d with
  | zero =>
    intro c B m B' m' _ _
    exact le_refl _
  | succ d ih =>
    intro c B m B' m' hB hm
    cases c with
    | zero => exact le_refl _
    | succ => exact le_refl _
    | left => exact le_refl _
    | right => exact le_refl _
    | query => exact le_refl _
    | pair cf cg =>
      exact Nat.add_le_add (ih cf B m B' m' hB hm) (ih cg B m B' m' hB hm)
    | comp cf cg =>
      exact Nat.add_le_add (ih cg B m B' m' hB hm)
        (ih cf _ _ _ _ (by omega) (Nat.sqrt_le_sqrt (by omega)))
    | prec cf cg =>
      refine Nat.add_le_add ?_ ?_
      · exact Nat.mul_le_mul (by omega)
          (Nat.add_le_add
            (ih cf _ _ _ _ (Nat.sqrt_le_sqrt hB)
              (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt hB)))
            (ih cg _ _ _ _ (by omega) (Nat.sqrt_le_sqrt (by omega))))
      · refine le_trans (EBSumOfC_mono_f_le (fun j hj =>
          hp _ B j B' j hB le_rfl)
          (n := m - 1)) ?_
        exact EBSumOfC_mono_B (by omega)
    | rfind' cf =>
      refine Nat.mul_le_mul ?_ ?_
      · have hh := Nat.sqrt_le_sqrt hF
        omega
      · refine ih cf _ _ _ _ ?_ ?_
        · have h1 := Nat.sqrt_le_sqrt hB
          have h2 := Nat.sqrt_le_sqrt hF
          exact Nat.pow_le_pow_left (by omega) 2
        · have h2 := Nat.sqrt_le_sqrt hF
          omega

theorem Env5_mono : ∀ (F2 F1 : Nat) (c : OCode) (B m B' m' : Nat),
    F1 ≤ F2 → B ≤ B' → m ≤ m' → Env5 F1 c B m ≤ Env5 F2 c B' m' := by
  intro F2
  induction F2 with
  | zero =>
    intro F1 c B m B' m' hF _ _
    have : F1 = 0 := by omega
    subst this
    exact Nat.zero_le _
  | succ F2 ihF2 =>
    intro F1 c B m B' m' hF hB hm
    cases F1 with
    | zero => exact Nat.zero_le _
    | succ F1 =>
      exact Env5aux_mono (F1 := F1 + 1) (F2 := F2 + 1) (by omega)
        (fun c B m B' m' h1 h2 => ihF2 F1 c B m B' m' (by omega) h1 h2)
        (codeSize c) c B m B' m' hB hm

theorem Env5_prec_le_EnvPrec2 : ∀ (F : Nat) (cf cg : OCode) (B m : Nat),
    Env5 F (.prec cf cg) B m
      ≤ EnvPrec2 (Env5 F cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)))
          (Env5 F cg (F - 1) (Nat.sqrt (F - 1))) F m := by
  intro F
  induction F with
  | zero =>
    intro cf cg B m
    exact Nat.zero_le _
  | succ F ihF =>
    intro cf cg B m
    have hBf : Env5 F cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
        ≤ Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)) :=
      Env5_mono (F + 1) F cf _ _ _ _ (by omega) le_rfl le_rfl
    have hBg : Env5 F cg (F - 1) (Nat.sqrt (F - 1))
        ≤ Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)) :=
      Env5_mono (F + 1) F cg _ _ _ _ (by omega) (by omega)
        (Nat.sqrt_le_sqrt (by omega))
    have h5eq : Env5 (F + 1) (.prec cf cg) B m
        = (m + 1) * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
            + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
          + EBSumOfC (fun j => Env5 F (.prec cf cg) B j) (m - 1) := by
      show Env5aux (fun c B m => Env5 F c B m) (F + 1)
          (codeSize (.prec cf cg)) (.prec cf cg) B m = _
      have hsz : codeSize (.prec cf cg) = (codeSize cf + codeSize cg) + 1 := by
        simp only [codeSize]; omega
      rw [hsz]
      show (m + 1) * (Env5aux (fun c B m => Env5 F c B m) (F + 1)
              (codeSize cf + codeSize cg) cf
              (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
            + Env5aux (fun c B m => Env5 F c B m) (F + 1)
              (codeSize cf + codeSize cg) cg
              ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
          + EBSumOfC (fun j => Env5 F (.prec cf cg) B j) (m - 1) = _
      rw [Env5aux_eq F (codeSize cf + codeSize cg) cf (Nat.sqrt B)
          (Nat.sqrt (Nat.sqrt B)) (by omega),
        Env5aux_eq F (codeSize cf + codeSize cg) cg ((F + 1) - 1)
          (Nat.sqrt ((F + 1) - 1)) (by omega)]
    rw [h5eq]
    cases m with
    | zero =>
      have ih0 : Env5 F (.prec cf cg) B 0
          ≤ EnvPrec2 (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)))
              (Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1))) F 0 :=
        le_trans (ihF cf cg B 0) (EnvPrec2_mono_budgets hBf hBg F 0)
      have ih0' : Env5 F (.prec cf cg) B 0
          ≤ Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
            + (F + 1)
              * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
                + Env5 (F + 1) cg ((F + 1) - 1)
                  (Nat.sqrt ((F + 1) - 1))) := by
        refine le_trans ih0 ?_
        cases F with
        | zero => simp [EnvPrec2, EnvPrec]
        | succ F => simp [EnvPrec2, EnvPrec]
      have hE : EBSumOfC (fun j => Env5 F (.prec cf cg) B j) (0 - 1)
          = Env5 F (.prec cf cg) B 0 := rfl
      rw [hE]
      have hRHS : EnvPrec2 (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)))
            (Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1))) (F + 1) 0
          = Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
            + (F + 2)
              * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
                + Env5 (F + 1) cg ((F + 1) - 1)
                  (Nat.sqrt ((F + 1) - 1))) := by
        simp [EnvPrec2, EnvPrec]
      rw [hRHS]
      have h1 : ∀ U : Nat, (0 + 1) * U = U := fun U => by ring
      rw [h1]
      have hcoef : (F + 2)
            * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
          = (F + 1)
            * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
            + (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1))) := by
        ring
      rw [hcoef]
      omega
    | succ m =>
      have hsum : EBSumOfC (fun j => Env5 F (.prec cf cg) B j) m
          ≤ EBSumOfC (fun j => EnvPrec2
              (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)))
              (Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
              F j) m := by
        apply EBSumOfC_mono_f_le
        intro j _
        exact le_trans (ihF cf cg B j) (EnvPrec2_mono_budgets hBf hBg F j)
      have hsum2 : EBSumOfC (fun j => EnvPrec2
            (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)))
            (Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1))) F j) m
          = EBSumOfC (fun j => EnvPrec
              (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)))
              (Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
              F j) m
            + (EBSumOfC (fun j => (F + j + 1) * 2 ^ j) m)
              * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
                + Env5 (F + 1) cg ((F + 1) - 1)
                  (Nat.sqrt ((F + 1) - 1))) := by
        have hfun : (fun j => EnvPrec2
              (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)))
              (Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1))) F j)
            = (fun j => EnvPrec
              (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)))
              (Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1))) F j
              + (F + j + 1) * 2 ^ j
                * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
                  + Env5 (F + 1) cg ((F + 1) - 1)
                    (Nat.sqrt ((F + 1) - 1)))) := rfl
        rw [hfun, EBSumOfC_add_distrib, EBSumOfC_mul_right]
      have hcorr : EBSumOfC (fun j => (F + j + 1) * 2 ^ j) m
            * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
          ≤ (F + m + 2) * 2 ^ (m + 1)
            * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1))) :=
        Nat.mul_le_mul_right _ (EBSumOfC_lin_pow_le F m)
      have h2m : m + 2 ≤ 2 ^ (m + 1) := by
        have hh : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
        omega
      have hE : (m + 2)
            * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
          ≤ 2 ^ (m + 1)
            * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1))) :=
        Nat.mul_le_mul_right _ h2m
      show (m + 1 + 1)
            * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
          + EBSumOfC (fun j => Env5 F (.prec cf cg) B j) m
        ≤ EnvPrec
              (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)))
              (Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
              (F + 1) (m + 1)
            + ((F + 1) + (m + 1) + 1) * 2 ^ (m + 1)
              * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
                + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
      show (m + 1 + 1)
            * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
          + EBSumOfC (fun j => Env5 F (.prec cf cg) B j) m
        ≤ ((m + 1 + 1)
              * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
                + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
            + EBSumOfC (fun j => EnvPrec
              (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)))
              (Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
              F j) m)
          + ((F + 1) + (m + 1) + 1) * 2 ^ (m + 1)
            * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
      rw [hsum2] at hsum
      have hcoef2 : ((F + 1) + (m + 1) + 1) * 2 ^ (m + 1)
            * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
          = (F + m + 2) * 2 ^ (m + 1)
            * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
            + 2 ^ (m + 1)
            * (Env5 (F + 1) cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5 (F + 1) cg ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1))) := by
        ring
      rw [hcoef2]
      omega

theorem EnvY_reset_rfind : ∀ (F B m : Nat), m ≤ Nat.sqrt B + F →
    EnvY F ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) ≤ EnvY F B ^ 9 := by
  intro F B m hm
  have hsqrtB : Nat.sqrt B ≤ B := Nat.sqrt_le_self B
  have hsqrtF : Nat.sqrt F ≤ F := Nat.sqrt_le_self F
  have hBv1 : (Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2 + F + 2 ≤ EnvY F B := by
    have hbase : Nat.sqrt B + m + Nat.sqrt F + 1
        ≤ 2 * (Nat.sqrt B + Nat.sqrt F + 1) * (F + 2) := by
      have e : (Nat.sqrt B + Nat.sqrt F + 1) * (F + 2)
          = Nat.sqrt B * F + Nat.sqrt F * F + 2 * Nat.sqrt B
            + 2 * Nat.sqrt F + F + 2 := by ring
      have e2 : 2 * (Nat.sqrt B + Nat.sqrt F + 1) * (F + 2)
          = 2 * ((Nat.sqrt B + Nat.sqrt F + 1) * (F + 2)) := by ring
      rw [e2]
      omega
    have hpow1 : (Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2
        ≤ 2 * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)
          * (F + 2) * (B + F + 2) := by
      calc (Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2
          ≤ ((Nat.sqrt B + Nat.sqrt F + 1) * (F + 2)) ^ 2 :=
            Nat.pow_le_pow_left (by
              have e : (Nat.sqrt B + Nat.sqrt F + 1) * (F + 2)
                  = Nat.sqrt B * F + Nat.sqrt F * F + 2 * Nat.sqrt B
                    + 2 * Nat.sqrt F + F + 2 := by ring
              omega) 2
        _ = ((Nat.sqrt B + Nat.sqrt F + 1) * (F + 2))
            * ((Nat.sqrt B + Nat.sqrt F + 1) * (F + 2)) := by
            rw [pow_two]
        _ ≤ (2 * 2 ^ (Nat.sqrt B + F) * (B + F + 2))
            * ((Nat.sqrt B + Nat.sqrt F + 1) * (F + 2)) := by
            refine Nat.mul_le_mul_right _ ?_
            calc (Nat.sqrt B + Nat.sqrt F + 1) * (F + 2)
                ≤ (Nat.sqrt B + F + 1) * (F + 2) :=
                  Nat.mul_le_mul_right _ (by omega)
              _ ≤ 2 ^ (Nat.sqrt B + F) * (B + F + 2) :=
                  Nat.mul_le_mul (by
                    have hh : Nat.sqrt B + F < 2 ^ (Nat.sqrt B + F) :=
                      Nat.lt_two_pow_self
                    omega) (by omega)
              _ ≤ 2 * 2 ^ (Nat.sqrt B + F) * (B + F + 2) := by
                  have hpos : (0:Nat) < 2 ^ (Nat.sqrt B + F) * (B + F + 2) := by
                    positivity
                  calc 2 ^ (Nat.sqrt B + F) * (B + F + 2)
                      ≤ 2 * (2 ^ (Nat.sqrt B + F) * (B + F + 2)) :=
                        Nat.le_mul_of_pos_left _ (by norm_num)
                    _ = 2 * 2 ^ (Nat.sqrt B + F) * (B + F + 2) := by ring
        _ = 2 * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)
            * (F + 2) * (B + F + 2) := by ring
    have hF2 : (F + 2 : Nat)
        ≤ 2 * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)
          * (F + 2) * (B + F + 2) := by
      calc (F + 2 : Nat) ≤ 1 * (F + 2) := by norm_num
        _ ≤ (2 * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)
              * (B + F + 2)) * (F + 2) := by
            refine Nat.mul_le_mul_right _ ?_
            have hpos : (0 : Nat)
                < 2 * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)
                  * (B + F + 2) := by positivity
            omega
        _ = 2 * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)
            * (F + 2) * (B + F + 2) := by ring
    have hEnvBase : (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)
        ≤ EnvBase F B := by
      calc (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)
          = 1 * ((Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)) := by ring
        _ ≤ (B + F + 2) * ((Nat.sqrt B + Nat.sqrt F + 1)
            * 2 ^ (Nat.sqrt B + F)) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = EnvBase F B := by unfold EnvBase; ring
    have hYge : 2 * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)
          * (F + 2) * (B + F + 2)
        ≤ EnvY F B := by
      calc 2 * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)
            * (F + 2) * (B + F + 2)
          = 2 * ((Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F))
            * (F + 2) * (B + F + 2) := by ring
        _ ≤ 2 * EnvBase F B * (F + 2) * (B + F + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hEnvBase)
              le_rfl) le_rfl
        _ ≤ 4 * EnvBase F B * (F + 2) * (B + F + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul (by norm_num : (2:Nat) ≤ 4) le_rfl) le_rfl) le_rfl
        _ ≤ EnvY F B := by
            calc 4 * EnvBase F B * (F + 2) * (B + F + 2)
                ≤ (4 * EnvBase F B * (F + 2) * (B + F + 2))
                  * (Nat.sqrt F + 1) :=
                  Nat.le_mul_of_pos_right _ (by omega)
              _ = EnvY F B := rfl
    have h2Y : 2 * (2 * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)
          * (F + 2) * (B + F + 2)) ≤ EnvY F B := by
      calc 2 * (2 * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F)
            * (F + 2) * (B + F + 2))
          = 4 * ((Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F))
            * (F + 2) * (B + F + 2) := by ring
        _ ≤ 4 * EnvBase F B * (F + 2) * (B + F + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hEnvBase)
              le_rfl) le_rfl
        _ ≤ EnvY F B := by
            calc 4 * EnvBase F B * (F + 2) * (B + F + 2)
                ≤ (4 * EnvBase F B * (F + 2) * (B + F + 2))
                  * (Nat.sqrt F + 1) :=
                  Nat.le_mul_of_pos_right _ (by omega)
              _ = EnvY F B := rfl
    omega
  have hBv2 : Nat.sqrt ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) + Nat.sqrt F + 1
      ≤ EnvY F B := by
    have hsq : Nat.sqrt ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
        ≤ Nat.sqrt B + m + Nat.sqrt F + 1 :=
      sqrt_sq_le _ _ (by rw [pow_two])
    have hEnv : (Nat.sqrt B + Nat.sqrt F + 1) * (Nat.sqrt B + F + 1)
        ≤ EnvBase F B := by
      calc (Nat.sqrt B + Nat.sqrt F + 1) * (Nat.sqrt B + F + 1)
          ≤ (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F) := by
            refine Nat.mul_le_mul_left _ ?_
            have hh : Nat.sqrt B + F < 2 ^ (Nat.sqrt B + F) :=
              Nat.lt_two_pow_self
            omega
        _ ≤ (B + F + 2) * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F) := by
            refine Nat.mul_le_mul_right _ ?_
            exact Nat.le_mul_of_pos_left _ (by omega)
        _ = EnvBase F B := rfl
    have hmid : 2 * Nat.sqrt B + F + 2 * Nat.sqrt F + 2
        ≤ 4 * (Nat.sqrt B + Nat.sqrt F + 1) * (Nat.sqrt B + F + 1) := by
      have hBB : Nat.sqrt B ≤ Nat.sqrt B * Nat.sqrt B :=
        (Nat.eq_zero_or_pos (Nat.sqrt B)).elim (fun h => by simp [h])
          (fun h => Nat.le_mul_of_pos_right _ h)
      have hFF : Nat.sqrt F ≤ Nat.sqrt F * F :=
        (Nat.eq_zero_or_pos (Nat.sqrt F)).elim (fun h => by simp [h])
          (fun h => Nat.le_mul_of_pos_right _ (lt_of_lt_of_le h (Nat.sqrt_le_self F)))
      have e : 4 * (Nat.sqrt B + Nat.sqrt F + 1) * (Nat.sqrt B + F + 1)
          = 4 * (Nat.sqrt B * Nat.sqrt B + Nat.sqrt B * F + Nat.sqrt B
            + Nat.sqrt F * Nat.sqrt B + Nat.sqrt F * F + Nat.sqrt F
            + Nat.sqrt B + F + 1) := by ring
      omega
    refine le_trans (by omega : Nat.sqrt ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
        + Nat.sqrt F + 1 ≤ 2 * Nat.sqrt B + F + 2 * Nat.sqrt F + 2) ?_
    refine le_trans hmid ?_
    refine le_trans (b := 4 * EnvBase F B) ?_ ?_
    · calc 4 * (Nat.sqrt B + Nat.sqrt F + 1) * (Nat.sqrt B + F + 1)
          = 4 * ((Nat.sqrt B + Nat.sqrt F + 1) * (Nat.sqrt B + F + 1)) := by ring
        _ ≤ 4 * EnvBase F B := Nat.mul_le_mul_left 4 hEnv
    · calc (4 : Nat) * EnvBase F B
          ≤ ((4 * EnvBase F B) * (F + 2)) * (B + F + 2) * (Nat.sqrt F + 1) := by
            refine le_trans (Nat.le_mul_of_pos_right _ (by omega : (0:Nat) < F + 2)) ?_
            refine le_trans (Nat.le_mul_of_pos_right _ (by omega : (0:Nat) < B + F + 2)) ?_
            exact Nat.le_mul_of_pos_right _ (by omega : (0:Nat) < Nat.sqrt F + 1)
        _ = EnvY F B := rfl
  have hC2 : 2 ^ (Nat.sqrt ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) + F)
      ≤ EnvY F B ^ 3 := by
    have hsq : Nat.sqrt ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
        ≤ Nat.sqrt B + m + Nat.sqrt F + 1 :=
      sqrt_sq_le _ _ (by rw [pow_two])
    have h2F1 : (2 : Nat) ^ (Nat.sqrt F + 1) ≤ EnvBase F B := by
      calc (2 : Nat) ^ (Nat.sqrt F + 1)
          ≤ 2 ^ (Nat.sqrt B + F) * 2 := by
            calc (2 : Nat) ^ (Nat.sqrt F + 1)
                ≤ 2 ^ (Nat.sqrt B + F + 1) :=
                  Nat.pow_le_pow_right (by norm_num) (by
                    have hh := Nat.sqrt_le_self F
                    omega)
              _ = 2 ^ (Nat.sqrt B + F) * 2 := (pow_succ' _ _).trans (mul_comm _ _)
        _ ≤ (B + F + 2) * (Nat.sqrt B + Nat.sqrt F + 1) * 2 ^ (Nat.sqrt B + F) := by
            have h2le : (2:Nat) ≤ (B + F + 2) * (Nat.sqrt B + Nat.sqrt F + 1) := by
              calc (2:Nat) ≤ 2 * 1 := by norm_num
                _ ≤ (B + F + 2) * (Nat.sqrt B + Nat.sqrt F + 1) :=
                    Nat.mul_le_mul (by omega) (by omega)
            calc 2 ^ (Nat.sqrt B + F) * 2
                ≤ 2 ^ (Nat.sqrt B + F)
                  * ((B + F + 2) * (Nat.sqrt B + Nat.sqrt F + 1)) :=
                  Nat.mul_le_mul_left _ h2le
              _ = (B + F + 2) * (Nat.sqrt B + Nat.sqrt F + 1)
                  * 2 ^ (Nat.sqrt B + F) := by ring
        _ = EnvBase F B := rfl
    calc 2 ^ (Nat.sqrt ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) + F)
        ≤ 2 ^ (Nat.sqrt B + F) * 2 ^ (m + Nat.sqrt F + 1) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ EnvBase F B * (EnvBase F B * EnvBase F B) := by
          refine Nat.mul_le_mul (EnvBase_ge_pow F B) ?_
          calc (2 : Nat) ^ (m + Nat.sqrt F + 1)
              ≤ 2 ^ (Nat.sqrt B + F) * 2 ^ (Nat.sqrt F + 1) := by
                rw [← pow_add]
                exact Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ EnvBase F B * EnvBase F B :=
                Nat.mul_le_mul (EnvBase_ge_pow F B) h2F1
      _ = EnvBase F B ^ 3 := by ring
      _ ≤ EnvY F B ^ 3 :=
          Nat.pow_le_pow_left (EnvY_ge_base F B) 3
  have hEnvBaseBv : EnvBase F ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
      ≤ EnvY F B ^ 5 := by
    unfold EnvBase
    calc ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2 + F + 2)
          * (Nat.sqrt ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
            + Nat.sqrt F + 1)
          * 2 ^ (Nat.sqrt ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) + F)
        ≤ (EnvY F B * EnvY F B) * 2 ^ (Nat.sqrt ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) + F) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hBv1 hBv2)
      _ ≤ (EnvY F B * EnvY F B) * (EnvY F B ^ 3) :=
          Nat.mul_le_mul_left _ hC2
      _ = EnvY F B ^ 5 := by ring
  have hF2 : (F + 2 : Nat) ≤ EnvY F B := by
    refine le_trans ?_ (EnvY_ge_X F B)
    unfold EnvX
    calc (F + 2 : Nat) ≤ (4 * EnvBase F B) * (F + 2) :=
          Nat.le_mul_of_pos_left _
            (Nat.mul_pos (by norm_num) (EnvBase_pos F B))
      _ ≤ ((4 * EnvBase F B) * (F + 2)) * (B + F + 2) :=
          Nat.le_mul_of_pos_right _ (by omega)
  have hsqrtF1 : Nat.sqrt F + 1 ≤ EnvY F B := by
    refine le_trans (by omega : Nat.sqrt F + 1 ≤ Nat.sqrt B + Nat.sqrt F + 1) ?_
    exact le_trans (EnvBase_ge_mid F B) (EnvY_ge_base F B)
  have h4 : (4 : Nat) ≤ EnvY F B := by exact EnvY_ge_four F B
  refine le_trans (b := EnvY F B * (EnvY F B ^ 5) * EnvY F B * EnvY F B * EnvY F B) ?_ ?_
  · show 4 * EnvBase F ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) * (F + 2)
        * (((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) + F + 2)
        * (Nat.sqrt F + 1)
      ≤ EnvY F B * (EnvY F B ^ 5) * EnvY F B * EnvY F B * EnvY F B
    refine Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_) ?_) ?_
    · exact h4
    · exact hEnvBaseBv
    · exact hF2
    · exact hBv1
    · exact hsqrtF1
  · calc EnvY F B * (EnvY F B ^ 5) * EnvY F B * EnvY F B * EnvY F B
        = EnvY F B ^ 9 := by ring
      _ ≤ EnvY F B ^ 9 := le_rfl

theorem Env5aux_bound_clock {prevE : OCode → Nat → Nat → Nat} {F : Nat}
    (hp : ∀ c B m, m ≤ Nat.sqrt B + (F - 1) →
      prevE c B m ≤ EnvY F B ^ (10 ^ (codeSize c + 4)))
    (hpPrec : ∀ cf cg B j, prevE (.prec cf cg) B j
      ≤ EnvPrec2 (prevE cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B)))
          (prevE cg ((F - 1) - 1) (Nat.sqrt ((F - 1) - 1))) (F - 1) j) :
    ∀ (d : Nat) (c : OCode) (B m : Nat), codeSize c ≤ d →
      m ≤ Nat.sqrt B + F →
      Env5aux prevE F d c B m ≤ EnvY F B ^ (10 ^ (d + 4)) := by
  intro d
  induction d with
  | zero =>
    intro c B m _ _
    exact Nat.zero_le _
  | succ d ih =>
    intro c B m hd hm
    cases c with
    | zero => exact Nat.zero_le _
    | succ => exact Nat.zero_le _
    | left => exact Nat.zero_le _
    | right => exact Nat.zero_le _
    | query =>
      have h1 : (1 : Nat) ≤ EnvY F B ^ (10 ^ (d + 1 + 4)) :=
        Nat.one_le_pow _ _ (by
          have hh := EnvY_ge_four F B
          omega)
      exact h1
    | pair cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have h1 := ih cf B m hcf hm
      have h2 := ih cg B m hcg hm
      have hX1 : (1 : Nat) ≤ EnvY F B := by
        have hh := EnvY_ge_four F B
        omega
      calc Env5aux prevE F d cf B m + Env5aux prevE F d cg B m
          ≤ EnvY F B ^ (10 ^ (d + 4)) + EnvY F B ^ (10 ^ (d + 4)) :=
            Nat.add_le_add h1 h2
        _ = 2 * EnvY F B ^ (10 ^ (d + 4)) := by ring
        _ ≤ EnvY F B * EnvY F B ^ (10 ^ (d + 4)) :=
            Nat.mul_le_mul_right _
              (le_trans (by norm_num : (2:Nat) ≤ 4) (EnvY_ge_four F B))
        _ = EnvY F B ^ (10 ^ (d + 4) + 1) :=
            (pow_succ' _ _).symm
        _ ≤ EnvY F B ^ (10 ^ (d + 1 + 4)) :=
            Nat.pow_le_pow_right hX1 (by
              have hh : (10 : Nat) ^ (d + 1 + 4) = 10 * 10 ^ (d + 4) := pow_succ' 10 _
              have hpos : (0 : Nat) < 10 ^ (d + 4) :=
                Nat.pow_pos (by norm_num)
              omega)
    | comp cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have hcg1 : (1 : Nat) ≤ codeSize cg := codeSize_pos cg
      have hcfle : codeSize cf + 4 ≤ d + 3 := by
        have h1 : codeSize cf + codeSize cg + 1 ≤ d + 1 := by
          have := hd
          simp only [codeSize] at this
          omega
        omega
      have hcgterm := ih cg B m hcg hm
      have hcfterm : Env5aux prevE F d cf (F - 1) (Nat.sqrt (F - 1))
          ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1) := by
        refine le_trans (ih cf (F - 1) (Nat.sqrt (F - 1)) hcf (by
          have hh := Nat.sqrt_le_sqrt (by omega : F - 1 ≤ F)
          omega)) ?_
        refine le_trans (Nat.pow_le_pow_left (EnvY_reset_comp F B) _) ?_
        calc (EnvY F B ^ 8) ^ (10 ^ (d + 4))
            = EnvY F B ^ (8 * 10 ^ (d + 4)) := by rw [← pow_mul]
          _ ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1) :=
              Nat.pow_le_pow_right (by
                have hh := EnvY_ge_four F B
                omega) (by
                have e1 : (10 : Nat) ^ (d + 1 + 4) = 10 * 10 ^ (d + 4) := pow_succ' 10 _
                have hpos : (0 : Nat) < 10 ^ (d + 4) := Nat.pow_pos (by norm_num)
                omega)
      have hX1 : (1 : Nat) ≤ EnvY F B := by
        have hh := EnvY_ge_four F B
        omega
      calc Env5aux prevE F d cg B m
            + Env5aux prevE F d cf (F - 1) (Nat.sqrt (F - 1))
          ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1)
            + EnvY F B ^ (10 ^ (d + 1 + 4) - 1) :=
            Nat.add_le_add (le_trans hcgterm
              (Nat.pow_le_pow_right hX1 (by
                have hh : (10 : Nat) ^ (d + 1 + 4) = 10 * 10 ^ (d + 4) := pow_succ' 10 _
                omega))) hcfterm
        _ = 2 * EnvY F B ^ (10 ^ (d + 1 + 4) - 1) := by ring
        _ ≤ EnvY F B * EnvY F B ^ (10 ^ (d + 1 + 4) - 1) :=
            Nat.mul_le_mul_right _
              (le_trans (by norm_num : (2:Nat) ≤ 4) (EnvY_ge_four F B))
        _ ≤ EnvY F B ^ (10 ^ (d + 1 + 4)) := by
            have hh : (1:Nat) ≤ 10 ^ (d + 1 + 4) := Nat.pow_pos (by norm_num)
            refine le_of_eq ?_
            calc EnvY F B * EnvY F B ^ (10 ^ (d + 1 + 4) - 1)
                = EnvY F B ^ (10 ^ (d + 1 + 4) - 1 + 1) := (pow_succ' _ _).symm
              _ = EnvY F B ^ (10 ^ (d + 1 + 4)) := by rw [Nat.sub_add_cancel hh]
    | prec cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have hcf1 : (1 : Nat) ≤ codeSize cf := codeSize_pos cf
      have hcg1 : (1 : Nat) ≤ codeSize cg := codeSize_pos cg
      have hcfle : codeSize cf ≤ d - 1 := by
        have h1 : codeSize cf + codeSize cg + 1 ≤ d + 1 := by
          have := hd
          simp only [codeSize] at this
          omega
        omega
      have hcgle : codeSize cg ≤ d - 1 := by
        have h1 : codeSize cf + codeSize cg + 1 ≤ d + 1 := by
          have := hd
          simp only [codeSize] at this
          omega
        omega
      have hX1 : (1 : Nat) ≤ EnvY F B := by
        have hh := EnvY_ge_four F B
        omega
      have hBf : Env5aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
          ≤ EnvY F B ^ (10 ^ (d + 4)) := by
        refine le_trans (ih cf _ _ hcf (by
          have h1 := Nat.sqrt_le_sqrt (Nat.sqrt_le_self B)
          have h2 := Nat.sqrt_le_self B
          omega)) ?_
        exact Nat.pow_le_pow_left
          (EnvY_mono le_rfl (Nat.sqrt_le_self B)) _
      have hBg : Env5aux prevE F d cg (F - 1) (Nat.sqrt (F - 1))
          ≤ EnvY F B ^ (8 * 10 ^ (d + 4)) := by
        refine le_trans (ih cg _ _ hcg (by
          have hh := Nat.sqrt_le_sqrt (by omega : F - 1 ≤ F)
          omega)) ?_
        refine le_trans (Nat.pow_le_pow_left (EnvY_reset_comp F B) _) ?_
        calc (EnvY F B ^ 8) ^ (10 ^ (d + 4))
            = EnvY F B ^ (8 * 10 ^ (d + 4)) := by rw [← pow_mul]
          _ ≤ EnvY F B ^ (8 * 10 ^ (d + 4)) := le_rfl
      have hmain : (m + 1)
            * (Env5aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
              + Env5aux prevE F d cg (F - 1) (Nat.sqrt (F - 1)))
          ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1) := by
        have hmY : m + 1 ≤ EnvY F B := by
          have h1 : m ≤ Nat.sqrt B + F := hm
          have h2 := EnvY_ge_sqrtBF F B
          omega
        calc (m + 1)
              * (Env5aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
                + Env5aux prevE F d cg (F - 1) (Nat.sqrt (F - 1)))
            ≤ EnvY F B * (EnvY F B ^ (10 ^ (d + 4))
                + EnvY F B ^ (8 * 10 ^ (d + 4))) :=
              Nat.mul_le_mul hmY (Nat.add_le_add hBf hBg)
          _ ≤ EnvY F B * (EnvY F B ^ (8 * 10 ^ (d + 4))
                + EnvY F B ^ (8 * 10 ^ (d + 4))) := by
              refine Nat.mul_le_mul_left _ ?_
              exact Nat.add_le_add
                (Nat.pow_le_pow_right hX1 (by
                  have hh : (0 : Nat) < 10 ^ (d + 3) := Nat.pow_pos (by norm_num)
                  have e : (10 : Nat) ^ (d + 4) = 10 * 10 ^ (d + 3) := pow_succ' 10 _
                  omega)) le_rfl
          _ = 2 * EnvY F B ^ (8 * 10 ^ (d + 4) + 1) := by ring
          _ ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1) := by
              have e1 : (10 : Nat) ^ (d + 1 + 4) = 10 * 10 ^ (d + 4) := pow_succ' 10 _
              have e2 : (10 : Nat) ^ (d + 4) = 10 * 10 ^ (d + 3) := pow_succ' 10 _
              have hpos : (0 : Nat) < 10 ^ (d + 3) := Nat.pow_pos (by norm_num)
              have hY2 : (2 : Nat) ≤ EnvY F B := by
                have hh := EnvY_ge_four F B
                omega
              calc 2 * EnvY F B ^ (8 * 10 ^ (d + 4) + 1)
                  ≤ EnvY F B * EnvY F B ^ (8 * 10 ^ (d + 4) + 1) :=
                    Nat.mul_le_mul_right _ hY2
                _ = EnvY F B ^ (8 * 10 ^ (d + 4) + 2) :=
                    (pow_succ' _ _).symm
                _ ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1) :=
                    Nat.pow_le_pow_right hX1 (by omega)
      have eexp : (10 : Nat) ^ (d + 1 + 4) = 10 * 10 ^ (d + 4) := pow_succ' 10 _
      have hhexp : (0:Nat) < 10 ^ (d + 4) := Nat.pow_pos (by norm_num)
      have hprevsum : EBSumOfC (fun j => prevE (.prec cf cg) B j) (m - 1)
          ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1) := by
        have hBf' : prevE cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
            ≤ EnvY F B ^ (10 ^ (d + 3)) := by
          refine le_trans (hp cf _ _ (by
            have h1 := Nat.sqrt_le_sqrt (Nat.sqrt_le_self B)
            have h2 := Nat.sqrt_le_self B
            omega)) ?_
          refine le_trans (Nat.pow_le_pow_left
            (EnvY_mono le_rfl (Nat.sqrt_le_self B)) _) ?_
          exact Nat.pow_le_pow_right hX1
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hBg' : prevE cg ((F - 1) - 1) (Nat.sqrt ((F - 1) - 1))
            ≤ EnvY F B ^ (10 ^ (d + 4)) := by
          refine le_trans (hp cg _ _ (by omega)) ?_
          refine le_trans (Nat.pow_le_pow_left
            (le_trans (EnvY_mono le_rfl (by omega : (F - 1) - 1 ≤ F - 1))
              (EnvY_reset_comp F B)) _) ?_
          calc (EnvY F B ^ 8) ^ (10 ^ (codeSize cg + 4))
              = EnvY F B ^ (8 * 10 ^ (codeSize cg + 4)) := by rw [← pow_mul]
            _ ≤ EnvY F B ^ (10 ^ (d + 4)) :=
                Nat.pow_le_pow_right hX1 (by
                  have e1 : (10 : Nat) ^ (d + 4) = 10 * 10 ^ (d + 3) := pow_succ' 10 _
                  have hpos : (0 : Nat) < 10 ^ (d + 3) := Nat.pow_pos (by norm_num)
                  have hge : 10 ^ (codeSize cg + 4) ≤ 10 ^ (d + 3) :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
                  calc 8 * 10 ^ (codeSize cg + 4)
                      ≤ 8 * 10 ^ (d + 3) := Nat.mul_le_mul_left 8 hge
                    _ ≤ 10 ^ (d + 4) := by rw [e1]; omega)
        have hsumle : EBSumOfC (fun j => prevE (.prec cf cg) B j) (m - 1)
            ≤ EBSumOfC (fun j => EnvPrec2
                (EnvY F B ^ (10 ^ (d + 3))) (EnvY F B ^ (10 ^ (d + 4)))
                (F - 1) j) (m - 1) := by
          apply EBSumOfC_mono_f_le
          intro j _
          refine le_trans (hpPrec cf cg B j) ?_
          exact EnvPrec2_mono_budgets hBf' hBg' _ _
        have hEnv2le : ∀ j, EnvPrec2 (EnvY F B ^ (10 ^ (d + 3)))
              (EnvY F B ^ (10 ^ (d + 4))) (F - 1) j
            ≤ ((j + 1) * 2 ^ j + (F + j + 1) * 2 ^ j)
              * (EnvY F B ^ (10 ^ (d + 3)) + EnvY F B ^ (10 ^ (d + 4))) := by
          intro j
          unfold EnvPrec2
          have hcoef : (F - 1 + j + 1) * 2 ^ j
              ≤ (F + j + 1) * 2 ^ j :=
            Nat.mul_le_mul_right _ (by omega)
          calc EnvPrec (EnvY F B ^ (10 ^ (d + 3))) (EnvY F B ^ (10 ^ (d + 4))) (F - 1) j
                + (F - 1 + j + 1) * 2 ^ j
                  * (EnvY F B ^ (10 ^ (d + 3)) + EnvY F B ^ (10 ^ (d + 4)))
              ≤ (j + 1) * 2 ^ j
                  * (EnvY F B ^ (10 ^ (d + 3)) + EnvY F B ^ (10 ^ (d + 4)))
                + (F + j + 1) * 2 ^ j
                  * (EnvY F B ^ (10 ^ (d + 3)) + EnvY F B ^ (10 ^ (d + 4))) :=
                Nat.add_le_add (EnvPrec_le_pow2 _ _ _ _)
                  (Nat.mul_le_mul_right _ hcoef)
            _ = ((j + 1) * 2 ^ j + (F + j + 1) * 2 ^ j)
                * (EnvY F B ^ (10 ^ (d + 3)) + EnvY F B ^ (10 ^ (d + 4))) := by ring
        have hsum2 : EBSumOfC (fun j => EnvPrec2
              (EnvY F B ^ (10 ^ (d + 3))) (EnvY F B ^ (10 ^ (d + 4)))
              (F - 1) j) (m - 1)
            ≤ ((m + 1) * 2 ^ m + (F + m + 1) * 2 ^ m)
              * (EnvY F B ^ (10 ^ (d + 3)) + EnvY F B ^ (10 ^ (d + 4))) := by
          calc EBSumOfC (fun j => EnvPrec2
                (EnvY F B ^ (10 ^ (d + 3))) (EnvY F B ^ (10 ^ (d + 4)))
                (F - 1) j) (m - 1)
              ≤ EBSumOfC (fun j => ((j + 1) * 2 ^ j + (F + j + 1) * 2 ^ j)
                * (EnvY F B ^ (10 ^ (d + 3)) + EnvY F B ^ (10 ^ (d + 4)))) (m - 1) :=
                EBSumOfC_mono_f_le (fun j _ => hEnv2le j)
            _ = (EBSumOfC (fun j => (j + 1) * 2 ^ j + (F + j + 1) * 2 ^ j) (m - 1))
                * (EnvY F B ^ (10 ^ (d + 3)) + EnvY F B ^ (10 ^ (d + 4))) :=
                EBSumOfC_mul_right _ _ _
            _ ≤ ((m + 1) * 2 ^ m + (F + m + 1) * 2 ^ m)
                * (EnvY F B ^ (10 ^ (d + 3)) + EnvY F B ^ (10 ^ (d + 4))) := by
                refine Nat.mul_le_mul_right _ ?_
                rw [EBSumOfC_add_distrib]
                refine Nat.add_le_add ?_ ?_
                · cases m with
                  | zero =>
                    show (0 + 1) * 2 ^ 0 ≤ (0 + 1) * 2 ^ 0
                    exact le_rfl
                  | succ m' =>
                    rw [show m' + 1 - 1 = m' by omega, EBSumOfC_succ_mul_pow]
                    calc m' * 2 ^ (m' + 1) + 1
                        ≤ m' * 2 ^ (m' + 1) + 2 * 2 ^ (m' + 1) := by
                          have hpos : (0:Nat) < 2 ^ (m' + 1) := Nat.pow_pos (by norm_num)
                          omega
                      _ = (m' + 2) * 2 ^ (m' + 1) := by ring
                · cases m with
                  | zero =>
                    show (F + 0 + 1) * 2 ^ 0 ≤ (F + 0 + 1) * 2 ^ 0
                    omega
                  | succ m' =>
                    have hh := EBSumOfC_lin_pow_le F m'
                    calc EBSumOfC (fun j => (F + j + 1) * 2 ^ j) m'
                        ≤ (F + m' + 2) * 2 ^ (m' + 1) := hh
                      _ = (F + (m' + 1) + 1) * 2 ^ (m' + 1) := rfl
        calc EBSumOfC (fun j => prevE (.prec cf cg) B j) (m - 1)
            ≤ EBSumOfC (fun j => EnvPrec2
                (EnvY F B ^ (10 ^ (d + 3))) (EnvY F B ^ (10 ^ (d + 4)))
                (F - 1) j) (m - 1) := hsumle
          _ ≤ ((m + 1) * 2 ^ m + (F + m + 1) * 2 ^ m)
              * (EnvY F B ^ (10 ^ (d + 3)) + EnvY F B ^ (10 ^ (d + 4))) := hsum2
          _ ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1) := by
              have hmY2 : (m + 1) * 2 ^ m ≤ EnvY F B := by
                calc (m + 1) * 2 ^ m
                    ≤ (Nat.sqrt B + F + 1) * 2 ^ (Nat.sqrt B + F) :=
                      Nat.mul_le_mul (by omega)
                        (Nat.pow_le_pow_right (by norm_num) hm)
                  _ ≤ ((B + F + 2) * (Nat.sqrt B + Nat.sqrt F + 1))
                      * 2 ^ (Nat.sqrt B + F) := by
                      refine Nat.mul_le_mul_right _ ?_
                      calc Nat.sqrt B + F + 1
                          ≤ (Nat.sqrt B + Nat.sqrt F + 1) * (F + 2) := by
                            have e : (Nat.sqrt B + Nat.sqrt F + 1) * (F + 2)
                                = Nat.sqrt B * F + Nat.sqrt F * F
                                  + 2 * Nat.sqrt B + 2 * Nat.sqrt F + F + 2 := by
                              ring
                            omega
                        _ ≤ (Nat.sqrt B + Nat.sqrt F + 1) * (B + F + 2) :=
                            Nat.mul_le_mul_left _ (by omega)
                        _ = (B + F + 2) * (Nat.sqrt B + Nat.sqrt F + 1) := by ring
                  _ = EnvBase F B := rfl
                  _ ≤ EnvY F B := EnvY_ge_base F B
              have hFm2 : (F + m + 1) * 2 ^ m ≤ EnvY F B ^ 2 := by
                calc (F + m + 1) * 2 ^ m
                    ≤ EnvY F B * EnvY F B :=
                      Nat.mul_le_mul (EnvY_ge_Fm F B m hm)
                        (le_trans (Nat.pow_le_pow_right (by norm_num) hm)
                          (le_trans (EnvBase_ge_pow F B) (EnvY_ge_base F B)))
                  _ = EnvY F B ^ 2 := by rw [pow_two]
              have hBg1 : EnvY F B ^ (10 ^ (d + 3)) + EnvY F B ^ (10 ^ (d + 4))
                  ≤ 2 * EnvY F B ^ (10 ^ (d + 4)) := by
                have h1 : EnvY F B ^ (10 ^ (d + 3))
                    ≤ EnvY F B ^ (10 ^ (d + 4)) :=
                  Nat.pow_le_pow_right hX1
                    (Nat.pow_le_pow_right (by norm_num) (by omega))
                omega
              have hYY : EnvY F B + EnvY F B ^ 2 ≤ 2 * EnvY F B ^ 2 := by
                have h1 : EnvY F B ≤ EnvY F B ^ 2 := by
                  calc EnvY F B = EnvY F B * 1 := by ring
                    _ ≤ EnvY F B * EnvY F B :=
                        Nat.mul_le_mul_left _
                          (le_trans (by norm_num : (1:Nat) ≤ 4) (EnvY_ge_four F B))
                    _ = EnvY F B ^ 2 := by rw [pow_two]
                omega
              calc ((m + 1) * 2 ^ m + (F + m + 1) * 2 ^ m)
                    * (EnvY F B ^ (10 ^ (d + 3)) + EnvY F B ^ (10 ^ (d + 4)))
                  ≤ (EnvY F B + EnvY F B ^ 2)
                    * (2 * EnvY F B ^ (10 ^ (d + 4))) :=
                    Nat.mul_le_mul (Nat.add_le_add hmY2 hFm2) hBg1
                _ ≤ (2 * EnvY F B ^ 2) * (2 * EnvY F B ^ (10 ^ (d + 4))) :=
                    Nat.mul_le_mul_right _ hYY
                _ = 4 * EnvY F B ^ (10 ^ (d + 4) + 2) := by ring
                _ ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1) := by
                    calc 4 * EnvY F B ^ (10 ^ (d + 4) + 2)
                        ≤ EnvY F B * EnvY F B ^ (10 ^ (d + 4) + 2) :=
                          Nat.mul_le_mul_right _ (EnvY_ge_four F B)
                      _ = EnvY F B ^ (10 ^ (d + 4) + 3) :=
                        (pow_succ' _ _).symm
                      _ ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1) :=
                          Nat.pow_le_pow_right hX1 (by omega)
      calc (m + 1) * (Env5aux prevE F d cf (Nat.sqrt B) (Nat.sqrt (Nat.sqrt B))
            + Env5aux prevE F d cg (F - 1) (Nat.sqrt (F - 1)))
          + EBSumOfC (fun j => prevE (.prec cf cg) B j) (m - 1)
        ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1)
          + EnvY F B ^ (10 ^ (d + 1 + 4) - 1) :=
          Nat.add_le_add hmain hprevsum
        _ = 2 * EnvY F B ^ (10 ^ (d + 1 + 4) - 1) := by ring
        _ ≤ EnvY F B * EnvY F B ^ (10 ^ (d + 1 + 4) - 1) :=
          Nat.mul_le_mul_right _
            (le_trans (by norm_num : (2:Nat) ≤ 4) (EnvY_ge_four F B))
        _ = EnvY F B ^ (10 ^ (d + 1 + 4)) := by
          have hh : (1:Nat) ≤ 10 ^ (d + 1 + 4) := Nat.pow_pos (by norm_num)
          calc EnvY F B * EnvY F B ^ (10 ^ (d + 1 + 4) - 1)
              = EnvY F B ^ (10 ^ (d + 1 + 4) - 1 + 1) := (pow_succ' _ _).symm
            _ = EnvY F B ^ (10 ^ (d + 1 + 4)) := by rw [Nat.sub_add_cancel hh]
    | rfind' cf =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hX1 : (1 : Nat) ≤ EnvY F B := by
        have hh := EnvY_ge_four F B
        omega
      have hsqrtBv : Nat.sqrt B + Nat.sqrt F
          ≤ Nat.sqrt ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) :=
        Nat.le_sqrt.mpr (by
          rw [← pow_two]
          exact Nat.pow_le_pow_left (by omega) 2)
      have hcfbound : Env5aux prevE F d cf
            ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2) (m + Nat.sqrt F)
          ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1) := by
        refine le_trans (ih cf _ _ hcf (by omega)) ?_
        refine le_trans (Nat.pow_le_pow_left (EnvY_reset_rfind F B m hm) _) ?_
        calc (EnvY F B ^ 9) ^ (10 ^ (d + 4))
            = EnvY F B ^ (9 * 10 ^ (d + 4)) := by rw [← pow_mul]
          _ ≤ EnvY F B ^ (10 ^ (d + 1 + 4) - 1) :=
              Nat.pow_le_pow_right hX1 (by
                have e : (10 : Nat) ^ (d + 1 + 4) = 10 * 10 ^ (d + 4) := pow_succ' 10 _
                have hh : (0:Nat) < 10 ^ (d + 4) := Nat.pow_pos (by norm_num)
                omega)
      show (Nat.sqrt F + 1)
          * Env5aux prevE F d cf ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
            (m + Nat.sqrt F)
        ≤ EnvY F B ^ (10 ^ (d + 1 + 4))
      calc (Nat.sqrt F + 1)
            * Env5aux prevE F d cf ((Nat.sqrt B + m + Nat.sqrt F + 1) ^ 2)
              (m + Nat.sqrt F)
          ≤ (Nat.sqrt F + 1) * EnvY F B ^ (10 ^ (d + 1 + 4) - 1) :=
            Nat.mul_le_mul_left _ hcfbound
        _ ≤ EnvY F B * EnvY F B ^ (10 ^ (d + 1 + 4) - 1) := by
            refine Nat.mul_le_mul_right _ ?_
            calc Nat.sqrt F + 1 ≤ Nat.sqrt B + Nat.sqrt F + 1 := by omega
              _ ≤ EnvBase F B := EnvBase_ge_mid F B
              _ ≤ EnvY F B := EnvY_ge_base F B
        _ = EnvY F B ^ (10 ^ (d + 1 + 4)) := by
            have hh : (1:Nat) ≤ 10 ^ (d + 1 + 4) := Nat.pow_pos (by norm_num)
            calc EnvY F B * EnvY F B ^ (10 ^ (d + 1 + 4) - 1)
                = EnvY F B ^ (10 ^ (d + 1 + 4) - 1 + 1) := (pow_succ' _ _).symm
              _ = EnvY F B ^ (10 ^ (d + 1 + 4)) := by rw [Nat.sub_add_cancel hh]

theorem Env5_bound_clock : ∀ (F : Nat) (c : OCode) (B m : Nat),
    m ≤ Nat.sqrt B + F →
    Env5 F c B m ≤ EnvY F B ^ (10 ^ (codeSize c + 4)) := by
  intro F
  induction F with
  | zero =>
    intro c B m _
    exact Nat.zero_le _
  | succ F ihF =>
    intro c B m hm
    refine Env5aux_bound_clock (prevE := fun c B m => Env5 F c B m)
      (F := F + 1) ?_ ?_ (codeSize c) c B m le_rfl hm
    · intro c B m hm2
      refine le_trans (ihF c B m ?_) ?_
      · omega
      · exact Nat.pow_le_pow_left
          (EnvY_mono (by omega : F ≤ F + 1) le_rfl) _
    · intro cf cg B j
      exact Env5_prec_le_EnvPrec2 F cf cg B j

/-! ## Env5sharp: size-aware visited envelope (loop_collapse_29)

ZOOM visited-input stratum (not exponent dial):
`Env5sharpaux` mirrors `Ψv5aux` clause-by-clause
(pair/comp identical; rfind charges the EXACT
stopIdx sum at visited inputs `pair fst (snd+k)`,
no uniform `(√F+1)` factor; prec charges
EBprecG_le_sum form with cg budget the banked
Env5 value at (F-1, √(F-1)), budgets from subcode
values not a uniform B). Soundness
`Ψv5aux_le_Env5sharpaux` + `Ψv5_le_Env5sharp`;
majorant `Env5sharpaux_le_Env5aux` +
`Env5sharp_le_Env5` (Env5sharp <= Env5 at
(B,m)=(x,snd x)). Strict improvement at rfind
nesting (kernel): nestedRfind stopIdx=0 at every
level, so Env5sharp collapses to precChain1 at 0
(<= 2F) where Env5 >= altQ (loop_28 separation).
General forall-codes < altQ NOT closed here:
Env5sharp <= Env5 <= EnvY^(10^(size+4)) still
crosses; exact remaining term is the joint
visited bound across rfind nesting in Ψv5aux
bound form (stopIdx telescoping/binomial
accounting) plus prec uniformity. Minimum stays 7. -/

def Env5sharpaux (prevE : OCode → Nat → Nat) (F : Nat) :
    Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | _, .zero, _ => 0
  | _, .succ, _ => 0
  | _, .left, _ => 0
  | _, .right, _ => 0
  | _, .query, _ => 1
  | d + 1, .pair cf cg, x =>
      Env5sharpaux prevE F d cf x + Env5sharpaux prevE F d cg x
  | d + 1, .comp cf cg, x =>
      Env5sharpaux prevE F d cg x
      + Env5sharpaux prevE F d cf (min (out0Val cg x F) (F - 1))
  | d + 1, .prec cf cg, x =>
      (x.unpair.2 + 1)
        * (Env5sharpaux prevE F d cf x.unpair.1
          + Env5aux (fun c B m => Env5 (F - 1) c B m) F d cg (F - 1)
              (Nat.sqrt (F - 1)))
      + EBSumOfC (fun j => prevE (.prec cf cg) (Nat.pair x.unpair.1 j))
          (x.unpair.2 - 1)
  | d + 1, .rfind' cf, x => EBSumOfC
      (fun k => Env5sharpaux prevE F d cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x F)

def Env5sharp : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | F + 1, c, x => Env5sharpaux (Env5sharp F) (F + 1) (codeSize c) c x

theorem Ψv5aux_le_Env5sharpaux {prevS : OCode → Nat → Nat}
    {prevE : OCode → Nat → Nat} {F : Nat}
    (hp : ∀ c x, prevS c x ≤ prevE c x)
    (hp5 : ∀ c B m y, y ≤ B → y.unpair.2 ≤ m → prevS c y ≤ Env5 (F - 1) c B m) :
    ∀ (d : Nat) (c : OCode) (x : Nat), codeSize c ≤ d →
      Ψv5aux prevS F d c x ≤ Env5sharpaux prevE F d c x := by
  intro d
  induction d with
  | zero =>
    intro c x hd
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro c x hd
    cases c with
    | zero => exact le_refl _
    | succ => exact le_refl _
    | left => exact le_refl _
    | right => exact le_refl _
    | query => exact le_refl _
    | pair cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      exact Nat.add_le_add (ih cf x hcf) (ih cg x hcg)
    | comp cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      exact Nat.add_le_add (ih cg x hcg) (ih cf _ hcf)
    | prec cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have hfbound : Ψv5aux prevS F d cf x.unpair.1
          ≤ Env5sharpaux prevE F d cf x.unpair.1 :=
        ih cf x.unpair.1 hcf
      have hgbound : ∀ y, y ≤ F - 1 →
          Ψv5aux prevS F d cg y
            ≤ Env5aux (fun c B m => Env5 (F - 1) c B m) F d cg (F - 1)
                (Nat.sqrt (F - 1)) := by
        intro y hy
        have hsndy : y.unpair.2 ≤ Nat.sqrt (F - 1) :=
          Nat.le_sqrt.mpr (le_trans (snd_sq_le_pair y) hy)
        exact Ψv5aux_le_Env5aux hp5 d cg (F - 1) (Nat.sqrt (F - 1)) y hy hsndy hcg
      refine le_trans (EBprecG_le_sum_at hfbound hgbound x.unpair.2) ?_
      show (x.unpair.2 + 1)
          * (Env5sharpaux prevE F d cf x.unpair.1
            + Env5aux (fun c B m => Env5 (F - 1) c B m) F d cg (F - 1)
                (Nat.sqrt (F - 1)))
        + EBSumOfC (fun j => prevS (.prec cf cg) (Nat.pair x.unpair.1 j))
            (x.unpair.2 - 1)
        ≤ (x.unpair.2 + 1)
          * (Env5sharpaux prevE F d cf x.unpair.1
            + Env5aux (fun c B m => Env5 (F - 1) c B m) F d cg (F - 1)
                (Nat.sqrt (F - 1)))
        + EBSumOfC (fun j => prevE (.prec cf cg) (Nat.pair x.unpair.1 j))
            (x.unpair.2 - 1)
      exact Nat.add_le_add_left
        (EBSumOfC_mono_f_le (fun j _ => hp (.prec cf cg) (Nat.pair x.unpair.1 j))) _
    | rfind' cf =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      refine le_trans (EBSumOfC_mono_f_le (fun k _ => ih cf _ hcf)) ?_
      exact le_refl _

theorem Ψv5_le_Env5sharp : ∀ (F : Nat) (c : OCode) (x : Nat),
    Ψv5 F c x ≤ Env5sharp F c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c x
    exact Ψv5aux_le_Env5sharpaux (F := F + 1) (fun c x => ihF c x)
      (fun c B m y hB hm => Ψv5_le_Env5 F c B m y hB hm)
      (codeSize c) c x le_rfl

theorem tmCost_le_Env5sharp : ∀ (c : OCode) (F x : Nat),
    (tmCost (fun _ => false) F c x).2 ≤ Env5sharp F c x :=
  fun c F x => le_trans (tmCost_le_Ψv5 c F x) (Ψv5_le_Env5sharp F c x)

theorem Env5sharpaux_le_Env5aux {prevE : OCode → Nat → Nat} {F : Nat}
    (hp : ∀ c y, prevE c y ≤ Env5 (F - 1) c y y.unpair.2) :
    ∀ (d : Nat) (c : OCode) (x : Nat), codeSize c ≤ d →
      Env5sharpaux prevE F d c x
        ≤ Env5aux (fun c B m => Env5 (F - 1) c B m) F d c x x.unpair.2 := by
  intro d
  induction d with
  | zero =>
    intro c x hd
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro c x hd
    cases c with
    | zero => exact le_refl _
    | succ => exact le_refl _
    | left => exact le_refl _
    | right => exact le_refl _
    | query => exact le_refl _
    | pair cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      exact Nat.add_le_add (ih cf x hcf) (ih cg x hcg)
    | comp cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have hmin : min (out0Val cg x F) (F - 1) ≤ F - 1 := Nat.min_le_right _ _
      have hsndmin : (min (out0Val cg x F) (F - 1)).unpair.2
          ≤ Nat.sqrt (F - 1) :=
        Nat.le_sqrt.mpr (le_trans (snd_sq_le_pair _) hmin)
      exact Nat.add_le_add (ih cg x hcg)
        (le_trans (ih cf _ hcf)
          (Env5aux_mono (prevE1 := fun c B m => Env5 (F - 1) c B m)
            (prevE2 := fun c B m => Env5 (F - 1) c B m) (F1 := F) (F2 := F)
            le_rfl (fun c B m B' m' hB hm => Env5_mono (F - 1) (F - 1) c B m B' m' le_rfl hB hm)
            d cf _ _ _ _ hmin hsndmin))
    | prec cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have hfst : x.unpair.1 ≤ Nat.sqrt x := by
        have h1 : Nat.pair x.unpair.1 x.unpair.2 ≤ x := by
          rwa [Nat.pair_unpair]
        exact fst_le_sqrt_of_pair_le h1
      have hsndfst : (x.unpair.1).unpair.2 ≤ Nat.sqrt (Nat.sqrt x) := by
        have h1 : Nat.pair (x.unpair.1).unpair.1 (x.unpair.1).unpair.2
            ≤ Nat.sqrt x := by
          rwa [Nat.pair_unpair]
        exact snd_le_sqrt_of_pair_le h1
      have hfbound : Env5sharpaux prevE F d cf x.unpair.1
          ≤ Env5aux (fun c B m => Env5 (F - 1) c B m) F d cf (Nat.sqrt x)
              (Nat.sqrt (Nat.sqrt x)) :=
        le_trans (ih cf x.unpair.1 hcf)
          (Env5aux_mono (prevE1 := fun c B m => Env5 (F - 1) c B m)
            (prevE2 := fun c B m => Env5 (F - 1) c B m) (F1 := F) (F2 := F)
            le_rfl (fun c B m B' m' hB hm => Env5_mono (F - 1) (F - 1) c B m B' m' le_rfl hB hm)
            d cf _ _ _ _ hfst hsndfst)
      have hprev : EBSumOfC (fun j => prevE (.prec cf cg) (Nat.pair x.unpair.1 j))
            (x.unpair.2 - 1)
          ≤ EBSumOfC (fun j => (fun c B m => Env5 (F - 1) c B m) (.prec cf cg) x j)
              (x.unpair.2 - 1) := by
        apply EBSumOfC_mono_f_le
        intro j hj
        have h1 := hp (.prec cf cg) (Nat.pair x.unpair.1 j)
        have hsnd : (Nat.pair x.unpair.1 j).unpair.2 = j := by
          rw [Nat.unpair_pair]
        rw [hsnd] at h1
        have hpair : Nat.pair x.unpair.1 j ≤ x := by
          have hle : Nat.pair x.unpair.1 j
              ≤ Nat.pair x.unpair.1 x.unpair.2 :=
            pair_mono_local le_rfl (by omega)
          rwa [Nat.pair_unpair] at hle
        exact le_trans h1
          (Env5_mono (F - 1) (F - 1) (.prec cf cg) (Nat.pair x.unpair.1 j) j x j
            le_rfl hpair le_rfl)
      show (x.unpair.2 + 1)
          * (Env5sharpaux prevE F d cf x.unpair.1
            + Env5aux (fun c B m => Env5 (F - 1) c B m) F d cg (F - 1)
                (Nat.sqrt (F - 1)))
        + EBSumOfC (fun j => prevE (.prec cf cg) (Nat.pair x.unpair.1 j))
            (x.unpair.2 - 1)
        ≤ (x.unpair.2 + 1)
          * (Env5aux (fun c B m => Env5 (F - 1) c B m) F d cf (Nat.sqrt x)
              (Nat.sqrt (Nat.sqrt x))
            + Env5aux (fun c B m => Env5 (F - 1) c B m) F d cg (F - 1)
              (Nat.sqrt (F - 1)))
        + EBSumOfC (fun j => (fun c B m => Env5 (F - 1) c B m)
            (.prec cf cg) x j) (x.unpair.2 - 1)
      exact Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add hfbound le_rfl)) hprev
    | rfind' cf =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hfst : x.unpair.1 ≤ Nat.sqrt x := by
        have h1 : Nat.pair x.unpair.1 x.unpair.2 ≤ x := by
          rwa [Nat.pair_unpair]
        exact fst_le_sqrt_of_pair_le h1
      refine le_trans (EBSumOfC_le (M := Env5aux (fun c B m => Env5 (F - 1) c B m)
        F d cf ((Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2)
          (x.unpair.2 + Nat.sqrt F)) ?_) ?_
      · intro k hk
        have hk2 : k ≤ Nat.sqrt F :=
          le_trans hk (stopIdx_le_sqrt_rfind cf x F)
        have hpair : Nat.pair x.unpair.1 (x.unpair.2 + k)
            ≤ (Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2 := by
          refine le_trans (pair_le_sq_add _ _) ?_
          exact Nat.pow_le_pow_left (by omega) 2
        have hsnd2 : (Nat.pair x.unpair.1 (x.unpair.2 + k)).unpair.2
            ≤ x.unpair.2 + Nat.sqrt F := by
          rw [Nat.unpair_pair]
          omega
        exact le_trans (ih cf _ hcf)
          (Env5aux_mono (prevE1 := fun c B m => Env5 (F - 1) c B m)
            (prevE2 := fun c B m => Env5 (F - 1) c B m) (F1 := F) (F2 := F)
            le_rfl (fun c B m B' m' hB hm => Env5_mono (F - 1) (F - 1) c B m B' m' le_rfl hB hm)
            d cf _ _ _ _ hpair hsnd2)
      · show (stopIdx cf x F + 1)
            * Env5aux (fun c B m => Env5 (F - 1) c B m) F d cf
              ((Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2)
              (x.unpair.2 + Nat.sqrt F)
          ≤ (Nat.sqrt F + 1)
            * Env5aux (fun c B m => Env5 (F - 1) c B m) F d cf
              ((Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2)
              (x.unpair.2 + Nat.sqrt F)
        exact Nat.mul_le_mul_right _
          (by have hh := stopIdx_le_sqrt_rfind cf x F; omega)

theorem Env5sharp_le_Env5 : ∀ (F : Nat) (c : OCode) (x : Nat),
    Env5sharp F c x ≤ Env5 F c x x.unpair.2 := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c x
    exact Env5sharpaux_le_Env5aux (fun c y => ihF c y) (codeSize c) c x le_rfl

theorem Env5sharp_precChain1_zero_le : ∀ F, Env5sharp F (precChain 1) 0 ≤ 2 * F := by
  intro F
  induction F with
  | zero => exact Nat.zero_le _
  | succ F ih =>
    have hun0 : (0 : Nat).unpair = (0, 0) := by
      have h00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
      rw [← h00]
      exact Nat.unpair_pair 0 0
    have h00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
    have hq1 : Env5sharpaux (Env5sharp F) (F + 1) 2 .query 0 = 1 := rfl
    have hq5 : Env5aux (fun c B m => Env5 ((F + 1) - 1) c B m) (F + 1) 2 .query
        ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)) ≤ 1 :=
      le_refl _
    have hprev : EBSumOfC (fun j => Env5sharp F (.prec .query .query)
          (Nat.pair (0 : Nat) j)) (0 - 1) ≤ 2 * F := by
      show Env5sharp F (.prec .query .query) (Nat.pair 0 0) ≤ 2 * F
      rw [h00]
      exact ih
    show Env5sharpaux (Env5sharp F) (F + 1) (codeSize (precChain 1))
        (precChain 1) 0 ≤ 2 * (F + 1)
    show ((0 : Nat).unpair.2 + 1)
        * (Env5sharpaux (Env5sharp F) (F + 1) 2 .query (0 : Nat).unpair.1
          + Env5aux (fun c B m => Env5 ((F + 1) - 1) c B m) (F + 1) 2 .query
              ((F + 1) - 1) (Nat.sqrt ((F + 1) - 1)))
      + EBSumOfC (fun j => Env5sharp F (.prec .query .query)
          (Nat.pair (0 : Nat).unpair.1 j)) ((0 : Nat).unpair.2 - 1)
      ≤ 2 * (F + 1)
    simp only [hun0]
    omega

theorem Env5sharp_rfind_eq (F : Nat) (cf : OCode) (x : Nat) :
    Env5sharp (F + 1) (.rfind' cf) x
      = EBSumOfC (fun k => Env5sharpaux (Env5sharp F) (F + 1) (codeSize cf) cf
          (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x (F + 1)) := by
  have hsz : codeSize (.rfind' cf) = codeSize cf + 1 := by
    simp only [codeSize]
    omega
  show Env5sharpaux (Env5sharp F) (F + 1) (codeSize (.rfind' cf)) (.rfind' cf) x = _
  rw [hsz]
  rfl

theorem Env5sharp_nestedRfind_le : ∀ (F δ : Nat),
    Env5sharp F (nestedRfind δ (precChain 1)) 0
      ≤ Env5sharp F (precChain 1) 0 := by
  intro F δ
  induction δ generalizing F with
  | zero => exact le_refl _
  | succ δ ih =>
    cases F with
    | zero => exact Nat.zero_le _
    | succ F =>
      have hun0 : (0 : Nat).unpair = (0, 0) := by
        have h00 : Nat.pair 0 0 = 0 := by rw [pair_eq_local]; norm_num
        rw [← h00]
        exact Nat.unpair_pair 0 0
      have hstop : stopIdx (nestedRfind δ (precChain 1)) 0 (F + 1) = 0 := by
        obtain ⟨q, hq⟩ := nestedRfind_eval_zero (δ + 1) (F + 1) (by omega)
        have hh := stopIdx_of_eval (nestedRfind δ (precChain 1)) 0 0 q (F + 1) hq
        rwa [hun0] at hh
      show Env5sharp (F + 1) (.rfind' (nestedRfind δ (precChain 1))) 0
        ≤ Env5sharp (F + 1) (precChain 1) 0
      rw [Env5sharp_rfind_eq, hstop]
      show Env5sharpaux (Env5sharp F) (F + 1)
          (codeSize (nestedRfind δ (precChain 1)))
          (nestedRfind δ (precChain 1))
          (Nat.pair (0 : Nat).unpair.1 ((0 : Nat).unpair.2 + 0))
        ≤ Env5sharp (F + 1) (precChain 1) 0
      simp only [hun0]
      exact ih (F + 1)

theorem Env5sharp_nestedRfind_clock_lt : ∀ d : Nat, 2 ≤ d →
    Env5sharp (3 * d + 4) (nestedRfind (3 * d + 1) (precChain 1)) 0 < altQ d
    ∧ clockProd (nestedRfind (3 * d + 1) (precChain 1), 0) = 3 * d + 4 := by
  intro d hd
  have hle : Env5sharp (3 * d + 4) (nestedRfind (3 * d + 1) (precChain 1)) 0
      ≤ 2 * (3 * d + 4) :=
    le_trans (Env5sharp_nestedRfind_le _ _) (Env5sharp_precChain1_zero_le _)
  have halt : ∀ d : Nat, 2 ≤ d → 2 * (3 * d + 4) < altQ d := by
    intro d hd
    induction d, hd using Nat.le_induction with
    | base => norm_num [altQ]
    | succ d hd ih =>
      have h1 : altQ (d + 1) = 3 * altQ d + 1 := rfl
      rw [h1]
      omega
  have hclock : clockProd (nestedRfind (3 * d + 1) (precChain 1), 0)
      = 3 * d + 4 := by
    show codeSize (nestedRfind (3 * d + 1) (precChain 1)) * (0 + 1) = 3 * d + 4
    rw [codeSize_nestedRfind]
    have hh : codeSize (precChain 1) = 3 := by
      have h1 := codeSize_precChain 1
      omega
    omega
  exact ⟨lt_of_le_of_lt hle (halt d hd), hclock⟩

/-! ## StopIdx telescope + nested-rfind joint visited bound (loop_collapse_30)

ZOOM visited-trajectory stratum: `stopIdx_le_of_eval`
(kernel) — along a successful rfind search outputting
y from snd m, visited inputs at level k have
stopIdx <= y-(m+k) (fuel descent: each search step
consumes one fuel level, cf tries at visited inputs
persist upward, next-level stopIdx telescopes), and
cf succeeds (output 0) at (a,y) at remaining fuel.
Corollaries (kernel): `stopIdx_nestedRfind_eq_zero`
(stopIdx of nestedRfind delta cf is 0 for delta>=1:
nested eval either succeeds at snd x or fails, both
stopIdx 0) and `Env5sharpaux_nestedRfind_le`:
Env5sharpaux (nestedRfind delta cf) x
<= (stopIdx cf x F + 1) * Bsup(x) for ALL delta —
rfind nesting beyond level 1 is FREE (visited count
across nesting collapses to the first-level stopIdx,
not (sqrt F + 1)^delta as in Env5). Bsup is the
banked Env5aux cf value at the visited bound.
General forall-codes closed form still crosses via
the Env5 base term Bsup (EnvY tower, loop_28/29);
prec uniformity via EnvPrec2 composition is blocked
by Env5sharp fuel-nonmonotonicity (comp clamp).
Minimum stays 7; exact terms in loop_collapse_30. -/

theorem rfind_out_ge_snd : ∀ (F : Nat) (cf : OCode) (a m y q : Nat),
    OEvalnQ (fun _ => false) F (.rfind' cf) (Nat.pair a m) = some (y, q) →
    m ≤ y := by
  intro F
  induction F with
  | zero =>
    intro cf a m y q h
    simp [OEvalnQ] at h
  | succ G ihG =>
    intro cf a m y q h
    have hun : (Nat.pair a m).unpair = (a, m) := Nat.unpair_pair a m
    by_cases hgF : Nat.pair a m ≤ G
    · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
      | none => simp [OEvalnQ, hun, hgF, hf] at h
      | some pf =>
        obtain ⟨yv, qx⟩ := pf
        by_cases hy : yv = 0
        · simp [OEvalnQ, hun, hgF, hf, hy] at h
          obtain ⟨rfl, rfl⟩ := h
          exact le_refl _
        · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
              (Nat.pair a (m + 1)) with
          | none => simp [OEvalnQ, hun, hgF, hf, hy, hrec] at h
          | some pr =>
            obtain ⟨y2, q2⟩ := pr
            simp [OEvalnQ, hun, hgF, hf, hy, hrec] at h
            obtain ⟨h1, h2⟩ := h
            obtain rfl : y = y2 := h1.symm
            have hh := ihG cf a (m + 1) y q2 hrec
            omega
    · simp [OEvalnQ, hun, hgF] at h

theorem stopIdx_le_of_eval : ∀ (F : Nat) (cf : OCode) (a m y q : Nat),
    OEvalnQ (fun _ => false) F (.rfind' cf) (Nat.pair a m) = some (y, q) →
    (∀ k, k ≤ y - m → stopIdx cf (Nat.pair a (m + k)) F ≤ y - (m + k))
    ∧ ∃ q', OEvalnQ (fun _ => false) (F - (y - m)) cf (Nat.pair a y)
        = some (0, q') := by
  intro F
  induction F with
  | zero =>
    intro cf a m y q h
    simp [OEvalnQ] at h
  | succ G ihG =>
    intro cf a m y q h
    have hun : (Nat.pair a m).unpair = (a, m) := Nat.unpair_pair a m
    have hstop0 : stopIdx cf (Nat.pair a m) (G + 1) = y - m := by
      have hh := stopIdx_of_eval cf (Nat.pair a m) y q (G + 1) h
      simp only [Nat.unpair_pair] at hh
      exact hh
    by_cases hgF : Nat.pair a m ≤ G
    · cases hf : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a m) with
      | none => simp [OEvalnQ, hun, hgF, hf] at h
      | some pf =>
        obtain ⟨yv, qx⟩ := pf
        by_cases hy : yv = 0
        · subst hy
          have hym : y = m := by
            simp [OEvalnQ, hun, hgF, hf] at h
            omega
          refine ⟨fun k hk => ?_, qx, ?_⟩
          · have hk0 : k = 0 := by omega
            subst hk0
            show stopIdx cf (Nat.pair a m) (G + 1) ≤ y - m
            omega
          · have e : (G + 1) - (y - m) = G + 1 := by omega
            rw [e, hym]
            exact hf
        · cases hrec : OEvalnQ (fun _ => false) G (.rfind' cf)
              (Nat.pair a (m + 1)) with
          | none => simp [OEvalnQ, hun, hgF, hf, hy, hrec] at h
          | some pr =>
            obtain ⟨y2, q2⟩ := pr
            simp [OEvalnQ, hun, hgF, hf, hy, hrec] at h
            obtain ⟨h1, h2⟩ := h
            obtain rfl : y = y2 := h1.symm
            obtain ⟨ihTel, q', hcfy⟩ := ihG cf a (m + 1) y q2 hrec
            have hge : m + 1 ≤ y := rfind_out_ge_snd G cf a (m + 1) y q2 hrec
            refine ⟨fun k hk => ?_, q', ?_⟩
            · cases k with
              | zero =>
                show stopIdx cf (Nat.pair a m) (G + 1) ≤ y - m
                omega
              | succ k' =>
                have e1 : m + (k' + 1) = (m + 1) + k' := by omega
                rw [e1]
                by_cases hb : (m + 1) + k' < y
                · have hstep : stopIdx cf (Nat.pair a ((m + 1) + k')) (G + 1)
                      ≤ stopIdx cf (Nat.pair a ((m + 1) + k' + 1)) G + 1 := by
                    have hun' : (Nat.pair a ((m + 1) + k')).unpair
                        = (a, (m + 1) + k') := Nat.unpair_pair _ _
                    by_cases hgF' : Nat.pair a ((m + 1) + k') ≤ G
                    · cases hf' : OEvalnQ (fun _ => false) (G + 1) cf
                          (Nat.pair a ((m + 1) + k')) with
                      | none =>
                        have hev : OEvalnQ (fun _ => false) (G + 1) (.rfind' cf)
                            (Nat.pair a ((m + 1) + k')) = none := by
                          simp [OEvalnQ, hun', hgF', hf']
                        have h0 : stopIdx cf (Nat.pair a ((m + 1) + k')) (G + 1) = 0 := by
                          simp [stopIdx, hev]
                        omega
                      | some pf =>
                        obtain ⟨zv, qv⟩ := pf
                        by_cases hz : zv = 0
                        · have hev : OEvalnQ (fun _ => false) (G + 1) (.rfind' cf)
                              (Nat.pair a ((m + 1) + k'))
                            = some (((m + 1) + k'), qv) := by
                            simp [OEvalnQ, hun', hgF', hf', hz]
                          have h1 := stopIdx_of_eval cf (Nat.pair a ((m + 1) + k'))
                            ((m + 1) + k') qv (G + 1) hev
                          simp only [Nat.unpair_pair] at h1
                          omega
                        · cases hrec' : OEvalnQ (fun _ => false) G (.rfind' cf)
                              (Nat.pair a ((m + 1) + k' + 1)) with
                          | none =>
                            have hev : OEvalnQ (fun _ => false) (G + 1) (.rfind' cf)
                                (Nat.pair a ((m + 1) + k')) = none := by
                              simp [OEvalnQ, hun', hgF', hf', hz, hrec']
                            have h0 : stopIdx cf (Nat.pair a ((m + 1) + k')) (G + 1) = 0 := by
                              simp [stopIdx, hev]
                            omega
                          | some pr =>
                            obtain ⟨y', q'⟩ := pr
                            have hev : OEvalnQ (fun _ => false) (G + 1) (.rfind' cf)
                                (Nat.pair a ((m + 1) + k')) = some (y', qv + q') := by
                              simp [OEvalnQ, hun', hgF', hf', hz, hrec']
                            have h1 := stopIdx_of_eval cf (Nat.pair a ((m + 1) + k'))
                              y' (qv + q') (G + 1) hev
                            have h2 := stopIdx_of_eval cf (Nat.pair a ((m + 1) + k' + 1))
                              y' q' G hrec'
                            simp only [Nat.unpair_pair] at h1 h2
                            have hge := rfind_out_ge_snd G cf a ((m + 1) + k' + 1) y' q' hrec'
                            omega
                    · have hev : OEvalnQ (fun _ => false) (G + 1) (.rfind' cf)
                          (Nat.pair a ((m + 1) + k')) = none := by
                        simp [OEvalnQ, hun', hgF']
                      have h0 : stopIdx cf (Nat.pair a ((m + 1) + k')) (G + 1) = 0 := by
                        simp [stopIdx, hev]
                      omega
                  have e2 : (m + 1) + k' + 1 = (m + 1) + (k' + 1) := by omega
                  rw [e2] at hstep
                  have hIH := ihTel (k' + 1) (by omega)
                  omega
                · have hmy : (m + 1) + k' = y := by omega
                  rw [hmy]
                  have hcfy1 : OEvalnQ (fun _ => false) (G + 1) cf (Nat.pair a y)
                      = some (0, q') :=
                    OEvalnQ_persist_le (by omega) cf (Nat.pair a y) 0 q' hcfy
                  by_cases hgFy : Nat.pair a y ≤ G
                  · have hev : OEvalnQ (fun _ => false) (G + 1) (.rfind' cf)
                        (Nat.pair a y) = some (y, q') := by
                      have huny : (Nat.pair a y).unpair = (a, y) := Nat.unpair_pair a y
                      simp [OEvalnQ, huny, hgFy, hcfy1]
                    have hh := stopIdx_of_eval cf (Nat.pair a y) y q' (G + 1) hev
                    simp only [Nat.unpair_pair] at hh
                    omega
                  · have hev : OEvalnQ (fun _ => false) (G + 1) (.rfind' cf)
                        (Nat.pair a y) = none := by
                      have huny : (Nat.pair a y).unpair = (a, y) := Nat.unpair_pair a y
                      simp [OEvalnQ, huny, hgFy]
                    simp [stopIdx, hev]
            · have e : (G + 1) - (y - m) = G - (y - (m + 1)) := by omega
              rw [e]
              exact hcfy
    · simp [OEvalnQ, hun, hgF] at h

theorem stopIdx_nestedRfind_eq_zero : ∀ (δ : Nat) (cf : OCode) (x F : Nat),
    1 ≤ δ → stopIdx (nestedRfind δ cf) x F = 0 := by
  intro δ cf x F hδ
  obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
    ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
  cases hev : OEvalnQ (fun _ => false) F (.rfind' (nestedRfind δ cf))
      (Nat.pair a m) with
  | none => simp [stopIdx, hev]
  | some p =>
    obtain ⟨y, q⟩ := p
    obtain ⟨q', hcfy⟩ := (stopIdx_le_of_eval F (nestedRfind δ cf) a m y q hev).2
    have hge : y ≤ 0 := by
      obtain ⟨δ', rfl⟩ : ∃ δ', δ = δ' + 1 := ⟨δ - 1, by omega⟩
      exact rfind_out_ge_snd (F - (y - m)) (nestedRfind δ' cf) a y 0 q' hcfy
    have hh := stopIdx_of_eval (nestedRfind δ cf) (Nat.pair a m) y q F hev
    simp only [Nat.unpair_pair] at hh
    omega

theorem Env5sharpaux_nestedRfind_le {prevE : OCode → Nat → Nat} {F : Nat}
    (hp : ∀ c y, prevE c y ≤ Env5 (F - 1) c y y.unpair.2) :
    ∀ (δ D : Nat) (cf : OCode) (x : Nat), δ + codeSize cf ≤ D →
      Env5sharpaux prevE F D (nestedRfind δ cf) x
        ≤ (stopIdx cf x F + 1)
          * Env5aux (fun c B m => Env5 (F - 1) c B m) F (codeSize cf) cf
              ((Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2)
              (x.unpair.2 + stopIdx cf x F) := by
  intro δ
  induction δ with
  | zero =>
    intro D cf x hD
    refine le_trans (Env5sharpaux_le_Env5aux hp D cf x (by omega)) ?_
    refine le_trans (Env5aux_irrel (fun c B m => Env5 (F - 1) c B m) F D
        (codeSize cf) cf _ _ (by omega) le_rfl).le ?_
    refine le_trans (Env5aux_mono le_rfl
      (fun c B m B' m' hB hm => Env5_mono (F - 1) (F - 1) c B m B' m' le_rfl hB hm)
      (codeSize cf) cf x x.unpair.2
        ((Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2)
        (x.unpair.2 + stopIdx cf x F) ?_ ?_) ?_
    · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      refine le_trans (pair_le_sq_add _ _) ?_
      refine Nat.pow_le_pow_left ?_ 2
      have hfst : a ≤ Nat.sqrt (Nat.pair a m) := fst_le_sqrt_of_pair_le le_rfl
      simp only [Nat.unpair_pair]
      omega
    · omega
    · exact Nat.le_mul_of_pos_left _ (by omega)
  | succ δ ih =>
    intro D cf x hD
    cases δ with
    | zero =>
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show EBSumOfC (fun k => Env5sharpaux prevE F D' cf
            (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x F) ≤ _
      refine le_trans (EBSumOfC_le (M := Env5aux (fun c B m => Env5 (F - 1) c B m)
        F (codeSize cf) cf ((Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2)
          (x.unpair.2 + stopIdx cf x F)) ?_) (le_refl _)
      intro k hk
      refine le_trans (Env5sharpaux_le_Env5aux hp D' cf _ (by omega)) ?_
      refine le_trans (Env5aux_irrel (fun c B m => Env5 (F - 1) c B m) F D'
        (codeSize cf) cf _ _ (by omega) le_rfl).le ?_
      refine Env5aux_mono le_rfl
        (fun c B m B' m' hB hm => Env5_mono (F - 1) (F - 1) c B m B' m' le_rfl hB hm)
        (codeSize cf) cf _ _ _ _ ?_ ?_
      · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        refine le_trans (pair_le_sq_add _ _) ?_
        refine Nat.pow_le_pow_left ?_ 2
        have hfst : a ≤ Nat.sqrt (Nat.pair a m) := fst_le_sqrt_of_pair_le le_rfl
        have hk2 : k ≤ Nat.sqrt F :=
          le_trans hk (stopIdx_le_sqrt_rfind cf (Nat.pair a m) F)
        simp only [Nat.unpair_pair]
        omega
      · simp only [Nat.unpair_pair]
        omega
    | succ δ' =>
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show EBSumOfC (fun k => Env5sharpaux prevE F D' (nestedRfind (δ' + 1) cf)
            (Nat.pair x.unpair.1 (x.unpair.2 + k)))
          (stopIdx (nestedRfind (δ' + 1) cf) x F) ≤ _
      rw [stopIdx_nestedRfind_eq_zero (δ' + 1) cf x F (by omega)]
      show Env5sharpaux prevE F D' (nestedRfind (δ' + 1) cf)
          (Nat.pair x.unpair.1 (x.unpair.2 + 0)) ≤ _
      simp only [Nat.add_zero]
      rw [Nat.pair_unpair]
      exact ih D' cf x (by omega)

theorem Env5sharp_nestedRfind_le_gen : ∀ (F δ : Nat) (cf : OCode) (x : Nat),
    Env5sharp (F + 1) (nestedRfind δ cf) x
      ≤ (stopIdx cf x (F + 1) + 1)
        * Env5aux (fun c B m => Env5 F c B m) (F + 1) (codeSize cf) cf
            ((Nat.sqrt x + x.unpair.2 + Nat.sqrt (F + 1) + 1) ^ 2)
            (x.unpair.2 + stopIdx cf x (F + 1)) := by
  intro F δ cf x
  exact Env5sharpaux_nestedRfind_le (fun c y => Env5sharp_le_Env5 F c y)
    δ (codeSize (nestedRfind δ cf)) cf x (by rw [codeSize_nestedRfind])

/-! ## BudOk budget predicate + Env5sharp2 (loop_collapse_31)

ZOOM visited-trajectory stratum: `BudOk F d c x v`
(kernel def, recursion on bound d) — rfind nodes
require stopIdx cf x F <= v and visited subcalls at
budget v-k (telescope accounting, loop_30); pair
passes v to both subcalls; comp passes v to cg and
to cf at the clamped input; prec passes v to cf at
fst x (cg/prev budgets are budget-free in sharp2:
cg via banked Env5 value, prev via pointwise hp).
`stopSumB F d c x` (kernel def, sum-form upper
bound of the true max stopIdx-sum) satisfies
`BudOk_of_stopSumB`: stopSumB <= v -> BudOk v, so
every (c,x) admits a budget. `Env5sharp2aux`
charges rfind sums only to min(stopIdx, v) with
subcall budgets v-k; soundness
`Psi-v5aux_le_Env5sharp2aux` under BudOk (kernel),
`Psi-v5_le_Env5sharp2` + `Env5sharp2_le_Env5`
(majorant, kernel). Nested rfind bound carries
over delta-free (min(stopIdx,v)+1)*Bsup.
General forall-codes closed form still crosses via
Env5 base term; prec EnvPrec2 composition remains
blocked by fuel-nonmonotonicity (loop_30 D4).
Minimum stays 7. -/

def BudOk (F : Nat) : Nat → OCode → Nat → Nat → Prop
  | 0, _, _, _ => True
  | _, .zero, _, _ => True
  | _, .succ, _, _ => True
  | _, .left, _, _ => True
  | _, .right, _, _ => True
  | _, .query, _, _ => True
  | d + 1, .pair cf cg, x, v => BudOk F d cf x v ∧ BudOk F d cg x v
  | d + 1, .comp cf cg, x, v =>
      BudOk F d cg x v ∧ BudOk F d cf (min (out0Val cg x F) (F - 1)) v
  | d + 1, .prec cf cg, x, v => BudOk F d cf x.unpair.1 v
  | d + 1, .rfind' cf, x, v => stopIdx cf x F ≤ v
      ∧ ∀ k, k ≤ stopIdx cf x F →
        BudOk F d cf (Nat.pair x.unpair.1 (x.unpair.2 + k)) (v - k)

def stopSumB (F : Nat) : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | _, .zero, _ => 0
  | _, .succ, _ => 0
  | _, .left, _ => 0
  | _, .right, _ => 0
  | _, .query, _ => 0
  | d + 1, .pair cf cg, x => max (stopSumB F d cf x) (stopSumB F d cg x)
  | d + 1, .comp cf cg, x =>
      max (stopSumB F d cg x) (stopSumB F d cf (min (out0Val cg x F) (F - 1)))
  | d + 1, .prec cf cg, x => stopSumB F d cf x.unpair.1
  | d + 1, .rfind' cf, x => stopIdx cf x F
      + EBSumOfC (fun k => k + stopSumB F d cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
          (stopIdx cf x F)

theorem BudOk_of_stopSumB : ∀ (F d : Nat) (c : OCode) (x v : Nat),
    stopSumB F d c x ≤ v → BudOk F d c x v := by
  intro F d
  induction d with
  | zero => intro c x v _; trivial
  | succ d ih =>
    intro c x v hv
    cases c with
    | zero => trivial
    | succ => trivial
    | left => trivial
    | right => trivial
    | query => trivial
    | pair cf cg =>
      refine ⟨ih cf x v (le_trans (Nat.le_max_left _ _) hv),
        ih cg x v (le_trans (Nat.le_max_right _ _) hv)⟩
    | comp cf cg =>
      refine ⟨ih cg x v (le_trans (Nat.le_max_left _ _) hv),
        ih cf _ v (le_trans (Nat.le_max_right _ _) hv)⟩
    | prec cf cg =>
      exact ih cf x.unpair.1 v hv
    | rfind' cf =>
      have h2 : stopSumB F (d + 1) (.rfind' cf) x
          = stopIdx cf x F
            + EBSumOfC (fun k => k + stopSumB F d cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
                (stopIdx cf x F) := rfl
      refine ⟨by omega, fun k hk => ih cf _ (v - k) ?_⟩
      have h2 : stopSumB F (d + 1) (.rfind' cf) x
          = stopIdx cf x F
            + EBSumOfC (fun k => k + stopSumB F d cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
                (stopIdx cf x F) := rfl
      have h1 : k + stopSumB F d cf (Nat.pair x.unpair.1 (x.unpair.2 + k))
          ≤ EBSumOfC (fun k => k + stopSumB F d cf
              (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x F) :=
        le_EBSumOfC (g := fun k => k + stopSumB F d cf
          (Nat.pair x.unpair.1 (x.unpair.2 + k))) hk
      omega

def Env5sharp2aux (prevE : OCode → Nat → Nat) (F : Nat) :
    Nat → OCode → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | _, .zero, _, _ => 0
  | _, .succ, _, _ => 0
  | _, .left, _, _ => 0
  | _, .right, _, _ => 0
  | _, .query, _, _ => 1
  | d + 1, .pair cf cg, x, v =>
      Env5sharp2aux prevE F d cf x v + Env5sharp2aux prevE F d cg x v
  | d + 1, .comp cf cg, x, v =>
      Env5sharp2aux prevE F d cg x v
      + Env5sharp2aux prevE F d cf (min (out0Val cg x F) (F - 1)) v
  | d + 1, .prec cf cg, x, v =>
      (x.unpair.2 + 1)
        * (Env5sharp2aux prevE F d cf x.unpair.1 v
          + Env5aux (fun c B m => Env5 (F - 1) c B m) F d cg (F - 1)
              (Nat.sqrt (F - 1)))
      + EBSumOfC (fun j => prevE (.prec cf cg) (Nat.pair x.unpair.1 j))
          (x.unpair.2 - 1)
  | d + 1, .rfind' cf, x, v => EBSumOfC
      (fun k => Env5sharp2aux prevE F d cf (Nat.pair x.unpair.1 (x.unpair.2 + k)) (v - k))
      (min (stopIdx cf x F) v)

def Env5sharp2 : Nat → OCode → Nat → Nat
  | 0, _, _ => 0
  | F + 1, c, x => Env5sharp2aux (fun c x => Env5sharp2 F c x) (F + 1)
      (codeSize c) c x (stopSumB (F + 1) (codeSize c) c x)

theorem Ψv5aux_le_Env5sharp2aux {prevS : OCode → Nat → Nat}
    {prevE : OCode → Nat → Nat} {F : Nat}
    (hp : ∀ c x, prevS c x ≤ prevE c x)
    (hp5 : ∀ c B m y, y ≤ B → y.unpair.2 ≤ m → prevS c y ≤ Env5 (F - 1) c B m) :
    ∀ (d : Nat) (c : OCode) (x v : Nat), codeSize c ≤ d → BudOk F d c x v →
      Ψv5aux prevS F d c x ≤ Env5sharp2aux prevE F d c x v := by
  intro d
  induction d with
  | zero =>
    intro c x v hd _
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro c x v hd hbud
    cases c with
    | zero => exact le_refl _
    | succ => exact le_refl _
    | left => exact le_refl _
    | right => exact le_refl _
    | query => exact le_refl _
    | pair cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      exact Nat.add_le_add (ih cf x v hcf hbud.1) (ih cg x v hcg hbud.2)
    | comp cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      exact Nat.add_le_add (ih cg x v hcg hbud.1) (ih cf _ v hcf hbud.2)
    | prec cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have hfbound : Ψv5aux prevS F d cf x.unpair.1
          ≤ Env5sharp2aux prevE F d cf x.unpair.1 v :=
        ih cf x.unpair.1 v hcf hbud
      have hgbound : ∀ y, y ≤ F - 1 →
          Ψv5aux prevS F d cg y
            ≤ Env5aux (fun c B m => Env5 (F - 1) c B m) F d cg (F - 1)
                (Nat.sqrt (F - 1)) := by
        intro y hy
        have hsndy : y.unpair.2 ≤ Nat.sqrt (F - 1) :=
          Nat.le_sqrt.mpr (le_trans (snd_sq_le_pair y) hy)
        exact Ψv5aux_le_Env5aux hp5 d cg (F - 1) (Nat.sqrt (F - 1)) y hy hsndy hcg
      refine le_trans (EBprecG_le_sum_at hfbound hgbound x.unpair.2) ?_
      show (x.unpair.2 + 1)
          * (Env5sharp2aux prevE F d cf x.unpair.1 v
            + Env5aux (fun c B m => Env5 (F - 1) c B m) F d cg (F - 1)
                (Nat.sqrt (F - 1)))
        + EBSumOfC (fun j => prevS (.prec cf cg) (Nat.pair x.unpair.1 j))
            (x.unpair.2 - 1)
        ≤ (x.unpair.2 + 1)
          * (Env5sharp2aux prevE F d cf x.unpair.1 v
            + Env5aux (fun c B m => Env5 (F - 1) c B m) F d cg (F - 1)
                (Nat.sqrt (F - 1)))
        + EBSumOfC (fun j => prevE (.prec cf cg) (Nat.pair x.unpair.1 j))
            (x.unpair.2 - 1)
      exact Nat.add_le_add_left
        (EBSumOfC_mono_f_le (fun j _ => hp (.prec cf cg) (Nat.pair x.unpair.1 j))) _
    | rfind' cf =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hmin : min (stopIdx cf x F) v = stopIdx cf x F :=
        Nat.min_eq_left hbud.1
      show EBSumOfC (fun k => Ψv5aux prevS F d cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
            (stopIdx cf x F)
          ≤ EBSumOfC (fun k => Env5sharp2aux prevE F d cf
              (Nat.pair x.unpair.1 (x.unpair.2 + k)) (v - k))
            (min (stopIdx cf x F) v)
      rw [hmin]
      exact EBSumOfC_mono_f_le (fun k hk => ih cf _ (v - k) hcf (hbud.2 k hk))

theorem Ψv5_le_Env5sharp2 : ∀ (F : Nat) (c : OCode) (x : Nat),
    Ψv5 F c x ≤ Env5sharp2 F c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c x
    exact Ψv5aux_le_Env5sharp2aux (F := F + 1) (fun c x => ihF c x)
      (fun c B m y hB hm => Ψv5_le_Env5 F c B m y hB hm)
      (codeSize c) c x (stopSumB (F + 1) (codeSize c) c x) le_rfl
      (BudOk_of_stopSumB (F + 1) (codeSize c) c x _ le_rfl)

theorem tmCost_le_Env5sharp2 : ∀ (c : OCode) (F x : Nat),
    (tmCost (fun _ => false) F c x).2 ≤ Env5sharp2 F c x :=
  fun c F x => le_trans (tmCost_le_Ψv5 c F x) (Ψv5_le_Env5sharp2 F c x)

theorem Env5sharp2aux_le_Env5aux {prevE : OCode → Nat → Nat} {F : Nat}
    (hp : ∀ c y, prevE c y ≤ Env5 (F - 1) c y y.unpair.2) :
    ∀ (d : Nat) (c : OCode) (x v : Nat), codeSize c ≤ d →
      Env5sharp2aux prevE F d c x v
        ≤ Env5aux (fun c B m => Env5 (F - 1) c B m) F d c x x.unpair.2 := by
  intro d
  induction d with
  | zero =>
    intro c x v hd
    have := codeSize_pos c
    omega
  | succ d ih =>
    intro c x v hd
    cases c with
    | zero => exact le_refl _
    | succ => exact le_refl _
    | left => exact le_refl _
    | right => exact le_refl _
    | query => exact le_refl _
    | pair cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      exact Nat.add_le_add (ih cf x v hcf) (ih cg x v hcg)
    | comp cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have hmin : min (out0Val cg x F) (F - 1) ≤ F - 1 := Nat.min_le_right _ _
      have hsndmin : (min (out0Val cg x F) (F - 1)).unpair.2
          ≤ Nat.sqrt (F - 1) :=
        Nat.le_sqrt.mpr (le_trans (snd_sq_le_pair _) hmin)
      exact Nat.add_le_add (ih cg x v hcg)
        (le_trans (ih cf _ v hcf)
          (Env5aux_mono le_rfl
            (fun c B m B' m' hB hm => Env5_mono (F - 1) (F - 1) c B m B' m' le_rfl hB hm)
            d cf _ _ _ _ hmin hsndmin))
    | prec cf cg =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hcg : codeSize cg ≤ d := by simp only [codeSize] at hd; omega
      have hfst : x.unpair.1 ≤ Nat.sqrt x := by
        have h1 : Nat.pair x.unpair.1 x.unpair.2 ≤ x := by
          rwa [Nat.pair_unpair]
        exact fst_le_sqrt_of_pair_le h1
      have hsndfst : (x.unpair.1).unpair.2 ≤ Nat.sqrt (Nat.sqrt x) := by
        have h1 : Nat.pair (x.unpair.1).unpair.1 (x.unpair.1).unpair.2
            ≤ Nat.sqrt x := by
          rwa [Nat.pair_unpair]
        exact snd_le_sqrt_of_pair_le h1
      have hfbound : Env5sharp2aux prevE F d cf x.unpair.1 v
          ≤ Env5aux (fun c B m => Env5 (F - 1) c B m) F d cf (Nat.sqrt x)
              (Nat.sqrt (Nat.sqrt x)) :=
        le_trans (ih cf x.unpair.1 v hcf)
          (Env5aux_mono le_rfl
            (fun c B m B' m' hB hm => Env5_mono (F - 1) (F - 1) c B m B' m' le_rfl hB hm)
            d cf _ _ _ _ hfst hsndfst)
      have hprev : EBSumOfC (fun j => prevE (.prec cf cg) (Nat.pair x.unpair.1 j))
            (x.unpair.2 - 1)
          ≤ EBSumOfC (fun j => (fun c B m => Env5 (F - 1) c B m) (.prec cf cg) x j)
              (x.unpair.2 - 1) := by
        apply EBSumOfC_mono_f_le
        intro j hj
        have h1 := hp (.prec cf cg) (Nat.pair x.unpair.1 j)
        have hsnd : (Nat.pair x.unpair.1 j).unpair.2 = j := by
          rw [Nat.unpair_pair]
        rw [hsnd] at h1
        have hpair : Nat.pair x.unpair.1 j ≤ x := by
          have hle : Nat.pair x.unpair.1 j
              ≤ Nat.pair x.unpair.1 x.unpair.2 :=
            pair_mono_local le_rfl (by omega)
          rwa [Nat.pair_unpair] at hle
        exact le_trans h1
          (Env5_mono (F - 1) (F - 1) (.prec cf cg) (Nat.pair x.unpair.1 j) j x j
            le_rfl hpair le_rfl)
      show (x.unpair.2 + 1)
          * (Env5sharp2aux prevE F d cf x.unpair.1 v
            + Env5aux (fun c B m => Env5 (F - 1) c B m) F d cg (F - 1)
                (Nat.sqrt (F - 1)))
        + EBSumOfC (fun j => prevE (.prec cf cg) (Nat.pair x.unpair.1 j))
            (x.unpair.2 - 1)
        ≤ (x.unpair.2 + 1)
          * (Env5aux (fun c B m => Env5 (F - 1) c B m) F d cf (Nat.sqrt x)
              (Nat.sqrt (Nat.sqrt x))
            + Env5aux (fun c B m => Env5 (F - 1) c B m) F d cg (F - 1)
              (Nat.sqrt (F - 1)))
        + EBSumOfC (fun j => (fun c B m => Env5 (F - 1) c B m)
            (.prec cf cg) x j) (x.unpair.2 - 1)
      exact Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add hfbound le_rfl)) hprev
    | rfind' cf =>
      have hcf : codeSize cf ≤ d := by simp only [codeSize] at hd; omega
      have hfst : x.unpair.1 ≤ Nat.sqrt x := by
        have h1 : Nat.pair x.unpair.1 x.unpair.2 ≤ x := by
          rwa [Nat.pair_unpair]
        exact fst_le_sqrt_of_pair_le h1
      refine le_trans (EBSumOfC_le (M := Env5aux (fun c B m => Env5 (F - 1) c B m)
        F d cf ((Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2)
          (x.unpair.2 + Nat.sqrt F)) ?_) ?_
      · intro k hk
        have hk2 : k ≤ Nat.sqrt F :=
          le_trans (le_trans hk (Nat.min_le_left _ _)) (stopIdx_le_sqrt_rfind cf x F)
        have hpair : Nat.pair x.unpair.1 (x.unpair.2 + k)
            ≤ (Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2 := by
          refine le_trans (pair_le_sq_add _ _) ?_
          exact Nat.pow_le_pow_left (by omega) 2
        have hsnd2 : (Nat.pair x.unpair.1 (x.unpair.2 + k)).unpair.2
            ≤ x.unpair.2 + Nat.sqrt F := by
          rw [Nat.unpair_pair]
          omega
        exact le_trans (ih cf _ (v - k) hcf)
          (Env5aux_mono le_rfl
            (fun c B m B' m' hB hm => Env5_mono (F - 1) (F - 1) c B m B' m' le_rfl hB hm)
            d cf _ _ _ _ hpair hsnd2)
      · show (min (stopIdx cf x F) v + 1)
            * Env5aux (fun c B m => Env5 (F - 1) c B m) F d cf
              ((Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2)
              (x.unpair.2 + Nat.sqrt F)
          ≤ (Nat.sqrt F + 1)
            * Env5aux (fun c B m => Env5 (F - 1) c B m) F d cf
              ((Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2)
              (x.unpair.2 + Nat.sqrt F)
        refine Nat.mul_le_mul_right _ ?_
        have hh := stopIdx_le_sqrt_rfind cf x F
        omega

theorem Env5sharp2_le_Env5 : ∀ (F : Nat) (c : OCode) (x : Nat),
    Env5sharp2 F c x ≤ Env5 F c x x.unpair.2 := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c x
    exact Env5sharp2aux_le_Env5aux (F := F + 1) (fun c y => ihF c y) (codeSize c) c x _ le_rfl

theorem Env5sharp2aux_nestedRfind_le {prevE : OCode → Nat → Nat} {F : Nat}
    (hp : ∀ c y, prevE c y ≤ Env5 (F - 1) c y y.unpair.2) :
    ∀ (δ D : Nat) (cf : OCode) (x v : Nat), δ + codeSize cf ≤ D →
      Env5sharp2aux prevE F D (nestedRfind δ cf) x v
        ≤ (min (stopIdx cf x F) v + 1)
          * Env5aux (fun c B m => Env5 (F - 1) c B m) F (codeSize cf) cf
              ((Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2)
              (x.unpair.2 + stopIdx cf x F) := by
  intro δ
  induction δ with
  | zero =>
    intro D cf x v hD
    refine le_trans (Env5sharp2aux_le_Env5aux hp D cf x v (by omega)) ?_
    refine le_trans (Env5aux_irrel (fun c B m => Env5 (F - 1) c B m) F D
        (codeSize cf) cf _ _ (by omega) le_rfl).le ?_
    refine le_trans (Env5aux_mono le_rfl
      (fun c B m B' m' hB hm => Env5_mono (F - 1) (F - 1) c B m B' m' le_rfl hB hm)
      (codeSize cf) cf x x.unpair.2
        ((Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2)
        (x.unpair.2 + stopIdx cf x F) ?_ ?_) ?_
    · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      refine le_trans (pair_le_sq_add _ _) ?_
      refine Nat.pow_le_pow_left ?_ 2
      have hfst : a ≤ Nat.sqrt (Nat.pair a m) := fst_le_sqrt_of_pair_le le_rfl
      simp only [Nat.unpair_pair]
      omega
    · omega
    · exact Nat.le_mul_of_pos_left _ (by omega)
  | succ δ ih =>
    intro D cf x v hD
    cases δ with
    | zero =>
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show EBSumOfC (fun k => Env5sharp2aux prevE F D' cf
            (Nat.pair x.unpair.1 (x.unpair.2 + k)) (v - k))
          (min (stopIdx cf x F) v) ≤ _
      refine le_trans (EBSumOfC_le (M := Env5aux (fun c B m => Env5 (F - 1) c B m)
        F (codeSize cf) cf ((Nat.sqrt x + x.unpair.2 + Nat.sqrt F + 1) ^ 2)
          (x.unpair.2 + stopIdx cf x F)) ?_) (le_refl _)
      intro k hk
      refine le_trans (Env5sharp2aux_le_Env5aux hp D' cf _ (v - k) (by omega)) ?_
      refine le_trans (Env5aux_irrel (fun c B m => Env5 (F - 1) c B m) F D'
        (codeSize cf) cf _ _ (by omega) le_rfl).le ?_
      refine Env5aux_mono le_rfl
        (fun c B m B' m' hB hm => Env5_mono (F - 1) (F - 1) c B m B' m' le_rfl hB hm)
        (codeSize cf) cf _ _ _ _ ?_ ?_
      · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        refine le_trans (pair_le_sq_add _ _) ?_
        refine Nat.pow_le_pow_left ?_ 2
        have hfst : a ≤ Nat.sqrt (Nat.pair a m) := fst_le_sqrt_of_pair_le le_rfl
        have hk2 : k ≤ Nat.sqrt F :=
          le_trans (le_trans hk (Nat.min_le_left _ _)) (stopIdx_le_sqrt_rfind cf (Nat.pair a m) F)
        simp only [Nat.unpair_pair]
        omega
      · simp only [Nat.unpair_pair]
        omega
    | succ δ' =>
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      show EBSumOfC (fun k => Env5sharp2aux prevE F D' (nestedRfind (δ' + 1) cf)
            (Nat.pair x.unpair.1 (x.unpair.2 + k)) (v - k))
          (min (stopIdx (nestedRfind (δ' + 1) cf) x F) v) ≤ _
      rw [stopIdx_nestedRfind_eq_zero (δ' + 1) cf x F (by omega),
        Nat.min_eq_left (Nat.zero_le v)]
      show Env5sharp2aux prevE F D' (nestedRfind (δ' + 1) cf)
          (Nat.pair x.unpair.1 (x.unpair.2 + 0)) (v - 0) ≤ _
      simp only [Nat.add_zero, Nat.sub_zero]
      rw [Nat.pair_unpair]
      refine le_trans (ih D' cf x v (by omega)) ?_
      refine Nat.mul_le_mul_right _ ?_
      omega

theorem Env5sharp2_nestedRfind_le_gen : ∀ (F δ : Nat) (cf : OCode) (x : Nat),
    Env5sharp2 (F + 1) (nestedRfind δ cf) x
      ≤ (min (stopIdx cf x (F + 1)) (stopSumB (F + 1) (codeSize (nestedRfind δ cf)) (nestedRfind δ cf) x) + 1)
        * Env5aux (fun c B m => Env5 F c B m) (F + 1) (codeSize cf) cf
            ((Nat.sqrt x + x.unpair.2 + Nat.sqrt (F + 1) + 1) ^ 2)
            (x.unpair.2 + stopIdx cf x (F + 1)) := by
  intro F δ cf x
  exact Env5sharp2aux_nestedRfind_le (F := F + 1) (fun c y => Env5sharp2_le_Env5 F c y)
    δ (codeSize (nestedRfind δ cf)) cf x (stopSumB (F + 1) (codeSize (nestedRfind δ cf)) (nestedRfind δ cf) x)
    (by rw [codeSize_nestedRfind])





#print axioms eval_empty_le_Ψv3_aux



#print axioms eval_empty_le_Ψv3_aux
#print axioms tmCost_le_Ψv3
#print axioms Ψv3_straight_le
#print axioms prod_straight_Ψv3
#print axioms Ψv3_rfindNest_le
#print axioms Ψv3_precChain_zero_le
#print axioms Ψv3_precChain1_ge
#print axioms Ψv3_precSatCode_ge
#print axioms Ψv3_precSatCode_saturation
#print axioms Ψv3_not_lt_altQ_all
#print axioms precSatCode_tmCost_zero

#print axioms Ψv3_straight_le
#print axioms prod_straight_Ψv3
#print axioms EBprec_query_le_sum
#print axioms EBSumOfC_three_mul_pow_sub_two
#print axioms Ψv3_precChain1_le
#print axioms Ψv3_precChain_nest_le
#print axioms Ψv3_precChain_nest_lt_altQ
#print axioms Ψv3_satCode_lt_altQ
#print axioms Ψv3_satCode_lt
#print axioms Ψv3_comp_witness_val

#print axioms EBprecG_le_EBprec
#print axioms Ψv4_le_Ψv3
#print axioms Ψv4_straight_le
#print axioms prod_straight_Ψv4
#print axioms Ψv4_rfindNest_le
#print axioms Ψv4_precChain_zero_le
#print axioms Ψv4_precChain1_ge
#print axioms Ψv4_precChain1_le
#print axioms Ψv4_precChain_nest_lt_altQ
#print axioms Ψv4_satCode_lt_altQ
#print axioms eval_empty_le_Ψv4_aux
#print axioms tmCost_le_Ψv4
#print axioms Ψv4_precSatCode_lt_altQ
#print axioms Ψv4_precSatCode_lt
#print axioms EBprecG_le_sum
#print axioms EBSumOfC_pow4_add_le
#print axioms EnvPrec_le_pow
#print axioms Ψv4_prec_le_EnvPrec
#print axioms Ψv4_prec_straight_le_pow
#print axioms Ψv4_tpCode_le
#print axioms Ψv4_rfind_le
#print axioms EBprecG_le_sum_at
#print axioms EBT2_le_EnvE2
#print axioms Ψv4_le_Env4
#print axioms ΨU2_precChain_ge_pow
#print axioms EBT2_prec_ge_snd_mul
#print axioms Ψv4_rfindPrecChain_ge
#print axioms Ψv4_not_lt_altQ_all_rfind
#print axioms rfindPrecChain_tmCost
#print axioms Ψv5_precChain1_eq_Ψv4
#print axioms Ψv4_precChain1_ge_pow
#print axioms EBT2_precChain1_le_quad
#print axioms Ψv5_not_le_Ψv4
#print axioms Ψv5_not_mono
#print axioms Ψv4_not_mono
#print axioms OEvalnQ_persist_le
#print axioms prec_eval_levels
#print axioms rfind_eval_cf_levels
#print axioms Ψv5aux_guard_mono
#print axioms Ψv5_step_mono
#print axioms Ψv5_guard_mono
#print axioms eval_empty_le_Ψv5_aux
#print axioms tmCost_le_Ψv5
#print axioms Ψv5_le_Env5
#print axioms Ψv5_precChain_eq
#print axioms Ψv5_precSatCode_lt_altQ
#print axioms Ψv5_rfindNest_le
#print axioms Ψv5_satCode_lt_altQ
#print axioms Ψv5_rfindPrecChain_le
#print axioms Ψv5_rfindPrecChain_lt
#print axioms EnvPrec_mono_budgets
#print axioms EnvPrec_le_pow2
#print axioms Env5_prec_le_EnvPrec2
#print axioms Env5_mono
#print axioms Ψv5_nestedRfind_le_one
#print axioms Env5_nestedRfind_clock_ge
#print axioms Ψv5_nestedRfind_clock_lt
#print axioms EnvY_reset_comp
#print axioms EnvY_reset_rfind
#print axioms Env5aux_bound_clock
#print axioms Env5_bound_clock
#print axioms Ψv5aux_le_Env5sharpaux
#print axioms Ψv5_le_Env5sharp
#print axioms tmCost_le_Env5sharp
#print axioms Env5sharpaux_le_Env5aux
#print axioms Env5sharp_le_Env5
#print axioms Env5sharp_precChain1_zero_le
#print axioms Env5sharp_nestedRfind_le
#print axioms Env5sharp_nestedRfind_clock_lt
#print axioms rfind_out_ge_snd
#print axioms stopIdx_le_of_eval
#print axioms stopIdx_nestedRfind_eq_zero
#print axioms Env5sharpaux_nestedRfind_le
#print axioms Env5sharp_nestedRfind_le_gen
#print axioms BudOk_of_stopSumB
#print axioms Ψv5aux_le_Env5sharp2aux
#print axioms Ψv5_le_Env5sharp2
#print axioms tmCost_le_Env5sharp2
#print axioms Env5sharp2aux_le_Env5aux
#print axioms Env5sharp2_le_Env5
#print axioms Env5sharp2aux_nestedRfind_le
#print axioms Env5sharp2_nestedRfind_le_gen

end BothCollapseShadow





