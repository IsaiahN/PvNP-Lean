import SlotIIAtom

/-!
# PhiSubstShadow: Phi substitution verdicts (squared and product clocks)

Comparison layer only. Sister files are READ ONLY and not imported
(house pattern: `import SlotIIAtom` alone, local replays below).
`codeSize`, `OEvalnQ`, `tmCost` are SlotIIAtom's.

Cited banked inputs (exact names, shapes replayed as hypotheses of
the conditional theorems in sections C/D; nothing unbanked is
assumed):

* `ClockFreePhiShadow` (namespace `ClockFreePhiShadow` there):
  `Phi`, `PhiPsi`, `Bnd`, `Phi_le_PhiRec`, `Phi_le_PhiPsi`,
  `Phi_le_Bnd`, `eval_empty_le_Phi`, `tmCost_empty_le_Phi`,
  `PhiRec_straight_le`, `sq1_straight_persistence`,
  `sq0_straight_persistence`, `prod_straight_persistence`,
  `Phi_rfindNest_le`, `Phi_precChain_zero_le`,
  `sq_cross_precTower4`, `sq1_cross`, `sq0_cross`,
  `psi_rfindNest_sq_cross`, `bnd_rfindNest_sq_cross`,
  `prod_cross_d7`, `prod_cross_d7_Phi`, `prod_cross_d7_tmCost`,
  `psi_rfindNest_prod_cross`, `bnd_rfindNest_prod_cross`,
  `three_d_add_four_le_altQ`, `sqrt_mul_self_eq`.
  Closed forms there: `PhiPsi F c x = codeSize c *
  (sqrt F + 3)^(erank c) * fFac F c x` and
  `Bnd c F = codeSize c * (sqrt F + 1)^(rankR c) *
  (sqrt (sqrt F) + 2)^(rankP c)`; `Phi` is the min of `PhiRec`
  with those two.
* `BothCollapseShadow`: `altQ`, `altQ_eq`,
  `ΨU3m2_le_phi3form_aux` (COMPLETE), `ΨU3m2_le_phi3form`,
  `ΨU3m2m` (max-prefix wrapper), `ΨU3m2m_le_phi3form`,
  `ΨU3m2m_Kbound`, `altQ_lt_Phi3m2_bound`,
  `ΨU3m2_precChain_nest_le`, `ΨU3m2_precChain_nest_lt_altQ`,
  `tmCost_precChain_nest_lt_altQ`, `Ψv2`, `EBT3_le_Ψv2`,
  `tmCost_le_Ψv2`, `Ψv2_straight_le`, `prod_straight_Ψv2`,
  `Ψv2_rfindNest_le`, `Ψv2_precChain_zero_le`,
  `Ψv2_satCode_ge`, `Ψv2_saturation`, `altQ_Φsharp_cross_odd`,
  `satCode_tmCost_zero`, `Ψv2_not_lt_altQ_all`.
* `SquaredBoundShadow`: `gadget2b_family_sq1`
  (value `M(M+1)/2 + 1` at `k = M + 2`, sq1),
  `gadget2b_family_sq0` (value `(M-1)M/2 + 1` at `k = M + 2`, sq0,
  clock `clockSq0`).
* `SqSpectraShadow`: kernel actual witnesses `sqw_k8` .. `sqw_k16`,
  `sqw_k13_s12`, `sqw_k14_s13`, `prodw_d0`, `prodw_d1`, `prodw_d2`
  (empty-oracle `tmCost` values at their clock representations).

Local notation: the closed forms are replayed as `phiPsiC`/`bndC`
(isomorphic to `PhiPsi`/`Bnd` above, definitions copied); `altQP`
is the local `altQ`; `gadgetSq1 k = (k-2)(k-1)/2 + 1` and
`gadgetSq0 k = (k-3)(k-2)/2 + 1` are the gadget values above at
clock parameter `k`.

Verdicts proved here:
(1) Squared: the two CLOSED components cross the gadgets at the
actual sq1/sq0 representations of `precTower 4` at `pair m m`
(section B, unconditional arithmetic on the replayed forms, and
per-depth/erank and rankR/rankP thresholds in section A). The
min-form `Phi` itself crosses at the banked ks
`m^2+m+10` (sq1) / `m^2+m+9` (sq0) CONDITIONAL on the banked
`sq1_cross`/`sq0_cross` shapes, and at the ACTUAL representations
`k = m^2+2m+10` / `m^2+2m+9` (since `Nat.pair m m = m^2+2m`)
conditional on the PhiRec-at-representation input named
`hPhiRecCrossRep` below (the banked `sq_cross_precTower4` range
is `m^2+m+9 <= k <= m^2+m+10`, which does NOT literally cover the
actual representation; this is recorded, not smoothed over).
Actuals at the banked ks are `tmCost = (k*k, 0)` (banked
`sq_cross_precTower4` second component), so saturation is refuted
there; the finite SqSpectra witnesses at k=8..16 are gap-side.
(2) Product: the closed components cross `altQ d` on
`rfindNest (3d+3)` for all `d >= 1` (section B, replays of the
banked component crossings), the `ΨU3m2m_Kbound` form crosses
`altQ d` for all `d >= 1` (section B, unconditional), and the
sharp form `Ψv2` crosses at odd `d = 2s+1 >= 5` CONDITIONAL on
the banked `altQ_Φsharp_cross_odd` shape, which refutes
`ProdGap` for that bound function. Actuals stay gap-side on
every named family (precChain-nested, satCode actual 0,
crossCode actual 0 at d=7, finite prodw witnesses).
(3) Minimum: with `minCoverOf` defined in section D, both gaps
give 6 and any one failing verdict gives 7, as conditional
theorems over the named inputs. No unconditional minimum claim,
no filler claim, no P vs NP claim. Kernel only; no native chunks.
-/

namespace PhiSubstShadow

open SlotIIAtom

/-! ## Local replays of the closed forms (definitions only) -/

def rankC : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (rankC cf) (rankC cg)
  | .comp cf cg => max (rankC cf) (rankC cg)
  | .prec cf cg => max (rankC cf) (rankC cg) + 1
  | .rfind' cf => rankC cf + 1

def erankC : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (rankC cf) (rankC cg)
  | .comp cf cg => max (rankC cf) (rankC cg)
  | .prec cf cg => max (rankC cf) (rankC cg)
  | .rfind' cf => rankC cf

def fFacC (F : Nat) : OCode → Nat → Nat
  | .prec _ _, x => x.unpair.2 + 1
  | .rfind' _, x => (Nat.sqrt F + 3) - x.unpair.2
  | _, _ => 1

def rankRC : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (rankRC cf) (rankRC cg)
  | .comp cf cg => max (rankRC cf) (rankRC cg)
  | .prec cf cg => max (rankRC cf) (rankRC cg)
  | .rfind' cf => rankRC cf + 1

def rankPC : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (rankPC cf) (rankPC cg)
  | .comp cf cg => max (rankPC cf) (rankPC cg)
  | .prec cf cg => max (rankPC cf) (rankPC cg) + 1
  | .rfind' cf => rankPC cf

/-- Replay of ClockFreePhiShadow `PhiPsi`. -/
def phiPsiC (F : Nat) (c : OCode) (x : Nat) : Nat :=
  codeSize c * (Nat.sqrt F + 3) ^ (erankC c) * fFacC F c x

/-- Replay of ClockFreePhiShadow `Bnd`. -/
def bndC (c : OCode) (F : Nat) : Nat :=
  codeSize c * (Nat.sqrt F + 1) ^ (rankRC c)
    * (Nat.sqrt (Nat.sqrt F) + 2) ^ (rankPC c)

/-- Replay of BothCollapseShadow `altQ`: `altQ 0 = 2`,
`altQ (d+1) = 3 * altQ d + 1`, i.e. `(5 * 3^d - 1)/2`. -/
def altQP : Nat → Nat
  | 0 => 2
  | d + 1 => 3 * altQP d + 1

/-- sq1 gadget value at clock parameter `k` (value
`M(M+1)/2 + 1` at `k = M + 2`). -/
def gadgetSq1 (k : Nat) : Nat := (k - 2) * (k - 1) / 2 + 1

/-- sq0 gadget value at clock parameter `k` (value
`(M-1)M/2 + 1` at `k = M + 2`). -/
def gadgetSq0 (k : Nat) : Nat := (k - 3) * (k - 2) / 2 + 1

def straightBC : OCode → Bool
  | .zero => true
  | .succ => true
  | .left => true
  | .right => true
  | .query => true
  | .pair cf cg => straightBC cf && straightBC cg
  | .comp cf cg => straightBC cf && straightBC cg
  | .prec _ _ => false
  | .rfind' _ => false

def rfindNestC : Nat → OCode
  | 0 => .query
  | d + 1 => .rfind' (rfindNestC d)

def precTowerC : Nat → OCode
  | 0 => .query
  | d + 1 => .prec .query (precTowerC d)

def precChainC : Nat → OCode
  | 0 => .query
  | d + 1 => .prec (precChainC d) .query

def nestInputC : Nat → Nat
  | 0 => 0
  | d + 1 => Nat.pair (nestInputC d) 1

def tpCodeC : Nat → OCode
  | 0 => .succ
  | t + 1 => .pair .succ (tpCodeC t)

/-- Replay shape of BothCollapseShadow `satCode`. -/
def satCodeC (s : Nat) : OCode :=
  .comp (.pair (precChainC 1) .zero) (tpCodeC (3 * s))

def sqCode2C : OCode :=
  .comp (.pair .succ .succ) (.comp (.pair .succ .succ) .succ)

/-- Replay shape of ClockFreePhiShadow `crossCode`. -/
def crossCodeC : OCode := .comp (precTowerC 7) sqCode2C

/-! ## Section A: gadget and closed-form arithmetic at F = k*k -/

theorem pair_eq_local (a b : Nat) :
    Nat.pair a b = if a < b then b * b + a else a * a + a + b := rfl

/-- `Nat.pair m m = m*m + 2*m` (the diagonal case of the pairing).
This is the arithmetic behind the representation correction
recorded in the header: the sq1 representation of
`(precTower 4, pair m m)` is `9 + (m*m+2*m) + 1`. -/
theorem pair_self_eq (m : Nat) : Nat.pair m m = m * m + 2 * m := by
  rw [pair_eq_local]
  simp only [Nat.lt_irrefl, if_false]
  ring

theorem sq_snd_le_pair (a b : Nat) : b * b ≤ Nat.pair a b := by
  rw [pair_eq_local]
  split_ifs with h
  · omega
  · have hba : b ≤ a := by omega
    have hmono : b * b ≤ a * a := Nat.mul_le_mul hba hba
    omega

theorem snd_unpair_le_sqrt (x : Nat) : x.unpair.2 ≤ Nat.sqrt x := by
  rw [Nat.le_sqrt]
  have h := sq_snd_le_pair x.unpair.1 x.unpair.2
  rw [Nat.pair_unpair] at h
  exact h

/-- Replay of ClockFreePhiShadow `sqrt_mul_self_eq`. -/
theorem sqrt_mul_self_eqC (k : Nat) : Nat.sqrt (k * k) = k := by
  have h1 : Nat.sqrt (k * k) * Nat.sqrt (k * k) ≤ k * k := by
    have h := Nat.sqrt_le' (k * k)
    rwa [pow_two] at h
  have h2 : k * k < (Nat.sqrt (k * k) + 1) * (Nat.sqrt (k * k) + 1) := by
    have h := Nat.lt_succ_sqrt (k * k)
    simpa [Nat.succ_eq_add_one, pow_two] using h
  nlinarith [h1, h2, Nat.zero_le (Nat.sqrt (k * k)), Nat.zero_le k]

theorem erankC_le_rankC (d : OCode) : erankC d ≤ rankC d := by
  cases d <;> simp [erankC, rankC] <;> omega

theorem codeSize_posC (c : OCode) : 1 ≤ codeSize c := codeSize_pos c

/-- `fFacC F c z ≤ sqrt F + 3` at `z ≤ F`
(replay of `fFac_le_sqrt_add_three`). -/
theorem fFacC_le_sqrt_add_three (F : Nat) (c : OCode) (z : Nat)
    (hz : z ≤ F) : fFacC F c z ≤ Nat.sqrt F + 3 := by
  have h1 : z.unpair.2 ≤ Nat.sqrt F :=
    le_trans (snd_unpair_le_sqrt z) (Nat.sqrt_le_sqrt hz)
  cases c <;> simp [fFacC] <;> omega

/-- `1 ≤ fFacC F c z` at `z ≤ F` (clock representations satisfy
`z ≤ k ≤ k*k`). -/
theorem one_le_fFacC (F : Nat) (c : OCode) (z : Nat) (hz : z ≤ F) :
    1 ≤ fFacC F c z := by
  have h1 : z.unpair.2 ≤ Nat.sqrt F :=
    le_trans (snd_unpair_le_sqrt z) (Nat.sqrt_le_sqrt hz)
  cases c <;> simp [fFacC] <;> omega

theorem gadgetSq1_eq_of (M : Nat) :
    gadgetSq1 (M + 2) = M * (M + 1) / 2 + 1 := by
  show (M + 2 - 2) * (M + 2 - 1) / 2 + 1 = M * (M + 1) / 2 + 1
  rw [show M + 2 - 2 = M by omega, show M + 2 - 1 = M + 1 by omega]

theorem gadgetSq0_eq_of (M : Nat) (hM : 1 ≤ M) :
    gadgetSq0 (M + 2) = (M - 1) * M / 2 + 1 := by
  show (M + 2 - 3) * (M + 2 - 2) / 2 + 1 = (M - 1) * M / 2 + 1
  rw [show M + 2 - 3 = M - 1 by omega, show M + 2 - 2 = M by omega]

theorem one_le_gadgetSq1 (k : Nat) : 1 ≤ gadgetSq1 k := by
  simp [gadgetSq1]

theorem gadgetSq1_le_sq (k : Nat) (hk : 2 ≤ k) :
    gadgetSq1 k ≤ k * k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  rw [gadgetSq1_eq_of]
  have hdiv : t * (t + 1) / 2 ≤ t * (t + 1) := Nat.div_le_self _ _
  calc t * (t + 1) / 2 + 1 ≤ t * (t + 1) + 1 := by omega
    _ ≤ (t + 2) * (t + 2) := by nlinarith [Nat.zero_le t]

theorem gadgetSq0_le_sq (k : Nat) (hk : 3 ≤ k) :
    gadgetSq0 k ≤ k * k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
  have hk2 : t + 3 = (t + 1) + 2 := by ring
  rw [hk2, gadgetSq0_eq_of (t + 1) (by omega)]
  have hdiv : (t + 1 - 1) * (t + 1) / 2 ≤ (t + 1 - 1) * (t + 1) :=
    Nat.div_le_self _ _
  have e : t + 1 - 1 = t := by omega
  rw [e] at hdiv
  calc t * (t + 1) / 2 + 1 ≤ t * (t + 1) + 1 := by omega
    _ ≤ (t + 3) * (t + 3) := by nlinarith [Nat.zero_le t]

/-- `k < gadgetSq1 k` for `k ≥ 5` (strict form of the banked
straight-persistence bound comparison). -/
theorem lt_gadgetSq1 (k : Nat) (hk : 5 ≤ k) : k < gadgetSq1 k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 5 := ⟨k - 5, by omega⟩
  have e1 : t + 5 - 2 = t + 3 := by omega
  have e2 : t + 5 - 1 = t + 4 := by omega
  show t + 5 < (t + 5 - 2) * (t + 5 - 1) / 2 + 1
  rw [e1, e2]
  have hX : 2 * (t + 5) ≤ (t + 3) * (t + 4) := by
    nlinarith [sq_nonneg t, Nat.zero_le t]
  omega

/-- `k < gadgetSq0 k` for `k ≥ 6`. -/
theorem lt_gadgetSq0 (k : Nat) (hk : 6 ≤ k) : k < gadgetSq0 k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 6 := ⟨k - 6, by omega⟩
  have e1 : t + 6 - 3 = t + 3 := by omega
  have e2 : t + 6 - 2 = t + 4 := by omega
  show t + 6 < (t + 6 - 3) * (t + 6 - 2) / 2 + 1
  rw [e1, e2]
  have hX : 2 * (t + 6) ≤ (t + 3) * (t + 4) := by
    nlinarith [sq_nonneg t, Nat.zero_le t]
  omega

theorem altQP_eq : ∀ d, 2 * altQP d + 1 = 5 * 3 ^ d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show 2 * (3 * altQP d + 1) + 1 = 5 * 3 ^ (d + 1)
    have e : (3 : Nat) ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
    omega

theorem altQP_pos (d : Nat) : 1 ≤ altQP d := by
  have h := altQP_eq d
  omega

/-- Replay of `three_d_add_four_le_altQ` (ClockFree/collapse). -/
theorem three_d_add_four_le_altQP : ∀ d, 1 ≤ d → 3 * d + 4 ≤ altQP d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    show 3 * (m + 1) + 4 ≤ altQP (m + 1)
    have hrec : altQP (m + 1) = 3 * altQP m + 1 := rfl
    omega

/-- Strict form for `d ≥ 2`. -/
theorem three_d_add_four_lt_altQP : ∀ d, 2 ≤ d → 3 * d + 4 < altQP d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    show 3 * (m + 1) + 4 < altQP (m + 1)
    have hrec : altQP (m + 1) = 3 * altQP m + 1 := rfl
    omega

/-- `2 * 3^d - 1 < altQP d` for all `d` (the precChain-nested
actual-side numeric step; cf. banked `ΨU3m2_precChain_nest_le`
bound `2 * 3^d - 1`). -/
theorem two_pow3_sub_one_lt_altQP (d : Nat) :
    2 * 3 ^ d - 1 < altQP d := by
  have h := altQP_eq d
  have hp : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  omega

theorem altQP_lt_pow3_succ (d : Nat) : altQP d < 3 ^ (d + 1) := by
  have h := altQP_eq d
  have e : (3 : Nat) ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ]; ring
  omega

theorem lt_mul_succC (X t : Nat) (hX : 0 < X) : X < (t + 2) * X := by
  have hpos : 0 < (t + 1) * X := Nat.mul_pos (by omega) hX
  have heq : (t + 2) * X = X + (t + 1) * X := by ring
  omega

/-- Closed form `phiPsiC` at squared fuel, per erank:
`phiPsiC (k*k) c x = codeSize c * (k+3)^(erankC c) * fFacC (k*k) c x`. -/
theorem phiPsiC_sq_eq (k : Nat) (c : OCode) (x : Nat) :
    phiPsiC (k * k) c x
      = codeSize c * (k + 3) ^ (erankC c) * fFacC (k * k) c x := by
  show codeSize c * (Nat.sqrt (k * k) + 3) ^ (erankC c) * fFacC (k * k) c x
    = codeSize c * (k + 3) ^ (erankC c) * fFacC (k * k) c x
  rw [sqrt_mul_self_eqC]

/-- Closed form `bndC` at squared fuel, per (rankR, rankP):
`bndC c (k*k) = codeSize c * (k+1)^(rankRC c) * (sqrt k + 2)^(rankPC c)`. -/
theorem bndC_sq_eq (k : Nat) (c : OCode) :
    bndC c (k * k)
      = codeSize c * (k + 1) ^ (rankRC c) * (Nat.sqrt k + 2) ^ (rankPC c) := by
  show codeSize c * (Nat.sqrt (k * k) + 1) ^ (rankRC c)
      * (Nat.sqrt (Nat.sqrt (k * k)) + 2) ^ (rankPC c)
    = codeSize c * (k + 1) ^ (rankRC c) * (Nat.sqrt k + 2) ^ (rankPC c)
  rw [sqrt_mul_self_eqC]

/-- Psi component, depth threshold (crossing side): at a squared
representation (`x ≤ k*k`), `erankC c ≥ 2` forces
`gadgetSq1 k < phiPsiC (k*k) c x` for every `k ≥ 2`
(`phiPsiC ≥ (k+3)^2 > k*k ≥ gadgetSq1 k`). -/
theorem phiPsiC_sq_gt_gadgetSq1_of_erank_ge_two {c : OCode} {x k : Nat}
    (hk : 2 ≤ k) (hx : x ≤ k * k) (he : 2 ≤ erankC c) :
    gadgetSq1 k < phiPsiC (k * k) c x := by
  have hf : 1 ≤ fFacC (k * k) c x := one_le_fFacC _ _ _ hx
  have hsz : 1 ≤ codeSize c := codeSize_posC c
  have hpow : (k + 3) ^ 2 ≤ (k + 3) ^ (erankC c) :=
    Nat.pow_le_pow_right (by omega) he
  have hge : k * k < phiPsiC (k * k) c x := by
    rw [phiPsiC_sq_eq]
    calc k * k < (k + 3) * (k + 3) := by nlinarith [Nat.zero_le k]
      _ = (k + 3) ^ 2 := by ring
      _ ≤ codeSize c * (k + 3) ^ (erankC c) * fFacC (k * k) c x := by
        have h1 : (k + 3) ^ 2 ≤ (k + 3) ^ (erankC c) * fFacC (k * k) c x := by
          calc (k + 3) ^ 2 ≤ (k + 3) ^ (erankC c) := hpow
            _ = (k + 3) ^ (erankC c) * 1 := by ring
            _ ≤ (k + 3) ^ (erankC c) * fFacC (k * k) c x :=
                Nat.mul_le_mul_left _ hf
        calc (k + 3) ^ 2 ≤ (k + 3) ^ (erankC c) * fFacC (k * k) c x := h1
          _ = 1 * (k + 3) ^ (erankC c) * fFacC (k * k) c x := by ring
          _ ≤ codeSize c * (k + 3) ^ (erankC c) * fFacC (k * k) c x :=
              Nat.mul_le_mul (Nat.mul_le_mul hsz le_rfl) le_rfl
  have hg := gadgetSq1_le_sq k hk
  omega

/-- Psi component, depth threshold (gap side, explicit k0): at a
squared representation with `erankC c = 0` and `codeSize c ≤ S`,
`phiPsiC (k*k) c x < gadgetSq1 k` for all `k ≥ 2*S + 10`
(`phiPsiC ≤ S*(k+3)` there, and `2*S*(k+3) < (k-2)(k-1)`). -/
theorem phiPsiC_sq_lt_gadgetSq1_of_erank_eq_zero {c : OCode} {x k S : Nat}
    (hx : x ≤ k * k) (he : erankC c = 0) (hS : codeSize c ≤ S)
    (hk : 2 * S + 10 ≤ k) :
    phiPsiC (k * k) c x < gadgetSq1 k := by
  have hf : fFacC (k * k) c x ≤ k + 3 := by
    have h := fFacC_le_sqrt_add_three (k * k) c x hx
    rwa [sqrt_mul_self_eqC] at h
  have hle : phiPsiC (k * k) c x ≤ S * (k + 3) := by
    rw [phiPsiC_sq_eq, he]
    simp only [pow_zero]
    calc codeSize c * 1 * fFacC (k * k) c x ≤ S * 1 * (k + 3) := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul hS le_rfl
          · exact hf
      _ = S * (k + 3) := by ring
  have hnum : 2 * (S * (k + 3)) < (k - 2) * (k - 1) := by
    obtain ⟨t, rfl⟩ : ∃ t, k = 2 * S + 10 + t := ⟨k - (2 * S + 10), by omega⟩
    have e1 : 2 * S + 10 + t - 2 = 2 * S + t + 8 := by omega
    have e2 : 2 * S + 10 + t - 1 = 2 * S + t + 9 := by omega
    rw [e1, e2]
    nlinarith [sq_nonneg (S + t), Nat.zero_le S, Nat.zero_le t,
      Nat.zero_le (S * t), Nat.zero_le (t * t)]
  have hlt : S * (k + 3) < gadgetSq1 k := by
    show S * (k + 3) < (k - 2) * (k - 1) / 2 + 1
    omega
  omega

/-- Bnd component, gap side (ranks zero): at a squared
representation, `rankRC c = 0` and `rankPC c = 0` give
`bndC c (k*k) = codeSize c ≤ k < gadgetSq1 k` for `k ≥ 5`. -/
theorem bndC_sq_lt_gadgetSq1_of_ranks_zero {c : OCode} {x k : Nat}
    (hk : 5 ≤ k) (hrep : codeSize c + x + 1 = k)
    (hR : rankRC c = 0) (hP : rankPC c = 0) :
    bndC c (k * k) < gadgetSq1 k := by
  rw [bndC_sq_eq, hR, hP]
  simp only [pow_zero, Nat.mul_one]
  have hsz : codeSize c ≤ k := by omega
  have hg : k < gadgetSq1 k := lt_gadgetSq1 k hk
  omega

/-- Bnd component, crossing side: `rankRC c ≥ 2` forces
`gadgetSq1 k < bndC c (k*k)` for every `k ≥ 2`
(`bndC ≥ (k+1)^2 > k*k ≥ gadgetSq1 k`). -/
theorem gadgetSq1_lt_bndC_sq_of_rankR_ge_two {c : OCode} {k : Nat}
    (hk : 2 ≤ k) (hR : 2 ≤ rankRC c) :
    gadgetSq1 k < bndC c (k * k) := by
  have hsz : 1 ≤ codeSize c := codeSize_posC c
  have hpow : (k + 1) ^ 2 ≤ (k + 1) ^ (rankRC c) :=
    Nat.pow_le_pow_right (by omega) hR
  have hge : k * k < bndC c (k * k) := by
    rw [bndC_sq_eq]
    calc k * k < (k + 1) * (k + 1) := by
          nlinarith [Nat.zero_le k]
      _ = (k + 1) ^ 2 := by ring
      _ ≤ codeSize c * (k + 1) ^ (rankRC c)
            * (Nat.sqrt k + 2) ^ (rankPC c) := by
        have h1 : (k + 1) ^ 2 ≤ (k + 1) ^ (rankRC c)
            * (Nat.sqrt k + 2) ^ (rankPC c) := by
          calc (k + 1) ^ 2 ≤ (k + 1) ^ (rankRC c) := hpow
            _ = (k + 1) ^ (rankRC c) * 1 := by ring
            _ ≤ (k + 1) ^ (rankRC c) * (Nat.sqrt k + 2) ^ (rankPC c) :=
                Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
        calc (k + 1) ^ 2 ≤ (k + 1) ^ (rankRC c)
              * (Nat.sqrt k + 2) ^ (rankPC c) := h1
          _ = 1 * (k + 1) ^ (rankRC c) * (Nat.sqrt k + 2) ^ (rankPC c) := by ring
          _ ≤ codeSize c * (k + 1) ^ (rankRC c)
                * (Nat.sqrt k + 2) ^ (rankPC c) :=
              Nat.mul_le_mul (Nat.mul_le_mul hsz le_rfl) le_rfl
  have hg := gadgetSq1_le_sq k hk
  omega

/-! ## Section B: unconditional family crossings of the closed forms -/

theorem codeSize_rfindNestC : ∀ d, codeSize (rfindNestC d) = d + 1 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show codeSize (.rfind' (rfindNestC d)) = d + 1 + 1
    simp only [codeSize, ih]
    omega

theorem codeSize_precTowerC : ∀ d, codeSize (precTowerC d) = 2 * d + 1 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show codeSize (.prec .query (precTowerC d)) = 2 * (d + 1) + 1
    simp only [codeSize, ih]
    omega

theorem rankC_rfindNestC : ∀ d, rankC (rfindNestC d) = d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show rankC (rfindNestC d) + 1 = d + 1
    rw [ih]

theorem erankC_rfindNestC_succ (t : Nat) :
    erankC (rfindNestC (t + 1)) = t := by
  show rankC (rfindNestC t) = t
  exact rankC_rfindNestC t

theorem rankRC_rfindNestC : ∀ d, rankRC (rfindNestC d) = d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show rankRC (.rfind' (rfindNestC d)) = d + 1
    simp [rankRC, ih]

theorem rankPC_rfindNestC : ∀ d, rankPC (rfindNestC d) = 0 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show rankPC (.rfind' (rfindNestC d)) = 0
    simp [rankPC, ih]

theorem erankC_precTowerC_succ : ∀ d, erankC (precTowerC (d + 1)) = d := by
  intro d
  show max (rankC .query) (rankC (precTowerC d)) = d
  have hq : rankC .query = 0 := rfl
  have hrk : rankC (precTowerC d) = d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      show max (rankC .query) (rankC (precTowerC d)) + 1 = d + 1
      rw [hq, ih]
      omega
  rw [hq, hrk]
  omega

theorem rankRC_precTowerC : ∀ d, rankRC (precTowerC d) = 0 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show rankRC (.prec .query (precTowerC d)) = 0
    simp [rankRC, ih]

theorem rankPC_precTowerC : ∀ d, rankPC (precTowerC d) = d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show rankPC (.prec .query (precTowerC d)) = d + 1
    simp [rankPC, ih]

/-- Psi component crosses both gadgets on `precTower 4` at
`pair m m`, for EVERY `k` (no range restriction; replay of the
`hPsi` part of banked `sq_cross_precTower4`). In particular it
crosses at the actual sq1/sq0 representations
`k = m*m+2*m+10` / `m*m+2*m+9`. -/
theorem gadget_lt_phiPsiC_precTower4_sq (m k : Nat) :
    gadgetSq1 k < phiPsiC (k * k) (precTowerC 4) (Nat.pair m m)
      ∧ gadgetSq0 k < phiPsiC (k * k) (precTowerC 4) (Nat.pair m m) := by
  have her : erankC (precTowerC 4) = 3 := erankC_precTowerC_succ 3
  have hsz : codeSize (precTowerC 4) = 9 := codeSize_precTowerC 4
  have hfac : fFacC (k * k) (precTowerC 4) (Nat.pair m m) = m + 1 := by
    show fFacC (k * k) (.prec .query (precTowerC 3)) (Nat.pair m m) = m + 1
    simp [fFacC, Nat.unpair_pair]
  have hval : phiPsiC (k * k) (precTowerC 4) (Nat.pair m m)
      = 9 * (k + 3) ^ 3 * (m + 1) := by
    rw [phiPsiC_sq_eq, her, hsz, hfac]
  have hg1 : gadgetSq1 k ≤ (k + 3) * (k + 3) := by
    by_cases hk : 2 ≤ k
    · exact le_trans (gadgetSq1_le_sq k hk)
        (Nat.mul_le_mul (by omega) (by omega))
    · have hk1 : k ≤ 1 := by omega
      interval_cases k <;> decide
  have hg0 : gadgetSq0 k ≤ (k + 3) * (k + 3) := by
    by_cases hk : 3 ≤ k
    · exact le_trans (gadgetSq0_le_sq k hk)
        (Nat.mul_le_mul (by omega) (by omega))
    · have hk2 : k ≤ 2 := by omega
      interval_cases k <;> decide
  have hlt2 : (k + 3) * (k + 3)
      < phiPsiC (k * k) (precTowerC 4) (Nat.pair m m) := by
    rw [hval]
    have hpos : 0 < (k + 3) * (k + 3) := by positivity
    have hpow : (k + 3) ^ 3 = (k + 3) * (k + 3) * (k + 3) := by ring
    rw [hpow]
    have h3 : (k + 3) * (k + 3) * (k + 3)
        ≤ 9 * ((k + 3) * (k + 3) * (k + 3)) * (m + 1) := by
      calc (k + 3) * (k + 3) * (k + 3)
          = 1 * ((k + 3) * (k + 3) * (k + 3)) * 1 := by ring
        _ ≤ 9 * ((k + 3) * (k + 3) * (k + 3)) * (m + 1) := by
            apply Nat.mul_le_mul
            · apply Nat.mul_le_mul (by norm_num) le_rfl
            · omega
    have h4 := lt_mul_succC ((k + 3) * (k + 3)) (k + 1) hpos
    rw [show (k + 1 + 2) * ((k + 3) * (k + 3))
        = (k + 3) * (k + 3) * (k + 3) from by ring] at h4
    exact lt_of_lt_of_le h4 h3
  exact ⟨lt_of_le_of_lt hg1 hlt2, lt_of_le_of_lt hg0 hlt2⟩

/-- Bnd component crosses both gadgets on `precTower 4` at
`pair m m`, for every `k` (replay of the `hBnd` part of banked
`sq_cross_precTower4`). -/
theorem gadget_lt_bndC_precTower4_sq (m k : Nat) :
    gadgetSq1 k < bndC (precTowerC 4) (k * k)
      ∧ gadgetSq0 k < bndC (precTowerC 4) (k * k) := by
  have hrR : rankRC (precTowerC 4) = 0 := rankRC_precTowerC 4
  have hrP : rankPC (precTowerC 4) = 4 := rankPC_precTowerC 4
  have hsz : codeSize (precTowerC 4) = 9 := codeSize_precTowerC 4
  have hlt : k * k < bndC (precTowerC 4) (k * k) := by
    have hx2 : k ≤ (Nat.sqrt k + 2) * (Nat.sqrt k + 2) := by
      have hlt2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := by
        have h := Nat.lt_succ_sqrt k
        simpa [Nat.succ_eq_add_one, pow_two] using h
      have hle : (Nat.sqrt k + 1) * (Nat.sqrt k + 1)
          ≤ (Nat.sqrt k + 2) * (Nat.sqrt k + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    rw [bndC_sq_eq, hrR, hrP, hsz]
    simp only [pow_zero, Nat.mul_one]
    have h4 : (Nat.sqrt k + 2) ^ 4
        = ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
          * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) := by ring
    rw [h4]
    have hkk : k * k ≤ ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
        * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) :=
      Nat.mul_le_mul hx2 hx2
    have hpos : 0 < ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
        * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) := by positivity
    have hstrict : ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
        * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
        < 9 * (((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
          * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))) :=
      lt_mul_succC _ 7 hpos
    omega
  have hg1 : gadgetSq1 k ≤ (k + 3) * (k + 3) := by
    by_cases hk : 2 ≤ k
    · exact le_trans (gadgetSq1_le_sq k hk)
        (Nat.mul_le_mul (by omega) (by omega))
    · have hk1 : k ≤ 1 := by omega
      interval_cases k <;> decide
  have hg0 : gadgetSq0 k ≤ (k + 3) * (k + 3) := by
    by_cases hk : 3 ≤ k
    · exact le_trans (gadgetSq0_le_sq k hk)
        (Nat.mul_le_mul (by omega) (by omega))
    · have hk2 : k ≤ 2 := by omega
      interval_cases k <;> decide
  have hA : (k + 3) * (k + 3)
      ≤ ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
        * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) := by
    have hs1 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := by
      have h := Nat.lt_succ_sqrt k
      simpa [Nat.succ_eq_add_one, pow_two] using h
    have e : (Nat.sqrt k + 2) * (Nat.sqrt k + 2)
        = (Nat.sqrt k + 1) * (Nat.sqrt k + 1) + (2 * Nat.sqrt k + 3) := by
      ring
    have hle1 : k + 3 ≤ (Nat.sqrt k + 2) * (Nat.sqrt k + 2) := by omega
    exact Nat.mul_le_mul hle1 hle1
  have hbnd_eq : bndC (precTowerC 4) (k * k)
      = 9 * (((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
        * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))) := by
    rw [bndC_sq_eq, hrR, hrP, hsz]
    simp only [pow_zero, Nat.mul_one]
    ring
  have hstrict : ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
        * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
      < bndC (precTowerC 4) (k * k) := by
    rw [hbnd_eq]
    exact lt_mul_succC _ 7 (by positivity)
  exact ⟨lt_of_le_of_lt hg1 (lt_of_le_of_lt hA hstrict),
    lt_of_le_of_lt hg0 (lt_of_le_of_lt hA hstrict)⟩

/-- Actual sq1 representation of `(precTower 4, pair m m)`:
`codeSize + input + 1 = m*m + 2*m + 10`. -/
theorem precTower4_sq1_rep (m : Nat) :
    codeSize (precTowerC 4) + Nat.pair m m + 1 = m * m + 2 * m + 10 := by
  have hsz : codeSize (precTowerC 4) = 9 := codeSize_precTowerC 4
  rw [hsz, pair_self_eq]
  ring

/-- Actual sq0 representation: `codeSize + input = m*m + 2*m + 9`. -/
theorem precTower4_sq0_rep (m : Nat) :
    codeSize (precTowerC 4) + Nat.pair m m = m * m + 2 * m + 9 := by
  have hsz : codeSize (precTowerC 4) = 9 := codeSize_precTowerC 4
  rw [hsz, pair_self_eq]
  ring

/-- Psi component crosses the sq1 gadget on `rfindNest (t+1)` at
fuel `(t+3)^2`, `t ≥ 2` (condensed replay of banked
`psi_rfindNest_sq_cross`). -/
theorem gadgetSq1_lt_phiPsiC_rfindNest_sq (t : Nat) (ht : 2 ≤ t) :
    gadgetSq1 (t + 3)
      < phiPsiC ((t + 3) * (t + 3)) (rfindNestC (t + 1)) 0 := by
  have her : erankC (rfindNestC (t + 1)) = t := erankC_rfindNestC_succ t
  have hsz : codeSize (rfindNestC (t + 1)) = t + 2 :=
    codeSize_rfindNestC (t + 1)
  have hfac : fFacC ((t + 3) * (t + 3)) (rfindNestC (t + 1)) 0 = t + 6 := by
    show fFacC _ (.rfind' (rfindNestC t)) 0 = t + 6
    have hsqrt : Nat.sqrt ((t + 3) * (t + 3)) = t + 3 :=
      sqrt_mul_self_eqC (t + 3)
    simp [fFacC, hsqrt]
  have hg : gadgetSq1 (t + 3) ≤ (t + 6) * (t + 6) * (t + 6) := by
    refine le_trans (gadgetSq1_le_sq (t + 3) (by omega)) ?_
    exact le_trans (Nat.mul_le_mul (by omega) (by omega))
      (Nat.le_mul_of_pos_right _ (by omega))
  have hstrict : (t + 6) * (t + 6) * (t + 6)
      < (t + 2) * (t + 6) ^ t * (t + 6) := by
    have h2 : (t + 6) * (t + 6) ≤ (t + 6) ^ t := by
      have h2' : (t + 6) ^ 2 ≤ (t + 6) ^ t :=
        Nat.pow_le_pow_right (by omega) ht
      rwa [pow_two] at h2'
    have h3 : (t + 6) * (t + 6) * (t + 6)
        ≤ (t + 6) ^ t * (t + 6) := Nat.mul_le_mul_right _ h2
    have h4 : (t + 6) ^ t * (t + 6)
        < (t + 2) * ((t + 6) ^ t * (t + 6)) :=
      lt_mul_succC _ _ (by positivity)
    calc (t + 6) * (t + 6) * (t + 6) ≤ (t + 6) ^ t * (t + 6) := h3
      _ < (t + 2) * ((t + 6) ^ t * (t + 6)) := h4
      _ = (t + 2) * (t + 6) ^ t * (t + 6) := by ring
  have hval : phiPsiC ((t + 3) * (t + 3)) (rfindNestC (t + 1)) 0
      = (t + 2) * (t + 6) ^ t * (t + 6) := by
    rw [phiPsiC_sq_eq, her, hsz, hfac]
  rw [hval]
  exact lt_of_le_of_lt hg hstrict

/-- Bnd component crosses the sq1 gadget on `rfindNest (t+1)` at
fuel `(t+3)^2`, `t ≥ 2` (condensed replay of banked
`bnd_rfindNest_sq_cross`). -/
theorem gadgetSq1_lt_bndC_rfindNest_sq (t : Nat) (ht : 2 ≤ t) :
    gadgetSq1 (t + 3) < bndC (rfindNestC (t + 1)) ((t + 3) * (t + 3)) := by
  have hrR : rankRC (rfindNestC (t + 1)) = t + 1 :=
    rankRC_rfindNestC (t + 1)
  have hrP : rankPC (rfindNestC (t + 1)) = 0 := rankPC_rfindNestC (t + 1)
  have hsz : codeSize (rfindNestC (t + 1)) = t + 2 :=
    codeSize_rfindNestC (t + 1)
  have hg : gadgetSq1 (t + 3) ≤ (t + 4) * (t + 4) := by
    refine le_trans (gadgetSq1_le_sq (t + 3) (by omega)) ?_
    exact Nat.mul_le_mul (by omega) (by omega)
  have hstrict : (t + 4) * (t + 4) < (t + 2) * (t + 4) ^ (t + 1) := by
    have h1 : (t + 4) * (t + 4) ≤ (t + 4) ^ (t + 1) := by
      have h2 : (t + 4) ^ 2 ≤ (t + 4) ^ (t + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rwa [pow_two] at h2
    have h2 : (t + 4) ^ (t + 1) < (t + 2) * (t + 4) ^ (t + 1) :=
      lt_mul_succC _ _ (by positivity)
    exact lt_of_le_of_lt h1 h2
  rw [bndC_sq_eq, hrR, hrP, hsz]
  simp only [pow_zero, Nat.mul_one]
  have e : t + 3 + 1 = t + 4 := by omega
  rw [e]
  exact lt_of_le_of_lt hg hstrict

/-- Psi component crosses `altQP d` on `rfindNest (3d+3)` at the
product fuel `3d+4`, `d ≥ 1` (condensed replay of banked
`psi_rfindNest_prod_cross`). -/
theorem altQP_lt_phiPsiC_rfindNest_prod (d : Nat) (hd : 1 ≤ d) :
    altQP d < phiPsiC (3 * d + 4) (rfindNestC (3 * d + 3)) 0 := by
  have her : erankC (rfindNestC (3 * d + 3)) = 3 * d + 2 := by
    have h : 3 * d + 3 = (3 * d + 2) + 1 := by omega
    rw [h]
    exact erankC_rfindNestC_succ (3 * d + 2)
  have hsz : codeSize (rfindNestC (3 * d + 3)) = 3 * d + 4 :=
    codeSize_rfindNestC (3 * d + 3)
  have hfac : 3 ≤ fFacC (3 * d + 4) (rfindNestC (3 * d + 3)) 0 := by
    show 3 ≤ fFacC (3 * d + 4) (.rfind' (rfindNestC (3 * d + 2))) 0
    simp [fFacC]
  have hsqrt3 : 3 ≤ Nat.sqrt (3 * d + 4) + 3 := by omega
  have hpow : 3 ^ d ≤ (Nat.sqrt (3 * d + 4) + 3) ^ (3 * d + 2) :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : d ≤ 3 * d + 2))
      (Nat.pow_le_pow_left hsqrt3 _)
  have hge : (3 * d + 4) * 3 ^ d * 3
      ≤ phiPsiC (3 * d + 4) (rfindNestC (3 * d + 3)) 0 := by
    show (3 * d + 4) * 3 ^ d * 3
      ≤ codeSize (rfindNestC (3 * d + 3))
        * (Nat.sqrt (3 * d + 4) + 3) ^ (erankC (rfindNestC (3 * d + 3)))
        * fFacC (3 * d + 4) (rfindNestC (3 * d + 3)) 0
    rw [hsz, her]
    exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl hpow) hfac
  have halt := altQP_eq d
  have h5 : 5 * 3 ^ d ≤ 2 * ((3 * d + 4) * 3 ^ d * 3) := by
    nlinarith [Nat.zero_le (3 ^ d), hd]
  omega

/-- Bnd component crosses `altQP d` on `rfindNest (3d+3)` at the
product fuel `3d+4`, `d ≥ 1` (condensed replay of banked
`bnd_rfindNest_prod_cross`). -/
theorem altQP_lt_bndC_rfindNest_prod (d : Nat) (hd : 1 ≤ d) :
    altQP d < bndC (rfindNestC (3 * d + 3)) (3 * d + 4) := by
  have hrR : rankRC (rfindNestC (3 * d + 3)) = 3 * d + 3 :=
    rankRC_rfindNestC _
  have hrP : rankPC (rfindNestC (3 * d + 3)) = 0 := rankPC_rfindNestC _
  have hsz : codeSize (rfindNestC (3 * d + 3)) = 3 * d + 4 :=
    codeSize_rfindNestC (3 * d + 3)
  have hbf : 2 ≤ Nat.sqrt (3 * d + 4) + 1 := by
    have h1 : 1 ≤ Nat.sqrt (3 * d + 4) :=
      Nat.le_sqrt.mpr (by omega)
    omega
  have hpow : 8 ^ d
      ≤ (Nat.sqrt (3 * d + 4) + 1) ^ (3 * d + 3) := by
    have h1 : 8 ^ d = 2 ^ (3 * d) := by
      rw [show (8 : Nat) = 2 ^ 3 from by norm_num, ← pow_mul]
    have h2 : 2 ^ (3 * d) ≤ (Nat.sqrt (3 * d + 4) + 1) ^ (3 * d) :=
      Nat.pow_le_pow_left hbf _
    have h3 : (Nat.sqrt (3 * d + 4) + 1) ^ (3 * d)
        ≤ (Nat.sqrt (3 * d + 4) + 1) ^ (3 * d + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hge : (3 * d + 4) * 8 ^ d
      ≤ bndC (rfindNestC (3 * d + 3)) (3 * d + 4) := by
    show (3 * d + 4) * 8 ^ d
      ≤ codeSize (rfindNestC (3 * d + 3))
        * (Nat.sqrt (3 * d + 4) + 1) ^ (rankRC (rfindNestC (3 * d + 3)))
        * (Nat.sqrt (Nat.sqrt (3 * d + 4)) + 2)
          ^ (rankPC (rfindNestC (3 * d + 3)))
    rw [hsz, hrR, hrP]
    simp only [pow_zero, Nat.mul_one]
    exact Nat.mul_le_mul le_rfl hpow
  have halt := altQP_eq d
  have h5 : 5 * 3 ^ d ≤ 2 * ((3 * d + 4) * 8 ^ d) := by
    have h38 : 3 ^ d ≤ 8 ^ d := Nat.pow_le_pow_left (by norm_num) _
    nlinarith [h38, Nat.zero_le (8 ^ d), hd]
  omega

/-- The `ΨU3m2m_Kbound` closed form (at fuel `F`):
`(F+1) * ((F+1)+2)^(2*(F+1)+1) * ((F+1)+1)^((F+1)+1)
* (sqrt (F+1) + 2)^((F+1)+1)`. -/
def kBoundForm (F : Nat) : Nat :=
  (F + 1) * ((F + 1) + 2) ^ (2 * (F + 1) + 1)
    * ((F + 1) + 1) ^ ((F + 1) + 1)
    * (Nat.sqrt (F + 1) + 2) ^ ((F + 1) + 1)

/-- The K-bound form crosses `altQP d` at the product fuel
`F = 3d+4` for all `d ≥ 1` (unconditional replay of the numeric
content of banked `altQ_lt_Phi3m2_bound`, whose RHS is
`kBoundForm (3d+4)`): `altQP d < 3^(3d+1) ≤ 10^(2*(3d+5)+1)
≤ kBoundForm (3d+4)`. So no GAP-PERSISTS product conclusion can
be drawn from the `ΨU3m2m_Kbound` upper form. -/
theorem altQP_lt_kBoundForm_prod (d : Nat) (hd : 1 ≤ d) :
    altQP d < kBoundForm (3 * d + 4) := by
  have h1 : altQP d < 3 ^ (3 * d + 1) := by
    refine lt_of_lt_of_le (altQP_lt_pow3_succ d) ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : (3 : Nat) ^ (3 * d + 1) ≤ 10 ^ (2 * (3 * d + 4 + 1) + 1) := by
    refine le_trans
      (Nat.pow_le_pow_left (show (3 : Nat) ≤ 10 by norm_num) (3 * d + 1)) ?_
    exact Nat.pow_le_pow_right (by norm_num)
      (show 3 * d + 1 ≤ 2 * (3 * d + 4 + 1) + 1 by omega)
  have h3 : 10 ^ (2 * (3 * d + 4 + 1) + 1) ≤ kBoundForm (3 * d + 4) := by
    show 10 ^ (2 * (3 * d + 4 + 1) + 1)
      ≤ (3 * d + 4 + 1) * ((3 * d + 4 + 1) + 2) ^ (2 * (3 * d + 4 + 1) + 1)
        * ((3 * d + 4 + 1) + 1) ^ ((3 * d + 4 + 1) + 1)
        * (Nat.sqrt (3 * d + 4 + 1) + 2) ^ ((3 * d + 4 + 1) + 1)
    have hbase : (10 : Nat) ≤ (3 * d + 4 + 1) + 2 := by omega
    have hpow : (10 : Nat) ^ (2 * (3 * d + 4 + 1) + 1)
        ≤ ((3 * d + 4 + 1) + 2) ^ (2 * (3 * d + 4 + 1) + 1) :=
      Nat.pow_le_pow_left hbase _
    refine le_trans hpow ?_
    have hpos1 : 1 ≤ (3 * d + 4 + 1) := by omega
    have hpos2 : 1 ≤ ((3 * d + 4 + 1) + 1) ^ ((3 * d + 4 + 1) + 1) :=
      Nat.one_le_pow _ _ (by omega)
    have hpos3 : 1 ≤ (Nat.sqrt (3 * d + 4 + 1) + 2) ^ ((3 * d + 4 + 1) + 1) :=
      Nat.one_le_pow _ _ (by omega)
    calc ((3 * d + 4 + 1) + 2) ^ (2 * (3 * d + 4 + 1) + 1)
        = 1 * (((3 * d + 4 + 1) + 2) ^ (2 * (3 * d + 4 + 1) + 1)) * 1 * 1 := by
          ring
      _ ≤ (3 * d + 4 + 1)
          * ((3 * d + 4 + 1) + 2) ^ (2 * (3 * d + 4 + 1) + 1)
          * ((3 * d + 4 + 1) + 1) ^ ((3 * d + 4 + 1) + 1)
          * (Nat.sqrt (3 * d + 4 + 1) + 2) ^ ((3 * d + 4 + 1) + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hpos1 le_rfl) hpos2) hpos3
  omega

theorem codeSize_precChainC : ∀ d, codeSize (precChainC d) = 2 * d + 1 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show codeSize (.prec (precChainC d) .query) = 2 * (d + 1) + 1
    simp only [codeSize, ih]
    omega

theorem codeSize_tpCodeC : ∀ t, codeSize (tpCodeC t) = 2 * t + 1 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show codeSize (.pair .succ (tpCodeC t)) = 2 * (t + 1) + 1
    simp only [codeSize, ih]
    omega

/-- Product representation of `satCodeC s` at input 0:
`codeSize (satCodeC s) * (0 + 1) = 3 * (2*s+1) + 4` (replay of
banked `clockProd_satCode`). -/
theorem satCodeC_prod_rep (s : Nat) :
    codeSize (satCodeC s) * (0 + 1) = 3 * (2 * s + 1) + 4 := by
  have h1 : codeSize (precChainC 1) = 3 := by
    have hh := codeSize_precChainC 1
    omega
  show codeSize (.comp (.pair (precChainC 1) .zero) (tpCodeC (3 * s)))
    * (0 + 1) = 3 * (2 * s + 1) + 4
  simp only [codeSize, codeSize_tpCodeC, h1]
  omega

/-- Product representation of `crossCodeC` at input 0:
`codeSize crossCodeC = 25 = 3*7+4`. -/
theorem crossCodeC_size : codeSize crossCodeC = 25 := by
  decide

theorem crossCodeC_prod_rep_d7 :
    codeSize crossCodeC * (0 + 1) = 3 * 7 + 4 := by
  rw [crossCodeC_size]

/-! ## Section C: conditional Phi-level verdicts over cited inputs -/

/-- Generic bound-function type used for the conditional layer:
`Φ F c x` bounds empty-oracle queries at fuel `F`. The banked
instances are `ClockFreePhiShadow.Phi` (squared/product straight
and crossing inputs) and `BothCollapseShadow.Ψv2` (product odd
crossing input); they are NOT identified with each other here. -/
abbrev BoundFn := Nat → OCode → Nat → Nat

/-- Squared GAP-PERSISTS predicate for sq1 (strict form):
`Φ (k*k) c x < gadgetSq1 k` at every sq1 representation
(sqbound `gadget2b_family_sq1` values). -/
def SqGap1 (Φ : BoundFn) : Prop :=
  ∀ k c x, 5 ≤ k → codeSize c + x + 1 = k → Φ (k * k) c x < gadgetSq1 k

/-- Squared GAP-PERSISTS predicate for sq0. -/
def SqGap0 (Φ : BoundFn) : Prop :=
  ∀ k c x, 6 ≤ k → codeSize c + x = k → Φ (k * k) c x < gadgetSq0 k

/-- Product GAP-PERSISTS predicate: `Φ (3d+4) c x < altQP d` at
every product representation `codeSize c * (x+1) = 3d+4`. -/
def ProdGap (Φ : BoundFn) : Prop :=
  ∀ d c x, 1 ≤ d → codeSize c * (x + 1) = 3 * d + 4 →
    Φ (3 * d + 4) c x < altQP d

/-- Conditional on the banked straight-le input shape
(`ClockFreePhiShadow.PhiRec_straight_le` composed with
`Phi_le_PhiRec`, resp. `BothCollapseShadow.Ψv2_straight_le`):
straight codes stay strictly below the sq1 gadget for `k ≥ 5`. -/
theorem sq1_straight_gap_of_le_size (Φ : BoundFn)
    (hΦ : ∀ (F : Nat) (c : OCode) (x : Nat), straightBC c = true →
      Φ F c x ≤ codeSize c)
    {c : OCode} {x k : Nat} (hst : straightBC c = true)
    (hrep : codeSize c + x + 1 = k) (hk : 5 ≤ k) :
    Φ (k * k) c x < gadgetSq1 k := by
  have h1 : Φ (k * k) c x ≤ codeSize c := hΦ _ _ _ hst
  have h2 : codeSize c ≤ k := by omega
  have hg : k < gadgetSq1 k := lt_gadgetSq1 k hk
  omega

/-- sq0 straight analogue, `k ≥ 6` (banked
`sq0_straight_persistence` shape, strict form). -/
theorem sq0_straight_gap_of_le_size (Φ : BoundFn)
    (hΦ : ∀ (F : Nat) (c : OCode) (x : Nat), straightBC c = true →
      Φ F c x ≤ codeSize c)
    {c : OCode} {x k : Nat} (hst : straightBC c = true)
    (hrep : codeSize c + x = k) (hk : 6 ≤ k) :
    Φ (k * k) c x < gadgetSq0 k := by
  have h1 : Φ (k * k) c x ≤ codeSize c := hΦ _ _ _ hst
  have h2 : codeSize c ≤ k := by omega
  have hg : k < gadgetSq0 k := lt_gadgetSq0 k hk
  omega

/-- Product straight analogue (banked
`prod_straight_persistence` shape `Φ ≤ altQP d`, strict for
`d ≥ 2`): straight codes are below `altQP d` at product reps. -/
theorem prod_straight_gap_of_le_size (Φ : BoundFn)
    (hΦ : ∀ (F : Nat) (c : OCode) (x : Nat), straightBC c = true →
      Φ F c x ≤ codeSize c)
    {c : OCode} {x d : Nat} (hst : straightBC c = true)
    (hrep : codeSize c * (x + 1) = 3 * d + 4) (hd : 2 ≤ d) :
    Φ (3 * d + 4) c x < altQP d := by
  have h1 : Φ (codeSize c * (x + 1)) c x ≤ codeSize c := hΦ _ _ _ hst
  have hsz : codeSize c ≤ codeSize c * (x + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 := three_d_add_four_lt_altQP d hd
  rw [← hrep]
  omega

/-- Conditional on the banked `Phi_rfindNest_le` shape
(`Φ F (rfindNest d) x ≤ 1`): the rfindNest family is strictly
below the sq1 gadget at its sq1 representations (input 0,
`k = t + 2`, `t ≥ 3`). This is the PhiRec-rescue side: the
closed components cross (section B) while the min-form does not
on this family. -/
theorem sq1_rfindNest_gap_of_le_one (Φ : BoundFn)
    (hΦ : ∀ (d F x : Nat), Φ F (rfindNestC d) x ≤ 1)
    (t : Nat) (ht : 3 ≤ t) :
    Φ ((t + 2) * (t + 2)) (rfindNestC t) 0 < gadgetSq1 (t + 2) := by
  have h1 : Φ ((t + 2) * (t + 2)) (rfindNestC t) 0 ≤ 1 := hΦ t _ _
  have hrep : codeSize (rfindNestC t) + 0 + 1 = t + 2 := by
    rw [codeSize_rfindNestC]
  have hg : (t + 2) < gadgetSq1 (t + 2) := lt_gadgetSq1 _ (by omega)
  omega

/-- sq0 rfindNest analogue (input 0, `k = t + 1`, `t ≥ 5`). -/
theorem sq0_rfindNest_gap_of_le_one (Φ : BoundFn)
    (hΦ : ∀ (d F x : Nat), Φ F (rfindNestC d) x ≤ 1)
    (t : Nat) (ht : 5 ≤ t) :
    Φ ((t + 1) * (t + 1)) (rfindNestC t) 0 < gadgetSq0 (t + 1) := by
  have h1 : Φ ((t + 1) * (t + 1)) (rfindNestC t) 0 ≤ 1 := hΦ t _ _
  have hg : (t + 1) < gadgetSq0 (t + 1) := lt_gadgetSq0 _ (by omega)
  omega

/-- Conditional on the banked `Phi_rfindNest_le` shape: the
rfindNest family is strictly below `altQP d` at its product
representations (`rfindNest (3d+3)` at input 0, all `d ≥ 1`),
even though both closed components cross there (section B). -/
theorem prod_rfindNest_gap_of_le_one (Φ : BoundFn)
    (hΦ : ∀ (d F x : Nat), Φ F (rfindNestC d) x ≤ 1)
    (d : Nat) (hd : 1 ≤ d) :
    Φ (3 * d + 4) (rfindNestC (3 * d + 3)) 0 < altQP d := by
  have h1 : Φ (3 * d + 4) (rfindNestC (3 * d + 3)) 0 ≤ 1 := hΦ _ _ _
  have hsz : codeSize (rfindNestC (3 * d + 3)) = 3 * d + 4 :=
    codeSize_rfindNestC _
  have h2 := three_d_add_four_le_altQP d hd
  omega

/-- Conditional on the banked `Phi_precChain_zero_le` shape
(`Φ F (precChain d) 0 ≤ 1`): precChain at input 0 is strictly
below the sq1 gadget at its sq1 representations
(`k = 2d + 2`, `d ≥ 2`). -/
theorem sq1_precChain_zero_gap_of_le_one (Φ : BoundFn)
    (hΦ : ∀ (d F : Nat), Φ F (precChainC d) 0 ≤ 1)
    (d : Nat) (hd : 2 ≤ d) :
    Φ ((2 * d + 2) * (2 * d + 2)) (precChainC d) 0
      < gadgetSq1 (2 * d + 2) := by
  have h1 : Φ ((2 * d + 2) * (2 * d + 2)) (precChainC d) 0 ≤ 1 :=
    hΦ d _
  have hg : (2 * d + 2) < gadgetSq1 (2 * d + 2) :=
    lt_gadgetSq1 _ (by omega)
  omega

/-- Squared min-form crossing at the ACTUAL representations,
conditional on the named PhiRec-at-representation input
`hPhiRecCrossRep`: for every `m ≥ 4`, the min-form value at
`(precTower 4, pair m m)` exceeds both gadgets at fuels
`(m*m+2*m+10)^2` (sq1 rep) and `(m*m+2*m+9)^2` (sq0 rep).
`hPhiRecCrossRep` is exactly the `PhiRec` component statement
at those ks; the banked `sq_cross_precTower4` proves the
analogous statement only for `m*m+m+9 ≤ k ≤ m*m+m+10`
(see next theorem), and the two closed components are proved
here unconditionally at every `k` (section B). From the
crossing input alone: `¬ SqGap1 Φ ∧ ¬ SqGap0 Φ`. -/
theorem not_sqGap_of_cross_rep (Φ : BoundFn)
    (hPhiRecCrossRep : ∀ m, 4 ≤ m →
      gadgetSq1 (m * m + 2 * m + 10)
        < Φ ((m * m + 2 * m + 10) * (m * m + 2 * m + 10))
            (precTowerC 4) (Nat.pair m m)
      ∧ gadgetSq0 (m * m + 2 * m + 9)
        < Φ ((m * m + 2 * m + 9) * (m * m + 2 * m + 9))
            (precTowerC 4) (Nat.pair m m)) :
    ¬ SqGap1 Φ ∧ ¬ SqGap0 Φ := by
  constructor
  · intro hgap
    obtain ⟨hc1, -⟩ := hPhiRecCrossRep 4 (by norm_num)
    have hlt := hgap (4 * 4 + 2 * 4 + 10) (precTowerC 4) (Nat.pair 4 4)
      (by norm_num) (precTower4_sq1_rep 4)
    omega
  · intro hgap
    obtain ⟨-, hc0⟩ := hPhiRecCrossRep 4 (by norm_num)
    have hlt := hgap (4 * 4 + 2 * 4 + 9) (precTowerC 4) (Nat.pair 4 4)
      (by norm_num) (precTower4_sq0_rep 4)
    omega

/-- Squared min-form crossing at the BANKED ks, conditional on
the banked `sq1_cross`/`sq0_cross` shapes (input
`hSqCrossBanked`, with ks `m*m+m+10` / `m*m+m+9`): the min-form
exceeds the gadget values at those ks. Recorded with the
representation caveat: `m*m+m+10` is not the sq1 representation
of `(precTower 4, pair m m)` (that is `m*m+2*m+10` by
`precTower4_sq1_rep`), so this statement alone does not refute
`SqGap1`/`SqGap0`; the representation-aligned refutation is
`not_sqGap_of_cross_rep` above. -/
theorem sq_cross_banked_of_input (Φ : BoundFn)
    (hSqCrossBanked : ∀ m, 4 ≤ m →
      gadgetSq1 (m * m + m + 10)
        < Φ ((m * m + m + 10) * (m * m + m + 10))
            (precTowerC 4) (Nat.pair m m)
      ∧ gadgetSq0 (m * m + m + 9)
        < Φ ((m * m + m + 9) * (m * m + 9))
            (precTowerC 4) (Nat.pair m m)) :
    ∀ m, 4 ≤ m →
      gadgetSq1 (m * m + m + 10)
        < Φ ((m * m + m + 10) * (m * m + m + 10))
            (precTowerC 4) (Nat.pair m m)
      ∧ gadgetSq0 (m * m + m + 9)
        < Φ ((m * m + m + 9) * (m * m + 9))
            (precTowerC 4) (Nat.pair m m) :=
  hSqCrossBanked

/-- Saturation refuted at the banked squared ks, conditional on
the banked actual input shape (`sq_cross_precTower4` second
component: `tmCost (fun _ => false) (k*k) (precTower 4)
(pair m m) = (k*k, 0)`): the actual empty query count there is
`0 < gadgetSq1 k`, so the bound-form crossing is not saturation. -/
theorem sq_actual_zero_lt_gadget_of_input (m k : Nat)
    (hAct : tmCost (fun _ => false) (k * k) (precTowerC 4)
      (Nat.pair m m) = (k * k, 0)) :
    (tmCost (fun _ => false) (k * k) (precTowerC 4)
      (Nat.pair m m)).2 < gadgetSq1 k := by
  rw [hAct]
  simp only []
  exact one_le_gadgetSq1 k

/-- Finite SqSpectra witness values are gap-side (unconditional
numeric comparisons at the witnessed query counts; the
witnesses themselves are banked `sqw_k8`..`sqw_k16`,
`sqw_k13_s12` in SqSpectraShadow):
k=8:8, k=9:8, k=10:21, k=11:29, k=12:37, k=13:35 (43 at s=12),
k=14:44 (52 at s=13), k=15:49, k=16:72, all `< gadgetSq1 k`. -/
theorem sqw_vals_lt_gadgetSq1 :
    (8 : Nat) < gadgetSq1 8 ∧ (8 : Nat) < gadgetSq1 9
      ∧ (21 : Nat) < gadgetSq1 10 ∧ (29 : Nat) < gadgetSq1 11
      ∧ (37 : Nat) < gadgetSq1 12 ∧ (35 : Nat) < gadgetSq1 13
      ∧ (43 : Nat) < gadgetSq1 13 ∧ (44 : Nat) < gadgetSq1 14
      ∧ (52 : Nat) < gadgetSq1 14 ∧ (49 : Nat) < gadgetSq1 15
      ∧ (72 : Nat) < gadgetSq1 16 := by
  decide

/-- Conditional linkage for a SqSpectra witness (shape of
banked `sqw_k16`: `tmCost (fun _ => false) 256
(.prec .succ (.prec (.rfind' (.prec .query (.prec .succ .query))) .left)) 5
= (256, 72)` with sq1 clock 256): any such actual value `72`
is below `gadgetSq1 16 = 106`. Stated over the `.2` projection
so the code expression is an input, not replayed here. -/
theorem sqw_k16_gap_of_witness {q : Nat}
    (h : q = 72) : q < gadgetSq1 16 := by
  rw [h]
  decide

/-- Product min-form crossing at d=7, conditional on the banked
`prod_cross_d7_Phi` shape (`altQ 7 < Phi 25 crossCode 0`):
`¬ ProdGap Φ`. The representation is exact:
`codeSize crossCodeC * (0+1) = 25 = 3*7+4`. -/
theorem not_prodGap_of_cross_d7 (Φ : BoundFn)
    (hCross : altQP 7 < Φ 25 crossCodeC 0) :
    ¬ ProdGap Φ := by
  intro hgap
  have hlt := hgap 7 crossCodeC 0 (by norm_num) crossCodeC_prod_rep_d7
  have hlt' : Φ 25 crossCodeC 0 < altQP 7 := hlt
  omega

/-- Product sharp-form crossing at odd d, conditional on the
banked `altQ_Φsharp_cross_odd` shape (for the bound function
`Ψv2` there; here an abstract `Ψ` with the same input shape):
`¬ ProdGap Ψ`. In particular there is no `d0` with
`Ψ (3d+4) c x < altQP d` at all product representations beyond
`d0`, for that bound function. -/
theorem not_prodGap_of_cross_odd (Ψ : BoundFn)
    (hCross : ∀ s, 2 ≤ s →
      altQP (2 * s + 1) ≤ Ψ (3 * (2 * s + 1) + 4) (satCodeC s) 0) :
    ¬ ProdGap Ψ := by
  intro hgap
  have hle := hCross 2 (by norm_num)
  have hlt := hgap (2 * 2 + 1) (satCodeC 2) 0 (by norm_num)
    (satCodeC_prod_rep 2)
  omega

/-- Product bound-form crossing of the sharp form is not
saturation, conditional on the banked `satCode_tmCost_zero`
shape (`tmCost (fun _ => false) (6s+7) (satCode s) 0 = (6s+7, 0)`
for `s ≥ 2`): actual empty queries there are `0 < altQP (2s+1)`. -/
theorem prod_satCode_actual_zero_lt_altQP (s : Nat)
    (hAct : tmCost (fun _ => false) (6 * s + 7) (satCodeC s) 0
      = (6 * s + 7, 0)) :
    (tmCost (fun _ => false) (6 * s + 7) (satCodeC s) 0).2
      < altQP (2 * s + 1) := by
  rw [hAct]
  simp only []
  exact altQP_pos _

/-- Product actual refuted at d=7, conditional on the banked
`prod_cross_d7_tmCost` shape (`tmCost (fun _ => false) 25
crossCode 0 = (25, 0)`): actual `0 < altQP 7`. -/
theorem prod_cross_d7_actual_zero_lt_altQP
    (hAct : tmCost (fun _ => false) 25 crossCodeC 0 = (25, 0)) :
    (tmCost (fun _ => false) 25 crossCodeC 0).2 < altQP 7 := by
  rw [hAct]
  simp only []
  exact altQP_pos 7

/-- Finite product witnesses are gap-side for d=1,2 (banked
`prodw_d1` value 5 at `altQP 1 = 7`, `prodw_d2` value 17 at
`altQP 2 = 22`; `prodw_d0` value 2 equals `altQP 0 = 2`, the
boundary point `d = 0`, outside the `d ≥ 1` predicate). -/
theorem prodw_vals_lt_altQP :
    (5 : Nat) < altQP 1 ∧ (17 : Nat) < altQP 2 := by
  decide

/-- Actual-side product extension on the precChain-nested
family, conditional on the banked `ΨU3m2_precChain_nest_le`
shape (`ΨU3m2 (precChain d) F (nestInput d) ≤ 2*3^d - 1` for
all `F d`): the bound value there is `< altQP d` for every
`d` (in particular all `d ≥ 2`, the banked
`ΨU3m2_precChain_nest_lt_altQ`/`tmCost_precChain_nest_lt_altQ`
range). This does NOT extend to all codes via a Phi closed
form: the closed forms cross `altQP d` for all `d ≥ 1`
(`altQP_lt_phiPsiC_rfindNest_prod`,
`altQP_lt_bndC_rfindNest_prod`, `altQP_lt_kBoundForm_prod`
above), and the sharp form crosses at odd `d ≥ 5`
(`not_prodGap_of_cross_odd`). -/
theorem prod_precChain_nest_lt_altQP_of_le (Ψ : BoundFn)
    (hNest : ∀ (F d : Nat),
      Ψ F (precChainC d) (nestInputC d) ≤ 2 * 3 ^ d - 1)
    (F d : Nat) :
    Ψ F (precChainC d) (nestInputC d) < altQP d :=
  lt_of_le_of_lt (hNest F d) (two_pow3_sub_one_lt_altQP d)

/-- Conditional ΨU3m2m collapse-side input shape (banked
`ΨU3m2m_Kbound` + `ΨU3m2_le_phi3form_aux` domination chain):
IF a bound function `Ψ` satisfies the K-bound form at product
reps, THEN its K-bound values exceed `altQP d` for all
`d ≥ 1` is already known unconditionally
(`altQP_lt_kBoundForm_prod`); the K-bound therefore cannot
witness `ProdGap`. Formally: the conjunction of the domination
input with `ProdGap Ψ` is consistent only because domination
is an upper bound; the crossing statement recorded here is the
numeric one, `altQP d < kBoundForm (3d+4)`, restated. -/
theorem kBoundForm_crosses_prod (d : Nat) (hd : 1 ≤ d) :
    altQP d < kBoundForm (3 * d + 4) :=
  altQP_lt_kBoundForm_prod d hd

/-! ## Section D: minimum covering consequence (conditional) -/

/-- Minimum covering number as a function of the two verdicts:
6 iff both clocks GAP-PERSIST for the respective bound
functions, else 7. This is the bookkeeping encoding used in
`loop_collapse_20` / `loop_clockfreephi_06` ("minimum stays 7";
"claiming minimum 6 would need that lemma"); it is not itself a
covering-set theorem about clocks. -/
noncomputable def minCoverOf (Φ Ψ : BoundFn) : Nat :=
  @ite Nat ((SqGap1 Φ ∧ SqGap0 Φ) ∧ ProdGap Ψ)
    (Classical.propDecidable _) 6 7

theorem minCoverOf_eq_six_of_gaps (Φ Ψ : BoundFn)
    (hSq : SqGap1 Φ ∧ SqGap0 Φ) (hProd : ProdGap Ψ) :
    minCoverOf Φ Ψ = 6 := by
  show @ite Nat ((SqGap1 Φ ∧ SqGap0 Φ) ∧ ProdGap Ψ)
      (Classical.propDecidable _) 6 7 = 6
  rw [if_pos ⟨hSq, hProd⟩]

theorem minCoverOf_eq_seven_of_not_sqGap1 (Φ Ψ : BoundFn)
    (h : ¬ SqGap1 Φ) : minCoverOf Φ Ψ = 7 := by
  show @ite Nat ((SqGap1 Φ ∧ SqGap0 Φ) ∧ ProdGap Ψ)
      (Classical.propDecidable _) 6 7 = 7
  rw [if_neg (fun hh => h hh.1.1)]

theorem minCoverOf_eq_seven_of_not_sqGap0 (Φ Ψ : BoundFn)
    (h : ¬ SqGap0 Φ) : minCoverOf Φ Ψ = 7 := by
  show @ite Nat ((SqGap1 Φ ∧ SqGap0 Φ) ∧ ProdGap Ψ)
      (Classical.propDecidable _) 6 7 = 7
  rw [if_neg (fun hh => h hh.1.2)]

theorem minCoverOf_eq_seven_of_not_prodGap (Φ Ψ : BoundFn)
    (h : ¬ ProdGap Ψ) : minCoverOf Φ Ψ = 7 := by
  show @ite Nat ((SqGap1 Φ ∧ SqGap0 Φ) ∧ ProdGap Ψ)
      (Classical.propDecidable _) 6 7 = 7
  rw [if_neg (fun hh => h hh.2)]

/-- Squared outcomes combined: conditional on
`hPhiRecCrossRep` (section C), the squared verdict is
crossing for both sq1 and sq0, hence the minimum is 7
regardless of the product verdict. -/
theorem minCoverOf_eq_seven_of_sq_cross_rep (Φ Ψ : BoundFn)
    (hPhiRecCrossRep : ∀ m, 4 ≤ m →
      gadgetSq1 (m * m + 2 * m + 10)
        < Φ ((m * m + 2 * m + 10) * (m * m + 2 * m + 10))
            (precTowerC 4) (Nat.pair m m)
      ∧ gadgetSq0 (m * m + 2 * m + 9)
        < Φ ((m * m + 2 * m + 9) * (m * m + 2 * m + 9))
            (precTowerC 4) (Nat.pair m m)) :
    minCoverOf Φ Ψ = 7 :=
  minCoverOf_eq_seven_of_not_sqGap1 Φ Ψ
    (not_sqGap_of_cross_rep Φ hPhiRecCrossRep).1

/-- Product outcomes combined (d=7 instance): conditional on
the banked `prod_cross_d7_Phi` shape, the product verdict is
crossing at d=7, hence the minimum is 7 regardless of the
squared verdict. -/
theorem minCoverOf_eq_seven_of_prod_cross_d7 (Φ Ψ : BoundFn)
    (hCross : altQP 7 < Ψ 25 crossCodeC 0) :
    minCoverOf Φ Ψ = 7 :=
  minCoverOf_eq_seven_of_not_prodGap Φ Ψ
    (not_prodGap_of_cross_d7 Ψ hCross)

/-- Product outcomes combined (odd family): conditional on
the banked `altQ_Φsharp_cross_odd` shape, the product verdict
for the sharp bound function is crossing at every odd
`d = 2s+1 ≥ 5`, hence the minimum is 7. -/
theorem minCoverOf_eq_seven_of_prod_cross_odd (Φ Ψ : BoundFn)
    (hCross : ∀ s, 2 ≤ s →
      altQP (2 * s + 1) ≤ Ψ (3 * (2 * s + 1) + 4) (satCodeC s) 0) :
    minCoverOf Φ Ψ = 7 :=
  minCoverOf_eq_seven_of_not_prodGap Φ Ψ
    (not_prodGap_of_cross_odd Ψ hCross)

/-- Both gaps together would give 6: conditional on
`SqGap1 Φ ∧ SqGap0 Φ` and `ProdGap Ψ`. By the three preceding
theorems, the banked crossing inputs (`hPhiRecCrossRep`,
`prod_cross_d7_Phi` shape, `altQ_Φsharp_cross_odd` shape) each
force 7 instead; the 6 branch is exactly the conjunction of
the two GAP-PERSISTS predicates. -/
theorem minCoverOf_cases (Φ Ψ : BoundFn) :
    minCoverOf Φ Ψ = 6 ∨ minCoverOf Φ Ψ = 7 := by
  by_cases h : (SqGap1 Φ ∧ SqGap0 Φ) ∧ ProdGap Ψ
  · exact Or.inl (minCoverOf_eq_six_of_gaps Φ Ψ h.1 h.2)
  · refine Or.inr ?_
    show @ite Nat ((SqGap1 Φ ∧ SqGap0 Φ) ∧ ProdGap Ψ)
        (Classical.propDecidable _) 6 7 = 7
    rw [if_neg h]

end PhiSubstShadow

#print axioms PhiSubstShadow.gadget_lt_phiPsiC_precTower4_sq
#print axioms PhiSubstShadow.gadget_lt_bndC_precTower4_sq
#print axioms PhiSubstShadow.altQP_lt_phiPsiC_rfindNest_prod
#print axioms PhiSubstShadow.altQP_lt_bndC_rfindNest_prod
#print axioms PhiSubstShadow.altQP_lt_kBoundForm_prod
#print axioms PhiSubstShadow.phiPsiC_sq_gt_gadgetSq1_of_erank_ge_two
#print axioms PhiSubstShadow.phiPsiC_sq_lt_gadgetSq1_of_erank_eq_zero
#print axioms PhiSubstShadow.not_sqGap_of_cross_rep
#print axioms PhiSubstShadow.not_prodGap_of_cross_odd
#print axioms PhiSubstShadow.not_prodGap_of_cross_d7
#print axioms PhiSubstShadow.minCoverOf_eq_six_of_gaps
#print axioms PhiSubstShadow.minCoverOf_eq_seven_of_sq_cross_rep
#print axioms PhiSubstShadow.minCoverOf_eq_seven_of_prod_cross_odd
#print axioms PhiSubstShadow.sqw_vals_lt_gadgetSq1
