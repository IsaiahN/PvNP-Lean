import SlotIIAtom

/-!
# Clock-free Phi: the `rfind'` case (conditional-on-IH form)

Evaluator: `OEvalnQ (fun _ => false) F c x` (empty oracle).
`queriesEmpty F c x := (tmCost (fun _ => false) F c x).2`.

For an abstract clock-free bound `Phi : OCode -> Nat -> Nat -> Nat`
(code, input, fuel) the `rfind'` term is the sum over the ACTUAL
visited inputs

  `PhiRfindTerm Phi cf x G
     = sum_{k <= stopIdx cf x G} Phi cf (Nat.pair (fst x) (snd x + k)) G`

(failure at fuel `G` has `stopIdx = 0`, i.e. the single `k = 0`
term). Main theorem (CONDITIONAL-on-IH): if `cf` is Phi-sound in the
combined-fuel form `forall x F G, F <= G -> queriesEmpty F cf x <=
Phi cf x G`, then for every `F <= G`,

  `queriesEmpty F (.rfind' cf) x <= PhiRfindTerm Phi cf x G`.

The combined form is the prompt IH `(forall x F, queriesEmpty F cf x
<= Phi cf x F)` plus fuel-monotonicity of `Phi cf` (corollary
`PhiRfind_sound_of_cf_sound_promptform_CONDITIONAL_on_IH`); it is
exactly the form discharged for `PhiAux` in ClockFreePhiShadow
(`eval_empty_le_PhiAux` + `PhiAux_mono_le`). Proof: induction on the
search fuel (from the top fuel downward through the `rfind'`
recursion, recursing at `snd + 1`), splitting the visited sum with
`EBSumOfC_succ_split`, and closing with the replayed stopIdx
fuel-monotonicity (`stopIdx_mono_le`, loop_15 form: persistence).

Concrete corollary with `PhiQ cf x F := queriesEmpty F cf x` (actual
queries; fuel-mono by persistence) is unconditional:
`queriesEmpty F (.rfind' cf) x <= sum_{k <= stopIdx cf x F}
 queriesEmpty F cf (visited k)`.

Attribution / replay (sister files read-only, not imported):
`EBSumOfC` (+ `le_EBSumOfC`, mono, congr, succ-split, bound),
`OEvalnQ_succ_persist`, `stopIdx` (+ `stopIdx_of_eval`,
`stopIdx_succ_le`, `stopIdx_mono_le`), `sq_le_pair_right`,
`pair_eq_local`/`pair_mono_local`, `eval_succ_guard_local`,
`rfindNest` (+ eval/stopIdx facts): from ClockFreePhiShadow.lean
(slices 1-6; its PhiAux/EBexact rfind' visited-sum soundness is the
template for the aux induction here), itself replaying
BothCollapseShadow.lean (`stopIdx_le_sqrt_rfind`: replayed here in
the same form, via a short res^2 <= F induction; EBexact rfind'
sums). `phiTrip`/`phiSum`: from SquaredBoundShadow.lean sqbound_07
(triangular composition stops). No claim beyond the `rfind'` case;
no filler existence, no P vs NP claim. Kernel decides only on the
small concrete test instances at the end (lemma-based computation;
no `decide`/`native_decide` on evaluator expressions there).
-/

namespace PhiCaseRfind

open SlotIIAtom

/-! ## Replay (ClockFreePhiShadow): EBSumOfC -/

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

/-! ## Replay (ClockFreePhiShadow): pair/guard helpers, persistence -/

theorem sq_le_pair_right (a b : Nat) : b * b ≤ Nat.pair a b := by
  unfold Nat.pair
  split <;> nlinarith [Nat.zero_le a, Nat.zero_le b]

theorem pair_eq_local (a b : Nat) :
    Nat.pair a b = if a < b then b * b + a else a * a + a + b := rfl

theorem pair_mono_local {u u' v v' : Nat} (hu : u ≤ u') (hv : v ≤ v') :
    Nat.pair u v ≤ Nat.pair u' v' := by
  rw [pair_eq_local, pair_eq_local]
  split_ifs with h1 h2 h2 h2 h2 <;> nlinarith [hu, hv,
    Nat.zero_le u, Nat.zero_le u', Nat.zero_le v, Nat.zero_le v']

theorem eval_succ_guard_local {O : Nat → Bool} {F : Nat} {c : OCode}
    {z : Nat} {r : Nat × Nat} (h : OEvalnQ O (F + 1) c z = some r) :
    z ≤ F := by
  cases c <;> simp only [OEvalnQ] at h <;>
    (by_cases hz : z ≤ F
     · exact hz
     · simp [hz] at h)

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

theorem OEvalnQ_persist_le {O : Nat → Bool} {F G : Nat} (hFG : F ≤ G)
    (c : OCode) (x y q : Nat)
    (h : OEvalnQ O F c x = some (y, q)) :
    OEvalnQ O G c x = some (y, q) := by
  induction G, hFG using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact OEvalnQ_succ_persist O m c x y q ih

/-! ## Replay (ClockFreePhiShadow / BothCollapseShadow): stopIdx -/

def stopIdx (cf : OCode) (x F : Nat) : Nat :=
  match OEvalnQ (fun _ => false) F (.rfind' cf) x with
  | some (y, _) => y - x.unpair.2
  | none => 0

theorem stopIdx_of_eval (cf : OCode) (x y q F : Nat)
    (h : OEvalnQ (fun _ => false) F (.rfind' cf) x = some (y, q)) :
    stopIdx cf x F = y - x.unpair.2 := by
  simp [stopIdx, h]

theorem stopIdx_of_none (cf : OCode) (x F : Nat)
    (h : OEvalnQ (fun _ => false) F (.rfind' cf) x = none) :
    stopIdx cf x F = 0 := by
  simp [stopIdx, h]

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

theorem rfind_res_mul_self_le : ∀ (F : Nat) (cf : OCode) (a m res qr : Nat),
    OEvalnQ (fun _ => false) F (.rfind' cf) (Nat.pair a m) = some (res, qr) →
    res * res ≤ F := by
  intro F
  induction F with
  | zero =>
    intro cf a m res qr h
    simp [OEvalnQ] at h
  | succ F ih =>
    intro cf a m res qr h
    by_cases hx : Nat.pair a m ≤ F
    · cases hf : OEvalnQ (fun _ => false) (F + 1) cf (Nat.pair a m) with
      | none => simp [OEvalnQ, hx, hf] at h
      | some pf =>
        obtain ⟨yv, qx⟩ := pf
        by_cases hy : yv = 0
        · simp [OEvalnQ, hx, hf, hy] at h
          obtain ⟨rfl, rfl⟩ := h
          have hsq := sq_le_pair_right a m
          omega
        · cases hrec : OEvalnQ (fun _ => false) F (.rfind' cf)
              (Nat.pair a (m + 1)) with
          | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
          | some pr =>
            obtain ⟨res2, qr2⟩ := pr
            simp [OEvalnQ, hx, hf, hy, hrec] at h
            obtain ⟨h1, h2⟩ := h
            subst h1
            have := ih cf a (m + 1) res2 qr2 hrec
            omega
    · simp [OEvalnQ, hx] at h

theorem stopIdx_le_sqrt_rfind (cf : OCode) (x F : Nat) :
    stopIdx cf x F ≤ Nat.sqrt F := by
  obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
    ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
  cases hev : OEvalnQ (fun _ => false) F (.rfind' cf) (Nat.pair a m) with
  | none =>
    rw [stopIdx_of_none _ _ _ hev]
    exact Nat.zero_le _
  | some p =>
    obtain ⟨y, q⟩ := p
    have hy := rfind_res_mul_self_le F cf a m y q hev
    have hyle : y ≤ Nat.sqrt F := Nat.le_sqrt.mpr hy
    have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
    rw [stopIdx_of_eval _ _ _ _ _ hev, hun2]
    omega

/-! ## Clock-free PhiRfindTerm and the conditional rfind' case -/

/-- Empty-oracle query count at fuel `F` (the `queries` currency). -/
def queriesEmpty (F : Nat) (c : OCode) (x : Nat) : Nat :=
  (tmCost (fun _ => false) F c x).2

theorem queriesEmpty_of_eval {F : Nat} {c : OCode} {x y q : Nat}
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    queriesEmpty F c x = q := by
  simp [queriesEmpty, tmCost, h]

theorem queriesEmpty_of_none {F : Nat} {c : OCode} {x : Nat}
    (h : OEvalnQ (fun _ => false) F c x = none) :
    queriesEmpty F c x = 0 := by
  simp [queriesEmpty, tmCost, h]

theorem queriesEmpty_mono {F G : Nat} (hFG : F ≤ G) (c : OCode) (x : Nat) :
    queriesEmpty F c x ≤ queriesEmpty G c x := by
  cases hev : OEvalnQ (fun _ => false) F c x with
  | none =>
    rw [queriesEmpty_of_none hev]
    exact Nat.zero_le _
  | some p =>
    obtain ⟨y, q⟩ := p
    have hevG := OEvalnQ_persist_le hFG c x y q hev
    rw [queriesEmpty_of_eval hev, queriesEmpty_of_eval hevG]

/-- The clock-free `rfind'` Phi term: sum over the actual visited
inputs `pair (fst x) (snd x + k)`, `k <= stopIdx cf x F`, of
`Phi cf (visited k) F`. Failure at `F` gives `stopIdx = 0`, the
single `k = 0` term. -/
def PhiRfindTerm (Phi : OCode → Nat → Nat → Nat) (cf : OCode)
    (x F : Nat) : Nat :=
  EBSumOfC (fun k => Phi cf (Nat.pair x.unpair.1 (x.unpair.2 + k)) F)
    (stopIdx cf x F)

/-- CONDITIONAL-on-IH main theorem: `cf` Phi-soundness in the
combined-fuel form implies the `rfind'` case at every pair of fuels
`F <= G`, with the Phi term taken at the larger fuel `G` and the
visited range at `stopIdx cf x G` (closed by replayed
`stopIdx_mono_le`). -/
theorem PhiRfind_sound_of_cf_sound_CONDITIONAL_on_IH
    (Phi : OCode → Nat → Nat → Nat) (cf : OCode)
    (hcf : ∀ x F G : Nat, F ≤ G → queriesEmpty F cf x ≤ Phi cf x G) :
    ∀ x F G : Nat, F ≤ G →
      queriesEmpty F (.rfind' cf) x ≤ PhiRfindTerm Phi cf x G := by
  intro x F G hFG
  have aux : ∀ (Gfuel : Nat), Gfuel ≤ G → ∀ (a m res qr : Nat),
      OEvalnQ (fun _ => false) Gfuel (.rfind' cf) (Nat.pair a m)
        = some (res, qr) →
      m ≤ res
        ∧ qr ≤ EBSumOfC (fun k => Phi cf (Nat.pair a (m + k)) G) (res - m) := by
    intro Gfuel
    induction Gfuel with
    | zero =>
      intro _ a m res qr h
      simp [OEvalnQ] at h
    | succ Gf ihG =>
      intro hGf a m res qr h
      by_cases hx : Nat.pair a m ≤ Gf
      · cases hf : OEvalnQ (fun _ => false) (Gf + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          have hqx : qx ≤ Phi cf (Nat.pair a m) G := by
            have h1 := hcf (Nat.pair a m) (Gf + 1) G (by omega)
            rwa [queriesEmpty_of_eval hf] at h1
          by_cases hy : yv = 0
          · simp [OEvalnQ, hx, hf, hy] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨le_rfl, ?_⟩
            have h0 : Phi cf (Nat.pair a (m + 0)) G
                ≤ EBSumOfC (fun k => Phi cf (Nat.pair a (m + k)) G) (m - m) :=
              le_EBSumOfC (g := fun k => Phi cf (Nat.pair a (m + k)) G)
                (Nat.zero_le _)
            rw [Nat.add_zero] at h0
            exact le_trans hqx h0
          · cases hrec : OEvalnQ (fun _ => false) Gf (.rfind' cf)
                (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
            | some pr =>
              obtain ⟨res2, qr2⟩ := pr
              simp [OEvalnQ, hx, hf, hy, hrec] at h
              obtain ⟨h1, h2⟩ := h
              subst h1
              rw [← h2]
              obtain ⟨hmle, hqr⟩ :=
                ihG (by omega) a (m + 1) res2 qr2 hrec
              refine ⟨by omega, ?_⟩
              have hsplit : EBSumOfC
                    (fun k => Phi cf (Nat.pair a (m + k)) G)
                    (res2 - m)
                  = Phi cf (Nat.pair a m) G
                    + EBSumOfC (fun k => Phi cf
                        (Nat.pair a (m + 1 + k)) G) (res2 - (m + 1)) := by
                have hB : res2 - m = (res2 - (m + 1)) + 1 := by omega
                have hs := EBSumOfC_succ_split
                  (fun k => Phi cf (Nat.pair a (m + k)) G)
                  (res2 - (m + 1))
                rw [hB, hs]
                show Phi cf (Nat.pair a (m + 0)) G
                    + EBSumOfC (fun k => Phi cf
                        (Nat.pair a (m + (k + 1))) G) (res2 - (m + 1))
                  = Phi cf (Nat.pair a m) G
                    + EBSumOfC (fun k => Phi cf
                        (Nat.pair a (m + 1 + k)) G) (res2 - (m + 1))
                have hcong : EBSumOfC
                      (fun k => Phi cf (Nat.pair a (m + (k + 1))) G)
                      (res2 - (m + 1))
                    = EBSumOfC (fun k => Phi cf
                        (Nat.pair a (m + 1 + k)) G) (res2 - (m + 1)) :=
                  EBSumOfC_congr (fun k _ => by
                    have hidx : m + (k + 1) = m + 1 + k := by ring
                    rw [hidx])
                rw [hcong, show m + 0 = m from Nat.add_zero m]
              calc qx + qr2
                  ≤ Phi cf (Nat.pair a m) G
                    + EBSumOfC (fun k => Phi cf
                        (Nat.pair a (m + 1 + k)) G) (res2 - (m + 1)) :=
                  Nat.add_le_add hqx hqr
                _ = EBSumOfC (fun k => Phi cf (Nat.pair a (m + k)) G)
                      (res2 - m) := hsplit.symm
      · simp [OEvalnQ, hx] at h
  cases hev : OEvalnQ (fun _ => false) F (.rfind' cf) x with
  | none =>
    rw [queriesEmpty_of_none hev]
    exact Nat.zero_le _
  | some p =>
    obtain ⟨y, q⟩ := p
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
      ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
    obtain ⟨hmle, hqr⟩ := aux F hFG a m y q hev
    rw [queriesEmpty_of_eval hev]
    have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
    have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
    have hstopF : stopIdx cf (Nat.pair a m) F = y - m := by
      have hh := stopIdx_of_eval cf (Nat.pair a m) y q F hev
      rwa [hun2] at hh
    show q ≤ PhiRfindTerm Phi cf (Nat.pair a m) G
    unfold PhiRfindTerm
    rw [hun1, hun2]
    refine le_trans hqr (EBSumOfC_mono_B ?_)
    rw [← hstopF]
    exact stopIdx_mono_le hFG cf _

/-- Prompt-form corollary (CONDITIONAL-on-IH): same-fuel cf
soundness `forall x F, queriesEmpty F cf x <= Phi cf x F` plus
fuel-monotonicity of `Phi` implies the `rfind'` case at one fuel. -/
theorem PhiRfind_sound_of_cf_sound_promptform_CONDITIONAL_on_IH
    (Phi : OCode → Nat → Nat → Nat) (cf : OCode)
    (hcf : ∀ x F : Nat, queriesEmpty F cf x ≤ Phi cf x F)
    (hmono : ∀ (c : OCode) (x F G : Nat), F ≤ G → Phi c x F ≤ Phi c x G) :
    ∀ x F : Nat, queriesEmpty F (.rfind' cf) x ≤ PhiRfindTerm Phi cf x F := by
  intro x F
  exact PhiRfind_sound_of_cf_sound_CONDITIONAL_on_IH Phi cf
    (fun y F' G hFG => le_trans (hcf y F') (hmono cf y F' G hFG)) x F F le_rfl

theorem PhiRfindTerm_le_sqrt_mul (Phi : OCode → Nat → Nat → Nat)
    (cf : OCode) (x F M : Nat) (hM : ∀ z, Phi cf z F ≤ M) :
    PhiRfindTerm Phi cf x F ≤ (Nat.sqrt F + 1) * M := by
  unfold PhiRfindTerm
  refine le_trans (EBSumOfC_le (fun z _ => hM _)) ?_
  have hstop := stopIdx_le_sqrt_rfind cf x F
  exact Nat.mul_le_mul_right M (by omega)

/-- Actual empty queries as a Phi instance: `PhiQ c x F`. -/
def PhiQ (c : OCode) (x F : Nat) : Nat := queriesEmpty F c x

theorem PhiQ_apply (c : OCode) (x F : Nat) : PhiQ c x F = queriesEmpty F c x := rfl

/-- Unconditional concrete corollary (no IH): empty queries of
`.rfind' cf` are at most the visited-input sum of the actual empty
queries of `cf`, at the same fuel. -/
theorem rfind_queries_le_PhiRfindTerm_PhiQ (cf : OCode) (x F : Nat) :
    queriesEmpty F (.rfind' cf) x ≤ PhiRfindTerm PhiQ cf x F :=
  PhiRfind_sound_of_cf_sound_CONDITIONAL_on_IH PhiQ cf
    (fun y F' G hFG => queriesEmpty_mono hFG cf y) x F F le_rfl

/-! ## Replay (ClockFreePhiShadow): rfindNest, stopIdx = 0 -/

def rfindNest : Nat → OCode
  | 0 => .query
  | d + 1 => .rfind' (rfindNest d)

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

/-- rfindNest actual queries: at most 1 on any successful evaluation
(same fuel/code induction as `rfindNest_eval_eq`, tracking `q`). -/
theorem rfindNest_eval_succ_q_le_one : ∀ (F k a m y q : Nat),
    OEvalnQ (fun _ => false) F (rfindNest (k + 1)) (Nat.pair a m)
      = some (y, q) → y = m ∧ (k = 0 ∨ m = 0) ∧ q ≤ 1 := by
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
        obtain ⟨hy, hq⟩ := h
        exact ⟨hy.symm, Or.inl rfl, by omega⟩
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
          obtain ⟨hvm, hk0m, hqx⟩ := ihk a m v qx hf
          by_cases hv0 : v = 0
          · simp [OEvalnQ, hx, hf, hv0] at h
            obtain ⟨rfl, hq⟩ := h
            exact ⟨rfl, Or.inr (by omega), by omega⟩
          · cases hrec : OEvalnQ (fun _ => false) F (.rfind' (rfindNest (k + 1)))
                (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hv0, hrec] at h
            | some pr =>
              obtain ⟨res, qr⟩ := pr
              have hr := ihF (k + 1) a (m + 1) res qr hrec
              simp at hr
      · simp [OEvalnQ, hx] at h

theorem rfindNest_queries_le_one (k F z : Nat) :
    queriesEmpty F (rfindNest k) z ≤ 1 := by
  obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = z :=
    ⟨z.unpair.1, z.unpair.2, Nat.pair_unpair z⟩
  cases hev : OEvalnQ (fun _ => false) F (rfindNest k) (Nat.pair a m) with
  | none => rw [queriesEmpty_of_none hev]; omega
  | some p =>
    obtain ⟨y, q⟩ := p
    rw [queriesEmpty_of_eval hev]
    cases k with
    | zero =>
      cases F with
      | zero => simp [OEvalnQ] at hev
      | succ F =>
        by_cases hx : Nat.pair a m ≤ F <;> simp [rfindNest, OEvalnQ, hx] at hev
        omega
    | succ k =>
      exact (rfindNest_eval_succ_q_le_one F k a m y q hev).2.2

/-- Test (kernel): on `rfindNest`, `stopIdx = 0` collapses the
PhiRfindTerm to the single `k = 0` term `Phi (rfindNest k) x F`. -/
theorem PhiRfindTerm_rfindNest (Phi : OCode → Nat → Nat → Nat)
    (k x F : Nat) :
    PhiRfindTerm Phi (rfindNest k) x F = Phi (rfindNest k) x F := by
  unfold PhiRfindTerm
  rw [stopIdx_rfindNest_zero]
  show Phi (rfindNest k) (Nat.pair x.unpair.1 (x.unpair.2 + 0)) F
    = Phi (rfindNest k) x F
  rw [Nat.add_zero, Nat.pair_unpair]

theorem PhiRfindTerm_PhiQ_rfindNest_le_one (k x F : Nat) :
    PhiRfindTerm PhiQ (rfindNest k) x F ≤ 1 := by
  rw [PhiRfindTerm_rfindNest, PhiQ_apply]
  exact rfindNest_queries_le_one k F x

theorem queries_rfind'_rfindNest_le_one (k x F : Nat) :
    queriesEmpty F (.rfind' (rfindNest k)) x ≤ 1 :=
  le_trans (rfind_queries_le_PhiRfindTerm_PhiQ (rfindNest k) x F)
    (PhiRfindTerm_PhiQ_rfindNest_le_one k x F)

/-- Test (kernel, conditional form): with ClockFree's
`Phi (rfindNest k) <= 1` fact as the `Phi`-bound hypothesis, the
`rfind'` term is `<= 1` via `stopIdx = 0` for every abstract `Phi`. -/
theorem PhiRfindTerm_rfindNest_le_one_of_Phi_le_one_CONDITIONAL
    (Phi : OCode → Nat → Nat → Nat) (k : Nat)
    (hPhi : ∀ x F : Nat, Phi (rfindNest k) x F ≤ 1) (x F : Nat) :
    PhiRfindTerm Phi (rfindNest k) x F ≤ 1 := by
  rw [PhiRfindTerm_rfindNest]
  exact hPhi x F

/-- Test (kernel, small instance): `rfind' .query` makes one query. -/
theorem test_rfind'_query_one_query :
    queriesEmpty 10 (.rfind' .query) (Nat.pair 0 0) = 1
      ∧ PhiRfindTerm PhiQ .query (Nat.pair 0 0) 10 = 1 := by
  have hev1 : OEvalnQ (fun _ => false) 10 (.rfind' .query) (Nat.pair 0 0)
      = some (0, 1) := by
    rw [show (10 : Nat) = 9 + 1 from rfl]
    simp [OEvalnQ, Nat.pair]
  have hev2 : OEvalnQ (fun _ => false) 10 .query (Nat.pair 0 0)
      = some (0, 1) := by
    rw [show (10 : Nat) = 9 + 1 from rfl]
    simp [OEvalnQ, Nat.pair]
  refine ⟨queriesEmpty_of_eval hev1, ?_⟩
  have hstop : stopIdx .query (Nat.pair 0 0) 10 = 0 := by
    rw [stopIdx_of_eval .query _ 0 1 10 hev1]
    simp [Nat.unpair_pair]
  unfold PhiRfindTerm
  rw [hstop]
  show PhiQ .query (Nat.pair (Nat.pair 0 0).unpair.1 ((Nat.pair 0 0).unpair.2 + 0)) 10 = 1
  rw [PhiQ_apply]
  simp only [Nat.unpair_pair, Nat.add_zero]
  exact queriesEmpty_of_eval hev2

/-- Replay (SquaredBoundShadow sqbound_07): triangular stop function. -/
def phiTrip (j : Nat) : Nat :=
  if j.unpair.2 = 0 then
    (if j.unpair.1.unpair.2 = 0 then 0 else 1)
  else j.unpair.2

/-- Replay (SquaredBoundShadow sqbound_07): stop sum. -/
def phiSum (phi : Nat → Nat) : Nat → Nat → Nat
  | m, 0 => phi m
  | m, d + 1 => phi m + phiSum phi (m + 1) d

/-- The sqbound_07 triangular predicate code. -/
def cfTri : OCode := .comp (.rfind' (.prec .right .query)) .right

theorem phiTrip_two : phiTrip 2 = 1 := by
  have h2 : (2 : Nat).unpair = (1, 0) := Nat.unpair_pair 1 0
  have h1 : (1 : Nat).unpair = (0, 1) := Nat.unpair_pair 0 1
  have hdepth : (2 : Nat).unpair.2 = 0 := by rw [h2]
  have hdepth2 : (2 : Nat).unpair.1.unpair.2 = 1 := by
    rw [h2]
    show (1 : Nat).unpair.2 = 1
    rw [h1]
  unfold phiTrip
  rw [hdepth, hdepth2]
  rfl

theorem phiTrip_three : phiTrip 3 = 1 := by
  rw [show (3 : Nat) = Nat.pair 1 1 from by decide]
  simp [phiTrip, Nat.unpair_pair]

theorem phiTrip_four : phiTrip 4 = 2 := by
  rw [show (4 : Nat) = Nat.pair 0 2 from by decide]
  simp [phiTrip, Nat.unpair_pair]

theorem phiTrip_five : phiTrip 5 = 2 := by
  rw [show (5 : Nat) = Nat.pair 1 2 from by decide]
  simp [phiTrip, Nat.unpair_pair]

theorem phiTrip_six : phiTrip 6 = 0 := by
  have h6 : (6 : Nat).unpair = (2, 0) := by
    rw [show (6 : Nat) = Nat.pair 2 0 from by decide]
    exact Nat.unpair_pair 2 0
  have h2 : (2 : Nat).unpair = (1, 0) := by
    rw [show (2 : Nat) = Nat.pair 1 0 from by decide]
    exact Nat.unpair_pair 1 0
  have hdepth : (6 : Nat).unpair.2 = 0 := by rw [h6]
  have hdepth2 : (6 : Nat).unpair.1.unpair.2 = 0 := by
    rw [h6]
    show (2 : Nat).unpair.2 = 0
    rw [h2]
  unfold phiTrip
  rw [hdepth, hdepth2]
  rfl

/-- Mini-replay (sqbound_07 `prec_right_query_empty`, specialized):
`.prec .right .query` at `pair a s` returns `snd a` (0 queries) at
`s = 0`, else `0` with `s` queries. Guards carry the recursion slack. -/
theorem prec_rq_eval : ∀ (s F a : Nat), a + s ≤ F → Nat.pair a s + s ≤ F →
    (∀ t ≤ s, Nat.pair a (Nat.pair (t - 1) (if t - 1 = 0 then a.unpair.2 else 0)) + s ≤ F) →
    OEvalnQ (fun _ => false) (F + 1) (.prec .right .query) (Nat.pair a s)
      = some (if s = 0 then a.unpair.2 else 0, s) := by
  intro s
  induction s with
  | zero =>
    intro F a ha hpair _
    have haF : a ≤ F := by omega
    simp [OEvalnQ, haF, show Nat.pair a 0 ≤ F by omega]
  | succ s ih =>
    intro F a ha hpair hgq
    have hpairle : Nat.pair a s ≤ Nat.pair a (s + 1) :=
      pair_mono_local (le_refl a) (Nat.le_succ s)
    have hFpos : 1 ≤ F := by
      have hsq := sq_le_pair_right a (s + 1)
      have h1 : 1 ≤ (s + 1) * (s + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hright : OEvalnQ (fun _ => false) (F' + 1 + 1) .right a
        = some (a.unpair.2, 0) := by
      simp [OEvalnQ, show a ≤ F' + 1 by omega]
    have hrec := ih F' a (by omega) (by omega) (by
      intro t ht
      have h1 := hgq t (by omega)
      omega)
    have hgqs : Nat.pair a (Nat.pair s (if s = 0 then a.unpair.2 else 0)) ≤ F' + 1 := by
      have h1 := hgq (s + 1) le_rfl
      simp only [show s + 1 - 1 = s from by omega] at h1
      omega
    have hquery : OEvalnQ (fun _ => false) (F' + 1 + 1) .query
        (Nat.pair a (Nat.pair s (if s = 0 then a.unpair.2 else 0)))
        = some (0, 1) := by
      simp [OEvalnQ, hgqs]
    have hmain : Nat.pair a (s + 1) ≤ F' + 1 := by omega
    have ha_le : a ≤ F' + 1 := by omega
    have hstep : OEvalnQ (fun _ => false) (F' + 1 + 1)
          (.prec .right .query) (Nat.pair a (s + 1))
        = do
          guard (Nat.pair a (s + 1) ≤ F' + 1)
          let (_b, qb) ← OEvalnQ (fun _ => false) (F' + 1 + 1) .right a
          let (i, qi) ← OEvalnQ (fun _ => false) (F' + 1)
            (.prec .right .query) (Nat.pair a s)
          let (z, qz) ← OEvalnQ (fun _ => false) (F' + 1 + 1) .query
            (Nat.pair a (Nat.pair s i))
          return (z, qb + qi + qz) := by
      simp [OEvalnQ, Nat.unpair_pair, hmain, ha_le]
    rw [hstep, hright, hrec]
    simp [hmain, hquery]

/-- Mini-replay (sqbound_07 `rfind_prec_right_query_empty`):
the inner search stops at `phiTrip (pair a s)`. -/
theorem rfind_prec_rq_eval (a s F : Nat)
    (hg_a : a + s + 2 ≤ F) (hg_pair : Nat.pair a s + s + 2 ≤ F)
    (hg_pair1 : Nat.pair a (s + 1) + 2 ≤ F)
    (hg_q : ∀ t ≤ s, Nat.pair a
      (Nat.pair (t - 1) (if t - 1 = 0 then a.unpair.2 else 0)) + s + 2 ≤ F)
    (hg_q1 : Nat.pair a (Nat.pair 0 a.unpair.2) + 2 ≤ F) :
    OEvalnQ (fun _ => false) (F + 1) (.rfind' (.prec .right .query)) (Nat.pair a s)
      = some (phiTrip (Nat.pair a s), phiTrip (Nat.pair a s)) := by
  by_cases hs : s = 0
  · subst hs
    simp only [Nat.zero_add, Nat.add_zero] at hg_a hg_pair hg_pair1 hg_q
    have hprec : OEvalnQ (fun _ => false) (F + 1) (.prec .right .query) (Nat.pair a 0)
        = some (a.unpair.2, 0) := by
      have h := prec_rq_eval 0 F a (by omega) (by omega) (by
        intro t ht
        have ht0 : t = 0 := by omega
        subst ht0
        have h1 := hg_q 0 (by omega)
        omega)
      simpa using h
    by_cases h2 : a.unpair.2 = 0
    · have hg : Nat.pair a 0 ≤ F := by omega
      simp [OEvalnQ, Nat.unpair_pair, hg, hprec, h2, phiTrip]
    · obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
      have hprec1 : OEvalnQ (fun _ => false) (F' + 1) (.prec .right .query) (Nat.pair a 1)
          = some (0, 1) := by
        have h := prec_rq_eval 1 F' a (by omega) (by omega) (by
          intro t ht
          have ht01 : t = 0 ∨ t = 1 := by omega
          rcases ht01 with rfl | rfl <;>
            (show Nat.pair a (Nat.pair 0 a.unpair.2) + 1 ≤ F' <;> omega))
        simpa using h
      have hr1 : OEvalnQ (fun _ => false) (F' + 1)
            (.rfind' (.prec .right .query)) (Nat.pair a 1)
          = some (1, 1) := by
        have hg : Nat.pair a 1 ≤ F' := by omega
        simp [OEvalnQ, Nat.unpair_pair, hg, hprec1]
      have hg : Nat.pair a 0 ≤ F' + 1 := by omega
      simp [OEvalnQ, Nat.unpair_pair, hg, hprec, h2, hr1, phiTrip]
  · have hprec : OEvalnQ (fun _ => false) (F + 1) (.prec .right .query) (Nat.pair a s)
        = some (0, s) := by
      have h := prec_rq_eval s F a (by omega) (by omega) (by
        intro t ht
        have h1 := hg_q t ht
        omega)
      rwa [if_neg hs] at h
    have hg : Nat.pair a s ≤ F := by omega
    simp [OEvalnQ, Nat.unpair_pair, hg, hprec, hs, phiTrip]

/-- Mini-replay (sqbound_07 `comp_rfind_prec_right_eval`):
`cfTri` at `pair A j` returns `(phiTrip j, phiTrip j)`. -/
theorem cfTri_eval_of_guards (A j F : Nat)
    (hg_a : j.unpair.1 + j.unpair.2 + 2 ≤ F)
    (hg_pair : Nat.pair j.unpair.1 j.unpair.2 + j.unpair.2 + 2 ≤ F)
    (hg_pair1 : Nat.pair j.unpair.1 (j.unpair.2 + 1) + 2 ≤ F)
    (hg_q : ∀ t ≤ j.unpair.2, Nat.pair j.unpair.1
      (Nat.pair (t - 1) (if t - 1 = 0 then j.unpair.1.unpair.2 else 0))
        + j.unpair.2 + 2 ≤ F)
    (hg_q1 : Nat.pair j.unpair.1 (Nat.pair 0 j.unpair.1.unpair.2) + 2 ≤ F)
    (hgA : Nat.pair A j ≤ F) :
    OEvalnQ (fun _ => false) (F + 1) cfTri (Nat.pair A j)
      = some (phiTrip j, phiTrip j) := by
  have hr := rfind_prec_rq_eval j.unpair.1 j.unpair.2 F hg_a hg_pair hg_pair1 hg_q hg_q1
  rw [Nat.pair_unpair] at hr
  have hright : OEvalnQ (fun _ => false) (F + 1) .right (Nat.pair A j)
      = some (j, 0) := by
    simp [OEvalnQ, Nat.unpair_pair, hgA]
  have hjle : j ≤ F := by
    have hpairj : Nat.pair j.unpair.1 j.unpair.2 = j := Nat.pair_unpair j
    omega
  have hstep : OEvalnQ (fun _ => false) (F + 1) cfTri (Nat.pair A j)
      = OEvalnQ (fun _ => false) (F + 1) (.rfind' (.prec .right .query)) j := by
    simp [cfTri, OEvalnQ, Nat.unpair_pair, hgA, hjle, hright]
  rw [hstep, hr]

/-- Outer triangular search (sqbound_07
`empty_rfind_comp_rfind_prec_eval` form, with the per-visited
`cfTri` evaluations as a provider hypothesis). -/
theorem rfind_cfTri_eval (a V : Nat) : ∀ (d m F : Nat), m + d = V → d + 1 ≤ F →
    phiTrip V = 0 →
    (∀ j, m ≤ j → j < V → phiTrip j ≠ 0) →
    (∀ (j G : Nat), m ≤ j → j ≤ V → Nat.pair a j ≤ G →
       OEvalnQ (fun _ => false) (G + 1) cfTri (Nat.pair a j)
         = some (phiTrip j, phiTrip j)) →
    (∀ j, m ≤ j → j ≤ V → Nat.pair a j + (j - m) ≤ F) →
    OEvalnQ (fun _ => false) (F + 1) (.rfind' cfTri) (Nat.pair a m)
      = some (V, phiSum phiTrip m d) := by
  intro d
  induction d with
  | zero =>
    intro m F hm hFpos hV0 _ hprov hguard
    have hmV : m = V := by omega
    subst m
    have hg : Nat.pair a V ≤ F := by
      have h1 := hguard V le_rfl le_rfl
      simp only [Nat.sub_self, Nat.add_zero] at h1
      exact h1
    have hfact := hprov V F le_rfl le_rfl hg
    simp [OEvalnQ, Nat.unpair_pair, hg, hfact, hV0, phiSum]
  | succ d ih =>
    intro m F hm hFpos hV0 hbefore hprov hguard
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hg_m : Nat.pair a m ≤ F' + 1 := by
      have h1 := hguard m le_rfl (by omega)
      omega
    have hfact := hprov m (F' + 1) le_rfl (by omega) hg_m
    have hne : phiTrip m ≠ 0 := hbefore m le_rfl (by omega)
    have hrec := ih (m + 1) F' (by omega) (by omega) hV0
      (by intro j hj1 hj2; exact hbefore j (by omega) hj2)
      (fun j G hj1 hj2 hg => hprov j G (by omega) hj2 hg)
      (by intro j hj1 hj2
          have h1 := hguard j (by omega) hj2
          omega)
    simp [OEvalnQ, Nat.unpair_pair, hg_m, hfact, hne, hrec, phiSum]

/-- Provider for the small triangular instance `2 <= j <= 6`:
per-visited `cfTri` evaluations, guards discharged against
`Nat.pair 2 j <= G` by literal-pair `decide`. -/
theorem cfTri_eval_small_provider : ∀ (j G : Nat), 2 ≤ j → j ≤ 6 →
    Nat.pair 2 j ≤ G →
    OEvalnQ (fun _ => false) (G + 1) cfTri (Nat.pair 2 j)
      = some (phiTrip j, phiTrip j) := by
  intro j G hj1 hj2 hpair
  interval_cases j
  · have hu2 : (2 : Nat).unpair = (1, 0) := Nat.unpair_pair 1 0
    have hu1 : (1 : Nat).unpair = (0, 1) := Nat.unpair_pair 0 1
    refine cfTri_eval_of_guards 2 2 G ?_ ?_ ?_ ?_ ?_ hpair <;>
      simp only [hu2, hu1]
    · refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
    · intro t ht
      have ht' : t ≤ 0 := by omega
      interval_cases t <;> refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
  · have hu3 : (3 : Nat).unpair = (1, 1) := Nat.unpair_pair 1 1
    have hu1 : (1 : Nat).unpair = (0, 1) := Nat.unpair_pair 0 1
    refine cfTri_eval_of_guards 2 3 G ?_ ?_ ?_ ?_ ?_ hpair <;>
      simp only [hu3, hu1]
    · refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
    · intro t ht
      have ht' : t ≤ 1 := by omega
      interval_cases t <;> refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
  · have hu4 : (4 : Nat).unpair = (0, 2) := Nat.unpair_pair 0 2
    have hu0 : (0 : Nat).unpair = (0, 0) := Nat.unpair_pair 0 0
    refine cfTri_eval_of_guards 2 4 G ?_ ?_ ?_ ?_ ?_ hpair <;>
      simp only [hu4, hu0]
    · refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
    · intro t ht
      have ht' : t ≤ 2 := by omega
      interval_cases t <;> refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
  · have hu5 : (5 : Nat).unpair = (1, 2) := Nat.unpair_pair 1 2
    have hu1 : (1 : Nat).unpair = (0, 1) := Nat.unpair_pair 0 1
    refine cfTri_eval_of_guards 2 5 G ?_ ?_ ?_ ?_ ?_ hpair <;>
      simp only [hu5, hu1]
    · refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
    · intro t ht
      have ht' : t ≤ 2 := by omega
      interval_cases t <;> refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
  · have hu6 : (6 : Nat).unpair = (2, 0) := Nat.unpair_pair 2 0
    have hu2 : (2 : Nat).unpair = (1, 0) := Nat.unpair_pair 1 0
    have hu1 : (1 : Nat).unpair = (0, 1) := Nat.unpair_pair 0 1
    refine cfTri_eval_of_guards 2 6 G ?_ ?_ ?_ ?_ ?_ hpair <;>
      simp only [hu6, hu2, hu1]
    · refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair
    · intro t ht
      have ht' : t ≤ 0 := by omega
      interval_cases t <;> refine le_trans (by decide) hpair
    · refine le_trans (by decide) hpair

/-- Test (kernel): triangular outer evaluation, small instance
(start `j = 2`, first `phiTrip` zero at `j = 6`, queries `6`). -/
theorem test_triangular_eval_small :
    OEvalnQ (fun _ => false) 500 (.rfind' cfTri) (Nat.pair 2 2) = some (6, 6) := by
  have h := rfind_cfTri_eval 2 6 4 2 499 (by omega) (by omega) phiTrip_six
    (by intro j hj1 hj2 h0
        interval_cases j <;>
          simp [phiTrip_two, phiTrip_three, phiTrip_four, phiTrip_five] at h0)
    cfTri_eval_small_provider
    (by intro j hj1 hj2
        interval_cases j <;> decide)
  have hsum : phiSum phiTrip 2 4 = 6 := by
    simp [phiSum, phiTrip_two, phiTrip_three, phiTrip_four, phiTrip_five, phiTrip_six]
  rw [hsum] at h
  exact h

/-- Test (kernel): PhiQ PhiRfindTerm at the triangular instance is
the visited `phiTrip` sum `sum_{k<=4} phiTrip (2+k)`. -/
theorem test_triangular_term_eq :
    PhiRfindTerm PhiQ cfTri (Nat.pair 2 2) 500
      = EBSumOfC (fun k => phiTrip (2 + k)) 4 := by
  have hstop : stopIdx cfTri (Nat.pair 2 2) 500 = 4 := by
    rw [stopIdx_of_eval cfTri _ 6 6 500 test_triangular_eval_small]
    simp [Nat.unpair_pair]
  unfold PhiRfindTerm
  rw [hstop]
  refine EBSumOfC_congr (fun k hk => ?_)
  interval_cases k <;> simp only [Nat.unpair_pair, Nat.reduceAdd] <;>
    rw [PhiQ_apply,
      queriesEmpty_of_eval (cfTri_eval_small_provider _ 499 (by omega) (by omega) (by decide))]

theorem test_triangular_phiTripSum_eq :
    EBSumOfC (fun k => phiTrip (2 + k)) 4 = 6 := by
  simp [EBSumOfC, phiTrip_two, phiTrip_three, phiTrip_four, phiTrip_five, phiTrip_six]

/-- Test: Phi bound >= actual on the triangular instance
(unconditional PhiQ corollary; both sides compute to 6 above). -/
theorem test_triangular_bound_ge_actual :
    queriesEmpty 500 (.rfind' cfTri) (Nat.pair 2 2)
      ≤ PhiRfindTerm PhiQ cfTri (Nat.pair 2 2) 500 :=
  rfind_queries_le_PhiRfindTerm_PhiQ cfTri _ _

theorem test_triangular_queries_eq :
    queriesEmpty 500 (.rfind' cfTri) (Nat.pair 2 2) = 6 :=
  queriesEmpty_of_eval test_triangular_eval_small

#print axioms PhiRfind_sound_of_cf_sound_CONDITIONAL_on_IH
#print axioms PhiRfind_sound_of_cf_sound_promptform_CONDITIONAL_on_IH
#print axioms rfind_queries_le_PhiRfindTerm_PhiQ
#print axioms PhiRfindTerm_le_sqrt_mul
#print axioms stopIdx_le_sqrt_rfind
#print axioms queries_rfind'_rfindNest_le_one
#print axioms test_rfind'_query_one_query
#print axioms test_triangular_eval_small
#print axioms test_triangular_term_eq
#print axioms test_triangular_bound_ge_actual

end PhiCaseRfind
