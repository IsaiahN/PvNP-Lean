import SlotIIAtom

/-!
# Phi prec case, clock-free (standalone, prec case only)

Scope: the `prec` case of the clock-free recursive bound, for arbitrary
`cf cg`, at the empty oracle.  No claim beyond the prec case is made
here; the full-code soundness statement below is proved only as the
induction vehicle needed to bound the `cf`/`cg` subcalls at arbitrary
code size (fuel induction on `F`, code induction inside, exactly the
loop_collapse_11 auxiliary pattern of ClockFreePhiShadow, replayed and
adapted with attribution throughout).

## The bound

`PhiStepP prev F` is the clock-free step (banked form:
ClockFreePhiShadow `PhiStep`, loop_collapse_11 `EBexact2Step` with the
loop_collapse_14/15 snd-gated prec clause of `EBT2Step`/`EBT3` in
BothCollapseShadow).  Its prec clause, at input `x` with
`a = x.unpair.1`, `m = x.unpair.2`, is

* `m = 0`: `PhiStepP prev F cf a` (snd-gated: no cg sum, no prev term;
  matches prec-at-0 semantics, which evaluates `cf a` once);
* `m >= 1`: `(m + 1) * PhiStepP prev F cf a`
  `+ EBSumOfC (fun j => PhiStepP prev F cg (pair a (pair j (out0Val (.prec cf cg) (pair a j) F)))) (m - 1)`
  `+ prev (.prec cf cg) (pair a (m - 1))`.

That is: `m + 1` copies of the `cf` term (absorbing the `cf a`
evaluations of the `m` recursive levels plus the top level), one `cg`
term per actual round input `pair a (pair j i_j)` with `i_j` the
actual prec output at round `j` (via `out0Val`; in the succ case
`m = j + 1` the top round's cg call is the summand at index `j = m`
of the sum to `m - 1` in the unfolded `PhiP_prec_succ_form`, and all
lower rounds are absorbed by the prev term), and the prev-fuel prec
term at `snd - 1`, present only in the `else` branch (0 at `snd = 0`,
the loop_collapse_14 `EBT2Step` gating).

On successful trajectories the cg guard gives
`pair a (pair m i) <= F`, hence `i <= sqrt F` and
`m <= sqrt (sqrt F) + 1` (`prec_success_rounds_le_sqrt` below, replayed
from ClockFreePhiShadow `prec_iter_le`).

## Corrections / shape notes

* The banked prec clause above is kept verbatim (it upper-bounds the
  actual trajectory: the `(m+1)` cf copies absorb every level's `cf`,
  the cg sum contains the actual top-round input, and the prev term
  absorbs all lower rounds).  No correction to the prec clause was
  needed.
* The `rfind'` clause is NOT the banked `PhiAuxStep (PhiAux F)` form:
  it is the same-step sum
  `EBSumOfC (fun k => PhiStepP prev F cf (pair fst (snd + k))) (stopIdx cf x (F+1))`.
  This is a deliberate simplification for this prec-only file; its
  soundness is proved by the fuel-`G` auxiliary inside the `rfind'`
  case, using succ-persistence of `OEvalnQ` to lift the `cf` call to
  fuel `F + 1` where the code IH applies.  This changes nothing in the
  prec clause.

## Attribution

Replayed (read-only sisters, not imported): `EBSumOfC` lemmas,
`OEvalnQ_succ_persist`, `stopIdx`, `out0Val`/`out0Val_spec` from
ClockFreePhiShadow.lean (collapse room, slices 1-6); `prec_cf_query_empty`
from SquaredBoundShadow.lean (sqbound_16, generalizing sqbound_07
`prec_right_query_empty`); `constCode`/`subFrom`/`queryTree`/
`depth3Code` and size lemmas from BothCollapseShadow.lean.
`prec` snd-chain pattern (fuel IH at `F` for the prev term, code IH at
`F + 1` for `cf`/`cg`): BothCollapseShadow loop_collapse_17/18
`PsiU3m2` prec snd-chain (`hK`) shape, in its loop_collapse_11
`EBexact2` auxiliary form as banked in ClockFreePhiShadow
`eval_empty_le_PhiRec_aux`.

Tests below (kernel): `PhiP_precChain_zero` (precChain at snd=0
inputs, `<= 1`), `prec_cf_query_phiP_bound` (the `t * (q + 1) + q`
query shape is upper-bounded by `PhiP` on every instance satisfying
the sqbound_16 hypotheses), concrete small evaluations by `decide`,
and `depth3_phiP_guardmax` (depth-3 family
`prec (rfind' (pair (subFrom T) (prec succ (queryTree 3)))) query`
at guard-maximal fuel `codeSize (depth3Code T)`, input `0`:
bound-form value recorded by definitional unfolding, no attainment
claim).
-/

namespace PhiCasePrec

open SlotIIAtom

/-! ## Replay: pair square lemmas, fuel guard (ClockFreePhiShadow) -/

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

theorem le_fst_pair (a b : Nat) : a ≤ Nat.pair a b := by
  rw [show Nat.pair a b = if a < b then b * b + a else a * a + a + b from rfl]
  split_ifs <;> nlinarith [Nat.zero_le a, Nat.zero_le b]

theorem le_snd_pair (a b : Nat) : b ≤ Nat.pair a b := by
  rw [show Nat.pair a b = if a < b then b * b + a else a * a + a + b from rfl]
  split_ifs <;> nlinarith [Nat.zero_le a, Nat.zero_le b]

theorem eval_succ_guard {O : Nat → Bool} {F : Nat} {c : OCode}
    {z : Nat} {r : Nat × Nat} (h : OEvalnQ O (F + 1) c z = some r) :
    z ≤ F := by
  cases c <;> simp only [OEvalnQ] at h <;>
    (by_cases hz : z ≤ F
     · exact hz
     · simp [hz] at h)

theorem pair_eq_local (a b : Nat) :
    Nat.pair a b = if a < b then b * b + a else a * a + a + b := rfl

theorem pair_mono_local {u u' v v' : Nat} (hu : u ≤ u') (hv : v ≤ v') :
    Nat.pair u v ≤ Nat.pair u' v' := by
  rw [pair_eq_local, pair_eq_local]
  split_ifs with h1 h2 h2 h2 h2 <;> nlinarith [hu, hv,
    Nat.zero_le u, Nat.zero_le u', Nat.zero_le v, Nat.zero_le v']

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

/-! ## Replay: OEvalnQ succ-persistence (ClockFreePhiShadow) -/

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
                  have hcc := eval_succ_guard hg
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

theorem OEvalnQ_persist_le {G F : Nat} (hGF : G ≤ F) (O : Nat → Bool)
    (c : OCode) (x y q : Nat) (h : OEvalnQ O G c x = some (y, q)) :
    OEvalnQ O F c x = some (y, q) := by
  induction F, hGF using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact OEvalnQ_succ_persist O m c x y q ih

def stopIdx (cf : OCode) (x F : Nat) : Nat :=
  match OEvalnQ (fun _ => false) F (.rfind' cf) x with
  | some (y, _) => y - x.unpair.2
  | none => 0

theorem stopIdx_of_eval (cf : OCode) (x y q F : Nat)
    (h : OEvalnQ (fun _ => false) F (.rfind' cf) x = some (y, q)) :
    stopIdx cf x F = y - x.unpair.2 := by
  simp [stopIdx, h]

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

/-! ## The clock-free step and its prec clause -/

def PhiStepP (prev : OCode → Nat → Nat) (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, _ => 0
  | .left, _ => 0
  | .right, _ => 0
  | .query, _ => 1
  | .pair cf cg, x => PhiStepP prev F cf x + PhiStepP prev F cg x
  | .comp cf cg, x => PhiStepP prev F cg x
      + PhiStepP prev F cf (out0Val cg x (F + 1))
  | .prec cf cg, x => if x.unpair.2 = 0 then PhiStepP prev F cf x.unpair.1
      else (x.unpair.2 + 1) * PhiStepP prev F cf x.unpair.1
        + EBSumOfC (fun j => PhiStepP prev F cg
            (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
          (x.unpair.2 - 1)
        + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))
  | .rfind' cf, x => EBSumOfC
      (fun k => PhiStepP prev F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1))

def PhiP : Nat → OCode → Nat → Nat
  | 0 => fun _ _ => 0
  | F + 1 => PhiStepP (PhiP F) F

theorem PhiP_succ (F : Nat) (c : OCode) (x : Nat) :
    PhiP (F + 1) c x = PhiStepP (PhiP F) F c x := rfl

theorem PhiStepP_pair (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiStepP prev F (.pair cf cg) x
      = PhiStepP prev F cf x + PhiStepP prev F cg x := rfl

theorem PhiStepP_comp (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiStepP prev F (.comp cf cg) x = PhiStepP prev F cg x
      + PhiStepP prev F cf (out0Val cg x (F + 1)) := rfl

/-- The prec clause of `PhiP`, unfolded: snd-gated prev term,
`(snd + 1)` cf copies, actual-round cg sum. -/
theorem PhiP_prec_eq (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiStepP prev F (.prec cf cg) x
      = if x.unpair.2 = 0 then PhiStepP prev F cf x.unpair.1
        else (x.unpair.2 + 1) * PhiStepP prev F cf x.unpair.1
          + EBSumOfC (fun j => PhiStepP prev F cg
              (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
            (x.unpair.2 - 1)
          + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)) := rfl

theorem PhiStepP_rfind (prev : OCode → Nat → Nat) (F : Nat) (cf : OCode) (x : Nat) :
    PhiStepP prev F (.rfind' cf) x
      = EBSumOfC (fun k => PhiStepP prev F cf
          (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x (F + 1)) := rfl

theorem PhiStepP_leaf (prev : OCode → Nat → Nat) (F : Nat) (x : Nat) :
    PhiStepP prev F .zero x = 0 ∧ PhiStepP prev F .succ x = 0 ∧
    PhiStepP prev F .left x = 0 ∧ PhiStepP prev F .right x = 0 ∧
    PhiStepP prev F .query x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- At snd = 0 the prec term is exactly the single `cf` term
(no cg summands, no prev term). -/
theorem PhiP_prec_snd0 (F : Nat) (cf cg : OCode) (a : Nat) :
    PhiP (F + 1) (.prec cf cg) (Nat.pair a 0) = PhiStepP (PhiP F) F cf a := by
  rw [PhiP_succ, PhiP_prec_eq]
  have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
  have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
  rw [hun1, hun2, if_pos rfl]

/-- At snd = m + 1 the prec term is the `(m + 2)` cf copies, the
actual-round cg sum to `m`, and the prev-fuel prec term. -/
theorem PhiP_prec_succ_form (F : Nat) (cf cg : OCode) (a m : Nat) :
    PhiP (F + 1) (.prec cf cg) (Nat.pair a (m + 1))
      = (m + 1 + 1) * PhiStepP (PhiP F) F cf a
        + EBSumOfC (fun j => PhiStepP (PhiP F) F cg
            (Nat.pair a (Nat.pair j (out0Val (.prec cf cg) (Nat.pair a j) F)))) m
        + PhiP F (.prec cf cg) (Nat.pair a m) := by
  rw [PhiP_succ, PhiP_prec_eq]
  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by rw [Nat.unpair_pair]
  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by rw [Nat.unpair_pair]
  rw [hun1, hun2, if_neg (by omega : (m + 1) ≠ 0)]
  have hsub : m + 1 - 1 = m := by omega
  rw [hsub]

/-! ## Full-code soundness (induction vehicle for the prec case)

Fuel induction on `F` generalizing the input (the prec snd-chain:
prev term at fuel `F` by the fuel IH, `cf`/`cg` terms at fuel
`F + 1` by the code IH), in the loop_collapse_11 auxiliary shape
`∀ F, ∀ G ≤ F, ...` of ClockFreePhiShadow `eval_empty_le_PhiRec_aux`,
adapted: the `rfind'` case uses the same-step clause via a fuel-`G`
auxiliary and `OEvalnQ_persist_le`. -/

set_option maxHeartbeats 400000 in
theorem eval_empty_le_PhiP_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ PhiP G c x := by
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
        rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).1]
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).2.1]
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).2.2.1]
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).2.2.2.1]
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).2.2.2.2]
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
              rw [PhiP_succ, PhiStepP_pair]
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
              rw [PhiP_succ, PhiStepP_comp]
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
              have hqb : qb ≤ PhiStepP (PhiP F) F cf a := ihf a yf qb hf
              rw [PhiP_prec_snd0]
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
                  have hqb : qb ≤ PhiStepP (PhiP F) F cf a := ihf a yf qb hf
                  have hqi : qi ≤ PhiP F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hqz1 : qz ≤ PhiStepP (PhiP F) F cg
                      (Nat.pair a (Nat.pair m i)) := ihg _ z qz hg
                  have hseq : out0Val (.prec cf cg) (Nat.pair a m) F = i :=
                    (out0Val_spec (.prec cf cg) (Nat.pair a m) F i qi hrec).symm
                  have h1 : PhiStepP (PhiP F) F cg
                        (Nat.pair a (Nat.pair m (out0Val (.prec cf cg) (Nat.pair a m) F)))
                      ≤ EBSumOfC (fun j => PhiStepP (PhiP F) F cg
                          (Nat.pair a (Nat.pair j
                            (out0Val (.prec cf cg) (Nat.pair a j) F)))) m :=
                    le_EBSumOfC (g := fun j => PhiStepP (PhiP F) F cg
                      (Nat.pair a (Nat.pair j
                        (out0Val (.prec cf cg) (Nat.pair a j) F)))) (le_refl m)
                  rw [hseq] at h1
                  have hqz : qz ≤ EBSumOfC (fun j => PhiStepP (PhiP F) F cg
                        (Nat.pair a (Nat.pair j
                          (out0Val (.prec cf cg) (Nat.pair a j) F)))) m :=
                    le_trans hqz1 h1
                  rw [PhiP_prec_succ_form]
                  have hm1 : PhiStepP (PhiP F) F cf a
                      ≤ (m + 1 + 1) * PhiStepP (PhiP F) F cf a :=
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
              ∧ qr ≤ EBSumOfC (fun k => PhiP (F + 1) cf (Nat.pair a (m + k)))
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
                qv ≤ PhiP (F + 1) cf z := by
              intro z yv qv hz
              have hz' : OEvalnQ (fun _ => false) (F + 1) cf z = some (yv, qv) :=
                OEvalnQ_persist_le hG (fun _ => false) cf z yv qv hz
              exact ihf z yv qv hz'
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
                  have h0 : PhiP (F + 1) cf (Nat.pair a (m + 0))
                      ≤ EBSumOfC (fun k => PhiP (F + 1) cf (Nat.pair a (m + k)))
                          (m - m) :=
                    le_EBSumOfC (g := fun k => PhiP (F + 1) cf (Nat.pair a (m + k)))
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
                          (fun k => PhiP (F + 1) cf (Nat.pair a (m + k)))
                          (res2 - m)
                        = PhiP (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => PhiP (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) := by
                      have hB : res2 - m = (res2 - (m + 1)) + 1 := by omega
                      have hs := EBSumOfC_succ_split
                        (fun k => PhiP (F + 1) cf (Nat.pair a (m + k)))
                        (res2 - (m + 1))
                      rw [hB, hs]
                      show PhiP (F + 1) cf (Nat.pair a (m + 0))
                          + EBSumOfC (fun k => PhiP (F + 1) cf
                              (Nat.pair a (m + (k + 1)))) (res2 - (m + 1))
                        = PhiP (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => PhiP (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1))
                      have hcong : EBSumOfC
                            (fun k => PhiP (F + 1) cf (Nat.pair a (m + (k + 1))))
                            (res2 - (m + 1))
                          = EBSumOfC (fun k => PhiP (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        EBSumOfC_congr (fun k _ => by
                          have hidx : m + (k + 1) = m + 1 + k := by ring
                          rw [hidx])
                      rw [hcong, show m + 0 = m from Nat.add_zero m]
                    calc qx + qr2
                        ≤ PhiP (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => PhiP (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        Nat.add_le_add hqx hqr
                      _ = EBSumOfC (fun k => PhiP (F + 1) cf (Nat.pair a (m + k)))
                            (res2 - m) := hsplit.symm
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
        have hstop : stopIdx cf (Nat.pair a m) (F + 1) = y - m := by
          have hh := stopIdx_of_eval cf (Nat.pair a m) y q (F + 1) h
          rwa [hun2] at hh
        rw [PhiP_succ, PhiStepP_rfind, hun1, hun2, hstop]
        exact hqr

theorem eval_empty_le_PhiP (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ PhiP F c x :=
  eval_empty_le_PhiP_aux F F le_rfl c x y q h

/-! ## The prec case (main statement of this file) -/

/-- **Prec case, clock-free, arbitrary `cf cg`:** the empty-oracle
query count of `.prec cf cg` at input `x`, fuel `F` is at most
`PhiP F (.prec cf cg) x`, whose prec term is the snd-gated
`(snd + 1)` cf copies plus the actual-round cg sum plus the
prev-fuel prec term (`PhiP_prec_eq`/`PhiP_prec_succ_form`). -/
theorem prec_eval_le_PhiP (cf cg : OCode) (x F y q : Nat)
    (h : OEvalnQ (fun _ => false) F (.prec cf cg) x = some (y, q)) :
    q ≤ PhiP F (.prec cf cg) x :=
  eval_empty_le_PhiP F (.prec cf cg) x y q h

/-- Unconditional tmCost form: empty queries of `.prec cf cg`
(the second tmCost component, 0 on failure) are at most `PhiP`. -/
theorem prec_queries_le_PhiP (cf cg : OCode) (x F : Nat) :
    (tmCost (fun _ => false) F (.prec cf cg) x).2 ≤ PhiP F (.prec cf cg) x := by
  cases he : OEvalnQ (fun _ => false) F (.prec cf cg) x with
  | none =>
    simp [tmCost, he]
  | some p =>
    obtain ⟨y, q⟩ := p
    have h1 := prec_eval_le_PhiP cf cg x F y q he
    simp [tmCost, he]
    exact h1

/-! ## Guard on successful prec trajectories (replayed prec_iter_le) -/

/-- A successful prec evaluation at fuel `F + 1` on `pair a (m + 1)`
has its previous-round value `i` with `i ≤ sqrt F` (cg guard:
`pair a (pair m i) ≤ F`), and `m ≤ sqrt (sqrt F) + 1`. -/
theorem prec_success_rounds_le_sqrt (F : Nat) (cf cg : OCode)
    (a m y q : Nat)
    (h : OEvalnQ (fun _ => false) (F + 1) (.prec cf cg) (Nat.pair a (m + 1)) = some (y, q)) :
    m ≤ Nat.sqrt (Nat.sqrt F) + 1 ∧
    ∃ i qi, OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a m) = some (i, qi)
      ∧ i ≤ Nat.sqrt F := by
  have hx : Nat.pair a (m + 1) ≤ F := eval_succ_guard h
  cases hf : OEvalnQ (fun _ => false) (F + 1) cf a with
  | none => simp [OEvalnQ, hx, hf] at h
  | some pf =>
    obtain ⟨yf, qb⟩ := pf
    cases hrec : OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a m) with
    | none => simp [OEvalnQ, hx, hf, hrec] at h
    | some pr =>
      obtain ⟨i, qi⟩ := pr
      cases hg : OEvalnQ (fun _ => false) (F + 1) cg (Nat.pair a (Nat.pair m i)) with
      | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
      | some pg =>
        obtain ⟨z, qz⟩ := pg
        have hz : Nat.pair a (Nat.pair m i) ≤ F := eval_succ_guard hg
        have h1 : m * m ≤ Nat.pair m i := sq_le_pair_left m i
        have h2 : (Nat.pair m i) * (Nat.pair m i)
            ≤ Nat.pair a (Nat.pair m i) := sq_le_pair_right a _
        have h4 : (m * m) * (m * m) ≤ F :=
          le_trans (Nat.mul_le_mul h1 h1) (le_trans h2 hz)
        have hm2 : m * m ≤ Nat.sqrt F := Nat.le_sqrt.mpr h4
        have hm : m ≤ Nat.sqrt (Nat.sqrt F) := Nat.le_sqrt.mpr hm2
        have hii : i * i ≤ Nat.pair m i := sq_le_pair_right m i
        have hpm : Nat.pair m i ≤ Nat.pair a (Nat.pair m i) := le_snd_pair a _
        have hile2 : i * i ≤ F := le_trans hii (le_trans hpm hz)
        refine ⟨by omega, i, qi, ?_, Nat.le_sqrt.mpr hile2⟩
        rfl

/-! ## Test: precChain at snd = 0 inputs (Phi ≤ 1) -/

def precChain : Nat → OCode
  | 0 => .query
  | d + 1 => .prec (precChain d) .query

theorem PhiP_precChain_zero : ∀ (d F : Nat), PhiP F (precChain d) 0 ≤ 1 := by
  intro d
  induction d with
  | zero =>
    intro F
    cases F with
    | zero => simp [PhiP, precChain]
    | succ F =>
      rw [PhiP_succ]
      show PhiStepP (PhiP F) F .query 0 ≤ 1
      rw [(PhiStepP_leaf _ _ 0).2.2.2.2]
  | succ d ih =>
    intro F
    cases F with
    | zero => simp [PhiP]
    | succ F =>
      rw [PhiP_succ]
      show PhiStepP (PhiP F) F (.prec (precChain d) .query) 0 ≤ 1
      rw [PhiP_prec_eq]
      have hun2 : (0 : Nat).unpair.2 = 0 := rfl
      rw [hun2, if_pos rfl]
      have h1 : (0 : Nat).unpair.1 = 0 := rfl
      rw [h1]
      have := ih (F + 1)
      rw [PhiP_succ] at this
      exact this

/-! ## Test: sqbound_16 `prec_cf_query_empty` shape, PhiP-bounded

Replayed from SquaredBoundShadow.lean lines 6210-6285 (sqbound_16,
generalizing sqbound_07 `prec_right_query_empty`), with the
`sq_fst_le_pair` step replaced by `le_fst_pair` above. -/

theorem prec_cf_query_empty (cf : OCode) (b q a : Nat)
    (hcf : ∀ f, a ≤ f →
      OEvalnQ (fun _ => false) (f + 1) cf a = some (b, q)) :
    ∀ (t f : Nat), t ≤ f → a ≤ f →
      (∀ s ≤ t, Nat.pair a s ≤ f - (t - s)) →
      (∀ s < t, Nat.pair a (Nat.pair s (if s = 0 then b else 0))
        ≤ f - (t - s) + 1) →
      OEvalnQ (fun _ => false) (f + 1) (.prec cf .query) (Nat.pair a t)
        = if t = 0 then some (b, q) else some (0, t * (q + 1) + q) := by
  intro t
  induction t with
  | zero =>
    intro f _ ha h3 _
    have hg : Nat.pair a 0 ≤ f := by
      have := h3 0 le_rfl
      simpa using this
    simp [OEvalnQ, Nat.unpair_pair, hg, hcf f ha]
  | succ t ih =>
    intro f ht ha h3 h4
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ht' : t ≤ f' := by omega
    have ha' : a ≤ f' := by
      have h1 := h3 0 (by omega)
      simp at h1
      have h2 : a ≤ Nat.pair a 0 := le_fst_pair a 0
      omega
    have hrec := ih f' ht' ha' (by
      intro s hs
      have := h3 s (by omega)
      omega) (by
      intro s hs
      have := h4 s (by omega)
      omega)
    have hgouter : Nat.pair a (t + 1) ≤ f' + 1 := by
      have := h3 (t + 1) le_rfl
      simpa using this
    have hgq : Nat.pair a (Nat.pair t (if t = 0 then b else 0))
        ≤ f' + 1 := by
      have := h4 t (by omega)
      omega
    have hcf1 := hcf (f' + 1) (by omega)
    by_cases ht0 : t = 0
    · subst ht0
      have hgq0 : Nat.pair a (Nat.pair 0 b) ≤ f' + 1 := by
        simpa using hgq
      have hg0 : Nat.pair a 0 ≤ f' := by
        have := h3 0 (by omega)
        simpa using this
      have hcf0 := hcf f' ha'
      simp [OEvalnQ, Nat.unpair_pair, hgouter, ha, ha', hcf1, hcf0, hrec, hgq0,
        hg0] <;> ring
    · have hrec' : OEvalnQ (fun _ => false) (f' + 1) (.prec cf .query)
          (Nat.pair a t) = some (0, t * (q + 1) + q) := by
        rwa [if_neg ht0] at hrec
      have hstep : OEvalnQ (fun _ => false) (f' + 1 + 1)
            (.prec cf .query) (Nat.pair a (t + 1))
          = do
            guard (Nat.pair a (t + 1) ≤ f' + 1)
            let (_b, qb) ← OEvalnQ (fun _ => false) (f' + 1 + 1) cf a
            let (i, qi) ← OEvalnQ (fun _ => false) (f' + 1)
              (.prec cf .query) (Nat.pair a t)
            let (z, qz) ← OEvalnQ (fun _ => false) (f' + 1 + 1) .query
              (Nat.pair a (Nat.pair t i))
            return (z, qb + qi + qz) := by
        simp [OEvalnQ, Nat.unpair_pair, hgouter, ha]
      have hgq0 : Nat.pair a (Nat.pair t 0) ≤ f' + 1 := by
        rwa [if_neg ht0] at hgq
      rw [hstep, hrec']
      simp [OEvalnQ, ha, hgq0, ht0, hgouter, hcf1]
      ring

/-- The `t * (q + 1) + q` query shape is upper-bounded by `PhiP` on
every instance satisfying the sqbound_16 hypotheses (round `t = 0`:
`q`; rounds `t ≥ 1`: `t * (q + 1) + q`). -/
theorem prec_cf_query_phiP_bound (cf : OCode) (b q a : Nat)
    (hcf : ∀ f, a ≤ f →
      OEvalnQ (fun _ => false) (f + 1) cf a = some (b, q))
    (t f : Nat) (ht : t ≤ f) (ha : a ≤ f)
    (h3 : ∀ s ≤ t, Nat.pair a s ≤ f - (t - s))
    (h4 : ∀ s < t, Nat.pair a (Nat.pair s (if s = 0 then b else 0))
      ≤ f - (t - s) + 1) :
    (if t = 0 then q else t * (q + 1) + q) ≤ PhiP (f + 1) (.prec cf .query) (Nat.pair a t) := by
  have hev := prec_cf_query_empty cf b q a hcf t f ht ha h3 h4
  by_cases ht0 : t = 0
  · subst ht0
    rw [if_pos rfl] at hev ⊢
    exact prec_eval_le_PhiP cf .query (Nat.pair a 0) (f + 1) b q hev
  · rw [if_neg ht0] at hev ⊢
    exact prec_eval_le_PhiP cf .query (Nat.pair a t) (f + 1) 0 (t * (q + 1) + q) hev

/-- The sqbound_07 instance `cf = .right`: `right` at `a` returns
`(a.unpair.2, 0)` whenever `a ≤ f`, so round `t ≥ 1` queries are
exactly `t`, and `PhiP` upper-bounds them. -/
theorem prec_right_query_phiP_bound (a t f : Nat) (ht : t ≤ f) (ha : a ≤ f)
    (h3 : ∀ s ≤ t, Nat.pair a s ≤ f - (t - s))
    (h4 : ∀ s < t, Nat.pair a (Nat.pair s (if s = 0 then a.unpair.2 else 0))
      ≤ f - (t - s) + 1) :
    (if t = 0 then 0 else t) ≤ PhiP (f + 1) (.prec .right .query) (Nat.pair a t) := by
  have hcf : ∀ g, a ≤ g →
      OEvalnQ (fun _ => false) (g + 1) .right a = some (a.unpair.2, 0) := by
    intro g hg
    simp [OEvalnQ, hg]
  have h := prec_cf_query_phiP_bound .right a.unpair.2 0 a hcf t f ht ha h3 h4
  simpa using h

/-! ## Concrete kernel checks (via the shape theorem above, no `decide`
on `OEvalnQ`, whose equation-compiler form does not kernel-reduce) -/

theorem prec_query_query_eval_t2 :
    OEvalnQ (fun _ => false) 40 (.prec .query .query) (Nat.pair 0 2)
      = some (0, 5) := by
  have hcf : ∀ g, 0 ≤ g →
      OEvalnQ (fun _ => false) (g + 1) .query 0 = some (0, 1) := by
    intro g hg
    simp [OEvalnQ, hg]
  have hev := prec_cf_query_empty .query 0 1 0 hcf 2 39 (by omega) (by omega)
    (by intro s hs; interval_cases s <;> decide)
    (by intro s hs; interval_cases s <;> decide)
  simpa using hev

example : 5 ≤ PhiP 40 (.prec .query .query) (Nat.pair 0 2) :=
  prec_eval_le_PhiP .query .query (Nat.pair 0 2) 40 0 5 prec_query_query_eval_t2

theorem prec_query_query_eval_t3 :
    OEvalnQ (fun _ => false) 200 (.prec .query .query) (Nat.pair 0 3)
      = some (0, 7) := by
  have hcf : ∀ g, 0 ≤ g →
      OEvalnQ (fun _ => false) (g + 1) .query 0 = some (0, 1) := by
    intro g hg
    simp [OEvalnQ, hg]
  have hev := prec_cf_query_empty .query 0 1 0 hcf 3 199 (by omega) (by omega)
    (by intro s hs; interval_cases s <;> decide)
    (by intro s hs; interval_cases s <;> decide)
  simpa using hev

example : 7 ≤ PhiP 200 (.prec .query .query) (Nat.pair 0 3) :=
  prec_eval_le_PhiP .query .query (Nat.pair 0 3) 200 0 7 prec_query_query_eval_t3

/-! ## Replay: depth-3 family codes (BothCollapseShadow) -/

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

def depth3Code : Nat → OCode
  | T => .prec (.rfind' (.pair (subFrom T) (.prec .succ (queryTree 3)))) .query

theorem codeSize_depth3Code : ∀ T,
    codeSize (depth3Code T) = 2 * T * T + 8 * T + 16 := by
  intro T
  show codeSize (.prec (.rfind' (.pair (subFrom T)
    (.prec .succ (queryTree 3)))) .query) = 2 * T * T + 8 * T + 16
  simp [codeSize, codeSize_subFrom, codeSize_queryTree]
  ring

/-- Depth-3 family at guard-maximal fuel: with
`F + 1 = codeSize (depth3Code T) = 2T² + 8T + 16` and snd-0 input
`pair a 0`, the prec term of `PhiP` is definitionally the single
`cf` step term at `a` (the rfind' term).  Bound-form value recorded;
no attainment claim. -/
theorem depth3_phiP_guardmax (T a : Nat) :
    PhiP (codeSize (depth3Code T)) (depth3Code T) (Nat.pair a 0)
      = PhiStepP (PhiP (2 * T * T + 8 * T + 15)) (2 * T * T + 8 * T + 15)
          (.rfind' (.pair (subFrom T) (.prec .succ (queryTree 3)))) a := by
  have hsz : codeSize (depth3Code T) = (2 * T * T + 8 * T + 15) + 1 := by
    have h := codeSize_depth3Code T
    omega
  rw [hsz, PhiP_succ]
  show PhiStepP (PhiP (2 * T * T + 8 * T + 15)) (2 * T * T + 8 * T + 15)
    (.prec (.rfind' (.pair (subFrom T) (.prec .succ (queryTree 3)))) .query)
    (Nat.pair a 0) = _
  rw [PhiP_prec_eq]
  have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
  have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
  rw [hun1, hun2, if_pos rfl]

/-- At the guard-maximal fuel and input 0, `PhiP` of the depth-3 code
is at most the rfind' step term (equality by `depth3_phiP_guardmax`). -/
theorem depth3_phiP_guardmax_le (T : Nat) :
    PhiP (codeSize (depth3Code T)) (depth3Code T) 0
      ≤ PhiStepP (PhiP (2 * T * T + 8 * T + 15)) (2 * T * T + 8 * T + 15)
          (.rfind' (.pair (subFrom T) (.prec .succ (queryTree 3)))) 0 := by
  have h := depth3_phiP_guardmax T 0
  have h00 : Nat.pair 0 0 = 0 := rfl
  rw [h00] at h
  exact le_of_eq h

end PhiCasePrec

#print axioms PhiCasePrec.prec_queries_le_PhiP
#print axioms PhiCasePrec.prec_eval_le_PhiP
#print axioms PhiCasePrec.prec_cf_query_empty
#print axioms PhiCasePrec.prec_cf_query_phiP_bound
#print axioms PhiCasePrec.prec_right_query_phiP_bound
#print axioms PhiCasePrec.PhiP_precChain_zero
#print axioms PhiCasePrec.depth3_phiP_guardmax
#print axioms PhiCasePrec.prec_success_rounds_le_sqrt
