import SlotIIAtom

/-!
# Clock-free Phi: the pair case (PhiCasePair)

Replay, with attribution, of the definitions of
`ClockFreePhiShadow.lean` (read-only; not imported): `rankR`/`rankP`/
`bfR`/`bfP`/`Bnd` (lines 57-84), `vBoundU` (line 637), `EBSumOfC`
(line 854), `stopIdx` (line 1115), `PhiAuxStep`/`PhiAux` (lines
1172-1193), `out0Val` (line 1563), `straightB` (line 1578), `rank`/
`erank`/`fFac` (lines 1671-1732), and `PhiStep`/`PhiRec`/`PhiPsi`/
`Phi` (lines 2563-2585, 2993-2997). `evalB`/`codeSize`/`OEvalnQ`/
`tmCost` are `SlotIIAtom`'s own. Definitions are replayed verbatim;
the proofs below are new to this file except where marked adapted.

Census verdict on the banked pair term: it is already sum-shaped,
not max-shaped — `PhiStep prev F (.pair cf cg) x
= PhiStep prev F cf x + PhiStep prev F cg x` (line 2569), and
`PhiAuxStep` likewise (line 1178). No redefinition is needed: the
pair case closes by additivity of query counts over the two
components (`OEvalnQ` pair clause: `q = qf + qg`) plus the three
component IH forms (PhiRec-step, PhiPsi, Bnd). The rfind'/prec
subcodes inside a component are handled by the IH hypotheses, not
re-proved here; simultaneous hitting is sqbound's search problem
and is not claimed here.

Deliverables (pair case only, no claim beyond it):
* `PhiStep_pair_sound`: the step-level induction step.
* `Phi_pair_sound`: empty-oracle eval bound
  `q ≤ Phi (F+1) (.pair cf cg) x` from the three component IH forms.
* `Phi_pair_sound_tmCost`: the `tmCost` form.
* `Phi_pair_sound_straight`: unconditional for straight components
  (straight soundness proved here by induction on the code).
* Sanity instances: `cf4` (sqbound's straight fourth-power code,
  replayed) paired with `query`, and the depth-1 `pair query query`.
-/

namespace PhiCasePair

open SlotIIAtom

/-! ## Replay (ClockFreePhiShadow): ranks, Bnd, vBoundU -/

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

/-! ## Replay (ClockFreePhiShadow): EBSumOfC, stopIdx -/

def EBSumOfC (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | B + 1 => EBSumOfC g B + g (B + 1)

def stopIdx (cf : OCode) (x F : Nat) : Nat :=
  match OEvalnQ (fun _ => false) F (.rfind' cf) x with
  | some (y, _) => y - x.unpair.2
  | none => 0

/-! ## Replay (ClockFreePhiShadow): PhiAuxStep/PhiAux -/

def PhiAuxStep (prev : OCode → Nat → Nat) (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 1
  | .succ, _ => 1
  | .left, _ => 1
  | .right, _ => 1
  | .query, _ => 1
  | .pair cf cg, x => PhiAuxStep prev F cf x + PhiAuxStep prev F cg x
  | .comp cf cg, x => PhiAuxStep prev F cg x
      + min (EBSumOfC (PhiAuxStep prev F cf) (vBoundU (F + 1) cg x))
            (Bnd cf (F + 1))
  | .prec cf cg, x => (x.unpair.2 + 1) * PhiAuxStep prev F cf x.unpair.1
      + EBSumOfC (fun j => EBSumOfC
          (fun i => PhiAuxStep prev F cg (Nat.pair x.unpair.1 (Nat.pair j i)))
          (Nat.sqrt F)) x.unpair.2
      + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))
  | .rfind' cf, x => EBSumOfC
      (fun k => PhiAuxStep prev F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1))

def PhiAux : Nat → OCode → Nat → Nat
  | 0 => fun _ _ => 0
  | F + 1 => PhiAuxStep (PhiAux F) F

/-! ## Replay (ClockFreePhiShadow): out0Val, straightB -/

def out0Val (c : OCode) (x F : Nat) : Nat :=
  match evalB (fun _ => false) (F + codeSize c + 1) F c x with
  | some (y, _) => y
  | none => x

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

/-! ## Replay (sqbound via ClockFreePhiShadow): rank, erank, fFac -/

def rank : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (rank cf) (rank cg)
  | .comp cf cg => max (rank cf) (rank cg)
  | .prec cf cg => max (rank cf) (rank cg) + 1
  | .rfind' cf => rank cf + 1

theorem pair_eq (a b : Nat) :
    Nat.pair a b = if a < b then b * b + a else a * a + a + b := rfl

theorem sq_snd_le_pair (a b : Nat) : b * b ≤ Nat.pair a b := by
  rw [pair_eq]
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

def erank : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (rank cf) (rank cg)
  | .comp cf cg => max (rank cf) (rank cg)
  | .prec cf cg => max (rank cf) (rank cg)
  | .rfind' cf => rank cf

def fFac (F : Nat) : OCode → Nat → Nat
  | .prec _ _, x => x.unpair.2 + 1
  | .rfind' _, x => (Nat.sqrt F + 3) - x.unpair.2
  | _, _ => 1

theorem erank_le_rank (d : OCode) : erank d ≤ rank d := by
  cases d <;> simp [erank, rank]

theorem fFac_le_sqrt_add_three (F : Nat) (c : OCode) (z : Nat)
    (hz : z ≤ F) : fFac F c z ≤ Nat.sqrt F + 3 := by
  have h1 : z.unpair.2 ≤ Nat.sqrt F :=
    le_trans (snd_unpair_le_sqrt z) (Nat.sqrt_le_sqrt hz)
  cases c <;> simp [fFac] <;> omega

/-! ## Replay (ClockFreePhiShadow): PhiStep/PhiRec, PhiPsi/Phi -/

def PhiStep (prev : OCode → Nat → Nat) (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, _ => 0
  | .left, _ => 0
  | .right, _ => 0
  | .query, _ => 1
  | .pair cf cg, x => PhiStep prev F cf x + PhiStep prev F cg x
  | .comp cf cg, x => PhiStep prev F cg x
      + PhiStep prev F cf (out0Val cg x (F + 1))
  | .prec cf cg, x => if x.unpair.2 = 0 then PhiStep prev F cf x.unpair.1
      else (x.unpair.2 + 1) * PhiStep prev F cf x.unpair.1
        + EBSumOfC (fun j => PhiStep prev F cg
            (Nat.pair x.unpair.1
              (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
          (x.unpair.2 - 1)
        + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))
  | .rfind' cf, x => EBSumOfC
      (fun k => PhiAuxStep (PhiAux F) F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1))

def PhiRec : Nat → OCode → Nat → Nat
  | 0 => fun _ _ => 0
  | F + 1 => PhiStep (PhiRec F) F

theorem PhiRec_succ (F : Nat) (c : OCode) (x : Nat) :
    PhiRec (F + 1) c x = PhiStep (PhiRec F) F c x := rfl

theorem PhiStep_pair (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiStep prev F (.pair cf cg) x
      = PhiStep prev F cf x + PhiStep prev F cg x := rfl

theorem PhiStep_leaf (prev : OCode → Nat → Nat) (F : Nat) (x : Nat) :
    PhiStep prev F .zero x = 0 ∧ PhiStep prev F .succ x = 0 ∧
    PhiStep prev F .left x = 0 ∧ PhiStep prev F .right x = 0 ∧
    PhiStep prev F .query x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

def PhiPsi (F : Nat) (c : OCode) (x : Nat) : Nat :=
  codeSize c * (Nat.sqrt F + 3) ^ (erank c) * fFac F c x

def Phi (F : Nat) (c : OCode) (x : Nat) : Nat :=
  min (PhiRec F c x) (min (PhiPsi F c x) (Bnd c F))

/-! ## Pair evaluation splits (adapted from the banked PhiRec pair case) -/

theorem pair_eval_split (F : Nat) (cf cg : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) (F + 1) (.pair cf cg) x = some (y, q)) :
    ∃ yf qf yg qg,
      OEvalnQ (fun _ => false) (F + 1) cf x = some (yf, qf) ∧
      OEvalnQ (fun _ => false) (F + 1) cg x = some (yg, qg) ∧
      y = Nat.pair yf yg ∧ q = qf + qg ∧ x ≤ F := by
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
        exact ⟨yf, qf, yg, qg, rfl, rfl, rfl, rfl, hx⟩
  · simp [OEvalnQ, hx] at h

/-! ## The PhiStep pair-term is a sum (census: no correction needed) -/

theorem PhiStep_pair_term (prev : OCode → Nat → Nat) (F : Nat)
    (cf cg : OCode) (x : Nat) :
    PhiStep prev F (.pair cf cg) x
      = PhiStep prev F cf x + PhiStep prev F cg x := rfl

/-! ## Sum-shape for the two closed forms (Bnd, PhiPsi) over a pair -/

theorem Bnd_component_le (F : Nat) (cf cg : OCode) :
    Bnd cf F ≤ codeSize cf *
      ((bfR F) ^ (max (rankR cf) (rankR cg)) *
       (bfP F) ^ (max (rankP cf) (rankP cg))) := by
  unfold Bnd
  have hR : (bfR F) ^ (rankR cf) ≤ (bfR F) ^ (max (rankR cf) (rankR cg)) :=
    Nat.pow_le_pow_right (one_le_bfR F) (Nat.le_max_left _ _)
  have hP : (bfP F) ^ (rankP cf) ≤ (bfP F) ^ (max (rankP cf) (rankP cg)) :=
    Nat.pow_le_pow_right (by simp [bfP]) (Nat.le_max_left _ _)
  calc codeSize cf * (bfR F) ^ (rankR cf) * (bfP F) ^ (rankP cf)
      ≤ codeSize cf * (bfR F) ^ (max (rankR cf) (rankR cg)) *
          (bfP F) ^ (max (rankP cf) (rankP cg)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) hP
    _ = codeSize cf *
          ((bfR F) ^ (max (rankR cf) (rankR cg)) *
           (bfP F) ^ (max (rankP cf) (rankP cg))) := by ring

theorem Bnd_add_pair_le (F : Nat) (cf cg : OCode) :
    Bnd cf F + Bnd cg F ≤ Bnd (.pair cf cg) F := by
  have hf := Bnd_component_le F cf cg
  have hg0 := Bnd_component_le F cg cf
  have hmaxR : max (rankR cg) (rankR cf) = max (rankR cf) (rankR cg) :=
    Nat.max_comm _ _
  have hmaxP : max (rankP cg) (rankP cf) = max (rankP cf) (rankP cg) :=
    Nat.max_comm _ _
  rw [hmaxR, hmaxP] at hg0
  have hpair : Bnd (.pair cf cg) F =
      codeSize (.pair cf cg) *
        ((bfR F) ^ (max (rankR cf) (rankR cg)) *
         (bfP F) ^ (max (rankP cf) (rankP cg))) := by
    simp only [Bnd, rankR, rankP]; ring
  rw [hpair]
  have hsize : codeSize (.pair cf cg) = 1 + codeSize cf + codeSize cg := rfl
  rw [hsize]
  have heq : (1 + codeSize cf + codeSize cg) *
        ((bfR F) ^ (max (rankR cf) (rankR cg)) *
         (bfP F) ^ (max (rankP cf) (rankP cg)))
      = codeSize cf * ((bfR F) ^ (max (rankR cf) (rankR cg)) *
            (bfP F) ^ (max (rankP cf) (rankP cg)))
        + codeSize cg * ((bfR F) ^ (max (rankR cf) (rankR cg)) *
            (bfP F) ^ (max (rankP cf) (rankP cg)))
        + ((bfR F) ^ (max (rankR cf) (rankR cg)) *
           (bfP F) ^ (max (rankP cf) (rankP cg))) := by ring
  rw [heq]
  exact Nat.le_add_right_of_le (Nat.add_le_add hf hg0)

theorem psiFactor_le_pair (F : Nat) (c cg : OCode) (x : Nat) (hx : x ≤ F) :
    (Nat.sqrt F + 3) ^ (erank c) * fFac F c x
      ≤ (Nat.sqrt F + 3) ^ (erank (.pair c cg)) := by
  have hB : 1 ≤ Nat.sqrt F + 3 := by omega
  have hfFac : fFac F c x ≤ Nat.sqrt F + 3 := fFac_le_sqrt_add_three F c x hx
  cases c with
  | zero =>
    simp only [erank, fFac, pow_zero, Nat.mul_one]
    exact Nat.one_le_pow _ _ hB
  | succ =>
    simp only [erank, fFac, pow_zero, Nat.mul_one]
    exact Nat.one_le_pow _ _ hB
  | left =>
    simp only [erank, fFac, pow_zero, Nat.mul_one]
    exact Nat.one_le_pow _ _ hB
  | right =>
    simp only [erank, fFac, pow_zero, Nat.mul_one]
    exact Nat.one_le_pow _ _ hB
  | query =>
    simp only [erank, fFac, pow_zero, Nat.mul_one]
    exact Nat.one_le_pow _ _ hB
  | pair a b =>
    have h1 : (Nat.sqrt F + 3) ^ (erank (.pair a b)) * fFac F (.pair a b) x
        ≤ (Nat.sqrt F + 3) ^ (max (rank (.pair a b)) (rank cg)) := by
      have he : erank (.pair a b) ≤ max (rank (.pair a b)) (rank cg) := by
        simp only [erank, rank]; omega
      have hf1 : fFac F (.pair a b) x = 1 := by simp [fFac]
      rw [hf1, Nat.mul_one]
      exact Nat.pow_le_pow_right hB he
    exact h1
  | comp a b =>
    have he : erank (.comp a b) ≤ max (rank (.comp a b)) (rank cg) := by
      simp only [erank, rank]; omega
    have hf1 : fFac F (.comp a b) x = 1 := by simp [fFac]
    rw [hf1, Nat.mul_one]
    exact Nat.pow_le_pow_right hB he
  | prec a b =>
    have he : erank (.prec a b) + 1
        ≤ erank (.pair (.prec a b) cg) := by
      simp only [erank, rank]; omega
    calc (Nat.sqrt F + 3) ^ (erank (.prec a b)) * fFac F (.prec a b) x
        ≤ (Nat.sqrt F + 3) ^ (erank (.prec a b)) * (Nat.sqrt F + 3) :=
          Nat.mul_le_mul_left _ hfFac
      _ = (Nat.sqrt F + 3) ^ (erank (.prec a b) + 1) := by
          rw [pow_succ]
      _ ≤ (Nat.sqrt F + 3) ^ (erank (.pair (.prec a b) cg)) :=
          Nat.pow_le_pow_right hB he
  | rfind' a =>
    have he : erank (.rfind' a) + 1 ≤ erank (.pair (.rfind' a) cg) := by
      simp only [erank, rank]; omega
    calc (Nat.sqrt F + 3) ^ (erank (.rfind' a)) * fFac F (.rfind' a) x
        ≤ (Nat.sqrt F + 3) ^ (erank (.rfind' a)) * (Nat.sqrt F + 3) :=
          Nat.mul_le_mul_left _ hfFac
      _ = (Nat.sqrt F + 3) ^ (erank (.rfind' a) + 1) := by
          rw [pow_succ]
      _ ≤ (Nat.sqrt F + 3) ^ (erank (.pair (.rfind' a) cg)) :=
          Nat.pow_le_pow_right hB he

theorem PhiPsi_component_le (F : Nat) (c cg : OCode) (x : Nat) (hx : x ≤ F) :
    PhiPsi F c x ≤ codeSize c * (Nat.sqrt F + 3) ^ (erank (.pair c cg)) := by
  have h := psiFactor_le_pair F c cg x hx
  unfold PhiPsi
  calc codeSize c * (Nat.sqrt F + 3) ^ (erank c) * fFac F c x
      = codeSize c * ((Nat.sqrt F + 3) ^ (erank c) * fFac F c x) := by ring
    _ ≤ codeSize c * (Nat.sqrt F + 3) ^ (erank (.pair c cg)) :=
        Nat.mul_le_mul_left _ h

theorem PhiPsi_add_pair_le (F : Nat) (cf cg : OCode) (x : Nat) (hx : x ≤ F) :
    PhiPsi F cf x + PhiPsi F cg x ≤ PhiPsi F (.pair cf cg) x := by
  have hf := PhiPsi_component_le F cf cg x hx
  have hg0 := PhiPsi_component_le F cg cf x hx
  have hcomm : erank (.pair cg cf) = erank (.pair cf cg) := by
    simp [erank, Nat.max_comm]
  rw [hcomm] at hg0
  have hpair : PhiPsi F (.pair cf cg) x =
      codeSize (.pair cf cg) * (Nat.sqrt F + 3) ^ (erank (.pair cf cg)) := by
    simp [PhiPsi, fFac]
  rw [hpair]
  have hsize : codeSize (.pair cf cg) = 1 + codeSize cf + codeSize cg := rfl
  rw [hsize]
  have heq : (1 + codeSize cf + codeSize cg) *
        (Nat.sqrt F + 3) ^ (erank (.pair cf cg))
      = codeSize cf * (Nat.sqrt F + 3) ^ (erank (.pair cf cg))
        + codeSize cg * (Nat.sqrt F + 3) ^ (erank (.pair cf cg))
        + (Nat.sqrt F + 3) ^ (erank (.pair cf cg)) := by ring
  rw [heq]
  exact Nat.le_add_right_of_le (Nat.add_le_add hf hg0)

/-! ## Main: the PhiStep pair induction step -/

theorem PhiStep_pair_sound (prev : OCode → Nat → Nat) (F : Nat)
    (cf cg : OCode) (x y q : Nat)
    (ihf : ∀ (yf qf : Nat),
      OEvalnQ (fun _ => false) (F + 1) cf x = some (yf, qf) →
      qf ≤ PhiStep prev F cf x)
    (ihg : ∀ (yg qg : Nat),
      OEvalnQ (fun _ => false) (F + 1) cg x = some (yg, qg) →
      qg ≤ PhiStep prev F cg x)
    (h : OEvalnQ (fun _ => false) (F + 1) (.pair cf cg) x = some (y, q)) :
    q ≤ PhiStep prev F (.pair cf cg) x := by
  obtain ⟨yf, qf, yg, qg, hf, hg, -, rfl, -⟩ := pair_eval_split F cf cg x y q h
  rw [PhiStep_pair]
  exact Nat.add_le_add (ihf yf qf hf) (ihg yg qg hg)

/-! ## Main: Phi_pair_sound (min-form Phi, three component IH forms) -/

theorem Phi_pair_sound (F : Nat) (cf cg : OCode) (x y q : Nat)
    (ihf_rec : ∀ (yf qf : Nat),
      OEvalnQ (fun _ => false) (F + 1) cf x = some (yf, qf) →
      qf ≤ PhiStep (PhiRec F) F cf x)
    (ihf_psi : ∀ (yf qf : Nat),
      OEvalnQ (fun _ => false) (F + 1) cf x = some (yf, qf) →
      qf ≤ PhiPsi (F + 1) cf x)
    (ihf_bnd : ∀ (yf qf : Nat),
      OEvalnQ (fun _ => false) (F + 1) cf x = some (yf, qf) →
      qf ≤ Bnd cf (F + 1))
    (ihg_rec : ∀ (yg qg : Nat),
      OEvalnQ (fun _ => false) (F + 1) cg x = some (yg, qg) →
      qg ≤ PhiStep (PhiRec F) F cg x)
    (ihg_psi : ∀ (yg qg : Nat),
      OEvalnQ (fun _ => false) (F + 1) cg x = some (yg, qg) →
      qg ≤ PhiPsi (F + 1) cg x)
    (ihg_bnd : ∀ (yg qg : Nat),
      OEvalnQ (fun _ => false) (F + 1) cg x = some (yg, qg) →
      qg ≤ Bnd cg (F + 1))
    (h : OEvalnQ (fun _ => false) (F + 1) (.pair cf cg) x = some (y, q)) :
    q ≤ Phi (F + 1) (.pair cf cg) x := by
  obtain ⟨yf, qf, yg, qg, hf, hg, -, rfl, hx⟩ :=
    pair_eval_split F cf cg x y q h
  have hrec : qf + qg ≤ PhiRec (F + 1) (.pair cf cg) x := by
    rw [PhiRec_succ, PhiStep_pair]
    exact Nat.add_le_add (ihf_rec yf qf hf) (ihg_rec yg qg hg)
  have hpsi : qf + qg ≤ PhiPsi (F + 1) (.pair cf cg) x :=
    le_trans (Nat.add_le_add (ihf_psi yf qf hf) (ihg_psi yg qg hg))
      (PhiPsi_add_pair_le (F + 1) cf cg x (by omega))
  have hbnd : qf + qg ≤ Bnd (.pair cf cg) (F + 1) :=
    le_trans (Nat.add_le_add (ihf_bnd yf qf hf) (ihg_bnd yg qg hg))
      (Bnd_add_pair_le (F + 1) cf cg)
  unfold Phi
  exact le_min hrec (le_min hpsi hbnd)

theorem Phi_pair_sound_tmCost (F : Nat) (cf cg : OCode) (x q : Nat)
    (ihf_rec : ∀ (yf qf : Nat),
      OEvalnQ (fun _ => false) (F + 1) cf x = some (yf, qf) →
      qf ≤ PhiStep (PhiRec F) F cf x)
    (ihf_psi : ∀ (yf qf : Nat),
      OEvalnQ (fun _ => false) (F + 1) cf x = some (yf, qf) →
      qf ≤ PhiPsi (F + 1) cf x)
    (ihf_bnd : ∀ (yf qf : Nat),
      OEvalnQ (fun _ => false) (F + 1) cf x = some (yf, qf) →
      qf ≤ Bnd cf (F + 1))
    (ihg_rec : ∀ (yg qg : Nat),
      OEvalnQ (fun _ => false) (F + 1) cg x = some (yg, qg) →
      qg ≤ PhiStep (PhiRec F) F cg x)
    (ihg_psi : ∀ (yg qg : Nat),
      OEvalnQ (fun _ => false) (F + 1) cg x = some (yg, qg) →
      qg ≤ PhiPsi (F + 1) cg x)
    (ihg_bnd : ∀ (yg qg : Nat),
      OEvalnQ (fun _ => false) (F + 1) cg x = some (yg, qg) →
      qg ≤ Bnd cg (F + 1))
    (h : tmCost (fun _ => false) (F + 1) (.pair cf cg) x = (F + 1, q)) :
    q ≤ Phi (F + 1) (.pair cf cg) x := by
  cases he : OEvalnQ (fun _ => false) (F + 1) (.pair cf cg) x with
  | none =>
    simp [tmCost, he] at h
    omega
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact Phi_pair_sound F cf cg x y q ihf_rec ihf_psi ihf_bnd
      ihg_rec ihg_psi ihg_bnd he

/-! ## Straight-line soundness (new here; feeds the unconditional instances) -/

theorem straight_eval_le_PhiStep : ∀ (cf : OCode), straightB cf = true →
    ∀ (prev : OCode → Nat → Nat) (F : Nat) (x y q : Nat),
      OEvalnQ (fun _ => false) (F + 1) cf x = some (y, q) →
      q ≤ PhiStep prev F cf x := by
  intro cf
  induction cf with
  | zero =>
    intro _ prev F x y q h
    by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(PhiStep_leaf prev F x).1]
  | succ =>
    intro _ prev F x y q h
    by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(PhiStep_leaf prev F x).2.1]
  | left =>
    intro _ prev F x y q h
    by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(PhiStep_leaf prev F x).2.2.1]
  | right =>
    intro _ prev F x y q h
    by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [(PhiStep_leaf prev F x).2.2.2.1]
  | query =>
    intro _ prev F x y q h
    by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
    obtain ⟨_, rfl⟩ := h
    rw [(PhiStep_leaf prev F x).2.2.2.2]
  | pair cf cg ihf ihg =>
    intro hst prev F x y q h
    simp only [straightB, Bool.and_eq_true] at hst
    obtain ⟨yf, qf, yg, qg, hf, hg, -, rfl, -⟩ :=
      pair_eval_split F cf cg x y q h
    rw [PhiStep_pair]
    exact Nat.add_le_add (ihf hst.1 prev F x yf qf hf)
      (ihg hst.2 prev F x yg qg hg)
  | comp cf cg ihf ihg =>
    intro hst prev F x y q h
    simp only [straightB, Bool.and_eq_true] at hst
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
          have hcf := ihf hst.1 prev F yg yf qf hf
          have hyg : yg = out0Val cg x (F + 1) := by
            have h2 : evalB (fun _ => false) (F + 1 + codeSize cg + 1) (F + 1) cg x
                = some (yg, qg) := by
              rw [evalB_eq_OEvalnQ _ _ _ _ _ (by omega)]
              exact hg
            simp [out0Val, h2]
          rw [show PhiStep prev F (.comp cf cg) x =
              PhiStep prev F cg x + PhiStep prev F cf (out0Val cg x (F + 1)) from rfl,
            ← hyg]
          exact Nat.add_le_add (ihg hst.2 prev F x yg qg hg) hcf
    · simp [OEvalnQ, hx] at h
  | prec cf cg _ _ =>
    intro hst
    simp [straightB] at hst
  | rfind' cf _ =>
    intro hst
    simp [straightB] at hst

/-- Straight-line codes: PhiStep is at most the code size
(adapted from banked `PhiStep_straight_le`). -/
theorem PhiStep_straight_le : ∀ (cf : OCode), straightB cf = true →
    ∀ (prev : OCode → Nat → Nat) (F z : Nat),
      PhiStep prev F cf z ≤ codeSize cf := by
  intro cf
  induction cf with
  | zero =>
    intro _ prev F z
    rw [(PhiStep_leaf prev F z).1]; simp [codeSize]
  | succ =>
    intro _ prev F z
    rw [(PhiStep_leaf prev F z).2.1]; simp [codeSize]
  | left =>
    intro _ prev F z
    rw [(PhiStep_leaf prev F z).2.2.1]; simp [codeSize]
  | right =>
    intro _ prev F z
    rw [(PhiStep_leaf prev F z).2.2.2.1]; simp [codeSize]
  | query =>
    intro _ prev F z
    rw [(PhiStep_leaf prev F z).2.2.2.2]; simp [codeSize]
  | pair cf cg ihf ihg =>
    intro hst prev F z
    simp only [straightB, Bool.and_eq_true] at hst
    rw [PhiStep_pair]
    have h1 := ihf hst.1 prev F z
    have h2 := ihg hst.2 prev F z
    have hsize : codeSize (.pair cf cg) = 1 + codeSize cf + codeSize cg := rfl
    omega
  | comp cf cg ihf ihg =>
    intro hst prev F z
    simp only [straightB, Bool.and_eq_true] at hst
    rw [show PhiStep prev F (.comp cf cg) z =
        PhiStep prev F cg z + PhiStep prev F cf (out0Val cg z (F + 1)) from rfl]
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

theorem fFac_eq_one_of_straight (F : Nat) (c : OCode) (x : Nat)
    (hst : straightB c = true) : fFac F c x = 1 := by
  cases c <;> simp [straightB, fFac] at hst ⊢

theorem codeSize_le_Bnd (c : OCode) (F : Nat) : codeSize c ≤ Bnd c F := by
  unfold Bnd
  have h1 : 1 ≤ (bfR F) ^ (rankR c) :=
    Nat.one_le_pow _ _ (one_le_bfR F)
  have h2 : 1 ≤ (bfP F) ^ (rankP c) :=
    Nat.one_le_pow _ _ (by simp [bfP])
  calc codeSize c = codeSize c * 1 * 1 := by ring
    _ ≤ codeSize c * (bfR F) ^ (rankR c) * (bfP F) ^ (rankP c) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2

theorem codeSize_le_PhiPsi_of_straight (F : Nat) (c : OCode) (x : Nat)
    (hst : straightB c = true) : codeSize c ≤ PhiPsi F c x := by
  have hf : fFac F c x = 1 := fFac_eq_one_of_straight F c x hst
  unfold PhiPsi
  rw [hf, Nat.mul_one]
  have h1 : 1 ≤ (Nat.sqrt F + 3) ^ (erank c) :=
    Nat.one_le_pow _ _ (by omega)
  calc codeSize c = codeSize c * 1 := by ring
    _ ≤ codeSize c * (Nat.sqrt F + 3) ^ (erank c) :=
        Nat.mul_le_mul_left _ h1

/-- Unconditional pair soundness for straight-line components. -/
theorem Phi_pair_sound_straight (F : Nat) (cf cg : OCode)
    (hfst : straightB cf = true) (hgst : straightB cg = true)
    (x y q : Nat)
    (h : OEvalnQ (fun _ => false) (F + 1) (.pair cf cg) x = some (y, q)) :
    q ≤ Phi (F + 1) (.pair cf cg) x := by
  apply Phi_pair_sound F cf cg x y q _ _ _ _ _ _ h
  · intro yf qf hf
    rw [← PhiRec_succ F cf x]
    exact straight_eval_le_PhiStep cf hfst (PhiRec F) F x yf qf hf
  · intro yf qf hf
    exact le_trans
      (le_trans (straight_eval_le_PhiStep cf hfst (PhiRec F) F x yf qf hf)
        (PhiStep_straight_le cf hfst (PhiRec F) F x))
      (codeSize_le_PhiPsi_of_straight (F + 1) cf x hfst)
  · intro yf qf hf
    exact le_trans
      (le_trans (straight_eval_le_PhiStep cf hfst (PhiRec F) F x yf qf hf)
        (PhiStep_straight_le cf hfst (PhiRec F) F x))
      (codeSize_le_Bnd cf (F + 1))
  · intro yg qg hg
    rw [← PhiRec_succ F cg x]
    exact straight_eval_le_PhiStep cg hgst (PhiRec F) F x yg qg hg
  · intro yg qg hg
    exact le_trans
      (le_trans (straight_eval_le_PhiStep cg hgst (PhiRec F) F x yg qg hg)
        (PhiStep_straight_le cg hgst (PhiRec F) F x))
      (codeSize_le_PhiPsi_of_straight (F + 1) cg x hgst)
  · intro yg qg hg
    exact le_trans
      (le_trans (straight_eval_le_PhiStep cg hgst (PhiRec F) F x yg qg hg)
        (PhiStep_straight_le cg hgst (PhiRec F) F x))
      (codeSize_le_Bnd cg (F + 1))

/-! ## Sanity instances: cf4 (replayed from sqbound) and depth-1 -/

/-- sqbound's straight fourth-power code (SquaredBoundShadow line 2617). -/
def cf4 : OCode :=
  .pair (.comp .left .right) (.comp .left (.comp .right .right))

theorem cf4_straight : straightB cf4 = true := rfl

theorem cf4_query_pair_sound (F : Nat) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) (F + 1) (.pair cf4 .query) x
      = some (y, q)) :
    q ≤ Phi (F + 1) (.pair cf4 .query) x :=
  Phi_pair_sound_straight F cf4 .query cf4_straight rfl x y q h

theorem PhiRec_cf4_query_pair (F : Nat) (x : Nat) :
    PhiRec (F + 1) (.pair cf4 .query) x = 1 := rfl

theorem PhiRec_depth1_pair (F : Nat) (x : Nat) :
    PhiRec (F + 1) (.pair .query .query) x = 2 := rfl

theorem depth1_pair_sound (F : Nat) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) (F + 1) (.pair .query .query) x
      = some (y, q)) :
    q ≤ Phi (F + 1) (.pair .query .query) x :=
  Phi_pair_sound_straight F .query .query rfl rfl x y q h

end PhiCasePair

#print axioms PhiCasePair.Phi_pair_sound
#print axioms PhiCasePair.Phi_pair_sound_tmCost
#print axioms PhiCasePair.Phi_pair_sound_straight
#print axioms PhiCasePair.PhiStep_pair_sound
