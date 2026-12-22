import SlotIIAtom

/-!
# PhiCaseComp: clock-free Phi, comp case (envelope sum-form)

Scope: ONLY the .comp cf cg case of empty-oracle soundness, clock-free
(F a free variable, no clock substitution), arbitrary subcodes cf cg.
Sister files read-only, not imported; defs below are replays with
attribution (line-level slices named at each segment).

Correction / shape note for integration: in banked
ClockFreePhiShadow, Phi is a MIN of three forms; its recursive
component PhiRec charges comp exactly at the actual cg output
(PhiStep_comp: cg term + cf term at out0Val cg x (F+1)), which is
the right trajectory shape, but no envelope-uniform cf term is
extracted there, and the min-form cannot be decomposed termwise for
the comp case. This file therefore defines the sum-form envelope
bound PhiCompEnv (below): cg term PsiEnv F cg x plus cf term
PsiEnv F cf (max x (vBoundU F cg x)), i.e. cf charged uniformly
over the vBoundU envelope of the actual cg output (loop_collapse_19
comp-envelope pattern, there Psi cf F (out0Val cg x F) <= U F cf
(max x (vBoundU F cg x))). The cf closed form at a huge actual
input is bounded via Fac: for prec heads the factor is
snd z + 1 <= sqrt z + 1, charged by sqrt env (loop_19
snd_out0Val_le_sqrt_env); for rfind' heads by sqrt F + 3;
uniformly Fac F c z <= sqrt (max F B) + 3 for z <= B
(Fac_le_sqrt_max_add_three, new here).

No claim beyond the comp case: no full Phi soundness re-proof, no
persistence, no P vs NP claim, no circuit lower bound, no
native_decide (kernel decide/
orm_num only, on closed instances).
-/

namespace PhiCaseComp

open SlotIIAtom


/-! ## Replay A (ClockFreePhiShadow lines 110-120): sq_le_pair lemmas -/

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

/-! ## Replay B (ClockFreePhiShadow lines 585-636, attribution: collapse sqbound_05 segment): pair lemmas, sqrt coordinates, succ guard. -/

theorem le_pair_right (a b : Nat) : b ≤ Nat.pair a b := by
  unfold Nat.pair
  split
  · nlinarith [Nat.zero_le a]
  · omega

/-! ## Replay (collapse, after sqbound_05): pair lemmas, vBoundU -/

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

/-! ## Replay C (ClockFreePhiShadow lines 637-850, attribution: SquaredBoundShadow sqbound_05 via collapse): vBoundU + empty-output bound. -/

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

/-! ## Replay D (ClockFreePhiShadow lines 854-856, attribution: collapse loop_10): EBSumOfC. -/

def EBSumOfC (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | B + 1 => EBSumOfC g B + g (B + 1)

/-! ## Replay E (ClockFreePhiShadow lines 1563-1575, attribution: collapse): out0Val + out0Val_spec. -/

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

/-! ## Replay F (BothCollapseShadow lines 6062-6067, loop_collapse_12): out0Val_eq_match. -/

theorem out0Val_eq_match (c : OCode) (x F : Nat) :
    out0Val c x F = match OEvalnQ (fun _ => false) F c x with
      | some (y, _) => y
      | none => x := by
  unfold out0Val
  rw [evalB_eq_OEvalnQ (fun _ => false) (F + codeSize c + 1) F c x (by omega)]

/-! ## Replay G (BothCollapseShadow lines 13749-13767, loop_collapse_19 D1): out0Val envelope + snd/fst sqrt envelope. -/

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

/-! ## Replay H (ClockFreePhiShadow lines 1671-1817, attribution: SquaredBoundShadow sqbound): rank, erank, fFac, psi_factor_le. -/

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

theorem sq_fst_le_pair (a b : Nat) : a * a ≤ Nat.pair a b := by
  rw [pair_eq]
  split_ifs with h
  · have hab : a ≤ b := by omega
    have hmono : a * a ≤ b * b := Nat.mul_le_mul hab hab
    omega
  · omega

theorem snd_unpair_le_sqrt (x : Nat) : x.unpair.2 ≤ Nat.sqrt x := by
  rw [Nat.le_sqrt]
  have h := sq_snd_le_pair x.unpair.1 x.unpair.2
  rw [Nat.pair_unpair] at h
  exact h

theorem fst_unpair_le_sqrt (x : Nat) : x.unpair.1 ≤ Nat.sqrt x := by
  rw [Nat.le_sqrt]
  have h := sq_fst_le_pair x.unpair.1 x.unpair.2
  rw [Nat.pair_unpair] at h
  exact h
theorem eval_succ_guard {O : Nat → Bool} {F : Nat} {c : OCode}
    {z : Nat} {r : Nat × Nat} (h : OEvalnQ O (F + 1) c z = some r) :
    z ≤ F := by
  cases c <;> simp only [OEvalnQ] at h <;>
    (by_cases hz : z ≤ F
     · exact hz
     · simp [hz] at h)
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
  cases d <;> simp [erank, rank] <;> omega

theorem fFac_le_sqrt_add_three (F : Nat) (c : OCode) (z : Nat)
    (hz : z ≤ F) : fFac F c z ≤ Nat.sqrt F + 3 := by
  have h1 : z.unpair.2 ≤ Nat.sqrt F :=
    le_trans (snd_unpair_le_sqrt z) (Nat.sqrt_le_sqrt hz)
  cases c <;> simp [fFac] <;> omega
theorem psi_factor_le (F E : Nat) (d : OCode) (z : Nat) (hz : z ≤ F)
    (hE : rank d ≤ E) :
    codeSize d * (Nat.sqrt F + 3) ^ (erank d) * fFac F d z
      ≤ codeSize d * (Nat.sqrt F + 3) ^ E := by
  have hf : fFac F d z ≤ Nat.sqrt F + 3 :=
    fFac_le_sqrt_add_three F d z hz
  cases d with
  | prec f g =>
    have hE' : erank (.prec f g) + 1 ≤ E := by
      simp [erank, rank] at hE ⊢
      exact hE
    calc codeSize (.prec f g) * (Nat.sqrt F + 3) ^ (erank (.prec f g))
          * fFac F (.prec f g) z
        ≤ codeSize (.prec f g) * (Nat.sqrt F + 3) ^ (erank (.prec f g))
          * (Nat.sqrt F + 3) :=
        Nat.mul_le_mul_left _ hf
      _ = codeSize (.prec f g)
          * (Nat.sqrt F + 3) ^ (erank (.prec f g) + 1) := by
          rw [pow_succ]; ring
      _ ≤ codeSize (.prec f g) * (Nat.sqrt F + 3) ^ E :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) hE')
  | rfind' f =>
    have hE' : erank (.rfind' f) + 1 ≤ E := by
      simp [erank, rank] at hE ⊢
      exact hE
    calc codeSize (.rfind' f) * (Nat.sqrt F + 3) ^ (erank (.rfind' f))
          * fFac F (.rfind' f) z
        ≤ codeSize (.rfind' f) * (Nat.sqrt F + 3) ^ (erank (.rfind' f))
          * (Nat.sqrt F + 3) :=
        Nat.mul_le_mul_left _ hf
      _ = codeSize (.rfind' f)
          * (Nat.sqrt F + 3) ^ (erank (.rfind' f) + 1) := by
          rw [pow_succ]; ring
      _ ≤ codeSize (.rfind' f) * (Nat.sqrt F + 3) ^ E :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) hE')
  | zero =>
    simpa [codeSize, erank, fFac] using
      Nat.one_le_pow E (Nat.sqrt F + 3) (by omega)
  | succ =>
    simpa [codeSize, erank, fFac] using
      Nat.one_le_pow E (Nat.sqrt F + 3) (by omega)
  | left =>
    simpa [codeSize, erank, fFac] using
      Nat.one_le_pow E (Nat.sqrt F + 3) (by omega)
  | right =>
    simpa [codeSize, erank, fFac] using
      Nat.one_le_pow E (Nat.sqrt F + 3) (by omega)
  | query =>
    simpa [codeSize, erank, fFac] using
      Nat.one_le_pow E (Nat.sqrt F + 3) (by omega)
  | pair f g =>
    have hf1 : fFac F (.pair f g) z = 1 := by simp [fFac]
    have he : erank (.pair f g) ≤ E := by
      simp [erank, rank] at hE ⊢
      exact hE
    calc codeSize (.pair f g) * (Nat.sqrt F + 3) ^ (erank (.pair f g))
          * fFac F (.pair f g) z
        = codeSize (.pair f g) * (Nat.sqrt F + 3) ^ (erank (.pair f g)) := by
          rw [hf1]; ring
      _ ≤ codeSize (.pair f g) * (Nat.sqrt F + 3) ^ E :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) he)
  | comp f g =>
    have hf1 : fFac F (.comp f g) z = 1 := by simp [fFac]
    have he : erank (.comp f g) ≤ E := by
      simp [erank, rank] at hE ⊢
      exact hE
    calc codeSize (.comp f g) * (Nat.sqrt F + 3) ^ (erank (.comp f g))
          * fFac F (.comp f g) z
        = codeSize (.comp f g) * (Nat.sqrt F + 3) ^ (erank (.comp f g)) := by
          rw [hf1]; ring
      _ ≤ codeSize (.comp f g) * (Nat.sqrt F + 3) ^ E :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) he)

/-! ## Replay I (ClockFreePhiShadow lines 1818-2112, attribution: SquaredBoundShadow sqbound): psi_bound (any oracle). -/

set_option maxHeartbeats 800000 in

theorem psi_bound (O : Nat → Bool) :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ O F c x = some (y, q) →
      q ≤ codeSize c * (Nat.sqrt F + 3) ^ (erank c) * fFac F c x := by
  intro F
  induction F with
  | zero =>
    intro c x y q h
    simp [OEvalnQ] at h
  | succ F ihF =>
    have hBmono : Nat.sqrt F + 3 ≤ Nat.sqrt (F + 1) + 3 :=
      Nat.add_le_add_right (Nat.sqrt_le_sqrt (by omega)) 3
    intro c
    induction c with
    | zero =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [codeSize, erank, fFac]
    | succ =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [codeSize, erank, fFac]
    | left =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize, erank, fFac]
    | right =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize, erank, fFac]
    | query =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize, erank, fFac]
    | pair cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ O (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ O (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihf x yf qf hf
            have h2 := ihg x yg qg hg
            have h1' := le_trans h1
              (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cf x (by omega)
                (Nat.le_max_left _ _))
            have h2' := le_trans h2
              (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cg x (by omega)
                (Nat.le_max_right _ _))
            show qf + qg ≤ codeSize (.pair cf cg)
              * (Nat.sqrt (F + 1) + 3) ^ (erank (.pair cf cg))
              * fFac (F + 1) (.pair cf cg) x
            simp only [codeSize, erank, fFac, Nat.mul_one]
            calc qf + qg
                ≤ codeSize cf * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg))
                  + codeSize cg
                    * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) :=
                Nat.add_le_add h1' h2'
              _ = (codeSize cf + codeSize cg)
                  * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) := by ring
              _ ≤ (1 + codeSize cf + codeSize cg)
                  * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) :=
                Nat.mul_le_mul_right _ (by omega)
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
            have hyg : yg ≤ F := eval_succ_guard hf
            have h1 := ihg x yg qg hg
            have h2 := ihf yg yf qf hf
            have h1' := le_trans h1
              (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cg x (by omega)
                (Nat.le_max_right _ _))
            have h2' := le_trans h2
              (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cf yg (by omega)
                (Nat.le_max_left _ _))
            show qg + qf ≤ codeSize (.comp cf cg)
              * (Nat.sqrt (F + 1) + 3) ^ (erank (.comp cf cg))
              * fFac (F + 1) (.comp cf cg) x
            simp only [codeSize, erank, fFac, Nat.mul_one]
            calc qg + qf
                ≤ codeSize cg * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg))
                  + codeSize cf
                    * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) :=
                Nat.add_le_add h1' h2'
              _ = (codeSize cf + codeSize cg)
                  * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) := by ring
              _ ≤ (1 + codeSize cf + codeSize cg)
                  * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) :=
                Nat.mul_le_mul_right _ (by omega)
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
            have ha : a ≤ F := eval_succ_guard hf
            have h1 := ihf a yf qf hf
            have h1' := le_trans h1
              (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cf a (by omega)
                (Nat.le_max_left _ _))
            show qf ≤ codeSize (.prec cf cg)
              * (Nat.sqrt (F + 1) + 3) ^ (erank (.prec cf cg))
              * fFac (F + 1) (.prec cf cg) (Nat.pair a 0)
            simp only [codeSize, erank, fFac, Nat.unpair_pair]
            calc qf ≤ codeSize cf
                  * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg)) := h1'
              _ ≤ (1 + codeSize cf + codeSize cg)
                  * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg))
                  * (0 + 1) := by
                  have hP : 0 ≤ (Nat.sqrt (F + 1) + 3)
                      ^ (max (rank cf) (rank cg)) := Nat.zero_le _
                  nlinarith [hP, Nat.zero_le (codeSize cf),
                    Nat.zero_le (codeSize cg)]
        | succ m =>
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
                have ha : a ≤ F := eval_succ_guard hf
                have hz : Nat.pair a (Nat.pair m i) ≤ F :=
                  eval_succ_guard hg
                have hqb := ihf a yf qb hf
                have hqz := ihg _ z qz hg
                have hqi := ihF (.prec cf cg) (Nat.pair a m) i qi hrec
                have hqb' := le_trans hqb
                  (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cf a (by omega)
                    (Nat.le_max_left _ _))
                have hqz' := le_trans hqz
                  (psi_factor_le (F + 1) (max (rank cf) (rank cg)) cg
                    (Nat.pair a (Nat.pair m i)) (by omega) (Nat.le_max_right _ _))
                have hqi' : qi ≤ (1 + codeSize cf + codeSize cg)
                    * (Nat.sqrt (F + 1) + 3) ^ (max (rank cf) (rank cg))
                    * (m + 1) := by
                  have h1 : (Nat.sqrt F + 3) ^ (erank (.prec cf cg))
                      ≤ (Nat.sqrt (F + 1) + 3)
                        ^ (max (rank cf) (rank cg)) := by
                    simp only [erank]
                    exact Nat.pow_le_pow_left hBmono _
                  have h2 : fFac F (.prec cf cg) (Nat.pair a m) = m + 1 := by
                    simp [fFac, Nat.unpair_pair]
                  calc qi ≤ codeSize (.prec cf cg)
                        * (Nat.sqrt F + 3) ^ (erank (.prec cf cg))
                        * fFac F (.prec cf cg) (Nat.pair a m) := hqi
                    _ = (1 + codeSize cf + codeSize cg)
                        * (Nat.sqrt F + 3) ^ (erank (.prec cf cg)) * (m + 1) := by
                        rw [h2]; simp [codeSize]
                    _ ≤ (1 + codeSize cf + codeSize cg)
                        * (Nat.sqrt (F + 1) + 3)
                          ^ (max (rank cf) (rank cg)) * (m + 1) := by
                        apply Nat.mul_le_mul_right
                        exact Nat.mul_le_mul_left _ h1
                show qb + qi + qz ≤ codeSize (.prec cf cg)
                  * (Nat.sqrt (F + 1) + 3) ^ (erank (.prec cf cg))
                  * fFac (F + 1) (.prec cf cg) (Nat.pair a (m + 1))
                simp only [codeSize, erank, fFac, Nat.unpair_pair]
                nlinarith [hqb', hqz', hqi',
                  Nat.zero_le ((Nat.sqrt (F + 1) + 3)
                    ^ (max (rank cf) (rank cg)))]
      · simp [OEvalnQ, hx] at h
    | rfind' cf ihf =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · have hmle : m ≤ Nat.sqrt F := by
          rw [Nat.le_sqrt]
          have hsq := sq_snd_le_pair a m
          omega
        cases hf : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          have hqx := ihf _ yv qx hf
          have hqx' := le_trans hqx
            (psi_factor_le (F + 1) (rank cf) cf (Nat.pair a m) (by omega) le_rfl)
          by_cases hy : yv = 0
          · simp [OEvalnQ, hx, hf, hy] at h
            obtain ⟨rfl, rfl⟩ := h
            show qx ≤ codeSize (.rfind' cf)
              * (Nat.sqrt (F + 1) + 3) ^ (erank (.rfind' cf))
              * fFac (F + 1) (.rfind' cf) (Nat.pair a m)
            simp only [codeSize, erank, fFac, Nat.unpair_pair]
            have hm2 : m < Nat.sqrt (F + 1) + 3 := by
              have hle := Nat.sqrt_le_sqrt (show F ≤ F + 1 by omega)
              omega
            calc qx ≤ codeSize cf
                  * (Nat.sqrt (F + 1) + 3) ^ (rank cf) := hqx'
              _ ≤ (1 + codeSize cf)
                  * (Nat.sqrt (F + 1) + 3) ^ (rank cf) :=
                Nat.mul_le_mul_right _ (by omega)
              _ ≤ (1 + codeSize cf)
                  * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                  * ((Nat.sqrt (F + 1) + 3) - m) :=
                Nat.le_mul_of_pos_right _ (by omega)
          · cases hrec : OEvalnQ O F (.rfind' cf)
                (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
            | some pr =>
              obtain ⟨res, qr⟩ := pr
              simp [OEvalnQ, hx, hf, hy, hrec] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqr := ihF (.rfind' cf) _ res qr hrec
              have hqr' : qr ≤ (1 + codeSize cf)
                  * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                  * ((Nat.sqrt (F + 1) + 3) - (m + 1)) := by
                have h1 : (Nat.sqrt F + 3) ^ (erank (.rfind' cf))
                    ≤ (Nat.sqrt (F + 1) + 3) ^ (rank cf) := by
                  simp only [erank]
                  exact Nat.pow_le_pow_left hBmono _
                have h2 : fFac F (.rfind' cf) (Nat.pair a (m + 1))
                    ≤ (Nat.sqrt (F + 1) + 3) - (m + 1) := by
                  simp only [fFac, Nat.unpair_pair]
                  exact Nat.sub_le_sub_right hBmono _
                calc qr ≤ codeSize (.rfind' cf)
                      * (Nat.sqrt F + 3) ^ (erank (.rfind' cf))
                      * fFac F (.rfind' cf) (Nat.pair a (m + 1)) := hqr
                  _ = (1 + codeSize cf)
                      * (Nat.sqrt F + 3) ^ (erank (.rfind' cf))
                      * fFac F (.rfind' cf) (Nat.pair a (m + 1)) := by
                      simp [codeSize]
                  _ ≤ (1 + codeSize cf)
                      * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                      * ((Nat.sqrt (F + 1) + 3) - (m + 1)) := by
                      apply Nat.mul_le_mul _ h2
                      exact Nat.mul_le_mul_left _ h1
              show qx + qr ≤ codeSize (.rfind' cf)
                * (Nat.sqrt (F + 1) + 3) ^ (erank (.rfind' cf))
                * fFac (F + 1) (.rfind' cf) (Nat.pair a m)
              simp only [codeSize, erank, fFac, Nat.unpair_pair]
              have hm2 : m < Nat.sqrt (F + 1) + 3 := by
                have hle := Nat.sqrt_le_sqrt (show F ≤ F + 1 by omega)
                omega
              calc qx + qr ≤ codeSize cf
                    * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                    + (1 + codeSize cf)
                      * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                      * ((Nat.sqrt (F + 1) + 3) - (m + 1)) :=
                  Nat.add_le_add hqx' hqr'
                _ ≤ (1 + codeSize cf)
                    * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                    + (1 + codeSize cf)
                      * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                      * ((Nat.sqrt (F + 1) + 3) - (m + 1)) :=
                  Nat.add_le_add_right
                    (Nat.mul_le_mul_right _ (by omega)) _
                _ = (1 + codeSize cf)
                    * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                    * (((Nat.sqrt (F + 1) + 3) - (m + 1)) + 1) := by ring
                _ = (1 + codeSize cf)
                    * (Nat.sqrt (F + 1) + 3) ^ (rank cf)
                    * ((Nat.sqrt (F + 1) + 3) - m) := by
                    congr 1
                    omega
      · simp [OEvalnQ, hx] at h

/-! ## Replay J (ClockFreePhiShadow lines 1578-1587, attribution: collapse): straightB. -/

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

/-! ## Replay K (ClockFreePhiShadow lines 3924-3926, attribution: collapse): precChain. -/

def precChain : Nat → OCode
  | 0 => .query
  | d + 1 => .prec (precChain d) .query

/-! ## Replay L (BothCollapseShadow lines 4632-4635, attribution: loop_15): stopIdx. -/

def stopIdx (cf : OCode) (x F : Nat) : Nat :=
  match OEvalnQ (fun _ => false) F (.rfind' cf) x with
  | some (y, _) => y - x.unpair.2
  | none => 0

/-! ## Replay M (BothCollapseShadow lines 7338-7351, loop_14; PsiU2 renamed from the source Unicode name): PsiU2 closed cap. -/

def PsiU2 : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, _ => 0
  | .left, _ => 0
  | .right, _ => 0
  | .query, _ => 1
  | .pair cf cg, F => PsiU2 cf F + PsiU2 cg F
  | .comp cf cg, F => PsiU2 cg F + PsiU2 cf F
  | .prec cf cg, F => (F + Nat.sqrt F + 2) * (Nat.sqrt F + 2)
      * (PsiU2 cf F + PsiU2 cg F)
  | .rfind' cf, F => (Nat.sqrt F + 1) * PsiU2 cf F

theorem PsiU2_pair_eq (cf cg : OCode) (F : Nat) :
    PsiU2 (.pair cf cg) F = PsiU2 cf F + PsiU2 cg F := rfl

/-! ## Replay N (BothCollapseShadow lines 8377-8395, loop_14): EBT2Step/EBT2 (needed only so EBT3Step below is the verbatim loop_15 def). -/

def EBT2Step (prev : OCode → Nat → Nat) (F : Nat) : OCode → Nat → Nat
  | .zero, _ => 0
  | .succ, _ => 0
  | .left, _ => 0
  | .right, _ => 0
  | .query, _ => 1
  | .pair cf cg, x => EBT2Step prev F cf x + EBT2Step prev F cg x
  | .comp cf cg, x => EBT2Step prev F cg x + PsiU2 cf (F + 1)
  | .prec cf cg, x => (x.unpair.2 + 1) * EBT2Step prev F cf x.unpair.1
      + x.unpair.2 * PsiU2 cg (F + 1)
      + (if x.unpair.2 = 0 then 0
        else prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)))
  | .rfind' cf, x => EBSumOfC
      (fun k => EBT2Step prev F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
      (stopIdx cf x (F + 1))

def EBT2 : Nat → OCode → Nat → Nat
  | 0 => fun _ _ => 0
  | F + 1 => EBT2Step (EBT2 F) F

/-! ## Replay O (BothCollapseShadow lines 10124-10177, loop_15): EBT3Step/EBT3 + step eq lemmas (kernel-test reference bound only). -/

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

/-! ## Replay P (BothCollapseShadow lines 12055-12058, attribution: loop_16): unpair_of_pair. -/

theorem unpair_of_pair (a b v : Nat) (h : Nat.pair a b = v) :
    v.unpair.1 = a ∧ v.unpair.2 = b := by
  rw [← h, Nat.unpair_pair]
  exact ⟨rfl, rfl⟩

/-! ## Replay Q (BothCollapseShadow lines 2925-2942 + 5692-5699 + 2967-3006, attribution: loop_07 sqCode, loop_11 sqCode size): sqCode tower + eval. -/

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

theorem codeSize_sqCode_eq : ∀ k, codeSize (sqCode k) = 4 * k + 1 := by
  intro k
  induction k with
  | zero => simp [sqCode, codeSize]
  | succ k ih =>
    show codeSize (.comp (.pair .succ .succ) (sqCode k)) = 4 * (k + 1) + 1
    simp only [codeSize, ih]
    omega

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

/-! ## New: envelope-uniform Psi bound (clock-free, F free)

`PsiEnv F c B` charges code `c` at fuel `F` uniformly over all inputs
`z ≤ B`: the banked `psi_bound` closed form with the input factor
`fFac F c z` replaced by its uniform bound `sqrt (max F B) + 3`.
For prec heads this is exactly the loop_19 snd-envelope charge
(`snd z + 1 ≤ sqrt B + 1`); for rfind' heads it is `sqrt F + 3`. -/

def PsiEnv (F : Nat) (c : OCode) (B : Nat) : Nat :=
  codeSize c * (Nat.sqrt F + 3) ^ (erank c) * (Nat.sqrt (max F B) + 3)

theorem fFac_le_sqrt_max_add_three (F : Nat) (c : OCode) (B z : Nat)
    (hzB : z ≤ B) : fFac F c z ≤ Nat.sqrt (max F B) + 3 := by
  have hsnd : z.unpair.2 ≤ Nat.sqrt (max F B) :=
    le_trans (snd_unpair_le_sqrt z)
      (Nat.sqrt_le_sqrt (le_trans hzB (Nat.le_max_right F B)))
  have hsF : Nat.sqrt F ≤ Nat.sqrt (max F B) :=
    Nat.sqrt_le_sqrt (Nat.le_max_left F B)
  cases c <;> simp only [fFac] <;> omega

theorem PsiEnv_mono_B (F : Nat) (c : OCode) {B B' : Nat} (hBB : B ≤ B') :
    PsiEnv F c B ≤ PsiEnv F c B' := by
  unfold PsiEnv
  exact Nat.mul_le_mul_left _
    (Nat.add_le_add_right
      (Nat.sqrt_le_sqrt (max_le_max le_rfl hBB)) 3)

theorem psi_bound_env (F : Nat) (c : OCode) (B z y q : Nat)
    (hzB : z ≤ B)
    (h : OEvalnQ (fun _ => false) F c z = some (y, q)) :
    q ≤ PsiEnv F c B :=
  le_trans (psi_bound (fun _ => false) F c z y q h)
    (Nat.mul_le_mul_left _
      (fFac_le_sqrt_max_add_three F c B z hzB))

/-- The clock-free comp-case bound (sum-form with envelope):
cg term at the actual input `x`, cf term uniform over the envelope
`max x (vBoundU F cg x)` of the actual cg output. `F` is free. -/
def PhiCompEnv (F : Nat) (cf cg : OCode) (x : Nat) : Nat :=
  PsiEnv F cg x + PsiEnv F cf (max x (vBoundU F cg x))

theorem PhiCompEnv_eq (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiCompEnv F cf cg x
      = PsiEnv F cg x + PsiEnv F cf (max x (vBoundU F cg x)) := rfl

/-- Loop_19 comp-envelope pattern at the PsiEnv level: the cf term
at the ACTUAL cg output `out0Val cg x F` is dominated by the cf
term uniform over the envelope `max x (vBoundU F cg x)`. -/
theorem psiEnv_cf_at_out0Val_le_env (F : Nat) (cf cg : OCode) (x : Nat) :
    PsiEnv F cf (out0Val cg x F)
      ≤ PsiEnv F cf (max x (vBoundU F cg x)) :=
  PsiEnv_mono_B F cf (out0Val_le_max_vBoundU cg x F)

/-- Tower guard factor: snd of the actual cg output is at most
`sqrt (max x (vBoundU F cg x))` (replay G restated for comp use). -/
theorem snd_out0Val_cg_le_sqrt_env (F : Nat) (cg : OCode) (x : Nat) :
    (out0Val cg x F).unpair.2
      ≤ Nat.sqrt (max x (vBoundU F cg x)) :=
  snd_out0Val_le_sqrt_env cg x F

/-! ## New: main comp-case soundness (arbitrary cf cg, clock-free) -/

theorem queries_comp_le_PhiCompEnv :
    ∀ (F : Nat) (cf cg : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) F (.comp cf cg) x = some (y, q) →
      q ≤ PhiCompEnv F cf cg x := by
  intro F cf cg x y q h
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F =>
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
          have hqg : qg ≤ PsiEnv (F + 1) cg x :=
            psi_bound_env (F + 1) cg x x yg qg le_rfl hg
          have hyg : yg ≤ max x (vBoundU (F + 1) cg x) :=
            le_trans (eval_empty_output_le_vBoundU (F + 1) cg x yg qg hg)
              (Nat.le_max_right _ _)
          have hqf : qf ≤ PsiEnv (F + 1) cf (max x (vBoundU (F + 1) cg x)) :=
            psi_bound_env (F + 1) cf _ yg yf qf hyg hf
          exact Nat.add_le_add hqg hqf
    · simp [OEvalnQ, hx] at h

theorem tmCost_comp_le_PhiCompEnv (F : Nat) (cf cg : OCode) (x : Nat) :
    (tmCost (fun _ => false) F (.comp cf cg) x).2
      ≤ PhiCompEnv F cf cg x := by
  cases he : OEvalnQ (fun _ => false) F (.comp cf cg) x with
  | none => simp [tmCost, he]
  | some p =>
    obtain ⟨y, q⟩ := p
    have h1 := queries_comp_le_PhiCompEnv F cf cg x y q he
    simp [tmCost, he]
    exact h1

/-! ## New: straight-line codes cost at most their size (any input)

Pattern of collapse loop_11 `EBexact2Step_straight_le`, proved here
directly for `OEvalnQ` queries. Used for the sqCode tower test: cf
queries at a tower output are ≤ `codeSize cf` with NO input factor. -/

theorem straight_queries_le_size : ∀ (F : Nat) (c : OCode),
    straightB c = true → ∀ (x y q : Nat),
      OEvalnQ (fun _ => false) F c x = some (y, q) → q ≤ codeSize c := by
  intro F
  induction F with
  | zero =>
    intro c _ x y q h
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro _ x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [codeSize]
    | succ =>
      intro _ x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [codeSize]
    | left =>
      intro _ x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize]
    | right =>
      intro _ x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize]
    | query =>
      intro _ x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize]
    | pair cf cg ihf ihg =>
      intro hst x y q h
      simp only [straightB, Bool.and_eq_true] at hst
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
            have h1 := ihf hst.1 x yf qf hf
            have h2 := ihg hst.2 x yg qg hg
            simp only [codeSize]
            omega
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro hst x y q h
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
            have h1 := ihg hst.2 x yg qg hg
            have h2 := ihf hst.1 yg yf qf hf
            simp only [codeSize]
            omega
      · simp [OEvalnQ, hx] at h
    | prec cf cg _ _ =>
      intro hst
      simp [straightB] at hst
    | rfind' cf _ =>
      intro hst
      simp [straightB] at hst

theorem straightB_sqCode : ∀ k, straightB (sqCode k) = true := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show straightB (.comp (.pair .succ .succ) (sqCode k)) = true
    simp [straightB, ih]

/-- sqCode tower into a straight head: queries ≤ head size + tower
size, at ANY input/fuel (no factor from the tower output). -/
theorem sq_tower_straight_comp_le : ∀ (k F : Nat) (cf : OCode) (x y q : Nat),
    straightB cf = true →
    OEvalnQ (fun _ => false) F (.comp cf (sqCode k)) x = some (y, q) →
    q ≤ codeSize cf + codeSize (sqCode k) := by
  intro k F cf x y q hst h
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F =>
    by_cases hx : x ≤ F
    · cases hg : OEvalnQ (fun _ => false) (F + 1) (sqCode k) x with
      | none => simp [OEvalnQ, hx, hg] at h
      | some pg =>
        obtain ⟨yg, qg⟩ := pg
        cases hf : OEvalnQ (fun _ => false) (F + 1) cf yg with
        | none => simp [OEvalnQ, hx, hg, hf] at h
        | some pf =>
          obtain ⟨yf, qf⟩ := pf
          simp [OEvalnQ, hx, hg, hf] at h
          obtain ⟨rfl, rfl⟩ := h
          have h1 : qg ≤ codeSize (sqCode k) :=
            straight_queries_le_size (F + 1) (sqCode k)
              (straightB_sqCode k) x yg qg hg
          have h2 : qf ≤ codeSize cf :=
            straight_queries_le_size (F + 1) cf hst yg yf qf hf
          omega
    · simp [OEvalnQ, hx] at h

/-- Kernel numeric instance of the tower test: sqCode 2 at fuel 100
outputs 99 with 0 queries (replay sqCode_eval; sqVal 2 = 99 kernel). -/
theorem sqCode2_eval100_kernel :
    OEvalnQ (fun _ => false) 100 (sqCode 2) 0 = some (99, 0) := by
  have h := sqCode_eval 2 100 (by decide)
  norm_num [sqVal] at h ⊢
  exact h

/-! ## Kernel test: loop_collapse_18 comp-clamp instance

`comp (precChain 1) (pair succ succ)` at `F=4, x=3`: EBT3 charges
24 (actual-output prec effort at snd 24 = 4; replay of the
loop_collapse_18 kernel proof), while the clamped PsiU3m2 charged
9. The envelope sum-form here charges the pair-ss cg term (15) plus
the precChain-1 cf term uniform over the envelope 24 (21), total
36 ≥ 24 (kernel `decide` on the closed terms; both sides computed).
This is a bound-form comparison: at `F=4` the comp evaluation
itself fails the cf guard (24 ≰ 3), so the actual query count is 0
(loop_collapse_19 D5 shape). -/

theorem out0Val_pairss_three_four_kernel :
    out0Val (.pair .succ .succ) 3 4 = 24 := by
  have hpair44 : Nat.pair 4 4 = 24 := by rw [pair_eq_local]; norm_num
  have h : OEvalnQ (fun _ => false) 4 (.pair .succ .succ) 3 = some (24, 0) := by
    have hx : (3 : Nat) ≤ 3 := Nat.le_refl 3
    simp [OEvalnQ, hx, hpair44]
  exact (out0Val_spec (.pair .succ .succ) 3 4 24 0 h).symm

theorem EBT3_comp_chain1_pairss_four_three_kernel :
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
  rw [EBT3_succ, EBT3Step_comp, out0Val_pairss_three_four_kernel, EBT3Step_pair,
    (EBT3Step_leaf (EBT3 3) 3 3).2.1]
  simp only [Nat.zero_add]
  show EBT3Step (EBT3 3) 3 (.prec .query .query) 24 = 24
  rw [EBT3Step_prec, hun124, hun224, if_neg (by norm_num : ¬ ((4 : Nat) = 0))]
  simp only [hq3]
  show (4 + 1) * (1 : Nat) + (1 + 1 + 1 + 1) + EBT3 3 (precChain 1) 23 = 24
  norm_num [h23]

theorem PhiCompEnv_chain1_pairss_four_three_kernel :
    PhiCompEnv 4 (precChain 1) (.pair .succ .succ) 3 = 36 := by
  have henv : max 3 (vBoundU 4 (.pair .succ .succ) 3) = 24 := by decide
  have hs43 : Nat.sqrt (max 4 3) = 2 := by norm_num
  have hs424 : Nat.sqrt (max 4 24) = 4 := by norm_num
  simp only [PhiCompEnv, PsiEnv, henv, hs43, hs424]
  simp [precChain, codeSize, erank, rank]

theorem PhiCompEnv_ge_EBT3_chain1_pairss_kernel :
    EBT3 4 (.comp (precChain 1) (.pair .succ .succ)) 3
      ≤ PhiCompEnv 4 (precChain 1) (.pair .succ .succ) 3 := by
  rw [EBT3_comp_chain1_pairss_four_three_kernel,
    PhiCompEnv_chain1_pairss_four_three_kernel]
  norm_num

theorem env_pairss_three_four_kernel :
    max 3 (vBoundU 4 (.pair .succ .succ) 3) = 24 := by
  decide

theorem snd_out0Val_pairss_three_four_kernel :
    (out0Val (.pair .succ .succ) 3 4).unpair.2 = 4 := by
  rw [out0Val_pairss_three_four_kernel]
  have hpair44 : Nat.pair 4 4 = 24 := by rw [pair_eq_local]; norm_num
  exact (unpair_of_pair 4 4 24 hpair44).2

#print axioms queries_comp_le_PhiCompEnv
#print axioms tmCost_comp_le_PhiCompEnv
#print axioms psi_bound_env
#print axioms straight_queries_le_size
#print axioms sq_tower_straight_comp_le
#print axioms PhiCompEnv_ge_EBT3_chain1_pairss_kernel

end PhiCaseComp
