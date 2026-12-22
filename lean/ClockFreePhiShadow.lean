import SlotIIAtom

/-!
# Clock-free Phi shadow: one empty-oracle invariant, both clocks by substitution

Evaluator (uniform throughout): `OEvalnQ (fun _ => false) F c x`
(empty oracle), with `tmCost` form for the failure case (`q = 0`).
`evalB`/`codeSize` are SlotIIAtom's own (`SlotIIAtom.evalB`,
`SlotIIAtom.codeSize`, identical in form to the sister shadow copies);
`evalB` is used only inside `out0Val` via `evalB_eq_OEvalnQ`.

The clock-free invariant `Phi F c x` is the minimum of three proved
empty-oracle bounds, defined from `(codeSize c, x, F)` and the depth
measures `rank`/`erank` (sqbound), `rankR`/`rankP` (collapse), and
`hitDepth`/`sdSpine`:

* `PhiRec F c x`: the recursive trajectory bound. `PhiStep prev F` is
  by constructor: leaves `0` except `query = 1`; `pair` sums; `comp`
  at the actual inner output `out0Val cg x (F+1)` (the clamped
  comp term of the collapse room's PsiU3/EBT3 line); `prec` is
  snd-gated (at `snd x = 0` only the `cf` term, matching prec-at-0
  semantics; else `(snd+1)` cf-copies, the exact-sequence cg sum at
  `out0Val (.prec cf cg) (pair (fst x) j) F`, and the prev-fuel prec
  term at `snd-1`); `rfind'` is the EBexact stopIdx sum
  `sum_{k <= stopIdx cf x (F+1)} PhiAuxStep (PhiAux F) F cf (pair (fst x) (snd x + k))`.
  `PhiRec (F+1) = PhiStep (PhiRec F) F`.
* `PhiPsi F c x = codeSize c * (sqrt F + 3)^(erank c) * fFac F c x`
  (sqbound `psi_bound`).
* `PhiBnd F c = Bnd c F = codeSize c * (sqrt F + 1)^(rankR c)
  * (sqrt (sqrt F) + 2)^(rankP c)` (collapse two-rank bound).

Attribution / replay (sister files read-only, not imported):
`rankR`/`rankP`/`Bnd` + `query_bound_aux`/`query_bound_prod`,
`prec_iter_le`, `vBoundU` + `eval_empty_output_le_vBoundU`,
`out0Val`, `spine_depth_guard` chain, `EBSumOfC`, `OEvalnQ_succ_persist`,
`stopIdx` (+ mono, `stopIdx_le_sqrt_rfind`), the EBexact step/fuel
bound (`PhiAuxStep`/`PhiAux`, ex-`EBexactStep`/`EBexact`) and its
soundness, `rfindNest` facts: from `BothCollapseShadow.lean`
(collapse room). `rank`, `erank`, `fFac`, `psi_factor_le`,
`psi_bound`, `hitDepth`: from `SquaredBoundShadow.lean` (sqbound
room), with sqbound's `codeSize` replaced by SlotIIAtom's identical
`codeSize`. `PhiStep`/`PhiRec` soundness is the collapse room's
EBexact2 auxiliary adapted to the snd-gated prec clause and
0/1 leaves (EBT3 prec gating, loop_collapse_15). Minimal closures
(Family lower bounds `LB`, substitutions) are new here.

No filler existence is claimed, no P vs NP claim, no circuit lower
bound. No native chunks: every proof below is kernel.
-/

namespace ClockFreePhiShadow

open SlotIIAtom

/-! ## Replay (collapse): two-rank bound Bnd -/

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


end ClockFreePhiShadow
