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

/-! ## Replay (collapse): EBSumOfC -/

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

/-! ## Replay (collapse): OEvalnQ persistence, stopIdx -/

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
theorem rfind_out_le_sqrt (O : Nat → Bool) (F : Nat) (cf : OCode)
    (a m y q : Nat)
    (h : OEvalnQ O F (.rfind' cf) (Nat.pair a m) = some (y, q)) :
    y ≤ Nat.sqrt F :=
  ((query_bound_aux O F).2.2 cf a m y q h).2.1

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
/-! ## Replay (collapse loop_10): PhiAuxStep/PhiAux (ex EBexactStep/EBexact) -/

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

theorem PhiAux_succ (F : Nat) (c : OCode) (x : Nat) :
    PhiAux (F + 1) c x = PhiAuxStep (PhiAux F) F c x := rfl

theorem PhiAuxStep_pair (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiAuxStep prev F (.pair cf cg) x
      = PhiAuxStep prev F cf x + PhiAuxStep prev F cg x := rfl

theorem PhiAuxStep_comp (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiAuxStep prev F (.comp cf cg) x = PhiAuxStep prev F cg x
      + min (EBSumOfC (PhiAuxStep prev F cf) (vBoundU (F + 1) cg x))
            (Bnd cf (F + 1)) := rfl

theorem PhiAuxStep_prec (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiAuxStep prev F (.prec cf cg) x
      = (x.unpair.2 + 1) * PhiAuxStep prev F cf x.unpair.1
        + EBSumOfC (fun j => EBSumOfC
            (fun i => PhiAuxStep prev F cg (Nat.pair x.unpair.1 (Nat.pair j i)))
            (Nat.sqrt F)) x.unpair.2
        + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)) := rfl

theorem PhiAuxStep_rfind (prev : OCode → Nat → Nat) (F : Nat) (cf : OCode) (x : Nat) :
    PhiAuxStep prev F (.rfind' cf) x
      = EBSumOfC (fun k => PhiAuxStep prev F cf
          (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x (F + 1)) := rfl

theorem PhiAuxStep_leaf (prev : OCode → Nat → Nat) (F : Nat) (x : Nat) :
    PhiAuxStep prev F .zero x = 1 ∧ PhiAuxStep prev F .succ x = 1 ∧
    PhiAuxStep prev F .left x = 1 ∧ PhiAuxStep prev F .right x = 1 ∧
    PhiAuxStep prev F .query x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem PhiAuxStep_mono {f g : OCode → Nat → Nat} {F F' : Nat}
    (hfg : ∀ c x, f c x ≤ g c x) (hFF : F ≤ F') :
    ∀ (c : OCode) (x : Nat), PhiAuxStep f F c x ≤ PhiAuxStep g F' c x := by
  intro c
  induction c with
  | zero => intro x; exact le_rfl
  | succ => intro x; exact le_rfl
  | left => intro x; exact le_rfl
  | right => intro x; exact le_rfl
  | query => intro x; exact le_rfl
  | pair cf cg ihf ihg =>
    intro x
    rw [PhiAuxStep_pair, PhiAuxStep_pair]
    exact Nat.add_le_add (ihf x) (ihg x)
  | comp cf cg ihf ihg =>
    intro x
    rw [PhiAuxStep_comp, PhiAuxStep_comp]
    refine Nat.add_le_add (ihg x) ?_
    refine min_le_min ?_ (Bnd_mono cf (by omega))
    refine le_trans (EBSumOfC_mono_f (fun z => ihf z) _) ?_
    · exact EBSumOfC_mono_B (vBoundU_mono_F (by omega) cg x)
  | prec cf cg ihf ihg =>
    intro x
    rw [PhiAuxStep_prec, PhiAuxStep_prec]
    refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
    · exact Nat.mul_le_mul_left _ (ihf x.unpair.1)
    · refine EBSumOfC_mono_f (fun j => ?_) _
      refine le_trans (EBSumOfC_mono_f (fun i => ihg _) _) ?_
      · exact EBSumOfC_mono_B (Nat.sqrt_le_sqrt hFF)
    · exact hfg (.prec cf cg) _
  | rfind' cf ihf =>
    intro x
    rw [PhiAuxStep_rfind, PhiAuxStep_rfind]
    refine le_trans (EBSumOfC_mono_f (fun k => ihf _) _) ?_
    · exact EBSumOfC_mono_B (stopIdx_mono_le (by omega) cf x)

theorem PhiAux_mono_step : ∀ (F : Nat) (c : OCode) (x : Nat),
    PhiAux F c x ≤ PhiAux (F + 1) c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c x
    rw [PhiAux_succ (F + 1), PhiAux_succ F]
    exact PhiAuxStep_mono ihF (Nat.le_succ F) c x

theorem PhiAux_mono_le {F G : Nat} (h : F ≤ G) (c : OCode) (x : Nat) :
    PhiAux F c x ≤ PhiAux G c x := by
  induction G, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact le_trans ih (PhiAux_mono_step m c x)

theorem PhiAux_rfind_step (G : Nat) (cf : OCode) (x : Nat) :
    PhiAux (G + 1) (.rfind' cf) x
      = EBSumOfC (fun k => PhiAux (G + 1) cf
          (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x (G + 1)) := rfl
theorem eval_empty_le_PhiAux_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ PhiAux G c x := by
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
        rw [PhiAux_succ, (PhiAuxStep_leaf (PhiAux F) F x).1]
        exact Nat.zero_le 1
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [PhiAux_succ, (PhiAuxStep_leaf (PhiAux F) F x).2.1]
        exact Nat.zero_le 1
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [PhiAux_succ, (PhiAuxStep_leaf (PhiAux F) F x).2.2.1]
        exact Nat.zero_le 1
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [PhiAux_succ, (PhiAuxStep_leaf (PhiAux F) F x).2.2.2.1]
        exact Nat.zero_le 1
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [PhiAux_succ, (PhiAuxStep_leaf (PhiAux F) F x).2.2.2.2]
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
              rw [PhiAux_succ, PhiAuxStep_pair]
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
              rw [PhiAux_succ, PhiAuxStep_comp]
              refine Nat.add_le_add (ihg x yg qg hg) ?_
              have h1 : qf ≤ EBSumOfC (PhiAuxStep (PhiAux F) F cf)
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
              have hqb : qb ≤ PhiAuxStep (PhiAux F) F cf a := ihf a yf qb hf
              have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
              rw [PhiAux_succ, PhiAuxStep_prec, hun1, hun2]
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
                  have hqb : qb ≤ PhiAuxStep (PhiAux F) F cf a := ihf a yf qb hf
                  have hqi : qi ≤ PhiAux F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hi_le : i ≤ Nat.sqrt F := by
                    have h1 : i * i ≤ Nat.pair m i := sq_le_pair_right m i
                    have h2 : Nat.pair m i ≤ Nat.pair a (Nat.pair m i) :=
                      le_pair_right a (Nat.pair m i)
                    have h3 : Nat.pair a (Nat.pair m i) ≤ F :=
                      eval_succ_guard_local hg
                    exact Nat.le_sqrt.mpr (le_trans h1 (le_trans h2 h3))
                  have hqz1 : qz ≤ PhiAuxStep (PhiAux F) F cg
                      (Nat.pair a (Nat.pair m i)) := ihg _ z qz hg
                  have hinner : PhiAuxStep (PhiAux F) F cg (Nat.pair a (Nat.pair m i))
                      ≤ EBSumOfC (fun i' => PhiAuxStep (PhiAux F) F cg
                          (Nat.pair a (Nat.pair m i'))) (Nat.sqrt F) :=
                    le_EBSumOfC (g := fun i' => PhiAuxStep (PhiAux F) F cg
                      (Nat.pair a (Nat.pair m i'))) hi_le
                  have houter : EBSumOfC (fun i' => PhiAuxStep (PhiAux F) F cg
                        (Nat.pair a (Nat.pair m i'))) (Nat.sqrt F)
                      ≤ EBSumOfC (fun j => EBSumOfC
                          (fun i' => PhiAuxStep (PhiAux F) F cg (Nat.pair a (Nat.pair j i')))
                          (Nat.sqrt F)) (m + 1) :=
                    le_EBSumOfC (g := fun j => EBSumOfC
                      (fun i' => PhiAuxStep (PhiAux F) F cg (Nat.pair a (Nat.pair j i')))
                      (Nat.sqrt F)) (Nat.le_succ m)
                  have hqz : qz ≤ EBSumOfC (fun j => EBSumOfC
                        (fun i' => PhiAuxStep (PhiAux F) F cg (Nat.pair a (Nat.pair j i')))
                        (Nat.sqrt F)) (m + 1) :=
                    le_trans hqz1 (le_trans hinner houter)
                  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
                    rw [Nat.unpair_pair]
                  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
                    rw [Nat.unpair_pair]
                  rw [PhiAux_succ, PhiAuxStep_prec, hun1, hun2]
                  have hsub1 : m + 1 - 1 = m := by omega
                  rw [hsub1]
                  have hm1 : PhiAuxStep (PhiAux F) F cf a
                      ≤ (m + 1 + 1) * PhiAuxStep (PhiAux F) F cf a :=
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
              ∧ qr ≤ EBSumOfC (fun k => PhiAux (F + 1) cf (Nat.pair a (m + k)))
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
                qv ≤ PhiAux (F + 1) cf z := by
              intro z yv qv hz
              by_cases hle : G + 1 ≤ F
              · exact le_trans (ihF (G + 1) hle cf z yv qv hz)
                  (PhiAux_mono_le (by omega) cf z)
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
                  have h0 : PhiAux (F + 1) cf (Nat.pair a (m + 0))
                      ≤ EBSumOfC (fun k => PhiAux (F + 1) cf (Nat.pair a (m + k)))
                          (m - m) :=
                    le_EBSumOfC (g := fun k => PhiAux (F + 1) cf (Nat.pair a (m + k)))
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
                          (fun k => PhiAux (F + 1) cf (Nat.pair a (m + k)))
                          (res2 - m)
                        = PhiAux (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => PhiAux (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) := by
                      have hB : res2 - m = (res2 - (m + 1)) + 1 := by omega
                      have hs := EBSumOfC_succ_split
                        (fun k => PhiAux (F + 1) cf (Nat.pair a (m + k)))
                        (res2 - (m + 1))
                      rw [hB, hs]
                      show PhiAux (F + 1) cf (Nat.pair a (m + 0))
                          + EBSumOfC (fun k => PhiAux (F + 1) cf
                              (Nat.pair a (m + (k + 1)))) (res2 - (m + 1))
                        = PhiAux (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => PhiAux (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1))
                      have hcong : EBSumOfC
                            (fun k => PhiAux (F + 1) cf (Nat.pair a (m + (k + 1))))
                            (res2 - (m + 1))
                          = EBSumOfC (fun k => PhiAux (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        EBSumOfC_congr (fun k _ => by
                          have hidx : m + (k + 1) = m + 1 + k := by ring
                          rw [hidx])
                      rw [hcong, show m + 0 = m from Nat.add_zero m]
                    calc qx + qr2
                        ≤ PhiAux (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => PhiAux (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        Nat.add_le_add hqx hqr
                      _ = EBSumOfC (fun k => PhiAux (F + 1) cf (Nat.pair a (m + k)))
                            (res2 - m) := hsplit.symm
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
        have hstop : stopIdx cf (Nat.pair a m) (F + 1) = y - m := by
          have hh := stopIdx_of_eval cf (Nat.pair a m) y q (F + 1) h
          rwa [hun2] at hh
        rw [PhiAux_succ, PhiAuxStep_rfind, hun1, hun2, hstop]
        exact hqr

theorem eval_empty_le_PhiAux (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ PhiAux F c x :=
  eval_empty_le_PhiAux_aux F F le_rfl c x y q h

theorem tmCost_empty_le_PhiAux (F : Nat) (c : OCode) (x q : Nat)
    (h : tmCost (fun _ => false) F c x = (F, q)) :
    q ≤ PhiAux F c x := by
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he] at h
    omega
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact eval_empty_le_PhiAux F c x y q he

/-! ## Replay (collapse): out0Val (evalB form) -/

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
/-! ## Replay (collapse/sqbound_08): straightB, rfindNest -/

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
theorem PhiAuxStep_rfindNest_le : ∀ (k : Nat) (prev : OCode → Nat → Nat)
    (F z : Nat), PhiAuxStep prev F (rfindNest k) z ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro prev F z
    show PhiAuxStep prev F .query z ≤ 1
    exact le_of_eq (PhiAuxStep_leaf prev F z).2.2.2.2
  | succ k ih =>
    intro prev F z
    show PhiAuxStep prev F (.rfind' (rfindNest k)) z ≤ 1
    rw [PhiAuxStep_rfind, stopIdx_rfindNest_zero]
    show PhiAuxStep prev F (rfindNest k) (Nat.pair z.unpair.1 (z.unpair.2 + 0)) ≤ 1
    rw [Nat.add_zero, Nat.pair_unpair]
    exact ih prev F z
/-! ## Replay (sqbound): rank, pair/sqrt lemmas, erank/fFac, psi_bound -/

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

/-- Clock form of the square-root bound, for any oracle. -/
theorem psi_tmCost_bound (O : Nat → Bool) (F : Nat) (c : OCode)
    (x q : Nat) (h : tmCost O F c x = (F, q)) :
    q ≤ codeSize c * (Nat.sqrt F + 3) ^ (erank c) * fFac F c x := by
  cases he : OEvalnQ O F c x with
  | none =>
    simp [tmCost, he] at h
    omega
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact psi_bound O F c x y q he
/-! ## Replay (sqbound_04): hitDepth -/

def hitDepth : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (hitDepth cf) (hitDepth cg) + 1
  | .comp cf cg => max (hitDepth cf) (hitDepth cg) + 1
  | .prec cf cg => max (hitDepth cf) (hitDepth cg) + 1
  | .rfind' cf => hitDepth cf + 1

theorem hitDepth_le_size (c : OCode) : hitDepth c ≤ codeSize c := by
  induction c with
  | zero => simp [hitDepth, codeSize]
  | succ => simp [hitDepth, codeSize]
  | left => simp [hitDepth, codeSize]
  | right => simp [hitDepth, codeSize]
  | query => simp [hitDepth, codeSize]
  | pair cf cg ihf ihg =>
    simp only [hitDepth, codeSize]
    omega
  | comp cf cg ihf ihg =>
    simp only [hitDepth, codeSize]
    omega
  | prec cf cg ihf ihg =>
    simp only [hitDepth, codeSize]
    omega
  | rfind' cf ihf =>
    simp only [hitDepth, codeSize]
    omega
/-! ## Replay (collapse): precSpine, sdSpine, spine_depth_guard -/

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



/-! ## Replay (collapse): altQ -/

def altQ : Nat → Nat
  | 0 => 2
  | d + 1 => 3 * altQ d + 1
theorem altQ_eq : ∀ d, 2 * altQ d + 1 = 5 * 3 ^ d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [altQ, pow_succ] at *
    omega

set_option maxHeartbeats 400000 in

/-! ## The clock-free recursive bound PhiStep/PhiRec

`PhiStep prev F` (loop_11 EBexact2Step with loop_15 EBT3 prec
gating and 0/1 leaves): comp at actual `out0Val`, prec snd-gated
with exact-sequence cg sum, rfind' via loop_10 `PhiAuxStep` terms
over the actual stopIdx range. Soundness `eval_empty_le_PhiRec`
is the loop_11 auxiliary adapted to the gated clause (snd=0 case
matches prec-at-0 semantics exactly). -/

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

theorem PhiStep_comp (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiStep prev F (.comp cf cg) x = PhiStep prev F cg x
      + PhiStep prev F cf (out0Val cg x (F + 1)) := rfl

theorem PhiStep_prec (prev : OCode → Nat → Nat) (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiStep prev F (.prec cf cg) x
      = if x.unpair.2 = 0 then PhiStep prev F cf x.unpair.1
        else (x.unpair.2 + 1) * PhiStep prev F cf x.unpair.1
          + EBSumOfC (fun j => PhiStep prev F cg
              (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
            (x.unpair.2 - 1)
          + prev (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1)) := rfl

theorem PhiStep_rfind (prev : OCode → Nat → Nat) (F : Nat) (cf : OCode) (x : Nat) :
    PhiStep prev F (.rfind' cf) x
      = EBSumOfC (fun k => PhiAuxStep (PhiAux F) F cf
          (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x (F + 1)) := rfl

theorem PhiStep_leaf (prev : OCode → Nat → Nat) (F : Nat) (x : Nat) :
    PhiStep prev F .zero x = 0 ∧ PhiStep prev F .succ x = 0 ∧
    PhiStep prev F .left x = 0 ∧ PhiStep prev F .right x = 0 ∧
    PhiStep prev F .query x = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem PhiStep_mono_prev {f g : OCode → Nat → Nat}
    (hfg : ∀ c x, f c x ≤ g c x) (F : Nat) :
    ∀ (c : OCode) (x : Nat), PhiStep f F c x ≤ PhiStep g F c x := by
  intro c
  induction c with
  | zero => intro x; exact le_rfl
  | succ => intro x; exact le_rfl
  | left => intro x; exact le_rfl
  | right => intro x; exact le_rfl
  | query => intro x; exact le_rfl
  | pair cf cg ihf ihg =>
    intro x
    rw [PhiStep_pair, PhiStep_pair]
    exact Nat.add_le_add (ihf x) (ihg x)
  | comp cf cg ihf ihg =>
    intro x
    rw [PhiStep_comp, PhiStep_comp]
    exact Nat.add_le_add (ihg x) (ihf _)
  | prec cf cg ihf ihg =>
    intro x
    rw [PhiStep_prec, PhiStep_prec]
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
    rw [PhiStep_rfind, PhiStep_rfind]

/-- Straight-line codes: PhiStep is at most the code size
(adapted from collapse `EBexact2Step_straight_le`, loop_11). -/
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
    rw [PhiStep_comp]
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

theorem PhiRec_straight_le (cf : OCode) (hst : straightB cf = true)
    (F z : Nat) : PhiRec F cf z ≤ codeSize cf := by
  cases F with
  | zero => simp [PhiRec]
  | succ F =>
    rw [PhiRec_succ]
    exact PhiStep_straight_le cf hst (PhiRec F) F z

/-- rfindNest: PhiRec is at most 1 at every input/fuel
(stopIdx of a nested search is 0 on the empty oracle). -/
theorem PhiRecStep_rfindNest_le : ∀ (k : Nat) (prev : OCode → Nat → Nat)
    (F z : Nat), PhiStep prev F (rfindNest k) z ≤ 1 := by
  intro k
  induction k with
  | zero =>
    intro prev F z
    show PhiStep prev F .query z ≤ 1
    rw [(PhiStep_leaf prev F z).2.2.2.2]
  | succ k ih =>
    intro prev F z
    show PhiStep prev F (.rfind' (rfindNest k)) z ≤ 1
    rw [PhiStep_rfind, stopIdx_rfindNest_zero]
    show PhiAuxStep (PhiAux F) F (rfindNest k)
      (Nat.pair z.unpair.1 (z.unpair.2 + 0)) ≤ 1
    exact PhiAuxStep_rfindNest_le k (PhiAux F) F _

theorem PhiRec_rfindNest_le : ∀ (k F z : Nat), PhiRec F (rfindNest k) z ≤ 1 := by
  intro k F z
  cases F with
  | zero => simp [PhiRec]
  | succ F =>
    rw [PhiRec_succ]
    exact PhiRecStep_rfindNest_le k (PhiRec F) F z

/-! ## PhiRec soundness (adapted loop_11 auxiliary) -/

theorem eval_empty_le_PhiRec_aux : ∀ F : Nat, ∀ G : Nat, G ≤ F →
    ∀ (c : OCode) (x y q : Nat),
      OEvalnQ (fun _ => false) G c x = some (y, q) → q ≤ PhiRec G c x := by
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
        rw [PhiRec_succ, (PhiStep_leaf (PhiRec F) F x).1]
      | succ =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [PhiRec_succ, (PhiStep_leaf (PhiRec F) F x).2.1]
      | left =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [PhiRec_succ, (PhiStep_leaf (PhiRec F) F x).2.2.1]
      | right =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [PhiRec_succ, (PhiStep_leaf (PhiRec F) F x).2.2.2.1]
      | query =>
        intro x y q h
        by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
        obtain ⟨_, rfl⟩ := h
        rw [PhiRec_succ, (PhiStep_leaf (PhiRec F) F x).2.2.2.2]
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
              rw [PhiRec_succ, PhiStep_pair]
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
              rw [PhiRec_succ, PhiStep_comp]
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
              have hqb : qb ≤ PhiStep (PhiRec F) F cf a := ihf a yf qb hf
              have hun1 : (Nat.pair a 0).unpair.1 = a := by rw [Nat.unpair_pair]
              have hun2 : (Nat.pair a 0).unpair.2 = 0 := by rw [Nat.unpair_pair]
              rw [PhiRec_succ, PhiStep_prec, hun1, hun2, if_pos rfl]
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
                  have hqb : qb ≤ PhiStep (PhiRec F) F cf a := ihf a yf qb hf
                  have hqi : qi ≤ PhiRec F (.prec cf cg) (Nat.pair a m) :=
                    ihF F le_rfl (.prec cf cg) (Nat.pair a m) i qi hrec
                  have hqz1 : qz ≤ PhiStep (PhiRec F) F cg
                      (Nat.pair a (Nat.pair m i)) := ihg _ z qz hg
                  have hseq : out0Val (.prec cf cg) (Nat.pair a m) F = i :=
                    (out0Val_spec (.prec cf cg) (Nat.pair a m) F i qi hrec).symm
                  have h1 : PhiStep (PhiRec F) F cg
                        (Nat.pair a (Nat.pair m (out0Val (.prec cf cg) (Nat.pair a m) F)))
                      ≤ EBSumOfC (fun j => PhiStep (PhiRec F) F cg
                          (Nat.pair a (Nat.pair j
                            (out0Val (.prec cf cg) (Nat.pair a j) F)))) m :=
                    le_EBSumOfC (g := fun j => PhiStep (PhiRec F) F cg
                      (Nat.pair a (Nat.pair j
                        (out0Val (.prec cf cg) (Nat.pair a j) F)))) (le_refl m)
                  rw [hseq] at h1
                  have hqz : qz ≤ EBSumOfC (fun j => PhiStep (PhiRec F) F cg
                        (Nat.pair a (Nat.pair j
                          (out0Val (.prec cf cg) (Nat.pair a j) F)))) m :=
                    le_trans hqz1 h1
                  have hun1 : (Nat.pair a (m + 1)).unpair.1 = a := by
                    rw [Nat.unpair_pair]
                  have hun2 : (Nat.pair a (m + 1)).unpair.2 = m + 1 := by
                    rw [Nat.unpair_pair]
                  rw [PhiRec_succ, PhiStep_prec, hun1, hun2,
                    if_neg (by omega : (m + 1) ≠ 0)]
                  have hsub1 : m + 1 - 1 = m := by omega
                  rw [hsub1]
                  have hm1 : PhiStep (PhiRec F) F cf a
                      ≤ (m + 1 + 1) * PhiStep (PhiRec F) F cf a :=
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
              ∧ qr ≤ EBSumOfC (fun k => PhiAux (F + 1) cf (Nat.pair a (m + k)))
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
                qv ≤ PhiAux (F + 1) cf z := by
              intro z yv qv hz
              exact le_trans (eval_empty_le_PhiAux (G + 1) cf z yv qv hz)
                (PhiAux_mono_le (by omega) cf z)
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
                  have h0 : PhiAux (F + 1) cf (Nat.pair a (m + 0))
                      ≤ EBSumOfC (fun k => PhiAux (F + 1) cf (Nat.pair a (m + k)))
                          (m - m) :=
                    le_EBSumOfC (g := fun k => PhiAux (F + 1) cf (Nat.pair a (m + k)))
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
                          (fun k => PhiAux (F + 1) cf (Nat.pair a (m + k)))
                          (res2 - m)
                        = PhiAux (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => PhiAux (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) := by
                      have hB : res2 - m = (res2 - (m + 1)) + 1 := by omega
                      have hs := EBSumOfC_succ_split
                        (fun k => PhiAux (F + 1) cf (Nat.pair a (m + k)))
                        (res2 - (m + 1))
                      rw [hB, hs]
                      show PhiAux (F + 1) cf (Nat.pair a (m + 0))
                          + EBSumOfC (fun k => PhiAux (F + 1) cf
                              (Nat.pair a (m + (k + 1)))) (res2 - (m + 1))
                        = PhiAux (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => PhiAux (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1))
                      have hcong : EBSumOfC
                            (fun k => PhiAux (F + 1) cf (Nat.pair a (m + (k + 1))))
                            (res2 - (m + 1))
                          = EBSumOfC (fun k => PhiAux (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        EBSumOfC_congr (fun k _ => by
                          have hidx : m + (k + 1) = m + 1 + k := by ring
                          rw [hidx])
                      rw [hcong, show m + 0 = m from Nat.add_zero m]
                    calc qx + qr2
                        ≤ PhiAux (F + 1) cf (Nat.pair a m)
                          + EBSumOfC (fun k => PhiAux (F + 1) cf
                              (Nat.pair a (m + 1 + k))) (res2 - (m + 1)) :=
                        Nat.add_le_add hqx hqr
                      _ = EBSumOfC (fun k => PhiAux (F + 1) cf (Nat.pair a (m + k)))
                            (res2 - m) := hsplit.symm
            · simp [OEvalnQ, hx2] at h
        obtain ⟨hmle, hqr⟩ := aux (F + 1) le_rfl a m y q h
        have hun1 : (Nat.pair a m).unpair.1 = a := by rw [Nat.unpair_pair]
        have hun2 : (Nat.pair a m).unpair.2 = m := by rw [Nat.unpair_pair]
        have hstop : stopIdx cf (Nat.pair a m) (F + 1) = y - m := by
          have hh := stopIdx_of_eval cf (Nat.pair a m) y q (F + 1) h
          rwa [hun2] at hh
        rw [PhiRec_succ, PhiStep_rfind, hun1, hun2, hstop]
        exact hqr

theorem eval_empty_le_PhiRec (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ PhiRec F c x :=
  eval_empty_le_PhiRec_aux F F le_rfl c x y q h

theorem tmCost_empty_le_PhiRec (F : Nat) (c : OCode) (x q : Nat)
    (h : tmCost (fun _ => false) F c x = (F, q)) :
    q ≤ PhiRec F c x := by
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he] at h
    omega
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact eval_empty_le_PhiRec F c x y q he


end ClockFreePhiShadow
