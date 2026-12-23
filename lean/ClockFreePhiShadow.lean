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

/-! ## The clock-free Phi: minimum of the three proved forms -/

def PhiPsi (F : Nat) (c : OCode) (x : Nat) : Nat :=
  codeSize c * (Nat.sqrt F + 3) ^ (erank c) * fFac F c x

def Phi (F : Nat) (c : OCode) (x : Nat) : Nat :=
  min (PhiRec F c x) (min (PhiPsi F c x) (Bnd c F))

theorem Phi_le_PhiRec (F : Nat) (c : OCode) (x : Nat) :
    Phi F c x ≤ PhiRec F c x := Nat.min_le_left _ _

theorem Phi_le_PhiPsi (F : Nat) (c : OCode) (x : Nat) :
    Phi F c x ≤ PhiPsi F c x :=
  le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)

theorem Phi_le_Bnd (F : Nat) (c : OCode) (x : Nat) :
    Phi F c x ≤ Bnd c F :=
  le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)

theorem eval_empty_le_Phi (F : Nat) (c : OCode) (x y q : Nat)
    (h : OEvalnQ (fun _ => false) F c x = some (y, q)) :
    q ≤ Phi F c x :=
  le_min (eval_empty_le_PhiRec F c x y q h)
    (le_min (psi_bound (fun _ => false) F c x y q h)
      (query_bound_prod (fun _ => false) F c x y q h))

theorem tmCost_empty_le_Phi (F : Nat) (c : OCode) (x : Nat) :
    (tmCost (fun _ => false) F c x).2 ≤ Phi F c x := by
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he]
  | some p =>
    obtain ⟨y, q⟩ := p
    have h1 := eval_empty_le_Phi F c x y q he
    simp [tmCost, he]
    exact h1

/-- Depth measures are at most the code size. -/
theorem rank_le_size (c : OCode) : rank c ≤ codeSize c := by
  induction c with
  | zero => simp [rank, codeSize]
  | succ => simp [rank, codeSize]
  | left => simp [rank, codeSize]
  | right => simp [rank, codeSize]
  | query => simp [rank, codeSize]
  | pair cf cg ihf ihg => simp only [rank, codeSize]; omega
  | comp cf cg ihf ihg => simp only [rank, codeSize]; omega
  | prec cf cg ihf ihg => simp only [rank, codeSize]; omega
  | rfind' cf ihf => simp only [rank, codeSize]; omega

theorem erank_le_size (c : OCode) : erank c ≤ codeSize c :=
  le_trans (erank_le_rank c) (rank_le_size c)

theorem rankR_le_size (c : OCode) : rankR c ≤ codeSize c := by
  induction c with
  | zero => simp [rankR, codeSize]
  | succ => simp [rankR, codeSize]
  | left => simp [rankR, codeSize]
  | right => simp [rankR, codeSize]
  | query => simp [rankR, codeSize]
  | pair cf cg ihf ihg => simp only [rankR, codeSize]; omega
  | comp cf cg ihf ihg => simp only [rankR, codeSize]; omega
  | prec cf cg ihf ihg => simp only [rankR, codeSize]; omega
  | rfind' cf ihf => simp only [rankR, codeSize]; omega

theorem rankP_le_size (c : OCode) : rankP c ≤ codeSize c := by
  induction c with
  | zero => simp [rankP, codeSize]
  | succ => simp [rankP, codeSize]
  | left => simp [rankP, codeSize]
  | right => simp [rankP, codeSize]
  | query => simp [rankP, codeSize]
  | pair cf cg ihf ihg => simp only [rankP, codeSize]; omega
  | comp cf cg ihf ihg => simp only [rankP, codeSize]; omega
  | prec cf cg ihf ihg => simp only [rankP, codeSize]; omega
  | rfind' cf ihf => simp only [rankP, codeSize]; omega

/-- Spine-depth guard at a squared fuel `F = k*k`
(collapse `spine_depth_guard`): the `2^(d-1)`-power saving
in the second component survives substitution. -/
theorem spine_depth_guard_sq (c : OCode) (d k x y q : Nat)
    (hd : sdSpine c = d) (hd1 : 1 ≤ d)
    (h : OEvalnQ (fun _ => false) (k * k) c x = some (y, q)) :
    (x.unpair.2 - 1) ^ (2 ^ (d - 1))
      ≤ 2 ^ (2 ^ (d - 1)) * (Nat.sqrt k + 2) := by
  have hsqrt : Nat.sqrt (k * k) = k := by
    have h1 : Nat.sqrt (k * k) * Nat.sqrt (k * k) ≤ k * k := by
      have h := Nat.sqrt_le' (k * k)
      rwa [pow_two] at h
    have h2 : k * k < (Nat.sqrt (k * k) + 1) * (Nat.sqrt (k * k) + 1) := by
      have h := Nat.lt_succ_sqrt (k * k)
      simpa [Nat.succ_eq_add_one, pow_two] using h
    nlinarith [h1, h2, Nat.zero_le (Nat.sqrt (k * k)), Nat.zero_le k]
  have := spine_depth_guard c d (k * k) x y q hd hd1 h
  rwa [hsqrt] at this


/-! ## Substitutions: squared and product clocks

Gadget values (sqbound `gadget2b_family_sq1/sq0`): at `k = M + 2`
sq1 attains `M(M+1)/2 + 1 = (k-2)(k-1)/2 + 1`; sq0 attains
`(M-1)M/2 + 1 = (k-3)(k-2)/2 + 1`. Product clock (collapse):
`altCode d` at `(size, 0) = (3d+4, 0)`, fuel `3d+4`, attains
`altQ d = (5*3^d - 1)/2` under its threshold oracle.

Verdicts proved below: the unified `Phi` still crosses both
gadgets in bound-form, driven (sq) by the prec prev/sum terms on
`precTower 4` at `pair m m`, m >= 4 (all three components exceed
the gadget; the actual empty evaluation fails there, tmCost
queries 0, so this is bound weakness, not saturation), and
(product) at the explicit instance d = 7. The closed components
`PhiPsi`/`Bnd` also cross on `rfindNest` in both clocks, while
`PhiRec <= 1` there (component weakness, PhiRec rescues). On the
depth-bounded side, straight-line codes and `rfindNest`/`precChain`
stay below both gadgets at every representation. -/

theorem sqrt_mul_self_eq (k : Nat) : Nat.sqrt (k * k) = k := by
  have h1 : Nat.sqrt (k * k) * Nat.sqrt (k * k) ≤ k * k := by
    have h := Nat.sqrt_le' (k * k)
    rwa [pow_two] at h
  have h2 : k * k < (Nat.sqrt (k * k) + 1) * (Nat.sqrt (k * k) + 1) := by
    have h := Nat.lt_succ_sqrt (k * k)
    simpa [Nat.succ_eq_add_one, pow_two] using h
  nlinarith [h1, h2, Nat.zero_le (Nat.sqrt (k * k)), Nat.zero_le k]

/-- The prec-tower family driving the squared crossing:
`precTower (d+1) = prec query (precTower d)`. -/
def precTower : Nat → OCode
  | 0 => .query
  | d + 1 => .prec .query (precTower d)

theorem codeSize_precTower : ∀ d, codeSize (precTower d) = 2 * d + 1 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show codeSize (.prec .query (precTower d)) = 2 * (d + 1) + 1
    simp only [codeSize, ih]
    omega

theorem rank_precTower : ∀ d, rank (precTower d) = d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show max (rank .query) (rank (precTower d)) + 1 = d + 1
    have hq : rank .query = 0 := rfl
    rw [hq, ih]
    omega

theorem erank_precTower_succ : ∀ d, erank (precTower (d + 1)) = d := by
  intro d
  show max (rank .query) (rank (precTower d)) = d
  have hq : rank .query = 0 := rfl
  rw [hq, rank_precTower]
  omega

theorem rankR_precTower : ∀ d, rankR (precTower d) = 0 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show rankR (.prec .query (precTower d)) = 0
    simp [rankR, ih]

theorem rankP_precTower : ∀ d, rankP (precTower d) = d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show rankP (.prec .query (precTower d)) = d + 1
    simp [rankP, ih]

theorem rank_rfindNest : ∀ d, rank (rfindNest d) = d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show rank (rfindNest d) + 1 = d + 1
    rw [ih]

theorem erank_rfindNest : ∀ d, erank (rfindNest d) = d - 1 ∨ d = 0 := by
  intro d
  cases d with
  | zero => exact Or.inr rfl
  | succ d =>
    refine Or.inl ?_
    show rank (rfindNest d) = d + 1 - 1
    rw [rank_rfindNest]
    omega

theorem rankR_rfindNest : ∀ d, rankR (rfindNest d) = d := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show rankR (.rfind' (rfindNest d)) = d + 1
    simp [rankR, ih]

theorem rankP_rfindNest : ∀ d, rankP (rfindNest d) = 0 := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    show rankP (.rfind' (rfindNest d)) = 0
    simp [rankP, ih]

/-- One-level step lower bound for precTower (single-term sum):
`LB (d+1) S = (S+1) + LB d (pair (S-1) 0)`. -/
def LB : Nat → Nat → Nat
  | 0, _ => 1
  | d + 1, S => (S + 1) + LB d (Nat.pair (S - 1) 0)

theorem LB_mono (d : Nat) : Monotone (LB d) := by
  induction d with
  | zero =>
    intro x y _
    exact le_rfl
  | succ d ih =>
    intro x y hxy
    show (x + 1) + LB d (Nat.pair (x - 1) 0) ≤ (y + 1) + LB d (Nat.pair (y - 1) 0)
    exact Nat.add_le_add (by omega)
      (ih (pair_mono_local (Nat.sub_le_sub_right hxy 1) (le_refl 0)))

theorem PhiStep_precTower_ge : ∀ (d : Nat) (prev : OCode → Nat → Nat)
    (F a S : Nat), 2 ≤ S → LB d S ≤ PhiStep prev F (precTower d) (Nat.pair a S) := by
  intro d
  induction d with
  | zero =>
    intro prev F a S _
    show LB 0 S ≤ PhiStep prev F .query (Nat.pair a S)
    rw [(PhiStep_leaf prev F (Nat.pair a S)).2.2.2.2]
    exact le_rfl
  | succ d ih =>
    intro prev F a S hS
    have h2 : (Nat.pair a S).unpair.2 = S := by rw [Nat.unpair_pair]
    have h1 : (Nat.pair a S).unpair.1 = a := by rw [Nat.unpair_pair]
    have hpairge : (S - 1) * (S - 1) + (S - 1)
        ≤ Nat.pair (S - 1) (out0Val (.prec .query (precTower d)) (Nat.pair a (S - 1)) F) := by
      rw [pair_eq_local]
      split_ifs with hlt
      · have hle : (S - 1) * (S - 1)
            ≤ out0Val (.prec .query (precTower d)) (Nat.pair a (S - 1)) F
              * out0Val (.prec .query (precTower d)) (Nat.pair a (S - 1)) F :=
          Nat.mul_le_mul hlt.le hlt.le
        nlinarith [hle]
      · omega
    have hpair1 : 2 ≤ Nat.pair (S - 1)
        (out0Val (.prec .query (precTower d)) (Nat.pair a (S - 1)) F) := by
      have h1 : 1 ≤ S - 1 := by omega
      have h11 : 1 * 1 ≤ (S - 1) * (S - 1) := Nat.mul_le_mul h1 h1
      omega
    have hterm : LB d (Nat.pair (S - 1) 0)
        ≤ PhiStep prev F (precTower d)
          (Nat.pair a (Nat.pair (S - 1)
            (out0Val (.prec .query (precTower d)) (Nat.pair a (S - 1)) F))) :=
      le_trans (LB_mono d (pair_mono_local (le_refl (S - 1)) (Nat.zero_le _)))
        (ih prev F a _ hpair1)
    have hsum : PhiStep prev F (precTower d)
          (Nat.pair a (Nat.pair (S - 1)
            (out0Val (.prec .query (precTower d)) (Nat.pair a (S - 1)) F)))
        ≤ EBSumOfC (fun j => PhiStep prev F (precTower d)
            (Nat.pair a (Nat.pair j
              (out0Val (.prec .query (precTower d)) (Nat.pair a j) F)))) (S - 1) :=
      le_EBSumOfC (g := fun j => PhiStep prev F (precTower d)
            (Nat.pair a (Nat.pair j
              (out0Val (.prec .query (precTower d)) (Nat.pair a j) F)))) (le_refl (S - 1))
    show LB (d + 1) S ≤ PhiStep prev F (.prec .query (precTower d)) (Nat.pair a S)
    rw [PhiStep_prec, h1, h2, if_neg (by omega : ¬ S = 0),
      (PhiStep_leaf prev F a).2.2.2.2]
    show (S + 1) + LB d (Nat.pair (S - 1) 0)
      ≤ (S + 1) * 1 + EBSumOfC (fun j => PhiStep prev F (precTower d)
            (Nat.pair a (Nat.pair j
              (out0Val (.prec .query (precTower d)) (Nat.pair a j) F)))) (S - 1)
          + prev (.prec .query (precTower d)) (Nat.pair a (S - 1))
    omega

/-- Key arithmetic for the tower lower bound at snd = m >= 4:
with `A = (m-1)^2 - 1`, `B = A*A - 1`, one has `m^2+m+10 <= B`. -/
theorem tower_B_ge (m : Nat) (hm : 4 ≤ m) :
    m * m + m + 10 ≤ ((m - 1) * (m - 1) - 1) * ((m - 1) * (m - 1) - 1) - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 4 := ⟨m - 4, by omega⟩
  have hA : (t + 4) * (t + 4) + (t + 4) + 11
      ≤ ((t + 3) * (t + 3) - 1) * ((t + 3) * (t + 3) - 1) := by
    have h1 : (t + 3) * (t + 3) - 1 = t * t + 6 * t + 8 := by
      have h2 : (t + 3) * (t + 3) = t * t + 6 * t + 9 := by ring
      omega
    rw [h1]
    nlinarith [sq_nonneg t, sq_nonneg (t * t + 6 * t + 8), Nat.zero_le t,
      Nat.mul_le_mul (Nat.zero_le t) (Nat.zero_le t)]
  have hsub : t + 4 - 1 = t + 3 := by omega
  rw [hsub]
  omega

/-- `LB 4 m` exceeds `(m^2+m+10)^2` for `m >= 4` (single-term
iteration of the LB recursion). -/
theorem LB4_gt (m : Nat) (hm : 4 ≤ m) :
    (m * m + m + 10) * (m * m + m + 10) < LB 4 m := by
  have hBk := tower_B_ge m hm
  set A : Nat := (m - 1) * (m - 1) - 1 with hAdef
  set B : Nat := A * A - 1 with hBdef
  have step : ∀ (d t : Nat), LB (d + 1) (Nat.pair (Nat.pair t 0 - 1) 0)
      ≤ LB (d + 2) (Nat.pair t 0) := by
    intro d t
    show LB (d + 1) (Nat.pair (Nat.pair t 0 - 1) 0)
      ≤ (Nat.pair t 0 + 1) + LB (d + 1) (Nat.pair (Nat.pair t 0 - 1) 0)
    omega
  have h4 : LB 3 (Nat.pair (m - 1) 0) ≤ LB 4 m := by
    show LB 3 (Nat.pair (m - 1) 0) ≤ (m + 1) + LB 3 (Nat.pair (m - 1) 0)
    omega
  have h3 : LB 2 (Nat.pair (Nat.pair (m - 1) 0 - 1) 0)
      ≤ LB 3 (Nat.pair (m - 1) 0) := step 1 (m - 1)
  have h2 : LB 1 (Nat.pair (Nat.pair (Nat.pair (m - 1) 0 - 1) 0 - 1) 0)
      ≤ LB 2 (Nat.pair (Nat.pair (m - 1) 0 - 1) 0) := step 0 _
  have hBle : B ≤ Nat.pair (Nat.pair (m - 1) 0 - 1) 0 - 1 := by
    have hX : A ≤ Nat.pair (m - 1) 0 - 1 := by
      have h := sq_fst_le_pair (m - 1) 0
      omega
    have hpair : Nat.pair A 0 ≤ Nat.pair (Nat.pair (m - 1) 0 - 1) 0 :=
      pair_mono_local hX (le_refl 0)
    have hAA : A * A ≤ Nat.pair A 0 := sq_fst_le_pair A 0
    omega
  have h1 : LB 1 (Nat.pair B 0)
      ≤ LB 1 (Nat.pair (Nat.pair (Nat.pair (m - 1) 0 - 1) 0 - 1) 0) :=
    LB_mono 1 (pair_mono_local hBle (le_refl 0))
  have hLB1eq : LB 1 (Nat.pair B 0) = Nat.pair B 0 + 2 := by
    show (Nat.pair B 0 + 1) + LB 0 (Nat.pair (Nat.pair B 0 - 1) 0)
      = Nat.pair B 0 + 2
    simp [LB]
  have hBsq : B * B ≤ Nat.pair B 0 := sq_fst_le_pair B 0
  have hBk2 : (m * m + m + 10) * (m * m + m + 10) ≤ B * B :=
    Nat.mul_le_mul hBk hBk
  omega

/-- Empty output of precTower is 0 on success (cf = query). -/
theorem precTower_eval_zero : ∀ (d F z y q : Nat),
    OEvalnQ (fun _ => false) F (precTower d) z = some (y, q) → y = 0 := by
  intro d
  induction d with
  | zero =>
    intro F z y q h
    cases F with
    | zero => simp [precTower, OEvalnQ] at h
    | succ F =>
      by_cases hz : z ≤ F <;> simp [precTower, OEvalnQ, hz] at h
      obtain ⟨hy, -⟩ := h
      exact hy.symm ▸ rfl
  | succ d ih =>
    intro F z y q h
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = z :=
      ⟨z.unpair.1, z.unpair.2, Nat.pair_unpair z⟩
    cases F with
    | zero => simp [precTower, OEvalnQ] at h
    | succ F =>
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          have haa : a ≤ a * a := by
            by_cases ha0 : a = 0
            · subst ha0; simp
            · exact Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero ha0)
          have haF : a ≤ F :=
            le_trans (le_trans haa (sq_fst_le_pair a 0)) hx
          have hquery : OEvalnQ (fun _ => false) (F + 1) .query a = some (0, 1) := by
            simp [OEvalnQ, haF]
          simp [precTower, OEvalnQ, hx, hquery] at h
          obtain ⟨rfl, -⟩ := h
          rfl
        | succ m =>
          cases hf : OEvalnQ (fun _ => false) (F + 1) .query a with
          | none => simp [precTower, OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ (fun _ => false) F (.prec .query (precTower d))
                (Nat.pair a m) with
            | none => simp [precTower, OEvalnQ, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ (fun _ => false) (F + 1) (precTower d)
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [precTower, OEvalnQ, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [precTower, OEvalnQ, hx, hf, hrec, hg] at h
                obtain ⟨rfl, -⟩ := h
                exact ih (F + 1) _ z qz hg
      · simp [precTower, OEvalnQ, hx] at h

/-- Components of a successful precTower evaluation at snd >= 1. -/
theorem precTower_succ_components {O : Nat → Bool} {d F a S y q : Nat}
    (h : OEvalnQ O (F + 1) (.prec .query (precTower d)) (Nat.pair a (S + 1))
      = some (y, q)) :
    ∃ (i qi qz : Nat),
      OEvalnQ O F (.prec .query (precTower d)) (Nat.pair a S) = some (i, qi)
      ∧ OEvalnQ O (F + 1) (precTower d) (Nat.pair a (Nat.pair S i))
        = some (y, qz) := by
  have hx : Nat.pair a (S + 1) ≤ F := eval_succ_guard h
  have ha : a ≤ F := by
    have hle : a ≤ Nat.pair a (S + 1) := by
      have hsq := sq_fst_le_pair a (S + 1)
      nlinarith [hsq, Nat.zero_le a]
    omega
  cases hf : OEvalnQ O (F + 1) .query a with
  | none => simp [OEvalnQ, hx, ha, hf] at h
  | some pf =>
    obtain ⟨yf, qb⟩ := pf
    cases hrec : OEvalnQ O F (.prec .query (precTower d)) (Nat.pair a S) with
    | none => simp [OEvalnQ, hx, ha, hf, hrec] at h
    | some pr =>
      obtain ⟨i, qi⟩ := pr
      cases hg : OEvalnQ O (F + 1) (precTower d) (Nat.pair a (Nat.pair S i)) with
      | none => simp [OEvalnQ, hx, ha, hf, hrec, hg] at h
      | some pg =>
        obtain ⟨z, qz⟩ := pg
        simp [OEvalnQ, hx, ha, hf, hrec, hg] at h
        obtain ⟨rfl, -⟩ := h
        exact ⟨i, qi, qz, rfl, hg⟩

/-- Squared-clock crossing: `precTower 4` at `pair m m`, `m >= 4`,
at representations `m^2+m+9 <= k <= m^2+m+10`, fuel `k*k`.
All three Phi components exceed `k*k` (hence the gadget values
`(k-2)(k-1)/2+1` and `(k-3)(k-2)/2+1`, both `<= k*k`), while the
actual empty evaluation fails (guard at the second prec level),
so tmCost queries are 0: bound-form crossing, not saturation. -/
theorem sq_cross_precTower4 (m k : Nat) (hm : 4 ≤ m)
    (hk1 : m * m + m + 9 ≤ k) (hk2 : k ≤ m * m + m + 10) :
    k * k < Phi (k * k) (precTower 4) (Nat.pair m m)
    ∧ tmCost (fun _ => false) (k * k) (precTower 4) (Nat.pair m m) = (k * k, 0) := by
  have hk0 : 1 ≤ k := by omega
  have hkkm1 : 1 ≤ k * k := by
    have h := Nat.mul_le_mul hk0 hk0
    simpa using h
  have hF : k * k = (k * k - 1) + 1 := by omega
  have hRec : k * k < PhiRec (k * k) (precTower 4) (Nat.pair m m) := by
    have hstep : LB 4 m ≤ PhiStep (PhiRec (k * k - 1)) (k * k - 1)
        (precTower 4) (Nat.pair m m) :=
      PhiStep_precTower_ge 4 _ _ m m (by omega)
    have hLB := LB4_gt m hm
    have hkk : k * k ≤ (m * m + m + 10) * (m * m + m + 10) :=
      Nat.mul_le_mul hk2 hk2
    have hRecEq : PhiRec (k * k) (precTower 4) (Nat.pair m m)
        = PhiStep (PhiRec (k * k - 1)) (k * k - 1) (precTower 4) (Nat.pair m m) := by
      conv_lhs => rw [hF]
      exact PhiRec_succ _ _ _
    rw [hRecEq]
    omega
  have hPsi : k * k < PhiPsi (k * k) (precTower 4) (Nat.pair m m) := by
    have her : erank (precTower 4) = 3 := erank_precTower_succ 3
    have hsz : codeSize (precTower 4) = 9 := codeSize_precTower 4
    have hfac : fFac (k * k) (precTower 4) (Nat.pair m m) = m + 1 := by
      show fFac (k * k) (.prec .query (precTower 3)) (Nat.pair m m) = m + 1
      simp [fFac, Nat.unpair_pair]
    have hsqrt : Nat.sqrt (k * k) = k := sqrt_mul_self_eq k
    have hpow3 : k * k ≤ (k + 3) * (k + 3) * (k + 3) := by
      have h1 : k * k ≤ (k + 3) * (k + 3) := Nat.mul_le_mul (by omega) (by omega)
      refine le_trans h1 ?_
      have h2 : (k + 3) * (k + 3) ≤ ((k + 3) * (k + 3)) * (k + 3) :=
        Nat.le_mul_of_pos_right _ (by omega)
      exact h2
    have hpos : 0 < (k + 3) * (k + 3) * (k + 3) := by positivity
    show k * k < codeSize (precTower 4) * (Nat.sqrt (k * k) + 3) ^ (erank (precTower 4))
      * fFac (k * k) (precTower 4) (Nat.pair m m)
    rw [hsqrt, her, hsz, hfac]
    have hpow : (k + 3) ^ 3 = (k + 3) * (k + 3) * (k + 3) := by ring
    rw [hpow]
    nlinarith [hpow3, hpos, Nat.zero_le m]
  have hBnd : k * k < Bnd (precTower 4) (k * k) := by
    have hsqrt : Nat.sqrt (k * k) = k := sqrt_mul_self_eq k
    have hrR : rankR (precTower 4) = 0 := rankR_precTower 4
    have hrP : rankP (precTower 4) = 4 := rankP_precTower 4
    have hsz : codeSize (precTower 4) = 9 := codeSize_precTower 4
    have hx2 : k ≤ (Nat.sqrt k + 2) * (Nat.sqrt k + 2) := by
      have hlt := Nat.lt_succ_sqrt k
      have hlt2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := by
        simpa [Nat.succ_eq_add_one, pow_two] using hlt
      have hle : (Nat.sqrt k + 1) * (Nat.sqrt k + 1)
          ≤ (Nat.sqrt k + 2) * (Nat.sqrt k + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    show k * k < codeSize (precTower 4) * (bfR (k * k)) ^ (rankR (precTower 4))
      * (bfP (k * k)) ^ (rankP (precTower 4))
    simp only [Bnd, bfR, bfP, hsqrt, hrR, hrP, hsz]
    have h4 : (Nat.sqrt k + 2) ^ 4
        = ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) := by
      ring
    rw [h4]
    have hkk : k * k ≤ ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
        * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) := Nat.mul_le_mul hx2 hx2
    have hpos : 0 < ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
        * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) := by positivity
    simp only [pow_zero, Nat.mul_one]
    nlinarith [hkk, hpos]
  have hPhi : k * k < Phi (k * k) (precTower 4) (Nat.pair m m) :=
    lt_min hRec (lt_min hPsi hBnd)
  refine ⟨hPhi, ?_⟩
  have hnone : OEvalnQ (fun _ => false) (k * k) (precTower 4) (Nat.pair m m) = none := by
    by_contra hcon
    cases hev : OEvalnQ (fun _ => false) (k * k) (precTower 4) (Nat.pair m m) with
    | none => exact hcon hev
    | some p =>
      obtain ⟨y, q⟩ := p
      have hm1 : m = (m - 1) + 1 := by omega
      have h1 : OEvalnQ (fun _ => false) ((k * k - 1) + 1)
          (.prec .query (precTower 3)) (Nat.pair m (m - 1 + 1)) = some (y, q) := by
        have hkk : (k * k - 1) + 1 = k * k := by omega
        have hm' : m - 1 + 1 = m := by omega
        rw [hkk, hm']
        exact hev
      obtain ⟨i, qi, qz, hrec, hcg⟩ := precTower_succ_components h1
      have hi0 : i = 0 := precTower_eval_zero 4 _ _ _ _ hrec
      rw [hi0] at hcg
      have hS1 : Nat.pair (m - 1) 0 = (Nat.pair (m - 1) 0 - 1) + 1 := by
        have hge : 1 ≤ Nat.pair (m - 1) 0 := by
          have h := sq_fst_le_pair (m - 1) 0
          have : 1 * 1 ≤ (m - 1) * (m - 1) := by
            apply Nat.mul_le_mul <;> omega
          omega
        omega
      have h2 : OEvalnQ (fun _ => false) ((k * k - 1) + 1)
          (.prec .query (precTower 2))
          (Nat.pair m ((Nat.pair (m - 1) 0 - 1) + 1)) = some (y, qz) := by
        rw [← hS1]
        exact hcg
      obtain ⟨i2, qi2, qz2, hrec2, hcg2⟩ := precTower_succ_components h2
      have hguard := eval_succ_guard hcg2
      have hBk := tower_B_ge m hm
      have hS1ge : (m - 1) * (m - 1) - 1 ≤ Nat.pair (m - 1) 0 - 1 := by
        have h := sq_fst_le_pair (m - 1) 0
        omega
      have hXge : Nat.pair (m - 1) 0 - 1 ≤ Nat.pair (Nat.pair (m - 1) 0 - 1) i2 := by
        have h1ge : 1 ≤ Nat.pair (m - 1) 0 - 1 := by
          have h := sq_fst_le_pair (m - 1) 0
          have h33 : 3 * 3 ≤ (m - 1) * (m - 1) :=
            Nat.mul_le_mul (by omega) (by omega)
          omega
        exact le_trans (Nat.le_mul_of_pos_right _ h1ge) (sq_fst_le_pair _ _)
      have hBB : (((m - 1) * (m - 1) - 1) * ((m - 1) * (m - 1) - 1) - 1) * (((m - 1) * (m - 1) - 1) * ((m - 1) * (m - 1) - 1) - 1)
          ≤ Nat.pair m (Nat.pair (Nat.pair (m - 1) 0 - 1) i2) := by
        have hB1 : ((m - 1) * (m - 1) - 1) * ((m - 1) * (m - 1) - 1) - 1
            ≤ (Nat.pair (m - 1) 0 - 1) * (Nat.pair (m - 1) 0 - 1) := by
          have hsq2 : ((m - 1) * (m - 1) - 1) * ((m - 1) * (m - 1) - 1)
              ≤ (Nat.pair (m - 1) 0 - 1) * (Nat.pair (m - 1) 0 - 1) :=
            Nat.mul_le_mul hS1ge hS1ge
          omega
        have hB2 : (Nat.pair (m - 1) 0 - 1) * (Nat.pair (m - 1) 0 - 1)
            ≤ Nat.pair (Nat.pair (m - 1) 0 - 1) i2 := sq_fst_le_pair _ _
        have hB3 : (((m - 1) * (m - 1) - 1) * ((m - 1) * (m - 1) - 1) - 1) * (((m - 1) * (m - 1) - 1) * ((m - 1) * (m - 1) - 1) - 1)
            ≤ Nat.pair (Nat.pair (m - 1) 0 - 1) i2
              * Nat.pair (Nat.pair (m - 1) 0 - 1) i2 :=
          Nat.mul_le_mul (le_trans hB1 hB2) (le_trans hB1 hB2)
        exact le_trans hB3 (sq_snd_le_pair m _)
      have hkk : k * k ≤ (m * m + m + 10) * (m * m + m + 10) :=
        Nat.mul_le_mul hk2 hk2
      have hBk2 : (m * m + m + 10) * (m * m + m + 10)
          ≤ (((m - 1) * (m - 1) - 1) * ((m - 1) * (m - 1) - 1) - 1) * (((m - 1) * (m - 1) - 1) * ((m - 1) * (m - 1) - 1) - 1) :=
        Nat.mul_le_mul hBk hBk
      have hle1 : k * k ≤ Nat.pair m (Nat.pair (Nat.pair (m - 1) 0 - 1) i2) :=
        le_trans hkk (le_trans hBk2 hBB)
      omega
  simp [tmCost, hnone]

/-- sq1 crossing instance, for every `m >= 4` at
`k = m^2+m+10` (representation `9 + pair m m + 1 = k`). -/
theorem sq1_cross (m : Nat) (hm : 4 ≤ m) :
    (m * m + m + 10 - 2) * (m * m + m + 10 - 1) / 2 + 1
      < Phi ((m * m + m + 10) * (m * m + m + 10)) (precTower 4) (Nat.pair m m) := by
  have h := (sq_cross_precTower4 m (m * m + m + 10) hm (by omega) le_rfl).1
  refine lt_of_le_of_lt ?_ h
  have hX : (m * m + m + 10 - 2) * (m * m + m + 10 - 1) + 2
      ≤ (m * m + m + 10) * (m * m + m + 10) := by
    have e1 : m * m + m + 10 - 2 = m * m + m + 8 := by omega
    have e2 : m * m + m + 10 - 1 = m * m + m + 9 := by omega
    rw [e1, e2]
    nlinarith [sq_nonneg (m * m + m + 9), Nat.zero_le m]
  omega

/-- sq0 crossing instance, for every `m >= 4` at
`k = m^2+m+9` (representation `9 + pair m m = k`). -/
theorem sq0_cross (m : Nat) (hm : 4 ≤ m) :
    (m * m + m + 9 - 3) * (m * m + m + 9 - 2) / 2 + 1
      < Phi ((m * m + m + 9) * (m * m + m + 9)) (precTower 4) (Nat.pair m m) := by
  have h := (sq_cross_precTower4 m (m * m + m + 9) hm le_rfl (by omega)).1
  refine lt_of_le_of_lt ?_ h
  have hX : (m * m + m + 9 - 3) * (m * m + m + 9 - 2) + 2
      ≤ (m * m + m + 9) * (m * m + m + 9) := by
    have e1 : m * m + m + 9 - 3 = m * m + m + 6 := by omega
    have e2 : m * m + m + 9 - 2 = m * m + m + 7 := by omega
    rw [e1, e2]
    nlinarith [sq_nonneg (m * m + m + 7), Nat.zero_le m]
  omega

/-! ## Closed components cross on rfindNest (PhiRec rescues) -/

theorem lt_mul_succ (X t : Nat) (hX : 0 < X) : X < (t + 2) * X := by
  have hpos : 0 < (t + 1) * X := Nat.mul_pos (by omega) hX
  have heq : (t + 2) * X = X + (t + 1) * X := by ring
  omega

theorem psi_rfindNest_sq_cross (t : Nat) (ht : 2 ≤ t) :
    (t + 3 - 2) * (t + 3 - 1) / 2 + 1
      < PhiPsi ((t + 3) * (t + 3)) (rfindNest (t + 1)) 0 := by
  have her : erank (rfindNest (t + 1)) = t := by
    have h := erank_rfindNest (t + 1)
    cases h with
    | inl h => omega
    | inr h => omega
  have hsz : codeSize (rfindNest (t + 1)) = t + 2 := codeSize_rfindNest (t + 1)
  have hfac : fFac ((t + 3) * (t + 3)) (rfindNest (t + 1)) 0 = t + 6 := by
    show fFac _ (.rfind' (rfindNest t)) 0 = t + 6
    have hsqrt : Nat.sqrt ((t + 3) * (t + 3)) = t + 3 := sqrt_mul_self_eq (t + 3)
    simp [fFac, hsqrt]
  have hsqrt : Nat.sqrt ((t + 3) * (t + 3)) = t + 3 := sqrt_mul_self_eq (t + 3)
  have hpow : (t + 6) * (t + 6) * (t + 6)
      ≤ (t + 2) * (t + 6) ^ t * (t + 6) := by
    have h1 : ((t + 6) * (t + 6)) * (t + 6) ≤ ((t + 6) ^ t) * (t + 6) := by
      have h2 : (t + 6) * (t + 6) ≤ (t + 6) ^ t := by
        have h2' : (t + 6) ^ 2 ≤ (t + 6) ^ t :=
          Nat.pow_le_pow_right (by omega) ht
        rwa [pow_two] at h2'
      exact Nat.mul_le_mul_right _ h2
    have h3 : (t + 6) ^ t * (t + 6) ≤ (t + 2) * (t + 6) ^ t * (t + 6) := by
      have h4 : (t + 6) ^ t * (t + 6) ≤ (t + 2) * ((t + 6) ^ t * (t + 6)) := by
        have hpos : 0 < (t + 6) ^ t * (t + 6) := by positivity
        nlinarith [hpos]
      calc (t + 6) ^ t * (t + 6) ≤ (t + 2) * ((t + 6) ^ t * (t + 6)) := h4
        _ = (t + 2) * (t + 6) ^ t * (t + 6) := by ring
    exact le_trans h1 h3
  have hpos : 0 < (t + 6) * (t + 6) * (t + 6) := by positivity
  have hgadget : (t + 3 - 2) * (t + 3 - 1) / 2 + 1 ≤ (t + 6) * (t + 6) * (t + 6) := by
    have hX : (t + 3 - 2) * (t + 3 - 1) ≤ (t + 6) * (t + 6) * (t + 6) :=
      le_trans (Nat.mul_le_mul (by omega) (by omega))
        (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have hstrict : (t + 6) * (t + 6) * (t + 6)
      < (t + 2) * (t + 6) ^ t * (t + 6) := by
    have h2 : (t + 6) * (t + 6) ≤ (t + 6) ^ t := by
      have h2' : (t + 6) ^ 2 ≤ (t + 6) ^ t :=
        Nat.pow_le_pow_right (by omega) ht
      rwa [pow_two] at h2'
    have h3 : ((t + 6) * (t + 6)) * (t + 6) ≤ (t + 6) ^ t * (t + 6) :=
      Nat.mul_le_mul_right _ h2
    have h4 : (t + 6) ^ t * (t + 6) < (t + 2) * ((t + 6) ^ t * (t + 6)) :=
      lt_mul_succ _ _ (by positivity)
    calc (t + 6) * (t + 6) * (t + 6) ≤ (t + 6) ^ t * (t + 6) := h3
      _ < (t + 2) * ((t + 6) ^ t * (t + 6)) := h4
      _ = (t + 2) * (t + 6) ^ t * (t + 6) := by ring
  show (t + 3 - 2) * (t + 3 - 1) / 2 + 1
    < codeSize (rfindNest (t + 1))
      * (Nat.sqrt ((t + 3) * (t + 3)) + 3) ^ (erank (rfindNest (t + 1)))
      * fFac ((t + 3) * (t + 3)) (rfindNest (t + 1)) 0
  rw [hsqrt, her, hsz, hfac, show t + 3 + 3 = t + 6 from by omega]
  exact lt_of_le_of_lt hgadget hstrict

theorem bnd_rfindNest_sq_cross (t : Nat) (ht : 2 ≤ t) :
    (t + 3 - 2) * (t + 3 - 1) / 2 + 1
      < Bnd (rfindNest (t + 1)) ((t + 3) * (t + 3)) := by
  have hrR : rankR (rfindNest (t + 1)) = t + 1 := rankR_rfindNest (t + 1)
  have hrP : rankP (rfindNest (t + 1)) = 0 := rankP_rfindNest (t + 1)
  have hsz : codeSize (rfindNest (t + 1)) = t + 2 := codeSize_rfindNest (t + 1)
  have hsqrt : Nat.sqrt ((t + 3) * (t + 3)) = t + 3 := sqrt_mul_self_eq (t + 3)
  have hpow : (t + 4) * (t + 4) ≤ (t + 2) * (t + 4) ^ (t + 1) := by
    have h1 : (t + 4) * (t + 4) ≤ (t + 4) ^ (t + 1) := by
      have h2 : (t + 4) ^ 2 ≤ (t + 4) ^ (t + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rwa [pow_two] at h2
    refine le_trans h1 ?_
    have hpos : 0 < (t + 4) ^ (t + 1) := by positivity
    nlinarith [hpos]
  have hgadget : (t + 3 - 2) * (t + 3 - 1) / 2 + 1 ≤ (t + 4) * (t + 4) := by
    have hX : (t + 3 - 2) * (t + 3 - 1) + 2 ≤ (t + 4) * (t + 4) := by
      have e1 : t + 3 - 2 = t + 1 := by omega
      have e2 : t + 3 - 1 = t + 2 := by omega
      rw [e1, e2]
      nlinarith [Nat.zero_le t, ht]
    omega
  show (t + 3 - 2) * (t + 3 - 1) / 2 + 1
    < codeSize (rfindNest (t + 1))
      * (bfR ((t + 3) * (t + 3))) ^ (rankR (rfindNest (t + 1)))
      * (bfP ((t + 3) * (t + 3))) ^ (rankP (rfindNest (t + 1)))
  simp only [hrR, hrP, hsz, bfR, bfP, hsqrt, pow_zero, Nat.mul_one]
  rw [show t + 3 + 1 = t + 4 from by omega]
  have hstrict : (t + 4) * (t + 4) < (t + 2) * (t + 4) ^ (t + 1) := by
    have h1 : (t + 4) * (t + 4) ≤ (t + 4) ^ (t + 1) := by
      have h2 : (t + 4) ^ 2 ≤ (t + 4) ^ (t + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      rwa [pow_two] at h2
    have h2 : (t + 4) ^ (t + 1) < (t + 2) * (t + 4) ^ (t + 1) :=
      lt_mul_succ _ _ (by positivity)
    exact lt_of_le_of_lt h1 h2
  exact lt_of_le_of_lt hgadget hstrict

/-! ## Product-clock crossing at d = 7 -/

def sqCode2 : OCode :=
  .comp (.pair .succ .succ) (.comp (.pair .succ .succ) .succ)

def crossCode : OCode := .comp (precTower 7) sqCode2

theorem pair_ge_add (x o : Nat) : x * x + x ≤ Nat.pair x o := by
  rw [pair_eq_local]
  split_ifs with hlt
  · have hle : x * x ≤ o * o := Nat.mul_le_mul hlt.le hlt.le
    nlinarith [hle]
  · omega

theorem LB_mono_d_succ : ∀ (d S : Nat), 2 ≤ S → LB d S ≤ LB (d + 1) S := by
  intro d
  induction d with
  | zero =>
    intro S _
    show LB 0 S ≤ (S + 1) + LB 0 (Nat.pair (S - 1) 0)
    simp [LB]
  | succ d ih =>
    intro S hS
    show LB (d + 1) S ≤ (S + 1) + LB (d + 1) (Nat.pair (S - 1) 0)
    have hge : S ≤ Nat.pair (S - 1) 0 := by
      have h1 := pair_ge_add (S - 1) 0
      have h11 : 1 * 1 ≤ (S - 1) * (S - 1) := by
        apply Nat.mul_le_mul <;> omega
      omega
    have hmono := LB_mono (d + 1) hge
    omega

theorem crossCode_size : codeSize crossCode = 25 := by
  simp [crossCode, sqCode2, codeSize, codeSize_precTower]

theorem sqCode2_eval25 :
    OEvalnQ (fun _ => false) 25 sqCode2 0 = some (99, 0) := by
  have hs0 : OEvalnQ (fun _ => false) 25 .succ 0 = some (1, 0) := by
    simp [OEvalnQ]
  have hs1 : OEvalnQ (fun _ => false) 25 .succ 1 = some (2, 0) := by
    have hle : (1 : Nat) ≤ 24 := by norm_num
    simp [OEvalnQ, hle]
  have hs8 : OEvalnQ (fun _ => false) 25 .succ 8 = some (9, 0) := by
    have hle : (8 : Nat) ≤ 24 := by norm_num
    simp [OEvalnQ, hle]
  have hpp22 : Nat.pair 2 2 = 8 := by decide
  have hpp99 : Nat.pair 9 9 = 99 := by decide
  have hpair1 : OEvalnQ (fun _ => false) 25 (.pair .succ .succ) 1 = some (8, 0) := by
    have hle : (1 : Nat) ≤ 24 := by norm_num
    simp [OEvalnQ, hle, hs1]
    exact hpp22
  have hpair8 : OEvalnQ (fun _ => false) 25 (.pair .succ .succ) 8 = some (99, 0) := by
    have hle : (8 : Nat) ≤ 24 := by norm_num
    simp [OEvalnQ, hle, hs8]
    exact hpp99
  have hinner : OEvalnQ (fun _ => false) 25 (.comp (.pair .succ .succ) .succ) 0
      = some (8, 0) := by
    have hle : (0 : Nat) ≤ 24 := by norm_num
    simp [OEvalnQ, hle, hs0, hpair1]
    exact hpp22
  show OEvalnQ (fun _ => false) 25
    (.comp (.pair .succ .succ) (.comp (.pair .succ .succ) .succ)) 0 = some (99, 0)
  have hle : (0 : Nat) ≤ 24 := by norm_num
  simp [OEvalnQ, hle, hinner]
  exact hpp99

theorem crossCode_eval_none :
    OEvalnQ (fun _ => false) 25 crossCode 0 = none := by
  have hprec : OEvalnQ (fun _ => false) 25 (precTower 7) 99 = none := by
    by_contra hcon
    cases hev : OEvalnQ (fun _ => false) 25 (precTower 7) 99 with
    | none => exact hcon hev
    | some p =>
      obtain ⟨y, q⟩ := p
      have hpair99 : Nat.pair 9 9 = 99 := by decide
      have h1 : OEvalnQ (fun _ => false) (24 + 1)
          (.prec .query (precTower 6)) (Nat.pair 9 (8 + 1)) = some (y, q) := by
        rw [← hpair99] at hev
        exact hev
      obtain ⟨i, qi, qz, hrec, hcg⟩ := precTower_succ_components h1
      have hi0 : i = 0 := precTower_eval_zero 7 _ _ _ _ hrec
      rw [hi0] at hcg
      have hguard := eval_succ_guard hcg
      have hval : Nat.pair 9 (Nat.pair 8 0) = 5193 := by decide
      omega
  simp [crossCode, OEvalnQ, sqCode2_eval25, hprec]

theorem prod_cross_hout : out0Val sqCode2 0 (24 + 1) = 99 :=
  (out0Val_spec sqCode2 0 25 99 0 sqCode2_eval25).symm

theorem crossCode_eq : crossCode = .comp (precTower 7) sqCode2 := rfl

theorem prod_cross_comp_eq :
    PhiStep (PhiRec 24) 24 crossCode 0
      = PhiStep (PhiRec 24) 24 sqCode2 0
        + PhiStep (PhiRec 24) 24 (precTower 7) (out0Val sqCode2 0 (24 + 1)) :=
  (congrArg (fun c => PhiStep (PhiRec 24) 24 c 0) crossCode_eq).trans
    (PhiStep_comp (PhiRec 24) 24 (precTower 7) sqCode2 0)

theorem prod_cross_step :
    PhiStep (PhiRec 24) 24 (precTower 7) 99 ≤ PhiRec 25 crossCode 0 :=
  calc PhiStep (PhiRec 24) 24 (precTower 7) 99
      ≤ PhiStep (PhiRec 24) 24 sqCode2 0
        + PhiStep (PhiRec 24) 24 (precTower 7) 99 := Nat.le_add_left _ _
    _ = PhiStep (PhiRec 24) 24 sqCode2 0
        + PhiStep (PhiRec 24) 24 (precTower 7) (out0Val sqCode2 0 (24 + 1)) :=
      congrArg (fun z => PhiStep (PhiRec 24) 24 sqCode2 0
        + PhiStep (PhiRec 24) 24 (precTower 7) z) prod_cross_hout.symm
    _ = PhiRec 25 crossCode 0 :=
      prod_cross_comp_eq.symm.trans (PhiRec_succ 24 crossCode 0).symm

theorem prod_cross_LB :
    LB 7 9 ≤ PhiStep (PhiRec 24) 24 (precTower 7) 99 := by
  have hpair99 : Nat.pair 9 9 = 99 := by decide
  rw [← hpair99]
  exact PhiStep_precTower_ge 7 _ _ 9 9 (by omega)

theorem prod_cross_altLB : altQ 7 < LB 7 9 := by
  have hmono : LB 4 9 ≤ LB 7 9 :=
    le_trans (LB_mono_d_succ 4 9 (by norm_num))
      (le_trans (LB_mono_d_succ 5 9 (by norm_num))
        (LB_mono_d_succ 6 9 (by norm_num)))
  have h2 := LB4_gt 9 (by norm_num)
  have h3 : altQ 7 = 5467 := by decide
  omega

theorem prod_cross_d7_PhiRec : altQ 7 < PhiRec 25 crossCode 0 :=
  lt_of_lt_of_le prod_cross_altLB (le_trans prod_cross_LB prod_cross_step)

theorem altQ7_eq : altQ 7 = 5467 := by decide

theorem crossCode_sqrt25 : Nat.sqrt 25 = 5 := by
  rw [show (25 : Nat) = 5 * 5 from by norm_num]
  exact sqrt_mul_self_eq 5

theorem crossCode_sqrt5 : Nat.sqrt 5 = 2 := by
  have hle : Nat.sqrt 5 < 3 := by
    by_contra h
    push_neg at h
    have h9 := Nat.le_sqrt.mp h
    norm_num at h9
  have hge : 2 ≤ Nat.sqrt 5 := by
    have h1 : Nat.sqrt (2 * 2) ≤ Nat.sqrt 5 :=
      Nat.sqrt_le_sqrt (by norm_num)
    rwa [sqrt_mul_self_eq] at h1
  omega

theorem crossCode_erank : erank crossCode = 7 := by
  show erank (.comp (precTower 7) sqCode2) = 7
  simp only [erank, rank_precTower]
  norm_num [sqCode2, rank]

theorem crossCode_fFac : fFac 25 crossCode 0 = 1 := by
  show fFac 25 (.comp (precTower 7) sqCode2) 0 = 1
  simp [fFac]

theorem crossCode_rankR : rankR crossCode = 0 := by
  show rankR (.comp (precTower 7) sqCode2) = 0
  simp [rankR, rankR_precTower, sqCode2, rankR]

theorem crossCode_rankP : rankP crossCode = 7 := by
  show rankP (.comp (precTower 7) sqCode2) = 7
  simp [rankP, rankP_precTower, sqCode2, rankP]

theorem crossCode_PhiPsi_eq : PhiPsi 25 crossCode 0 = 52428800 := by
  norm_num [PhiPsi, crossCode_size, crossCode_erank, crossCode_fFac,
    crossCode_sqrt25]

theorem crossCode_Bnd_eq : Bnd crossCode 25 = 409600 := by
  norm_num [Bnd, bfR, bfP, crossCode_size, crossCode_rankR, crossCode_rankP,
    crossCode_sqrt25, crossCode_sqrt5]

theorem prod_cross_d7_Phi : altQ 7 < Phi 25 crossCode 0 := by
  have hPsi : altQ 7 < PhiPsi 25 crossCode 0 := by
    rw [crossCode_PhiPsi_eq, altQ7_eq]
    norm_num
  have hBnd : altQ 7 < Bnd crossCode 25 := by
    rw [crossCode_Bnd_eq, altQ7_eq]
    norm_num
  exact lt_min prod_cross_d7_PhiRec (lt_min hPsi hBnd)

theorem prod_cross_d7_tmCost :
    tmCost (fun _ => false) 25 crossCode 0 = (25, 0) := by
  simp [tmCost, crossCode_eval_none]

theorem prod_cross_d7 :
    altQ 7 < Phi 25 crossCode 0
    ∧ tmCost (fun _ => false) 25 crossCode 0 = (25, 0) :=
  ⟨prod_cross_d7_Phi, prod_cross_d7_tmCost⟩

/-! ## Depth-bounded persistence (positive side) -/

theorem three_d_add_four_le_altQ : ∀ d, 1 ≤ d → 3 * d + 4 ≤ altQ d := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    show 3 * (m + 1) + 4 ≤ altQ (m + 1)
    have hrec : altQ (m + 1) = 3 * altQ m + 1 := rfl
    omega

theorem sq1_straight_persistence {c : OCode} {x k : Nat}
    (hst : straightB c = true) (hk : codeSize c + x + 1 = k) (hk4 : 4 ≤ k) :
    Phi (k * k) c x ≤ (k - 2) * (k - 1) / 2 + 1 := by
  have h1 : Phi (k * k) c x ≤ codeSize c :=
    le_trans (Phi_le_PhiRec _ _ _) (PhiRec_straight_le c hst _ _)
  have h2 : codeSize c ≤ k := by omega
  have hg : k ≤ (k - 2) * (k - 1) / 2 + 1 := by
    have hX : 2 * (k - 1) ≤ (k - 2) * (k - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  omega

theorem sq0_straight_persistence {c : OCode} {x k : Nat}
    (hst : straightB c = true) (hk : codeSize c + x = k) (hk6 : 6 ≤ k) :
    Phi (k * k) c x ≤ (k - 3) * (k - 2) / 2 + 1 := by
  have h1 : Phi (k * k) c x ≤ codeSize c :=
    le_trans (Phi_le_PhiRec _ _ _) (PhiRec_straight_le c hst _ _)
  have h2 : codeSize c ≤ k := by omega
  have hg : k ≤ (k - 3) * (k - 2) / 2 + 1 := by
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 6 := ⟨k - 6, by omega⟩
    have e1 : t + 6 - 3 = t + 3 := by omega
    have e2 : t + 6 - 2 = t + 4 := by omega
    rw [e1, e2]
    have hX : 2 * (t + 6) - 2 ≤ (t + 3) * (t + 4) := by
      rw [show (t + 3) * (t + 4) = t * t + 7 * t + 12 from by ring]
      omega
    omega
  omega

theorem prod_straight_persistence {c : OCode} {x d : Nat}
    (hst : straightB c = true) (hrep : codeSize c * (x + 1) = 3 * d + 4)
    (hd : 1 ≤ d) :
    Phi (codeSize c * (x + 1)) c x ≤ altQ d := by
  have h1 : Phi (codeSize c * (x + 1)) c x ≤ codeSize c :=
    le_trans (Phi_le_PhiRec _ _ _) (PhiRec_straight_le c hst _ _)
  have hsz : codeSize c ≤ codeSize c * (x + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 := three_d_add_four_le_altQ d hd
  omega

/-- precChain (collapse def): PhiRec at input 0 is at most 1. -/
def precChain : Nat → OCode
  | 0 => .query
  | d + 1 => .prec (precChain d) .query

theorem PhiRec_precChain_zero : ∀ (d F : Nat), PhiRec F (precChain d) 0 ≤ 1 := by
  intro d
  induction d with
  | zero =>
    intro F
    cases F with
    | zero => simp [PhiRec, precChain]
    | succ F =>
      rw [PhiRec_succ]
      show PhiStep (PhiRec F) F .query 0 ≤ 1
      rw [(PhiStep_leaf _ _ 0).2.2.2.2]
  | succ d ih =>
    intro F
    cases F with
    | zero => simp [PhiRec]
    | succ F =>
      rw [PhiRec_succ]
      show PhiStep (PhiRec F) F (.prec (precChain d) .query) 0 ≤ 1
      rw [PhiStep_prec]
      have hun2 : (0 : Nat).unpair.2 = 0 := rfl
      rw [hun2, if_pos rfl]
      have h1 : (0 : Nat).unpair.1 = 0 := rfl
      rw [h1]
      have := ih (F + 1)
      rw [PhiRec_succ] at this
      exact this

theorem Phi_precChain_zero_le (d F : Nat) : Phi F (precChain d) 0 ≤ 1 :=
  le_trans (Phi_le_PhiRec _ _ _) (PhiRec_precChain_zero d F)

theorem Phi_rfindNest_le (d F x : Nat) : Phi F (rfindNest d) x ≤ 1 :=
  le_trans (Phi_le_PhiRec _ _ _) (PhiRec_rfindNest_le d F x)

/-- Product closed components cross on rfindNest (3d+3):
`PhiPsi` and `Bnd` both exceed `altQ d`, while `Phi <= 1`. -/
theorem psi_rfindNest_prod_cross (d : Nat) (hd : 1 ≤ d) :
    altQ d < PhiPsi (3 * d + 4) (rfindNest (3 * d + 3)) 0 := by
  have her : erank (rfindNest (3 * d + 3)) = 3 * d + 2 := by
    have h := erank_rfindNest (3 * d + 3)
    cases h with
    | inl h => omega
    | inr h => omega
  have hsz : codeSize (rfindNest (3 * d + 3)) = 3 * d + 4 :=
    codeSize_rfindNest (3 * d + 3)
  have hfac : 3 ≤ fFac (3 * d + 4) (rfindNest (3 * d + 3)) 0 := by
    show 3 ≤ fFac (3 * d + 4) (.rfind' (rfindNest (3 * d + 2))) 0
    simp [fFac]
  have hsqrt3 : 3 ≤ Nat.sqrt (3 * d + 4) + 3 := by omega
  have hpow : 3 ^ d ≤ (Nat.sqrt (3 * d + 4) + 3) ^ (3 * d + 2) :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : d ≤ 3 * d + 2))
      (Nat.pow_le_pow_left hsqrt3 _)
  have hge : (3 * d + 4) * 3 ^ d * 3
      ≤ PhiPsi (3 * d + 4) (rfindNest (3 * d + 3)) 0 := by
    show (3 * d + 4) * 3 ^ d * 3
      ≤ codeSize (rfindNest (3 * d + 3))
        * (Nat.sqrt (3 * d + 4) + 3) ^ (erank (rfindNest (3 * d + 3)))
        * fFac (3 * d + 4) (rfindNest (3 * d + 3)) 0
    rw [hsz, her]
    exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl hpow) hfac
  have halt := altQ_eq d
  have h5 : 5 * 3 ^ d ≤ 2 * ((3 * d + 4) * 3 ^ d * 3) := by
    nlinarith [Nat.zero_le (3 ^ d), hd]
  omega

theorem bnd_rfindNest_prod_cross (d : Nat) (hd : 1 ≤ d) :
    altQ d < Bnd (rfindNest (3 * d + 3)) (3 * d + 4) := by
  have hrR : rankR (rfindNest (3 * d + 3)) = 3 * d + 3 := rankR_rfindNest _
  have hrP : rankP (rfindNest (3 * d + 3)) = 0 := rankP_rfindNest _
  have hsz : codeSize (rfindNest (3 * d + 3)) = 3 * d + 4 :=
    codeSize_rfindNest (3 * d + 3)
  have hbf : 2 ≤ bfR (3 * d + 4) := by
    have hpos : 0 < 3 * d + 4 := by omega
    have h1 : 1 ≤ Nat.sqrt (3 * d + 4) :=
      Nat.le_sqrt.mpr (by omega)
    simp [bfR]
    omega
  have hpow : 8 ^ d ≤ (bfR (3 * d + 4)) ^ (3 * d + 3) := by
    have h1 : 8 ^ d = 2 ^ (3 * d) := by
      rw [show (8 : Nat) = 2 ^ 3 from by norm_num, ← pow_mul]
    have h2 : 2 ^ (3 * d) ≤ (bfR (3 * d + 4)) ^ (3 * d) :=
      Nat.pow_le_pow_left hbf _
    have h3 : (bfR (3 * d + 4)) ^ (3 * d) ≤ (bfR (3 * d + 4)) ^ (3 * d + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hge : (3 * d + 4) * 8 ^ d ≤ Bnd (rfindNest (3 * d + 3)) (3 * d + 4) := by
    show (3 * d + 4) * 8 ^ d
      ≤ codeSize (rfindNest (3 * d + 3))
        * (bfR (3 * d + 4)) ^ (rankR (rfindNest (3 * d + 3)))
        * (bfP (3 * d + 4)) ^ (rankP (rfindNest (3 * d + 3)))
    rw [hsz, hrR, hrP]
    simp only [pow_zero, Nat.mul_one]
    exact Nat.mul_le_mul le_rfl hpow
  have halt := altQ_eq d
  have h5 : 5 * 3 ^ d ≤ 2 * ((3 * d + 4) * 8 ^ d) := by
    have h38 : 3 ^ d ≤ 8 ^ d := Nat.pow_le_pow_left (by norm_num) _
    nlinarith [h38, Nat.zero_le (8 ^ d), hd]
  omega

/-! ## Integrated case: pair (replayed from lean/PhiCasePair.lean, commit d0862971, loop phicasepair_01; the duplicate PhiStep_straight_le copy is omitted, the banked theorem of the same name/statement is reused) -/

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

#print axioms PhiStep_pair_sound
#print axioms Phi_pair_sound
#print axioms Phi_pair_sound_tmCost
#print axioms Phi_pair_sound_straight

/-! ## Integrated case: comp (replayed from lean/PhiCaseComp.lean, commit fa77c829, loop_phicasecomp_01: PsiU2/EBT2/EBT3 replay chain + PsiEnv/PhiCompEnv envelope corollary; banked Phi (min-form) NOT redefined; banked precChain/stopIdx reused, copies omitted) -/

theorem out0Val_eq_match (c : OCode) (x F : Nat) :
    out0Val c x F = match OEvalnQ (fun _ => false) F c x with
      | some (y, _) => y
      | none => x := by
  unfold out0Val
  rw [evalB_eq_OEvalnQ (fun _ => false) (F + codeSize c + 1) F c x (by omega)]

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

/-! ## Integrated case: prec (replayed from lean/PhiCasePrec.lean, commit 45fbb867, loop phicaseprec_01: PhiStepP/PhiP snd-gated variant verbatim - rfind clause is same-step PhiStepP (banked PhiStep uses PhiAuxStep (PhiAux F)); banked precChain reused, identical copy omitted; the case-file set_option maxHeartbeats 400000 on eval_empty_le_PhiP_aux is retained verbatim from the standalone case file) -/

theorem le_fst_pair (a b : Nat) : a ≤ Nat.pair a b := by
  rw [show Nat.pair a b = if a < b then b * b + a else a * a + a + b from rfl]
  split_ifs <;> nlinarith [Nat.zero_le a, Nat.zero_le b]

theorem le_snd_pair (a b : Nat) : b ≤ Nat.pair a b := by
  rw [show Nat.pair a b = if a < b then b * b + a else a * a + a + b from rfl]
  split_ifs <;> nlinarith [Nat.zero_le a, Nat.zero_le b]

theorem OEvalnQ_persist_le {G F : Nat} (hGF : G ≤ F) (O : Nat → Bool)
    (c : OCode) (x y q : Nat) (h : OEvalnQ O G c x = some (y, q)) :
    OEvalnQ O F c x = some (y, q) := by
  induction F, hGF using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact OEvalnQ_succ_persist O m c x y q ih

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

#print axioms prec_queries_le_PhiP
#print axioms prec_eval_le_PhiP
#print axioms prec_cf_query_empty
#print axioms prec_cf_query_phiP_bound
#print axioms prec_right_query_phiP_bound
#print axioms PhiP_precChain_zero
#print axioms depth3_phiP_guardmax
#print axioms prec_success_rounds_le_sqrt

/-! ## Integrated case: rfind (replayed from lean/PhiCaseRfind.lean, commit 94e88af9: PhiRfindTerm conditional-on-IH rfind case + queriesEmpty/PhiQ + triangular tests; banked rfindNest/rfindNest_eval_eq/stopIdx_rfindNest_zero/stopIdx_le_sqrt_rfind reused, copies omitted (identical statements); rfind-file OEvalnQ_persist_le renamed _rfind (prec section above carries the explicit-O form); main two-fuel IH discharged at banked Phi in rfind_queries_le_PhiRfindTerm_bankedPhi_discharged, promptform left conditional) -/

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

theorem OEvalnQ_persist_le_rfind {O : Nat → Bool} {F G : Nat} (hFG : F ≤ G)
    (c : OCode) (x y q : Nat)
    (h : OEvalnQ O F c x = some (y, q)) :
    OEvalnQ O G c x = some (y, q) := by
  induction G, hFG using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact OEvalnQ_succ_persist O m c x y q ih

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
    have hevG := OEvalnQ_persist_le_rfind hFG c x y q hev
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


/-- IH discharged at the banked Phi: the two-fuel conditional IH for
`cf` holds for `Phi := fun c x F => Phi F c x` by persistence
(`OEvalnQ_persist_le_rfind`) + banked `eval_empty_le_Phi`. The
promptform above stays conditional (its `Phi`-monotonicity-in-fuel
hypothesis `hmono` is not banked for the min-form Phi). -/
theorem rfind_queries_le_PhiRfindTerm_bankedPhi_discharged (cf : OCode) :
    ∀ x F G : Nat, F ≤ G →
      queriesEmpty F (.rfind' cf) x
        ≤ PhiRfindTerm (fun c x F => Phi F c x) cf x G := by
  apply PhiRfind_sound_of_cf_sound_CONDITIONAL_on_IH
  intro x F G hFG
  cases hev : OEvalnQ (fun _ => false) F cf x with
  | none =>
    rw [queriesEmpty_of_none hev]
    exact Nat.zero_le _
  | some p =>
    obtain ⟨y, q⟩ := p
    have hevG := OEvalnQ_persist_le_rfind hFG cf x y q hev
    rw [queriesEmpty_of_eval hev]
    exact eval_empty_le_Phi G cf x y q hevG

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
#print axioms rfind_queries_le_PhiRfindTerm_bankedPhi_discharged
#print axioms queries_rfind'_rfindNest_le_one

/-! ## Assembly reconciliation (loop_clockfreephi_08): PhiAssembly by cases

The loop_07 blockers were term-shape mismatches between the
integrated case variants and the banked min-form Phi.  ZOOM
decision (recorded in loop_clockfreephi_08): reconcile by
changing the assembly TARGET to a by-cases bound built from the
integrated variants themselves, rather than dialing constants:

* pair: sum of the sub-code assembly bounds (pair split);
* comp: `PhiCompEnv F cf cg x` (integrated envelope corollary);
* prec: `PhiP F (.prec cf cg) x` (integrated PhiP variant);
* rfind': `PhiRfindTerm (fun c x G => PhiAssembly G c x) cf x F`
  (integrated conditional term, instantiated at PhiAssembly;
  its IH is discharged below from the code-induction hypothesis
  + persistence, mirroring the loop_07d discharge at banked Phi).

No comparison PhiP <= PhiRec / PhiCompEnv vs min-form Phi is
claimed: at the prec node the PhiStepP cg-sum is over the actual
`out0Val` arguments whereas PhiAuxStep's prec cg-sum enumerates
`i <= sqrt F` at fixed fst — no pointwise domination either way
in general (loop_08 record); at comp the envelope sum and the
min-form components are incomparable (erank exponent vs envelope
factor).  The assembly below needs neither comparison. -/

/-- The by-cases assembly bound: pair sum, comp envelope, prec
PhiP, rfind' PhiRfindTerm over PhiAssembly itself. -/
def PhiAssembly : Nat → OCode → Nat → Nat
  | _, .zero, _ => 0
  | _, .succ, _ => 0
  | _, .left, _ => 0
  | _, .right, _ => 0
  | _, .query, _ => 1
  | F, .pair cf cg, x => PhiAssembly F cf x + PhiAssembly F cg x
  | F, .comp cf cg, x => PhiCompEnv F cf cg x
  | F, .prec cf cg, x => PhiP F (.prec cf cg) x
  | F, .rfind' cf, x =>
      EBSumOfC (fun k => PhiAssembly F cf (Nat.pair x.unpair.1 (x.unpair.2 + k)))
        (stopIdx cf x F)

theorem PhiAssembly_pair (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiAssembly F (.pair cf cg) x
      = PhiAssembly F cf x + PhiAssembly F cg x := rfl

theorem PhiAssembly_comp (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiAssembly F (.comp cf cg) x = PhiCompEnv F cf cg x := rfl

theorem PhiAssembly_prec (F : Nat) (cf cg : OCode) (x : Nat) :
    PhiAssembly F (.prec cf cg) x = PhiP F (.prec cf cg) x := rfl

theorem PhiAssembly_rfind (F : Nat) (cf : OCode) (x : Nat) :
    PhiAssembly F (.rfind' cf) x
      = PhiRfindTerm (fun c x G => PhiAssembly G c x) cf x F := rfl

/-- Assembly soundness (eval form), by induction on the code
using the integrated case theorems: pair split + IHs, comp
envelope corollary, prec PhiP theorem, rfind' conditional
theorem with the IH discharged from the code IH + persistence. -/
theorem eval_empty_le_PhiAssembly : ∀ (c : OCode) (F x y q : Nat),
    OEvalnQ (fun _ => false) F c x = some (y, q) →
    q ≤ PhiAssembly F c x := by
  intro c
  induction c with
  | zero =>
    intro F x y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Nat.zero_le _
  | succ =>
    intro F x y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Nat.zero_le _
  | left =>
    intro F x y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      exact Nat.zero_le _
  | right =>
    intro F x y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      exact Nat.zero_le _
  | query =>
    intro F x y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      exact le_rfl
  | pair cf cg ihf ihg =>
    intro F x y q h
    cases F with
    | zero => simp [OEvalnQ] at h
    | succ F =>
      obtain ⟨yf, qf, yg, qg, hf, hg, -, rfl, -⟩ :=
        pair_eval_split F cf cg x y q h
      exact Nat.add_le_add (ihf (F + 1) x yf qf hf) (ihg (F + 1) x yg qg hg)
  | comp cf cg _ _ =>
    intro F x y q h
    exact queries_comp_le_PhiCompEnv F cf cg x y q h
  | prec cf cg _ _ =>
    intro F x y q h
    exact prec_eval_le_PhiP cf cg x F y q h
  | rfind' cf ihcf =>
    intro F x y q h
    have hcf : ∀ (z F' G : Nat), F' ≤ G →
        queriesEmpty F' cf z
          ≤ (fun c x G => PhiAssembly G c x) cf z G := by
      intro z F' G hFG
      cases hev : OEvalnQ (fun _ => false) F' cf z with
      | none =>
        rw [queriesEmpty_of_none hev]
        exact Nat.zero_le _
      | some p =>
        obtain ⟨yy, qq⟩ := p
        have hevG := OEvalnQ_persist_le_rfind hFG cf z yy qq hev
        rw [queriesEmpty_of_eval hev]
        exact ihcf G z yy qq hevG
    have hle := PhiRfind_sound_of_cf_sound_CONDITIONAL_on_IH
      (fun c x G => PhiAssembly G c x) cf hcf x F F le_rfl
    rw [PhiAssembly_rfind]
    rwa [queriesEmpty_of_eval h] at hle

/-- Assembly soundness (tmCost form). -/
theorem tmCost_empty_le_PhiAssembly (F : Nat) (c : OCode) (x : Nat) :
    (tmCost (fun _ => false) F c x).2 ≤ PhiAssembly F c x := by
  cases he : OEvalnQ (fun _ => false) F c x with
  | none =>
    simp [tmCost, he]
  | some p =>
    obtain ⟨y, q⟩ := p
    have h1 := eval_empty_le_PhiAssembly c F x y q he
    simp [tmCost, he]
    exact h1

/-! ## Closed-form bound for PhiAssembly (loop_clockfreephi_08): envelope + bound

`PhiAssemblyEnv F c x` is a recursive input envelope dominating
every input at which a sub-bound is evaluated in the PhiAssembly
/ PhiP unfoldings (comp: the cf envelope `max x (vBoundU F cg x)`;
prec: cg inputs `pair fst (pair j (out0Val ..))` with
`j <= snd - 1` and `out0Val <= max (pair fst j) (vBoundU F (.prec cf cg) (pair fst j))`,
`vBoundU` at a prec head being input-independent; rfind': visited
inputs `pair fst (snd + k)`, `k <= stopIdx <= sqrt F`).
`PhiAssemblyBound F c x = codeSize c * 3^F *
(sqrt (Env F c x) + 3)^(rank c + 1) * 3^(rank c)` is the
closed form; the `3^F` factor absorbs the prec prev-fuel term
(three groups each <= Bound/3 at a prec node), the
`(sqrt Env + 3)^(rank + 1)` factor absorbs the prec copy/sum
counts and the rfind' stopIdx count. -/

/-- Recursive envelope dominating all subcall inputs. -/
def PhiAssemblyEnv : Nat → OCode → Nat → Nat
  | F, .zero, x => max F x
  | F, .succ, x => max F x
  | F, .left, x => max F x
  | F, .right, x => max F x
  | F, .query, x => max F x
  | F, .pair cf cg, x =>
      max (PhiAssemblyEnv F cf x) (PhiAssemblyEnv F cg x)
  | F, .comp cf cg, x =>
      max (PhiAssemblyEnv F cg x)
        (PhiAssemblyEnv F cf (max x (vBoundU F cg x)))
  | F, .prec cf cg, x =>
      max (max F x)
        (max (PhiAssemblyEnv F cf x)
          (PhiAssemblyEnv F cg
            (Nat.pair x
              (Nat.pair x
                (max (Nat.pair x x)
                  (max (vBoundU F cf F) (vBoundU F cg F)))))))
  | F, .rfind' cf, x =>
      max F (PhiAssemblyEnv F cf (Nat.pair x (x + Nat.sqrt F)))

/-- The closed-form bound for PhiAssembly (and for PhiP). -/
def PhiAssemblyBound (F : Nat) (c : OCode) (x : Nat) : Nat :=
  codeSize c * 3 ^ F * (Nat.sqrt (PhiAssemblyEnv F c x) + 3) ^ (rank c + 1)
    * 3 ^ (rank c)

theorem fst_le_self (x : Nat) : x.unpair.1 ≤ x := by
  have h := le_fst_pair x.unpair.1 x.unpair.2
  rwa [Nat.pair_unpair] at h

theorem snd_le_self (x : Nat) : x.unpair.2 ≤ x := by
  have h := le_snd_pair x.unpair.1 x.unpair.2
  rwa [Nat.pair_unpair] at h

theorem PhiAssemblyEnv_mono : ∀ (F G : Nat), F ≤ G →
    ∀ (c : OCode) (x y : Nat), x ≤ y →
    PhiAssemblyEnv F c x ≤ PhiAssemblyEnv G c y := by
  intro F G hFG c
  induction c with
  | zero =>
    intro x y hxy
    simp only [PhiAssemblyEnv]
    exact max_le_max hFG hxy
  | succ =>
    intro x y hxy
    simp only [PhiAssemblyEnv]
    exact max_le_max hFG hxy
  | left =>
    intro x y hxy
    simp only [PhiAssemblyEnv]
    exact max_le_max hFG hxy
  | right =>
    intro x y hxy
    simp only [PhiAssemblyEnv]
    exact max_le_max hFG hxy
  | query =>
    intro x y hxy
    simp only [PhiAssemblyEnv]
    exact max_le_max hFG hxy
  | pair cf cg ihf ihg =>
    intro x y hxy
    simp only [PhiAssemblyEnv]
    exact max_le_max (ihf x y hxy) (ihg x y hxy)
  | comp cf cg ihf ihg =>
    intro x y hxy
    simp only [PhiAssemblyEnv]
    refine max_le_max (ihg x y hxy) (ihf _ _ ?_)
    exact max_le_max hxy
      (le_trans (vBoundU_mono_F hFG cg x) (vBoundU_mono G cg hxy))
  | prec cf cg ihf ihg =>
    intro x y hxy
    simp only [PhiAssemblyEnv]
    refine max_le_max (max_le_max hFG hxy) (max_le_max (ihf x y hxy) (ihg _ _ ?_))
    exact pair_mono_local hxy
      (pair_mono_local hxy
        (max_le_max (pair_mono_local hxy hxy)
          (max_le_max (le_trans (vBoundU_mono_F hFG cf F) (vBoundU_mono G cf hFG))
            (le_trans (vBoundU_mono_F hFG cg F) (vBoundU_mono G cg hFG)))))
  | rfind' cf ihf =>
    intro x y hxy
    simp only [PhiAssemblyEnv]
    exact max_le_max hFG
      (ihf _ _ (pair_mono_local hxy
        (Nat.add_le_add hxy (Nat.sqrt_le_sqrt hFG))))

theorem le_PhiAssemblyEnv : ∀ (F : Nat) (c : OCode) (x : Nat),
    max F x ≤ PhiAssemblyEnv F c x := by
  intro F c
  induction c with
  | zero => intro x; exact le_rfl
  | succ => intro x; exact le_rfl
  | left => intro x; exact le_rfl
  | right => intro x; exact le_rfl
  | query => intro x; exact le_rfl
  | pair cf cg ihf ihg =>
    intro x
    simp only [PhiAssemblyEnv]
    exact le_trans (ihf x) (Nat.le_max_left _ _)
  | comp cf cg ihf ihg =>
    intro x
    simp only [PhiAssemblyEnv]
    exact le_trans (ihg x) (Nat.le_max_left _ _)
  | prec cf cg _ _ =>
    intro x
    simp only [PhiAssemblyEnv]
    exact Nat.le_max_left _ _
  | rfind' cf ihf =>
    intro x
    simp only [PhiAssemblyEnv]
    refine max_le_max le_rfl ?_
    exact le_trans (le_fst_pair x _) (le_trans (Nat.le_max_right _ _) (ihf _))

theorem pow3_le_of_le {a b : Nat} (h : a ≤ b) : 3 ^ a ≤ 3 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

theorem sqrt_add3_pow_le {a b m n : Nat} (hab : a ≤ b) (hmn : m ≤ n) :
    (Nat.sqrt a + 3) ^ m ≤ (Nat.sqrt b + 3) ^ n :=
  le_trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.sqrt_le_sqrt hab) 3) m)
    (Nat.pow_le_pow_right (by omega) hmn)

theorem PhiAssemblyBound_mono {F G : Nat} (hFG : F ≤ G)
    {c : OCode} {x y : Nat} (hxy : x ≤ y) :
    PhiAssemblyBound F c x ≤ PhiAssemblyBound G c y := by
  unfold PhiAssemblyBound
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
    (pow3_le_of_le hFG))
    (sqrt_add3_pow_le (PhiAssemblyEnv_mono F G hFG c x y hxy) le_rfl))
    le_rfl

/-- Sub-code bound dominated by the parent bound (same fuel). -/
theorem PhiAssemblyBound_le_parent {F : Nat} {c d : OCode} {z x : Nat}
    (hsize : codeSize c ≤ codeSize d)
    (henv : PhiAssemblyEnv F c z ≤ PhiAssemblyEnv F d x)
    (hrank : rank c ≤ rank d) :
    PhiAssemblyBound F c z ≤ PhiAssemblyBound F d x := by
  unfold PhiAssemblyBound
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hsize le_rfl)
    (sqrt_add3_pow_le henv (Nat.add_le_add_right hrank 1)))
    (pow3_le_of_le hrank)

/-- Sub-code bound with the parent envelope but own size/rank. -/
theorem PhiAssemblyBound_le_loose {F : Nat} {c d : OCode} {z x : Nat}
    (henv : PhiAssemblyEnv F c z ≤ PhiAssemblyEnv F d x) :
    PhiAssemblyBound F c z
      ≤ codeSize c * 3 ^ F
        * (Nat.sqrt (PhiAssemblyEnv F d x) + 3) ^ (rank c + 1)
        * 3 ^ (rank c) := by
  unfold PhiAssemblyBound
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl le_rfl)
    (sqrt_add3_pow_le henv le_rfl)) le_rfl

/-- One fuel step buys a factor 3 (prec prev-fuel term). -/
theorem three_mul_PhiAssemblyBound_le_succ {F : Nat} {c : OCode}
    {z x : Nat}
    (henv : PhiAssemblyEnv F c z ≤ PhiAssemblyEnv (F + 1) c x) :
    3 * PhiAssemblyBound F c z ≤ PhiAssemblyBound (F + 1) c x := by
  unfold PhiAssemblyBound
  calc 3 * (codeSize c * 3 ^ F
        * (Nat.sqrt (PhiAssemblyEnv F c z) + 3) ^ (rank c + 1)
        * 3 ^ (rank c))
      = codeSize c * 3 ^ (F + 1)
        * (Nat.sqrt (PhiAssemblyEnv F c z) + 3) ^ (rank c + 1)
        * 3 ^ (rank c) := by rw [pow_succ]; ring
    _ ≤ codeSize c * 3 ^ (F + 1)
        * (Nat.sqrt (PhiAssemblyEnv (F + 1) c x) + 3) ^ (rank c + 1)
        * 3 ^ (rank c) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl le_rfl)
        (sqrt_add3_pow_le henv le_rfl)) le_rfl

#print axioms vBoundU_mono_F
#print axioms PhiAssemblyEnv_mono
#print axioms le_PhiAssemblyEnv
#print axioms three_mul_PhiAssemblyBound_le_succ


theorem one_le_PhiAssemblyBound (F : Nat) (c : OCode) (x : Nat) :
    1 ≤ PhiAssemblyBound F c x := by
  unfold PhiAssemblyBound
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (codeSize_pos c)
    (Nat.pow_pos (show (0 : Nat) < 3 by norm_num)))
    (Nat.pow_pos (show (0 : Nat) < Nat.sqrt (PhiAssemblyEnv F c x) + 3 by omega)))
    (Nat.pow_pos (show (0 : Nat) < 3 by norm_num))

/-- Closed-form bound for the PhiP variant, by fuel induction
(outer) + code induction (inner): the prec prev-fuel term is
absorbed by the `3^F` factor (three groups each <= Bound/3),
the rfind' sum by the stopIdx <= sqrt count absorbed into the
rank exponent. -/
theorem PhiP_le_PhiAssemblyBound : ∀ (F : Nat) (c : OCode) (x : Nat),
    PhiP F c x ≤ PhiAssemblyBound F c x := by
  intro F
  induction F with
  | zero =>
    intro c x
    exact Nat.zero_le _
  | succ F ihF =>
    intro c x
    induction c generalizing x with
    | zero =>
      rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).1]
      exact Nat.zero_le _
    | succ =>
      rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).2.1]
      exact Nat.zero_le _
    | left =>
      rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).2.2.1]
      exact Nat.zero_le _
    | right =>
      rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).2.2.2.1]
      exact Nat.zero_le _
    | query =>
      rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).2.2.2.2]
      exact one_le_PhiAssemblyBound _ _ _
    | pair cf cg ihf ihg =>
      rw [PhiP_succ, PhiStepP_pair, ← PhiP_succ F cf x, ← PhiP_succ F cg x]
      have hbc : PhiAssemblyBound (F + 1) cf x
          ≤ codeSize cf * (3 ^ (F + 1)
            * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
              ^ (rank (.pair cf cg) + 1)
            * 3 ^ (rank (.pair cf cg))) := by
        refine le_trans (PhiAssemblyBound_le_loose (d := .pair cf cg) (x := x) (z := x) ?_) ?_
        · simp only [PhiAssemblyEnv]; exact Nat.le_max_left _ _
        · have hP : (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
              ^ (rank cf + 1)
              ≤ (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                ^ (rank (.pair cf cg) + 1) :=
            Nat.pow_le_pow_right (by omega)
              (by simp only [rank]; omega)
          have hR : 3 ^ (rank cf) ≤ 3 ^ (rank (.pair cf cg)) :=
            pow3_le_of_le (by simp only [rank]; exact Nat.le_max_left _ _)
          calc codeSize cf * 3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                  ^ (rank cf + 1) * 3 ^ (rank cf)
              ≤ codeSize cf * 3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                  ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg)) :=
              Nat.mul_le_mul (Nat.mul_le_mul le_rfl hP) hR
            _ = codeSize cf * (3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                  ^ (rank (.pair cf cg) + 1)
                * 3 ^ (rank (.pair cf cg))) := by ring
      have hbg : PhiAssemblyBound (F + 1) cg x
          ≤ codeSize cg * (3 ^ (F + 1)
            * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
              ^ (rank (.pair cf cg) + 1)
            * 3 ^ (rank (.pair cf cg))) := by
        refine le_trans (PhiAssemblyBound_le_loose (d := .pair cf cg) (x := x) (z := x) ?_) ?_
        · simp only [PhiAssemblyEnv]; exact Nat.le_max_right _ _
        · have hP : (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
              ^ (rank cg + 1)
              ≤ (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                ^ (rank (.pair cf cg) + 1) :=
            Nat.pow_le_pow_right (by omega)
              (by simp only [rank]; omega)
          have hR : 3 ^ (rank cg) ≤ 3 ^ (rank (.pair cf cg)) :=
            pow3_le_of_le (by simp only [rank]; exact Nat.le_max_right _ _)
          calc codeSize cg * 3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                  ^ (rank cg + 1) * 3 ^ (rank cg)
              ≤ codeSize cg * 3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                  ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg)) :=
              Nat.mul_le_mul (Nat.mul_le_mul le_rfl hP) hR
            _ = codeSize cg * (3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                  ^ (rank (.pair cf cg) + 1)
                * 3 ^ (rank (.pair cf cg))) := by ring
      calc PhiP (F + 1) cf x + PhiP (F + 1) cg x
          ≤ codeSize cf * (3 ^ (F + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg)))
            + codeSize cg * (3 ^ (F + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg))) :=
          Nat.add_le_add (le_trans (ihf x) hbc) (le_trans (ihg x) hbg)
        _ = (codeSize cf + codeSize cg) * (3 ^ (F + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg))) := by ring
        _ ≤ codeSize (.pair cf cg) * (3 ^ (F + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg))) :=
          Nat.mul_le_mul_right _ (by simp only [codeSize]; omega)
        _ = PhiAssemblyBound (F + 1) (.pair cf cg) x := by
          unfold PhiAssemblyBound; ring
    | comp cf cg ihf ihg =>
      rw [PhiP_succ, PhiStepP_comp, ← PhiP_succ F cg x,
        ← PhiP_succ F cf (out0Val cg x (F + 1))]
      have hout : out0Val cg x (F + 1) ≤ max x (vBoundU (F + 1) cg x) :=
        out0Val_le_max_vBoundU cg x (F + 1)
      have hbc : PhiAssemblyBound (F + 1) cg x
          ≤ codeSize cg * (3 ^ (F + 1)
            * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1)
            * 3 ^ (rank (.comp cf cg))) := by
        refine le_trans (PhiAssemblyBound_le_loose (d := .comp cf cg) (x := x) (z := x) ?_) ?_
        · simp only [PhiAssemblyEnv]; exact Nat.le_max_left _ _
        · have hP : (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
              ^ (rank cg + 1)
              ≤ (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                ^ (rank (.comp cf cg) + 1) :=
            Nat.pow_le_pow_right (by omega)
              (by simp only [rank]; omega)
          have hR : 3 ^ (rank cg) ≤ 3 ^ (rank (.comp cf cg)) :=
            pow3_le_of_le (by simp only [rank]; exact Nat.le_max_right _ _)
          calc codeSize cg * 3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                  ^ (rank cg + 1) * 3 ^ (rank cg)
              ≤ codeSize cg * 3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg)) :=
              Nat.mul_le_mul (Nat.mul_le_mul le_rfl hP) hR
            _ = codeSize cg * (3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1)
                * 3 ^ (rank (.comp cf cg))) := by ring
      have hbf : PhiAssemblyBound (F + 1) cf (out0Val cg x (F + 1))
          ≤ codeSize cf * (3 ^ (F + 1)
            * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1)
            * 3 ^ (rank (.comp cf cg))) := by
        refine le_trans (PhiAssemblyBound_le_loose (d := .comp cf cg) (x := x) (z := out0Val cg x (F + 1)) ?_) ?_
        · refine le_trans
            (PhiAssemblyEnv_mono (F + 1) (F + 1) le_rfl cf _ _ hout) ?_
          simp only [PhiAssemblyEnv]; exact Nat.le_max_right _ _
        · have hP : (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
              ^ (rank cf + 1)
              ≤ (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                ^ (rank (.comp cf cg) + 1) :=
            Nat.pow_le_pow_right (by omega)
              (by simp only [rank]; omega)
          have hR : 3 ^ (rank cf) ≤ 3 ^ (rank (.comp cf cg)) :=
            pow3_le_of_le (by simp only [rank]; exact Nat.le_max_left _ _)
          calc codeSize cf * 3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                  ^ (rank cf + 1) * 3 ^ (rank cf)
              ≤ codeSize cf * 3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg)) :=
              Nat.mul_le_mul (Nat.mul_le_mul le_rfl hP) hR
            _ = codeSize cf * (3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1)
                * 3 ^ (rank (.comp cf cg))) := by ring
      calc PhiP (F + 1) cg x + PhiP (F + 1) cf (out0Val cg x (F + 1))
          ≤ codeSize cg * (3 ^ (F + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg)))
            + codeSize cf * (3 ^ (F + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) :=
          Nat.add_le_add (le_trans (ihg x) hbc)
            (le_trans (ihf (out0Val cg x (F + 1))) hbf)
        _ = (codeSize cg + codeSize cf) * (3 ^ (F + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) := by ring
        _ ≤ codeSize (.comp cf cg) * (3 ^ (F + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) :=
          Nat.mul_le_mul_right _ (by simp only [codeSize]; omega)
        _ = PhiAssemblyBound (F + 1) (.comp cf cg) x := by
          unfold PhiAssemblyBound; ring
    | prec cf cg ihf ihg =>
      rw [PhiP_succ, PhiP_prec_eq]
      by_cases hsnd : x.unpair.2 = 0
      · rw [if_pos hsnd, ← PhiP_succ F cf x.unpair.1]
        refine le_trans (ihf x.unpair.1) ?_
        refine PhiAssemblyBound_le_parent (by simp only [codeSize]; omega) ?_ ?_
        · refine le_trans
            (PhiAssemblyEnv_mono (F + 1) (F + 1) le_rfl cf _ x (fst_le_self x)) ?_
          simp only [PhiAssemblyEnv]
          exact le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        · simp only [rank]
          have h := Nat.le_max_left (rank cf) (rank cg)
          omega
      · rw [if_neg hsnd]
        have hfun : (fun j => PhiStepP (PhiP F) F cg
              (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
            = (fun j => PhiP (F + 1) cg
              (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F)))) :=
          funext fun j => (PhiP_succ F cg _).symm
        rw [hfun, ← PhiP_succ F cf x.unpair.1]
        have hsnd1 : x.unpair.2 + 1
            ≤ Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3 := by
          have h1 := snd_unpair_le_sqrt x
          have h2 : x ≤ PhiAssemblyEnv (F + 1) (.prec cf cg) x :=
            le_trans (Nat.le_max_right _ _)
              (le_PhiAssemblyEnv (F + 1) (.prec cf cg) x)
          have h3 := Nat.sqrt_le_sqrt h2
          omega
        have hcfb : PhiP (F + 1) cf x.unpair.1
            ≤ codeSize cf * 3 ^ (F + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                ^ (rank cf + 1) * 3 ^ (rank cf) := by
          refine le_trans (ihf x.unpair.1) (PhiAssemblyBound_le_loose (d := .prec cf cg) (x := x) (z := x.unpair.1) ?_)
          refine le_trans
            (PhiAssemblyEnv_mono (F + 1) (F + 1) le_rfl cf _ x (fst_le_self x)) ?_
          simp only [PhiAssemblyEnv]
          exact le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        have e1 : (3 : Nat) ^ (rank cf + 1) = 3 ^ (rank cf) * 3 :=
          pow_succ 3 (rank cf)
        have e2 : (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
              ^ (rank cf + 2)
            = (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
              ^ (rank cf + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3) := by
          rw [show rank cf + 2 = (rank cf + 1) + 1 from by omega]
          exact pow_succ _ _
        have hg1 : 3 * ((x.unpair.2 + 1) * PhiP (F + 1) cf x.unpair.1)
            ≤ PhiAssemblyBound (F + 1) (.prec cf cg) x := by
          calc 3 * ((x.unpair.2 + 1) * PhiP (F + 1) cf x.unpair.1)
              ≤ 3 * ((Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                * (codeSize cf * 3 ^ (F + 1)
                  * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                    ^ (rank cf + 1) * 3 ^ (rank cf))) :=
                Nat.mul_le_mul_left 3 (Nat.mul_le_mul hsnd1 hcfb)
            _ = codeSize cf * 3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  ^ (rank cf + 2) * 3 ^ (rank cf + 1) := by
                rw [e1, e2]; ring
            _ ≤ PhiAssemblyBound (F + 1) (.prec cf cg) x := by
                unfold PhiAssemblyBound
                have hr1 : rank cf + 2 ≤ rank (.prec cf cg) + 1 := by
                  simp only [rank]
                  have h := Nat.le_max_left (rank cf) (rank cg)
                  omega
                have hr2 : rank cf + 1 ≤ rank (.prec cf cg) := by
                  simp only [rank]
                  have h := Nat.le_max_left (rank cf) (rank cg)
                  omega
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (by simp only [codeSize]; omega) le_rfl)
                  (Nat.pow_le_pow_right (by omega) hr1)) (pow3_le_of_le hr2)
        have hterm : ∀ j, j ≤ x.unpair.2 - 1 →
            PhiP (F + 1) cg
              (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F)))
            ≤ codeSize cg * 3 ^ (F + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                ^ (rank cg + 1) * 3 ^ (rank cg) := by
          intro j hj
          refine le_trans (ihg _) (PhiAssemblyBound_le_loose (d := .prec cf cg) (x := x) (z := Nat.pair x.unpair.1 (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))) ?_)
          refine le_trans (PhiAssemblyEnv_mono (F + 1) (F + 1) le_rfl cg _
            (Nat.pair x (Nat.pair x
              (max (Nat.pair x x)
                (max (vBoundU (F + 1) cf (F + 1)) (vBoundU (F + 1) cg (F + 1)))))) ?_) ?_
          · have hjx : j ≤ x :=
              le_trans (le_trans hj (Nat.sub_le _ _)) (snd_le_self x)
            have hout := out0Val_le_max_vBoundU (.prec cf cg)
              (Nat.pair x.unpair.1 j) F
            have hout2 : out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F
                ≤ max (Nat.pair x x)
                  (max (vBoundU (F + 1) cf (F + 1)) (vBoundU (F + 1) cg (F + 1))) := by
              refine le_trans hout ?_
              simp only [vBoundU]
              exact max_le_max (pair_mono_local (fst_le_self x) hjx)
                (max_le_max
                  (le_trans (vBoundU_mono_F (Nat.le_succ F) cf F)
                    (vBoundU_mono (F + 1) cf (Nat.le_succ F)))
                  (le_trans (vBoundU_mono_F (Nat.le_succ F) cg F)
                    (vBoundU_mono (F + 1) cg (Nat.le_succ F))))
            exact pair_mono_local (fst_le_self x)
              (pair_mono_local hjx hout2)
          · simp only [PhiAssemblyEnv]
            exact le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        have e1g : (3 : Nat) ^ (rank cg + 1) = 3 ^ (rank cg) * 3 :=
          pow_succ 3 (rank cg)
        have e2g : (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
              ^ (rank cg + 2)
            = (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
              ^ (rank cg + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3) := by
          rw [show rank cg + 2 = (rank cg + 1) + 1 from by omega]
          exact pow_succ _ _
        have hg2 : 3 * EBSumOfC (fun j => PhiP (F + 1) cg
              (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
              (x.unpair.2 - 1)
            ≤ PhiAssemblyBound (F + 1) (.prec cf cg) x := by
          have hcnt : x.unpair.2 - 1 + 1
              ≤ Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3 := by
            have h1 := snd_unpair_le_sqrt x
            have h2 : x ≤ PhiAssemblyEnv (F + 1) (.prec cf cg) x :=
              le_trans (Nat.le_max_right _ _)
                (le_PhiAssemblyEnv (F + 1) (.prec cf cg) x)
            have h3 := Nat.sqrt_le_sqrt h2
            omega
          calc 3 * EBSumOfC (fun j => PhiP (F + 1) cg
                (Nat.pair x.unpair.1
                  (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
                (x.unpair.2 - 1)
              ≤ 3 * ((x.unpair.2 - 1 + 1)
                * (codeSize cg * 3 ^ (F + 1)
                  * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                    ^ (rank cg + 1) * 3 ^ (rank cg))) :=
              Nat.mul_le_mul_left 3 (EBSumOfC_le hterm)
            _ ≤ 3 * ((Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                * (codeSize cg * 3 ^ (F + 1)
                  * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                    ^ (rank cg + 1) * 3 ^ (rank cg))) :=
              Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hcnt)
            _ = codeSize cg * 3 ^ (F + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  ^ (rank cg + 2) * 3 ^ (rank cg + 1) := by
                rw [e1g, e2g]; ring
            _ ≤ PhiAssemblyBound (F + 1) (.prec cf cg) x := by
                unfold PhiAssemblyBound
                have hr1 : rank cg + 2 ≤ rank (.prec cf cg) + 1 := by
                  simp only [rank]
                  have h := Nat.le_max_right (rank cf) (rank cg)
                  omega
                have hr2 : rank cg + 1 ≤ rank (.prec cf cg) := by
                  simp only [rank]
                  have h := Nat.le_max_right (rank cf) (rank cg)
                  omega
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                  (by simp only [codeSize]; omega) le_rfl)
                  (Nat.pow_le_pow_right (by omega) hr1)) (pow3_le_of_le hr2)
        have hg3 : 3 * PhiP F (.prec cf cg)
              (Nat.pair x.unpair.1 (x.unpair.2 - 1))
            ≤ PhiAssemblyBound (F + 1) (.prec cf cg) x :=
          le_trans (Nat.mul_le_mul_left 3
            (ihF (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))))
            (three_mul_PhiAssemblyBound_le_succ
              (PhiAssemblyEnv_mono F (F + 1) (Nat.le_succ F) (.prec cf cg) _ x
                (by
                  have hpr : Nat.pair x.unpair.1 (x.unpair.2 - 1) ≤ x := by
                    have h1 : Nat.pair x.unpair.1 (x.unpair.2 - 1)
                        ≤ Nat.pair x.unpair.1 x.unpair.2 :=
                      pair_mono_local le_rfl (Nat.sub_le _ _)
                    rwa [Nat.pair_unpair] at h1
                  exact hpr)))
        omega
    | rfind' cf ihcf =>
      rw [PhiP_succ, PhiStepP_rfind]
      have hfun : (fun k => PhiStepP (PhiP F) F cf
            (Nat.pair x.unpair.1 (x.unpair.2 + k)))
          = (fun k => PhiP (F + 1) cf (Nat.pair x.unpair.1 (x.unpair.2 + k))) :=
        funext fun k => (PhiP_succ F cf _).symm
      rw [hfun]
      have hterm : ∀ k, k ≤ stopIdx cf x (F + 1) →
          PhiP (F + 1) cf (Nat.pair x.unpair.1 (x.unpair.2 + k))
          ≤ codeSize cf * 3 ^ (F + 1)
            * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3)
              ^ (rank cf + 1) * 3 ^ (rank cf) := by
        intro k hk
        refine le_trans (ihcf _) (PhiAssemblyBound_le_loose (d := .rfind' cf) (x := x) (z := Nat.pair x.unpair.1 (x.unpair.2 + k)) ?_)
        refine le_trans (PhiAssemblyEnv_mono (F + 1) (F + 1) le_rfl cf _
          (Nat.pair x (x + Nat.sqrt (F + 1))) ?_) ?_
        · have hstop : stopIdx cf x (F + 1) ≤ Nat.sqrt (F + 1) :=
            stopIdx_le_sqrt_rfind cf x (F + 1)
          have hsnd := snd_unpair_le_sqrt x
          have hsx : Nat.sqrt x ≤ x := Nat.sqrt_le_self x
          exact pair_mono_local (fst_le_self x) (by omega)
        · simp only [PhiAssemblyEnv]
          exact Nat.le_max_right _ _
      have e1 : (3 : Nat) ^ (rank cf + 1) = 3 ^ (rank cf) * 3 :=
        pow_succ 3 (rank cf)
      have e2 : (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3)
            ^ (rank cf + 2)
          = (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3)
            ^ (rank cf + 1)
            * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3) := by
        rw [show rank cf + 2 = (rank cf + 1) + 1 from by omega]
        exact pow_succ _ _
      have hcnt : stopIdx cf x (F + 1) + 1
          ≤ Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3 := by
        have h1 := stopIdx_le_sqrt_rfind cf x (F + 1)
        have h2 : F + 1 ≤ PhiAssemblyEnv (F + 1) (.rfind' cf) x :=
          le_trans (Nat.le_max_left _ _)
            (le_PhiAssemblyEnv (F + 1) (.rfind' cf) x)
        have h3 := Nat.sqrt_le_sqrt h2
        omega
      calc EBSumOfC (fun k => PhiP (F + 1) cf
              (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x (F + 1))
          ≤ (stopIdx cf x (F + 1) + 1)
            * (codeSize cf * 3 ^ (F + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3)
                ^ (rank cf + 1) * 3 ^ (rank cf)) :=
          EBSumOfC_le hterm
        _ ≤ (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3)
            * (codeSize cf * 3 ^ (F + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3)
                ^ (rank cf + 1) * 3 ^ (rank cf)) :=
          Nat.mul_le_mul_right _ hcnt
        _ = codeSize cf * 3 ^ (F + 1)
            * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3)
              ^ (rank cf + 2) * 3 ^ (rank cf) := by
          rw [e2]; ring
        _ ≤ PhiAssemblyBound (F + 1) (.rfind' cf) x := by
          unfold PhiAssemblyBound
          have hr1 : rank cf + 2 ≤ rank (.rfind' cf) + 1 := by
            simp only [rank]; omega
          have hr2 : rank cf ≤ rank (.rfind' cf) := by
            simp only [rank]; omega
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (by simp only [codeSize]; omega) le_rfl)
            (Nat.pow_le_pow_right (by omega) hr1)) (pow3_le_of_le hr2)

#print axioms PhiP_le_PhiAssemblyBound


/-- Closed-form bound for the assembly target, by code induction:
pair by the subcode bounds, comp by the PsiEnv envelope terms,
prec by `PhiP_le_PhiAssemblyBound`, rfind' by the stopIdx count
absorbed into the rank exponent. -/
theorem PhiAssembly_le_PhiAssemblyBound : ∀ (c : OCode) (F x : Nat),
    PhiAssembly F c x ≤ PhiAssemblyBound F c x := by
  intro c
  induction c with
  | zero =>
    intro F x
    exact Nat.zero_le _
  | succ =>
    intro F x
    exact Nat.zero_le _
  | left =>
    intro F x
    exact Nat.zero_le _
  | right =>
    intro F x
    exact Nat.zero_le _
  | query =>
    intro F x
    exact one_le_PhiAssemblyBound _ _ _
  | pair cf cg ihf ihg =>
    intro F x
    rw [PhiAssembly_pair]
    have hbc : PhiAssemblyBound F cf x
        ≤ codeSize cf * (3 ^ F
          * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
            ^ (rank (.pair cf cg) + 1)
          * 3 ^ (rank (.pair cf cg))) := by
      refine le_trans (PhiAssemblyBound_le_loose
        (d := .pair cf cg) (x := x) (z := x) ?_) ?_
      · simp only [PhiAssemblyEnv]; exact Nat.le_max_left _ _
      · have hP : (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
            ^ (rank cf + 1)
            ≤ (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
              ^ (rank (.pair cf cg) + 1) :=
          Nat.pow_le_pow_right (by omega)
            (by simp only [rank]; omega)
        have hR : 3 ^ (rank cf) ≤ 3 ^ (rank (.pair cf cg)) :=
          pow3_le_of_le (by simp only [rank]; exact Nat.le_max_left _ _)
        calc codeSize cf * 3 ^ F
              * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
                ^ (rank cf + 1) * 3 ^ (rank cf)
            ≤ codeSize cf * 3 ^ F
              * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
                ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg)) :=
            Nat.mul_le_mul (Nat.mul_le_mul le_rfl hP) hR
          _ = codeSize cf * (3 ^ F
              * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
                ^ (rank (.pair cf cg) + 1)
              * 3 ^ (rank (.pair cf cg))) := by ring
    have hbg : PhiAssemblyBound F cg x
        ≤ codeSize cg * (3 ^ F
          * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
            ^ (rank (.pair cf cg) + 1)
          * 3 ^ (rank (.pair cf cg))) := by
      refine le_trans (PhiAssemblyBound_le_loose
        (d := .pair cf cg) (x := x) (z := x) ?_) ?_
      · simp only [PhiAssemblyEnv]; exact Nat.le_max_right _ _
      · have hP : (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
            ^ (rank cg + 1)
            ≤ (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
              ^ (rank (.pair cf cg) + 1) :=
          Nat.pow_le_pow_right (by omega)
            (by simp only [rank]; omega)
        have hR : 3 ^ (rank cg) ≤ 3 ^ (rank (.pair cf cg)) :=
          pow3_le_of_le (by simp only [rank]; exact Nat.le_max_right _ _)
        calc codeSize cg * 3 ^ F
              * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
                ^ (rank cg + 1) * 3 ^ (rank cg)
            ≤ codeSize cg * 3 ^ F
              * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
                ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg)) :=
            Nat.mul_le_mul (Nat.mul_le_mul le_rfl hP) hR
          _ = codeSize cg * (3 ^ F
              * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
                ^ (rank (.pair cf cg) + 1)
              * 3 ^ (rank (.pair cf cg))) := by ring
    calc PhiAssembly F cf x + PhiAssembly F cg x
        ≤ codeSize cf * (3 ^ F
            * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
              ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg)))
          + codeSize cg * (3 ^ F
            * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
              ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg))) :=
        Nat.add_le_add (le_trans (ihf F x) hbc) (le_trans (ihg F x) hbg)
      _ = (codeSize cf + codeSize cg) * (3 ^ F
            * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
              ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg))) := by ring
      _ ≤ codeSize (.pair cf cg) * (3 ^ F
            * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
              ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg))) :=
        Nat.mul_le_mul_right _ (by simp only [codeSize]; omega)
      _ = PhiAssemblyBound F (.pair cf cg) x := by
        unfold PhiAssemblyBound; ring
  | comp cf cg _ _ =>
    intro F x
    rw [PhiAssembly_comp, PhiCompEnv_eq]
    have hEnvCg : PhiAssemblyEnv F cg x
        ≤ PhiAssemblyEnv F (.comp cf cg) x := by
      simp only [PhiAssemblyEnv]; exact Nat.le_max_left _ _
    have hEnvCf : PhiAssemblyEnv F cf (max x (vBoundU F cg x))
        ≤ PhiAssemblyEnv F (.comp cf cg) x := by
      simp only [PhiAssemblyEnv]; exact Nat.le_max_right _ _
    have hFle : F ≤ PhiAssemblyEnv F (.comp cf cg) x :=
      le_trans (Nat.le_max_left _ _) (le_PhiAssemblyEnv F (.comp cf cg) x)
    have hcg : PsiEnv F cg x
        ≤ codeSize cg * (3 ^ F
          * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
            ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) := by
      have h1 : (Nat.sqrt F + 3) ^ (erank cg)
          ≤ (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
            ^ (rank (.comp cf cg)) :=
        le_trans (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.sqrt_le_sqrt hFle) 3) _)
          (Nat.pow_le_pow_right (by omega)
            (le_trans (erank_le_rank cg)
              (by simp only [rank]; exact Nat.le_max_right _ _)))
      have h2 : Nat.sqrt (max F x) + 3
          ≤ Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3 :=
        Nat.add_le_add_right (Nat.sqrt_le_sqrt
          (le_trans (le_PhiAssemblyEnv F cg x) hEnvCg)) 3
      calc PsiEnv F cg x
          = (codeSize cg * (Nat.sqrt F + 3) ^ (erank cg))
            * (Nat.sqrt (max F x) + 3) := rfl
        _ ≤ (codeSize cg
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg)))
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
        _ = codeSize cg
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) := by
            rw [pow_succ]; ring
        _ ≤ codeSize cg * (3 ^ F
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) := by
            refine Nat.mul_le_mul_left _ ?_
            calc (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1)
                ≤ 3 ^ F * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1) :=
                Nat.le_mul_of_pos_left _
                  (Nat.pow_pos (show (0 : Nat) < 3 by norm_num))
              _ ≤ 3 ^ F * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg)) :=
                Nat.le_mul_of_pos_right _
                  (Nat.pow_pos (show (0 : Nat) < 3 by norm_num))
    have hcf : PsiEnv F cf (max x (vBoundU F cg x))
        ≤ codeSize cf * (3 ^ F
          * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
            ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) := by
      have h1 : (Nat.sqrt F + 3) ^ (erank cf)
          ≤ (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
            ^ (rank (.comp cf cg)) :=
        le_trans (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.sqrt_le_sqrt hFle) 3) _)
          (Nat.pow_le_pow_right (by omega)
            (le_trans (erank_le_rank cf)
              (by simp only [rank]; exact Nat.le_max_left _ _)))
      have h2 : Nat.sqrt (max F (max x (vBoundU F cg x))) + 3
          ≤ Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3 :=
        Nat.add_le_add_right (Nat.sqrt_le_sqrt
          (le_trans (le_PhiAssemblyEnv F cf _) hEnvCf)) 3
      calc PsiEnv F cf (max x (vBoundU F cg x))
          = (codeSize cf * (Nat.sqrt F + 3) ^ (erank cf))
            * (Nat.sqrt (max F (max x (vBoundU F cg x))) + 3) := rfl
        _ ≤ (codeSize cf
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg)))
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
        _ = codeSize cf
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) := by
            rw [pow_succ]; ring
        _ ≤ codeSize cf * (3 ^ F
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) := by
            refine Nat.mul_le_mul_left _ ?_
            calc (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1)
                ≤ 3 ^ F * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1) :=
                Nat.le_mul_of_pos_left _
                  (Nat.pow_pos (show (0 : Nat) < 3 by norm_num))
              _ ≤ 3 ^ F * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg)) :=
                Nat.le_mul_of_pos_right _
                  (Nat.pow_pos (show (0 : Nat) < 3 by norm_num))
    calc PsiEnv F cg x + PsiEnv F cf (max x (vBoundU F cg x))
        ≤ codeSize cg * (3 ^ F
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg)))
          + codeSize cf * (3 ^ F
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) :=
        Nat.add_le_add hcg hcf
      _ = (codeSize cg + codeSize cf) * (3 ^ F
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) := by ring
      _ ≤ codeSize (.comp cf cg) * (3 ^ F
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) :=
        Nat.mul_le_mul_right _ (by simp only [codeSize]; omega)
      _ = PhiAssemblyBound F (.comp cf cg) x := by
        unfold PhiAssemblyBound; ring
  | prec cf cg _ _ =>
    intro F x
    rw [PhiAssembly_prec]
    exact PhiP_le_PhiAssemblyBound F (.prec cf cg) x
  | rfind' cf ihcf =>
    intro F x
    rw [PhiAssembly_rfind]
    simp only [PhiRfindTerm]
    have hterm : ∀ k, k ≤ stopIdx cf x F →
        PhiAssembly F cf (Nat.pair x.unpair.1 (x.unpair.2 + k))
        ≤ codeSize cf * 3 ^ F
          * (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3)
            ^ (rank cf + 1) * 3 ^ (rank cf) := by
      intro k hk
      refine le_trans (ihcf F _) (PhiAssemblyBound_le_loose
        (d := .rfind' cf) (x := x)
        (z := Nat.pair x.unpair.1 (x.unpair.2 + k)) ?_)
      refine le_trans (PhiAssemblyEnv_mono F F le_rfl cf _
        (Nat.pair x (x + Nat.sqrt F)) ?_) ?_
      · have hstop : stopIdx cf x F ≤ Nat.sqrt F :=
          stopIdx_le_sqrt_rfind cf x F
        have hsnd := snd_unpair_le_sqrt x
        have hsx : Nat.sqrt x ≤ x := Nat.sqrt_le_self x
        exact pair_mono_local (fst_le_self x) (by omega)
      · simp only [PhiAssemblyEnv]
        exact Nat.le_max_right _ _
    have e2 : (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3)
          ^ (rank cf + 2)
        = (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3)
          ^ (rank cf + 1)
          * (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3) := by
      rw [show rank cf + 2 = (rank cf + 1) + 1 from by omega]
      exact pow_succ _ _
    have hcnt : stopIdx cf x F + 1
        ≤ Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3 := by
      have h1 := stopIdx_le_sqrt_rfind cf x F
      have h2 : F ≤ PhiAssemblyEnv F (.rfind' cf) x :=
        le_trans (Nat.le_max_left _ _)
          (le_PhiAssemblyEnv F (.rfind' cf) x)
      have h3 := Nat.sqrt_le_sqrt h2
      omega
    calc EBSumOfC (fun k => PhiAssembly F cf
            (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x F)
        ≤ (stopIdx cf x F + 1)
          * (codeSize cf * 3 ^ F
            * (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3)
              ^ (rank cf + 1) * 3 ^ (rank cf)) :=
        EBSumOfC_le hterm
      _ ≤ (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3)
          * (codeSize cf * 3 ^ F
            * (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3)
              ^ (rank cf + 1) * 3 ^ (rank cf)) :=
        Nat.mul_le_mul_right _ hcnt
      _ = codeSize cf * 3 ^ F
          * (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3)
            ^ (rank cf + 2) * 3 ^ (rank cf) := by
        rw [e2]; ring
      _ ≤ PhiAssemblyBound F (.rfind' cf) x := by
        unfold PhiAssemblyBound
        have hr1 : rank cf + 2 ≤ rank (.rfind' cf) + 1 := by
          simp only [rank]; omega
        have hr2 : rank cf ≤ rank (.rfind' cf) := by
          simp only [rank]; omega
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (by simp only [codeSize]; omega) le_rfl)
          (Nat.pow_le_pow_right (by omega) hr1)) (pow3_le_of_le hr2)

#print axioms PhiAssembly_le_PhiAssemblyBound


/-! ## Sharp closed form (loop_clockfreephi_09): PhiAssemblySharp without 3^F

Decision (dial-or-zoom, loop_09): the `3^F` factor in
PhiAssemblyBound is a structural overestimate — the PhiP prec
prev-fuel term is only taken when `snd >= 1`, and the prev chain
decreases `snd`, not fuel.  Zoom to visited-input estimates:
unrolling the prec prev chain over snd levels charges
`sum_{t<=snd} (t+1)` cf copies and `sum_{t<=snd} t` cg rounds
(the (snd+1)-copies-per-level prec clause of PhiStepP; cf.
BothCollapse EBprec, which charges cf once per level for its
own EBT3prec form — a different prec charging, not replayed
here).  The quadratic snd factor is absorbed by one extra
`(Env + 3)` exponent level per prec rank.  Result:
`PhiAssemblySharp F c x = codeSize c * (Env F c x + 3)^(rank c + 1)
* (sqrt (Env F c x) + 3)^(rank c + 1) * 3^(rank c)` — no `3^F`. -/

/-- Size/rank factor at a fixed envelope value. -/
def PhiAssemblySharpSub (d : OCode) (E : Nat) : Nat :=
  codeSize d * (E + 3) ^ (rank d + 1) * (Nat.sqrt E + 3) ^ (rank d + 1)
    * 3 ^ (rank d)

/-- The sharp closed form: PhiAssemblyBound without the `3^F`. -/
def PhiAssemblySharp (F : Nat) (c : OCode) (x : Nat) : Nat :=
  PhiAssemblySharpSub c (PhiAssemblyEnv F c x)

theorem PhiAssemblySharpSub_mono_E {d : OCode} {E E' : Nat} (h : E ≤ E') :
    PhiAssemblySharpSub d E ≤ PhiAssemblySharpSub d E' := by
  unfold PhiAssemblySharpSub
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sqrt_le_sqrt h) 3) _))
    le_rfl

theorem one_le_PhiAssemblySharp (F : Nat) (c : OCode) (x : Nat) :
    1 ≤ PhiAssemblySharp F c x := by
  unfold PhiAssemblySharp PhiAssemblySharpSub
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (codeSize_pos c)
    (Nat.pow_pos (show (0 : Nat) < PhiAssemblyEnv F c x + 3 by omega)))
    (Nat.pow_pos (show (0 : Nat) < Nat.sqrt (PhiAssemblyEnv F c x) + 3 by omega)))
    (Nat.pow_pos (show (0 : Nat) < 3 by norm_num))

/-- One prec step, strengthened: if the cf term at `fst x` and
every cg term at its visited input are bounded by the sharp
sub-bounds at the prec envelope, and the prev-fuel term obeys
the strengthened bound at fuel F (coefficients at snd-1), then
the doubled prec bound at fuel F+1 holds with the exact
quadratic coefficients (snd+1)(snd+2) / snd(snd+1). -/
theorem PhiP_prec_strengthened_succ {F : Nat} {cf cg : OCode} {x : Nat}
    (hcf : PhiP (F + 1) cf x.unpair.1
      ≤ PhiAssemblySharpSub cf (PhiAssemblyEnv (F + 1) (.prec cf cg) x))
    (hcg : ∀ j, j ≤ x.unpair.2 - 1 →
      PhiP (F + 1) cg
        (Nat.pair x.unpair.1
          (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F)))
      ≤ PhiAssemblySharpSub cg (PhiAssemblyEnv (F + 1) (.prec cf cg) x))
    (hprev : 2 * PhiP F (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))
      ≤ ((x.unpair.2 - 1) + 1) * ((x.unpair.2 - 1) + 2)
          * PhiAssemblySharpSub cf (PhiAssemblyEnv (F + 1) (.prec cf cg) x)
        + (x.unpair.2 - 1) * ((x.unpair.2 - 1) + 1)
          * PhiAssemblySharpSub cg (PhiAssemblyEnv (F + 1) (.prec cf cg) x)) :
    2 * PhiP (F + 1) (.prec cf cg) x
      ≤ (x.unpair.2 + 1) * (x.unpair.2 + 2)
          * PhiAssemblySharpSub cf (PhiAssemblyEnv (F + 1) (.prec cf cg) x)
        + x.unpair.2 * (x.unpair.2 + 1)
          * PhiAssemblySharpSub cg (PhiAssemblyEnv (F + 1) (.prec cf cg) x) := by
  by_cases hsnd : x.unpair.2 = 0
  · rw [PhiP_succ, PhiP_prec_eq, if_pos hsnd,
      ← PhiP_succ F cf x.unpair.1, hsnd]
    have h2 := Nat.mul_le_mul_left 2 hcf
    omega
  · rw [PhiP_succ, PhiP_prec_eq, if_neg hsnd,
      ← PhiP_succ F cf x.unpair.1]
    have hfun : (fun j => PhiStepP (PhiP F) F cg
          (Nat.pair x.unpair.1
            (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
        = (fun j => PhiP (F + 1) cg
          (Nat.pair x.unpair.1
            (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F)))) :=
      funext fun j => (PhiP_succ F cg _).symm
    rw [hfun]
    have hcf2 : 2 * ((x.unpair.2 + 1) * PhiP (F + 1) cf x.unpair.1)
        ≤ 2 * ((x.unpair.2 + 1)
          * PhiAssemblySharpSub cf (PhiAssemblyEnv (F + 1) (.prec cf cg) x)) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hcf)
    have hcg2 : 2 * EBSumOfC (fun j => PhiP (F + 1) cg
          (Nat.pair x.unpair.1
            (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
          (x.unpair.2 - 1)
        ≤ 2 * (x.unpair.2
          * PhiAssemblySharpSub cg (PhiAssemblyEnv (F + 1) (.prec cf cg) x)) := by
      have hsum := EBSumOfC_le hcg
      rw [show x.unpair.2 - 1 + 1 = x.unpair.2 from by omega] at hsum
      exact Nat.mul_le_mul_left 2 hsum
    have eA : 2 * ((x.unpair.2 + 1)
          * PhiAssemblySharpSub cf (PhiAssemblyEnv (F + 1) (.prec cf cg) x))
        + x.unpair.2 * (x.unpair.2 + 1)
          * PhiAssemblySharpSub cf (PhiAssemblyEnv (F + 1) (.prec cf cg) x)
        = (x.unpair.2 + 1) * (x.unpair.2 + 2)
          * PhiAssemblySharpSub cf (PhiAssemblyEnv (F + 1) (.prec cf cg) x) := by
      ring
    have eB : 2 * (x.unpair.2
          * PhiAssemblySharpSub cg (PhiAssemblyEnv (F + 1) (.prec cf cg) x))
        + (x.unpair.2 - 1) * x.unpair.2
          * PhiAssemblySharpSub cg (PhiAssemblyEnv (F + 1) (.prec cf cg) x)
        = x.unpair.2 * (x.unpair.2 + 1)
          * PhiAssemblySharpSub cg (PhiAssemblyEnv (F + 1) (.prec cf cg) x) := by
      obtain ⟨s, hs⟩ : ∃ s, x.unpair.2 = s + 1 := ⟨x.unpair.2 - 1, by omega⟩
      rw [hs]
      simp only [Nat.add_sub_cancel]
      ring
    have hc1 : (x.unpair.2 - 1 + 1) * ((x.unpair.2 - 1) + 2)
        = x.unpair.2 * (x.unpair.2 + 1) := by
      obtain ⟨s, hs⟩ : ∃ s, x.unpair.2 = s + 1 := ⟨x.unpair.2 - 1, by omega⟩
      rw [hs]
      simp only [Nat.add_sub_cancel]
    have hc2 : (x.unpair.2 - 1) * ((x.unpair.2 - 1) + 1)
        = (x.unpair.2 - 1) * x.unpair.2 := by
      rw [show x.unpair.2 - 1 + 1 = x.unpair.2 from by omega]
    rw [hc1, hc2] at hprev
    omega

#print axioms PhiP_prec_strengthened_succ


/-- Sub-code sharp bound dominated by the parent unit. -/
theorem PhiAssemblySharp_le_unit {F : Nat} {c d : OCode} {z x : Nat}
    (henv : PhiAssemblyEnv F c z ≤ PhiAssemblyEnv F d x)
    (hrank : rank c ≤ rank d) :
    PhiAssemblySharp F c z
      ≤ codeSize c * ((PhiAssemblyEnv F d x + 3) ^ (rank d + 1)
        * (Nat.sqrt (PhiAssemblyEnv F d x) + 3) ^ (rank d + 1)
        * 3 ^ (rank d)) := by
  unfold PhiAssemblySharp PhiAssemblySharpSub
  calc codeSize c * (PhiAssemblyEnv F c z + 3) ^ (rank c + 1)
        * (Nat.sqrt (PhiAssemblyEnv F c z) + 3) ^ (rank c + 1)
        * 3 ^ (rank c)
      ≤ codeSize c * (PhiAssemblyEnv F d x + 3) ^ (rank d + 1)
        * (Nat.sqrt (PhiAssemblyEnv F d x) + 3) ^ (rank d + 1)
        * 3 ^ (rank d) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
        (le_trans (Nat.pow_le_pow_left (by omega) _)
          (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hrank 1))))
        (sqrt_add3_pow_le henv (Nat.add_le_add_right hrank 1)))
        (pow3_le_of_le hrank)
    _ = codeSize c * ((PhiAssemblyEnv F d x + 3) ^ (rank d + 1)
        * (Nat.sqrt (PhiAssemblyEnv F d x) + 3) ^ (rank d + 1)
        * 3 ^ (rank d)) := by ring

/-- Sharp bound for PhiP, simultaneous with the strengthened
prec bound (fuel induction; prec case via
`PhiP_prec_strengthened_succ` + the quadratic coefficient bound
(snd+1)(snd+2) <= 6(sqrtEnv+3)(Env+3), absorbed by the rank+1
exponent and the 3^rank factor). -/
theorem PhiP_sharp_induction : ∀ (F : Nat),
    (∀ (c : OCode) (x : Nat), PhiP F c x ≤ PhiAssemblySharp F c x) ∧
    (∀ (cf cg : OCode) (x : Nat),
      2 * PhiP F (.prec cf cg) x
        ≤ (x.unpair.2 + 1) * (x.unpair.2 + 2)
            * PhiAssemblySharpSub cf (PhiAssemblyEnv F (.prec cf cg) x)
          + x.unpair.2 * (x.unpair.2 + 1)
            * PhiAssemblySharpSub cg (PhiAssemblyEnv F (.prec cf cg) x)) := by
  intro F
  induction F with
  | zero =>
    exact ⟨fun c x => Nat.zero_le _, fun cf cg x => Nat.zero_le _⟩
  | succ F ihP =>
    obtain ⟨ihBound, ihPrec⟩ := ihP
    have hpart1 : ∀ (c : OCode) (x : Nat),
        PhiP (F + 1) c x ≤ PhiAssemblySharp (F + 1) c x := by
      intro c
      induction c with
      | zero =>
        intro x
        rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).1]
        exact Nat.zero_le _
      | succ =>
        intro x
        rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).2.1]
        exact Nat.zero_le _
      | left =>
        intro x
        rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).2.2.1]
        exact Nat.zero_le _
      | right =>
        intro x
        rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).2.2.2.1]
        exact Nat.zero_le _
      | query =>
        intro x
        rw [PhiP_succ, (PhiStepP_leaf (PhiP F) F x).2.2.2.2]
        exact one_le_PhiAssemblySharp _ _ _
      | pair cf cg ihf ihg =>
        intro x
        rw [PhiP_succ, PhiStepP_pair, ← PhiP_succ F cf x,
          ← PhiP_succ F cg x]
        have hbc : PhiAssemblySharp (F + 1) cf x
            ≤ codeSize cf * ((PhiAssemblyEnv (F + 1) (.pair cf cg) x + 3)
              ^ (rank (.pair cf cg) + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                ^ (rank (.pair cf cg) + 1)
              * 3 ^ (rank (.pair cf cg))) :=
          PhiAssemblySharp_le_unit
            (by simp only [PhiAssemblyEnv]; exact Nat.le_max_left _ _)
            (by simp only [rank]; exact Nat.le_max_left _ _)
        have hbg : PhiAssemblySharp (F + 1) cg x
            ≤ codeSize cg * ((PhiAssemblyEnv (F + 1) (.pair cf cg) x + 3)
              ^ (rank (.pair cf cg) + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                ^ (rank (.pair cf cg) + 1)
              * 3 ^ (rank (.pair cf cg))) :=
          PhiAssemblySharp_le_unit
            (by simp only [PhiAssemblyEnv]; exact Nat.le_max_right _ _)
            (by simp only [rank]; exact Nat.le_max_right _ _)
        calc PhiP (F + 1) cf x + PhiP (F + 1) cg x
            ≤ codeSize cf * ((PhiAssemblyEnv (F + 1) (.pair cf cg) x + 3)
                ^ (rank (.pair cf cg) + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                  ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg)))
              + codeSize cg * ((PhiAssemblyEnv (F + 1) (.pair cf cg) x + 3)
                ^ (rank (.pair cf cg) + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                  ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg))) :=
            Nat.add_le_add (le_trans (ihf x) hbc) (le_trans (ihg x) hbg)
          _ = (codeSize cf + codeSize cg)
              * ((PhiAssemblyEnv (F + 1) (.pair cf cg) x + 3)
                ^ (rank (.pair cf cg) + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                  ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg))) := by ring
          _ ≤ codeSize (.pair cf cg)
              * ((PhiAssemblyEnv (F + 1) (.pair cf cg) x + 3)
                ^ (rank (.pair cf cg) + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.pair cf cg) x) + 3)
                  ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg))) :=
            Nat.mul_le_mul_right _ (by simp only [codeSize]; omega)
          _ = PhiAssemblySharp (F + 1) (.pair cf cg) x := by
            unfold PhiAssemblySharp PhiAssemblySharpSub; ring
      | comp cf cg ihf ihg =>
        intro x
        rw [PhiP_succ, PhiStepP_comp, ← PhiP_succ F cg x,
          ← PhiP_succ F cf (out0Val cg x (F + 1))]
        have hout : out0Val cg x (F + 1) ≤ max x (vBoundU (F + 1) cg x) :=
          out0Val_le_max_vBoundU cg x (F + 1)
        have hbc : PhiAssemblySharp (F + 1) cg x
            ≤ codeSize cg * ((PhiAssemblyEnv (F + 1) (.comp cf cg) x + 3)
              ^ (rank (.comp cf cg) + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                ^ (rank (.comp cf cg) + 1)
              * 3 ^ (rank (.comp cf cg))) :=
          PhiAssemblySharp_le_unit
            (by simp only [PhiAssemblyEnv]; exact Nat.le_max_left _ _)
            (by simp only [rank]; exact Nat.le_max_right _ _)
        have hbf : PhiAssemblySharp (F + 1) cf (out0Val cg x (F + 1))
            ≤ codeSize cf * ((PhiAssemblyEnv (F + 1) (.comp cf cg) x + 3)
              ^ (rank (.comp cf cg) + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                ^ (rank (.comp cf cg) + 1)
              * 3 ^ (rank (.comp cf cg))) :=
          PhiAssemblySharp_le_unit
            (le_trans (PhiAssemblyEnv_mono (F + 1) (F + 1) le_rfl cf _ _ hout)
              (by simp only [PhiAssemblyEnv]; exact Nat.le_max_right _ _))
            (by simp only [rank]; exact Nat.le_max_left _ _)
        calc PhiP (F + 1) cg x + PhiP (F + 1) cf (out0Val cg x (F + 1))
            ≤ codeSize cg * ((PhiAssemblyEnv (F + 1) (.comp cf cg) x + 3)
                ^ (rank (.comp cf cg) + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg)))
              + codeSize cf * ((PhiAssemblyEnv (F + 1) (.comp cf cg) x + 3)
                ^ (rank (.comp cf cg) + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) :=
            Nat.add_le_add (le_trans (ihg x) hbc)
              (le_trans (ihf (out0Val cg x (F + 1))) hbf)
          _ = (codeSize cg + codeSize cf)
              * ((PhiAssemblyEnv (F + 1) (.comp cf cg) x + 3)
                ^ (rank (.comp cf cg) + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) := by ring
          _ ≤ codeSize (.comp cf cg)
              * ((PhiAssemblyEnv (F + 1) (.comp cf cg) x + 3)
                ^ (rank (.comp cf cg) + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) :=
            Nat.mul_le_mul_right _ (by simp only [codeSize]; omega)
          _ = PhiAssemblySharp (F + 1) (.comp cf cg) x := by
            unfold PhiAssemblySharp PhiAssemblySharpSub; ring
      | prec cf cg ihf ihg =>
        intro x
        have hpr : Nat.pair x.unpair.1 (x.unpair.2 - 1) ≤ x := by
          have h1 : Nat.pair x.unpair.1 (x.unpair.2 - 1)
              ≤ Nat.pair x.unpair.1 x.unpair.2 :=
            pair_mono_local le_rfl (Nat.sub_le _ _)
          rwa [Nat.pair_unpair] at h1
        have hcf : PhiP (F + 1) cf x.unpair.1
            ≤ PhiAssemblySharpSub cf
              (PhiAssemblyEnv (F + 1) (.prec cf cg) x) :=
          le_trans (ihf x.unpair.1) (PhiAssemblySharpSub_mono_E
            (le_trans
              (PhiAssemblyEnv_mono (F + 1) (F + 1) le_rfl cf _ x
                (fst_le_self x))
              (by simp only [PhiAssemblyEnv]
                  exact le_trans (Nat.le_max_left _ _)
                    (Nat.le_max_right _ _))))
        have hcg : ∀ j, j ≤ x.unpair.2 - 1 →
            PhiP (F + 1) cg
              (Nat.pair x.unpair.1
                (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F)))
            ≤ PhiAssemblySharpSub cg
              (PhiAssemblyEnv (F + 1) (.prec cf cg) x) := by
          intro j hj
          refine le_trans (ihg _) (PhiAssemblySharpSub_mono_E ?_)
          refine le_trans (PhiAssemblyEnv_mono (F + 1) (F + 1) le_rfl cg _
            (Nat.pair x (Nat.pair x
              (max (Nat.pair x x)
                (max (vBoundU (F + 1) cf (F + 1)) (vBoundU (F + 1) cg (F + 1)))))) ?_) ?_
          · have hjx : j ≤ x :=
              le_trans (le_trans hj (Nat.sub_le _ _)) (snd_le_self x)
            have hout := out0Val_le_max_vBoundU (.prec cf cg)
              (Nat.pair x.unpair.1 j) F
            have hout2 : out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F
                ≤ max (Nat.pair x x)
                  (max (vBoundU (F + 1) cf (F + 1)) (vBoundU (F + 1) cg (F + 1))) := by
              refine le_trans hout ?_
              simp only [vBoundU]
              exact max_le_max (pair_mono_local (fst_le_self x) hjx)
                (max_le_max
                  (le_trans (vBoundU_mono_F (Nat.le_succ F) cf F)
                    (vBoundU_mono (F + 1) cf (Nat.le_succ F)))
                  (le_trans (vBoundU_mono_F (Nat.le_succ F) cg F)
                    (vBoundU_mono (F + 1) cg (Nat.le_succ F))))
            exact pair_mono_local (fst_le_self x)
              (pair_mono_local hjx hout2)
          · simp only [PhiAssemblyEnv]
            exact le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
        have hprev : 2 * PhiP F (.prec cf cg)
              (Nat.pair x.unpair.1 (x.unpair.2 - 1))
            ≤ ((x.unpair.2 - 1) + 1) * ((x.unpair.2 - 1) + 2)
                * PhiAssemblySharpSub cf
                  (PhiAssemblyEnv (F + 1) (.prec cf cg) x)
              + (x.unpair.2 - 1) * ((x.unpair.2 - 1) + 1)
                * PhiAssemblySharpSub cg
                  (PhiAssemblyEnv (F + 1) (.prec cf cg) x) := by
          have h0 := ihPrec cf cg (Nat.pair x.unpair.1 (x.unpair.2 - 1))
          simp only [Nat.unpair_pair] at h0
          refine le_trans h0 ?_
          exact Nat.add_le_add
            (Nat.mul_le_mul_left _ (PhiAssemblySharpSub_mono_E
              (PhiAssemblyEnv_mono F (F + 1) (Nat.le_succ F) (.prec cf cg)
                _ x hpr)))
            (Nat.mul_le_mul_left _ (PhiAssemblySharpSub_mono_E
              (PhiAssemblyEnv_mono F (F + 1) (Nat.le_succ F) (.prec cf cg)
                _ x hpr)))
        have hstrong := PhiP_prec_strengthened_succ hcf hcg hprev
        have hprod : (x.unpair.2 + 1) * (x.unpair.2 + 2)
            ≤ 6 * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
              * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3) := by
          have hsndP : x.unpair.2 + 1
              ≤ Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3 := by
            have h1 := snd_unpair_le_sqrt x
            have h2 : x ≤ PhiAssemblyEnv (F + 1) (.prec cf cg) x :=
              le_trans (Nat.le_max_right _ _)
                (le_PhiAssemblyEnv (F + 1) (.prec cf cg) x)
            have h3 := Nat.sqrt_le_sqrt h2
            omega
          have hsndP2 : x.unpair.2 + 2
              ≤ 2 * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3) := by
            omega
          have hPE : Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3
              ≤ 3 * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3) := by
            have h := Nat.sqrt_le_self (PhiAssemblyEnv (F + 1) (.prec cf cg) x)
            omega
          calc (x.unpair.2 + 1) * (x.unpair.2 + 2)
              ≤ (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                * (2 * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)) :=
              Nat.mul_le_mul hsndP hsndP2
            _ ≤ (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                * (2 * (3 * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hPE)
            _ = 6 * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3) := by ring
        have hA : PhiAssemblySharpSub cf
              (PhiAssemblyEnv (F + 1) (.prec cf cg) x)
            ≤ codeSize cf
              * ((PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3)
                  ^ (rank (.prec cf cg))
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  ^ (rank (.prec cf cg))
                * 3 ^ (rank (.prec cf cg) - 1)) := by
          unfold PhiAssemblySharpSub
          have hr1 : rank cf + 1 ≤ rank (.prec cf cg) := by
            simp only [rank]
            have h := Nat.le_max_left (rank cf) (rank cg)
            omega
          have hr2 : rank cf ≤ rank (.prec cf cg) - 1 := by
            simp only [rank]
            have h := Nat.le_max_left (rank cf) (rank cg)
            omega
          calc codeSize cf
                * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3) ^ (rank cf + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  ^ (rank cf + 1) * 3 ^ (rank cf)
              ≤ codeSize cf
                * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3)
                  ^ (rank (.prec cf cg))
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  ^ (rank (.prec cf cg))
                * 3 ^ (rank (.prec cf cg) - 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
                (Nat.pow_le_pow_right (by omega) hr1))
                (Nat.pow_le_pow_right (by omega) hr1)) (pow3_le_of_le hr2)
            _ = codeSize cf
                * ((PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3)
                    ^ (rank (.prec cf cg))
                  * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                    ^ (rank (.prec cf cg))
                  * 3 ^ (rank (.prec cf cg) - 1)) := by ring
        have hB : PhiAssemblySharpSub cg
              (PhiAssemblyEnv (F + 1) (.prec cf cg) x)
            ≤ codeSize cg
              * ((PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3)
                  ^ (rank (.prec cf cg))
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  ^ (rank (.prec cf cg))
                * 3 ^ (rank (.prec cf cg) - 1)) := by
          unfold PhiAssemblySharpSub
          have hr1 : rank cg + 1 ≤ rank (.prec cf cg) := by
            simp only [rank]
            have h := Nat.le_max_right (rank cf) (rank cg)
            omega
          have hr2 : rank cg ≤ rank (.prec cf cg) - 1 := by
            simp only [rank]
            have h := Nat.le_max_right (rank cf) (rank cg)
            omega
          calc codeSize cg
                * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3) ^ (rank cg + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  ^ (rank cg + 1) * 3 ^ (rank cg)
              ≤ codeSize cg
                * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3)
                  ^ (rank (.prec cf cg))
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  ^ (rank (.prec cf cg))
                * 3 ^ (rank (.prec cf cg) - 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
                (Nat.pow_le_pow_right (by omega) hr1))
                (Nat.pow_le_pow_right (by omega) hr1)) (pow3_le_of_le hr2)
            _ = codeSize cg
                * ((PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3)
                    ^ (rank (.prec cf cg))
                  * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                    ^ (rank (.prec cf cg))
                  * 3 ^ (rank (.prec cf cg) - 1)) := by ring
        have htotal : 2 * PhiP (F + 1) (.prec cf cg) x
            ≤ 2 * PhiAssemblySharp (F + 1) (.prec cf cg) x := by
          have h3r : (6 : Nat) * 3 ^ (rank (.prec cf cg) - 1)
              ≤ 2 * 3 ^ (rank (.prec cf cg)) := by
            have hrpos : 1 ≤ rank (.prec cf cg) := by
              simp only [rank]; omega
            obtain ⟨r, hr⟩ : ∃ r, rank (.prec cf cg) = r + 1 :=
              ⟨rank (.prec cf cg) - 1, by omega⟩
            rw [hr]
            simp only [Nat.add_sub_cancel]
            rw [pow_succ]
            omega
          calc 2 * PhiP (F + 1) (.prec cf cg) x
              ≤ (x.unpair.2 + 1) * (x.unpair.2 + 2)
                  * PhiAssemblySharpSub cf
                    (PhiAssemblyEnv (F + 1) (.prec cf cg) x)
                + x.unpair.2 * (x.unpair.2 + 1)
                  * PhiAssemblySharpSub cg
                    (PhiAssemblyEnv (F + 1) (.prec cf cg) x) := hstrong
            _ ≤ (6 * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3))
                * (codeSize cf
                  * ((PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3)
                      ^ (rank (.prec cf cg))
                    * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                      ^ (rank (.prec cf cg))
                    * 3 ^ (rank (.prec cf cg) - 1)))
                + (6 * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3))
                * (codeSize cg
                  * ((PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3)
                      ^ (rank (.prec cf cg))
                    * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                      ^ (rank (.prec cf cg))
                    * 3 ^ (rank (.prec cf cg) - 1))) :=
              Nat.add_le_add (Nat.mul_le_mul hprod hA)
                (Nat.mul_le_mul (le_trans
                  (Nat.mul_le_mul (by omega) (by omega)) hprod) hB)
            _ = (6 * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3))
                * ((codeSize cf + codeSize cg)
                  * ((PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3)
                      ^ (rank (.prec cf cg))
                    * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                      ^ (rank (.prec cf cg))
                    * 3 ^ (rank (.prec cf cg) - 1))) := by ring
            _ = (codeSize cf + codeSize cg)
                * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3)
                  ^ (rank (.prec cf cg) + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  ^ (rank (.prec cf cg) + 1)
                * (6 * 3 ^ (rank (.prec cf cg) - 1)) := by
                rw [pow_succ, pow_succ]; ring
            _ ≤ codeSize (.prec cf cg)
                * (PhiAssemblyEnv (F + 1) (.prec cf cg) x + 3)
                  ^ (rank (.prec cf cg) + 1)
                * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.prec cf cg) x) + 3)
                  ^ (rank (.prec cf cg) + 1)
                * (2 * 3 ^ (rank (.prec cf cg))) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                (by simp only [codeSize]; omega) le_rfl) le_rfl) h3r
            _ = 2 * PhiAssemblySharp (F + 1) (.prec cf cg) x := by
                unfold PhiAssemblySharp PhiAssemblySharpSub; ring
        omega
      | rfind' cf ihcf =>
        intro x
        rw [PhiP_succ, PhiStepP_rfind]
        have hfun : (fun k => PhiStepP (PhiP F) F cf
              (Nat.pair x.unpair.1 (x.unpair.2 + k)))
            = (fun k => PhiP (F + 1) cf
              (Nat.pair x.unpair.1 (x.unpair.2 + k))) :=
          funext fun k => (PhiP_succ F cf _).symm
        rw [hfun]
        have hterm : ∀ k, k ≤ stopIdx cf x (F + 1) →
            PhiP (F + 1) cf (Nat.pair x.unpair.1 (x.unpair.2 + k))
            ≤ PhiAssemblySharpSub cf
              (PhiAssemblyEnv (F + 1) (.rfind' cf) x) := by
          intro k hk
          refine le_trans (ihcf _) (PhiAssemblySharpSub_mono_E ?_)
          refine le_trans (PhiAssemblyEnv_mono (F + 1) (F + 1) le_rfl cf _
            (Nat.pair x (x + Nat.sqrt (F + 1))) ?_) ?_
          · have hstop : stopIdx cf x (F + 1) ≤ Nat.sqrt (F + 1) :=
              stopIdx_le_sqrt_rfind cf x (F + 1)
            have hsnd := snd_unpair_le_sqrt x
            have hsx : Nat.sqrt x ≤ x := Nat.sqrt_le_self x
            exact pair_mono_local (fst_le_self x) (by omega)
          · simp only [PhiAssemblyEnv]
            exact Nat.le_max_right _ _
        have e2 : (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3)
              ^ (rank cf + 2)
            = (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3)
              ^ (rank cf + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3) := by
          rw [show rank cf + 2 = (rank cf + 1) + 1 from by omega]
          exact pow_succ _ _
        have hcnt : stopIdx cf x (F + 1) + 1
            ≤ Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3 := by
          have h1 := stopIdx_le_sqrt_rfind cf x (F + 1)
          have h2 : F + 1 ≤ PhiAssemblyEnv (F + 1) (.rfind' cf) x :=
            le_trans (Nat.le_max_left _ _)
              (le_PhiAssemblyEnv (F + 1) (.rfind' cf) x)
          have h3 := Nat.sqrt_le_sqrt h2
          omega
        calc EBSumOfC (fun k => PhiP (F + 1) cf
                (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x (F + 1))
            ≤ (stopIdx cf x (F + 1) + 1)
              * PhiAssemblySharpSub cf
                (PhiAssemblyEnv (F + 1) (.rfind' cf) x) :=
            EBSumOfC_le hterm
          _ ≤ (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3)
              * PhiAssemblySharpSub cf
                (PhiAssemblyEnv (F + 1) (.rfind' cf) x) :=
            Nat.mul_le_mul_right _ hcnt
          _ = codeSize cf
              * (PhiAssemblyEnv (F + 1) (.rfind' cf) x + 3) ^ (rank cf + 1)
              * (Nat.sqrt (PhiAssemblyEnv (F + 1) (.rfind' cf) x) + 3)
                ^ (rank cf + 2) * 3 ^ (rank cf) := by
            unfold PhiAssemblySharpSub; rw [e2]; ring
          _ ≤ PhiAssemblySharp (F + 1) (.rfind' cf) x := by
            unfold PhiAssemblySharp PhiAssemblySharpSub
            have hr1 : rank cf + 1 ≤ rank (.rfind' cf) + 1 := by
              simp only [rank]; omega
            have hr2 : rank cf + 2 ≤ rank (.rfind' cf) + 1 := by
              simp only [rank]; omega
            have hr3 : rank cf ≤ rank (.rfind' cf) := by
              simp only [rank]; omega
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (by simp only [codeSize]; omega)
              (Nat.pow_le_pow_right (by omega) hr1))
              (Nat.pow_le_pow_right (by omega) hr2))
              (pow3_le_of_le hr3)
    refine ⟨hpart1, fun cf cg x => ?_⟩
    have hpr : Nat.pair x.unpair.1 (x.unpair.2 - 1) ≤ x := by
      have h1 : Nat.pair x.unpair.1 (x.unpair.2 - 1)
          ≤ Nat.pair x.unpair.1 x.unpair.2 :=
        pair_mono_local le_rfl (Nat.sub_le _ _)
      rwa [Nat.pair_unpair] at h1
    have hcf : PhiP (F + 1) cf x.unpair.1
        ≤ PhiAssemblySharpSub cf
          (PhiAssemblyEnv (F + 1) (.prec cf cg) x) :=
      le_trans (hpart1 cf x.unpair.1) (PhiAssemblySharpSub_mono_E
        (le_trans
          (PhiAssemblyEnv_mono (F + 1) (F + 1) le_rfl cf _ x (fst_le_self x))
          (by simp only [PhiAssemblyEnv]
              exact le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
    have hcg : ∀ j, j ≤ x.unpair.2 - 1 →
        PhiP (F + 1) cg
          (Nat.pair x.unpair.1
            (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F)))
        ≤ PhiAssemblySharpSub cg
          (PhiAssemblyEnv (F + 1) (.prec cf cg) x) := by
      intro j hj
      refine le_trans (hpart1 cg _) (PhiAssemblySharpSub_mono_E ?_)
      refine le_trans (PhiAssemblyEnv_mono (F + 1) (F + 1) le_rfl cg _
        (Nat.pair x (Nat.pair x
          (max (Nat.pair x x)
            (max (vBoundU (F + 1) cf (F + 1)) (vBoundU (F + 1) cg (F + 1)))))) ?_) ?_
      · have hjx : j ≤ x :=
          le_trans (le_trans hj (Nat.sub_le _ _)) (snd_le_self x)
        have hout := out0Val_le_max_vBoundU (.prec cf cg)
          (Nat.pair x.unpair.1 j) F
        have hout2 : out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F
            ≤ max (Nat.pair x x)
              (max (vBoundU (F + 1) cf (F + 1)) (vBoundU (F + 1) cg (F + 1))) := by
          refine le_trans hout ?_
          simp only [vBoundU]
          exact max_le_max (pair_mono_local (fst_le_self x) hjx)
            (max_le_max
              (le_trans (vBoundU_mono_F (Nat.le_succ F) cf F)
                (vBoundU_mono (F + 1) cf (Nat.le_succ F)))
              (le_trans (vBoundU_mono_F (Nat.le_succ F) cg F)
                (vBoundU_mono (F + 1) cg (Nat.le_succ F))))
        exact pair_mono_local (fst_le_self x)
          (pair_mono_local hjx hout2)
      · simp only [PhiAssemblyEnv]
        exact le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hprev : 2 * PhiP F (.prec cf cg)
          (Nat.pair x.unpair.1 (x.unpair.2 - 1))
        ≤ ((x.unpair.2 - 1) + 1) * ((x.unpair.2 - 1) + 2)
            * PhiAssemblySharpSub cf
              (PhiAssemblyEnv (F + 1) (.prec cf cg) x)
          + (x.unpair.2 - 1) * ((x.unpair.2 - 1) + 1)
            * PhiAssemblySharpSub cg
              (PhiAssemblyEnv (F + 1) (.prec cf cg) x) := by
      have h0 := ihPrec cf cg (Nat.pair x.unpair.1 (x.unpair.2 - 1))
      simp only [Nat.unpair_pair] at h0
      refine le_trans h0 ?_
      exact Nat.add_le_add
        (Nat.mul_le_mul_left _ (PhiAssemblySharpSub_mono_E
          (PhiAssemblyEnv_mono F (F + 1) (Nat.le_succ F) (.prec cf cg)
            _ x hpr)))
        (Nat.mul_le_mul_left _ (PhiAssemblySharpSub_mono_E
          (PhiAssemblyEnv_mono F (F + 1) (Nat.le_succ F) (.prec cf cg)
            _ x hpr)))
    exact PhiP_prec_strengthened_succ hcf hcg hprev

theorem PhiP_le_PhiAssemblySharp (F : Nat) (c : OCode) (x : Nat) :
    PhiP F c x ≤ PhiAssemblySharp F c x :=
  (PhiP_sharp_induction F).1 c x

#print axioms PhiP_sharp_induction
#print axioms PhiP_le_PhiAssemblySharp


/-- Closed-form sharp bound for the assembly target, by code
induction (comp via the PsiEnv envelope terms, prec via the
PhiP sharp bound, rfind' via the stopIdx count). -/
theorem PhiAssembly_le_PhiAssemblySharp : ∀ (c : OCode) (F x : Nat),
    PhiAssembly F c x ≤ PhiAssemblySharp F c x := by
  intro c
  induction c with
  | zero =>
    intro F x
    exact Nat.zero_le _
  | succ =>
    intro F x
    exact Nat.zero_le _
  | left =>
    intro F x
    exact Nat.zero_le _
  | right =>
    intro F x
    exact Nat.zero_le _
  | query =>
    intro F x
    exact one_le_PhiAssemblySharp _ _ _
  | pair cf cg ihf ihg =>
    intro F x
    rw [PhiAssembly_pair]
    have hbc : PhiAssemblySharp F cf x
        ≤ codeSize cf * ((PhiAssemblyEnv F (.pair cf cg) x + 3)
          ^ (rank (.pair cf cg) + 1)
          * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
            ^ (rank (.pair cf cg) + 1)
          * 3 ^ (rank (.pair cf cg))) :=
      PhiAssemblySharp_le_unit
        (by simp only [PhiAssemblyEnv]; exact Nat.le_max_left _ _)
        (by simp only [rank]; exact Nat.le_max_left _ _)
    have hbg : PhiAssemblySharp F cg x
        ≤ codeSize cg * ((PhiAssemblyEnv F (.pair cf cg) x + 3)
          ^ (rank (.pair cf cg) + 1)
          * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
            ^ (rank (.pair cf cg) + 1)
          * 3 ^ (rank (.pair cf cg))) :=
      PhiAssemblySharp_le_unit
        (by simp only [PhiAssemblyEnv]; exact Nat.le_max_right _ _)
        (by simp only [rank]; exact Nat.le_max_right _ _)
    calc PhiAssembly F cf x + PhiAssembly F cg x
        ≤ codeSize cf * ((PhiAssemblyEnv F (.pair cf cg) x + 3)
            ^ (rank (.pair cf cg) + 1)
            * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
              ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg)))
          + codeSize cg * ((PhiAssemblyEnv F (.pair cf cg) x + 3)
            ^ (rank (.pair cf cg) + 1)
            * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
              ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg))) :=
        Nat.add_le_add (le_trans (ihf F x) hbc) (le_trans (ihg F x) hbg)
      _ = (codeSize cf + codeSize cg)
          * ((PhiAssemblyEnv F (.pair cf cg) x + 3)
            ^ (rank (.pair cf cg) + 1)
            * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
              ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg))) := by ring
      _ ≤ codeSize (.pair cf cg)
          * ((PhiAssemblyEnv F (.pair cf cg) x + 3)
            ^ (rank (.pair cf cg) + 1)
            * (Nat.sqrt (PhiAssemblyEnv F (.pair cf cg) x) + 3)
              ^ (rank (.pair cf cg) + 1) * 3 ^ (rank (.pair cf cg))) :=
        Nat.mul_le_mul_right _ (by simp only [codeSize]; omega)
      _ = PhiAssemblySharp F (.pair cf cg) x := by
        unfold PhiAssemblySharp PhiAssemblySharpSub; ring
  | comp cf cg _ _ =>
    intro F x
    rw [PhiAssembly_comp, PhiCompEnv_eq]
    have hEnvCg : PhiAssemblyEnv F cg x
        ≤ PhiAssemblyEnv F (.comp cf cg) x := by
      simp only [PhiAssemblyEnv]; exact Nat.le_max_left _ _
    have hEnvCf : PhiAssemblyEnv F cf (max x (vBoundU F cg x))
        ≤ PhiAssemblyEnv F (.comp cf cg) x := by
      simp only [PhiAssemblyEnv]; exact Nat.le_max_right _ _
    have hFle : F ≤ PhiAssemblyEnv F (.comp cf cg) x :=
      le_trans (Nat.le_max_left _ _) (le_PhiAssemblyEnv F (.comp cf cg) x)
    have hcg : PsiEnv F cg x
        ≤ codeSize cg * ((PhiAssemblyEnv F (.comp cf cg) x + 3)
            ^ (rank (.comp cf cg) + 1)
          * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
            ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) := by
      have h1 : (Nat.sqrt F + 3) ^ (erank cg)
          ≤ (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
            ^ (rank (.comp cf cg)) :=
        le_trans (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.sqrt_le_sqrt hFle) 3) _)
          (Nat.pow_le_pow_right (by omega)
            (le_trans (erank_le_rank cg)
              (by simp only [rank]; exact Nat.le_max_right _ _)))
      have h2 : Nat.sqrt (max F x) + 3
          ≤ Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3 :=
        Nat.add_le_add_right (Nat.sqrt_le_sqrt
          (le_trans (le_PhiAssemblyEnv F cg x) hEnvCg)) 3
      calc PsiEnv F cg x
          = (codeSize cg * (Nat.sqrt F + 3) ^ (erank cg))
            * (Nat.sqrt (max F x) + 3) := rfl
        _ ≤ (codeSize cg
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg)))
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
        _ = codeSize cg
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) := by
            rw [pow_succ]; ring
        _ ≤ codeSize cg * ((PhiAssemblyEnv F (.comp cf cg) x + 3)
            ^ (rank (.comp cf cg) + 1)
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) := by
            refine Nat.mul_le_mul_left _ ?_
            calc (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1)
                ≤ (PhiAssemblyEnv F (.comp cf cg) x + 3)
                  ^ (rank (.comp cf cg) + 1)
                  * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
                    ^ (rank (.comp cf cg) + 1) :=
                Nat.le_mul_of_pos_left _
                  (Nat.pow_pos (show (0 : Nat) < PhiAssemblyEnv F (.comp cf cg) x + 3 by omega))
              _ ≤ (PhiAssemblyEnv F (.comp cf cg) x + 3)
                  ^ (rank (.comp cf cg) + 1)
                  * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
                    ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg)) :=
                Nat.le_mul_of_pos_right _
                  (Nat.pow_pos (show (0 : Nat) < 3 by norm_num))
    have hcf : PsiEnv F cf (max x (vBoundU F cg x))
        ≤ codeSize cf * ((PhiAssemblyEnv F (.comp cf cg) x + 3)
            ^ (rank (.comp cf cg) + 1)
          * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
            ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) := by
      have h1 : (Nat.sqrt F + 3) ^ (erank cf)
          ≤ (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
            ^ (rank (.comp cf cg)) :=
        le_trans (Nat.pow_le_pow_left
          (Nat.add_le_add_right (Nat.sqrt_le_sqrt hFle) 3) _)
          (Nat.pow_le_pow_right (by omega)
            (le_trans (erank_le_rank cf)
              (by simp only [rank]; exact Nat.le_max_left _ _)))
      have h2 : Nat.sqrt (max F (max x (vBoundU F cg x))) + 3
          ≤ Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3 :=
        Nat.add_le_add_right (Nat.sqrt_le_sqrt
          (le_trans (le_PhiAssemblyEnv F cf _) hEnvCf)) 3
      calc PsiEnv F cf (max x (vBoundU F cg x))
          = (codeSize cf * (Nat.sqrt F + 3) ^ (erank cf))
            * (Nat.sqrt (max F (max x (vBoundU F cg x))) + 3) := rfl
        _ ≤ (codeSize cf
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg)))
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
        _ = codeSize cf
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) := by
            rw [pow_succ]; ring
        _ ≤ codeSize cf * ((PhiAssemblyEnv F (.comp cf cg) x + 3)
            ^ (rank (.comp cf cg) + 1)
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) := by
            refine Nat.mul_le_mul_left _ ?_
            calc (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
                  ^ (rank (.comp cf cg) + 1)
                ≤ (PhiAssemblyEnv F (.comp cf cg) x + 3)
                  ^ (rank (.comp cf cg) + 1)
                  * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
                    ^ (rank (.comp cf cg) + 1) :=
                Nat.le_mul_of_pos_left _
                  (Nat.pow_pos (show (0 : Nat) < PhiAssemblyEnv F (.comp cf cg) x + 3 by omega))
              _ ≤ (PhiAssemblyEnv F (.comp cf cg) x + 3)
                  ^ (rank (.comp cf cg) + 1)
                  * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
                    ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg)) :=
                Nat.le_mul_of_pos_right _
                  (Nat.pow_pos (show (0 : Nat) < 3 by norm_num))
    calc PsiEnv F cg x + PsiEnv F cf (max x (vBoundU F cg x))
        ≤ codeSize cg * ((PhiAssemblyEnv F (.comp cf cg) x + 3)
            ^ (rank (.comp cf cg) + 1)
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg)))
          + codeSize cf * ((PhiAssemblyEnv F (.comp cf cg) x + 3)
            ^ (rank (.comp cf cg) + 1)
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) :=
        Nat.add_le_add hcg hcf
      _ = (codeSize cg + codeSize cf)
          * ((PhiAssemblyEnv F (.comp cf cg) x + 3)
            ^ (rank (.comp cf cg) + 1)
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) := by ring
      _ ≤ codeSize (.comp cf cg)
          * ((PhiAssemblyEnv F (.comp cf cg) x + 3)
            ^ (rank (.comp cf cg) + 1)
            * (Nat.sqrt (PhiAssemblyEnv F (.comp cf cg) x) + 3)
              ^ (rank (.comp cf cg) + 1) * 3 ^ (rank (.comp cf cg))) :=
        Nat.mul_le_mul_right _ (by simp only [codeSize]; omega)
      _ = PhiAssemblySharp F (.comp cf cg) x := by
        unfold PhiAssemblySharp PhiAssemblySharpSub; ring
  | prec cf cg _ _ =>
    intro F x
    rw [PhiAssembly_prec]
    exact PhiP_le_PhiAssemblySharp F (.prec cf cg) x
  | rfind' cf ihcf =>
    intro F x
    rw [PhiAssembly_rfind]
    simp only [PhiRfindTerm]
    have hterm : ∀ k, k ≤ stopIdx cf x F →
        PhiAssembly F cf (Nat.pair x.unpair.1 (x.unpair.2 + k))
        ≤ PhiAssemblySharpSub cf (PhiAssemblyEnv F (.rfind' cf) x) := by
      intro k hk
      refine le_trans (ihcf F _) (PhiAssemblySharpSub_mono_E ?_)
      refine le_trans (PhiAssemblyEnv_mono F F le_rfl cf _
        (Nat.pair x (x + Nat.sqrt F)) ?_) ?_
      · have hstop : stopIdx cf x F ≤ Nat.sqrt F :=
          stopIdx_le_sqrt_rfind cf x F
        have hsnd := snd_unpair_le_sqrt x
        have hsx : Nat.sqrt x ≤ x := Nat.sqrt_le_self x
        exact pair_mono_local (fst_le_self x) (by omega)
      · simp only [PhiAssemblyEnv]
        exact Nat.le_max_right _ _
    have e2 : (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3)
          ^ (rank cf + 2)
        = (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3)
          ^ (rank cf + 1)
          * (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3) := by
      rw [show rank cf + 2 = (rank cf + 1) + 1 from by omega]
      exact pow_succ _ _
    have hcnt : stopIdx cf x F + 1
        ≤ Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3 := by
      have h1 := stopIdx_le_sqrt_rfind cf x F
      have h2 : F ≤ PhiAssemblyEnv F (.rfind' cf) x :=
        le_trans (Nat.le_max_left _ _)
          (le_PhiAssemblyEnv F (.rfind' cf) x)
      have h3 := Nat.sqrt_le_sqrt h2
      omega
    calc EBSumOfC (fun k => PhiAssembly F cf
            (Nat.pair x.unpair.1 (x.unpair.2 + k))) (stopIdx cf x F)
        ≤ (stopIdx cf x F + 1)
          * PhiAssemblySharpSub cf (PhiAssemblyEnv F (.rfind' cf) x) :=
        EBSumOfC_le hterm
      _ ≤ (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3)
          * PhiAssemblySharpSub cf (PhiAssemblyEnv F (.rfind' cf) x) :=
        Nat.mul_le_mul_right _ hcnt
      _ = codeSize cf * (PhiAssemblyEnv F (.rfind' cf) x + 3) ^ (rank cf + 1)
          * (Nat.sqrt (PhiAssemblyEnv F (.rfind' cf) x) + 3)
            ^ (rank cf + 2) * 3 ^ (rank cf) := by
        unfold PhiAssemblySharpSub; rw [e2]; ring
      _ ≤ PhiAssemblySharp F (.rfind' cf) x := by
        unfold PhiAssemblySharp PhiAssemblySharpSub
        have hr1 : rank cf + 1 ≤ rank (.rfind' cf) + 1 := by
          simp only [rank]; omega
        have hr2 : rank cf + 2 ≤ rank (.rfind' cf) + 1 := by
          simp only [rank]; omega
        have hr3 : rank cf ≤ rank (.rfind' cf) := by
          simp only [rank]; omega
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (by simp only [codeSize]; omega)
          (Nat.pow_le_pow_right (by omega) hr1))
          (Nat.pow_le_pow_right (by omega) hr2))
          (pow3_le_of_le hr3)

theorem PhiAssemblySharp_mono_F {F G : Nat} (hFG : F ≤ G)
    (c : OCode) (x : Nat) :
    PhiAssemblySharp F c x ≤ PhiAssemblySharp G c x := by
  unfold PhiAssemblySharp PhiAssemblySharpSub
  have henv : PhiAssemblyEnv F c x ≤ PhiAssemblyEnv G c x :=
    PhiAssemblyEnv_mono F G hFG c x x le_rfl
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left (by omega) _))
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sqrt_le_sqrt henv) 3) _))
    le_rfl

/-- Lower bound: `(k+3)^2 <= Sharp` whenever `k <= sqrt Env`
and `2 <= rank c + 1`. -/
theorem pow2_le_PhiAssemblySharp_of_sqrt_le {F : Nat} {c : OCode}
    {x k : Nat} (hk : k ≤ Nat.sqrt (PhiAssemblyEnv F c x))
    (hr : 2 ≤ rank c + 1) :
    (k + 3) ^ 2 ≤ PhiAssemblySharp F c x := by
  unfold PhiAssemblySharp PhiAssemblySharpSub
  calc (k + 3) ^ 2
      ≤ (Nat.sqrt (PhiAssemblyEnv F c x) + 3) ^ (rank c + 1) :=
      le_trans (Nat.pow_le_pow_left (by omega) 2)
        (Nat.pow_le_pow_right (by omega) hr)
    _ ≤ codeSize c * (PhiAssemblyEnv F c x + 3) ^ (rank c + 1)
        * (Nat.sqrt (PhiAssemblyEnv F c x) + 3) ^ (rank c + 1)
        * 3 ^ (rank c) :=
      le_trans (Nat.le_mul_of_pos_left _
        (Nat.mul_pos (codeSize_pos c)
          (Nat.pow_pos (show (0 : Nat) < PhiAssemblyEnv F c x + 3 by omega))))
        (Nat.le_mul_of_pos_right _
          (Nat.pow_pos (show (0 : Nat) < 3 by norm_num)))

theorem rank_precTower4_eq : rank (precTower 4) = 4 := rfl

/-- Generic squared-clock bound-form crossing at precTower 4:
the gadget threshold is below the sharp bound at every
squared fuel `k*k` (bound-form crossing; actuals below). -/
theorem sharp_precTower4_crossing (m k : Nat) (hk : 1 ≤ k) :
    (k - 2) * (k - 1) / 2 + 1
      < PhiAssemblySharp (k * k) (precTower 4) (Nat.pair m m) := by
  have hEnv : k * k
      ≤ PhiAssemblyEnv (k * k) (precTower 4) (Nat.pair m m) :=
    le_trans (Nat.le_max_left _ _) (le_PhiAssemblyEnv _ _ _)
  have hsqrt : k ≤ Nat.sqrt (PhiAssemblyEnv (k * k) (precTower 4)
      (Nat.pair m m)) := by
    have h1 := Nat.sqrt_le_sqrt hEnv
    rwa [sqrt_mul_self_eq] at h1
  have hge : (k + 3) ^ 2
      ≤ PhiAssemblySharp (k * k) (precTower 4) (Nat.pair m m) :=
    pow2_le_PhiAssemblySharp_of_sqrt_le hsqrt (by rw [rank_precTower4_eq]; norm_num)
  have hgadget : (k - 2) * (k - 1) / 2 + 1 ≤ k * k + 1 := by
    refine le_trans (Nat.add_le_add_right (Nat.div_le_self _ _) 1) ?_
    exact Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.sub_le k 2) (Nat.sub_le k 1)) 1
  have hexp : (k + 3) ^ 2 = k * k + 6 * k + 9 := by ring
  omega

/-- Sq1 representative (banked sq1_cross form) under Sharp. -/
theorem sharp_sq1_crossing_boundform (m : Nat) (hm : 4 ≤ m) :
    (m * m + m + 10 - 2) * (m * m + m + 10 - 1) / 2 + 1
      < PhiAssemblySharp ((m * m + m + 10) * (m * m + m + 10))
          (precTower 4) (Nat.pair m m) :=
  sharp_precTower4_crossing m (m * m + m + 10) (by omega)

/-- Sq0 representative (banked sq0_cross form) under Sharp,
via the generic crossing at k-1 and Sharp fuel monotonicity. -/
theorem sharp_sq0_crossing_boundform (m : Nat) (hm : 4 ≤ m) :
    (m * m + m + 9 - 3) * (m * m + m + 9 - 2) / 2 + 1
      < PhiAssemblySharp ((m * m + m + 9) * (m * m + m + 9))
          (precTower 4) (Nat.pair m m) := by
  refine lt_of_lt_of_le
    (sharp_precTower4_crossing m (m * m + m + 9 - 1) (by omega)) ?_
  exact PhiAssemblySharp_mono_F
    (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) _ _

/-- PhiSubst corrected representative `k = m*m+2*m+10` under
Sharp (bound-form only; the PhiSubst `hPhiRecCrossRep` input is
about the min-form Phi and is NOT discharged by this — see
loop_09 record). -/
theorem sharp_sq_crossing_rep2_boundform (m : Nat) (hm : 4 ≤ m) :
    (m * m + 2 * m + 10 - 2) * (m * m + 2 * m + 10 - 1) / 2 + 1
      < PhiAssemblySharp ((m * m + 2 * m + 10) * (m * m + 2 * m + 10))
          (precTower 4) (Nat.pair m m) :=
  sharp_precTower4_crossing m (m * m + 2 * m + 10) (by omega)

/-- Actuals at the squared gadget: tmCost queries are 0
(banked sq_cross_precTower4 second component, cited). -/
theorem sharp_sq_actual_zero (m k : Nat) (hm : 4 ≤ m)
    (hk1 : m * m + m + 9 ≤ k) (hk2 : k ≤ m * m + m + 10) :
    (tmCost (fun _ => false) (k * k) (precTower 4) (Nat.pair m m)).2 = 0 := by
  have h := (sq_cross_precTower4 m k hm hk1 hk2).2
  rw [h]

theorem sharp_sq1_boundform_crossing_actual_zero (m : Nat) (hm : 4 ≤ m) :
    (m * m + m + 10 - 2) * (m * m + m + 10 - 1) / 2 + 1
        < PhiAssemblySharp ((m * m + m + 10) * (m * m + m + 10))
          (precTower 4) (Nat.pair m m)
      ∧ (tmCost (fun _ => false) ((m * m + m + 10) * (m * m + m + 10))
          (precTower 4) (Nat.pair m m)).2 = 0 :=
  ⟨sharp_sq1_crossing_boundform m hm,
    sharp_sq_actual_zero m (m * m + m + 10) hm (by omega) le_rfl⟩

theorem rank_rfindNest_eq : ∀ n, rank (rfindNest n) = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show rank (rfindNest n) + 1 = n + 1
    rw [ih]

/-- Product-clock bound-form crossing at rfindNest under Sharp:
altQ d is below the sharp bound at fuel 3d+4 for every d >= 1
(bound-form crossing; actuals <= 1 below). -/
theorem sharp_prod_crossing_boundform (d : Nat) (hd : 1 ≤ d) :
    altQ d < PhiAssemblySharp (3 * d + 4) (rfindNest (3 * d + 3)) 0 := by
  have hrank : rank (rfindNest (3 * d + 3)) = 3 * d + 3 :=
    rank_rfindNest_eq _
  have hEnv : 3 * d + 4
      ≤ PhiAssemblyEnv (3 * d + 4) (rfindNest (3 * d + 3)) 0 :=
    le_trans (Nat.le_max_left _ _) (le_PhiAssemblyEnv _ _ _)
  have hsqrt : 2 ≤ Nat.sqrt (PhiAssemblyEnv (3 * d + 4)
      (rfindNest (3 * d + 3)) 0) := by
    have h1 : Nat.sqrt (3 * d + 4)
        ≤ Nat.sqrt (PhiAssemblyEnv (3 * d + 4) (rfindNest (3 * d + 3)) 0) :=
      Nat.sqrt_le_sqrt hEnv
    have h2 : 2 ≤ Nat.sqrt (3 * d + 4) := Nat.le_sqrt.mpr (by omega)
    omega
  have hSharp_ge : 5 ^ (3 * d + 4)
      ≤ PhiAssemblySharp (3 * d + 4) (rfindNest (3 * d + 3)) 0 := by
    unfold PhiAssemblySharp PhiAssemblySharpSub
    calc 5 ^ (3 * d + 4)
        ≤ (Nat.sqrt (PhiAssemblyEnv (3 * d + 4) (rfindNest (3 * d + 3)) 0) + 3)
          ^ (rank (rfindNest (3 * d + 3)) + 1) := by
          rw [hrank]
          exact le_trans (Nat.pow_le_pow_left (by omega) _)
            (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ codeSize (rfindNest (3 * d + 3))
          * (PhiAssemblyEnv (3 * d + 4) (rfindNest (3 * d + 3)) 0 + 3)
            ^ (rank (rfindNest (3 * d + 3)) + 1)
          * (Nat.sqrt (PhiAssemblyEnv (3 * d + 4) (rfindNest (3 * d + 3)) 0) + 3)
            ^ (rank (rfindNest (3 * d + 3)) + 1)
          * 3 ^ (rank (rfindNest (3 * d + 3))) :=
        le_trans (Nat.le_mul_of_pos_left _
          (Nat.mul_pos (codeSize_pos _)
            (Nat.pow_pos (show (0 : Nat)
              < PhiAssemblyEnv (3 * d + 4) (rfindNest (3 * d + 3)) 0 + 3 by omega))))
          (Nat.le_mul_of_pos_right _
            (Nat.pow_pos (show (0 : Nat) < 3 by norm_num)))
  have halt : altQ d ≤ 5 * 3 ^ d := by
    have h := altQ_eq d
    omega
  calc altQ d ≤ 5 * 3 ^ d := halt
    _ ≤ 5 * 5 ^ d := Nat.mul_le_mul_left 5
        (Nat.pow_le_pow_left (by norm_num) d)
    _ = 5 ^ (d + 1) := by rw [pow_succ']
    _ < 5 ^ (3 * d + 4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    _ ≤ PhiAssemblySharp (3 * d + 4) (rfindNest (3 * d + 3)) 0 := hSharp_ge

/-- Actuals at the product gadget: rfindNest queries <= 1
(banked integrated rfindNest query bound, cited). -/
theorem sharp_prod_actual_le_one (d : Nat) (hd : 1 ≤ d) :
    queriesEmpty (3 * d + 4) (rfindNest (3 * d + 3)) 0 ≤ 1 := by
  have hdef : rfindNest (3 * d + 3) = .rfind' (rfindNest (3 * d + 2)) := rfl
  rw [hdef]
  exact queries_rfind'_rfindNest_le_one (3 * d + 2) 0 (3 * d + 4)

theorem sharp_prod_boundform_crossing_actual_le_one (d : Nat) (hd : 1 ≤ d) :
    altQ d < PhiAssemblySharp (3 * d + 4) (rfindNest (3 * d + 3)) 0
      ∧ queriesEmpty (3 * d + 4) (rfindNest (3 * d + 3)) 0 ≤ 1 :=
  ⟨sharp_prod_crossing_boundform d hd, sharp_prod_actual_le_one d hd⟩

#print axioms PhiAssembly_le_PhiAssemblySharp
#print axioms sharp_precTower4_crossing
#print axioms sharp_sq1_boundform_crossing_actual_zero
#print axioms sharp_prod_boundform_crossing_actual_le_one


/-! ## Comparison obstructions (loop_clockfreephi_10): prec/comp
term comparisons fail on successful trajectories (kernel
counterexamples by decide on concrete instances).

CE1: at `cf = .prec .query .query`, `cg = .pair .succ .succ`,
fuel 149, input 3, the comp evaluation succeeds
(`OEvalnQ .. 25 (.comp cf cg) 3 = some (0, 9)`), the cg output
is `pair 4 4 = 24`, the PhiStepP prec effort at 24 is 25
(quadratic snd unrolling through the PhiP prev chain), while
PhiAuxStep's comp clause clamps the cf effort to
`min (EBSumOfC .. 24) (Bnd cf 149) = Bnd cf 149 = 15`, giving
PhiAuxStep total 17 < 25: `PhiStepP <= PhiAuxStep` fails on a
successful trajectory.
CE2 (reverse): at `.prec .query .query`, fuel 3, input 2
(snd 0), the prec evaluation succeeds with 1 query, PhiStepP
term is 1, while PhiAuxStep's ungated prec clause (double sum
over `i <= sqrt F` plus the PhiAux prev chain) is 8:
`PhiAuxStep <= PhiStepP` fails on a successful trajectory.
CE3 (comp, C = 1): PhiCompEnv at the CE1 instance is 48 while
the banked min-form Phi there is <= PhiRec = 25, so
`PhiAssembly (.comp cf cg) <= Phi (.comp cf cg)` fails at
C = 1 (PhiAssembly comp is PhiCompEnv by the loop_08 def). -/


/-! ## Kernel helpers for CE replacement (loop_clockfreephi_14b)

Exact square values for the PhiP/PhiRec prev chains at
`.prec .query .query`, the prec-query evaluation at concrete
guards, and the PhiAuxStep/Bnd bounds at the CE1 instance —
all kernel, replacing the loop_10a `native-decide` proofs
(statements unchanged). -/

theorem EBSumOfC_const_val (c B : Nat) :
    EBSumOfC (fun _ => c) B = (B + 1) * c := by
  induction B with
  | zero => simp [EBSumOfC]
  | succ B ih =>
    simp only [EBSumOfC]
    rw [ih]
    ring

theorem PhiP_prec_query_query_sq : ∀ (j F a : Nat), j < F →
    PhiP F (.prec .query .query) (Nat.pair a j) = (j + 1) ^ 2 := by
  intro j
  induction j with
  | zero =>
    intro F a hF
    cases F with
    | zero => omega
    | succ F' =>
      rw [PhiP_succ, PhiP_prec_eq]
      simp [Nat.unpair_pair, PhiStepP]
  | succ j ih =>
    intro F a hF
    cases F with
    | zero => omega
    | succ F' =>
      have hprev := ih F' a (by omega)
      have hcg : (fun j' => PhiStepP (PhiP F') F' .query
          (Nat.pair a (Nat.pair j' (out0Val (.prec .query .query)
            (Nat.pair a j') F')))) = fun _ => 1 :=
        funext fun j' => rfl
      have hcf : PhiStepP (PhiP F') F' .query a = 1 := rfl
      rw [PhiP_succ, PhiP_prec_eq]
      simp only [Nat.unpair_pair]
      rw [if_neg (by omega : ¬ (j + 1 = 0)), hcf, hcg, EBSumOfC_const_val]
      simp only [Nat.add_sub_cancel]
      rw [hprev]
      ring

theorem PhiRec_prec_query_query_sq : ∀ (j F a : Nat), j < F →
    PhiRec F (.prec .query .query) (Nat.pair a j) = (j + 1) ^ 2 := by
  intro j
  induction j with
  | zero =>
    intro F a hF
    cases F with
    | zero => omega
    | succ F' =>
      rw [PhiRec_succ, PhiStep_prec]
      simp [Nat.unpair_pair, PhiStep]
  | succ j ih =>
    intro F a hF
    cases F with
    | zero => omega
    | succ F' =>
      have hprev := ih F' a (by omega)
      have hcg : (fun j' => PhiStep (PhiRec F') F' .query
          (Nat.pair a (Nat.pair j' (out0Val (.prec .query .query)
            (Nat.pair a j') F')))) = fun _ => 1 :=
        funext fun j' => rfl
      have hcf : PhiStep (PhiRec F') F' .query a = 1 := rfl
      rw [PhiRec_succ, PhiStep_prec]
      simp only [Nat.unpair_pair]
      rw [if_neg (by omega : ¬ (j + 1 = 0)), hcf, hcg, EBSumOfC_const_val]
      simp only [Nat.add_sub_cancel]
      rw [hprev]
      ring

theorem pair_succ_succ_eval : ∀ (F : Nat), 4 ≤ F →
    OEvalnQ (fun _ => false) F (.pair .succ .succ) 3
      = some (Nat.pair 4 4, 0) := by
  intro F hF
  obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show 3 ≤ F' by omega]

theorem prec_query_query_eval : ∀ (j F a : Nat),
    (∀ j', j' ≤ j → Nat.pair a (Nat.pair (j' - 1) 0) + (j - j') + 1 ≤ F) →
    OEvalnQ (fun _ => false) F (.prec .query .query) (Nat.pair a j)
      = some (0, 2 * j + 1) := by
  intro j
  induction j with
  | zero =>
    intro F a H
    have hF : 1 ≤ F := by have h0 := H 0 le_rfl; omega
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have h0 := H 0 le_rfl
    simp only [show (0 : Nat) - 1 = 0 from rfl, Nat.sub_self] at h0
    have hpair : Nat.pair a (Nat.pair 0 0) ≤ F' := by omega
    have haF : a ≤ F' := le_trans (le_fst_pair a _) hpair
    have hf : OEvalnQ (fun _ => false) (F' + 1) .query a = some (0, 1) := by
      simp [OEvalnQ, haF]
    have htop : Nat.pair a 0 ≤ F' :=
      le_trans (pair_mono_local le_rfl (Nat.zero_le _)) hpair
    show OEvalnQ (fun _ => false) (F' + 1) (.prec .query .query)
      (Nat.pair a 0) = some (0, 1)
    simp [OEvalnQ, htop, hf]
  | succ j ih =>
    intro F a H
    have hF : 1 ≤ F := by have hh := H (j + 1) le_rfl; omega
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have htopj : Nat.pair a (Nat.pair j 0) ≤ F' := by
      have hh := H (j + 1) le_rfl
      simp only [Nat.add_sub_cancel, Nat.sub_self] at hh
      omega
    have htop : Nat.pair a (j + 1) ≤ F' := by
      cases j with
      | zero =>
        show Nat.pair a 1 ≤ F'
        have hh0 := H 0 (by omega)
        simp only [show (0 : Nat) - 1 = 0 from rfl] at hh0
        have h00 : Nat.pair (0 : Nat) 0 = 0 := by decide
        rw [h00] at hh0
        have hle : Nat.pair a 1 ≤ Nat.pair a 0 + 1 := by
          rw [pair_eq, pair_eq]
          split_ifs <;> omega
        omega
      | succ j =>
        have hle1 : j + 2 ≤ Nat.pair (j + 1) 0 := by
          rw [pair_eq, if_neg (Nat.not_lt_zero _)]
          have hge : j + 1 ≤ (j + 1) * (j + 1) :=
            Nat.le_mul_of_pos_right _ (by omega)
          omega
        exact le_trans (pair_mono_local le_rfl hle1) htopj
    have hf : OEvalnQ (fun _ => false) (F' + 1) .query a = some (0, 1) := by
      have haF : a ≤ F' := le_trans (le_fst_pair a _) htopj
      simp [OEvalnQ, haF]
    have hrec : OEvalnQ (fun _ => false) F' (.prec .query .query)
        (Nat.pair a j) = some (0, 2 * j + 1) := by
      refine ih F' a (fun j' hj' => ?_)
      have hh := H j' (by omega)
      omega
    have hg : OEvalnQ (fun _ => false) (F' + 1) .query
        (Nat.pair a (Nat.pair j 0)) = some (0, 1) := by
      simp [OEvalnQ, htopj]
    simp [OEvalnQ, htop, htopj, hf, hrec, hg] <;> ring

theorem PhiAuxStep_prec_query_query_pair44_ge :
    70 ≤ PhiAuxStep (PhiAux 148) 148 (.prec .query .query) (Nat.pair 4 4) := by
  rw [PhiAuxStep_prec]
  simp only [Nat.unpair_pair]
  have hcf : PhiAuxStep (PhiAux 148) 148 .query 4 = 1 := rfl
  have hcg : (fun j => EBSumOfC
        (fun i => PhiAuxStep (PhiAux 148) 148 .query
          (Nat.pair 4 (Nat.pair j i))) (Nat.sqrt 148))
      = fun _ => (Nat.sqrt 148 + 1) * 1 := by
    funext j
    have hi : (fun i => PhiAuxStep (PhiAux 148) 148 .query
          (Nat.pair 4 (Nat.pair j i))) = fun _ => 1 :=
      funext fun i => rfl
    rw [hi, EBSumOfC_const_val]
  rw [hcf, hcg, EBSumOfC_const_val]
  have hs : 12 ≤ Nat.sqrt 148 := Nat.le_sqrt.mpr (by norm_num)
  omega

theorem Bnd_prec_query_query_149_le :
    Bnd (.prec .query .query) (148 + 1) ≤ 15 := by
  have hcs : codeSize (.prec .query .query) = 3 := by decide
  have hrR : rankR (.prec .query .query) = 0 := by decide
  have hrP : rankP (.prec .query .query) = 1 := by decide
  have hsqrt1 : Nat.sqrt (148 + 1) ≤ 12 := by
    have h := Nat.sqrt_le' (148 + 1)
    rw [pow_two] at h
    by_contra hc
    push_neg at hc
    have hle : 13 * 13 ≤ Nat.sqrt (148 + 1) * Nat.sqrt (148 + 1) :=
      Nat.mul_le_mul hc hc
    omega
  have hsqrt2 : Nat.sqrt 12 ≤ 3 := by
    have h := Nat.sqrt_le' 12
    rw [pow_two] at h
    by_contra hc
    push_neg at hc
    have hle : 4 * 4 ≤ Nat.sqrt 12 * Nat.sqrt 12 := Nat.mul_le_mul hc hc
    omega
  have hbf : bfP (148 + 1) ≤ 5 := by
    unfold bfP
    have hle : Nat.sqrt (Nat.sqrt (148 + 1)) ≤ 3 :=
      le_trans (Nat.sqrt_le_sqrt hsqrt1) hsqrt2
    omega
  unfold Bnd
  rw [hcs, hrR, hrP]
  simp only [pow_zero, pow_one, Nat.mul_one]
  exact Nat.mul_le_mul le_rfl hbf

theorem OEvalnQ_comp_of_eval : ∀ (F : Nat) (cf cg : OCode) (x y z q r : Nat),
    x < F → OEvalnQ (fun _ => false) F cg x = some (y, q) →
    OEvalnQ (fun _ => false) F cf y = some (z, r) →
    OEvalnQ (fun _ => false) F (.comp cf cg) x = some (z, q + r) := by
  intro F cf cg x y z q r hx hg hf
  obtain ⟨G, rfl⟩ : ∃ G, F = G + 1 := ⟨F - 1, by omega⟩
  simp [OEvalnQ, show x ≤ G by omega, hg, hf]

theorem prec_cmp_CE1_success :
    OEvalnQ (fun _ => false) 149
      (.comp (.prec .query .query) (.pair .succ .succ)) 3
      = some (0, 9) := by
  have hg := pair_succ_succ_eval 149 (by norm_num)
  have hf : OEvalnQ (fun _ => false) 149 (.prec .query .query)
      (Nat.pair 4 4) = some (0, 9) :=
    prec_query_query_eval 4 149 4 (by
      intro j' hj'
      interval_cases j' <;> decide)
  exact OEvalnQ_comp_of_eval 149 _ _ 3 _ 0 0 9 (by norm_num) hg hf

theorem prec_cmp_CE1_not_le :
    ¬ PhiStepP (PhiP 148) 148
        (.comp (.prec .query .query) (.pair .succ .succ)) 3
      ≤ PhiAuxStep (PhiAux 148) 148
        (.comp (.prec .query .query) (.pair .succ .succ)) 3 := by
  intro h
  have hcgP : PhiStepP (PhiP 148) 148 (.pair .succ .succ) 3 = 0 := rfl
  have hout : out0Val (.pair .succ .succ) 3 (148 + 1) = Nat.pair 4 4 :=
    (out0Val_spec _ _ _ _ _ (pair_succ_succ_eval (148 + 1) (by norm_num))).symm
  have hP : PhiStepP (PhiP 148) 148
        (.comp (.prec .query .query) (.pair .succ .succ)) 3 = 25 := by
    rw [PhiStepP_comp, hcgP, hout]
    have hh : PhiStepP (PhiP 148) 148 (.prec .query .query) (Nat.pair 4 4)
        = (4 + 1) ^ 2 := by
      have hhs := PhiP_succ 148 (.prec .query .query) (Nat.pair 4 4)
      rw [← hhs]
      exact PhiP_prec_query_query_sq 4 149 4 (by norm_num)
    rw [hh]
    norm_num
  have hcgA : PhiAuxStep (PhiAux 148) 148 (.pair .succ .succ) 3 = 2 := rfl
  have hA : PhiAuxStep (PhiAux 148) 148
        (.comp (.prec .query .query) (.pair .succ .succ)) 3
      = 2 + Bnd (.prec .query .query) (148 + 1) := by
    rw [PhiAuxStep_comp, hcgA]
    have hv : vBoundU (148 + 1) (.pair .succ .succ) 3 = 24 := by decide
    rw [hv, min_eq_right (le_trans Bnd_prec_query_query_149_le
      (le_trans (by norm_num)
        (le_trans PhiAuxStep_prec_query_query_pair44_ge
          (le_EBSumOfC (g := PhiAuxStep (PhiAux 148) 148 (.prec .query .query))
            (B := 24) (z := Nat.pair 4 4) (by decide)))))]
  have hB := Bnd_prec_query_query_149_le
  omega

theorem prec_cmp_CE2_success :
    OEvalnQ (fun _ => false) 3 (.prec .query .query) 2
      = some (0, 1) := by
  have hf : OEvalnQ (fun _ => false) 3 .query 1 = some (0, 1) := by
    simp [OEvalnQ]
  have h2 : (2 : Nat) = Nat.pair 1 0 := by decide
  rw [h2]
  have htop : Nat.pair 1 0 ≤ 2 := by decide
  simp [OEvalnQ, htop, hf]

theorem prec_cmp_CE2_not_le :
    ¬ PhiAuxStep (PhiAux 2) 2 (.prec .query .query) 2
      ≤ PhiStepP (PhiP 2) 2 (.prec .query .query) 2 := by
  intro h
  have hP : PhiStepP (PhiP 2) 2 (.prec .query .query) 2 = 1 := by
    rw [show (2 : Nat) = Nat.pair 1 0 from by decide, PhiP_prec_eq]
    simp [Nat.unpair_pair, PhiStepP]
  have hA : 3 ≤ PhiAuxStep (PhiAux 2) 2 (.prec .query .query) 2 := by
    show 3 ≤ PhiAuxStep (PhiAux 2) 2 (.prec .query .query) (Nat.pair 1 0)
    rw [PhiAuxStep_prec]
    simp only [Nat.unpair_pair]
    have hq : PhiAuxStep (PhiAux 2) 2 .query 1 = 1 := rfl
    have hcg : (fun j => EBSumOfC
          (fun i => PhiAuxStep (PhiAux 2) 2 .query (Nat.pair 1 (Nat.pair j i)))
          (Nat.sqrt 2)) = fun _ => (Nat.sqrt 2 + 1) * 1 := by
      funext j
      have hi : (fun i => PhiAuxStep (PhiAux 2) 2 .query
            (Nat.pair 1 (Nat.pair j i))) = fun _ => 1 :=
        funext fun i => rfl
      rw [hi, EBSumOfC_const_val]
    rw [hq, hcg, EBSumOfC_const_val]
    have hs2 : 1 ≤ Nat.sqrt 2 := Nat.le_sqrt.mpr (by norm_num)
    omega
  omega

theorem comp_env_not_le_phi_instance :
    ¬ PhiCompEnv 25 (.prec .query .query) (.pair .succ .succ) 3
      ≤ Phi 25 (.comp (.prec .query .query) (.pair .succ .succ)) 3 := by
  intro h
  have hEnv : PhiCompEnv 25 (.prec .query .query) (.pair .succ .succ) 3
      = 48 := by
    norm_num [PhiCompEnv, PsiEnv, vBoundU, erank, codeSize, rank,
      show Nat.pair 4 4 = 24 from by decide]
  have hPhi : Phi 25 (.comp (.prec .query .query) (.pair .succ .succ)) 3
      ≤ 25 := by
    refine le_trans (Phi_le_PhiRec 25 _ 3) ?_
    have hRec : PhiRec 25 (.comp (.prec .query .query) (.pair .succ .succ)) 3
        = 25 := by
      rw [PhiRec_succ, PhiStep_comp]
      have hcg : PhiStep (PhiRec 24) 24 (.pair .succ .succ) 3 = 0 := rfl
      have hout : out0Val (.pair .succ .succ) 3 (24 + 1) = Nat.pair 4 4 :=
        (out0Val_spec _ _ _ _ _
          (pair_succ_succ_eval (24 + 1) (by norm_num))).symm
      have hh : PhiStep (PhiRec 24) 24 (.prec .query .query) (Nat.pair 4 4)
          = (4 + 1) ^ 2 := by
        have hhs := PhiRec_succ 24 (.prec .query .query) (Nat.pair 4 4)
        rw [← hhs]
        exact PhiRec_prec_query_query_sq 4 25 4 (by norm_num)
      rw [hcg, hout, hh]
      norm_num
    exact le_of_eq hRec
  rw [hEnv] at h
  omega

#print axioms prec_cmp_CE1_success
#print axioms prec_cmp_CE1_not_le
#print axioms prec_cmp_CE2_success
#print axioms prec_cmp_CE2_not_le
#print axioms comp_env_not_le_phi_instance



/-! ## PhiRec rep2 crossing discharge (loop_clockfreephi_10b)

The PhiSubst `hPhiRecCrossRep` input (ff95841a: gadgetSq1 /
gadgetSq0 crossing for the PhiRec component at the corrected
representatives `k = m*m+2*m+10`, `k0 = m*m+2*m+9`, input
`pair m m`) is DISCHARGED here for the banked PhiRec: the
PhiRec value at precTower 4 dominates LB 4 m
(PhiStep_precTower_ge), and LB 4 m exceeds the squared
representatives by the LB 2/LB 3 chain below (LB 4 m is a
4-fold pair tower in m).  This is a PhiRec-component crossing;
it does not by itself give the min-form Phi crossing at rep2
(the banked min-form crossing at rep1 `m*m+m+10` is already
unconditional via sq1_cross), and it does not transfer through
PhiAssembly (comparison obstructed, loop_10a). -/

theorem sq_le_pair_sub (S : Nat) : (S - 1) * (S - 1) ≤ Nat.pair (S - 1) 0 := by
  rw [pair_eq, if_neg (by omega)]
  omega

theorem LB2_ge_sq_sub_one : ∀ S, (S - 1) * (S - 1) ≤ LB 2 S := by
  intro S
  have hpair := sq_le_pair_sub S
  show (S - 1) * (S - 1) ≤ (S + 1) + ((Nat.pair (S - 1) 0 + 1) + 1)
  omega

theorem LB3_ge : ∀ S, ((S - 1) * (S - 1) - 1) * ((S - 1) * (S - 1) - 1)
    ≤ LB 3 S := by
  intro S
  have hpair : (S - 1) * (S - 1) ≤ Nat.pair (S - 1) 0 := sq_le_pair_sub S
  have hbase : (S - 1) * (S - 1) - 1 ≤ Nat.pair (S - 1) 0 - 1 := by omega
  have h2 := Nat.pow_le_pow_left hbase 2
  rw [pow_two, pow_two] at h2
  exact le_trans h2 (le_trans (LB2_ge_sq_sub_one (Nat.pair (S - 1) 0))
    (Nat.le_add_left _ _))

theorem LB4_gt_rep (m k : Nat) (hm : 4 ≤ m)
    (hk : k ≤ ((m - 1) * (m - 1) + (m - 2)) ^ 2 - 1) :
    k * k < LB 4 m := by
  have hP : (m - 1) * (m - 1) + (m - 1) ≤ Nat.pair (m - 1) 0 := by
    rw [pair_eq, if_neg (by omega)]
    omega
  have hbase : ((m - 1) * (m - 1) + (m - 2)) ^ 2 - 1
      ≤ ((Nat.pair (m - 1) 0 - 1) * (Nat.pair (m - 1) 0 - 1) - 1) := by
    have h1 : (m - 1) * (m - 1) + (m - 2) ≤ Nat.pair (m - 1) 0 - 1 := by
      omega
    have h2 : ((m - 1) * (m - 1) + (m - 2)) ^ 2
        ≤ (Nat.pair (m - 1) 0 - 1) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have hsq : (Nat.pair (m - 1) 0 - 1) ^ 2
        = (Nat.pair (m - 1) 0 - 1) * (Nat.pair (m - 1) 0 - 1) := by ring
    omega
  have hdef : LB 4 m = (m + 1) + LB 3 (Nat.pair (m - 1) 0) := rfl
  have hle : k * k ≤ LB 3 (Nat.pair (m - 1) 0) := by
    refine le_trans (Nat.mul_le_mul hk hk) ?_
    have h2 := Nat.pow_le_pow_left hbase 2
    rw [pow_two (((m - 1) * (m - 1) + (m - 2)) ^ 2 - 1),
      pow_two ((Nat.pair (m - 1) 0 - 1) * (Nat.pair (m - 1) 0 - 1) - 1)] at h2
    exact le_trans h2 (LB3_ge (Nat.pair (m - 1) 0))
  omega

theorem rep2_le_bound (m : Nat) (hm : 4 ≤ m) :
    m * m + 2 * m + 10 ≤ ((m - 1) * (m - 1) + (m - 2)) ^ 2 - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 4 := ⟨m - 4, by omega⟩
  show (t + 4) * (t + 4) + 2 * (t + 4) + 10
    ≤ ((t + 3) * (t + 3) + (t + 2)) ^ 2 - 1
  have h1 : t + 6 ≤ (t + 3) * (t + 3) + (t + 2) := by
    have hexp : (t + 3) * (t + 3) + (t + 2) = t * t + 7 * t + 11 := by ring
    omega
  have h2 : (t + 6) ^ 2 ≤ ((t + 3) * (t + 3) + (t + 2)) ^ 2 :=
    Nat.pow_le_pow_left h1 2
  have hexp3 : (t + 6) ^ 2 = t * t + 12 * t + 36 := by ring
  have hexp0 : (t + 4) * (t + 4) = t * t + 8 * t + 16 := by ring
  omega

theorem gadgetSq1_le_sq_of (k : Nat) (hk : 2 ≤ k) :
    (k - 2) * (k - 1) / 2 + 1 ≤ k * k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  show (t + 2 - 2) * (t + 2 - 1) / 2 + 1 ≤ (t + 2) * (t + 2)
  have hdiv : t * (t + 1) / 2 ≤ t * (t + 1) := Nat.div_le_self _ _
  have hexp : (t + 2) * (t + 2) = t * (t + 1) + (3 * t + 4) := by ring
  have he : t + 2 - 2 = t := by omega
  have he2 : t + 2 - 1 = t + 1 := by omega
  rw [he, he2]
  omega

theorem gadgetSq0_le_sq_of (k : Nat) (hk : 3 ≤ k) :
    (k - 3) * (k - 2) / 2 + 1 ≤ k * k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
  show (t + 3 - 3) * (t + 3 - 2) / 2 + 1 ≤ (t + 3) * (t + 3)
  have hdiv : t * (t + 1) / 2 ≤ t * (t + 1) := Nat.div_le_self _ _
  have hexp : (t + 3) * (t + 3) = t * (t + 1) + (5 * t + 9) := by ring
  have he : t + 3 - 3 = t := by omega
  have he2 : t + 3 - 2 = t + 1 := by omega
  rw [he, he2]
  omega

theorem PhiRec_cross_rep2 (m : Nat) (hm : 4 ≤ m) :
    (m * m + 2 * m + 10 - 2) * (m * m + 2 * m + 10 - 1) / 2 + 1
        < PhiRec ((m * m + 2 * m + 10) * (m * m + 2 * m + 10))
          (precTower 4) (Nat.pair m m)
      ∧ (m * m + 2 * m + 9 - 3) * (m * m + 2 * m + 9 - 2) / 2 + 1
        < PhiRec ((m * m + 2 * m + 9) * (m * m + 2 * m + 9))
          (precTower 4) (Nat.pair m m) := by
  have hPhiRec : ∀ k : Nat, 1 ≤ k →
      LB 4 m ≤ PhiRec (k * k) (precTower 4) (Nat.pair m m) := by
    intro k hk
    rw [show k * k = (k * k - 1) + 1 from by
      have hpos : 0 < k * k := Nat.mul_pos hk hk
      omega, PhiRec_succ]
    exact PhiStep_precTower_ge 4 _ _ m m (by omega)
  have hbound1 : m * m + 2 * m + 10 ≤ ((m - 1) * (m - 1) + (m - 2)) ^ 2 - 1 :=
    rep2_le_bound m hm
  have hbound0 : m * m + 2 * m + 9 ≤ ((m - 1) * (m - 1) + (m - 2)) ^ 2 - 1 :=
    le_trans (by omega) hbound1
  exact ⟨lt_of_le_of_lt (gadgetSq1_le_sq_of _ (by omega))
      (lt_of_lt_of_le (LB4_gt_rep m _ hm hbound1)
        (hPhiRec _ (by omega))),
    lt_of_le_of_lt (gadgetSq0_le_sq_of _ (by omega))
      (lt_of_lt_of_le (LB4_gt_rep m _ hm hbound0)
        (hPhiRec _ (by omega)))⟩

#print axioms LB4_gt_rep
#print axioms PhiRec_cross_rep2


/-! ## Visited-only charging (loop_clockfreephi_11a)

On successful prec trajectories the cg round inputs are
sqrt-bounded: the cg guard at fuel F+1 forces
`pair a (pair j i_j) <= F`, hence `i_j * i_j <= F`.  This is
the visited-input mechanism behind the prec cg sum (cf.
BothCollapse prec_rec_le_sqrt, loop_collapse_04, replayed in
spirit here with the empty oracle). -/

/-- On a successful prec evaluation at fuel F+1 on input
`pair a m`, every earlier round `j < m` succeeds at fuel F
with `out0Val` (the round output feeding the cg input)
at most `sqrt F`. -/
theorem prec_round_exists_le_sqrt : ∀ (m F : Nat) (cf cg : OCode)
    (a y q : Nat),
    OEvalnQ (fun _ => false) (F + 1) (.prec cf cg) (Nat.pair a m)
      = some (y, q) →
    ∀ j, j < m → ∃ z qz,
      OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a j)
        = some (z, qz)
      ∧ out0Val (.prec cf cg) (Nat.pair a j) F ≤ Nat.sqrt F := by
  intro m
  induction m with
  | zero =>
    intro F cf cg a y q h j hj
    exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    intro F cf cg a y q h j hj
    have hx : Nat.pair a (m + 1) ≤ F := by
      by_contra hgt
      push_neg at hgt
      rw [OEvalnQ_none_of_gt _ F _ _ hgt] at h
      simp at h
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
          by_cases hjm : j = m
          · refine ⟨i, qi, ?_, ?_⟩
            · rw [hjm]; exact hrec
            have hout : out0Val (.prec cf cg) (Nat.pair a m) F = i :=
              (out0Val_spec _ _ _ _ _ hrec).symm
            have hguard : Nat.pair a (Nat.pair m i) ≤ F := by
              by_contra hgt
              push_neg at hgt
              rw [OEvalnQ_none_of_gt _ F cg _ hgt] at hg
              simp at hg
            have hsq : i * i ≤ F :=
              le_trans (le_trans (sq_le_pair_right m i)
                (le_pair_right a _)) hguard
            rw [hjm, hout]
            exact Nat.le_sqrt.mpr hsq
          · have hjm' : j < m := by omega
            cases F with
            | zero => simp [OEvalnQ] at hrec
            | succ F' =>
              obtain ⟨z, qz, hz, hzle⟩ := ih F' cf cg a i qi hrec j hjm'
              refine ⟨z, qz,
                OEvalnQ_persist_le_rfind (Nat.le_succ F') _ _ _ _ hz, ?_⟩
              have hout : out0Val (.prec cf cg) (Nat.pair a j) (F' + 1) = z :=
                (out0Val_spec _ _ _ _ _
                  (OEvalnQ_persist_le_rfind (Nat.le_succ F') _ _ _ _ hz)).symm
              rw [hout]
              have hout' : out0Val (.prec cf cg) (Nat.pair a j) F' = z :=
                (out0Val_spec _ _ _ _ _ hz).symm
              rw [hout'] at hzle
              exact le_trans hzle (Nat.sqrt_le_sqrt (Nat.le_succ F'))

theorem EBSumOfC_le_of_bound {g h : Nat → Nat} (B : Nat)
    (hgh : ∀ j, j ≤ B → g j ≤ h j) :
    EBSumOfC g B ≤ EBSumOfC h B := by
  induction B with
  | zero => exact hgh 0 le_rfl
  | succ B ih =>
    simp only [EBSumOfC]
    exact Nat.add_le_add (ih (fun j hj => hgh j (by omega)))
      (hgh (B + 1) le_rfl)

/-- Visited-only charging for the PhiStepP prec cg sum: on a
successful prec evaluation, each actual cg round term (at the
visited input `pair fst (pair j i_j)`, `i_j <= sqrt F`) is
charged to its slot in the full sqrt-range double sum. -/
theorem PhiStepP_prec_cg_sum_le_double_sum_of_succ {F : Nat}
    {cf cg : OCode} {x y q : Nat}
    (hm : 1 <= x.unpair.2)
    (h : OEvalnQ (fun _ => false) (F + 1) (.prec cf cg) x = some (y, q)) :
    EBSumOfC (fun j => PhiStepP (PhiP F) F cg
        (Nat.pair x.unpair.1
          (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
        (x.unpair.2 - 1)
      ≤ EBSumOfC (fun j => EBSumOfC
          (fun i => PhiStepP (PhiP F) F cg
            (Nat.pair x.unpair.1 (Nat.pair j i))) (Nat.sqrt F))
          (x.unpair.2 - 1) := by
  obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
    ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
  simp only [Nat.unpair_pair] at hm ⊢
  refine EBSumOfC_le_of_bound _ (fun j hj => ?_)
  obtain ⟨z, qz, hz, hzle⟩ :=
    prec_round_exists_le_sqrt m F cf cg a y q h j (by omega)
  exact le_EBSumOfC (g := fun i => PhiStepP (PhiP F) F cg (Nat.pair a (Nat.pair j i))) hzle

/-- Conditional prec-node comparison: given step comparisons
for the cf term, every cg term, and the prev term on a
successful trajectory, the PhiStepP prec term is dominated by
the PhiAuxStep prec term with zero slack (cg rounds via
visited-only charging into the sqrt-range double sum, plus
the extra j = snd term of PhiAuxStep).  The comp node is the
sole breaker of the unconditional comparison (CE1 min-clamp);
see loop_10a. -/
theorem PhiStepP_prec_le_PhiAuxStep_prec_of_succ {F : Nat}
    {cf cg : OCode} {x y q : Nat}
    (h : OEvalnQ (fun _ => false) (F + 1) (.prec cf cg) x = some (y, q))
    (hcf : PhiStepP (PhiP F) F cf x.unpair.1
      ≤ PhiAuxStep (PhiAux F) F cf x.unpair.1)
    (hcg : ∀ z, PhiStepP (PhiP F) F cg z ≤ PhiAuxStep (PhiAux F) F cg z)
    (hprev : PhiP F (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))
      ≤ PhiAux F (.prec cf cg) (Nat.pair x.unpair.1 (x.unpair.2 - 1))) :
    PhiStepP (PhiP F) F (.prec cf cg) x
      ≤ PhiAuxStep (PhiAux F) F (.prec cf cg) x := by
  by_cases hsnd : x.unpair.2 = 0
  · rw [PhiP_prec_eq, if_pos hsnd, PhiAuxStep_prec, hsnd]
    omega
  · rw [PhiP_prec_eq, if_neg hsnd, PhiAuxStep_prec]
    have hcg2 : EBSumOfC (fun j => PhiStepP (PhiP F) F cg
          (Nat.pair x.unpair.1
            (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
          (x.unpair.2 - 1)
        ≤ EBSumOfC (fun j => EBSumOfC
            (fun i => PhiAuxStep (PhiAux F) F cg
              (Nat.pair x.unpair.1 (Nat.pair j i))) (Nat.sqrt F))
            x.unpair.2 := by
      refine le_trans (PhiStepP_prec_cg_sum_le_double_sum_of_succ (by omega) h) ?_
      refine le_trans (EBSumOfC_mono_f
        (fun j => EBSumOfC_mono_f (fun i => hcg _) _) _) ?_
      exact EBSumOfC_mono_B (Nat.sub_le _ _)
    have hcf2 : (x.unpair.2 + 1) * PhiStepP (PhiP F) F cf x.unpair.1
        ≤ (x.unpair.2 + 1) * PhiAuxStep (PhiAux F) F cf x.unpair.1 :=
      Nat.mul_le_mul_left _ hcf
    omega

#print axioms prec_round_exists_le_sqrt
#print axioms PhiStepP_prec_cg_sum_le_double_sum_of_succ
#print axioms PhiStepP_prec_le_PhiAuxStep_prec_of_succ


/-! ## Comp comparison round 2 + min-form rep2 crossing (loop_clockfreephi_11b)

Direction B holds with an explicit constant: min-form Phi at a
comp node is at most `PhiPsi`, and `PhiPsi (comp)` is absorbed
by `C * PhiCompEnv` since the envelope term is positive.
Direction A is refuted for every constant C at straight code:
Phi there is 0 while PhiCompEnv is positive. -/

theorem PsiEnv_pos (F : Nat) (c : OCode) (B : Nat) :
    0 < PsiEnv F c B := by
  unfold PsiEnv
  exact Nat.mul_pos (Nat.mul_pos (codeSize_pos c)
    (pow_pos (show 0 < Nat.sqrt F + 3 by omega) _)) (by omega)

theorem PhiCompEnv_pos (F : Nat) (cf cg : OCode) (x : Nat) :
    0 < PhiCompEnv F cf cg x := by
  have h := PsiEnv_pos F cg x
  unfold PhiCompEnv
  omega

/-- Comp comparison, direction B: `Phi ≤ C * PhiCompEnv` with
explicit `C = codeSize (comp cf cg) * (sqrt F + 3)^erank (comp
cf cg)` (the PhiPsi (comp) value, fFac at comp being 1). -/
theorem Phi_comp_le_const_mul_PhiCompEnv (F : Nat) (cf cg : OCode)
    (x : Nat) :
    Phi F (.comp cf cg) x
      ≤ (codeSize (.comp cf cg) * (Nat.sqrt F + 3) ^ (erank (.comp cf cg)))
        * PhiCompEnv F cf cg x := by
  have h1 := Phi_le_PhiPsi F (.comp cf cg) x
  have h2 : PhiPsi F (.comp cf cg) x
      = codeSize (.comp cf cg) * (Nat.sqrt F + 3) ^ (erank (.comp cf cg)) := by
    unfold PhiPsi
    simp [fFac]
  have h3 : 0 < PhiCompEnv F cf cg x := PhiCompEnv_pos F cf cg x
  calc Phi F (.comp cf cg) x ≤ PhiPsi F (.comp cf cg) x := h1
    _ = codeSize (.comp cf cg) * (Nat.sqrt F + 3) ^ (erank (.comp cf cg)) := h2
    _ ≤ (codeSize (.comp cf cg) * (Nat.sqrt F + 3) ^ (erank (.comp cf cg)))
        * PhiCompEnv F cf cg x := Nat.le_mul_of_pos_right _ h3

theorem PhiRec_comp_succ_succ (F x : Nat) :
    PhiRec F (.comp .succ .succ) x = 0 := by
  cases F with
  | zero => rfl
  | succ F => rw [PhiRec_succ, PhiStep_comp]; rfl

theorem Phi_comp_succ_succ (F x : Nat) :
    Phi F (.comp .succ .succ) x = 0 := by
  unfold Phi
  rw [PhiRec_comp_succ_succ]
  simp

/-- Comp comparison, direction A refuted for every constant C:
at straight code `.comp .succ .succ` the min-form Phi is 0
while PhiCompEnv is positive, so no `PhiCompEnv ≤ C * Phi`
holds (ratio unbounded, degenerate at straight code). -/
theorem not_PhiCompEnv_le_mul_Phi_succ_succ (C F x : Nat) :
    ¬ PhiCompEnv F .succ .succ x ≤ C * Phi F (.comp .succ .succ) x := by
  rw [Phi_comp_succ_succ, Nat.mul_zero]
  have hpos := PhiCompEnv_pos F .succ .succ x
  omega

/-- Extracted from the inline proof inside `sq1_cross` (rep1):
`k*k < PhiPsi` at precTower 4 for all k, m. -/
theorem sq_lt_PhiPsi_precTower4 (k m : Nat) :
    k * k < PhiPsi (k * k) (precTower 4) (Nat.pair m m) := by
  have her : erank (precTower 4) = 3 := erank_precTower_succ 3
  have hsz : codeSize (precTower 4) = 9 := codeSize_precTower 4
  have hfac : fFac (k * k) (precTower 4) (Nat.pair m m) = m + 1 := by
    show fFac (k * k) (.prec .query (precTower 3)) (Nat.pair m m) = m + 1
    simp [fFac, Nat.unpair_pair]
  have hsqrt : Nat.sqrt (k * k) = k := sqrt_mul_self_eq k
  have hpow3 : k * k ≤ (k + 3) * (k + 3) * (k + 3) := by
    have h1 : k * k ≤ (k + 3) * (k + 3) := Nat.mul_le_mul (by omega) (by omega)
    refine le_trans h1 ?_
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hpos : 0 < (k + 3) * (k + 3) * (k + 3) := by positivity
  show k * k < codeSize (precTower 4) * (Nat.sqrt (k * k) + 3) ^ (erank (precTower 4))
    * fFac (k * k) (precTower 4) (Nat.pair m m)
  rw [hsqrt, her, hsz, hfac]
  have hpow : (k + 3) ^ 3 = (k + 3) * (k + 3) * (k + 3) := by ring
  rw [hpow]
  nlinarith [hpow3, hpos, Nat.zero_le m]

/-- Extracted from the inline proof inside `sq1_cross` (rep1):
`k*k < Bnd` at precTower 4 for all k. -/
theorem sq_lt_Bnd_precTower4 (k : Nat) :
    k * k < Bnd (precTower 4) (k * k) := by
  have hsqrt : Nat.sqrt (k * k) = k := sqrt_mul_self_eq k
  have hrR : rankR (precTower 4) = 0 := rankR_precTower 4
  have hrP : rankP (precTower 4) = 4 := rankP_precTower 4
  have hsz : codeSize (precTower 4) = 9 := codeSize_precTower 4
  have hx2 : k ≤ (Nat.sqrt k + 2) * (Nat.sqrt k + 2) := by
    have hlt := Nat.lt_succ_sqrt k
    have hlt2 : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := by
      simpa [Nat.succ_eq_add_one, pow_two] using hlt
    have hle : (Nat.sqrt k + 1) * (Nat.sqrt k + 1)
        ≤ (Nat.sqrt k + 2) * (Nat.sqrt k + 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  show k * k < codeSize (precTower 4) * (bfR (k * k)) ^ (rankR (precTower 4))
    * (bfP (k * k)) ^ (rankP (precTower 4))
  simp only [Bnd, bfR, bfP, hsqrt, hrR, hrP, hsz]
  have h4 : (Nat.sqrt k + 2) ^ 4
      = ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) := by
    ring
  rw [h4]
  have hkk : k * k ≤ ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
      * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) := Nat.mul_le_mul hx2 hx2
  have hpos : 0 < ((Nat.sqrt k + 2) * (Nat.sqrt k + 2))
      * ((Nat.sqrt k + 2) * (Nat.sqrt k + 2)) := by positivity
  simp only [pow_zero, Nat.mul_one]
  nlinarith [hkk, hpos]

/-- Min-form Phi rep2 crossing DISCHARGED (both sq forms):
gadgetSq1-form at `k = m*m+2*m+10` and gadgetSq0-form at
`k0 = m*m+2*m+9` are below `Phi (k*k) (precTower 4) (pair m m)`
for `m ≥ 4`, via `PhiRec_cross_rep2` (loop_10b) for the PhiRec
component and the extracted PhiPsi/Bnd bounds above for the
other two min components (gadget ≤ k*k by
gadgetSq1_le_sq_of / gadgetSq0_le_sq_of). -/
theorem Phi_cross_rep2 (m : Nat) (hm : 4 ≤ m) :
    (m * m + 2 * m + 10 - 2) * (m * m + 2 * m + 10 - 1) / 2 + 1
        < Phi ((m * m + 2 * m + 10) * (m * m + 2 * m + 10))
          (precTower 4) (Nat.pair m m)
      ∧ (m * m + 2 * m + 9 - 3) * (m * m + 2 * m + 9 - 2) / 2 + 1
        < Phi ((m * m + 2 * m + 9) * (m * m + 2 * m + 9))
          (precTower 4) (Nat.pair m m) := by
  obtain ⟨hRec1, hRec0⟩ := PhiRec_cross_rep2 m hm
  constructor
  · refine lt_min hRec1 (lt_min ?_ ?_)
    · exact lt_of_le_of_lt (gadgetSq1_le_sq_of _ (by omega))
        (sq_lt_PhiPsi_precTower4 _ _)
    · exact lt_of_le_of_lt (gadgetSq1_le_sq_of _ (by omega))
        (sq_lt_Bnd_precTower4 _)
  · refine lt_min hRec0 (lt_min ?_ ?_)
    · exact lt_of_le_of_lt (gadgetSq0_le_sq_of _ (by omega))
        (sq_lt_PhiPsi_precTower4 _ _)
    · exact lt_of_le_of_lt (gadgetSq0_le_sq_of _ (by omega))
        (sq_lt_Bnd_precTower4 _)

#print axioms PsiEnv_pos
#print axioms Phi_comp_le_const_mul_PhiCompEnv
#print axioms not_PhiCompEnv_le_mul_Phi_succ_succ
#print axioms sq_lt_PhiPsi_precTower4
#print axioms sq_lt_Bnd_precTower4
#print axioms Phi_cross_rep2


/-! ## Visited charging with explicit slack (loop_clockfreephi_12a)

Strengthens loop_11's round lemma with the cg guard bound on
the actual visited cg inputs, then bounds the PhiStepP prec
cg sum by `snd * PhiAssemblySharp (F+1) cg F` (each visited
term is a PhiP value at an input `≤ F`), giving domination
of the visited sum by the PhiAuxStep sqrt double sum plus
that explicit slack.  The CE1 prec-subinstance values are
computed kernel-side (`decide`); the comp-node gap 8 there is
dominated by the same slack magnitude. -/

theorem prec_round_exists_guard_le : ∀ (m F : Nat) (cf cg : OCode)
    (a y q : Nat),
    OEvalnQ (fun _ => false) (F + 1) (.prec cf cg) (Nat.pair a m)
      = some (y, q) →
    ∀ j, j < m → ∃ z qz,
      OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair a j)
        = some (z, qz)
      ∧ out0Val (.prec cf cg) (Nat.pair a j) F ≤ Nat.sqrt F
      ∧ Nat.pair a (Nat.pair j
          (out0Val (.prec cf cg) (Nat.pair a j) F)) ≤ F := by
  intro m
  induction m with
  | zero =>
    intro F cf cg a y q h j hj
    exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    intro F cf cg a y q h j hj
    have hx : Nat.pair a (m + 1) ≤ F := by
      by_contra hgt
      push_neg at hgt
      rw [OEvalnQ_none_of_gt _ F _ _ hgt] at h
      simp at h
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
          by_cases hjm : j = m
          · have hout : out0Val (.prec cf cg) (Nat.pair a m) F = i :=
              (out0Val_spec _ _ _ _ _ hrec).symm
            have hguard : Nat.pair a (Nat.pair m i) ≤ F := by
              by_contra hgt
              push_neg at hgt
              rw [OEvalnQ_none_of_gt _ F cg _ hgt] at hg
              simp at hg
            have hsq : i * i ≤ F :=
              le_trans (le_trans (sq_le_pair_right m i)
                (le_pair_right a _)) hguard
            refine ⟨i, qi, ?_, ?_, ?_⟩
            · rw [hjm]; exact hrec
            · rw [hjm, hout]
              exact Nat.le_sqrt.mpr hsq
            · rw [hjm, hout]
              exact hguard
          · have hjm' : j < m := by omega
            cases F with
            | zero => simp [OEvalnQ] at hrec
            | succ F' =>
              obtain ⟨z, qz, hz, hzle, hguard⟩ :=
                ih F' cf cg a i qi hrec j hjm'
              have hout : out0Val (.prec cf cg) (Nat.pair a j) (F' + 1) = z :=
                (out0Val_spec _ _ _ _ _
                  (OEvalnQ_persist_le_rfind (Nat.le_succ F') _ _ _ _ hz)).symm
              have hout' : out0Val (.prec cf cg) (Nat.pair a j) F' = z :=
                (out0Val_spec _ _ _ _ _ hz).symm
              refine ⟨z, qz,
                OEvalnQ_persist_le_rfind (Nat.le_succ F') _ _ _ _ hz, ?_, ?_⟩
              · rw [hout]
                rw [hout'] at hzle
                exact le_trans hzle (Nat.sqrt_le_sqrt (Nat.le_succ F'))
              · rw [hout, ← hout']
                exact le_trans hguard (Nat.le_succ F')

theorem EBSumOfC_le_card_mul {g : Nat → Nat} {C B : Nat}
    (h : ∀ j, j ≤ B → g j ≤ C) :
    EBSumOfC g B ≤ (B + 1) * C := by
  induction B with
  | zero =>
    simp only [EBSumOfC]
    have h0 := h 0 le_rfl
    omega
  | succ B ih =>
    simp only [EBSumOfC]
    have ih' := ih (fun j hj => h j (by omega))
    have hB := h (B + 1) le_rfl
    have e : (B + 1 + 1) * C = (B + 1) * C + C := by ring
    omega

theorem PhiAssemblySharp_mono_x {F : Nat} (c : OCode) {x y : Nat}
    (hxy : x ≤ y) :
    PhiAssemblySharp F c x ≤ PhiAssemblySharp F c y := by
  unfold PhiAssemblySharp
  exact PhiAssemblySharpSub_mono_E
    (PhiAssemblyEnv_mono F F le_rfl c x y hxy)

/-- Visited-only charging bound: on a successful prec
trajectory with `snd ≥ 1`, the PhiStepP cg sum over actual
visited round inputs is at most `snd * PhiAssemblySharp
(F+1) cg F` — each visited cg input is `≤ F` by the guard
lemma, each term is a PhiP value, and PhiP is dominated by
the sharp closed form. -/
theorem PhiStepP_prec_cg_sum_le_snd_mul_sharp_of_succ {F : Nat}
    {cf cg : OCode} {x y q : Nat}
    (hm : 1 ≤ x.unpair.2)
    (h : OEvalnQ (fun _ => false) (F + 1) (.prec cf cg) x = some (y, q)) :
    EBSumOfC (fun j => PhiStepP (PhiP F) F cg
        (Nat.pair x.unpair.1
          (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
        (x.unpair.2 - 1)
      ≤ x.unpair.2 * PhiAssemblySharp (F + 1) cg F := by
  obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
    ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
  simp only [Nat.unpair_pair] at hm ⊢
  refine le_trans (EBSumOfC_le_card_mul (C := PhiAssemblySharp (F + 1) cg F)
    (fun j hj => ?_)) ?_
  · obtain ⟨z, qz, hz, hzle, hguard⟩ :=
      prec_round_exists_guard_le m F cf cg a y q h j (by omega)
    rw [← PhiP_succ]
    exact le_trans (PhiP_le_PhiAssemblySharp _ _ _)
      (PhiAssemblySharp_mono_x _ hguard)
  · rw [Nat.sub_add_cancel hm]

/-- Domination with explicit slack: the visited PhiStepP prec
cg sum is at most the PhiAuxStep sqrt double sum plus slack
`snd * PhiAssemblySharp (F+1) cg F` (here the slack alone
bounds the visited sum; the double-sum term is retained as
the comparison target shape). -/
theorem PhiStepP_prec_cg_sum_le_double_sum_add_slack_of_succ {F : Nat}
    {cf cg : OCode} {x y q : Nat}
    (hm : 1 ≤ x.unpair.2)
    (h : OEvalnQ (fun _ => false) (F + 1) (.prec cf cg) x = some (y, q)) :
    EBSumOfC (fun j => PhiStepP (PhiP F) F cg
        (Nat.pair x.unpair.1
          (Nat.pair j (out0Val (.prec cf cg) (Nat.pair x.unpair.1 j) F))))
        (x.unpair.2 - 1)
      ≤ EBSumOfC (fun j => EBSumOfC
          (fun i => PhiAuxStep (PhiAux F) F cg
            (Nat.pair x.unpair.1 (Nat.pair j i))) (Nat.sqrt F))
          (x.unpair.2 - 1)
        + x.unpair.2 * PhiAssemblySharp (F + 1) cg F :=
  le_trans (PhiStepP_prec_cg_sum_le_snd_mul_sharp_of_succ hm h)
    (Nat.le_add_left _ _)

/-- CE1 prec-subinstance kernel computation: at F = 148,
cf = cg = .query, x = pair 4 4 (snd 4), the visited cg sum
and the PhiAuxStep double sum are computed by `decide`
(query terms are 1 definitionally; no WF unfolding needed),
and the slack `4 * Sharp 149 .query 148` also dominates the
comp-node gap 8 of the banked CE1 values (25 vs 17, native
proofs in loop_10a carried). -/
theorem EBSumOfC_const (c B : Nat) :
    EBSumOfC (fun _ => c) B = (B + 1) * c := by
  induction B with
  | zero => simp [EBSumOfC]
  | succ B ih =>
    simp only [EBSumOfC]
    rw [ih]
    ring

theorem prec_cmp_CE1_slack_dominates_kernel :
    EBSumOfC (fun j => PhiStepP (PhiP 148) 148 .query
        (Nat.pair 4 (Nat.pair j
          (out0Val (.prec .query .query) (Nat.pair 4 j) 148)))) 3
      ≤ EBSumOfC (fun j => EBSumOfC
          (fun i => PhiAuxStep (PhiAux 148) 148 .query
            (Nat.pair 4 (Nat.pair j i))) (Nat.sqrt 148)) 3
        + 4 * PhiAssemblySharp 149 .query 148
    ∧ 8 ≤ 4 * PhiAssemblySharp 149 .query 148 := by
  have hv : (fun j => PhiStepP (PhiP 148) 148 .query
        (Nat.pair 4 (Nat.pair j
          (out0Val (.prec .query .query) (Nat.pair 4 j) 148))))
      = fun _ => 1 := funext fun j => rfl
  have hd : (fun j => EBSumOfC
        (fun i => PhiAuxStep (PhiAux 148) 148 .query
          (Nat.pair 4 (Nat.pair j i))) (Nat.sqrt 148))
      = fun _ => Nat.sqrt 148 + 1 := by
    funext j
    have hi : (fun i => PhiAuxStep (PhiAux 148) 148 .query
          (Nat.pair 4 (Nat.pair j i))) = fun _ => 1 :=
      funext fun i => rfl
    rw [hi, EBSumOfC_const]
    ring
  have hS : PhiAssemblySharp 149 .query 148
      = 152 * (Nat.sqrt 149 + 3) := by
    unfold PhiAssemblySharp PhiAssemblySharpSub
    simp only [PhiAssemblyEnv, codeSize, rank]
    norm_num
  constructor
  · rw [hv, hd, EBSumOfC_const, EBSumOfC_const]
    omega
  · rw [hS]
    omega

#print axioms prec_round_exists_guard_le
#print axioms PhiStepP_prec_cg_sum_le_snd_mul_sharp_of_succ
#print axioms PhiStepP_prec_cg_sum_le_double_sum_add_slack_of_succ
#print axioms prec_cmp_CE1_slack_dominates_kernel


/-! ## Substitution transfer under Sharp (loop_clockfreephi_12b)

Own-file corollaries packaging the banked unconditional Sharp
crossings at the PhiSubst input shapes: sq rep2 (both forms)
for PhiAssemblySharp, product d7 at rfindNest 24, and product
odd d at rfindNest (6s+6).  The min-form counterparts are
banked separately (`Phi_cross_rep2` loop_11, `prod_cross_d7`);
PhiSubst's abstract conditionals over `BoundFn` are not
imported here — dispositions are stated in the loop record. -/

theorem sharp_sq_cross_rep2 (m : Nat) :
    (m * m + 2 * m + 10 - 2) * (m * m + 2 * m + 10 - 1) / 2 + 1
        < PhiAssemblySharp ((m * m + 2 * m + 10) * (m * m + 2 * m + 10))
          (precTower 4) (Nat.pair m m)
      ∧ (m * m + 2 * m + 9 - 3) * (m * m + 2 * m + 9 - 2) / 2 + 1
        < PhiAssemblySharp ((m * m + 2 * m + 9) * (m * m + 2 * m + 9))
          (precTower 4) (Nat.pair m m) := by
  refine ⟨sharp_precTower4_crossing m _ (by omega), ?_⟩
  have hle : (m * m + 2 * m + 9 - 3) * (m * m + 2 * m + 9 - 2) / 2 + 1
      ≤ (m * m + 2 * m + 9 - 2) * (m * m + 2 * m + 9 - 1) / 2 + 1 := by
    have h1 : (m * m + 2 * m + 9 - 3) * (m * m + 2 * m + 9 - 2)
        ≤ (m * m + 2 * m + 9 - 2) * (m * m + 2 * m + 9 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  exact lt_of_le_of_lt hle
    (sharp_precTower4_crossing m _ (by omega))

theorem sharp_prod_cross_d7_rfindNest :
    altQ 7 < PhiAssemblySharp 25 (rfindNest 24) 0 :=
  sharp_prod_crossing_boundform 7 (by norm_num)

theorem sharp_prod_cross_odd_rfindNest (s : Nat) :
    altQ (2 * s + 1)
      < PhiAssemblySharp (3 * (2 * s + 1) + 4) (rfindNest (3 * (2 * s + 1) + 3)) 0 :=
  sharp_prod_crossing_boundform _ (by omega)

#print axioms sharp_sq_cross_rep2
#print axioms sharp_prod_cross_d7_rfindNest
#print axioms sharp_prod_cross_odd_rfindNest


/-! ## satCode stratum: Sharp lower bound at satCode codes (loop_clockfreephi_13a)

`tpCode`/`tpVal`/`satCode` replayed from BothCollapseShadow
(loop_23, read-only sister file; `precChain` already in this
file with the same definition).  The envelope at a comp node
charges cf at the envelope input `max x (vBoundU F cg x)`, so
`PhiAssemblyEnv F (satCode s) 0 ≥ vBoundU F (tpCode (3s)) 0
= tpVal`-scale `≥ 3^(3s)`, while `altQ (2s+1) ≤ 3^(2s+3)`.
Hence `altQ (2s+1) ≤ PhiAssemblySharp (3(2s+1)+4) (satCode s) 0`
for all s ≥ 1: the PhiSubst odd-input shape is DISCHARGED for
Sharp at satCode codes (own-file replay; shape-match to
PhiSubst's `satCodeC`, cross-file instantiation not performed). -/

def tpCode : Nat → OCode
  | 0 => .succ
  | t + 1 => .pair .succ (tpCode t)

def tpVal : Nat → Nat
  | 0 => 1
  | t + 1 => Nat.pair 1 (tpVal t)

def satCode (s : Nat) : OCode :=
  .comp (.pair (precChain 1) .zero) (tpCode (3 * s))

theorem codeSize_tpCode : ∀ t, codeSize (tpCode t) = 2 * t + 1 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show codeSize (.pair .succ (tpCode t)) = 2 * (t + 1) + 1
    simp only [codeSize, ih]
    omega

theorem tpVal_succ_ge : ∀ t, 3 ^ (t + 1) ≤ tpVal (t + 1) := by
  intro t
  induction t with
  | zero => decide
  | succ t ih =>
    show 3 ^ (t + 2) ≤ Nat.pair 1 (tpVal (t + 1))
    refine le_trans ?_ (sq_le_pair_right 1 (tpVal (t + 1)))
    calc 3 ^ (t + 2) ≤ 3 ^ (t + 1 + (t + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 3 ^ (t + 1) * 3 ^ (t + 1) := pow_add _ _ _
      _ ≤ tpVal (t + 1) * tpVal (t + 1) := Nat.mul_le_mul ih ih

theorem vBoundU_tpCode_ge : ∀ (t F : Nat), tpVal t ≤ vBoundU F (tpCode t) 0 := by
  intro t
  induction t with
  | zero => intro F; exact le_rfl
  | succ t ih =>
    intro F
    show Nat.pair 1 (tpVal t) ≤ vBoundU F (.pair .succ (tpCode t)) 0
    exact pair_mono_local le_rfl (ih F)

theorem rank_tpCode : ∀ t, rank (tpCode t) = 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show rank (.pair .succ (tpCode t)) = 0
    simp [rank, ih]

theorem rank_precChain_one : rank (precChain 1) = 1 := by decide

theorem rank_satCode : ∀ s, rank (satCode s) = 1 := by
  intro s
  show rank (.comp (.pair (precChain 1) .zero) (tpCode (3 * s))) = 1
  simp [rank, rank_tpCode, rank_precChain_one]

theorem codeSize_satCode : ∀ s, codeSize (satCode s) = 6 * s + 7 := by
  intro s
  have hpc : codeSize (precChain 1) = 3 := by decide
  show codeSize (.comp (.pair (precChain 1) .zero) (tpCode (3 * s))) = 6 * s + 7
  simp only [codeSize, hpc, codeSize_tpCode]
  omega

theorem env_satCode_ge : ∀ (F s : Nat), 1 ≤ s →
    3 ^ (3 * s) ≤ PhiAssemblyEnv F (satCode s) 0 := by
  intro F s hs
  have h1 : vBoundU F (tpCode (3 * s)) 0 ≤ PhiAssemblyEnv F (satCode s) 0 := by
    show vBoundU F (tpCode (3 * s)) 0
      ≤ PhiAssemblyEnv F (.comp (.pair (precChain 1) .zero) (tpCode (3 * s))) 0
    refine le_trans ?_ (Nat.le_max_right _ _)
    refine le_trans (Nat.le_max_right 0 _) ?_
    exact le_trans (Nat.le_max_right _ _) (le_PhiAssemblyEnv F _ _)
  have h2 : tpVal (3 * s) ≤ vBoundU F (tpCode (3 * s)) 0 :=
    vBoundU_tpCode_ge _ _
  have h3 : 3 ^ (3 * s) ≤ tpVal (3 * s) := by
    have h := tpVal_succ_ge (3 * s - 1)
    have he : 3 * s - 1 + 1 = 3 * s := by omega
    rwa [he] at h
  exact le_trans h3 (le_trans h2 h1)

theorem altQ_le_three_pow : ∀ d, altQ d ≤ 3 ^ (d + 2) := by
  intro d
  have h := altQ_eq d
  have h9 : (3 : Nat) ^ (d + 2) = 9 * 3 ^ d := by ring
  rw [h9]
  omega

/-- Sharp at satCode codes dominates altQ at odd indices:
`altQ (2s+1) ≤ PhiAssemblySharp (3(2s+1)+4) (satCode s) 0`
for all s ≥ 1 (hence the PhiSubst odd input for s ≥ 2,
at the replayed satCode definition). -/
theorem sharp_satCode_ge_altQ : ∀ s, 1 ≤ s →
    altQ (2 * s + 1)
      ≤ PhiAssemblySharp (3 * (2 * s + 1) + 4) (satCode s) 0 := by
  intro s hs
  have hEnv := env_satCode_ge (3 * (2 * s + 1) + 4) s hs
  have hrank := rank_satCode s
  have hge : (PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0) ^ 2
      ≤ PhiAssemblySharp (3 * (2 * s + 1) + 4) (satCode s) 0 := by
    unfold PhiAssemblySharp PhiAssemblySharpSub
    rw [hrank]
    calc (PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0) ^ 2
        = PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0
          * PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0 := by ring
      _ ≤ (PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0 + 3)
          * (PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0 + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      _ = (PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0 + 3) ^ (1 + 1) := by ring
      _ ≤ codeSize (satCode s)
          * (PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0 + 3) ^ (1 + 1) :=
        Nat.le_mul_of_pos_left _ (codeSize_pos _)
      _ ≤ (codeSize (satCode s)
          * (PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0 + 3) ^ (1 + 1))
          * (Nat.sqrt (PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0) + 3) ^ (1 + 1) :=
        Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
      _ ≤ ((codeSize (satCode s)
          * (PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0 + 3) ^ (1 + 1))
          * (Nat.sqrt (PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0) + 3) ^ (1 + 1))
          * 3 ^ 1 :=
        Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)
  have hsq : 3 ^ (6 * s)
      ≤ (PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0) ^ 2 := by
    have h1 : 3 ^ (3 * s) * 3 ^ (3 * s)
        ≤ PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0
          * PhiAssemblyEnv (3 * (2 * s + 1) + 4) (satCode s) 0 :=
      Nat.mul_le_mul hEnv hEnv
    have h2 : (3 : Nat) ^ (6 * s) = 3 ^ (3 * s) * 3 ^ (3 * s) := by
      rw [← pow_add]
      have he : 3 * s + 3 * s = 6 * s := by ring
      rw [he]
    rw [h2, pow_two]
    exact h1
  have halt : altQ (2 * s + 1) ≤ 3 ^ (6 * s) :=
    le_trans (altQ_le_three_pow _)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  exact le_trans halt (le_trans hsq hge)

/-- PhiSubst odd-input shape for Sharp at satCode codes. -/
theorem sharp_satCode_odd_input : ∀ s, 2 ≤ s →
    altQ (2 * s + 1)
      ≤ PhiAssemblySharp (3 * (2 * s + 1) + 4) (satCode s) 0 :=
  fun s hs => sharp_satCode_ge_altQ s (by omega)

#print axioms env_satCode_ge
#print axioms sharp_satCode_ge_altQ
#print axioms sharp_satCode_odd_input


/-! ## Comp reverse domination: depth family (loop_clockfreephi_13b)

Loop_11 refuted `PhiCompEnv ≤ C * Phi` at `.comp .succ .succ`
for every C.  This increment generalizes to a depth family of
straight codes where min-form Phi is identically 0 at every
depth (PhiStep on straight code is 0 for any prev), so the
ratio PhiCompEnv/Phi is infinite at every depth — no explicit
C' in (codeSize, F) can work, erank/rank exponent analysis
notwithstanding.  The d = 0 instance also succeeds as an
evaluation, refuting the reverse even restricted to
successful trajectories. -/

def straightNest : Nat → OCode
  | 0 => .succ
  | d + 1 => .comp (straightNest d) .succ

theorem PhiStep_straightNest : ∀ (d : Nat) (prev : OCode → Nat → Nat)
    (F x : Nat), PhiStep prev F (straightNest d) x = 0 := by
  intro d
  induction d with
  | zero => intro prev F x; rfl
  | succ d ih =>
    intro prev F x
    show PhiStep prev F (.comp (straightNest d) .succ) x = 0
    rw [PhiStep_comp, ih]
    rfl

theorem Phi_comp_straightNest_succ : ∀ (d F x : Nat),
    Phi F (.comp (straightNest d) .succ) x = 0 := by
  intro d F x
  have hRec : PhiRec F (.comp (straightNest d) .succ) x = 0 := by
    cases F with
    | zero => rfl
    | succ F =>
      rw [PhiRec_succ, PhiStep_comp, PhiStep_straightNest]
      rfl
  unfold Phi
  rw [hRec]
  simp

/-- Reverse comp domination fails for every C' at every depth
of the straightNest family: Phi is 0 while PhiCompEnv is
positive (ratio infinite in depth). -/
theorem not_PhiCompEnv_le_mul_Phi_straightNest (C d F x : Nat) :
    ¬ PhiCompEnv F (straightNest d) .succ x
      ≤ C * Phi F (.comp (straightNest d) .succ) x := by
  rw [Phi_comp_straightNest_succ, Nat.mul_zero]
  have hpos := PhiCompEnv_pos F (straightNest d) .succ x
  omega

/-- The d = 0 instance succeeds (fuel 3, input 0, output
(2, 0) by kernel computation), so the reverse fails even
restricted to successful trajectories. -/
theorem comp_succ_succ_success :
    OEvalnQ (fun _ => false) 3 (.comp .succ .succ) 0 = some (2, 0) := by
  have h1 : OEvalnQ (fun _ => false) 3 .succ 0 = some (1, 0) := by
    simp [OEvalnQ]
  have h2 : OEvalnQ (fun _ => false) 3 .succ 1 = some (2, 0) := by
    simp [OEvalnQ]
  simp [OEvalnQ, h1, h2]

theorem not_PhiCompEnv_le_mul_Phi_of_success (C : Nat)
    (h : OEvalnQ (fun _ => false) 3 (.comp .succ .succ) 0 = some (2, 0)) :
    ¬ PhiCompEnv 3 .succ .succ 0
      ≤ C * Phi 3 (.comp .succ .succ) 0 :=
  not_PhiCompEnv_le_mul_Phi_succ_succ C 3 0

#print axioms Phi_comp_straightNest_succ
#print axioms not_PhiCompEnv_le_mul_Phi_straightNest
#print axioms comp_succ_succ_success


/-! ## Min-form Phi at satCode codes (loop_clockfreephi_14a)

The PhiSubst odd input for min-form Phi is FALSE at satCode
codes: Phi ≤ PhiPsi, and PhiPsi at satCode s is polynomial
(codeSize 6s+7, erank 1, fFac 1 at comp) while altQ (2s+1)
is exponential.  So `altQ (2s+1) ≤ Phi (3(2s+1)+4) (satCode s) 0`
fails for all s ≥ 2 — only the Sharp route (loop_13) discharges
the odd input; the min-Phi route is refuted at this family. -/

theorem quad_lt_two_pow_three : ∀ t : Nat,
    (6 * (t + 2) + 10) * (6 * (t + 2) + 10) < 2 * 3 ^ (2 * (t + 2) + 1) := by
  intro t
  induction t with
  | zero => norm_num
  | succ t ih =>
    show (6 * (t + 3) + 10) * (6 * (t + 3) + 10) < 2 * 3 ^ (2 * (t + 3) + 1)
    have h9 : (3 : Nat) ^ (2 * (t + 3) + 1) = 9 * 3 ^ (2 * (t + 2) + 1) := by ring
    have hle : 6 * (t + 3) + 10 ≤ 3 * (6 * (t + 2) + 10) := by omega
    have hmul := Nat.mul_le_mul hle hle
    have h9x : (3 * (6 * (t + 2) + 10)) * (3 * (6 * (t + 2) + 10))
        = 9 * ((6 * (t + 2) + 10) * (6 * (t + 2) + 10)) := by ring
    rw [h9]
    omega

theorem erank_satCode : ∀ s, erank (satCode s) = 1 := by
  intro s
  show erank (.comp (.pair (precChain 1) .zero) (tpCode (3 * s))) = 1
  simp [erank, rank, rank_tpCode, rank_precChain_one]

theorem PhiPsi_satCode_le : ∀ s,
    PhiPsi (3 * (2 * s + 1) + 4) (satCode s) 0
      ≤ (6 * s + 10) * (6 * s + 10) := by
  intro s
  unfold PhiPsi
  rw [codeSize_satCode, erank_satCode]
  have hf : fFac (3 * (2 * s + 1) + 4) (satCode s) 0 = 1 := by
    show fFac (3 * (2 * s + 1) + 4)
      (.comp (.pair (precChain 1) .zero) (tpCode (3 * s))) 0 = 1
    rfl
  rw [hf, pow_one, Nat.mul_one]
  refine Nat.mul_le_mul (by omega) ?_
  have h := Nat.sqrt_le_self (3 * (2 * s + 1) + 4)
  omega

/-- Min-form Phi at satCode codes stays below altQ for all
s ≥ 2: the PhiSubst odd input is FALSE for Φ = min-form Phi
at this family (contrast Sharp, loop_13). -/
theorem Phi_satCode_lt_altQ : ∀ s, 2 ≤ s →
    Phi (3 * (2 * s + 1) + 4) (satCode s) 0 < altQ (2 * s + 1) := by
  intro s hs
  refine lt_of_le_of_lt (Phi_le_PhiPsi _ _ _) ?_
  refine lt_of_le_of_lt (PhiPsi_satCode_le s) ?_
  have hq := quad_lt_two_pow_three (s - 2)
  rw [show s - 2 + 2 = s from by omega] at hq
  have halt : 2 * 3 ^ (2 * s + 1) ≤ altQ (2 * s + 1) := by
    have h := altQ_eq (2 * s + 1)
    have hpos : 0 < 3 ^ (2 * s + 1) := pow_pos (by norm_num) _
    omega
  exact lt_of_lt_of_le hq halt

theorem not_odd_input_minPhi_satCode :
    ¬ ∀ s, 2 ≤ s →
      altQ (2 * s + 1) ≤ Phi (3 * (2 * s + 1) + 4) (satCode s) 0 := by
  intro h
  exact absurd (h 2 le_rfl) (not_le.mpr (Phi_satCode_lt_altQ 2 le_rfl))

/-- Boundary s = 1 also fails, via the Bnd component
(Bnd (satCode 1) 10 = 39 < 67 = altQ 3, kernel computation). -/
theorem Phi_satCode_one_lt_altQ : Phi 10 (satCode 1) 0 < altQ 3 := by
  have hrRt : ∀ t, rankR (tpCode t) = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show rankR (.pair .succ (tpCode t)) = 0
      simp [rankR, ih]
  have hrPt : ∀ t, rankP (tpCode t) = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show rankP (.pair .succ (tpCode t)) = 0
      simp [rankP, ih]
  have hrR : rankR (satCode 1) = 0 := by
    have hpc : rankR (precChain 1) = 0 := by decide
    simp [satCode, rankR, hrRt, hpc]
  have hrP : rankP (satCode 1) = 1 := by
    have hpc : rankP (precChain 1) = 1 := by decide
    simp [satCode, rankP, hrPt, hpc]
  have h10 : Nat.sqrt 10 ≤ 3 := by
    have h := Nat.sqrt_le' 10
    rw [pow_two] at h
    by_contra hc
    push_neg at hc
    have hle : 4 * 4 ≤ Nat.sqrt 10 * Nat.sqrt 10 := Nat.mul_le_mul hc hc
    omega
  have h3 : Nat.sqrt 3 ≤ 1 := by
    have h := Nat.sqrt_le' 3
    rw [pow_two] at h
    by_contra hc
    push_neg at hc
    have hle : 2 * 2 ≤ Nat.sqrt 3 * Nat.sqrt 3 := Nat.mul_le_mul hc hc
    omega
  have hbf : bfP 10 ≤ 3 := by
    unfold bfP
    have hle : Nat.sqrt (Nat.sqrt 10) ≤ 1 :=
      le_trans (Nat.sqrt_le_sqrt h10) h3
    omega
  have hBnd : Bnd (satCode 1) 10 ≤ 39 := by
    unfold Bnd
    rw [codeSize_satCode, hrR, hrP]
    simp only [pow_zero, pow_one, Nat.mul_one]
    show 13 * bfP 10 ≤ 39
    exact Nat.mul_le_mul le_rfl hbf
  have halt : altQ 3 = 67 := by
    have h := altQ_eq 3
    norm_num at h
    omega
  exact lt_of_le_of_lt (Phi_le_Bnd _ _ _) (lt_of_le_of_lt hBnd (by omega))

#print axioms Phi_satCode_lt_altQ
#print axioms not_odd_input_minPhi_satCode
#print axioms Phi_satCode_one_lt_altQ


/-! ## PhiP tower lower bound + rep2 crossing (loop_clockfreephi_15a)

Adaptation of `PhiStep_precTower_ge` to PhiStepP (same prec
term shape; loop_14 square lemmas are the d = 1 shadow), and
the resulting PhiP-component rep2 crossing at precTower 4:
the loop_11/13 named PhiP-tower-vs-gadget term, decided
positive (bound-form).  Actual side (queries 0) is banked
(`sq_cross_precTower4` family); here only the PhiP bound. -/

theorem PhiStepP_precTower_ge : ∀ (d : Nat) (prev : OCode → Nat → Nat)
    (F a S : Nat), 2 ≤ S → LB d S ≤ PhiStepP prev F (precTower d) (Nat.pair a S) := by
  intro d
  induction d with
  | zero =>
    intro prev F a S _
    show LB 0 S ≤ PhiStepP prev F .query (Nat.pair a S)
    rw [(PhiStepP_leaf prev F (Nat.pair a S)).2.2.2.2]
    exact le_rfl
  | succ d ih =>
    intro prev F a S hS
    have h2 : (Nat.pair a S).unpair.2 = S := by rw [Nat.unpair_pair]
    have h1 : (Nat.pair a S).unpair.1 = a := by rw [Nat.unpair_pair]
    have hpairge : (S - 1) * (S - 1) + (S - 1)
        ≤ Nat.pair (S - 1) (out0Val (.prec .query (precTower d)) (Nat.pair a (S - 1)) F) := by
      rw [pair_eq_local]
      split_ifs with hlt
      · have hle : (S - 1) * (S - 1)
            ≤ out0Val (.prec .query (precTower d)) (Nat.pair a (S - 1)) F
              * out0Val (.prec .query (precTower d)) (Nat.pair a (S - 1)) F :=
          Nat.mul_le_mul hlt.le hlt.le
        nlinarith [hle]
      · omega
    have hpair1 : 2 ≤ Nat.pair (S - 1)
        (out0Val (.prec .query (precTower d)) (Nat.pair a (S - 1)) F) := by
      have h1 : 1 ≤ S - 1 := by omega
      have h11 : 1 * 1 ≤ (S - 1) * (S - 1) := Nat.mul_le_mul h1 h1
      omega
    have hterm : LB d (Nat.pair (S - 1) 0)
        ≤ PhiStepP prev F (precTower d)
          (Nat.pair a (Nat.pair (S - 1)
            (out0Val (.prec .query (precTower d)) (Nat.pair a (S - 1)) F))) :=
      le_trans (LB_mono d (pair_mono_local (le_refl (S - 1)) (Nat.zero_le _)))
        (ih prev F a _ hpair1)
    have hsum : PhiStepP prev F (precTower d)
          (Nat.pair a (Nat.pair (S - 1)
            (out0Val (.prec .query (precTower d)) (Nat.pair a (S - 1)) F)))
        ≤ EBSumOfC (fun j => PhiStepP prev F (precTower d)
            (Nat.pair a (Nat.pair j
              (out0Val (.prec .query (precTower d)) (Nat.pair a j) F)))) (S - 1) :=
      le_EBSumOfC (g := fun j => PhiStepP prev F (precTower d)
            (Nat.pair a (Nat.pair j
              (out0Val (.prec .query (precTower d)) (Nat.pair a j) F)))) (le_refl (S - 1))
    show LB (d + 1) S ≤ PhiStepP prev F (.prec .query (precTower d)) (Nat.pair a S)
    rw [PhiP_prec_eq, h1, h2, if_neg (by omega : ¬ S = 0),
      (PhiStepP_leaf prev F a).2.2.2.2]
    show (S + 1) + LB d (Nat.pair (S - 1) 0)
      ≤ (S + 1) * 1 + EBSumOfC (fun j => PhiStepP prev F (precTower d)
            (Nat.pair a (Nat.pair j
              (out0Val (.prec .query (precTower d)) (Nat.pair a j) F)))) (S - 1)
          + prev (.prec .query (precTower d)) (Nat.pair a (S - 1))
    omega

/-- PhiP-component rep2 crossing at precTower 4 (both sq
forms, m ≥ 4): gadgetSq1-form at k = m²+2m+10 and
gadgetSq0-form at k0 = m²+2m+9 are below
`PhiP (k*k) (precTower 4) (pair m m)`, via
`PhiStepP_precTower_ge` + the LB chain (LB4_gt_rep +
rep2_le_bound, as in PhiRec_cross_rep2). -/
theorem PhiP_cross_rep2 (m : Nat) (hm : 4 ≤ m) :
    (m * m + 2 * m + 10 - 2) * (m * m + 2 * m + 10 - 1) / 2 + 1
        < PhiP ((m * m + 2 * m + 10) * (m * m + 2 * m + 10))
          (precTower 4) (Nat.pair m m)
      ∧ (m * m + 2 * m + 9 - 3) * (m * m + 2 * m + 9 - 2) / 2 + 1
        < PhiP ((m * m + 2 * m + 9) * (m * m + 2 * m + 9))
          (precTower 4) (Nat.pair m m) := by
  have hPhiP : ∀ k : Nat, 1 ≤ k →
      LB 4 m ≤ PhiP (k * k) (precTower 4) (Nat.pair m m) := by
    intro k hk
    rw [show k * k = (k * k - 1) + 1 from by
      have hpos : 0 < k * k := Nat.mul_pos hk hk
      omega, PhiP_succ]
    exact PhiStepP_precTower_ge 4 _ _ m m (by omega)
  have hbound1 : m * m + 2 * m + 10 ≤ ((m - 1) * (m - 1) + (m - 2)) ^ 2 - 1 :=
    rep2_le_bound m hm
  have hbound0 : m * m + 2 * m + 9 ≤ ((m - 1) * (m - 1) + (m - 2)) ^ 2 - 1 :=
    le_trans (by omega) hbound1
  exact ⟨lt_of_le_of_lt (gadgetSq1_le_sq_of _ (by omega))
      (lt_of_lt_of_le (LB4_gt_rep m _ hm hbound1)
        (hPhiP _ (by omega))),
    lt_of_le_of_lt (gadgetSq0_le_sq_of _ (by omega))
      (lt_of_lt_of_le (LB4_gt_rep m _ hm hbound0)
        (hPhiP _ (by omega)))⟩

#print axioms PhiStepP_precTower_ge
#print axioms PhiP_cross_rep2


/-! ## Identification vs Ψv5: counterexample family (loop_clockfreephi_15b)

`EBprecG`, `Ψv5aux`, `Ψv5` replayed verbatim from
BothCollapseShadow (Ψv4/Ψv5 sections, loop_collapse_18/27,
read-only sister file): Ψv5aux charges comp at the clamped
visited input `min (out0Val cg x F) (F-1)`, prec via the
guard-clamped visited sum EBprecG, rfind' via visited
EBSumOfC over stopIdx.  Identification `PhiAssemblySharp ≤
C * Ψv5` is FALSE for every C: on straight codes Ψv5aux is
identically 0 (succ clause at every budget) while Sharp is
positive — ratio infinite at every depth of the straightNest
family (loop_13).  No kernel numeric comparison at
precTower4/satCode reps is banked here (Ψv5 evaluation there
goes through the WF OEvalnQ clamp; the straight family
already decides the identification direction). -/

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

theorem Ψv5aux_succ_zero : ∀ (d : Nat) (prev : OCode → Nat → Nat)
    (F x : Nat), Ψv5aux prev F d .succ x = 0 := by
  intro d prev F x
  cases d with
  | zero => rfl
  | succ d => rfl

theorem Ψv5aux_straightNest_zero : ∀ (d d' : Nat)
    (prev : OCode → Nat → Nat) (F x : Nat),
    Ψv5aux prev F d (straightNest d') x = 0 := by
  intro d
  induction d with
  | zero => intro d' prev F x; rfl
  | succ d ih =>
    intro d' prev F x
    cases d' with
    | zero => exact Ψv5aux_succ_zero (d + 1) prev F x
    | succ d' =>
      have hcomp : Ψv5aux prev F (d + 1) (.comp (straightNest d') .succ) x
          = Ψv5aux prev F d .succ x
            + Ψv5aux prev F d (straightNest d')
              (min (out0Val .succ x F) (F - 1)) := rfl
      show Ψv5aux prev F (d + 1) (.comp (straightNest d') .succ) x = 0
      rw [hcomp, Ψv5aux_succ_zero, ih]

theorem Ψv5_comp_straightNest_zero : ∀ (d F x : Nat),
    Ψv5 F (.comp (straightNest d) .succ) x = 0 := by
  intro d F x
  cases F with
  | zero => rfl
  | succ F =>
    show Ψv5aux (Ψv5 F) (F + 1)
      (codeSize (.comp (straightNest d) .succ))
      (.comp (straightNest d) .succ) x = 0
    obtain ⟨b, hb⟩ : ∃ b, codeSize (.comp (straightNest d) .succ) = b + 1 :=
      ⟨codeSize (.comp (straightNest d) .succ) - 1, by
        have h := codeSize_pos (.comp (straightNest d) .succ)
        omega⟩
    rw [hb]
    have hcomp : Ψv5aux (Ψv5 F) (F + 1) (b + 1)
          (.comp (straightNest d) .succ) x
        = Ψv5aux (Ψv5 F) (F + 1) b .succ x
          + Ψv5aux (Ψv5 F) (F + 1) b (straightNest d)
            (min (out0Val .succ x (F + 1)) (F + 1 - 1)) := rfl
    rw [hcomp, Ψv5aux_succ_zero, Ψv5aux_straightNest_zero]

theorem PhiAssemblySharp_pos (F : Nat) (c : OCode) (x : Nat) :
    0 < PhiAssemblySharp F c x := by
  unfold PhiAssemblySharp PhiAssemblySharpSub
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (codeSize_pos c)
    (pow_pos (by omega) _)) (pow_pos (by omega) _)) (pow_pos (by norm_num) _)

/-- Identification refuted: for every C, d, F, x,
`PhiAssemblySharp ≤ C * Ψv5` fails at
`.comp (straightNest d) .succ` (Ψv5 = 0 there, Sharp > 0;
ratio infinite at every depth). -/
theorem not_PhiAssemblySharp_le_mul_Psi5_comp_straightNest
    (C d F x : Nat) :
    ¬ PhiAssemblySharp F (.comp (straightNest d) .succ) x
      ≤ C * Ψv5 F (.comp (straightNest d) .succ) x := by
  rw [Ψv5_comp_straightNest_zero, Nat.mul_zero]
  have hpos := PhiAssemblySharp_pos F (.comp (straightNest d) .succ) x
  omega

#print axioms Ψv5_comp_straightNest_zero
#print axioms not_PhiAssemblySharp_le_mul_Psi5_comp_straightNest


/-! ## Ψv5 polynomial lower bound at prec-query (loop_clockfreephi_16a)

`Ψv5 (t+1) (.prec .query .query) (pair a j) ≥ (j+1)^t / (2^t · t!)`:
the EBprecG prev-chain sums the previous fuel level over all
rounds, giving polynomial growth in snd of degree t+1.
Ingredients: telescope bound for power sums, EBprecG
unfolding/prev-sum lemmas, precqq output-zero, out0Val
dichotomy (success ⟹ 0, failure ⟹ input), EBprecG
monotonicity in prev/fuel for query codes (guard cond
transfer via persist), and precqq fuel monotonicity. -/

theorem pow_succ_sub_le : ∀ (t i : Nat),
    (i + 1) ^ (t + 1) ≤ i ^ (t + 1) + (t + 1) * (i + 1) ^ t := by
  intro t
  induction t with
  | zero => intro i; simp
  | succ t ih =>
    intro i
    show (i + 1) ^ (t + 2) ≤ i ^ (t + 2) + (t + 2) * (i + 1) ^ (t + 1)
    have h1 : (i + 1) ^ (t + 2) = (i + 1) * (i + 1) ^ (t + 1) := by
      rw [pow_succ]; ring
    have h2 : (i + 1) * (i + 1) ^ (t + 1)
        ≤ (i + 1) * (i ^ (t + 1) + (t + 1) * (i + 1) ^ t) :=
      Nat.mul_le_mul_left _ (ih i)
    have h3 : (i + 1) * (i ^ (t + 1) + (t + 1) * (i + 1) ^ t)
        = (i + 1) * i ^ (t + 1) + (t + 1) * (i + 1) ^ (t + 1) := by
      have e1 : (i + 1) ^ (t + 1) = (i + 1) * (i + 1) ^ t := by
        rw [pow_succ]; ring
      rw [e1]; ring
    have h4 : (i + 1) * i ^ (t + 1) ≤ i ^ (t + 2) + (i + 1) ^ (t + 1) := by
      have e2 : i ^ (t + 2) = i * i ^ (t + 1) := by rw [pow_succ]; ring
      have hle : i ^ (t + 1) ≤ (i + 1) ^ (t + 1) :=
        Nat.pow_le_pow_left (by omega) _
      rw [e2]
      have e3 : (i + 1) * i ^ (t + 1) = i * i ^ (t + 1) + i ^ (t + 1) := by ring
      rw [e3]; omega
    have hsplit : (t + 2) * (i + 1) ^ (t + 1)
        = (t + 1) * (i + 1) ^ (t + 1) + (i + 1) ^ (t + 1) := by ring
    rw [hsplit]
    omega

theorem telescope_sum_le : ∀ (t j : Nat),
    (j + 1) ^ (t + 1) ≤ (t + 1) * EBSumOfC (fun i => (i + 1) ^ t) j := by
  intro t j
  induction j with
  | zero =>
    simp only [EBSumOfC, Nat.zero_add, one_pow]
    omega
  | succ j ih =>
    have hE : EBSumOfC (fun i => (i + 1) ^ t) (j + 1)
        = EBSumOfC (fun i => (i + 1) ^ t) j + ((j + 1) + 1) ^ t := rfl
    rw [hE, Nat.mul_add]
    have hsub := pow_succ_sub_le t (j + 1)
    omega

theorem EBSumOfC_const_mul_val : ∀ (c : Nat) (g : Nat → Nat) (B : Nat),
    EBSumOfC (fun i => c * g i) B = c * EBSumOfC g B := by
  intro c g B
  induction B with
  | zero => simp [EBSumOfC]
  | succ B ih => simp only [EBSumOfC, ih]; ring

theorem EBprecG_succ_eq (U : OCode → Nat → Nat) (prev : OCode → Nat → Nat)
    (F : Nat) (cf cg : OCode) (a m : Nat) :
    EBprecG U prev F cf cg a (m + 1)
      = U cf a
        + (if Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))) ≤ F - 1
          then U cg (Nat.pair a (Nat.pair m
              (out0Val (.prec cf cg) (Nat.pair a m) (F - 1))))
          else 0)
        + prev (.prec cf cg) (Nat.pair a m)
        + EBprecG U prev F cf cg a m := rfl

theorem EBprecG_zero_eq (U : OCode → Nat → Nat) (prev : OCode → Nat → Nat)
    (F : Nat) (cf cg : OCode) (a : Nat) :
    EBprecG U prev F cf cg a 0 = U cf a := rfl

theorem EBprecG_ge_prev_sum : ∀ (U prev : OCode → Nat → Nat) (F : Nat)
    (cf cg : OCode) (a m : Nat),
    EBSumOfC (fun i => prev (.prec cf cg) (Nat.pair a i)) m
      ≤ EBprecG U prev F cf cg a (m + 1) := by
  intro U prev F cf cg a m
  induction m with
  | zero =>
    simp only [EBSumOfC]
    rw [EBprecG_succ_eq]
    omega
  | succ m ih =>
    simp only [EBSumOfC]
    rw [EBprecG_succ_eq]
    omega

theorem Ψv5aux_query_one : ∀ (prev : OCode → Nat → Nat) (F x : Nat),
    Ψv5aux prev F 2 .query x = 1 := fun prev F x => rfl

theorem Ψv5_precqq_eq : ∀ (F a j : Nat),
    Ψv5 (F + 1) (.prec .query .query) (Nat.pair a j)
      = EBprecG (Ψv5aux (Ψv5 F) (F + 1) 2) (Ψv5 F) (F + 1)
          .query .query a j := by
  intro F a j
  have hcs : codeSize (.prec .query .query) = 3 := by decide
  show Ψv5aux (Ψv5 F) (F + 1) (codeSize (.prec .query .query))
    (.prec .query .query) (Nat.pair a j) = _
  rw [hcs]
  have haux : Ψv5aux (Ψv5 F) (F + 1) 3 (.prec .query .query) (Nat.pair a j)
      = EBprecG (Ψv5aux (Ψv5 F) (F + 1) 2) (Ψv5 F) (F + 1)
          .query .query (Nat.pair a j).unpair.1 (Nat.pair a j).unpair.2 := rfl
  rw [haux, Nat.unpair_pair]

theorem prec_query_query_out0 : ∀ (F a m y q : Nat),
    OEvalnQ (fun _ => false) F (.prec .query .query) (Nat.pair a m)
      = some (y, q) → y = 0 := by
  intro F a m y q h
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F' =>
    have hx : Nat.pair a m ≤ F' := by
      by_contra hgt
      push_neg at hgt
      rw [OEvalnQ_none_of_gt _ F' _ _ hgt] at h
      simp at h
    have ha : a ≤ F' := le_trans (le_fst_pair a m) hx
    have hf : OEvalnQ (fun _ => false) (F' + 1) .query a = some (0, 1) := by
      simp [OEvalnQ, ha]
    cases m with
    | zero =>
      have hval : OEvalnQ (fun _ => false) (F' + 1) (.prec .query .query)
          (Nat.pair a 0) = some (0, 1) := by
        simp [OEvalnQ, hx, hf]
      rw [hval] at h
      have h0 : (0, 1) = (y, q) := Option.some.inj h
      have := congrArg Prod.fst h0
      simp at this
      exact this.symm
    | succ m =>
      cases hrec : OEvalnQ (fun _ => false) F' (.prec .query .query)
          (Nat.pair a m) with
      | none => simp [OEvalnQ, hx, hf, hrec] at h
      | some pr =>
        obtain ⟨i, qi⟩ := pr
        have hg2 : Nat.pair a (Nat.pair m i) ≤ F' := by
          by_contra hgt
          push_neg at hgt
          have hgnone := OEvalnQ_none_of_gt (fun _ => false) F' .query
            (Nat.pair a (Nat.pair m i)) hgt
          have hng : ¬ Nat.pair a (Nat.pair m i) ≤ F' := by omega
          simp [OEvalnQ, hx, hf, hrec, hgnone, hng] at h
        have hg : OEvalnQ (fun _ => false) (F' + 1) .query
            (Nat.pair a (Nat.pair m i)) = some (0, 1) := by
          simp [OEvalnQ, hg2]
        have hval : OEvalnQ (fun _ => false) (F' + 1) (.prec .query .query)
            (Nat.pair a (m + 1)) = some (0, 1 + qi + 1) := by
          simp [OEvalnQ, hx, hf, hrec, hg, hg2]
        rw [hval] at h
        have h0 : (0, 1 + qi + 1) = (y, q) := Option.some.inj h
        have := congrArg Prod.fst h0
        simp at this
        exact this.symm

theorem out0Val_precqq_dichotomy : ∀ (G a m : Nat),
    (∃ y q, OEvalnQ (fun _ => false) G (.prec .query .query) (Nat.pair a m)
        = some (y, q)
      ∧ out0Val (.prec .query .query) (Nat.pair a m) G = 0)
    ∨ out0Val (.prec .query .query) (Nat.pair a m) G = Nat.pair a m := by
  intro G a m
  cases h : OEvalnQ (fun _ => false) G (.prec .query .query) (Nat.pair a m) with
  | none =>
    right
    have h2 : evalB (fun _ => false)
        (G + codeSize (.prec .query .query) + 1) G (.prec .query .query)
        (Nat.pair a m) = none := by
      rw [evalB_eq_OEvalnQ _ _ _ _ _ (by omega)]
      exact h
    simp [out0Val, h2]
  | some p =>
    obtain ⟨y, q⟩ := p
    left
    refine ⟨y, q, rfl, ?_⟩
    rw [← out0Val_spec _ _ _ _ _ h]
    exact prec_query_query_out0 G a m y q h

theorem EBprecG_mono_query : ∀ (m : Nat) (U1 U2 prev1 prev2 : OCode → Nat → Nat)
    (F1 F2 a : Nat),
    (∀ x, U1 .query x = 1) → (∀ x, U2 .query x = 1) → F1 ≤ F2 →
    (∀ x, prev1 (.prec .query .query) x ≤ prev2 (.prec .query .query) x) →
    EBprecG U1 prev1 F1 .query .query a m
      ≤ EBprecG U2 prev2 F2 .query .query a m := by
  intro m
  induction m with
  | zero =>
    intro U1 U2 prev1 prev2 F1 F2 a hU1 hU2 _ _
    simp [EBprecG_zero_eq, hU1, hU2]
  | succ m ih =>
    intro U1 U2 prev1 prev2 F1 F2 a hU1 hU2 hF hprev
    have hcond : (Nat.pair a (Nat.pair m
          (out0Val (.prec .query .query) (Nat.pair a m) (F1 - 1))) ≤ F1 - 1) →
        (Nat.pair a (Nat.pair m
          (out0Val (.prec .query .query) (Nat.pair a m) (F2 - 1))) ≤ F2 - 1) := by
      intro hc
      rcases out0Val_precqq_dichotomy (F1 - 1) a m with hd1 | hd1
      · obtain ⟨y, q, hsucc, hout0⟩ := hd1
        rw [hout0] at hc
        have hsucc2 : OEvalnQ (fun _ => false) (F2 - 1)
            (.prec .query .query) (Nat.pair a m) = some (y, q) :=
          OEvalnQ_persist_le_rfind (by omega) _ _ _ _ hsucc
        have ho2 : out0Val (.prec .query .query) (Nat.pair a m) (F2 - 1) = 0 := by
          have e1 := out0Val_spec _ _ _ _ _ hsucc2
          have e2 := out0Val_spec _ _ _ _ _ hsucc
          omega
        rw [ho2]
        omega
      · rw [hd1] at hc
        rcases out0Val_precqq_dichotomy (F2 - 1) a m with hd2 | hd2
        · obtain ⟨y, q, hsucc, hout0⟩ := hd2
          rw [hout0]
          have hle : Nat.pair a (Nat.pair m 0)
              ≤ Nat.pair a (Nat.pair m (Nat.pair a m)) :=
            pair_mono_local le_rfl (pair_mono_local le_rfl (Nat.zero_le _))
          omega
        · rw [hd2]
          omega
    rw [EBprecG_succ_eq, EBprecG_succ_eq]
    simp only [hU1, hU2]
    have hpv := hprev (Nat.pair a m)
    have ih' := ih U1 U2 prev1 prev2 F1 F2 a hU1 hU2 hF hprev
    split_ifs with hc1 hc2
    · omega
    · exact absurd (hcond hc1) hc2
    · omega
    · omega

theorem Ψv5_precqq_fuel_mono : ∀ (t a j : Nat),
    Ψv5 (t + 1) (.prec .query .query) (Nat.pair a j)
      ≤ Ψv5 (t + 1 + 1) (.prec .query .query) (Nat.pair a j) := by
  intro t
  induction t with
  | zero =>
    intro a j
    rw [Ψv5_precqq_eq, Ψv5_precqq_eq]
    refine EBprecG_mono_query j _ _ _ _ _ _ _ (fun x => Ψv5aux_query_one _ _ x)
      (fun x => Ψv5aux_query_one _ _ x) (by norm_num) ?_
    intro x
    exact Nat.zero_le _
  | succ t ih =>
    intro a j
    rw [Ψv5_precqq_eq, Ψv5_precqq_eq]
    refine EBprecG_mono_query j _ _ _ _ _ _ _ (fun x => Ψv5aux_query_one _ _ x)
      (fun x => Ψv5aux_query_one _ _ x) (by omega) ?_
    intro x
    obtain ⟨a', j', rfl⟩ : ∃ a' j', Nat.pair a' j' = x :=
      ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
    exact ih a' j'

theorem EBprecG_ge_one : ∀ (U prev : OCode → Nat → Nat) (F : Nat)
    (cg : OCode) (a m : Nat), (∀ x, U .query x = 1) →
    1 ≤ EBprecG U prev F .query cg a m := by
  intro U prev F cg a m hU
  induction m with
  | zero =>
    rw [EBprecG_zero_eq, hU a]
  | succ m ih =>
    rw [EBprecG_succ_eq]
    have hUa := hU a
    omega

theorem Ψv5_lower_pow : ∀ (t j a : Nat),
    (j + 1) ^ t ≤ 2 ^ t * Nat.factorial t
      * Ψv5 (t + 1) (.prec .query .query) (Nat.pair a j) := by
  intro t
  induction t with
  | zero =>
    intro j a
    have h1 : 1 ≤ Ψv5 (0 + 1) (.prec .query .query) (Nat.pair a j) := by
      rw [Ψv5_precqq_eq]
      exact EBprecG_ge_one _ _ _ _ _ _ (fun x => Ψv5aux_query_one _ _ x)
    simp only [pow_zero, show Nat.factorial 0 = 1 from rfl,one_mul, Nat.mul_one]
    exact h1
  | succ t ih =>
    intro j a
    cases j with
    | zero =>
      have h1 : 1 ≤ Ψv5 (t + 1 + 1) (.prec .query .query) (Nat.pair a 0) := by
        rw [Ψv5_precqq_eq, EBprecG_zero_eq, Ψv5aux_query_one]
      have hK : 0 < 2 ^ (t + 1) * Nat.factorial (t + 1) :=
        Nat.mul_pos (pow_pos (by norm_num) _) (Nat.factorial_pos _)
      show (0 + 1) ^ (t + 1) ≤ 2 ^ (t + 1) * Nat.factorial (t + 1)
        * Ψv5 (t + 1 + 1) (.prec .query .query) (Nat.pair a 0)
      simp only [Nat.zero_add, one_pow]
      calc (1 : Nat) ≤ 2 ^ (t + 1) * Nat.factorial (t + 1) := hK
        _ ≤ 2 ^ (t + 1) * Nat.factorial (t + 1)
            * Ψv5 (t + 1 + 1) (.prec .query .query) (Nat.pair a 0) :=
          Nat.le_mul_of_pos_right _ h1
    | succ j =>
      have hprevsum : EBSumOfC
            (fun i => Ψv5 (t + 1) (.prec .query .query) (Nat.pair a i)) j
          ≤ Ψv5 (t + 1 + 1) (.prec .query .query) (Nat.pair a (j + 1)) := by
        rw [Ψv5_precqq_eq]
        exact EBprecG_ge_prev_sum _ _ _ _ _ _ _
      have hterm : ∀ i : Nat, (i + 1) ^ t
          ≤ 2 ^ t * Nat.factorial t
            * Ψv5 (t + 1) (.prec .query .query) (Nat.pair a i) :=
        fun i => ih i a
      have hsum1 : EBSumOfC (fun i => (i + 1) ^ t) j
          ≤ (2 ^ t * Nat.factorial t)
            * EBSumOfC (fun i => Ψv5 (t + 1) (.prec .query .query)
                (Nat.pair a i)) j :=
        le_trans (EBSumOfC_mono_f hterm j)
          (le_of_eq (EBSumOfC_const_mul_val _ _ j))
      have hlast : ((j + 1) + 1) ^ t
          ≤ (2 ^ t * Nat.factorial t)
            * Ψv5 (t + 1 + 1) (.prec .query .query) (Nat.pair a (j + 1)) :=
        le_trans (ih (j + 1) a)
          (Nat.mul_le_mul_left _ (Ψv5_precqq_fuel_mono t a (j + 1)))
      have htele := telescope_sum_le t (j + 1)
      have hE : EBSumOfC (fun i => (i + 1) ^ t) (j + 1)
          = EBSumOfC (fun i => (i + 1) ^ t) j + ((j + 1) + 1) ^ t := rfl
      calc ((j + 1) + 1) ^ (t + 1)
          ≤ (t + 1) * EBSumOfC (fun i => (i + 1) ^ t) (j + 1) := htele
        _ = (t + 1) * (EBSumOfC (fun i => (i + 1) ^ t) j + ((j + 1) + 1) ^ t) := by
          rw [hE]
        _ ≤ (t + 1) * ((2 ^ t * Nat.factorial t)
              * EBSumOfC (fun i => Ψv5 (t + 1) (.prec .query .query)
                  (Nat.pair a i)) j
            + (2 ^ t * Nat.factorial t)
              * Ψv5 (t + 1 + 1) (.prec .query .query) (Nat.pair a (j + 1))) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hsum1 hlast)
        _ ≤ (t + 1) * ((2 ^ t * Nat.factorial t)
              * Ψv5 (t + 1 + 1) (.prec .query .query) (Nat.pair a (j + 1))
            + (2 ^ t * Nat.factorial t)
              * Ψv5 (t + 1 + 1) (.prec .query .query) (Nat.pair a (j + 1))) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right
            (Nat.mul_le_mul_left _ hprevsum) _)
        _ = 2 ^ (t + 1) * Nat.factorial (t + 1)
            * Ψv5 (t + 1 + 1) (.prec .query .query) (Nat.pair a (j + 1)) := by
          rw [Nat.factorial_succ, pow_succ]
          ring

#print axioms telescope_sum_le
#print axioms Ψv5_precqq_fuel_mono
-- SALVAGE (loop_18b/c): print restored under -M 16384 (loop_18c Tier-1); previously removed after GMP alloc failure at this #print (loop_18 record; theorem unchanged):
#print axioms Ψv5_lower_pow


/-! ## Ψv5 ≤ C·Sharp refuted at precqq (loop_clockfreephi_16b)

At the fixed code `.prec .query .query` and fixed fuel 100,
Ψv5 grows like `j^99` in snd (loop_16a) while Sharp grows
like `j^72` (Env at precqq is a triple pair-nest, polynomial
in snd).  Hence no constant C (even depending on codeSize
and F) dominates Ψv5 by C·Sharp: the two variants are
incomparable (loop_15 refuted the other direction). -/

theorem pair_le_quad : ∀ (a b : Nat), Nat.pair a b ≤ (max a b + 2) ^ 2 := by
  intro a b
  rw [pair_eq]
  by_cases h : a < b
  · rw [if_pos h, max_eq_right h.le]
    nlinarith [sq_nonneg b, h]
  · rw [if_neg h, max_eq_left (by omega : b ≤ a)]
    nlinarith [sq_nonneg a, Nat.not_lt.mp h]

theorem pair_zero_eq_sq : ∀ j : Nat, Nat.pair 0 (j + 1) = (j + 1) * (j + 1) := by
  intro j
  rw [pair_eq, if_pos (by omega : 0 < j + 1)]
  ring

theorem Env_precqq100_le : ∀ j : Nat, 256 ≤ j + 1 →
    PhiAssemblyEnv 100 (.prec .query .query) (Nat.pair 0 (j + 1))
      ≤ (j + 1) ^ 18 := by
  intro j hj
  have hEnvEq : PhiAssemblyEnv 100 (.prec .query .query) (Nat.pair 0 (j + 1))
      = max 100 (Nat.pair (Nat.pair 0 (j + 1))
          (Nat.pair (Nat.pair 0 (j + 1))
            (Nat.pair (Nat.pair 0 (j + 1)) (Nat.pair 0 (j + 1))))) := by
    simp only [PhiAssemblyEnv, vBoundU]
    have hmax0 : max (Nat.pair (Nat.pair 0 (j + 1)) (Nat.pair 0 (j + 1)))
        (max 0 0) = Nat.pair (Nat.pair 0 (j + 1)) (Nat.pair 0 (j + 1)) := by
      simp
    rw [hmax0]
    have hbig : Nat.pair 0 (j + 1)
        ≤ Nat.pair (Nat.pair 0 (j + 1))
          (Nat.pair (Nat.pair 0 (j + 1))
            (Nat.pair (Nat.pair 0 (j + 1)) (Nat.pair 0 (j + 1)))) :=
      le_fst_pair _ _
    omega
  rw [hEnvEq]
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · calc (100 : Nat) ≤ j + 1 := by omega
      _ = (j + 1) ^ 1 := (pow_one _).symm
      _ ≤ (j + 1) ^ 18 := Nat.pow_le_pow_right (by omega) (by norm_num)
  · rw [pair_zero_eq_sq j]
    set Y := (j + 1) * (j + 1) with hY
    have hYeq : Y = (j + 1) ^ 2 := by rw [hY, pow_two]
    have hle1 : Nat.pair Y Y ≤ (Y + 2) ^ 2 := by
      have h := pair_le_quad Y Y
      simpa using h
    have hYle4 : Y ≤ (Y + 6) ^ 4 := by
      calc Y ≤ Y + 6 := by omega
        _ = (Y + 6) ^ 1 := (pow_one _).symm
        _ ≤ (Y + 6) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : Nat.pair Y (Nat.pair Y Y) ≤ (Y + 6) ^ 4 := by
      refine le_trans (pair_le_quad Y (Nat.pair Y Y)) ?_
      have hmax : max Y (Nat.pair Y Y) ≤ (Y + 2) ^ 2 :=
        Nat.max_le.mpr ⟨by nlinarith [sq_nonneg Y], hle1⟩
      refine le_trans (Nat.pow_le_pow_left
        (show max Y (Nat.pair Y Y) + 2 ≤ (Y + 2) ^ 2 + 2 by omega) 2) ?_
      have hbase : (Y + 2) ^ 2 + 2 ≤ (Y + 6) ^ 2 := by
        nlinarith [sq_nonneg Y]
      calc ((Y + 2) ^ 2 + 2) ^ 2 ≤ ((Y + 6) ^ 2) ^ 2 :=
            Nat.pow_le_pow_left hbase _
        _ = (Y + 6) ^ 4 := by simp [← pow_mul]
    have hY6 : (Y + 6) ^ 4 + 2 ≤ (j + 1) ^ 9 := by
      have hle1' : Y + 6 ≤ 2 * Y := by
        have hsq : 256 * 256 ≤ (j + 1) ^ 2 := by
          rw [pow_two]
          exact Nat.mul_le_mul hj hj
        nlinarith [hsq]
      have hX2 : 2 ≤ (j + 1) ^ 8 := by
        calc (2 : Nat) ≤ (j + 1) ^ 1 := by rw [pow_one]; omega
          _ ≤ (j + 1) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have hstep : (Y + 6) ^ 4 ≤ 16 * (j + 1) ^ 8 := by
        calc (Y + 6) ^ 4 ≤ (2 * Y) ^ 4 := Nat.pow_le_pow_left hle1' _
          _ = 16 * (j + 1) ^ 8 := by rw [hYeq]; ring
      have hstep2 : 16 * (j + 1) ^ 8 + 2 ≤ (j + 1) ^ 9 := by
        have e : (j + 1) ^ 9 = (j + 1) * (j + 1) ^ 8 := by
          rw [pow_succ]; ring
        rw [e]
        calc 16 * (j + 1) ^ 8 + 2 ≤ 16 * (j + 1) ^ 8 + (j + 1) ^ 8 :=
              Nat.add_le_add_left hX2 _
          _ = 17 * (j + 1) ^ 8 := by ring
          _ ≤ (j + 1) * (j + 1) ^ 8 :=
              Nat.mul_le_mul_right _ (by omega)
      exact le_trans (Nat.add_le_add_right hstep 2) hstep2
    refine le_trans (pair_le_quad Y (Nat.pair Y (Nat.pair Y Y))) ?_
    have hmax2 : max Y (Nat.pair Y (Nat.pair Y Y)) ≤ (Y + 6) ^ 4 :=
      Nat.max_le.mpr ⟨hYle4, h2⟩
    calc (max Y (Nat.pair Y (Nat.pair Y Y)) + 2) ^ 2
        ≤ ((Y + 6) ^ 4 + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ ((j + 1) ^ 9) ^ 2 := Nat.pow_le_pow_left hY6 _
      _ = (j + 1) ^ 18 := by simp [← pow_mul]

theorem Sharp_precqq100_le : ∀ j : Nat, 256 ≤ j + 1 →
    PhiAssemblySharp 100 (.prec .query .query) (Nat.pair 0 (j + 1))
      ≤ 9 * (j + 1) ^ 76 := by
  intro j hj
  have hEnv := Env_precqq100_le j hj
  have hEnv3 : PhiAssemblyEnv 100 (.prec .query .query) (Nat.pair 0 (j + 1)) + 3
      ≤ (j + 1) ^ 19 := by
    have e : (j + 1) ^ 19 = (j + 1) * (j + 1) ^ 18 := by
      rw [pow_succ]; ring
    have e2 : (j + 1) * (j + 1) ^ 18 = (j + 1) ^ 18 + j * (j + 1) ^ 18 := by ring
    have h3 : 3 ≤ j * (j + 1) ^ 18 := by
      have h31 : (3 : Nat) ≤ (j + 1) ^ 18 := by
        calc (3 : Nat) ≤ (j + 1) ^ 1 := by rw [pow_one]; omega
          _ ≤ (j + 1) ^ 18 := Nat.pow_le_pow_right (by omega) (by norm_num)
      refine le_trans h31 ?_
      have hpos : 0 < j := by omega
      calc (j + 1) ^ 18 ≤ (j + 1) ^ 18 * j := Nat.le_mul_of_pos_right _ hpos
        _ = j * (j + 1) ^ 18 := by ring
    rw [e, e2]
    omega
  have hcs : codeSize (.prec .query .query) = 3 := by decide
  have hrk : rank (.prec .query .query) = 1 := by decide
  unfold PhiAssemblySharp PhiAssemblySharpSub
  rw [hcs, hrk]
  simp only [pow_one]
  set E := PhiAssemblyEnv 100 (.prec .query .query) (Nat.pair 0 (j + 1)) with hEdef
  have hsqrt : Nat.sqrt E + 3 ≤ E + 3 := by
    have h := Nat.sqrt_le_self E
    omega
  calc 3 * (E + 3) ^ (1 + 1) * (Nat.sqrt E + 3) ^ (1 + 1) * 3
      ≤ 3 * (E + 3) ^ (1 + 1) * (E + 3) ^ (1 + 1) * 3 := by
        exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl
          (Nat.pow_le_pow_left hsqrt _)) le_rfl
    _ = 9 * (E + 3) ^ 4 := by ring
    _ ≤ 9 * (j + 1) ^ 76 := by
        refine Nat.mul_le_mul_left _ ?_
        calc (E + 3) ^ 4 ≤ ((j + 1) ^ 19) ^ 4 := Nat.pow_le_pow_left hEnv3 _
          _ = (j + 1) ^ 76 := by simp [← pow_mul]

/-- Ψv5 is not dominated by any constant multiple of Sharp,
even at the fixed code `.prec .query .query` and fixed fuel
100: for every C some snd j has
`C * Sharp 100 precqq (pair 0 (j+1)) < Ψv5 100 precqq (pair 0 (j+1))`
(Ψv5 ~ j^99/99! vs Sharp ~ j^72). -/
theorem not_Psi5_le_const_mul_Sharp_precqq : ∀ C : Nat, ∃ j : Nat,
    C * PhiAssemblySharp 100 (.prec .query .query) (Nat.pair 0 (j + 1))
      < Ψv5 100 (.prec .query .query) (Nat.pair 0 (j + 1)) := by
  intro C
  refine ⟨C * (2 ^ 99 * Nat.factorial 99) * 9 + 300, ?_⟩
  set j := C * (2 ^ 99 * Nat.factorial 99) * 9 + 300 with hjdef
  have hj256 : 256 ≤ j + 1 := by omega
  have hPsi : (j + 2) ^ 99 ≤ (2 ^ 99 * Nat.factorial 99)
      * Ψv5 100 (.prec .query .query) (Nat.pair 0 (j + 1)) :=
    Ψv5_lower_pow 99 (j + 1) 0
  have hSharp := Sharp_precqq100_le j hj256
  have hCle : C * PhiAssemblySharp 100 (.prec .query .query) (Nat.pair 0 (j + 1))
      ≤ C * 9 * (j + 1) ^ 76 := by
    calc C * PhiAssemblySharp 100 (.prec .query .query) (Nat.pair 0 (j + 1))
        ≤ C * (9 * (j + 1) ^ 76) := Nat.mul_le_mul_left _ hSharp
      _ = C * 9 * (j + 1) ^ 76 := by ring
  have hKlt : C * 9 * (2 ^ 99 * Nat.factorial 99) < j + 1 := by
    have e : C * 9 * (2 ^ 99 * Nat.factorial 99)
        = C * (2 ^ 99 * Nat.factorial 99) * 9 := by ring
    omega
  have key : (C * 9 * (j + 1) ^ 76) * (2 ^ 99 * Nat.factorial 99)
      < Ψv5 100 (.prec .query .query) (Nat.pair 0 (j + 1))
        * (2 ^ 99 * Nat.factorial 99) := by
    refine lt_of_lt_of_le (b := (j + 2) ^ 99) ?_ ?_
    · calc (C * 9 * (j + 1) ^ 76) * (2 ^ 99 * Nat.factorial 99)
          = (j + 1) ^ 76 * (C * 9 * (2 ^ 99 * Nat.factorial 99)) := by ring
        _ < (j + 1) ^ 76 * (j + 1) :=
          (Nat.mul_lt_mul_left (pow_pos (by omega) _)).mpr hKlt
        _ ≤ (j + 1) ^ 76 * (j + 1) ^ 23 := by
          refine Nat.mul_le_mul_left _ ?_
          calc j + 1 = (j + 1) ^ 1 := (pow_one _).symm
            _ ≤ (j + 1) ^ 23 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ = (j + 1) ^ 99 := by rw [← pow_add]
        _ ≤ (j + 2) ^ 99 := Nat.pow_le_pow_left (by omega) _
    · rw [Nat.mul_comm]
      exact hPsi
  have hCleK : (C * PhiAssemblySharp 100 (.prec .query .query) (Nat.pair 0 (j + 1)))
        * (2 ^ 99 * Nat.factorial 99)
      ≤ (C * 9 * (j + 1) ^ 76) * (2 ^ 99 * Nat.factorial 99) :=
    Nat.mul_le_mul_right _ hCle
  exact (Nat.mul_lt_mul_right
    (Nat.mul_pos (pow_pos (by norm_num) _) (Nat.factorial_pos _))).mp
    (lt_of_le_of_lt hCleK key)

/-- No constant C in (codeSize, F) form dominates Ψv5 by
C·Sharp at `.prec .query .query`: the ∀C∃j refutation above
at fixed fuel 100. -/
theorem not_exists_const_Psi5_le_mul_Sharp_precqq :
    ¬ ∃ C : Nat, ∀ (F : Nat) (x : Nat),
      Ψv5 F (.prec .query .query) x
        ≤ C * PhiAssemblySharp F (.prec .query .query) x := by
  rintro ⟨C, hC⟩
  obtain ⟨j, hj⟩ := not_Psi5_le_const_mul_Sharp_precqq C
  have hle := hC 100 (Nat.pair 0 (j + 1))
  omega

#print axioms Env_precqq100_le
#print axioms Sharp_precqq100_le
#print axioms not_Psi5_le_const_mul_Sharp_precqq
#print axioms not_exists_const_Psi5_le_mul_Sharp_precqq


/-! ## Close-out audit summary (loop_clockfreephi_17)

Summary conjunction of the banked PhiAssemblySharp
substitution discharges (loops_12/13, exact statements
replayed — no reproof): squared crossings at all reps
(rep1 ∀k via `sharp_precTower4_crossing`, rep2 both forms
via `sharp_sq_cross_rep2`), product d7 at rfindNest 24,
product odd at rfindNest (all s), and the satCodeC odd
input for Sharp (all s ≥ 2, replayed satCode).  Min-form
counterparts and refutations are inventoried in the loop
record; the PhiSubst abstract conditionals themselves
(BoundFn over PhiSubstShadow) are not imported here. -/

theorem PhiAssemblySharp_substitutions_discharged :
    (∀ (m k : Nat), 1 ≤ k →
      (k - 2) * (k - 1) / 2 + 1
        < PhiAssemblySharp (k * k) (precTower 4) (Nat.pair m m))
    ∧ (∀ m : Nat,
      (m * m + 2 * m + 10 - 2) * (m * m + 2 * m + 10 - 1) / 2 + 1
          < PhiAssemblySharp ((m * m + 2 * m + 10) * (m * m + 2 * m + 10))
            (precTower 4) (Nat.pair m m)
        ∧ (m * m + 2 * m + 9 - 3) * (m * m + 2 * m + 9 - 2) / 2 + 1
          < PhiAssemblySharp ((m * m + 2 * m + 9) * (m * m + 2 * m + 9))
            (precTower 4) (Nat.pair m m))
    ∧ altQ 7 < PhiAssemblySharp 25 (rfindNest 24) 0
    ∧ (∀ s : Nat, altQ (2 * s + 1)
        < PhiAssemblySharp (3 * (2 * s + 1) + 4)
            (rfindNest (3 * (2 * s + 1) + 3)) 0)
    ∧ (∀ s : Nat, 2 ≤ s → altQ (2 * s + 1)
        ≤ PhiAssemblySharp (3 * (2 * s + 1) + 4) (satCode s) 0) :=
  ⟨fun m k hk => sharp_precTower4_crossing m k hk,
    fun m => sharp_sq_cross_rep2 m,
    sharp_prod_cross_d7_rfindNest,
    fun s => sharp_prod_cross_odd_rfindNest s,
    sharp_satCode_odd_input⟩

#print axioms PhiAssemblySharp_substitutions_discharged


/-! ## Residuals R2/R4 + PhiSubst input packaging (loop_clockfreephi_18)

R2: Sharp sq0 at rep1 was an unnamed corollary (banked ∀k
sq1 crossing + pointwise gadgetSq0 ≤ gadgetSq1-form);
packaged here.  R4: Sharp at crossCode decided directly by
banked Sharp machinery (rank ≥ 7 factor) — dial-shaped, no
new crossing computation.  R1: PhiSubst conditional input
shapes (gadgetSq1/gadgetSq0/altQP/satCodeC/crossCodeC defs
verified identical in form to own-file gadgetSq-form/altQ/
satCode/crossCode) discharged in-file for Ψ = PhiAssemblySharp
only; literal cross-file application inside PhiSubstShadow
(read-only) not performed — see record residuals. -/

theorem gadgetSq0form_le_sq1form : ∀ k : Nat,
    (k - 3) * (k - 2) / 2 + 1 ≤ (k - 2) * (k - 1) / 2 + 1 := by
  intro k
  have h1 : (k - 3) * (k - 2) ≤ (k - 2) * (k - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- R2: Sharp sq0 crossing at all reps (in particular rep1),
from `sharp_precTower4_crossing` + gadget domination. -/
theorem sharp_sq0_cross_all : ∀ (m k : Nat), 1 ≤ k →
    (k - 3) * (k - 2) / 2 + 1
      < PhiAssemblySharp (k * k) (precTower 4) (Nat.pair m m) :=
  fun m k hk => lt_of_le_of_lt (gadgetSq0form_le_sq1form k)
    (sharp_precTower4_crossing m k hk)

/-- R2 at rep1 parameter k = m*m+m+9 (sq0_cross shape). -/
theorem sharp_sq0_cross_rep1 : ∀ m : Nat,
    (m * m + m + 9 - 3) * (m * m + m + 9 - 2) / 2 + 1
      < PhiAssemblySharp ((m * m + m + 9) * (m * m + m + 9))
          (precTower 4) (Nat.pair m m) :=
  fun m => sharp_sq0_cross_all m _ (by omega)

theorem rank_crossCode_ge_seven : 7 ≤ rank crossCode := by
  calc (7 : Nat) = rank (precTower 7) := (rank_precTower 7).symm
    _ ≤ max (rank (precTower 7)) (rank sqCode2) := Nat.le_max_left _ _
    _ = rank crossCode := rfl

/-- R4: Sharp at crossCode, d = 7 — decided by the rank
factor alone: Sharp ≥ (Env+3)^(rank+1) ≥ 28^8 > 5467 = altQ 7
(Env ≥ 25 by le_PhiAssemblyEnv, rank crossCode ≥ 7). -/
theorem PhiAssemblySharpSub_ge_pow : ∀ (c : OCode) (E : Nat),
    (E + 3) ^ (rank c + 1) ≤ PhiAssemblySharpSub c E := by
  intro c E
  unfold PhiAssemblySharpSub
  calc (E + 3) ^ (rank c + 1)
      ≤ codeSize c * (E + 3) ^ (rank c + 1) :=
      Nat.le_mul_of_pos_left _ (codeSize_pos _)
    _ ≤ (codeSize c * (E + 3) ^ (rank c + 1))
        * (Nat.sqrt E + 3) ^ (rank c + 1) :=
      Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    _ ≤ ((codeSize c * (E + 3) ^ (rank c + 1))
        * (Nat.sqrt E + 3) ^ (rank c + 1)) * 3 ^ rank c :=
      Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)

theorem sharp_crossCode_d7 :
    altQ 7 < PhiAssemblySharp 25 crossCode 0 := by
  have hEnv : 25 ≤ PhiAssemblyEnv 25 crossCode 0 :=
    le_trans (Nat.le_max_left 25 0) (le_PhiAssemblyEnv 25 crossCode 0)
  have hrank := rank_crossCode_ge_seven
  have hge : (PhiAssemblyEnv 25 crossCode 0 + 3) ^ (rank crossCode + 1)
      ≤ PhiAssemblySharp 25 crossCode 0 :=
    PhiAssemblySharpSub_ge_pow crossCode _
  have hpow : (28 : Nat) ^ 8
      ≤ (PhiAssemblyEnv 25 crossCode 0 + 3) ^ (rank crossCode + 1) :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_left (by omega) _)
  have halt : altQ 7 = 5467 := by decide
  rw [halt]
  refine lt_of_lt_of_le ?_ (le_trans hpow hge)
  norm_num

/-- R1 packaging: PhiSubst `hPhiRecCrossRep` input shape at
Ψ = PhiAssemblySharp (∀ m ≥ 4, both gadget forms at rep2). -/
theorem phisubst_hPhiRecCrossRep_sharp : ∀ m : Nat, 4 ≤ m →
    (m * m + 2 * m + 10 - 2) * (m * m + 2 * m + 10 - 1) / 2 + 1
        < PhiAssemblySharp ((m * m + 2 * m + 10) * (m * m + 2 * m + 10))
          (precTower 4) (Nat.pair m m)
      ∧ (m * m + 2 * m + 9 - 3) * (m * m + 2 * m + 9 - 2) / 2 + 1
        < PhiAssemblySharp ((m * m + 2 * m + 9) * (m * m + 2 * m + 9))
          (precTower 4) (Nat.pair m m) :=
  fun m _ => sharp_sq_cross_rep2 m

/-- R1 packaging: PhiSubst `not_prodGap_of_cross_d7` input
shape at Ψ = PhiAssemblySharp (crossCode). -/
theorem phisubst_prod_cross_d7_sharp :
    altQ 7 < PhiAssemblySharp 25 crossCode 0 :=
  sharp_crossCode_d7

/-- R1 packaging: PhiSubst `not_prodGap_of_cross_odd` input
shape at Ψ = PhiAssemblySharp, satCode codes (s ≥ 2). -/
theorem phisubst_prod_cross_odd_sharp_satCode : ∀ s : Nat, 2 ≤ s →
    altQ (2 * s + 1)
      ≤ PhiAssemblySharp (3 * (2 * s + 1) + 4) (satCode s) 0 :=
  sharp_satCode_odd_input

#print axioms sharp_sq0_cross_rep1
#print axioms sharp_crossCode_d7
#print axioms phisubst_hPhiRecCrossRep_sharp
#print axioms phisubst_prod_cross_d7_sharp
#print axioms phisubst_prod_cross_odd_sharp_satCode

#print axioms eval_empty_le_PhiAssembly
#print axioms tmCost_empty_le_PhiAssembly

#print axioms eval_empty_le_Phi
#print axioms tmCost_empty_le_Phi
#print axioms sq1_cross
#print axioms sq0_cross
#print axioms prod_cross_d7
#print axioms sq1_straight_persistence
#print axioms prod_straight_persistence


end ClockFreePhiShadow
