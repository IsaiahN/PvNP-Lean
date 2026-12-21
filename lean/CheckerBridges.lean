import SlotIIAtom

/-!
# CheckerBridges — filler-property checker readiness (standalone module)

This module is NOT in the lakefile; check standalone with
`lake env lean CheckerBridges.lean` from `PvNP-Lean/lean` after
`lake build SlotIIAtom`. It imports the current SlotIIAtom olean and
composes bridges on top of it without editing SlotIIAtom.lean.

Contents, by increment (see papers/loop_slotii_subgaps_watson13c_NN.md):
- Increment 01 (loop 13c-01): poly-grade `of_code` bridge and the
  query-free erase route for `TMConstructivePoly`.
- Increment 02 (loop 13c-02): prec/rfind' fuel invariants at code grade.
- Increment 03 (loop 13c-03): INVENTED `TM2ConstructivePoly` predicate
  and the three concrete TM2 checker exhibits (zero-pair, eq, le).
- Increment 04 (loop 13c-04): CONDITIONAL TM2-to-OCode bridge.

No filler is exhibited and no existence is claimed anywhere here.
Concrete-property exhibits only.
-/

namespace CheckerBridges

open SlotIIAtom

/-- Erasure after embedding is the identity on Mathlib codes: embed codes
contain no `query`, so `OCode.erase` (which maps `query` to zero) undo
the embedding constructor by constructor. -/
theorem OCode.erase_embed : ∀ c : Nat.Partrec.Code, (OCode.embed c).erase = c := by
  intro c
  induction c with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | pair cf cg ihf ihg => simp [OCode.embed, OCode.erase, ihf, ihg]
  | comp cf cg ihf ihg => simp [OCode.embed, OCode.erase, ihf, ihg]
  | prec cf cg ihf ihg => simp [OCode.embed, OCode.erase, ihf, ihg]
  | rfind' cf ihf => simp [OCode.embed, OCode.erase, ihf]

/-- Poly-grade `of_code` bridge (INVENTED/COMPOSED this pass): a Mathlib
code deciding `Qb` within a polynomial fuel bound in `c.1 + c.2` yields
`TMConstructivePoly`. Mirrors `TMConstructive.of_code` (SlotIIAtom) at
poly grade; proof via `embed_evalnQ_fst_eq_evaln`. -/
theorem TMConstructivePoly.of_code_poly (S : SlotData) (chk : Nat.Partrec.Code)
    (p : Polynomial Nat)
    (h : ∀ c : Cost, ∃ out,
      Nat.Partrec.Code.evaln (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2) = some out
        ∧ (out = 0 ↔ S.Qb c = true)) :
    TMConstructivePoly S := by
  refine ⟨OCode.embed chk, p, fun c => ?_⟩
  obtain ⟨out, hout, hiff⟩ := h c
  have hagree := embed_evalnQ_fst_eq_evaln (p.eval (c.1 + c.2)) chk
    (Nat.pair c.1 c.2) (fun _ => false)
  rw [hout] at hagree
  obtain ⟨⟨out', q⟩, hq, hout'⟩ := Option.map_eq_some_iff.mp hagree
  subst hout'
  exact ⟨out', q, hq, hiff⟩

/-- Query-free erase route at poly grade (the exact predicate-side lemma
the erase bridge `queryFree_evalnQ_fst_eq_evaln_erase` needs): a
query-free OCode whose erasure decides `Qb` within a polynomial fuel
bound yields `TMConstructivePoly`. The side condition `chk.queryFree =
true` is explicit in the hypotheses. -/
theorem TMConstructivePoly.of_erase_code (S : SlotData) (chk : OCode)
    (hq : chk.queryFree = true) (p : Polynomial Nat)
    (h : ∀ c : Cost, ∃ out,
      Nat.Partrec.Code.evaln (p.eval (c.1 + c.2)) chk.erase (Nat.pair c.1 c.2)
        = some out ∧ (out = 0 ↔ S.Qb c = true)) :
    TMConstructivePoly S := by
  refine ⟨chk, p, fun c => ?_⟩
  obtain ⟨out, hout, hiff⟩ := h c
  have hagree := queryFree_evalnQ_fst_eq_evaln_erase (p.eval (c.1 + c.2)) chk hq
    (Nat.pair c.1 c.2)
  rw [hout] at hagree
  obtain ⟨⟨out', q⟩, hq', hout'⟩ := Option.map_eq_some_iff.mp hagree
  subst hout'
  exact ⟨out', q, hq', hiff⟩

/-- Embed codes discharge the query-free side condition (exhibit for the
erase route): `OCode.queryFree_embed` plus `OCode.erase_embed` identify
the erase route on embed codes with the direct `of_code_poly` route. -/
theorem TMConstructivePoly.of_embed_code_via_erase (S : SlotData)
    (chk : Nat.Partrec.Code) (p : Polynomial Nat)
    (h : ∀ c : Cost, ∃ out,
      Nat.Partrec.Code.evaln (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2) = some out
        ∧ (out = 0 ↔ S.Qb c = true)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_erase_code S (OCode.embed chk)
    (OCode.queryFree_embed chk) p
  intro c
  obtain ⟨out, hout, hiff⟩ := h c
  rw [OCode.erase_embed] at *
  exact ⟨out, hout, hiff⟩

/-- Pair-value bound: `Nat.pair a (Nat.pair b (a+b))` is below the quartic
polynomial `(2(X+1)^2+1)^2+1` evaluated at `a+b`. This is the fuel-bound
half of §25 (`tmConstructivePoly_zeroPair`), factored out for reuse. -/
theorem pair_pair_add_lt_quartic (a b : Nat) :
    Nat.pair a (Nat.pair b (a + b))
      < ((2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1).eval (a + b) := by
  have h1 : Nat.pair b (a + b) < (a + b + 1) ^ 2 := by
    have h := Nat.pair_lt_max_add_one_sq b (a + b)
    have hmax : max b (a + b) = a + b := max_eq_right (Nat.le_add_left _ _)
    rwa [hmax] at h
  have h2 : Nat.pair a (Nat.pair b (a + b))
      < (max a (Nat.pair b (a + b)) + 1) ^ 2 :=
    Nat.pair_lt_max_add_one_sq _ _
  have h3 : max a (Nat.pair b (a + b)) ≤ (a + b) + (a + b + 1) ^ 2 := by
    apply max_le
    · have : a ≤ a + b := Nat.le_add_right _ _
      omega
    · omega
  have h4 : (max a (Nat.pair b (a + b)) + 1) ^ 2
      ≤ (2 * (a + b + 1) ^ 2 + 1) ^ 2 := by
    apply Nat.pow_le_pow_left
    have hs2 : a + b + 1 ≤ (a + b + 1) ^ 2 := by
      calc a + b + 1 = (a + b + 1) * 1 := (mul_one _).symm
        _ ≤ (a + b + 1) * (a + b + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = (a + b + 1) ^ 2 := (pow_two _).symm
    omega
  have heval : ((2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1).eval (a + b)
      = (2 * (a + b + 1) ^ 2 + 1) ^ 2 + 1 := by
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  omega

/-- Zero-pair exhibit through the new poly bridge: `addCode` (reusing
`evaln_addCode` from SlotIIAtom, not reproving its simulation) plus the
factored quartic bound, composed via `TMConstructivePoly.of_code_poly`. -/
theorem tmConstructivePoly_zeroPair_via_bridge (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 = 0 ∧ c.2 = 0)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_code_poly S addCode
    ((2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1)
  intro c
  refine ⟨c.1 + c.2, evaln_addCode _ c.1 c.2 (pair_pair_add_lt_quartic c.1 c.2), ?_⟩
  rw [hS c]
  omega

/-! ## Increment 02: prec/rfind' fuel invariants at code grade -/

/-- Fuel monotonicity at `evaln` grade: success at fuel `k` persists at
any larger fuel. Via Mathlib `evaln_mono`. -/
theorem evaln_some_mono {c : Nat.Partrec.Code} {k k' n y : Nat}
    (hk : k ≤ k') (h : Nat.Partrec.Code.evaln k c n = some y) :
    Nat.Partrec.Code.evaln k' c n = some y := by
  have hmem : y ∈ Nat.Partrec.Code.evaln k c n := by simp [h]
  have hmem2 := Nat.Partrec.Code.evaln_mono hk hmem
  exact Option.mem_def.mp hmem2

/-- Guard measure: successful evaluation at fuel `k+1` on input `n`
forces `n ≤ k` (every `evaln` clause is guarded). -/
theorem evaln_input_le_of_succ {c : Nat.Partrec.Code} {k n y : Nat}
    (h : Nat.Partrec.Code.evaln (k + 1) c n = some y) : n ≤ k := by
  by_contra hgt
  push Not at hgt
  have hg : ¬ n ≤ k := by omega
  have hnone : Nat.Partrec.Code.evaln (k + 1) c n = none := by
    cases c <;> simp [Nat.Partrec.Code.evaln, hg]
  rw [hnone] at h
  simp at h

/-- One-step prec recurrence (success form): the successor case of the
`prec` clause, with the recursion at fuel `k` and the step at `k+1`. -/
theorem evaln_prec_succ_of {cf cg : Nat.Partrec.Code} {k a m z w : Nat}
    (hg : Nat.pair a (m + 1) ≤ k)
    (hrec : Nat.Partrec.Code.evaln k (.prec cf cg) (Nat.pair a m) = some z)
    (hcg : Nat.Partrec.Code.evaln (k + 1) cg (Nat.pair a (Nat.pair m z)) = some w) :
    Nat.Partrec.Code.evaln (k + 1) (.prec cf cg) (Nat.pair a (m + 1)) = some w := by
  simp only [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.unpair_pair]
  simp [hrec, hcg, hg]

/-- Base case of the `prec` clause: at second component `0`, `prec`
evaluates the base code. -/
theorem evaln_prec_zero_of {cf cg : Nat.Partrec.Code} {k a base : Nat}
    (hg : Nat.pair a 0 ≤ k)
    (hcf : Nat.Partrec.Code.evaln (k + 1) cf a = some base) :
    Nat.Partrec.Code.evaln (k + 1) (.prec cf cg) (Nat.pair a 0) = some base := by
  simp only [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.unpair_pair]
  simp [hcf, hg]

/-- One-step `rfind'` recurrence, nonzero answer: search continues at the
next index with fuel dropped by one. -/
theorem evaln_rfind'_succ_of {cf : Nat.Partrec.Code} {k a m x res : Nat}
    (hg : Nat.pair a m ≤ k)
    (hcf : Nat.Partrec.Code.evaln (k + 1) cf (Nat.pair a m) = some (x + 1))
    (hrec : Nat.Partrec.Code.evaln k (.rfind' cf) (Nat.pair a (m + 1)) = some res) :
    Nat.Partrec.Code.evaln (k + 1) (.rfind' cf) (Nat.pair a m) = some res := by
  simp only [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.unpair_pair]
  simp [hcf, hrec, hg]

/-- One-step `rfind'` recurrence, zero answer: search stops at the
current index. -/
theorem evaln_rfind'_zero_of {cf : Nat.Partrec.Code} {k a m : Nat}
    (hg : Nat.pair a m ≤ k)
    (hcf : Nat.Partrec.Code.evaln (k + 1) cf (Nat.pair a m) = some 0) :
    Nat.Partrec.Code.evaln (k + 1) (.rfind' cf) (Nat.pair a m) = some m := by
  simp only [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.unpair_pair]
  simp [hcf, hg]

/-- Prec iteration bound: if the base code succeeds at every fuel `≥ B`
and the step code succeeds at every fuel `≥ B` along the value sequence
`F`, then `prec` succeeds at fuel `k+1` whenever `B + m ≤ k` and every
level guard `pair a i ≤ k - (m - i)` holds. Induction on `m`; fuel drops
by one per recursion level. -/
theorem evaln_prec_iterate {cf cg : Nat.Partrec.Code} {a : Nat} {F : Nat → Nat} {B : Nat}
    (hcf : ∀ k, B ≤ k → Nat.Partrec.Code.evaln k cf a = some (F 0))
    (hcg : ∀ k i, B ≤ k →
      Nat.Partrec.Code.evaln k cg (Nat.pair a (Nat.pair i (F i))) = some (F (i + 1))) :
    ∀ m k, B + m ≤ k → (∀ i, i ≤ m → Nat.pair a i ≤ k - (m - i)) →
      Nat.Partrec.Code.evaln (k + 1) (.prec cf cg) (Nat.pair a m) = some (F m) := by
  intro m
  induction m with
  | zero =>
    intro k hk hg
    have hg0 : Nat.pair a 0 ≤ k := hg 0 (le_refl 0)
    exact evaln_prec_zero_of hg0 (hcf (k + 1) (by omega))
  | succ m ih =>
    intro k hk hg
    have hrecK : Nat.Partrec.Code.evaln k (.prec cf cg) (Nat.pair a m) = some (F m) := by
      have h := ih (k - 1) (by omega) (fun i hi => by
        have hgi := hg i (Nat.le_succ_of_le hi)
        omega)
      have hkk : k - 1 + 1 = k := by omega
      rwa [hkk] at h
    have hcgk : Nat.Partrec.Code.evaln (k + 1) cg (Nat.pair a (Nat.pair m (F m)))
        = some (F (m + 1)) :=
      hcg (k + 1) m (by omega)
    have hgtop : Nat.pair a (m + 1) ≤ k := by
      have h := hg (m + 1) (le_refl _)
      omega
    exact evaln_prec_succ_of hgtop hrecK hcgk

/-- Rfind' iteration bound, from a general start index `j`: `m` nonzero
answers followed by a zero answer at `j + m` yield result `j + m` at
fuel `k+1`, provided `B + m ≤ k` and level guards `pair a (j+i) ≤ k - i`. -/
theorem evaln_rfind'_iterate_aux {cf : Nat.Partrec.Code} {a : Nat} {B : Nat} :
    ∀ (m j k : Nat),
      B + m ≤ k →
      (∀ i, i < m → ∀ kk, B ≤ kk →
        ∃ x, Nat.Partrec.Code.evaln kk cf (Nat.pair a (j + i)) = some (x + 1)) →
      (∀ kk, B ≤ kk → Nat.Partrec.Code.evaln kk cf (Nat.pair a (j + m)) = some 0) →
      (∀ i, i ≤ m → Nat.pair a (j + i) ≤ k - i) →
      Nat.Partrec.Code.evaln (k + 1) (.rfind' cf) (Nat.pair a j) = some (j + m) := by
  intro m
  induction m with
  | zero =>
    intro j k hk hne hzero hg
    have hg0 : Nat.pair a j ≤ k := by
      have h := hg 0 (le_refl 0)
      omega
    have hz := hzero (k + 1) (by omega)
    have h := evaln_rfind'_zero_of hg0 hz
    simpa using h
  | succ m ih =>
    intro j k hk hne hzero hg
    have hg0 : Nat.pair a j ≤ k := by
      have h := hg 0 (Nat.zero_le _)
      omega
    obtain ⟨x, hx⟩ := hne 0 (Nat.succ_pos m) (k + 1) (by omega)
    have hrec : Nat.Partrec.Code.evaln k (.rfind' cf) (Nat.pair a (j + 1))
        = some (j + 1 + m) := by
      have h := ih (j + 1) (k - 1) (by omega)
        (fun i hi kk hkk => by
          have hne' := hne (i + 1) (by omega) kk hkk
          obtain ⟨y, hy⟩ := hne'
          refine ⟨y, ?_⟩
          have hji : j + (i + 1) = j + 1 + i := by omega
          rwa [hji] at hy)
        (fun kk hkk => by
          have hz := hzero kk hkk
          have hjm : j + (m + 1) = j + 1 + m := by omega
          rw [← hjm]
          exact hz)
        (fun i hi => by
          have hgi := hg (i + 1) (by omega)
          have hji : j + 1 + i = j + (i + 1) := by omega
          rw [hji]
          omega)
      have hkk : k - 1 + 1 = k := by omega
      rwa [hkk] at h
    have h := evaln_rfind'_succ_of hg0 hx hrec
    have hjm : j + (m + 1) = j + 1 + m := by omega
    rw [hjm]
    exact h

/-- Rfind' iteration bound at start index `0` (specialisation of the aux
lemma): the search from `pair a 0` returns `m`. -/
theorem evaln_rfind'_iterate {cf : Nat.Partrec.Code} {a : Nat} {B : Nat}
    (m k : Nat) (hk : B + m ≤ k)
    (hne : ∀ i, i < m → ∀ kk, B ≤ kk →
      ∃ x, Nat.Partrec.Code.evaln kk cf (Nat.pair a i) = some (x + 1))
    (hzero : ∀ kk, B ≤ kk → Nat.Partrec.Code.evaln kk cf (Nat.pair a m) = some 0)
    (hg : ∀ i, i ≤ m → Nat.pair a i ≤ k - i) :
    Nat.Partrec.Code.evaln (k + 1) (.rfind' cf) (Nat.pair a 0) = some m := by
  have h := evaln_rfind'_iterate_aux m 0 k hk
    (fun i hi kk hkk => by simpa using hne i hi kk hkk)
    (fun kk hkk => by simpa using hzero kk hkk)
    (fun i hi => by simpa using hg i hi)
  simpa using h

/-- Poly-fuel corollary for `prec`: with `k = p.eval s`, the level guards
follow from `pair a m + m ≤ p.eval s` by pair monotonicity in the second
component, so polynomial fuel dominates the whole iteration provided
`B + m ≤ p.eval s`. Conclusion fuel `(p+1).eval s`. -/
theorem evaln_prec_poly {cf cg : Nat.Partrec.Code} {a : Nat} {F : Nat → Nat} {B : Nat}
    (hcf : ∀ k, B ≤ k → Nat.Partrec.Code.evaln k cf a = some (F 0))
    (hcg : ∀ k i, B ≤ k →
      Nat.Partrec.Code.evaln k cg (Nat.pair a (Nat.pair i (F i))) = some (F (i + 1)))
    (p : Polynomial Nat) (s m : Nat)
    (hB : B + m ≤ p.eval s) (hg : Nat.pair a m + m ≤ p.eval s) :
    Nat.Partrec.Code.evaln ((p + 1).eval s) (.prec cf cg) (Nat.pair a m) = some (F m) := by
  have hfuel : (p + 1).eval s = p.eval s + 1 := by simp
  rw [hfuel]
  apply evaln_prec_iterate hcf hcg m (p.eval s) hB
  intro i hi
  have hmono : Nat.pair a i ≤ Nat.pair a m := pair_le_pair' le_rfl hi
  omega

/-! ## Increment 03: TM2-grade constructivity predicate (INVENTED) and exhibits

`TM2ConstructivePoly` is INVENTED this pass (no such predicate exists in
SlotIIAtom.lean). Shape mirrors FormalPapers'
`BoolOracleTM2ComputableInPolyTime` (machine + Polynomial time bound +
output on every input, Oracle.lean:382-391 in the pinned checkout) at
SlotData grade, with the output convention of the S20/S23/S24 checker
exhibits: halted configuration, verdict symbol `z` on the output stack
iff `Qb` holds, allowance for counter residue on other stacks (the
eq/le halt configurations carry residue, so exact `haltList` equality
is NOT required; the zero-pair checker happens to halt at a `haltList`).
Time is bounded by `p.eval (c.1 + c.2 + 1)`, i.e. in the unary encoding
length `|enc c| = c.1 + c.2 + 1`. -/

/-- INVENTED: TM2-grade polynomial constructivity. An encoding of `Cost`
as unary-with-separator inputs of length `c.1 + c.2 + 1`, a TM2 machine,
verdict symbols `z` (accept) and `o` (reject), and a polynomial time
bound; the machine halts within the bound pushing `[z]` iff `Qb c`. -/
def TM2ConstructivePoly (S : SlotData) : Prop :=
  ∃ (tm : Turing.BoolOracleFinTM2) (p : Polynomial Nat)
    (enc : Cost → List (tm.Γ tm.k₀)) (z o : tm.Γ tm.k₁),
    z ≠ o ∧
    (∀ c, (enc c).length = c.1 + c.2 + 1) ∧
    ∀ c, ∃ (cfg : tm.Cfg) (t : Nat),
      t ≤ p.eval (c.1 + c.2 + 1) ∧
      tm2Run tm (fun _ => false) t (tm.initList (enc c)) = some cfg ∧
      cfg.stk tm.k₁ = [if S.Qb c = true then z else o] ∧
      cfg.1 = none

/-- Unary encoding length, shared by the three exhibits. -/
theorem unaryEnc_length (a b : Nat) :
    (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2)).length
      = a + b + 1 := by
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- Exhibit: the S20 zero-pair TM2 checker (`checkerTM2`) satisfies the
INVENTED predicate at linear bound `p = X + 1` (time `a + b + 2` on unary
length `a + b + 1`), reusing `tm2_checker_zeroPair`. -/
theorem tm2ConstructivePoly_zeroPair (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 = 0 ∧ c.2 = 0)) :
    TM2ConstructivePoly S := by
  refine ⟨checkerTM2, Polynomial.X + 1,
    fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2),
    ((0 : Fin 2) : checkerTM2.Γ checkerTM2.k₁),
    ((1 : Fin 2) : checkerTM2.Γ checkerTM2.k₁),
    by
      intro h
      have h' : (0 : Fin 2) = 1 := h
      exact (by decide : (0 : Fin 2) ≠ 1) h',
    fun c => unaryEnc_length c.1 c.2, fun c => ?_⟩
  refine ⟨checkerTM2.haltList [if c.1 = 0 ∧ c.2 = 0 then (0 : Fin 2) else (1 : Fin 2)],
    c.1 + c.2 + 2, ?_, tm2_checker_zeroPair c.1 c.2, ?_, rfl⟩
  · have hev : (Polynomial.X + 1 : Polynomial Nat).eval (c.1 + c.2 + 1)
        = c.1 + c.2 + 2 := by simp
    omega
  · by_cases hq : S.Qb c = true
    · have hp : c.1 = 0 ∧ c.2 = 0 := (hS c).mp hq
      simp [Turing.BoolOracleFinTM2.haltList, checkerTM2, hq, hp]
    · have hp : ¬ (c.1 = 0 ∧ c.2 = 0) := fun h => hq ((hS c).mpr h)
      simp [Turing.BoolOracleFinTM2.haltList, checkerTM2, hq, hp]

/-- Exhibit: the S23 equality TM2 checker (`eqChkTM2`) satisfies the
INVENTED predicate at linear bound `p = X + 2` (time `a + b + 3`),
reusing `tm2_eqChecker_sim`. The halt configuration carries counter
residue on stack 2; only the output stack is constrained. -/
theorem tm2ConstructivePoly_eq (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 = c.2)) :
    TM2ConstructivePoly S := by
  refine ⟨eqChkTM2, Polynomial.X + 2,
    fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2),
    ((0 : Fin 2) : eqChkTM2.Γ eqChkTM2.k₁),
    ((1 : Fin 2) : eqChkTM2.Γ eqChkTM2.k₁),
    by
      intro h
      have h' : (0 : Fin 2) = 1 := h
      exact (by decide : (0 : Fin 2) ≠ 1) h',
    fun c => unaryEnc_length c.1 c.2, fun c => ?_⟩
  refine ⟨eqHaltCfg [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
      ((List.replicate c.1 (1 : Fin 2)).drop c.2),
    c.1 + c.2 + 3, ?_, tm2_eqChecker_sim c.1 c.2, ?_, rfl⟩
  · have hev : (Polynomial.X + 2 : Polynomial Nat).eval (c.1 + c.2 + 1)
        = c.1 + c.2 + 3 := by simp
    omega
  · have hstk : (eqHaltCfg [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
        ((List.replicate c.1 (1 : Fin 2)).drop c.2)).stk eqChkTM2.k₁
        = [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)] := by
      simp [eqHaltCfg, eqChkTM2]
    rw [hstk]
    change [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
      = [if S.Qb c = true then (0 : Fin 2) else (1 : Fin 2)]
    by_cases hq : S.Qb c = true
    · have hp : c.1 = c.2 := (hS c).mp hq
      simp [hq, hp]
    · have hp : ¬ c.1 = c.2 := fun h => hq ((hS c).mpr h)
      simp [hq, hp]

/-- Exhibit: the S24 ≤ TM2 checker (`leChkTM2`) satisfies the INVENTED
predicate at linear bound `p = X + 2` (time `a + b + 3`), reusing
`tm2_leChecker_sim`. Halt configuration carries counter residue. -/
theorem tm2ConstructivePoly_le (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 ≤ c.2)) :
    TM2ConstructivePoly S := by
  refine ⟨leChkTM2, Polynomial.X + 2,
    fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2),
    ((0 : Fin 2) : leChkTM2.Γ leChkTM2.k₁),
    ((1 : Fin 2) : leChkTM2.Γ leChkTM2.k₁),
    by
      intro h
      have h' : (0 : Fin 2) = 1 := h
      exact (by decide : (0 : Fin 2) ≠ 1) h',
    fun c => unaryEnc_length c.1 c.2, fun c => ?_⟩
  refine ⟨leHaltCfg [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
      ((List.replicate c.1 (1 : Fin 2)).drop c.2),
    c.1 + c.2 + 3, ?_, tm2_leChecker_sim c.1 c.2, ?_, rfl⟩
  · have hev : (Polynomial.X + 2 : Polynomial Nat).eval (c.1 + c.2 + 1)
        = c.1 + c.2 + 3 := by simp
    omega
  · have hstk : (leHaltCfg [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
        ((List.replicate c.1 (1 : Fin 2)).drop c.2)).stk leChkTM2.k₁
        = [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)] := by
      simp [leHaltCfg, leChkTM2]
    rw [hstk]
    change [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
      = [if S.Qb c = true then (0 : Fin 2) else (1 : Fin 2)]
    by_cases hq : S.Qb c = true
    · have hp : c.1 ≤ c.2 := (hS c).mp hq
      simp [hq, hp]
    · have hp : ¬ c.1 ≤ c.2 := fun h => hq ((hS c).mpr h)
      simp [hq, hp]

/-! ## Increment 04: CONDITIONAL TM2-to-OCode bridge

`TM2SimByOCode` is a named hypothesis (CONDITIONAL, owed by the
simulation room): the TM2 machine's halted unary-encoding behavior is
simulated by an OCode checker at polynomial fuel in `c.1 + c.2`. The
bridge theorem composes any `TM2ConstructivePoly` exhibit (increment 03
predicate) with such a simulation hypothesis. The hypothesis is
instantiated here for one machine (`checkerTM2`, zero-pair property);
the general instantiation for arbitrary machines/codes remains owed. -/

/-- CONDITIONAL hypothesis (named, not proved in general): `tm` on unary
encodings is simulated by an OCode checker at polynomial fuel, verdict
`z` on the output stack corresponding to output `0`. -/
def TM2SimByOCode (tm : Turing.BoolOracleFinTM2)
    (enc : Cost → List (tm.Γ tm.k₀)) (z : tm.Γ tm.k₁) : Prop :=
  ∃ (chk : OCode) (q : Polynomial Nat),
    ∀ (c : Cost) (cfg : tm.Cfg) (t : Nat),
      tm2Run tm (fun _ => false) t (tm.initList (enc c)) = some cfg →
      cfg.1 = none →
      ∃ (out qq : Nat),
        OEvalnQ (fun _ => false) (q.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2)
          = some (out, qq) ∧
        (out = 0 ↔ cfg.stk tm.k₁ = [z])

/-- CONDITIONAL bridge: a `TM2ConstructivePoly` exhibit plus simulations
of every TM2 machine by OCode (hypothesis `hsim`, owed by the simulation
room in general) yield `TMConstructivePoly`. The hypothesis is an
explicit argument; nothing here claims it has been proved in general. -/
theorem TMConstructivePoly.of_tm2_of_sim (S : SlotData)
    (hTM : TM2ConstructivePoly S)
    (hsim : ∀ (tm : Turing.BoolOracleFinTM2) (enc : Cost → List (tm.Γ tm.k₀))
      (z : tm.Γ tm.k₁), TM2SimByOCode tm enc z) :
    TMConstructivePoly S := by
  obtain ⟨tm, p, enc, z, o, hz, hlen, hex⟩ := hTM
  obtain ⟨chk, q, hsim'⟩ := hsim tm enc z
  refine ⟨chk, q, fun c => ?_⟩
  obtain ⟨cfg, t, ht_le, hrun, hstk, hhalt⟩ := hex c
  obtain ⟨out, qq, heval, hiff⟩ := hsim' c cfg t hrun hhalt
  refine ⟨out, qq, heval, ?_⟩
  by_cases hq : S.Qb c = true
  · have h1 : cfg.stk tm.k₁ = [z] := by rw [hstk]; simp [hq]
    have hout0 : out = 0 := hiff.mpr h1
    simp [hq, hout0]
  · have h1 : cfg.stk tm.k₁ = [o] := by rw [hstk]; simp [hq]
    have hne : cfg.stk tm.k₁ ≠ [z] := by
      rw [h1]
      intro hcon
      have : o = z := List.singleton_inj.mp hcon
      exact hz this.symm
    have hout0 : out ≠ 0 := fun h => hne (hiff.mp h)
    simp [hq, hout0]

/-- Halted configurations are step-irreducible for `checkerTM2`. -/
theorem checkerTM2_step_none_of_halted (cfg : checkerTM2.Cfg) (hcfg : cfg.1 = none) :
    checkerTM2.step (fun _ => false) cfg = none := by
  obtain ⟨l, v, S⟩ := cfg
  cases l with
  | none => rfl
  | some l => simp at hcfg

/-- Iterating the step function on `none` stays `none`. -/
theorem tm2Run_iterate_none (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool) :
    ∀ s : Nat, (fun oc => oc.bind (tm.step O))^[s] (none : Option tm.Cfg) = none := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Positive fuel from a halted configuration runs to `none`, when halted
configurations are step-irreducible. -/
theorem tm2Run_none_of_halted {tm : Turing.BoolOracleFinTM2} {O : List Bool → Bool}
    (hstep : ∀ cfg : tm.Cfg, cfg.1 = none → tm.step O cfg = none) :
    ∀ (s : Nat) (cfg : tm.Cfg), s ≠ 0 → cfg.1 = none → tm2Run tm O s cfg = none := by
  intro s cfg hs hcfg
  cases s with
  | zero => exact absurd rfl hs
  | succ s =>
    have h1 : tm2Run tm O (s + 1) cfg
        = (fun oc => oc.bind (tm.step O))^[s]
          ((fun oc => oc.bind (tm.step O)) (some cfg)) := by
      simp only [tm2Run, Function.iterate_succ_apply]
    rw [h1]
    have h2 : (fun oc => oc.bind (tm.step O)) (some cfg) = none := by
      simp [hstep cfg hcfg]
    rw [h2]
    exact tm2Run_iterate_none tm O s

/-- Run concatenation: an `s`-step run followed by `t` more steps. -/
theorem tm2Run_add_of_eq {tm : Turing.BoolOracleFinTM2} {O : List Bool → Bool}
    {s t : Nat} {cfg0 cfg1 : tm.Cfg} (h : tm2Run tm O s cfg0 = some cfg1) :
    tm2Run tm O (s + t) cfg0 = tm2Run tm O t cfg1 := by
  simp only [tm2Run] at h ⊢
  rw [add_comm s t, Function.iterate_add_apply, h]

/-- Halt uniqueness for `tm2Run`: if `init` reaches the halted `halt` in
`t0` steps and halted configurations are step-irreducible, then any
halted configuration reachable from `init` is reached in exactly `t0`
steps and equals `halt`. (Determinism of the step function plus
irreducibility; no simulation-room compilation hypothesis needed.) -/
theorem tm2Run_halt_unique {tm : Turing.BoolOracleFinTM2} {O : List Bool → Bool}
    (hstep : ∀ cfg : tm.Cfg, cfg.1 = none → tm.step O cfg = none)
    {init halt : tm.Cfg} {t0 : Nat}
    (hsim : tm2Run tm O t0 init = some halt) (hhalt : halt.1 = none) :
    ∀ {t : Nat} {cfg : tm.Cfg}, tm2Run tm O t init = some cfg → cfg.1 = none →
      t = t0 ∧ cfg = halt := by
  intro t cfg ht hcfg
  rcases le_total t t0 with hle | hle
  · have hsplit := tm2Run_add_of_eq ht (t := t0 - t)
    have he : t + (t0 - t) = t0 := by omega
    rw [he] at hsplit
    rw [hsplit] at hsim
    by_cases h0 : t0 - t = 0
    · have ht0 : t = t0 := by omega
      subst ht0
      rw [h0] at hsim
      have hsim' : cfg = halt := Option.some.inj hsim
      exact ⟨rfl, hsim'⟩
    · have hnone := tm2Run_none_of_halted hstep (t0 - t) cfg h0 hcfg
      rw [hnone] at hsim
      simp at hsim
  · have hsplit := tm2Run_add_of_eq hsim (t := t - t0)
    have he : t0 + (t - t0) = t := by omega
    rw [he] at hsplit
    rw [hsplit] at ht
    by_cases h0 : t - t0 = 0
    · have ht0 : t = t0 := by omega
      subst ht0
      rw [h0] at ht
      have ht' : halt = cfg := Option.some.inj ht
      exact ⟨rfl, ht'.symm⟩
    · have hnone := tm2Run_none_of_halted hstep (t - t0) halt h0 hhalt
      rw [hnone] at ht
      simp at ht

/-- Instance of the CONDITIONAL simulation hypothesis for `checkerTM2`
(zero-pair property): the OCode simulation is `embed addCode` at the
quartic fuel bound. Proved here by halt uniqueness over
`tm2_checker_zeroPair`; this instance is unconditional. -/
theorem tm2SimByOCode_checkerTM2 :
    TM2SimByOCode checkerTM2
      (fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2))
      ((0 : Fin 2) : checkerTM2.Γ checkerTM2.k₁) := by
  refine ⟨OCode.embed addCode, (2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1,
    fun c cfg t hrun hhalt => ?_⟩
  have huniq := tm2Run_halt_unique checkerTM2_step_none_of_halted
    (halt := checkerTM2.haltList
      [if c.1 = 0 ∧ c.2 = 0 then (0 : Fin 2) else (1 : Fin 2)])
    (t0 := c.1 + c.2 + 2) (tm2_checker_zeroPair c.1 c.2) rfl hrun hhalt
  obtain ⟨-, rfl⟩ := huniq
  have hagree := embed_evalnQ_fst_eq_evaln
    (((2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1).eval (c.1 + c.2)) addCode
    (Nat.pair c.1 c.2) (fun _ => false)
  rw [evaln_addCode _ _ _ (pair_pair_add_lt_quartic c.1 c.2)] at hagree
  obtain ⟨⟨out', qq⟩, hq, hout'⟩ := Option.map_eq_some_iff.mp hagree
  have hout'eq : out' = c.1 + c.2 := hout'
  subst hout'eq
  refine ⟨c.1 + c.2, qq, hq, ?_⟩
  constructor
  · intro hsum
    have hp : c.1 = 0 ∧ c.2 = 0 := ⟨by omega, by omega⟩
    change (checkerTM2.haltList
      [if c.1 = 0 ∧ c.2 = 0 then (0 : Fin 2) else (1 : Fin 2)]).stk checkerTM2.k₁
      = [(0 : Fin 2)]
    simp [Turing.BoolOracleFinTM2.haltList, checkerTM2, hp]
  · intro hstk
    by_cases hp : c.1 = 0 ∧ c.2 = 0
    · obtain ⟨h1, h2⟩ := hp
      omega
    · have hstk1 : (checkerTM2.haltList
          [if c.1 = 0 ∧ c.2 = 0 then (0 : Fin 2) else (1 : Fin 2)]).stk
          checkerTM2.k₁ = [(1 : Fin 2)] := by
        simp [Turing.BoolOracleFinTM2.haltList, checkerTM2, hp]
      rw [hstk1] at hstk
      change [(1 : Fin 2)] = [(0 : Fin 2)] at hstk
      simp at hstk

end CheckerBridges

#print axioms CheckerBridges.OCode.erase_embed
#print axioms CheckerBridges.TMConstructivePoly.of_code_poly
#print axioms CheckerBridges.TMConstructivePoly.of_erase_code
#print axioms CheckerBridges.TMConstructivePoly.of_embed_code_via_erase
#print axioms CheckerBridges.pair_pair_add_lt_quartic
#print axioms CheckerBridges.tmConstructivePoly_zeroPair_via_bridge
#print axioms CheckerBridges.evaln_some_mono
#print axioms CheckerBridges.evaln_input_le_of_succ
#print axioms CheckerBridges.evaln_prec_succ_of
#print axioms CheckerBridges.evaln_prec_zero_of
#print axioms CheckerBridges.evaln_rfind'_succ_of
#print axioms CheckerBridges.evaln_rfind'_zero_of
#print axioms CheckerBridges.evaln_prec_iterate
#print axioms CheckerBridges.evaln_rfind'_iterate_aux
#print axioms CheckerBridges.evaln_rfind'_iterate
#print axioms CheckerBridges.evaln_prec_poly
#print axioms CheckerBridges.unaryEnc_length
#print axioms CheckerBridges.tm2ConstructivePoly_zeroPair
#print axioms CheckerBridges.tm2ConstructivePoly_eq
#print axioms CheckerBridges.tm2ConstructivePoly_le
#print axioms CheckerBridges.TMConstructivePoly.of_tm2_of_sim
#print axioms CheckerBridges.checkerTM2_step_none_of_halted
#print axioms CheckerBridges.tm2Run_none_of_halted
#print axioms CheckerBridges.tm2Run_add_of_eq
#print axioms CheckerBridges.tm2Run_halt_unique
#print axioms CheckerBridges.tm2SimByOCode_checkerTM2
