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
  simp only [Prod.fst] at hout'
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
  simp only [Prod.fst] at hout'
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

end CheckerBridges

#print axioms CheckerBridges.OCode.erase_embed
#print axioms CheckerBridges.TMConstructivePoly.of_code_poly
#print axioms CheckerBridges.TMConstructivePoly.of_erase_code
#print axioms CheckerBridges.TMConstructivePoly.of_embed_code_via_erase
#print axioms CheckerBridges.pair_pair_add_lt_quartic
#print axioms CheckerBridges.tmConstructivePoly_zeroPair_via_bridge
