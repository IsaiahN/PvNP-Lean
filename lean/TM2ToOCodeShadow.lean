import SlotIIAtom
import Mathlib.Computability.Halting

/-!
# TM2-to-OCode simulation room (shadow, standalone)

Loop 01 finding: the universal statement `forall tm enc z, TM2SimByOCode
tm enc z` (the hypothesis `hsim` of `TMConstructivePoly.of_tm2_of_sim`,
SlotIIAtom S32) is FALSE for arbitrary `enc`: a one-step head-copy machine
fed a halting-problem encoding would force an OCode checker to decide a
noncomputable predicate (`ComputablePred.halting_problem`, Mathlib).
The polynomial fuel clause is not even needed for the refutation.
What remains open (loop 02 onwards): the universal statement restricted
to computable / length-bounded encodings and polynomial-time machines,
where the missing lemma is a compositional TM2-step-to-code compiler
with polynomial `evaln` fuel. No P vs NP claim, no circuit lower bound.
-/

namespace TM2ToOCodeShadow

open SlotIIAtom

theorem oevalnQ_false_fst_eq_evaln_erase :
    ∀ (k : Nat) (s : OCode) (n : Nat),
      (OEvalnQ (fun _ => false) k s n).map Prod.fst
        = Nat.Partrec.Code.evaln k s.erase n := by
  intro k
  induction k with
  | zero => intro s n; simp only [OEvalnQ, Nat.Partrec.Code.evaln, Option.map_none]
  | succ k ihk =>
    intro s
    induction s with
    | zero => intro n; simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
    | succ => intro n; simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
    | left => intro n; simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
    | right => intro n; simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
    | query =>
      intro n
      simp only [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
      cases hg : (guard (n ≤ k) : Option Unit) <;> simp [hg]
    | pair cf cg ihf ihg =>
      intro n
      have hf' := ihf n
      have hg' := ihg n
      cases hcf : OEvalnQ (fun _ => false) (k + 1) cf n with
      | none =>
        have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase n = none := by
          rw [← hf', hcf]; rfl
        simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcf, h1] <;>
          cases h : (guard (n ≤ k) : Option Unit) <;> simp [h] <;> rfl
      | some p =>
        obtain ⟨x, qx⟩ := p
        have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase n = some x := by
          rw [← hf', hcf]; rfl
        cases hcg : OEvalnQ (fun _ => false) (k + 1) cg n with
        | none =>
          have h2 : Nat.Partrec.Code.evaln (k + 1) cg.erase n = none := by
            rw [← hg', hcg]; rfl
          simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcf, hcg, h1, h2] <;>
            cases h : (guard (n ≤ k) : Option Unit) <;> simp [h] <;> rfl
        | some p2 =>
          obtain ⟨y, qy⟩ := p2
          have h2 : Nat.Partrec.Code.evaln (k + 1) cg.erase n = some y := by
            rw [← hg', hcg]; rfl
          simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcf, hcg, h1, h2]
    | comp cf cg ihf ihg =>
      intro n
      have hg' := ihg n
      cases hcg : OEvalnQ (fun _ => false) (k + 1) cg n with
      | none =>
        have h2 : Nat.Partrec.Code.evaln (k + 1) cg.erase n = none := by
          rw [← hg', hcg]; rfl
        simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcg, h2]
      | some p =>
        obtain ⟨x, qx⟩ := p
        have h2 : Nat.Partrec.Code.evaln (k + 1) cg.erase n = some x := by
          rw [← hg', hcg]; rfl
        have hf' := ihf x
        cases hcf : OEvalnQ (fun _ => false) (k + 1) cf x with
        | none =>
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase x = none := by
            rw [← hf', hcf]; rfl
          simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcg, hcf, h2, h1]
        | some p2 =>
          obtain ⟨y, qy⟩ := p2
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase x = some y := by
            rw [← hf', hcf]; rfl
          simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcg, hcf, h2, h1]
    | prec cf cg ihf ihg =>
      intro n
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hg]
      | some _ =>
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
          ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
        simp only [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hg,
          Option.bind_some, Nat.unpaired, Nat.unpair_pair, Option.map_bind]
        cases hcf : OEvalnQ (fun _ => false) (k + 1) cf a with
        | none =>
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase a = none := by
            have hf' := ihf a
            rw [← hf', hcf]; rfl
          have hprec_none := evaln_prec_none_of_cf_none (k + 1) cf.erase cg.erase a m h1
          cases m with
          | zero => simp [hcf, h1, hprec_none]
          | succ y =>
            have h1k : Nat.Partrec.Code.evaln k cf.erase a = none :=
              evaln_none_of_succ_none h1
            have hprec_none_k := evaln_prec_none_of_cf_none k cf.erase cg.erase a y h1k
            simp [hcf, h1, hprec_none_k]
        | some p =>
          obtain ⟨base, qb⟩ := p
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase a = some base := by
            have hf' := ihf a
            rw [← hf', hcf]; rfl
          cases m with
          | zero => simp [hcf, h1]
          | succ y =>
            have hp' := ihk (.prec cf cg) (Nat.pair a y)
            cases hprec : OEvalnQ (fun _ => false) k (.prec cf cg) (Nat.pair a y) with
            | none =>
              have h2 : Nat.Partrec.Code.evaln k (.prec cf.erase cg.erase) (Nat.pair a y)
                  = none := by
                show Nat.Partrec.Code.evaln k (OCode.erase (.prec cf cg)) (Nat.pair a y) = none
                rw [← hp', hprec]; rfl
              have hprec' : OEvalnQ (fun _ => false) k (.prec cf cg)
                  (Nat.pair a y) = none := hprec
              simp [hcf, hprec', h1, h2]
            | some pp =>
              obtain ⟨i, qi⟩ := pp
              have h2 : Nat.Partrec.Code.evaln k (.prec cf.erase cg.erase) (Nat.pair a y)
                  = some i := by
                show Nat.Partrec.Code.evaln k (OCode.erase (.prec cf cg)) (Nat.pair a y) = some i
                rw [← hp', hprec]; rfl
              have hprec' : OEvalnQ (fun _ => false) k (.prec cf cg)
                  (Nat.pair a y) = some (i, qi) := hprec
              have hg' := ihg (Nat.pair a (Nat.pair y i))
              cases hcg : OEvalnQ (fun _ => false) (k + 1) cg
                  (Nat.pair a (Nat.pair y i)) with
              | none =>
                have h3 : Nat.Partrec.Code.evaln (k + 1) cg.erase
                    (Nat.pair a (Nat.pair y i)) = none := by
                  rw [← hg', hcg]; rfl
                simp [hcf, hprec', hcg, h1, h2, h3]
              | some p3 =>
                obtain ⟨z, qz⟩ := p3
                have h3 : Nat.Partrec.Code.evaln (k + 1) cg.erase
                    (Nat.pair a (Nat.pair y i)) = some z := by
                  rw [← hg', hcg]; rfl
                simp [hcf, hprec', hcg, h1, h2, h3]
    | rfind' cf ihf =>
      intro n
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hg]
      | some _ =>
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
          ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
        simp only [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hg,
          Option.bind_some, Nat.unpaired, Nat.unpair_pair, Option.map_bind]
        have hf' := ihf (Nat.pair a m)
        cases hcf : OEvalnQ (fun _ => false) (k + 1) cf (Nat.pair a m) with
        | none =>
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase (Nat.pair a m) = none := by
            rw [← hf', hcf]; rfl
          simp [hcf, h1]
        | some p =>
          obtain ⟨x, qx⟩ := p
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase (Nat.pair a m) = some x := by
            rw [← hf', hcf]; rfl
          cases x with
          | zero => simp [hcf, h1]
          | succ x' =>
            have hr' := ihk (.rfind' cf) (Nat.pair a (m + 1))
            cases hrec : OEvalnQ (fun _ => false) k (.rfind' cf) (Nat.pair a (m + 1)) with
            | none =>
              have h2 : Nat.Partrec.Code.evaln k (.rfind' cf.erase) (Nat.pair a (m + 1))
                  = none := by
                show Nat.Partrec.Code.evaln k (OCode.erase (.rfind' cf)) (Nat.pair a (m + 1)) = none
                rw [← hr', hrec]; rfl
              have hrec' : OEvalnQ (fun _ => false) k (.rfind' cf)
                  (Nat.pair a (m + 1)) = none := hrec
              simp [hcf, hrec', h1, h2]
            | some p3 =>
              obtain ⟨res, qr⟩ := p3
              have h2 : Nat.Partrec.Code.evaln k (.rfind' cf.erase) (Nat.pair a (m + 1))
                  = some res := by
                show Nat.Partrec.Code.evaln k (OCode.erase (.rfind' cf)) (Nat.pair a (m + 1)) = some res
                rw [← hr', hrec]; rfl
              have hrec' : OEvalnQ (fun _ => false) k (.rfind' cf)
                  (Nat.pair a (m + 1)) = some (res, qr) := hrec
              simp [hcf, hrec', h1, h2]
attribute [local instance] Classical.propDecidable

/-! ## Loop 01: a one-step head-copy machine and a halting encoding -/

/-- Peek the head of stack 0 into the state, pop it, push it to stack 1,
reset the state to `0`, halt. On a singleton input `[a]` this outputs
`[a]` in one step, matching `haltList` (state `initialState`). -/
def tm2CopyHeadStmt : Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2) (Fin 2) (Fin 2) 0 :=
  .peek 0 (fun _ o => o.getD 1)
    (.pop 0 (fun v _ => v) (.push 1 (fun v => v) (.load (fun _ => 0) .halt)))

/-- The head-copy machine over `Fin 2` stacks (via `baseTM2`, S20). -/
def copyHeadTM2 : Turing.BoolOracleFinTM2 := baseTM2 tm2CopyHeadStmt

theorem copyHeadTM2_run_one (a : Fin 2) :
    tm2Run copyHeadTM2 (fun _ => false) 1 (copyHeadTM2.initList [a])
      = some (copyHeadTM2.haltList [a]) := by
  simp only [tm2Run, Function.iterate_one, Option.bind_some, copyHeadTM2, baseTM2,
    tm2CopyHeadStmt, Turing.BoolOracleFinTM2.step_def,
    Turing.BoolOracleFinTM2.initList_def, Turing.BoolOracleFinTM2.haltList_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_pop, Turing.OracleTM2.stepAux_push,
    Turing.OracleTM2.stepAux_load, Turing.OracleTM2.stepAux_halt]
  congr 1
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem copyHeadTM2_haltList_stk (L : List (copyHeadTM2.Γ copyHeadTM2.k₁)) :
    (copyHeadTM2.haltList L).stk copyHeadTM2.k₁ = L :=
  rfl

/-- Halting predicate on costs: the code decoded from the first component
halts on the second component. -/
def haltPred (c : Cost) : Prop :=
  (Nat.Partrec.Code.eval (Nat.Partrec.Code.ofNatCode c.1) c.2).Dom

/-- The symbol fed to the head-copy machine for cost `c`. -/
noncomputable def haltSym (c : Cost) : Fin 2 :=
  if haltPred c then 0 else 1

theorem haltSym_eq_zero_iff (c : Cost) : haltSym c = 0 ↔ haltPred c := by
  by_cases h : haltPred c <;> simp [haltSym, h]

/-- The encoding: singleton list carrying `haltSym c` on stack `k₀`. -/
noncomputable def haltEnc (c : Cost) :
    List (copyHeadTM2.Γ copyHeadTM2.k₀) := [haltSym c]

/-! ## Loop 01: computability helpers for the refutation -/

theorem computable_decide_snd_eq_zero :
    Computable (fun p : Nat × Nat => decide (p.2 = 0)) := by
  have hb : Computable (fun p : Nat × Nat => p.1 == p.2) := (Primrec.beq (α := Nat)).to_comp
  have h := hb.comp
    ((Computable.snd (α := Nat) (β := Nat)).pair (Computable.const (α := Nat × Nat) (σ := Nat) 0))
  exact h.of_eq fun p => by by_cases hp : p.2 = 0 <;> simp [hp]

theorem partrec2_eq_zero_some :
    Partrec₂ (fun _ out : Nat => if out = 0 then Part.some (0 : Nat) else Part.none) := by
  have h : Partrec (fun p : Nat × Nat => if p.2 = 0 then Part.some (0 : Nat) else Part.none) := by
    rw [show (fun p : Nat × Nat => if p.2 = 0 then Part.some (0 : Nat) else Part.none)
        = (fun p : Nat × Nat => bif decide (p.2 = 0) then Part.some (0 : Nat) else Part.none) from
        funext fun p => by by_cases hp : p.2 = 0 <;> simp [hp]]
    exact Partrec.cond computable_decide_snd_eq_zero (Partrec.const' _) Partrec.none
  exact h.to₂

theorem partrec2_ne_zero_some :
    Partrec₂ (fun _ out : Nat => if out = 0 then Part.none else Part.some (0 : Nat)) := by
  have h : Partrec (fun p : Nat × Nat => if p.2 = 0 then Part.none else Part.some (0 : Nat)) := by
    rw [show (fun p : Nat × Nat => if p.2 = 0 then Part.none else Part.some (0 : Nat))
        = (fun p : Nat × Nat => bif decide (p.2 = 0) then Part.none else Part.some (0 : Nat)) from
        funext fun p => by by_cases hp : p.2 = 0 <;> simp [hp]]
    exact Partrec.cond computable_decide_snd_eq_zero Partrec.none (Partrec.const' _)
  exact h.to₂

theorem ofNatCode_encodeCode' :
    ∀ c : Nat.Partrec.Code,
      Nat.Partrec.Code.ofNatCode (Nat.Partrec.Code.encodeCode c) = c := by
  intro c
  induction c <;> simp [Nat.Partrec.Code.encodeCode, Nat.Partrec.Code.ofNatCode,
    Nat.div2_val, *]

theorem encode_eq_encodeCode (c : Nat.Partrec.Code) :
    Encodable.encode c = Nat.Partrec.Code.encodeCode c :=
  congrFun Nat.Partrec.Code.encodeCode_eq c

/-! ## Loop 01: the universal statement over arbitrary encodings is false -/

theorem haltEnc_apply (c : Cost) : haltEnc c = [haltSym c] := rfl

/-- REFUTATION of the S32 universal hypothesis over arbitrary encodings:
not every `tm`, `enc`, `z` admit a `TM2SimByOCode` simulation. The
head-copy machine on the halting encoding would force an OCode checker
(under the empty oracle) to decide the halting predicate on costs, hence
to decide, for codes at fixed input `0`, `(eval c 0).Dom`, contradicting
Mathlib's `ComputablePred.halting_problem`. The polynomial fuel bound in
`TM2SimByOCode` is not needed for the refutation; `enc` itself is too
general. Restricting `enc` (computable, length-bounded) is loop 02. -/
theorem not_forall_tm2SimByOCode :
    ¬ ∀ (tm : Turing.BoolOracleFinTM2) (enc : Cost → List (tm.Γ tm.k₀))
      (z : tm.Γ tm.k₁), TM2SimByOCode tm enc z := by
  intro h
  obtain ⟨chk, q, hsim⟩ := h copyHeadTM2 haltEnc (0 : Fin 2)
  -- Step A: the erased checker decides `haltPred` on every cost, at fuel
  -- `q.eval (c.1 + c.2)` on input `Nat.pair c.1 c.2`.
  have stepA : ∀ m : Nat, ∃ out : Nat,
      Nat.Partrec.Code.evaln (q.eval (m.unpair.1 + m.unpair.2)) chk.erase m
        = some out ∧
      (out = 0 ↔ haltPred m.unpair) := by
    intro m
    have hrun : tm2Run copyHeadTM2 (fun _ => false) 1
        (copyHeadTM2.initList (haltEnc m.unpair))
        = some (copyHeadTM2.haltList [haltSym m.unpair]) :=
      copyHeadTM2_run_one _
    obtain ⟨out, qq, heval, hiff⟩ :=
      hsim m.unpair _ 1 hrun rfl
    rw [copyHeadTM2_haltList_stk] at hiff
    have hiff' : out = 0 ↔ haltPred m.unpair := by
      refine hiff.trans ?_
      change ([haltSym m.unpair] = [(0 : Fin 2)]) ↔ haltPred m.unpair
      simp only [List.singleton_inj]
      exact haltSym_eq_zero_iff _
    have hmap := oevalnQ_false_fst_eq_evaln_erase
      (q.eval (m.unpair.1 + m.unpair.2)) chk (Nat.pair m.unpair.1 m.unpair.2)
    rw [heval] at hmap
    have hmap' : (some (out, qq)).map Prod.fst = some out := rfl
    rw [hmap', Nat.pair_unpair] at hmap
    exact ⟨out, hmap.symm, hiff'⟩
  -- Step B: `eval chk.erase` is total, deciding `haltPred` on unpair.
  have evalEq : ∀ m : Nat, ∃ out : Nat,
      Nat.Partrec.Code.eval chk.erase m = Part.some out ∧
      (out = 0 ↔ haltPred m.unpair) := by
    intro m
    obtain ⟨out, hevaln, hiff⟩ := stepA m
    refine ⟨out, ?_, hiff⟩
    rw [Part.eq_some_iff, Nat.Partrec.Code.evaln_complete]
    exact ⟨_, Option.mem_def.mpr hevaln⟩
  have hEvalPart : Partrec (fun m : Nat => Nat.Partrec.Code.eval chk.erase m) :=
    (Nat.Partrec.Code.eval_part.comp (Computable.const chk.erase) Computable.id).of_eq
      fun m => rfl
  have dom1 : ∀ m : Nat,
      ((Nat.Partrec.Code.eval chk.erase m).bind
        (fun out => if out = 0 then Part.some (0 : Nat) else Part.none)).Dom
        ↔ haltPred m.unpair := by
    intro m
    obtain ⟨out, hEval, hiff⟩ := evalEq m
    rw [hEval]
    constructor
    · intro hd
      by_cases ho : out = 0
      · exact hiff.mp ho
      · simp [Part.bind_some, ho] at hd
    · intro hp
      simp [Part.bind_some, hiff.mpr hp]
  have dom2 : ∀ m : Nat,
      ((Nat.Partrec.Code.eval chk.erase m).bind
        (fun out => if out = 0 then Part.none else Part.some (0 : Nat))).Dom
        ↔ ¬ haltPred m.unpair := by
    intro m
    obtain ⟨out, hEval, hiff⟩ := evalEq m
    rw [hEval]
    constructor
    · intro hd hp
      have ho : out = 0 := hiff.mpr hp
      simp [Part.bind_some, ho] at hd
    · intro hp
      have ho : out ≠ 0 := fun h0 => hp (hiff.mp h0)
      simp [Part.bind_some, ho]
  have re1 : REPred (fun m : Nat => haltPred m.unpair) :=
    REPred.of_eq (Partrec.dom_re (hEvalPart.bind partrec2_eq_zero_some)) dom1
  have re2 : REPred (fun m : Nat => ¬ haltPred m.unpair) :=
    REPred.of_eq (Partrec.dom_re (hEvalPart.bind partrec2_ne_zero_some)) dom2
  have hCompNat : ComputablePred (fun m : Nat => haltPred m.unpair) :=
    ComputablePred.computable_iff_re_compl_re'.mpr ⟨re1, re2⟩
  -- Step C: transfer to codes at fixed input 0 via `Nat.pair (encode c) 0`.
  obtain ⟨f, hfcomp, hfeq⟩ := ComputablePred.computable_iff.mp hCompNat
  have hencodeComp : Computable (Encodable.encode : Nat.Partrec.Code → Nat) :=
    Primrec.encode.to_comp
  have hpairComp : Computable
      (fun c : Nat.Partrec.Code => Nat.pair (Encodable.encode c) 0) :=
    (Primrec₂.natPair).to_comp.comp hencodeComp (Computable.const 0)
  have hCompCode : ComputablePred
      (fun c : Nat.Partrec.Code =>
        haltPred (Nat.pair (Encodable.encode c) 0).unpair) :=
    ComputablePred.computable_iff.mpr
      ⟨fun c => f (Nat.pair (Encodable.encode c) 0), hfcomp.comp hpairComp,
        funext fun c => congrFun hfeq _⟩
  have hcode : ComputablePred
      (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) := by
    apply hCompCode.of_eq
    intro c
    simp [haltPred, encode_eq_encodeCode, ofNatCode_encodeCode']
  exact ComputablePred.halting_problem 0 hcode

#print axioms oevalnQ_false_fst_eq_evaln_erase
#print axioms copyHeadTM2_run_one
#print axioms haltSym_eq_zero_iff
#print axioms computable_decide_snd_eq_zero
#print axioms partrec2_eq_zero_some
#print axioms partrec2_ne_zero_some
#print axioms ofNatCode_encodeCode'
#print axioms not_forall_tm2SimByOCode
end TM2ToOCodeShadow
