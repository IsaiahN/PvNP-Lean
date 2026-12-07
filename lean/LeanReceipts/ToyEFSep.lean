import LeanReceipts.ToyEF
import LeanReceipts.ToyEFSound

/-!
# ToyEFSep — the EF toy's separation instance (piece (c), all proved)

THE SEPARATION (the design doc's refuter-respected form): the EXTENSION RULE IS
LOAD-BEARING AT THE TOY SCALE. The target formula `Astar := eR (¬va ∧ va)` — the named
contradiction (the toy's own value-collapsing form, the landed satF_neg_neg odd/even
tower family's cousin):

- THE POSITIVE SIDE, a CONSTRUCTIVE OBJECT: `efsep_proof : ToyEFProof [Astar] []` — the
  toy-EF proof via the extension's defining equation (defAxL) + cut, size 5
  (`efsep_size := rfl`). ALSO: `Astar_valid` — the target is VALID under the defined
  reading (the toy's own truth-table check), and `efsep_pbounded` — piece (b)'s
  instance: the proof's size is within the toy's linear band (c = 1: 5 ≤ 13 + 1).
- THE NEGATIVE SIDE, an IMPOSSIBILITY: `no_frege_Astar : ¬ ∃ p, ToyFregeProof [Astar] []`
  — NO extension-free proof exists AT ALL (not below a size bound — none, ever). Route:
  the fragment's soundness (toyfrege_sound — THE MASS ARGUMENT: the fragment proves only
  sequents valid under EVERY valuation of the named forms) + the explicit invalidity
  valuation (`Astar_frege_invalid`: v := fun _ => true values `eR f` as true, making the
  sequent invalid).

THE MUST-FAIL DISCIPLINE (the design doc's refuter, documented): the positive side
remains a constructive proof object and the negative side an impossibility — neither
silently becomes the other. The instance does NOT discharge the premise: it is the toy's
own EF-vs-Frege gap, NOT an EF lower bound. The premise proper (EF not p-bounded at
scale — proofs must exceed every polynomial in the encoding) is the named open side:
over the toy's 2-atom substrate, toy-EF is truth-table-p-bounded (the honest limit), so
no non-trivial size-k growth separation exists at this scale — the family this instance
seeds (`towerM`: the negation-tower family, the landed satF_neg_neg law's odd/even
dichotomy) is the scale question's shape, named here, staged nowhere.

NO P=NP OR P!=NP CLAIM. The conditional stays conditional. Circle.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The toy's negation-tower family (the scale question's shape, named). -/
def towerM (m : Nat) : EForm :=
  match m with
  | 0 => EForm.eA 0
  | m + 1 => EForm.eN (towerM m)

/-- THE TARGET FORMULA: the named contradiction `eR (¬va ∧ va)`. -/
def Astar : EForm := EForm.eR (EForm.eC (EForm.eN (EForm.eA 0)) (EForm.eA 0))

/-- THE POSITIVE SIDE: the toy-EF proof object (a constructive datatype term, — the extension's defining equation
(defAxL) supplies `Astar ⊢ ¬va ∧ va`; the cut with the value-collapsing proof of
`¬va ∧ va ⊢ ∅` (lconj ∘ lneg ∘ ax) closes. -/
def efsep_proof : ToyEFProof [Astar] [] :=
  ToyEFProof.cut [Astar] [] (EForm.eC (EForm.eN (EForm.eA 0)) (EForm.eA 0))
    (ToyEFProof.defAxL [] [] (EForm.eC (EForm.eN (EForm.eA 0)) (EForm.eA 0)))
    (ToyEFProof.lconj [Astar] [] (EForm.eN (EForm.eA 0)) (EForm.eA 0)
      (ToyEFProof.lneg [EForm.eA 0, Astar] [] (EForm.eA 0)
        (ToyEFProof.ax [EForm.eA 0, Astar] [EForm.eA 0] (EForm.eA 0)
          (by simp) (by simp))))

/-- THE SIZE DATUM: the separation proof's node count. -/
theorem efsep_size : efPSize efsep_proof = 5 := rfl

/-- THE VALIDITY DATUM: the target is valid under the defined reading (the toy's own
truth-table check: `eR f` evaluates to `f`, which is constantly false). -/
theorem Astar_valid : SeqValid evalE [Astar] [] := by
  intro v x y
  refine Or.inl ⟨Astar, List.mem_cons_self, ?_⟩
  simp [evalE, Astar]

/-- PIECE (b)'S INSTANCE: the separation proof is p-bounded at the toy scale
(the toy's linear band: size 5 ≤ 1 * 13 + 1, the encoding of `[Astar]`). -/
theorem efsep_pbounded : pBoundedToy [Astar] [] := by
  refine ⟨1, efsep_proof, ?_⟩
  have henc : efEncL [Astar] + efEncL ([] : List EForm) = 13 := by
    simp [efEncL, efEnc, Astar]
  have h5 : efPSize efsep_proof = 5 := rfl
  omega

/-- THE INVALIDITY WITNESS (the refuter's discharge): under the extension-free reading
with every named form valued true, the target sequent is invalid. -/
theorem Astar_frege_invalid : ¬ SeqValid evalFreeE [Astar] [] := by
  intro h
  rcases h (fun _ => true) true false with ⟨a, ha, hfa⟩ | ⟨d, hd, hfd⟩
  · rcases List.mem_cons.mp ha with heq | hm
    · rw [heq] at hfa
      simp [evalFreeE, Astar] at hfa
    · cases hm
  · cases hd

/-- THE SEPARATION'S NEGATIVE SIDE: the extension-free fragment proves NO proof of the
target at all (the fragment's soundness + the invalidity witness — the mass argument). -/
theorem no_frege_Astar : ¬ Nonempty (ToyFregeProof [Astar] []) := by
  rintro ⟨p⟩
  exact Astar_frege_invalid (toyfrege_sound p)

/-- THE SEPARATION INSTANCE (both sides banked as Props; the stronger constructive
form of the positive side is the standing def `efsep_proof` above): the extension rule
is load-bearing at the toy scale. -/
theorem efsep_main : Nonempty (ToyEFProof [Astar] []) ∧
    ¬ Nonempty (ToyFregeProof [Astar] []) :=
  ⟨Nonempty.intro efsep_proof, no_frege_Astar⟩
