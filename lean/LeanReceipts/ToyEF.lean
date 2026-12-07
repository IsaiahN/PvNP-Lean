import LeanReceipts.Statement

/-!
# ToyEF — the premise builder's EF piece: the toy-EF system's definitions (piece a)

THE DESIGN (watson_ef_toy.md): the four-piece EF toy artifact, the E-hardness cadence
(NAME → NAME + TOY ARTIFACT). This file is piece (a): the proof-system definition —
sequent-style proofs over the toy's own language chain, with THE EXTENSION RULE as the
single added ingredient, proof objects as an INDUCTIVE DATATYPE (Type-valued, so the
size measures are definable).

THE LANGUAGE: `EForm` — the landed Form chain generalized with the extension's named
subformula `eR f` (the single added ingredient's carrier: a named subformula usable as
an atom, with its defining equation available as an initial sequent — EF's defining
ingredient, toy-honestly).

THE TWO SEMANTICS (the separation's two sides):
- `evalE` — the DEFINED reading: `eR f` evaluates to `evalE f` (total, structural,
  no fuel — the toy's own landed evalF pattern generalized);
- `evalFreeE` — the EXTENSION-FREE reading: `eR f` is an uninterpreted atom valued by
  the valuation `v`. The two readings agree everywhere except at the named forms —
  which is exactly where the separation instance will live.

THE PROOF OBJECTS: `ToyEFProof` (13 rules: ax, lfls, lneg/rneg, lconj/rconj,
ldisj/rdisj, wkl/wkr, cut, defAxL/defAxR — the defAx pair IS the extension ingredient:
the defining equations `eR f ⊢ f` and `f ⊢ eR f` as initial sequents) and
`ToyFregeProof` (11 rules — the mechanical clone minus the two defAx constructors: the
EXTENSION-FREE FRAGMENT).

THE SIZE MEASURES: `efPSize`/`frPSize` (structural node counts); `efEnc`/`efEncL`
(the toy's own prefix-free encoding costs, the parseLenF bit-cost pattern);
`pBoundedToy` (piece (b)) — proof length bounded linearly in the encoding (the toy's
own dnf_size_band shape).

THE HONEST LIMIT (the design doc's, restated): the toy's extensions do NOT compress —
`eR f` carries its definition inline in the encoding; real EF's power (a small atom
standing for a huge definition, definitions proof-side) is the named-not-landed gap.
Over the toy's 2-atom substrate, toy-EF is truth-table-p-bounded — the size-growth
content of "EF not p-bounded" stays the premise proper's open side (PremiseTerms'
parameterized `PremiseEF`: the proof relation and size measure are its named-uncrossed
parameters). No P=NP or P!=NP claim; the premise is not discharged by this definition.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The language -/

/-- The EF toy's formula language: the landed Form chain generalized with the
extension's named subformula. -/
inductive EForm where
  | eF
  | eA (i : Nat)
  | eN (f : EForm)
  | eC (f g : EForm)
  | eO (f g : EForm)
  | eR (f : EForm)
  deriving DecidableEq

/-- THE DEFINED READING: `eR f` means `f`. -/
def evalE (v : EForm → Bool) (x y : Bool) : EForm → Bool
  | .eF => false
  | .eA i => if i = 0 then x else if i = 1 then y else false
  | .eN f => ! evalE v x y f
  | .eC f g => evalE v x y f && evalE v x y g
  | .eO f g => evalE v x y f || evalE v x y g
  | .eR f => evalE v x y f

/-- THE EXTENSION-FREE READING: `eR f` is an uninterpreted atom (valued by `v`). -/
def evalFreeE (v : EForm → Bool) (x y : Bool) : EForm → Bool
  | .eF => false
  | .eA i => if i = 0 then x else if i = 1 then y else false
  | .eN f => ! evalFreeE v x y f
  | .eC f g => evalFreeE v x y f && evalFreeE v x y g
  | .eO f g => evalFreeE v x y f || evalFreeE v x y g
  | .eR f => v (.eR f)

/-- Sequent validity under a semantics: for every valuation and every assignment, some
antecedent formula is false or some succedent formula is true. -/
def SeqValid (sem : (EForm → Bool) → Bool → Bool → EForm → Bool)
    (Γ Δ : List EForm) : Prop :=
  ∀ (v : EForm → Bool) (x y : Bool),
    (∃ a ∈ Γ, sem v x y a = false) ∨ (∃ d ∈ Δ, sem v x y d = true)

/-! ### The proof objects (piece (a): the inductive datatype) -/

/-- THE TOY-EF SYSTEM: sequent proofs over `EForm`, with the extension's defining
equations (`defAxL`/`defAxR`) as the single added ingredient over the extension-free
fragment. -/
inductive ToyEFProof : List EForm → List EForm → Type where
  | ax (Γ Δ : List EForm) (f : EForm) (h1 : f ∈ Γ) (h2 : f ∈ Δ) : ToyEFProof Γ Δ
  | lfls (Γ Δ : List EForm) : ToyEFProof (EForm.eF :: Γ) Δ
  | lneg (Γ Δ : List EForm) (f : EForm) (p : ToyEFProof Γ (f :: Δ)) :
      ToyEFProof (EForm.eN f :: Γ) Δ
  | rneg (Γ Δ : List EForm) (f : EForm) (p : ToyEFProof (f :: Γ) Δ) :
      ToyEFProof Γ (EForm.eN f :: Δ)
  | lconj (Γ Δ : List EForm) (f g : EForm) (p : ToyEFProof (f :: g :: Γ) Δ) :
      ToyEFProof (EForm.eC f g :: Γ) Δ
  | rconj (Γ Δ : List EForm) (f g : EForm) (p1 : ToyEFProof Γ (f :: Δ))
      (p2 : ToyEFProof Γ (g :: Δ)) : ToyEFProof Γ (EForm.eC f g :: Δ)
  | ldisj (Γ Δ : List EForm) (f g : EForm) (p1 : ToyEFProof (f :: Γ) Δ)
      (p2 : ToyEFProof (g :: Γ) Δ) : ToyEFProof (EForm.eO f g :: Γ) Δ
  | rdisj (Γ Δ : List EForm) (f g : EForm) (p : ToyEFProof Γ (f :: g :: Δ)) :
      ToyEFProof Γ (EForm.eO f g :: Δ)
  | wkl (Γ Δ : List EForm) (f : EForm) (p : ToyEFProof Γ Δ) : ToyEFProof (f :: Γ) Δ
  | wkr (Γ Δ : List EForm) (f : EForm) (p : ToyEFProof Γ Δ) : ToyEFProof Γ (f :: Δ)
  | cut (Γ Δ : List EForm) (f : EForm) (p1 : ToyEFProof Γ (f :: Δ))
      (p2 : ToyEFProof (f :: Γ) Δ) : ToyEFProof Γ Δ
  | defAxL (Γ Δ : List EForm) (f : EForm) : ToyEFProof (EForm.eR f :: Γ) (f :: Δ)
  | defAxR (Γ Δ : List EForm) (f : EForm) : ToyEFProof (f :: Γ) (EForm.eR f :: Δ)

/-- THE EXTENSION-FREE FRAGMENT: the same system minus the two defAx constructors. -/
inductive ToyFregeProof : List EForm → List EForm → Type where
  | ax (Γ Δ : List EForm) (f : EForm) (h1 : f ∈ Γ) (h2 : f ∈ Δ) : ToyFregeProof Γ Δ
  | lfls (Γ Δ : List EForm) : ToyFregeProof (EForm.eF :: Γ) Δ
  | lneg (Γ Δ : List EForm) (f : EForm) (p : ToyFregeProof Γ (f :: Δ)) :
      ToyFregeProof (EForm.eN f :: Γ) Δ
  | rneg (Γ Δ : List EForm) (f : EForm) (p : ToyFregeProof (f :: Γ) Δ) :
      ToyFregeProof Γ (EForm.eN f :: Δ)
  | lconj (Γ Δ : List EForm) (f g : EForm) (p : ToyFregeProof (f :: g :: Γ) Δ) :
      ToyFregeProof (EForm.eC f g :: Γ) Δ
  | rconj (Γ Δ : List EForm) (f g : EForm) (p1 : ToyFregeProof Γ (f :: Δ))
      (p2 : ToyFregeProof Γ (g :: Δ)) : ToyFregeProof Γ (EForm.eC f g :: Δ)
  | ldisj (Γ Δ : List EForm) (f g : EForm) (p1 : ToyFregeProof (f :: Γ) Δ)
      (p2 : ToyFregeProof (g :: Γ) Δ) : ToyFregeProof (EForm.eO f g :: Γ) Δ
  | rdisj (Γ Δ : List EForm) (f g : EForm) (p : ToyFregeProof Γ (f :: g :: Δ)) :
      ToyFregeProof Γ (EForm.eO f g :: Δ)
  | wkl (Γ Δ : List EForm) (f : EForm) (p : ToyFregeProof Γ Δ) : ToyFregeProof (f :: Γ) Δ
  | wkr (Γ Δ : List EForm) (f : EForm) (p : ToyFregeProof Γ Δ) : ToyFregeProof Γ (f :: Δ)
  | cut (Γ Δ : List EForm) (f : EForm) (p1 : ToyFregeProof Γ (f :: Δ))
      (p2 : ToyFregeProof (f :: Γ) Δ) : ToyFregeProof Γ Δ

/-! ### The size measures and the encoding -/

/-- The toy-EF proof's node count. -/
def efPSize : {Γ Δ : List EForm} → ToyEFProof Γ Δ → Nat
  | _, _, ToyEFProof.ax _ _ _ _ _ => 1
  | _, _, ToyEFProof.lfls _ _ => 1
  | _, _, ToyEFProof.lneg _ _ _ p => 1 + efPSize p
  | _, _, ToyEFProof.rneg _ _ _ p => 1 + efPSize p
  | _, _, ToyEFProof.lconj _ _ _ _ p => 1 + efPSize p
  | _, _, ToyEFProof.rconj _ _ _ _ p1 p2 => 1 + efPSize p1 + efPSize p2
  | _, _, ToyEFProof.ldisj _ _ _ _ p1 p2 => 1 + efPSize p1 + efPSize p2
  | _, _, ToyEFProof.rdisj _ _ _ _ p => 1 + efPSize p
  | _, _, ToyEFProof.wkl _ _ _ p => 1 + efPSize p
  | _, _, ToyEFProof.wkr _ _ _ p => 1 + efPSize p
  | _, _, ToyEFProof.cut _ _ _ p1 p2 => 1 + efPSize p1 + efPSize p2
  | _, _, ToyEFProof.defAxL _ _ _ => 1
  | _, _, ToyEFProof.defAxR _ _ _ => 1

/-- The fragment proof's node count. -/
def frPSize : {Γ Δ : List EForm} → ToyFregeProof Γ Δ → Nat
  | _, _, ToyFregeProof.ax _ _ _ _ _ => 1
  | _, _, ToyFregeProof.lfls _ _ => 1
  | _, _, ToyFregeProof.lneg _ _ _ p => 1 + frPSize p
  | _, _, ToyFregeProof.rneg _ _ _ p => 1 + frPSize p
  | _, _, ToyFregeProof.lconj _ _ _ _ p => 1 + frPSize p
  | _, _, ToyFregeProof.rconj _ _ _ _ p1 p2 => 1 + frPSize p1 + frPSize p2
  | _, _, ToyFregeProof.ldisj _ _ _ _ p1 p2 => 1 + frPSize p1 + frPSize p2
  | _, _, ToyFregeProof.rdisj _ _ _ _ p => 1 + frPSize p
  | _, _, ToyFregeProof.wkl _ _ _ p => 1 + frPSize p
  | _, _, ToyFregeProof.wkr _ _ _ p => 1 + frPSize p
  | _, _, ToyFregeProof.cut _ _ _ p1 p2 => 1 + frPSize p1 + frPSize p2

/-- The toy's own prefix-free encoding cost of an EForm (the parseLenF bit-cost
pattern). The extension's definition is part of the encoding — the honest-limit note
(the toy's extensions do not compress). -/
def efEnc : EForm → Nat
  | .eF => 2
  | .eA _ => 3
  | .eN f => 2 + efEnc f
  | .eC f g => 3 + efEnc f + efEnc g
  | .eO f g => 3 + efEnc f + efEnc g
  | .eR f => 2 + efEnc f

/-- The encoding cost of a sequent (the sum over its formulas). -/
def efEncL (l : List EForm) : Nat := (l.map efEnc).sum

/-- PIECE (b): p-boundedness at the toy scale — proof length polynomial (the toy's own
linear-band form, the dnf_size_band shape) in the encoding. -/
def pBoundedToy (Γ Δ : List EForm) : Prop :=
  ∃ (c : Nat) (p : ToyEFProof Γ Δ), efPSize p ≤ c * (efEncL Γ + efEncL Δ) + c

/-! ### The substrate glue (the toy's own language chain) -/

/-- The translation from the landed Form into EForm. -/
def formToE : Form → EForm
  | .fls => .eF
  | .va => .eA 0
  | .vb => .eA 1
  | .neg f => .eN (formToE f)
  | .conj f g => .eC (formToE f) (formToE g)
  | .disj f g => .eO (formToE f) (formToE g)

/-- THE SUBSTRATE GLUE: the toy-EF semantics agrees with the landed evalF on the
translated Form fragment (the "toy's own substrate" tie, made formal). -/
theorem evalE_evalF (f : Form) (x y : Bool) :
    evalE (fun _ => false) x y (formToE f) = evalF f x y := by
  induction f with
  | fls => rfl
  | va => rfl
  | vb => rfl
  | neg f ih => simp [formToE, evalE, evalF, ih]
  | conj f g ih1 ih2 => simp [formToE, evalE, evalF, ih1, ih2]
  | disj f g ih1 ih2 => simp [formToE, evalE, evalF, ih1, ih2]
