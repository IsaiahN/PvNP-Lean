# GCT n=5 one-shot: orbit dimension of Σxᵢ⁴ in Sym⁴(ℂ⁵) computed exactly (GL 25 / SL 24); task's mult comparison is a category error — scoped negative for this formulation

Scope: isolated python computation (no Lean, no slot).
Scripts/results in `C:\Users\Admin\AppData\Local\Temp\opencode\gct_n5\`
(uncommitted scratch); this record is the committed artifact.
No P=NP/P!=NP claim. Sister dial_46 build in flight untouched.

## CORRECTIONS TO THE TASK FORMULATION (recorded first)

1. The symmetric 4-tensor `T = Σ_{i,j,k,l} x_i x_j x_k x_l` as
   written is not the perm5/det5 tensor of the BIP/GCT
   framework: those are 3-tensors in `(ℂ⁵)^{⊗3}` from 5×5
   matrices (dial_31–44). The nearest well-defined object
   computed here is `T = Σ_i x_i⁴ ∈ Sym⁴(ℂ⁵)` (identity
   symmetric/Waring tensor).
2. `mult_perm(T) = dim Sym⁴(ℂ⁵) = 70` is the ambient space
   dimension, not a border multiplicity
   `mult_{perm5}(λ)` in the dial_39 sense (isotypic
   multiplicity in a coordinate-ring degree piece).
3. `mult_det(T) = dim orbit closure` is an orbit
   dimension, not a border multiplicity. Comparing
   24/25 < 70 therefore decides nothing about GCT
   obstructions, and the step-4 implication
   `MultDet < MultPerm at n=5 ⇒ NEXP ⊄ TC⁰` is not
   available: no such lemma connects orbit dimensions to
   complexity-class separations. (BIP: occurrence
   obstructions impossible at scale, dial_31 Thm 1.4;
   multiplicity gaps are the remaining GCT route —
   computed directly in dial_40–44: gap at n=3,4 degree 3,
   closed n≥5, values 0/1, no (5,6) pair anywhere.)

## COMPUTATION (exact rational, python Fraction)

- dim Sym⁴(ℂ⁵) = C(8,4) = 70 ✓ (monomial basis enumerated).
- GL(5) orbit tangent dimension at T=Σxᵢ⁴: rank of the
  25 generator columns (E_{pq} action on monomials,
  exact Fraction Gaussian elimination) = **25**:
  orbit is open in its cone, stabilizer finite
  (Lie algebra dim 0 — scalars move T along its ray).
- SL(5) orbit tangent dimension = **24** (traceless
  generators; dim SL(5)=24, finite stabilizer).

So dim(orbit closure) = 25 (GL) / 24 (SL) < 70 = ambient
dimension — true and expected (the orbit is a proper
25-dim subvariety of the 70-dim space), carrying no
multiplicity-gap information.

## VERDICT

Scoped negative for the task as formulated: the specified
computation is done exactly, but its inputs are not the
GCT perm/det multiplicities, and the claimed implication
to `NEXP ⊄ TC⁰` does not follow. The actual GCT
multiplicity question at n=5 (border multiplicities of
perm₅ vs det₅ orbit closures) was answered in dial_40–44
by direct projection computations: no gap at n=5
(degree 3 tested, kernel spots + python scan), gap only
at n=3,4. No new lower bound; pivot stands as recorded
there (restricted-class frontier / scoped negative).

## DOPPLER

N_before=1, N_after=1, error_named=yes (three category
errors in task formulation, §Corrections — not "none"),
rate=0, chirp=none, ETA=48h (used: single exact
computation, minutes), triangulation=none (single-method
exact rational rank; cross-check: dim counts C(8,4)=70
and dim SL(5)=24 agree with orbit ranks).

## Receipts

- Python exact Fraction Gaussian elimination (70-dim
  ambient, 25 generators); script+results.json in temp
  gct_n5/ (uncommitted). No Lean, no slot use.
- This record committed alone (explicit pathspec).
- No P=NP/P!=NP claim.
