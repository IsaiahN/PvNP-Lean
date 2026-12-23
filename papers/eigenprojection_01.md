# Eigenprojection 01: spectral residuals of random 3-SAT solution indicators under Hamming kernel — NO low-rank evidence (Euclidean residual ≥0.86 at r≤299 for n=12; λ-weighted task formula ≥0.29 at r=100)

Scope: empirical measurement only (python, no Lean, no slot).
Scripts+data in `C:\Users\Admin\AppData\Local\Temp\opencode\eigenprojection\`
(run_eigen.py, results.json; uncommitted scratch). No P=NP/P!=NP
claim — measurement only, per brief.

## METHOD (exact spectrum, no eigsh needed)

Hamming kernel `K(x,y)=exp(-d_H(x,y)/2)` is a tensor product
over coordinates: eigenvalues for Walsh subset S are
`λ_S=(1-a)^{|S|}(1+a)^{n-|S|}`, `a=e^{-1/2}`, eigenvectors
Walsh functions. Spectra below are exact via FWHT of the
solution indicator φ (all 2^n inputs enumerated; instances
rejection-sampled satisfiable: n=12,m=50 ×50; n=14,m=70 ×10;
n=16,m=90 ×10; seed 20261223). Residuals reported at shell
boundaries |S|≤k (basis-independent within degenerate
eigenspaces); r=100/1000 fall inside shells (noted).

SPEC ERRORS FLAGGED: (i) Task step-6 formula
`Σ_{i>r}λ_i|<φ,v_i>|²` is neither Euclidean residual
(Parseval: `Σ_{i>r}|<φ,v_i>|²`) nor RKHS residual
(`Σ|·|²/λ_i`); both the task quantity (normalized) and the
Euclidean residual are reported below. (ii) Step 5 computes
top-100 but step 10 references r=1000 — inconsistent;
shell residuals reported instead. (iii) Within-shell
eigenvector choice at r=100/1000 is non-unique (degenerate
eigenspaces): shell-boundary values are the well-defined
quantities; r=1000 Euclidean residual lies in
[0.4828, 0.6953] for n=12 (full-shell bounds).

## RESULTS (means over instances)

Euclidean residual fraction (1 - captured energy):
- n=12 (50 inst): k=1 (r≤13): 0.9891; k=2 (r≤79): 0.9525;
  k=3 (r≤299): 0.8594; k=4 (r≤794): 0.6953; k=5 (r≤1586): 0.4828.
- n=14 (10 inst): k=2: 0.9891; k=3: 0.9590; k=4: 0.8840.
- n=16 (10 inst): k=2: 0.9968; k=3: 0.9848; k=4: 0.9488.

Task λ-weighted residual (normalized by Σλ_i|<φ,v_i>|²):
- n=12: k=1: 0.5866; k=2: 0.3119; k=3: 0.1260; k=4: 0.0390.
- n=14: k=3: 0.2491; k=4: 0.1017. n=16: k=2: 0.6011; k=3: 0.3538.

Flags per brief:
- Residual <0.1 by r=100 (n=12)? NO by either metric
  (Euclidean ≈0.94 interpolated inside shell 3; λ-weighted
  ≈0.29). Not low-rank evidence.
- Residual >0.5 at r=1000? Euclidean: shell bounds
  [0.4828, 0.6953] straddle 0.5 (within-shell ambiguity);
  λ-weighted: <0.039, no. Mixed/degenerate — recorded,
  not flagged as clean high-rank evidence either.
Interpretation (measurement only): random 3-SAT solution
indicators at these densities spread Fourier mass over
high degrees; top-100 Hamming-kernel eigenspace captures
≤5% Euclidean energy. No spectral shortcut signal.

## DOPPLER

N_before=50, N_after=50 (instances measured: 50+10+10=70;
N counts instances per brief template), error_named=yes
(task formula error + r=100 vs 1000 spec inconsistency +
within-shell degeneracy ambiguity), rate=0 (no complexity
conclusion drawn), chirp=none, ETA=24h (used: single
10.7s run), triangulation=none (single exact method:
FWHT; kernel spectrum analytic tensor product).

## Receipts

- Python/numpy only (sklearn-free; FWHT exact signs in
  float64 — Walsh coefficients of 0/1 vectors are dyadic
  rationals, float errors <1e-12 relative at these sizes;
  residuals quoted to 4 decimals).
- No Lean, no slot use. Sister dial_44/42 build in flight
  untouched (OMP threads capped at 2).
- This record committed alone (explicit pathspec).
- No P=NP/P!=NP claim.
