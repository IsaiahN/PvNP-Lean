# Loop settlement_dial_36: Young flattenings at n=3 — (2,1) contraction ranks equal 8=8 (kernel minor certs), linear leg Sym²/∧² separation by leg symmetry only (transfer NOT instantiated)

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_35 `9f77ef96` (sister tips since; ours only committed).

DECIDES: (1) Young flattening matrices for λ=(2,1) (and
tractable λ=(3),(1,1,1) at k=3, λ=(2),(1,1) at k=2) for
perm₃/det₃, exact ranks; (2) border-rank/multiplicity
consequences. HOURS: exact-fraction computations in scratch
python (uncommitted cross-check); kernel `decide`
certificates (§42). PRIOR: dial_35 (catalecticant ranks 9=9,
transfer field named), dial_34 (degree-1 equality).

Opened-source basis (fetched this room): Haas–Ikenmeyer,
Young Flattenings in the Schur module basis, arXiv:2104.02363
(06 Apr 2021), §1: Young flattening = Pieri map
`F_{λ,μ}: S^d V → End(S^λ V, S^μ V)` from the unique equivariant
map `S^d V ⊗ S^λ V → S^μ V` (λ⊆μ, column lengths differ ≤1);
border bound `⌈rank(F(p))/rank(F(x^d))⌉` (their eq. 1.1);
semistandard = strictly increase columns, weakly increase rows.

## 1. (2,1) CONTRACTION FLATTENING: ranks 8=8 (both full)

Dims verified: SSYT shape (2,1) over {0,1,2} count 8
(`ssyt21_length` DISCHARGED, filter over 27 triples);
hook-content dim S_(2,1)(ℂ³) = (3·4·2)/(3·1·1) = 8
(`hookContent21` DISCHARGED); symmetrizer-image basis dim 8
(python). Construction (candidate-internal, stated exactly):
basis B of im(Young symmetrizer (1+(12))(1−(13))) ⊂ (ℂ³)^{⊗3}
(8 vectors, python RREF over ℚ²⁷), dual bases w.r.t. standard
dot product; matrix M_{γ,(α,β)} = Σ_{i,j,k} ω_α(i)β_β(j)γ̂_γ(k)
∏_{t=1..3} T_{i_t j_t k_t} (8×64 over ℚ), T = perm₃/det₃
tensor. HONEST FLAW RECORDED: this contraction map is
degree-3 homogeneous in T (built from T^{⊗3}), NOT linear in
T like the Pieri flattening; so no linear border-rank bound
(rank/borderRank ≥ rank/max-rank-on-rank-1) is claimed from
it — ranks are boundary data only.
Ranks (exact fractions, python): det₃ rank 8, perm₃ rank 8.
Kernel certificates (§42, DISCHARGED by `decide`): pivot
columns [3,5,6,7,14,15,23,31] (same both), integer-scaled
8×8 submatrices `sub21Z_det/perm` with adjugates:
`cert21_det: sub·adj = 24 I`, `cert21_perm: sub·adj = −24 I`
(scaled det ±24; unscaled ±1/459165024) ⇒ minor nonzero ⇒
rank ≥8; 8 rows ⇒ rank =8 both. Equal — no gap.
Also computed (python only, recorded): λ=(3) k=3: 10×100
rank 10=10; λ=(1,1,1): 1×1 rank 0=0.

## 2. LINEAR LEG FLATTENINGS λ⊢2: separation by leg symmetry only

Linear-in-T maps (candidate-internal): contract dual basis of
Sym²(V*) (resp. ∧²(V*)) with legs 1,2 of T → vector c ∈ V;
output proj(c⊗v) ∈ Sym²V (resp. ∧²V), v∈V input. Matrices
6×18 (Sym²) / 3×9 (∧²), entries doubled integers (§42
formula defs `legSymMatrix/legWedgeMatrix` from §41 tensor
entries). Exact ranks: Sym²: det₃ rank 0 (`legSymDet_zero`
DISCHARGED — det antisymmetric in legs 1,2), perm₃ rank 6
(`certLeg_sym2_perm`: pivot submatrix cols [3,4,5,6,7,12],
adj cert =512I DISCHARGED); ∧²: perm₃ rank 0
(`legWedgePerm_zero` DISCHARGED), det₃ rank 3
(`certLeg_wedge2_det`: cols [0,1,3], cert =8I DISCHARGED).
Border-rank consequence: trivial only (rank-1 denominator
≤3 Sym² / ≤2 ∧² ⇒ borderRank ≥2 both sides — weaker than
known flattening bounds; no separation).
TRANSFER DISPOSITION: Sym² premise pattern
(rankDet 0 < rankPerm 6) holds here, but
`MissingLemma_FlatteningTransferHyp.transfer` (§41) is NOT
instantiated: the separation is leg-permutation symmetry of
the defining tensors (det alternating, perm symmetric by
construction), not Young-flattening evidence for a border
multiplicity gap; instantiating would falsely upgrade
`gap_exists`. Degree-1 multiplicities equal (dial_34);
degree ≥2 values still missing; Hexagon six-against-five
stays UNVERIFIED (dial_32 provenance). No new named fields
this loop (reuse §41 transfer + §40 border data verbatim).

## DOPPLER

Cluster: Young-flattening terms. N_before 2 ((2,1) ranks?;
leg levels?); N_after 2 (8=8 kernel certs; leg-symmetry
separation recorded as non-evidence); zoom +1 (isotypic
level); error_named yes (degree-3 homogeneity flaw in
contraction map recorded; transfer refusal reasoned).
ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §42 append. Attempts disclosed: (1) `decide` failed
  to reduce `List.transpose` in matMulZ (EXIT=1) — replaced with
  explicit getD transpose, cert21s passed; (2) leg certs false:
  python submatrix scaling L=1 vs Lean doubled entries (det 8
  vs 512) — recomputed adjugates on doubled submatrices;
  (3) eye-matrix patch replaced only first diagonal entry
  ([512,8,8,...]) — fixed full literals; final build EXIT=0.
- Axioms: all `#print axioms` (185 incl. eight new §42 prints)
  subsets of trio or none (`hookContent21` none); `sorryAx`
  none; source grep `sorry|admit` no hits (pre-commit check).
- HEAD at start `9f77ef96` (dial_35); finish tip sister mint
  commits (`a27a64de`); our files only in this commit.
- Numerics: symmetrizer basis dims (8,10,1,6,3) and all ranks
  by exact-fraction python (scratch, uncommitted); kernel
  `decide` certificates are the banked proofs for (2,1)
  minors and leg matrices. λ=(3),(1,1,1) contraction ranks
  python-only (recorded, no kernel cert claimed).
