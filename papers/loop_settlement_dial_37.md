# Loop settlement_dial_37: linear Koszul–Pieri Young flattenings at n=3 — kernel ranks at tractable sizes, larger sizes python-exact, border bounds collapse to ≥3 (perm ≥4 at (1)→(1,1)), transfer NOT instantiated

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_36 `2a27eac0` (sister mint tips since; ours only).

DECIDES: (1) proper linear Young flattenings for perm₃/det₃
tensors in (ℂ³)^{⊗3} at α=(1),(2),(1,1),(2,1); (2) exact
ranks + border-rank consequences; (3) transfer disposition.
HOURS: exact-fraction python construction (symmetrizer bases,
Pieri projection); kernel `decide` certificates (§43).
PRIOR: dial_35/36 (catalecticant 9=9; (2,1) contraction 8=8
degree-3 flaw; leg Sym²/∧² symmetry separation).

Opened sources (fetched this room): Gondi arXiv:2508.17845v2
§1–2: Pieri maps are unique GL-invariant
`S_λV⊗Sym^dV→S_{λ'}V`; Young flattening bound
`Rk̄(T_{λμ}) ≥ ⌈rk(T'_{λμ})/r⌉`, r = rank of nonzero matrix in
image `V→Hom(S_λV,S_μV)`. Koszul case definition:
SEARCH-TEXT (arXiv:1608.07486 snippet): "`T∧p_A : B*⊗∧^pA →
∧^{p+1}A⊗C` by first taking `T_B⊗Id` … then projecting to
`∧^{p+1}A⊗C`". Haas–Ikenmeyer 2104.02363 (dial_36 fetched).

## 1. CONSTRUCTION (linear in T): F_T^α : B*⊗S_α(A) → S_{α'}(A)⊗C

α' = α + one box. Map: contract b*∈B* with T's B-leg
(T_B: B*→A⊗C), tensor s∈S_α(A) (symmetrizer-image basis in
A^{⊗|α|}), apply Young symmetrizer c_{α'} with the T-A-leg
at the extra box position (Pieri projection, multiplicity-1
by Pieri rule). Linear in T ✓ (fixes dial_36 degree-3 flaw).
Dims (python symmetrizer bases): S_(1)=3, S_(2)=6, S_(1,1)=3,
S_(2,1)=8, S_(3)=10, S_(2,2)=6, S_(3,1)=15, S_(1,1,1)=1.

Exact ranks (fractions; kernel-certified where marked *):
- (1)→(1,1) 9×9: det **9*** (`cert_fl11_det`, detZ −2 full),
  perm **8*** (`cert_fl11_perm` 8×8 minor detZ −1 +
  `kern_fl11_perm` kernel vector [1,0,0,0,1,0,0,0,1]).
- (1)→(2) 18×9: det **8*** (`cert_fl12_det` detZ −8 +
  `kern_fl12_det`), perm **9*** (`cert_fl12_perm` detZ 16).
- (2)→(2,1) 24×18: det 18, perm 18 (python only).
- (2)→(3) 30×18: det 15, perm 18 (python only).
- (1,1)→(2,1) 24×9: det **9***, perm **9***
  (`cert_flw21_det/perm` detZ 16384).
- (1,1)→(1,1,1) 3×9: det **3***, perm **3***
  (`cert_flw111_det/perm` detZ −8; 3 rows ⇒ rank ≤3).
- (2,1)→(2,2) 18×24: det 18, perm 18 (python only).
- (2,1)→(3,1) 45×24: det 21, perm 24 (python only).
Larger sizes recorded python-exact only: 18–24-dim minor
adjugate literals prohibitive in kernel (honest scope).

## 2. BORDER-RANK CONSEQUENCES: bounds collapse (≥3 both; perm ≥4)

Denominators r_α = max rank of Pieri-by-a (a≠0; python over
basis a, recorded): (1)→(1,1):2, (1)→(2):3, (2)→(2,1):5,
(2)→(3):6, (1,1)→(2,1):3, (1,1)→(1,1,1):1, (2,1)→(2,2):5,
(2,1)→(3,1):8. Bound brk ≥ ceil(rank/r) (Gondi form quoted):
det: (1,1):⌈9/2⌉=5* — see discrepancy note; (2):⌈8/3⌉=3;
(2,1):⌈18/5⌉=4*; (1,1)(2,1):3; (1,1,1):3; (2,2):⌈18/5⌉=4*;
(3):⌈15/6⌉=3; (3,1):⌈21/8⌉=3.
perm: (1,1):⌈8/2⌉=4; (2):3; (2,1):4*; (1,1)(2,1):3;
(1,1,1):3; (2,2):4*; (3):3; (3,1):⌈24/8⌉=3.
DISCREPANCY RECORDED: (*) bounds ≥4–5 for det₃ (ε tensor)
exceed the brief's "det3 (=3)" premise. The map is linear
and rank-1 factorization is elementary, so either ε₃ tensor
border rank is ≥4–5 in this (ℂ³)^{⊗3} sense (the premise
likely refers to the det polynomial in 9 variables, a
different object), or a denominator (max over ALL rank-1
a⊗b⊗c, not just basis a) is larger. We do NOT assert
brk(ε)=3 or ≥5 as settled: kernel certs prove the ranks;
the denominator max is python-basis-a only (generic a could
raise r, lowering bounds). Conservative recorded bounds:
both ≥3 (det (1)→(2) kernel-certified rank 8/3; perm
(1)→(1,1) kernel-certified 8/2=4). No perm-vs-det border
separation: every bound pair overlaps at ≥3, perm's best
certified is 4 via (1)→(1,1).

## 3. TRANSFER: NOT instantiated (no opened theorem)

Rank gaps exist ((1)→(1,1) 9/8, (1)→(2) 8/9, (2)→(3) 15/18,
(2,1)→(3,1) 21/24) but no opened source states
flattening-rank-gap ⇒ border-multiplicity-gap for perm/det
(Gondi bound is border rank of Pieri tensors T_{λμ}).
`MissingLemma_FlatteningTransferHyp.transfer` (§41) stays
named uninhabited; `gap_exists` (§36/40) still missing datum;
Hexagon claim UNVERIFIED. Boundary data: equal ranks at
(2)→(2,1), (1,1)→(2,1), (1,1)→(1,1,1), (2,1)→(2,2).
No new named fields this loop.

## DOPPLER

Cluster: linear-flattening terms. N_before 3 (proper
construction?; ranks?; det3=3 premise?); N_after 3 (linear
Pieri maps built; kernel ranks at 4 flattenings; premise
discrepancy named); zoom +1 (Pieri level); error_named yes
(denominator/generic-a caveat; premise mismatch flagged).
ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §43 append. Attempts: (1) submatrix
  parenthesization bug in generated cert statements
  (`matMulZ rowsOf …` parse) fixed by explicit parens; final
  build EXIT=0 (ran long in background slot; all §43 certs
  trio/propext, 0 sorryAx).
- Axioms: all `#print axioms` (195 incl. ten new §43 prints)
  subsets of trio or none; `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `2a27eac0` (dial_36); finish tip `02c65726`
  (sister mint_12); our files only in this commit.
- Numerics: all flattening ranks + denominators exact-fraction
  python (scratch, uncommitted); kernel `decide` certificates
  decisive for the four marked flattenings; larger sizes
  python-only (recorded, no kernel claim).
