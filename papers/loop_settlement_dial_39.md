# Loop settlement_dial_39: degree-2 border multiplicities EQUAL for det3/perm3 (all even-parity combos mult 1 both, kernel-certified) — no gap at d=2, gap_exists still missing datum

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_38 `e161ce91` (sister mint_13 tips; ours only).

DECIDES: degree-1 and degree-2 border multiplicities
mult(perm₃,·) vs mult(det₃,·) from definitions. HOURS:
leg-symmetrizer projection computations (python exact,
one sign bug found+fixed+disclosed); kernel `decide`
certificates (§45). PRIOR: dial_34 (GL₉ degree-1 equality
for polynomial orbit closures), dial_38 (tensor border
ranks 5/4, flattening ranks kernel-grade).

## 1. DEFINITION USED

Chosen form (candidate-internal, standard GCT setup as
fetched dial_31 BIP + dial_36 Haas–Ikenmeyer): for
T∈V=(ℂ³)^{⊗3}, G=GL₃³ legwise, border multiplicity
mult_T(λ,μ,ν) at degree d = multiplicity of irrep
S_λ⊗S_μ⊗S_ν (|λ|=|μ|=|ν|=d) in degree-d piece
R_d = Sym^d(V*)/I_d of the coordinate ring of T's orbit
closure; dual: multiplicity in span{g·T^{⊙d}} ⊆ Sym^d(V).
Degree 1: V is G-irreducible (external tensor product),
both tensors nonzero (`tensor_coord_one` DISCHARGED:
coordinate (0,1,2)=1 both) ⇒ orbit spans = V ⇒ mult=1
for the unique ((1),(1),(1)) both — dial_34 analog.
Degree 2: Cauchy decomposition of Sym²(A⊗B⊗C) is
multiplicity-free with exactly the even-parity leg types
((2),(2),(2)) and two-(1,1) types; each multiplicity is
0 or 1, and =1 iff leg-symmetrizer projection
P_{λμν}(T⊗T)≠0 (nonzero invariant span in an irreducible
is the whole irrep). Odd-parity types lie in ∧²(V),
absent from Sym².

## 2. DEGREE-2 TABLE: EQUAL (kernel-certified)

§45 `projCoord` (8 leg-swap terms, sign (−1)^{#antisym
swapped}; §42 tensor entries reused). Nonzero coordinates
DISCHARGED by `decide` at (0,0,1,1,2,2):
- (2,2,2): det `projCoord_det_222`=2, perm `..._perm_222`=2.
- ((1,1),(1,1),(2)): det −2 (`projCoord_det_112`),
  perm −2 (`projCoord_perm_112`).
- ((1,1),(2),(1,1)): det 2 (`projCoord_det_121`),
  perm 2 (`projCoord_perm_121`).
- ((2),(1,1),(1,1)): det −2 (`projCoord_det_211`),
  perm −2 (`projCoord_perm_211`).
Triple-antisym ((1,1),(1,1),(1,1)) projection vanishes
both: `projCoord_det_111_zero`, `projCoord_perm_111_zero`
DISCHARGED on all 729 coordinates (parity sanity).
Python cross-check (exact fractions): nonzero-coordinate
counts 90/60/60/60 both tensors, odd types 0 — agrees.
DISCLOSED BUG (fixed before banking): first python pass
overwrote sign coefficient per leg instead of flipping;
two-antisym values were wrong, ((1,1)³) spuriously
nonzero — corrected formula is what §45 encodes
(kernel `111_zero` theorems confirm parity).

## 3. GAP VERDICT: no gap at degree ≤2

multDet = multPerm at degree 1 (1=1) and degree 2
(1=1 at all four even-parity types, 0=0 odd).
`gap_exists` (§36/40 `MissingLemma_GCTBorderDataHyp`)
NOT instantiated. Hexagon six-against-five claim:
values 6≠5 cannot match degree-2 multiplicities (0/1
here) and λ/degree unnamed in fetched abstract
(dial_32/33) ⇒ claim neither verified nor refuted,
stays UNVERIFIED grade. Remaining: degree ≥3 values
(symmetric rectangular Kronecker equality formula,
dial_31–34 missing datum unchanged); d≥3 multiplicities
can exceed 1 (multiplicity spaces grow). Transfer
(§41) remains named uninhabited. No new named fields.

## DOPPLER

Cluster: border-multiplicity terms. N_before 2
(degree-2 table?; sign-formula parity?); N_after 2
(equal table kernel-certified; d≥3 named); zoom +1
(degree level); error_named yes (python sign bug found
by parity argument, fixed, kernel-confirmed). ETA undef.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §45 append (first attempt). Warnings linter-only.
- Axioms: all `#print axioms` (218 incl. eleven new §45
  prints) subsets of trio or none (`projCoord_*` propext);
  `sorryAx` none; source grep `sorry|admit` no hits.
- HEAD at start `e161ce91` (dial_38); finish tip `0ad949d5`
  (sister mint_13); our files only in this commit.
- Numerics: python exact-fraction projections (scratch,
  uncommitted) cross-check kernel `decide` certificates;
  sign bug + fix disclosed above.
