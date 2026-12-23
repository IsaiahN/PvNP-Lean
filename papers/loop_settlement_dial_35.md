# Loop settlement_dial_35: catalecticant flattening ranks equal at n=3 (both 9, kernel diagonal certificates both) + flattening-to-multiplicity transfer named uninhabited

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_34 `b1df9aca`, clean for our files (sister tips
`7f9907fb`/`4e8040e0` landed during loop; ours only committed).

DECIDES: (1) Young/catalecticant flattening ranks for perm₃
vs det₃ at n=3 by exact computation; (2) flattening-gap →
multiplicity-gap transfer disposition. HOURS: exact rational
Gaussian elimination in scratch python (verification only,
uncommitted); kernel `decide` certificates (§41). PRIOR:
dial_31/33/34 (GCT occurrence closed, degree-1 equality,
values missing).

## 1. FLATTENING: catalecticant ranks BOTH 9 — no gap at this level

Construction (defined directly, no opened-source flattening
definition quoted — recorded as candidate-internal): for
cubic f in 9 variables (entries x_{ij} of a 3×3 matrix),
catalecticant matrix = partial derivatives ∂f/∂x_p (9 rows)
as quadratic forms (monomial columns, degree-2 monomials).
det₃: f = Σ_σ sgn σ ∏ᵢ x_{i,σ(i)}; perm₃: same with all
signs +1. Flattening rank = rank of this 9×45 matrix over ℚ.

Exact computation (python fractions, scratch, uncommitted):
both ranks = 9 (full row rank). Kernel certificates (§41,
DISCHARGED by `decide` over ℤ coefficients; ℚ-rank identical
since entries ∈ {0,±1}): chosen-monomial submatrix
(p ↦ complementary increasing monomial: rows/cols = the two
indices ≠ p's row/col, in increasing order) is DIAGONAL:
- det₃ (`catDet_diagonal`, `catDet_diag_pm`): diagonal entries
  ±1, off-diagonal 0 — submatrix row p has chosen monomial
  coefficient sgn of complementary permutation (±1).
- perm₃ (`catPerm_diagonal`, `catPerm_diag_one`): diagonal
  entries all 1, off-diagonal 0.
Diagonal submatrix with nonzero diagonal ⇒ 9 linearly
independent rows ⇒ rank 9 for both. (Certificate choice
validated independently in python: collisions 0 both kinds.
Lean encoding includes row-distinctness in the coefficient
filter — the complementary monomial of p' in row p≠p' shares
a row with p, which the filter correctly excludes; a first
encoding without distinctness was FALSE and was fixed +
disclosed here.)

Border-rank consequence: **none** — ranks equal (9 = 9), so
no flattening-rank gap at the catalecticant level, hence no
border-rank gap derivable from this flattening. Other
flattenings (Young flattenings at (λ,λ') isotypic levels,
higher catalecticants) not computed here — scope recorded;
the standard (1,2)-catalecticant is the level the brief's
coordinate flattening describes.

## 2. TRANSFER: flattening gap → multiplicity gap NAMED, uninhabited

No opened source states the needed transfer inequality
(flattening rank gap ⇒ border multiplicity gap) at the form
required; dial_31 fetched text gives K_n ≤ k_n bound only.
§41 names it verbatim:

- `MissingLemma_FlatteningTransferHyp.transfer`:
  `rankDet < rankPerm → ∃ lam, multDet lam < multPerm lam`
  (with `rankPerm rankDet multPerm multDet` parameters).

Computation as evidence: catalecticant ranks EQUAL, so the
transfer premise is false at this level for perm₃/det₃ —
the named field receives NO instance from §1. Degree-1
multiplicities remain equal (dial_34 proved); degree ≥2
values still missing (symmetric rectangular Kronecker
equality formula absent from opened text). Hexagon
six-against-five claim (dial_32, AI-generated unchecked,
λ unnamed, PDF sign-in gated dial_33/34) stays UNVERIFIED
grade — this loop neither verifies nor refutes it.
`MissingLemma_GCTMultiplicityValuesHyp.values_at_n3` (§38),
`MissingLemma_GCTBorderDataHyp` (§40) stand.

## DOPPLER

Cluster: flattening/multiplicity terms. N_before 2
(flattening gap?; transfer theorem?); N_after 2 (rank 9=9
kernel term; transfer named uninhabited); zoom +1
(flattening level); error_named yes (diagonal certificates
DISCHARGED; first encoding false-entries disclosed and
fixed). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §41 append. Attempts disclosed: (1) ℚ `decide`
  failed to reduce Finset.sum over Perm (EXIT=1); (2) explicit
  6-list ℚ: type-associativity bug in list annotation, fixed;
  (3) ℚ `decide` still failed to reduce; (4) cyclic-shift
  monomials: proposition false in part (wrong certificate);
  (5) increasing-complement monomials: `other2 2` bug (0 for 1)
  + missing row-distinctness made entries false — both fixed,
  verified first in standalone test file (EXIT=0), then full
  wrapper build EXIT=0. Final: all §41 certificates DISCHARGED.
- Axioms: all `#print axioms` (177 incl. five new §41 prints)
  subsets of trio or none (`flatteningTransfer_conditional`
  none; four certificates trio); `sorryAx` none; source grep
  `sorry|admit` no hits (pre-commit check).
- HEAD at start `b1df9aca` (dial_34); finish-check tip
  `4e8040e0` (sister mint commits during loop); our files only.
- Numerics: catalecticant ranks 9/9 by exact fraction Gaussian
  elimination in scratch python (temp, uncommitted); kernel
  `decide` certificates are the banked proof; python is
  cross-check only.
