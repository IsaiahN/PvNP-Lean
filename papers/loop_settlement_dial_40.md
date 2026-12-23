# Loop settlement_dial_40: degree-3 border multiplicities — GAP at ((3),(1,1,1),(1,1,1)) permutations (multDet 0 < multPerm 1, kernel-certified); gap_exists INSTANTIATED at n=3,d=3

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim (multiplicity gap for 3×3 tensors is not a circuit
separation); milestone-only labels carried. HEAD at start:
dial_39 `d603e200` (sister mint_17 tips; ours only).

DECIDES: degree-3 isotypic projections/multiplicities for
(consistent with dial_39 definition) perm₃ vs det₃.
HOURS: character-projector computations (python exact);
kernel certificates (§46: partial-projection zeros via
antisym-swap lemmas + normalized representatives, full
projections via symmetrization lemmas). PRIOR: dial_39
(d≤2 equal), dial_38 (flattening ranks).

## 1. PROJECTIONS + KRONECKER TABLE

Sym³(V), V=(ℂ³)^{⊗3}: P_{λμν} = per-leg S₃ character
projectors applied to T^{⊗3} (rearranged by legs; scaled
integer form `projCoord3Scaled`, §46). S₃ Kronecker
k(λ,μ,ν) ∈ {0,1} for all ⊢3 triples (python character
sums; dial_33 MN machinery analog): exactly 11 triples
have k=1: (3,3,3); (3,(2,1),(2,1)) perms (3);
((2,1),(2,1),(2,1)); ((2,1),(2,1),(1,1,1)) perms (3);
((3),(1,1,1),(1,1,1)) perms (3). Multiplicity spaces are
1-dimensional, so mult_T(λ,μ,ν)∈{0,1}, =1 iff projection
of T^{⊙3} nonzero (irreducibility argument, dial_39).

## 2. DEGREE-3 TABLE (det vs perm)

Nonzero both (python exact; kernel spot coords §46:
((3),(3),(3)) det 216 at (0,0,0,1,1,1,2,2,2)
`proj3det_333_nonzero`; ((2,1)³) both 6 at
(0,0,1,1,1,2,2,2,0) `proj3*_212121_nonzero`): the 8
triples (3,3,3), (3,(2,1),(2,1))×3, ((2,1)³),
((2,1),(2,1),(1,1,1))×3 — mult 1=1.
ZERO for det, NONZERO for perm — the gap triples:
(3,(1,1,1),(1,1,1)): det zero `proj3det_311_zero`,
perm coord (0,1,2,1,2,0,2,0,1)=12 `proj3perm_311_nonzero`;
((1,1,1),3,(1,1,1)): `proj3det_131_zero` /
`proj3perm_131_nonzero`=12;
((1,1,1),(1,1,1),3): `proj3det_113_zero` /
`proj3perm_113_nonzero`=12.
Det zeros proved via two-leg antisym partials
(`projBCdet_zero/projACdet_zero/projABdet_zero`:
antisym swap lemmas by norm_num+ring, normalized reps
by decide, all DISCHARGED) + leg-symmetrization lemmas
(`symmBC/symmAC/symmAB`). Assembled:
`mult_gap_deg3` (det zero ∀coords ∧ perm coord=12).
Table entries `tensorDetTab_eq/tensorPermTab_eq`
DISCHARGED link table entries to §42 tensors.

## 3. GAP VERDICT: gap_exists INSTANTIATED (n=3, d=3)

multDet((3),(1,1,1),(1,1,1)) = 0 < 1 =
multPerm((3),(1,1,1),(1,1,1)) (and leg perms).
This instantiates the n=3,d=3 tensor border-multiplicity
gap (dial_36/40 `gap_exists` shape at triple level as
task specifies). Hexagon six-against-five: values there
are 6 vs 5 at unnamed λ/degree (dial_32/33 fetched
abstracts) — our values 0 vs 1 at named triples do NOT
match ⇒ hexagon claim NOT upgraded, stays UNVERIFIED
provenance (AI-generated, unchecked). Transfer §41
(flattening⇒multiplicity) remains named uninhabited —
this gap is proved directly by projection computation,
not via transfer. Remaining λ: none at d=3 (full table
above); d≥4 named remaining if pursued.

## DOPPLER

Cluster: degree-3 multiplicity terms. N_before 2
(d=3 table?; det zeros certifiable?); N_after 2
(table computed kernel-grade; gap instantiated);
zoom +1 (character-projector level); error_named yes
(∀-decide infeasible — partial-projection route used;
fin_cases atom mismatch fixed via ⟨0,by decide⟩ forms).
ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §46 append. Attempts disclosed: (1) ∀-coord
  `decide`/`decide+kernel` on BC partial timed out
  (heartbeat/kernel timeout, killed) — replaced by
  antisym-swap + normalized-representative proof;
  (2) norm-lemma linarith atom mismatch (fin_cases
  ⟨0,⋯⟩ vs OfNat literals) fixed by ⟨0,by decide⟩ forms;
  (3) `set_option maxRecDepth` after docstrings parse
  error + one lost option — repositioned; final EXIT=0.
- Axioms: all `#print axioms` (233 incl. fifteen new §46
  prints) subsets of trio or none; `sorryAx` none; source
  grep `sorry|admit` no hits (pre-commit check).
- HEAD at start `d603e200` (dial_39); finish tip `5d58f079`
  (sister mint_17); our files only in this commit.
- Numerics: python exact-fraction projections + S₃
  character Kronecker table (scratch, uncommitted);
  kernel certificates decisive for §2 claims.
