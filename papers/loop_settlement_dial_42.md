# Loop settlement_dial_42: factorization components kernel-certified (BC-sign partials, full-sign zeros, χ211=Ind−sgn); n=4 det zero kernel complete; general-n vanishing FALSE at n=5 (kernel counterexamples)

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim; milestone-only labels carried. HEAD at start:
dial_41 `3fa0ceaf`, clean for our files.

DECIDES: (1) character-projector factorization components
in Lean; (2) degree-4 det zeros assembly status;
(3) general-n vanishing scope. HOURS: python spots +
kernel certificates (§48). PRIOR: dial_40 (projBCdet_zero
pattern), dial_41 (d4 table python, perm kernel coords).

## 1. FACTORIZATION COMPONENTS (kernel DISCHARGED)

- Same-subset BC-sign partials vanish: `projBCsignPartial_
  Miss1_zero/Miss2_zero/Miss3_zero` — factorization
  equality (norm_num+ring) to ε_free × dial_40
  `projBCdet_zero` subtuples, all DISCHARGED.
- Full-sign partials vanish: `projSignC_zero`,
  `projSignB_zero` — 6 antisym swap lemmas (norm_num+ring)
  + repetition case analysis over Fin 3 (4 positions,
  3 values), DISCHARGED.
- Character identity: `chi211_ind_identity`:
  6·χ_(2,1,1) = Ind_{S_{023}}(sign) − 6·sgn on S4,
  DISCHARGED by decide over perm24 (indSum via
  conjugation sums, mul4/inv4/posOf).
Assembly of degree-4 det zeros from these components is
NOT completed in Lean: direct norm_num+ring assembly
(13824 vs 31104 monomials) hits simp step/recursion
limits standalone; list-sum regrouping over conjugated
subsets is the exact remaining formalization (recorded
obstruction, dial_41). Pair-relabel lemmas (differing
subsets) were attempted, found FALSE as stated (relabel
identity fails in general; build errors + python
countercheck), and REMOVED — no false theorems banked.
Det degree-4 zeros at the six triples therefore remain
python-verified (mod 10007 + reconfirmed mod 10009,
dial_41) with factorization components kernel-certified.

## 2. n=4 DET ZERO: KERNEL COMPLETE

`projBCdet4_zero` DISCHARGED: antisym swap lemmas +
norm lemma (sorted patterns (0,1,2),(0,1,3),(0,2,3),
(1,2,3)) + four representative decides (4096 coords
each, maxHeartbeats raised; ~123s per pattern standalone).
Corollary `proj3det4_311_zero` DISCHARGED via symmBC4:
det4 projection at ((3),(1,1,1),(1,1,1)) identically
zero. With dial_41 `proj3perm4_311_nonzero`=72: n=4
degree-3 gap kernel-certified both sides.

## 3. GENERAL n: VANISHING FALSE at n≥5 (kernel counterexamples)

Task's ∀n≥3 vanishing conjecture is REFUTED:
- `projBCdet5_coord`: BC partial at ((3,4,0),(1,4,3),
  (2,3,0)) = 1 (DISCHARGED norm_num).
- `proj3det5_311_nonzero`: full det5 projection at
  ((3),(1,1,1),(1,1,1)), coord ((2,2,3),(2,4,0),(1,0,3))
  = 12 (DISCHARGED) ⇒ multDet5 = 1 there.
- `proj3perm5_311_nonzero` = 6 at ((4,0,3),(2,4,1),(1,3,4)).
Python spots also nonzero at n=6,7,8,9,12 (random search,
exact integer sums). Proven vanishing: n=3 (dial_40
kernel), n=4 (§48 kernel). Threshold at n≤4 is the
recorded boundary (mechanism: BC-antisym partial sums
need 5 distinct values to be nonzero — python spots).
`MissingLemma_RectLiftHyp.mult_lift` (§47) remains named
uninhabited; direct computation supersedes it for the
n=4 triple only. Hexagon: all values 0/1 ⇒ still no
(5,6) match, UNVERIFIED.

## DOPPLER

Cluster: factorization/general-n terms. N_before 3
(assembly?; n=4 kernel?; ∀n vanishing?); N_after 3
(components kernel, assembly obstruction exact; n=4
zero kernel; ∀n refuted at n=5 kernel counterexample);
zoom +1 (subset-factorization level); error_named yes
(pair-relabel false statements removed; permSubMiss2
list/sign bugs fixed). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §48 append. Attempts disclosed: (1) ∀-decide
  and direct assembly norm_num hit heartbeat/simp-step
  limits standalone — assembly replaced by components;
  (2) permSubMiss2 list+sign bugs (wrong subgroup/sign)
  fixed; (3) pair-relabel lemmas false, removed;
  (4) patch deletions ate signS4/posOf/indSum defs —
  restored; (5) norm_num tensorDet4Tab unfolding broke
  swap atoms — removed from lists; (6) rcases→fin_cases
  for pattern membership. Final EXIT=0.
- Axioms: all `#print axioms` (256 incl. eleven new §48
  prints) subsets of trio or none; `sorryAx` none; source
  grep `sorry|admit` no hits (pre-commit check).
- HEAD at start `3fa0ceaf` (dial_41); our files only.
- Numerics: python exact-integer spots (n≥5 nonzero
  coords, BCpartial values) cross-checked by kernel
  norm_num coordinates; kernel certificates decisive
  where marked DISCHARGED.
