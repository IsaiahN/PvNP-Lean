# Loop settlement_dial_43: assembly components + inner conjugation lemmas kernel-certified; assembly equality obstructed exactly (differing-subset partials nonzero); n=5 scan complete (no gap), n=6 det nonzero kernel spot

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim; milestone-only labels carried. HEAD at start:
dial_42 `61b5d032` (sister mint_18 tip; ours only).

DECIDES: (1) projector assembly lemma status;
(2) n=5 triple scan; (3) n=6 spot. HOURS: python scans
(mod-p dict transforms, exact integer spots); kernel
certificates (§49). PRIOR: dial_40-42 (partials, χ211=Ind−sgn,
n=4 zero, n=5 counterexamples).

## 1. ASSEMBLY: components kernel, equality obstructed exactly

DISCHARGED (§49): same-subset sign partials all leg pairs
and subsets (`projBCsignPartial_Miss0_zero` new;
`projACsignPartial_Miss0/1/2/3_zero`,
`projABsignPartial_Miss0/1/2/3_zero` — factorization to
dial_40 `projBCdet/projACdet/projABdet_zero`);
`projSignA_zero` (full-sign A partial, swaps+repetition);
`indSumOp` (induced-sum step, ∀F, norm_num+ring);
`innerBC/innerAC/innerAB` conjugation lemmas (576
fin_cases goals each, heartbeats raised to 25.6M in-file;
standalone-tested ~83s for BC).
NOT completed: assembly equality
`projCoord4Scaled(det,((4),(211),(211))) = Σ partials`.
False as first stated: (Ind,Ind) inner terms are
differing-subset partials `projBCsignPartial_{miss{π1},miss{1}}`
with π(1)≠1, which are NONZERO individually (python exact:
BCpartial_{miss2,miss1} at ((0,0,2,2),(1,2,1,0),(1,1,2,0))=1;
similarly miss0/miss3 pairs). Vanishing of the total
needs cancellation across π conjugacy classes — the
list-sum regrouping formalization over S4×S4 conjugations
is the exact remaining obstruction (recorded, dial_42).
Determinant degree-4 zeros at the six triples therefore
remain python-verified (mod 10007/10009, dial_41) with
all factorization components kernel-certified.
Grouping-factorization signs for pair partials were
checked numerically (all +1 except AC miss0 (1,1,−1) —
vacuous fit since both sides vanish as functions; formal
grouping identity needs per-v shuffle signs, not pursued).

## 2. n=5 SCAN: NO GAP (all 11 triples nonzero both)

Python mod-10007 dict transforms (216000 nnz base):
det5 and perm5 projections nonzero at all 11 k=1 triples
((3,3,3) 947040/1138200 nnz; ((3),(111),(111)) perms
166320/240480; ((2,1),(2,1),(2,1)) 843480/901260; etc. —
full table in scratch output, dial43_n5scan). Kernel
coords dial_42: det5 ((3),(111),(111)) =12, perm5 =6.
No det-zero triples at n=5 ⇒ no gap there. n=6 spot:
det6 full projection at ((3),(1,1,1),(1,1,1)) nonzero
coord ((4,5,3),(5,2,1),(5,1,0)) = −12 DISCHARGED
(`proj3det6_311_nonzero` §49, norm_num). Gap persists
only at n=3 (dial_40 kernel) and n=4 (dial_42 kernel).

## 3. DISPOSITION

`MissingLemma_RectLiftHyp.mult_lift` (§47) remains named;
direct computations cover n=3,4 triples only.
Hexagon six-against-five: all values 0/1 at every tested
(n,d) — no (5,6) match anywhere, UNVERIFIED unchanged.
No new named fields verbatim beyond §49 theorem names.

## DOPPLER

Cluster: assembly/scan terms. N_before 3 (assembly?; n=5
table?; n=6 spot?); N_after 3 (components+inner kernel,
assembly obstruction exact; n=5 no-gap scan; n=6 kernel
counterexample); zoom +1 (conjugation-class level);
error_named yes (differing-subset partials nonzero —
assembly-as-stated false, recorded). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §49 append. Attempts disclosed: (1) inner
  lemmas timed out at 6.4M heartbeats in main build
  (standalone BC passed ~83s) — raised to 25.6M, passed;
  (2) patch deletions ate signS4/projSignC/projSignB and
  posOf/inv4/mul4/indSum defs — restored;
  (3) permSubMiss2 list/sign errors fixed;
  (4) false pair-relabel lemmas removed (dial_42).
- Axioms: all `#print axioms` (271 incl. fifteen new §49
  prints) subsets of trio or none; `sorryAx` none; source
  grep `sorry|admit` no hits (pre-commit check).
- HEAD at start `61b5d032` (dial_42); finish tip `29066197`
  (sister mint_18); our files only in this commit.
- Numerics: n=5 scan mod-10007 dict transforms + exact
  integer spot sums (python, scratch uncommitted);
  kernel certificates decisive where marked DISCHARGED.
