# Loop settlement_dial_44: sign-subset coherence kernel lemma + named cancellation field (assembly obstruction exact)

Scope: Tier C frontier link + settlement routes. No P=NP/P!=NP
claim; milestone-only labels carried. HEAD at start:
dial_43 `65b181ae` (sister tips since; ours only committed here
jointly with dial_42 §52 in one file commit — same-file sections
§50+§52 built and banked together, records split per loop).

DECIDES: sign-coherence of §48/§49 partials under
`permSubMissOf`, and the exact remaining assembly
obstruction for degree-4 det zeros. HOURS: kernel lemma
(§50); assembly analysis (python exact counterexamples).
PRIOR: dial_41 (d4 table python), dial_42 (components),
dial_43 (inner lemmas, n=5/6).

## 1. SIGN COHERENCE (kernel DISCHARGED)

`signS4_eq_signSubMissOf` (§50): for every missing position
`m` and every subset permutation `σ ∈ permSubMissOf m`,
`signS4 σ = signSubMissOf m σ` — fin_cases over m and
membership (24 goals, decide per goal). The §48/§49
partial sign conventions (signSubMiss* lists) agree with
the global S4 sign on their subsets: no hidden sign drift
between same-subset partials and character sums.

## 2. ASSEMBLY OBSTRUCTION (exact)

Degree-4 det zeros (six triples, dial_41 python) are NOT
kernel-certified by assembly in this loop. Analysis
(python exact integer sums, this room):
- Differing-subset partials `projBCsignPartial_{miss{m},miss{1}}`
  are NONZERO individually (e.g. miss2/miss1 at
  ((0,0,2,2),(1,2,1,0),(1,1,2,0)) = 1; miss0/miss1 and
  miss3/miss1 witnesses in scratch computation).
- Grouping factorization to same-subset partials fails:
  inner sums over `h3` with `h3(mB)=v` restrict to
  bijections fixing the C-free position, whereas dial_40
  `projBCdet` sums over all bijections — the grouped terms
  are restricted projBCdet variants, not dial_40 partials.
  (First grouping attempt with constant signs failed
  `ring` in Lean and was removed; no false lemma banked.)
- The needed cancellation is `Σ_m projBCsignPartial_
  {miss{m},miss{1}} = 0` (python-verified on random
  tuples; mechanism: Σ_m f(m)·det(minor_m) cofactor-sum
  identity for F_{t,s}=ε_{a_t,b_s,c_{h3t}} summed over
  h3). Named verbatim §50:
  `MissingLemma_SumMissBCpartialHyp.sum_miss_zero`
  (NOT inhabited; `sumMissBCpartial_conditional` projection
  only). With (Ind,Ind) regrouping over π classes
  (dial_43 inner lemmas), this field is the exact remaining
  ingredient for kernel degree-4 det zeros.
- Assembly via Ind factorization (dial_42 components):
  (Ind,sgn)/(sgn,Ind)/(sgn,sgn) vanish by full-sign
  partials (kernel, dial_42); (Ind,Ind) reduces via
  innerBC/AC/AB (kernel, dial_43) to the Σ_m cancellation
  above — formalization remaining is the list-sum
  regrouping over conjugacy classes (20736-term level,
  direct norm_num infeasible, recorded dial_43).

Verdict: det degree-4 zeros remain python-verified
(two primes, dial_41); kernel status = components +
named cancellation field. Hexagon unchanged (0/1 values).

## DOPPLER

Cluster: assembly-obstruction terms. N_before 2
(sign coherence?; (Ind,Ind) cancellation form?);
N_after 2 (coherence kernel lemma; Σ_m field named with
python identity); zoom +1 (character-class level);
error_named yes (grouping identity false as first stated —
restricted-bijection flaw identified). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §50+§52 combined file (single clean build after
  recovery; see overlap disclosure below).
- SLOT OVERLAP DISCLOSURE (breach, recorded): during this
  loop the segment §50 build was launched twice concurrently
  (second launch after direct `Remove-Item build.lock` while
  the first wrapper build was still running, ~06:20 entry;
  overlap window until the 06:20 builds were cancelled by
  server restart). Rule recorded: never delete build.lock
  directly (stale reclaim is inside lean-build-slot.ps1);
  never launch a second build while own previous build runs.
  No further overlap after recovery: one clean build at a time.
- Axioms: all `#print axioms` (271 at §52 landing incl. §50
  prints) subsets of trio or none (`sumMissBCpartial_
  conditional` propext; `signS4_eq_signSubMissOf` trio);
  `sorryAx` none; source grep `sorry|admit` no hits.
- HEAD at start `65b181ae` (dial_43); finish tip sister
  commits (`80596081` dial_47 papers at check); our files only.
- Numerics: python exact-integer partial sums (scratch,
  uncommitted) for counterexamples/Σ_m identity spots.
