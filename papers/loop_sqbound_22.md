# WATSON loop sqbound_22 - squared clocks (ZOOM frontier): depB length<=1 => semantic fstOnly pair transfer (Phi=m) proved; L<=3 path-pair clock gap by no-hit; refined depth-sensitive depB is exact remaining term (frontier solving OPEN)

DIAL-OR-ZOOM DECISION: ZOOM (block-descent/frontier stratum).
Frontier solving attacked via dependency-path refinement;
the coarse depB's comp-stripping was found to collapse all
paths to length <= 1, which closes the root-free case
completely (semantic fstOnly) and isolates why deeper
frontier solving needs a refined, depth-sensitive depB.

QUESTION: (1) Frontier solving for arbitrary straight pairs:
simultaneous zero index `t <= Phi_pair(cf1,cf2,a,m)` explicit
via block descent/lexicographic solving with succ boundary
corrections (zeroEq systems sqbound_20, buildCoord
prescription sqbound_20); disjoint min-form. (2) Assemble
H(pair) general + H(comp) general cg + H(prec) general cg.
(3) Integrate Phi vs gadget per depth (GAP-PERSISTS ∀k>=k0
kernel, or crossing-by-depth D0 attainments). Base HEAD
0aecf97f; sqbound_21 banked comp-fstOnly-inner, rfind'-pair
tmCost bound/min-form, L<=1 pathpair gap.

DOMAIN CENSUS (per object, never averaged):
- D1 depB length collapse (kernel): actors arbitrary `cf`;
  currency `depB_length_le_one`: every depB path has length
  <= 1. Induction on `cf`: leaves give `[]`/`[true]`/
  `[false]`; `pair` unions; `comp f g` reads only `g`'s
  depB paths (`!constB f && depB g p`), so lengths never
  grow through comp. Consequence: sqbound_20 depB is a
  depth-1 dependency approximation — `comp right right`
  (semantic dependency `[false,false]`) records only
  `[false]`. A refined depB tracking path composition
  through comp (depPV-style) was attempted in analysis:
  naive mutual recursion loops (`depB (comp left g)` unfolds
  to itself via depPV `[true] g`); well-founded refined
  dependency needs lexicographic measures not completed
  this loop. Exact remaining term, stated in D4.
- D2 semantic fstOnly (kernel): actors straight `cf` with
  `depB cf [] = false`, `depB cf [false] = false`;
  currency `eVal_indep_of_depB_rootfree`: by D1 every depB
  path is `[]`/`[true]`/`[false]`; root and `[false]`
  excluded, so all depB paths are `[true]`, which agree at
  `pair a t` vs `pair a t'` — determination (sqbound_20 D2)
  gives `t`-independence. Strictly generalises syntactic
  `fstOnlyB` (sqbound_19): e.g. `comp zero right` qualifies
  semantically (const outer) but not syntactically.
  Corollaries: `hitBound2_of_depB_rootfree` (`Phi=m`) and
  pair transfer same-`Phi` either side. NOTE: this subsumes
  sqbound_20 `pair_preserve_hit_of_rootfree` under its
  hypotheses (its rebuild bound `(max m t0+2)^(2^D)`
  improves to `Phi=m` for the same components) — recorded,
  not removed (banked statement unchanged).
- D3 L<=3 path-pair clock gap (kernel): actors
  `.rfind' (.pair (pathCode p) (pathCode q))`,
  `|p|+|q|<=3`, input `pair 1 m`, `m>=8`. Currency
  `sq1_pathpair_L3_gap` (`k=m*m+2L+10`, tmCost `(k^2,0)`),
  `sq0_pathpair_L3_gap` (`k=m*m+2L+9`): pigeonhole gives a
  component of length <=1 whose path value at `pair 1 t`
  (`t>=m`) is never 0 (`[]`→`pair 1 t`, `[true]`→`1`,
  `[false]`→`t>=8`); sqbound_21 `rfind'_pair_none_of_no_hit`
  applies; queries `0 < gadget` both clocks. Extends
  sqbound_21 S3 (`L<=1`) via min-component; still
  trivial-family GAP (no-hit), not a hitting bound.
  (`L=4` with `(2,2)` escapes: `[false,false]` can vanish.)
- D4 frontier solving status (analysis + D1/D2): general
  `Phi_pair(cf1,cf2,a,m)` for arbitrary straight pairs
  remains OPEN. Exact remaining term, sharpened this loop:
  a **depth-sensitive dependency predicate** (refined depB
  tracking path composition through comp, e.g.
  `comp right right` ↦ `[false,false]`) under which
  frontier solving by lexicographic prescription
  (buildCoord sqbound_20) plus fresh-value choice at comp
  nodes (sqbound_19 compPathPhi pattern) closes. With
  coarse depB, all depth>=2 coordinate dependence is
  invisible, so preservation/solving cannot even state
  the frontier equations faithfully. Succ-transition cases
  (sqbound_20 zeroEq) are depth-1 interactions and are
  covered; deeper succ interactions need the refined depB.
- D5 comp/prec general status: `H(comp cf cg)` general `cg`
  OPEN (fresh inner value must match depB true-start
  constraints at fixed `a` — with refined depB this is
  frontier solving D4; coarse depB version is D2's
  root-free case). `H(prec cf cg)`: straight `cg` rounds
  banked sqbound_18 (`precRoundVal`); general `cg` values
  OPEN (round inputs are `pair a (pair s prev)`, pathVal
  form is D2 determination at those inputs — no new
  theorem claimed).
- D6 Phi vs gadget (CLASSIFICATION VERDICT scope:
  explicit-Phi assembly for named classes; preservation/
  existential forms disclosed): straight GAP-PERSISTS
  ∀k>=4/6 (banked actual tmCost); depth1/cf4 GAP-PERSISTS
  (banked); path-pair `L<=3` GAP by no-hit (D3, queries 0);
  tower bound-form crossing `D>=2` (banked arithmetic, no
  attainment); D2 pairs inherit component Phi (no new
  threshold). No empty attainment >= gadget; no crossing
  D0. General Phi vs gadget UNKNOWN; exact terms:
  refined-depB frontier solving (D4), `Phi_least` choice
  forms (sqbound_18 D5).

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-21. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (done-when as sqbound_20/21).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  depB/constB/eVal_determined_depB/depB_length_le
  (sqbound_20), fstOnlyB (sqbound_19), buildCoord/spec_ne
  (sqbound_20), rfind'_pair_none_of_no_hit + tmCost bound
  (sqbound_21), codeSize_pathCode + L<=1 gap (sqbound_21).
- `papers/loop_sqbound_20.md`, `loop_sqbound_21.md`
  (frontier term, preservation bound disclosure).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D6):
- `H(pair)`: explicit banked cases + D2 semantic-fstOnly
  transfer (same Phi, either side). General frontier
  `Phi_pair(a,m)`: OPEN, exact term D4 (refined depB +
  frontier fresh-value solving). Disjoint min-form banked
  (sqbound_21 D2).
- `H(comp)`: fstOnly-inner (sqbound_21), pathCode inner
  (sqbound_19), cd0-outer (banked); general cg OPEN (D5).
- `H(prec)`: straight cg banked (sqbound_18); general OPEN.
- `H(rfind')`: abstract triangular banked (sqbound_18);
  pair tmCost transfer banked (sqbound_21 D2).
- Phi vs gadget: straight/depth1/cf4/L<=3-pathpair
  GAP-PERSISTS (actuals); tower bound-form crossing only
  (no attainment, no D0); general UNKNOWN (terms D4/D6).
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(serialized). #Axiom audit: standard trio for all
sqbound_22 additions (depB_length_le_one,
eVal_indep_of_depB_rootfree, hitBound2_of_depB_rootfree,
hitBound2_pair_depB_rootfree_right/left,
sq1_pathpair_L3_gap, sq0_pathpair_L3_gap);
Lean.ofReduceBool only via sq1K64_table. Design/shadow only:
no filler existence claimed, no P=NP or P!=NP claim, no
circuit lower bound. Docs and ledger not updated; sister
files untouched.

Closures searched: depB length by code induction (kernel
D1 — collapse discovered); semantic independence via
determination + length<=1 case split (kernel D2); L<=3
min-component no-hit + clock arithmetic (kernel D3);
refined depB mutual-recursion attempts (analysis D4:
naive depPV unfolding loops on `comp left g`).
Not searched: well-founded refined depB (lexicographic
measure), frontier solving under refined depB, general
comp value-prescription at fixed `a` with refined depB,
non-straight cg prec values, guard discharge for general
straight pairs at clock reps, native K=64 routes.
