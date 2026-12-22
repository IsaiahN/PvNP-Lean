# WATSON loop sqbound_23 - squared clocks (ZOOM refined depB): depB2 depth-sensitive dependency defined (fuel-first mutual, same-fuel comp-through) with determination proved; true-head pair transfer Phi=m; depB2-rootfree insufficiency counterexample; frontier solving depth>=2 OPEN (exact term)

DIAL-OR-ZOOM DECISION: ZOOM to depth-sensitive depB stratum.
The coarse depB (sqbound_22) collapses all paths to length
<=1 (comp-stripping); frontier solving at depth>=2 needs
path composition through comp tracked exactly.

QUESTION: (1) Refined depB2: depth-sensitive dependency
through comp/prec/rfind' composition, well-founded
(no naive depPV loop on `comp left g`); determination
(value at `pair a t` depends only on prescribed coords);
soundness vs sqbound_20 depB; hitBound2 rootfree-pair
transfer. (2) Frontier solving depth>=2: simultaneous hit
`t <= Phi_pair(cf1,cf2,a,m)` explicit via block descent +
zeroEq systems, succ wraps, disjoint min-form; validate
cf4/L<=3 cases. (3) Integrate Phi vs gadget per depth.
Base HEAD 6745803b (sqbound_22 banked depB length<=1 =>
semantic fstOnly; L<=3 pathpair gap).

DOMAIN CENSUS (per object, never averaged):
- D1 depB2 definition (kernel, this loop): actors arbitrary
  codes, paths `q` (output coordinate) and `p` (input
  coordinate). Currency `depPV2f fuel g q p` /
  `depThroughPVf fuel q f h p` (mutual, fuel-first):
  `pathVal q (eVal g z)` depends on `pathVal p z` —
  succ: `q=[]`→`p=[]`, `q=_::_`→`p in {[true],[false]}`
  (transition-determined); left/right: `p = true::q` resp.
  `false::q`; pair: componentwise on `q` head; comp:
  through-form by recursion on outer code (`left`/`right`
  prepend head, `pair` splits on `q` head, `comp a b`
  pushes `a` through `comp b h` at the **same fuel** —
  the fix for the naive depPV loop on `comp left g`,
  which unfolds to itself: termination by lex measure
  `fuel*(wgt+1)+wgt` resp. `fuel*(wgt f+wgt h+1)+wgt f`,
  `decreasing_by` ring_nf/nlinarith, kernel-checked);
  prec/rfind' dummy-constant `false` (empty-oracle eVal).
  `wgt` = codeSize + compCount measure.
  `depB2 cf p := depPV2f (wgt cf + compCount cf) cf [] p`.
  Computation lemmas (kernel, by simp unfolding — WF defs
  do not kernel-decide): `depB2 (.comp .right .right)
  [false,false] = true`,
  `depB2 (.comp .left (.comp .right .right))
  [false,false,true] = true`.
- D2 determination (kernel): actors straight `cf`, searched
  inputs as `pair a t` or general `z`. Currency
  `depPV2f_and_depThroughPVf_determined` (mutual by fuel
  induction; through part by induction on outer code at
  each fuel step; bounds `wgt g + compCount g + |q| <= fuel`
  resp. `wgt f + wgt h + compCount f + compCount h + |q| + 1
  <= fuel` — symmetric weights close because comp-push
  preserves total weight and the def's comp arm is
  same-fuel; linear-bound analysis in-loop showed
  fuel-decreasing comp arms admit no consistent linear
  bounds, hence the WF same-fuel arm) and corollary
  `eVal_determined_depB2` (equal depB2 coordinates ⇒ equal
  empty values at the canonical fuel
  `wgt cf + compCount cf`). Soundness vs coarse depB:
  depB2 refines depB semantically (determination is the
  soundness statement; depB `length<=1` shadow is
  sqbound_22 D1 — no separate refinement lemma claimed:
  depB2 paths of length<=1 need not literally be depB
  paths at the canonical fuel, determination is the
  usable form).
- D3 true-head transfer + rootfree insufficiency (kernel):
  actors straight `cf` with `depB2 cf p=true -> p` starts
  with `true`. Currency `eVal_indep_of_depB2_truehead`
  (all depB2 coordinates of `pair a t` are coordinates of
  `a`), `hitBound2_of_depB2_truehead` (`Phi=m`), pair
  transfer same-`Phi` either side
  (`hitBound2_pair_depB2_truehead_right/left`) — depth-
  sensitive generalisation of sqbound_19 fstOnly and
  sqbound_22 semantic fstOnly. Counterexample:
  `depB2_comp_left_comp_right_right_rootfree`
  (`depB2 cf [] = depB2 cf [false] = false` by simp
  computation) + `depB2_rootfree_not_indep`
  (`eVal cf (pair 0 0) = 0`, `eVal cf (pair 0 4) = 1` by
  simp/decide computations on literals): plain depB2-
  rootfree does NOT imply t-independence (dependence via
  `[false,false,true]`), correcting the naive analogue of
  sqbound_22's coarse-depB rootfree theorem at depth>=2.
- D4 frontier solving status: depth>=2 simultaneous
  solving for arbitrary straight pairs remains OPEN.
  With depB2 (D1/D2) the frontier equations are now
  statable faithfully: prescribed depth-`D` coordinate
  values must satisfy both components' zeroEq systems
  (sqbound_20 D1) where component dependence is depB2
  (D1). Remaining exact step: choose frontier values
  bounded in `(a,m,code)` satisfying both systems
  (fresh-value prescription at comp nodes meets
  true-start depB2 constraints at fixed `a` — pathCode/
  fstOnly/truehead inners banked; arbitrary straight
  inners open). Disjoint min-form banked (sqbound_21 D2:
  `rfind'_pair_tmCost_le_of_guards` +
  `rfind'_pair_none_of_no_hit`). cf4/L<=3 validations
  banked (sqbound_16/21/22, unchanged).
- D5 comp/prec general status: `H(comp cf cg)` general
  `cg` OPEN (D4 fresh-value prescription; depB2 gives the
  equation form, D2 determination the preservation form).
  `H(prec cf cg)`: straight `cg` rounds banked sqbound_18
  (`precRoundVal`); general `cg` values OPEN.
- D6 Phi vs gadget (CLASSIFICATION VERDICT scope:
  explicit-Phi assembly for named classes; depB2
  determination/preservation forms disclosed): straight
  GAP-PERSISTS ∀k>=4/6 (banked actual tmCost); depth1/cf4
  GAP-PERSISTS (banked); pathpair `L<=3` GAP by no-hit
  (banked sqbound_22); tower bound-form crossing `D>=2`
  only (banked arithmetic, no attainment); D3 pairs inherit
  component Phi. No empty attainment >= gadget; no
  crossing D0. General Phi vs gadget UNKNOWN; exact terms:
  D4 frontier fresh-value solving under depB2.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-22. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `REMAINING_TASKS.md` A1 (done-when as before).
- `lean/SquaredBoundShadow.lean` (edited this loop):
  depB/constB/determination (sqbound_20), depB_length_le_one
  + semantic fstOnly (sqbound_22), fstOnlyB (sqbound_19),
  zeroEq + succ cases (sqbound_20), buildCoord (sqbound_20),
  rfind' pair tmCost bound + none dichotomy (sqbound_21).
- `papers/loop_sqbound_20.md`, `loop_sqbound_21.md`,
  `loop_sqbound_22.md` (frontier term progression).
- Sources not opened this loop: ClockFreePhiShadow text
  beyond sqbound_17/18 inventories; never ABSENT.

VERDICT (per constructor; CLASSIFICATION scope as D6):
- `H(pair)`: explicit banked cases + depB2-truehead transfer
  (D3, same Phi). General frontier `Phi_pair(a,m)`: OPEN
  (D4 exact term). Disjoint min-form banked.
- `H(comp)`: fstOnly/truehead/pathCode inners banked
  (sqbound_19/21/23-D3 forms); general cg OPEN (D5).
- `H(prec)`: straight cg banked; general OPEN (D5).
- `H(rfind')`: abstract triangular banked (sqbound_18);
  pair tmCost transfer banked (sqbound_21).
- Phi vs gadget: GAP-PERSISTS straight/depth1/cf4/L<=3
  (actuals banked); tower bound-form crossing only; general
  UNKNOWN (terms D4/D6). No D0 claimed.
- clockSq1: persistence UNKNOWN. clockSq0: UNKNOWN.
- DERIVED-ABOVE-B0: not earned either clock.
- Native: `sq1K64_table` sole chunk survives (untouched).

Shadow: `lake env lean SquaredBoundShadow.lean` EXIT=0
(serialized; WF depB2 defs + determination included).
#Axiom audit: standard trio for all sqbound_23 additions
(wgt_pos, depB2_comp_right_right,
depB2_comp_left_comp_right_right,
depPV2f_and_depThroughPVf_mono,
depPV2f_and_depThroughPVf_determined, eVal_determined_depB2,
eVal_indep_of_depB2_truehead, hitBound2_of_depB2_truehead,
hitBound2_pair_depB2_truehead_right/left,
depB2_comp_left_comp_right_right_rootfree,
depB2_rootfree_not_indep); Lean.ofReduceBool only via
sq1K64_table. Design/shadow only: no filler existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.
Docs and ledger not updated; sister files untouched.

Closures searched: depB2 fuel-first mutual definition with
same-fuel comp arm + WF lex measures (kernel D1, decreasing
proofs checked); depB2 computation lemmas by simp unfolding
(WF defs do not kernel-decide — measured stuck, simp works);
determination by fuel induction + f-induction for the
through part with symmetric wgt+compCount bounds (kernel
D2; linear-bound impossibility for fuel-decreasing comp
arms found and recorded in-loop); true-head transfer +
rootfree counterexample computations (kernel D3).
Not searched: frontier fresh-value solving under depB2
(D4 term), general comp value-prescription at fixed `a`,
non-straight cg prec values, guard discharge for general
straight pairs at clock reps, native K=64 routes.
