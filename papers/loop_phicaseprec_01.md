# WATSON loop phicaseprec_01 - clock-free Phi prec case (kernel): snd-gated prec term (cf copies + actual-round cg sum + prev term) is sound for arbitrary cf cg by fuel induction generalizing x + code IH; precChain <= 1 at snd=0, t*(q+1)+q shapes PhiP-bounded, depth-3 guard-maximal bound-form recorded. Prec case ONLY.

QUESTION: Prove the clock-free Phi prec case in `lean/PhiCasePrec.lean`
(import `SlotIIAtom` only, definitions replayed from the read-only
sisters `lean/ClockFreePhiShadow.lean` and `lean/BothCollapseShadow.lean`
with attribution): for arbitrary `cf cg`, empty-oracle queries of
`.prec cf cg` are bounded by `PhiP F (.prec cf cg) x`, with the prec
term = `snd x + 1` cf copies over the actual rounds + cg terms at the
actual round inputs + the snd-gated prev-fuel prec term (0 at
`snd x = 0`, loop_collapse_14 `EBT2Step` form). No claim beyond the
prec case.

CENSUS:
- Banked PhiStep prec clause (`ClockFreePhiShadow` lines 2572-2578):
  `if snd = 0 then PhiStep prev F cf fst else (snd+1) * PhiStep prev F cf fst
  + EBSumOfC (fun j => PhiStep prev F cg (pair fst (pair j (out0Val (.prec cf cg)
  (pair fst j) F)))) (snd-1) + prev (.prec cf cg) (pair fst (snd-1))`
  (loop_collapse_11 `EBexact2Step` with loop_collapse_14/15 gating;
  `EBT2Step` lines 8385-8388 in `BothCollapseShadow` has the same
  gating with a uniform `snd * PsiU2 cg` cap in place of the
  actual-sequence sum). Kept verbatim: the `(snd+1)` cf copies absorb
  every level's `cf a` evaluation, the cg sum contains the actual
  top-round input `pair a (pair m i_m)` (summand at index `m` in the
  succ unfolding), and the prev term absorbs all lower rounds. NO
  correction to the prec clause was needed.
- `OEvalnQ` prec clause (`SlotIIAtom` lines 533-540): at fuel `F+1`,
  guard `pair a m ≤ F`; `m = 0`: one `cf a` evaluation; `m+1`: `cf a`,
  recursive prec at fuel `F` on `pair a m`, `cg` at
  `pair a (pair m i)` at fuel `F+1`.
- Guard on successful trajectories: cg guard `pair a (pair m i) ≤ F`
  gives `i * i ≤ F` (so `i ≤ sqrt F`) and `(m*m)*(m*m) ≤ F` (so
  `m ≤ sqrt (sqrt F) + 1`) — replayed `prec_iter_le` shape.
- Induction shape: fuel induction on `F` generalizing the input
  (prev term at fuel `F` by fuel IH; `cf`/`cg` at fuel `F+1` by code
  IH) — the prec snd-chain pattern (loop_collapse_17/18 `PsiU3m2`
  with its `hK` bound, in the loop_collapse_11 auxiliary form
  `∀ F, ∀ G ≤ F, ...` banked as `eval_empty_le_PhiRec_aux`).
- One deliberate deviation, recorded in the file header: the `rfind'`
  clause is the same-step sum over `stopIdx` of the `cf` step terms,
  NOT the banked `PhiAuxStep (PhiAux F)` double recursion. Soundness
  via a fuel-`G` auxiliary inside the rfind' case, lifting the `cf`
  call to fuel `F+1` by succ-persistence (`OEvalnQ_persist_le`,
  replayed). This touches only the induction vehicle, not the prec
  clause. Sibling rooms own the rfind'/pair/comp cases directly.

RESULTS (all kernel, `lake env lean lean/PhiCasePrec.lean` EXIT=0,
0 `sorryAx`, axioms printed for the eight main theorems — standard
trio `[propext, Classical.choice, Quot.sound]` everywhere):
- `prec_eval_le_PhiP` (MAIN): for all `cf cg x F y q`,
  `OEvalnQ (fun _ => false) F (.prec cf cg) x = some (y,q)` implies
  `q ≤ PhiP F (.prec cf cg) x`. Vehicle: `eval_empty_le_PhiP_aux`
  (full-code form needed to bound arbitrary `cf`/`cg` subcalls).
- `prec_queries_le_PhiP`: unconditional tmCost form,
  `(tmCost (fun _ => false) F (.prec cf cg) x).2 ≤ PhiP F (.prec cf cg) x`.
- `PhiP_prec_eq` / `PhiP_prec_snd0` / `PhiP_prec_succ_form`: the prec
  term unfolded (snd-gated prev; `(m+2)` cf copies + actual-round cg
  sum to `m` + prev term at `pair a m`).
- `prec_success_rounds_le_sqrt`: successful prec at fuel `F+1` on
  `pair a (m+1)` gives previous-round value `i ≤ sqrt F` and
  `m ≤ sqrt (sqrt F) + 1`.
- Tests: `PhiP_precChain_zero` (`PhiP F (precChain d) 0 ≤ 1`);
  `prec_cf_query_phiP_bound` — on every sqbound_16 instance
  (`prec_cf_query_empty` replayed, sqbound_07 `prec_right_query_empty`
  generalized), the actual query count (`q` at `t=0`,
  `t*(q+1)+q` at `t≥1`) is `≤ PhiP`; `prec_right_query_phiP_bound`
  (cf = `.right` instance, queries `t`); concrete kernel checks
  `prec_query_query_eval_t2/t3` (fuel 40/200, queries 5/7, PhiP-bound
  by the main theorem; proved via the shape theorem, since
  `OEvalnQ` in equation-compiler form does not kernel-reduce under
  `decide` — attempted, failed, replaced and recorded);
  `depth3_phiP_guardmax` — depth-3 family
  `prec (rfind' (pair (subFrom T) (prec succ (queryTree 3)))) query`
  at guard-maximal fuel `codeSize (depth3Code T) = 2T²+8T+16`,
  snd-0 input `pair a 0`: `PhiP` equals definitionally the single
  rfind' step term at `a` (bound-form value recorded; NO attainment
  claim).

VERDICT PER SUBCASE:
- prec, snd = 0: CLOSED (`PhiP_prec_snd0` + single cf IH; prev term
  absent by gating, matching prec-at-0 semantics).
- prec, snd ≥ 1: CLOSED (`prec_eval_le_PhiP`; cf copies + actual cg
  summand + prev term, fuel IH at `F`, code IH at `F+1`).
- prec, tmCost/queries form: CLOSED (`prec_queries_le_PhiP`).
- prec trajectory guard (`i ≤ sqrt F`, `m ≤ sqrt(sqrt F)+1`): CLOSED
  (`prec_success_rounds_le_sqrt`).
- precChain at input 0: CLOSED, `≤ 1` (`PhiP_precChain_zero`).
- sqbound_16/07 query shapes `t*(q+1)+q`: CLOSED as PhiP upper
  bounds on all instances satisfying the shape hypotheses, plus the
  `.right` instance and two concrete fuel instances.
- depth-3 family at guard-maximal params: bound-form RECORDED
  (`depth3_phiP_guardmax`, definitional snd-0 unfolding); attainment
  NOT claimed and not checked.
- Other constructors: present only as the full-code induction
  vehicle (`eval_empty_le_PhiP_aux`); their own case rooms are
  siblings (phicasepair/phicasecomp/phicaserfind). No claim beyond
  the prec case is made here.

TETHER lines (triangulation, sqbound_01-16 / phicasepair_01 form):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
  (the banked EBexact2/EBT2 prec machinery already returns the
  trajectory bound; this room improves it by one constructor clause
  under clock-free PhiP, nothing rebuilt)
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
  (the snd-gated prec term was already in the closure; the work was
  the fuel/code IH search that closes over it, not a new atom)
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else."
  (the sought shape `q ≤ PhiP F (.prec cf cg) x` written as an
  ordinary term over the banked prec clause, bound by the IH forms)
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in sqbound_01-16. TRIANGULATED.

BUILD: standalone `lake env lean lean/PhiCasePrec.lean`, EXIT=0,
0 sorryAx (axioms printed at file end: standard trio on all eight
checked theorems). Serialized build only (checked no lean/lake
process was running immediately before each build attempt; sister
builds were waited out, not contended).
