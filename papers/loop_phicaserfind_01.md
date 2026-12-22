# Loop phicaserfind_01: clock-free Phi rfind' case, CONDITIONAL-on-IH

DECIDES: the `rfind'` clause of the clock-free Phi soundness proof
for arbitrary predicate code `cf`, in hypothesis (conditional) form
preferred for integration: assume `cf` is Phi-sound, prove
`.rfind' cf` Phi-sound with the Phi term taken as the sum over the
actual visited inputs.
HOURS: one room, one file (`lean/PhiCaseRfind.lean`, 1031 lines),
replay plus the conditional induction and kernel tests.
PRIOR CASE: ClockFreePhiShadow slices 1-6
(`eval_empty_le_Phi`, `PhiRec_rfindNest_le`, `PhiAux` EBexact rfind'
visited-sum soundness, `stopIdx` machinery replayed there from
BothCollapseShadow loop_15); sqbound_07 triangular stops
(`phiTrip`, `empty_rfind_comp_rfind_prec_eval` in
SquaredBoundShadow).
ANALOGUE: `rfind'` semantics (evaluate `cf` at `pair a m`, stop at
output 0, else recurse at `pair a (m+1)` with one less fuel);
`EBSumOfC` visited-sum splitting (`EBSumOfC_succ_split`, loop_10/15).
LIMIT: no claim beyond the `rfind'` case; no filler existence, no
P vs NP claim, no circuit lower bound. `Phi`-soundness of `cf`
itself is a hypothesis, not proved here for ClockFree's concrete
`Phi` (min of PhiRec/PhiPsi/Bnd); the combined-fuel hypothesis form
is exactly what ClockFree's `PhiAux` satisfies
(`eval_empty_le_PhiAux` + `PhiAux_mono_le`, read-only replay source).

QUESTION (effect term): for arbitrary `cf`, `x`, `F <= G`, under
`hcf : forall x F G, F <= G -> queriesEmpty F cf x <= Phi cf x G`,
show `queriesEmpty F (.rfind' cf) x <= PhiRfindTerm Phi cf x G`,
where `PhiRfindTerm Phi cf x G = sum_{k <= stopIdx cf x G}
Phi cf (pair (fst x) (snd x + k)) G` (failure at `G`: `stopIdx = 0`,
the single `k = 0` term).

DOMAIN CENSUS (per object, never averaged):

- D1 abstract Phi / arbitrary cf: actor `Phi : OCode -> Nat -> Nat ->
  Nat` (code, input, fuel) and arbitrary `cf`; currency empty-oracle
  queries `queriesEmpty F c x = (tmCost empty F c x).2`. Anchors:
  `PhiRfind_sound_of_cf_sound_CONDITIONAL_on_IH` (main,
  combined-fuel IH), `..._promptform_CONDITIONAL_on_IH` (prompt
  same-fuel IH + fuel-monotonicity of Phi, as corollary).
- D2 visited range / stopIdx: actors `stopIdx cf x F` (res - snd on
  success, 0 on failure), `EBSumOfC`; currency term length
  `stopIdx + 1` and fuel-monotonicity. Anchors (replayed from
  ClockFreePhiShadow/BothCollapseShadow):
  `OEvalnQ_succ_persist`, `stopIdx_succ_le`, `stopIdx_mono_le`,
  `stopIdx_of_eval`, `stopIdx_of_none`, `stopIdx_le_sqrt_rfind`
  (here via a short `res*res <= F` fuel induction,
  `rfind_res_mul_self_le`, not the full `query_bound_aux` replay;
  corollary `PhiRfindTerm_le_sqrt_mul`).
- D3 search induction: actors the `rfind'` recursion at decreasing
  fuel, visited inputs `pair a (m+k)`; currency per-step cf queries
  bounded by `Phi cf (pair a m) G` via `hcf` at the step fuel.
  Anchor: the `aux` fuel induction inside the main theorem
  (`qr <= EBSumOfC (Phi cf (pair a (m+k)) G) (res - m)`), closed by
  `stopIdx_mono_le` (`res - m = stopIdx` at eval fuel `<= stopIdx`
  at `G`). Same shape as ClockFree's PhiAux rfind' aux.
- D4 rfindNest test: actors `rfindNest k`, `stopIdx = 0` on the
  empty oracle (replayed `rfindNest_eval_eq`,
  `stopIdx_rfindNest_zero`); currency term collapse + queries.
  Anchors: `PhiRfindTerm_rfindNest` (term = single
  `Phi (rfindNest k) x F`), unconditional PhiQ form
  `queries_rfind'_rfindNest_le_one` (actual queries <= 1, via
  replayed-style `rfindNest_eval_succ_q_le_one` +
  `rfindNest_queries_le_one`), conditional abstract form
  `PhiRfindTerm_rfindNest_le_one_of_Phi_le_one_CONDITIONAL`
  (instantiates with ClockFree's `PhiRec_rfindNest_le` /
  `Phi_le_PhiRec` facts at integration).
- D5 triangular test: actors `cfTri = comp (rfind' (prec right
  query)) right`, `phiTrip`/`phiSum` (sqbound_07 replay, names
  verbatim); currency stop point and visited phiTrip sum.
  Anchors (mini-replay of sqbound_07 composition lemmas, symbolic
  fuel with guard bundles): `prec_rq_eval`,
  `rfind_prec_rq_eval`, `cfTri_eval_of_guards`,
  `rfind_cfTri_eval`, provider `cfTri_eval_small_provider`.
  Instance computed: `a = 2, m = 2`, stops `j = 2..6`
  (phiTrip values 1,1,2,2,0), fuel 500, eval `some (6, 6)`,
  PhiQ term = visited phiTrip sum = 6
  (`test_triangular_eval_small`, `test_triangular_term_eq`,
  `test_triangular_bound_ge_actual`).
- D6 rfind' query test: actor `.rfind' .query` at `pair 0 0`, fuel
  10; currency exactly 1 query. Anchor
  `test_rfind'_query_one_query` (both sides compute to 1, kernel
  simp proof, no decide on evaluator expressions).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 5: the rfind' Phi term is bound as an ordinary
term `PhiRfindTerm` (visited sum over `stopIdx`) before any proof,
with its hypothesis `hcf` explicit, so the conditional theorem is
refusable by exactly that hypothesis at integration. Fig 8: the
induction step was already in the closure (ClockFree PhiAux aux);
the work here is replay + abstraction to arbitrary `Phi`/`cf`, not
a new atom — unreachable-at-budget only for the full sqbound_07
instance (see boundary). Fig 6: `PhiRfindTerm` improves the
ClockFree `PhiAuxStep` rfind' term (same visited sum, but with
`Phi cf` in place of `PhiAuxStep (PhiAux F) F cf`) into the
integratable conditional form.

WORLD (secondary, only sources actually opened this loop):
- `lean/ClockFreePhiShadow.lean` (base, read-only): PhiAux/PhiRec
  rfind' visited-sum soundness template, stopIdx replay source,
  rfindNest facts.
- `lean/BothCollapseShadow.lean` (read-only, cited): stopIdx
  machinery (`stopIdx_le_sqrt_rfind`, EBexact rfind' sums).
- `lean/SquaredBoundShadow.lean` sqbound_07 section (read-only):
  `phiTrip`/`phiSum`, triangular composition lemmas; mini-replayed
  here in specialized form. Its working tree carries sister-room
  modifications; untouched by this room.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

## VERDICT

- Main (kernel): `PhiRfind_sound_of_cf_sound_CONDITIONAL_on_IH` —
  for abstract `Phi`, arbitrary `cf`, combined-fuel IH
  `forall x F G, F <= G -> queriesEmpty F cf x <= Phi cf x G`
  implies `forall x F G, F <= G -> queriesEmpty F (.rfind' cf) x
  <= PhiRfindTerm Phi cf x G`, visited sum over
  `pair (fst x) (snd x + k)`, `k <= stopIdx cf x G`. Failure case:
  queries 0 (single-term range, bound trivial).
- Prompt form (kernel): same-fuel IH + Phi fuel-monotonicity
  implies the one-fuel case
  (`PhiRfind_sound_of_cf_sound_promptform_CONDITIONAL_on_IH`).
- Concrete PhiQ corollary (kernel, unconditional): actual empty
  queries of `.rfind' cf` <= visited sum of actual empty queries
  of `cf` at the same fuel
  (`rfind_queries_le_PhiRfindTerm_PhiQ`).
- Tests (kernel): rfindNest term collapse + PhiQ queries <= 1
  (D4); `rfind' .query` = 1 query (D6); triangular small instance
  eval/term/bound all 6 (D5). No `decide`/`native_decide` on
  evaluator expressions (kernel `decide` does not reduce
  `Nat.unpair`-based expressions; values proved by pair-decomposition
  rewrites and symbolic-fuel lemma replay instead).
- Boundary, stated exactly: (i) `cf` Phi-soundness is assumed, in
  combined-fuel form; discharging it for ClockFree's concrete
  `Phi` (same-fuel soundness is `eval_empty_le_Phi` there;
  fuel-monotonicity of the min is not replayed here) is the
  integration step, not claimed. (ii) The full sqbound_07 instance
  (fuel 3969, 35 steps, 123 queries) is NOT replayed; the
  triangular test is the small instance (start 2, stop 6, 6
  queries) via mini-replayed composition lemmas. The mini-replay
  lemmas are symbolic-fuel, so the full instance is
  unreachable-at-budget (guard discharge for 36 steps), not
  underivable. (iii) `stopIdx_le_sqrt_rfind` replayed via the
  short res^2 induction; the full `query_bound_aux`/`Bnd` replay
  and `PhiAux` itself are not in this file.
- Build: `lake env lean PhiCaseRfind.lean` from `lean/`
  (serialized): EXIT=0. Axiom prints for the main theorem, prompt
  corollary, PhiQ corollary, sqrt bound, nest test, and triangular
  tests: standard trio `[propext, Classical.choice, Quot.sound]`,
  0 sorryAx. Sister files read only; no filler/P=NP claim.

Closures searched: abstract-Phi conditional induction over search
fuel with `stopIdx_mono_le` closing (kernel); prompt-form +
mono corollary (kernel); PhiQ actual-queries instance (kernel);
rfindNest collapse both abstract-conditional and PhiQ-unconditional
(kernel); `rfind' .query` one-query instance (kernel simp);
triangular mini-replay (prec_rq / rfind_prec_rq / comp / outer
search with provider) at the small instance (kernel). Not closed:
discharging `hcf` for ClockFree's concrete min-Phi (integration);
full 36-step sqbound_07 instance replay; any other PhiStep clause.
