# WATSON loop consumedcand_02 - per-point consumed cells closed (after e83f1c00)

DECIDES: if a point `(C, q)` has an explicit empty witness at consumed clock `C`, the cell is NO-GAP (candidate killed at consumed); if `q >= C >= 2` the strict bound below makes it empty-unattainable for every code, and an explicit oracle witness then makes it GAP (per-point toy constructible); the remaining named experiment from consumedcand_01 (bounded-execution spectrum) is discharged by that universal bound, which is complete over all codes by induction on evaluator budget, so no enumeration bound is missing for the points decided here.
HOURS: one room session, held apart from what it tells us.
PRIOR CASE: consumedcand_01 (e83f1c00): bound `queries <= consumed`, padded-loop points `G_n`, obstruction `qAttCons_not_bounded`, per-point toys `consToyBarrier`; item1_11 loop gap `(4,16)`.
ANALOGUE: n/a (formal spectrum question).
LIMIT: verdicts are per named point and per stated cost definition only; the bits-3 oracle range and diagonal points `(C,C)` for `C != 4` oracle side are not classified here.

QUESTION (effect terms): For each remaining per-point consumed cell (C1 `(3,2)`; C2 band `(4,2)`, `(4,3)`, `(4,4)`; C5 at bits 2 including `(2,9)`; C6 branch points; T3 huge-q; T4 exhaustion actions 0), is the point empty-attainable at its consumed clock (NO-GAP, killed), or empty-unattainable with an oracle witness (GAP, toy constructible)? And do the surviving gap points assemble into one finite false-set candidate at consumed grade?

DOMAIN CENSUS (per domain, never averaged):
- D1 strict bound: actors `evalB2` executions at any oracle; currency queries against consumed steps; anchor `evalB2_queries_strict`: `q <= cons` and `q = cons` forces `cons = 1` (every executed internal node charges consumed with no query of its own; prec pays its root charge even though the base code is evaluated twice). Corollary anchor `costFun_empty_ne_diag`: `(C,C)` empty-unattainable for `C >= 2`.
- D2 small empty witnesses: actors explicit codes `pair(query,query)`, `pair(query, rfind'(query))`, `prec(query,query)` at input 1, `prec(query, rfind'(query))` at input 1, `rfind'(zero)`, `rfind'(query)`; currency empty consumed against empty queries; anchor kernel `decide` theorems `consumed_empty_*`.
- D3 dead-branch allotment pumping: actors `prec(cf, padTree s)` at input `pair 0 0` (step code dead at second component 0, size inflates `fuelOf`), `cf = rfind'(query)` (guard queries `m^2`) and `cf = loopCode` (guard queries `m`); currency empty consumed fixed (2 resp. 4) against oracle actions unbounded in `s`; anchor `evalB2_prec_zero_step`, `evalB2_rfind'_query_iter`, `evalB2_loop_iter`, `pow8_bound`, `pow_bound`.
- D4 exhaustion family: actors codes built by strong induction stepping consumed by 2 (`pair c .zero`); currency consumed `C` against queries 0; anchor `exists_code_cons_zero`, `exists_costFun_empty_zero`.
- Order (Fig 3): D1 bound first (decides every `q >= C >= 2` point empty-side), then D2/D3 witnesses, then D4.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 5 :65-66 with Fig 6 :32 and Fig 8 :40-42, as in consumedcand_01 and item1_03-11. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/ConsumedCandidateShadow.lean` at e83f1c00 (this room's file, read and extended this loop): `evalB2_loop_iter`, `evalB2_padTree`, `pow_bound`, `costFun_loop_oracle`, `consToyBarrier` patterns reused below.
- Offline witness search this loop: witnesses were constructed analytically (pair/prec compositions and dead-branch prec wrappers) and verified by kernel `decide` on the closed `costFun` terms (kernel evaluation, standard trio or propext only). No enumeration table was needed: D1 is a universal bound over all codes, proved by budget induction, which replaces the bounded-execution enumeration named in consumedcand_01 for every point with `q >= C >= 2`.
- No external or web sources opened this loop: NOT FOUND here, never ABSENT.

VERDICT per point (consumed clock = empty `evalB2` consumed bits, actions = oracle queries; all statements kernel in `lean/ConsumedCandidateShadow.lean` unless marked banked):

| point | empty side | oracle side | verdict |
|---|---|---|---|
| C1 `(3,2)` | attained: `pair(query,query)` at 0, `(3,2)` (`consumed_empty_3_2`) | n/a needed | NO-GAP (killed at consumed) |
| C2 `(4,2)` | attained: `pair(query, rfind'(query))` at 0 (`consumed_empty_4_2`) | n/a needed | NO-GAP |
| C2 `(4,3)` | attained: `prec(query,query)` at input 1 (`consumed_empty_4_3`; consumed 4, queries 3 via double-counted base) | n/a needed | NO-GAP |
| C2 `(4,4)` | unattainable for all codes: strict bound `q = cons = 4` forces `cons = 1` (`costFun_empty_ne_diag`) | attained: loop threshold 3, `(4,4)` (`consumed_4_4_gap`, banked `costFun_loop_oracle`) | GAP |
| C2 `(4,5)` | unattainable (`q > bits`, consumedcand_01) | attained: loop threshold 4 (banked) | GAP (reaffirmed) |
| C5 `(2,9)` | unattainable (`q > bits`) | attained: `prec(rfind'(query), padTree 8)` at 0 under threshold `v < 64`, `(2,9)` (`consumed_2_9_gap`) | GAP |
| bits 2 range | empty actions exactly `{0, 1}`: `q < 2` by strict bound (`cons != 1`), both attained (`consumed_empty_2_0`, `consumed_empty_2_1`) | oracle actions all of Nat: `(2, t+1)` for every `t` (`costFun_precWrap_oracle`), plus `(2,0)` via empty oracle | empty `{0,1}`, oracle unbounded |
| C6 branch points `(4,3)` and `(5,3)` | `(4,3)` attained (above); `(5,3)` attained: `prec(query, rfind'(query))` at input 1 (`consumed_empty_5_3`) | branchCode itself is loopCode: empty `(4,1)`, oracle `(4,t+1)` banked | NO-GAP at both readings of the branch point |
| bits 4 range | empty actions subset of `{0,1,2,3}` (strict bound); all attained: 0 by D4 at `C=4`, 1 by loopCode empty, 2 and 3 above | oracle actions every `q >= 1`: `(4, t+1)` for every `t` (`costFun_precWrapLoop_oracle`), 0 via empty oracle | empty `{0,1,2,3}`, oracle unbounded |
| T3 huge-q, taken as `(4,100)` | unattainable (`q > bits`) | attained: prec-wrapped loop at threshold 99 (`consumed_T3_gap`) | GAP per point (uniform form obstructed, consumedcand_01) |
| T4 exhaustion `(C,0)` | attained for every `C >= 1`: odd/even families by strong induction (`exists_costFun_empty_zero`) | n/a needed | NO-GAP for all `C >= 1` |

Completeness note (the named experiment discharged): for `q >= C >= 2` the empty side is decided for ALL codes by `evalB2_queries_strict` (budget induction, no enumeration, no missing bound). For `q < C` points above, explicit kernel witnesses decide attainability. No point in the table remains UNKNOWN. Not classified here (no cell asked): bits-3 oracle range, oracle side of diagonal points `(C,C)` for `C != 2, 4`, and consumed spectra at `C >= 6` beyond the D4 row and the banked padded points.

ASSEMBLY (finite false-set candidate): the surviving gap points assemble at TOY grade. Kernel `consToyBarrierMulti` singling `{(0,1), (2,9), (4,4), (4,16)}`: universal holds by clock positivity (`(0,1)`), the bound (`(2,9)`, `(4,16)`) and the strict bound (`(4,4)`); breakRel by loop threshold 15 attaining `(4,16)`; bounded violators `N = 21`; alg field stipulated value-2 override at the loop pair (TOY). Assembly obstruction, named precisely: (i) the uniform/infinite assembly (false at every gap point) is KILL by `qAttCons_not_bounded` (consumedcand_01, boundedViolators); (ii) a machine-grounded `breakAlg` at consumed grade is NOT built: `evalB2`'s oracle is Bool-valued, so value-2 algebraic answers are invisible to the consumed evaluator, and an algebraic consumed evaluator (Int oracle counted clause-by-clause like `evalB2`, the consumed analogue of `AEvalnQ`) would be needed. That is a named missing construction, not an impossibility theorem. So: finite false-set + stipulated alg = complete toy candidate (kernel); uniform = obstructed (kernel); grounded alg = open named experiment.

CELL VERDICTS for the item1 room to fold into `matrix.md` CONSUMED column (not edited here), replacing the consumedcand_01 UNKNOWNs: C1 `(3,2)` NO-GAP; C2 band `(4,2)` NO-GAP, `(4,3)` NO-GAP, `(4,4)` GAP, `(4,5)` GAP (banked); C5 `(2,9)` GAP (empty by bound, oracle by prec-wrap; bits-2 empty actions exactly `{0,1}`, oracle unbounded); C6 branch `(4,3)`/`(5,3)` NO-GAP; T3 huge-q GAP per point, uniform KILL by obstruction; T4 `(C,0)` NO-GAP for all `C >= 1`. Finite assembly toy at `{(0,1),(2,9),(4,4),(4,16)}` kernel (`consToyBarrierMulti`), labelled TOY (alg stipulated).

LEAN RECORD: `lean/ConsumedCandidateShadow.lean` extended this loop (companion sections appended; sister files untouched, `CandidateAttainShadow.lean` shows as modified by the item1 room only). Exact check from `lean/`: `lake env lean ConsumedCandidateShadow.lean` EXIT=0. Axioms: standard trio everywhere new (`consumed_empty_*` witnesses: propext only); the two disclosed native tables from consumedcand_01 unchanged (`clock5_empty_no4`, `clock5_mask_no5`, `Lean.ofReduceBool` ax). 0 `sorryAx`. No filler existence claimed (toys labelled, alg stipulations named), no P=NP or P!=NP claim, no circuit lower bound.
