# Item 1 filler candidates (design/shadow grade only)

Room: Item 1 of the slot (ii) atom. Every candidate below is a design
sketch against the fixed form in `lean/SlotIIAtom.lean`. No candidate
is claimed to exist as a filler. No P=NP or P!=NP claim, and no circuit
lower bound, is made anywhere in this file. Algorithmic-method and
algebraic-geometry names below are design inputs and metaphors only.

## Common form (TM grade)

`TMBarrierSlot` extends `TMCodeSlot`. Every field, with the role a
candidate must fill:

| field | requirement |
|---|---|
| `fuel` | one fixed `Nat`, the clock for all code/input pairs |
| `oracleCost` | forced by `tm_consistent`: `oracleCost O p = tmCost (fun n => O (OCode.query, n)) fuel p.1 p.2` |
| `algCost` | free except `costA_bool`: bool-embedded algebraic access equals `oracleCost` |
| `Qb` | `Cost -> Bool`, statable from the cost pair alone, no slot (i) reference |
| `f` | fixed cost, `Qb f = false`, `bits f <= 1`, `actions f <= 1`, `f != (0,0)` |
| `universalProofTM` | for all `p`, `Qb (oracleCost (fun _ => false) p) = true` |
| `two_codes`, `cost_nonconstant` | two distinct codes; empty-oracle cost nonconstant |
| `breakRel` | some Boolean oracle and code with `Qb (oracleCost O p) = false` |
| `breakAlg` | some `Int` oracle agreeing with the empty Boolean oracle on values 0/1, with `Qb (algCost Atild p) = false` |
| `boundedViolators` | some `N` with `Qb c = true` whenever `bits c + actions c >= N` |

Two consequences of `tmCost` drive every test below:

1. Every TM cost is `(fuel, q)` for some query count `q`, success or
   fuel exhaustion (`none` gives `q = 0`).
2. Pump lemma (kernel-checked in `lean/CandidateShadow.lean` as
   `pump_tmCost`): for `fuel >= 1` and every `q`, the unconditional
   pair-of-queries code `pumpCode q` on input 0 has empty-oracle cost
   `(fuel, q)`. So the empty-oracle spectrum at fixed fuel is the whole
   vertical line `{fuel} x Nat`, and `universalProofTM` forces
   `Qb (fuel, q) = true` for all `q`, contradicting `breakRel`.
   At `fuel = 0` every cost is `(0,0)`, contradicting
   `cost_nonconstant`. Hence `no_tmBarrierSlot : not Nonempty
   TMBarrierSlot` (kernel-checked, 0 `sorryAx`).

The necessity bounds from SlotIIAtom section 24 and `BarrierFree.summary`
are also checked per candidate: `not_large`, `not_of_alg_factorization`,
`not_of_costO_oracle_independent`, `not_of_isNaturalTM`, plus genuine
oracle dependence of both costs. All of them follow once
`BarrierFree` data exists, and all of them are moot if `breakRel`
contradicts `universalProofTM`, which is the pump failure.

Checker obligation: `TMConstructivePoly` asks for an `OCode` checker
deciding `Qb` within a polynomial fuel bound in `c.1 + c.2`. Every
candidate here has a finite false set (forced by `boundedViolators`),
so a finite-table checker is plausible on paper; the exact `OCode`
and polynomial are named UNKNOWN below where relevant. Note the checker
decides `Qb` only. It does not compute `oracleCost`.

The algebraic evaluator (`AEvalnQ`, an `Int`-oracle analogue of
`OEvalnQ` whose query branch can sense values outside `{0,1}`) is not
in the tree. Candidates use it as a named design component:
`algCost At p = (fuel, q_AE)` on success, `(fuel, 0)` on failure, where
`q_AE` counts queries of the `Int` evaluation. On bool-embedded inputs
(values in `{0,1}`) `AEvalnQ` coincides with `OEvalnQ` clause by
clause, which is exactly the `costA_bool` field. Constructing `AEvalnQ`
in Lean is a named UNKNOWN, not assumed proved.

## Candidate C1: counting/compression spectrum

- `fuel = 3`; `oracleCost` forced by `tm_consistent`;
  `algCost` via `AEvalnQ` with one extra-query branch on value 2.
- `Qb c = false` iff `c = (1,0)` or `c = (3,2)`; `true` otherwise.
  Compression story (design input only): `(3,2)` is the single
  unreachable-at-budget point. The story adds nothing formal.
- `f = (1,0)`. Universal strategy (intended): empty-oracle query
  counts avoid 2, so only `(3,0)` and `(3,1)` occur and both pass.
- BreakRel intended: an oracle/code pair reaching `(3,2)`.

Tests: universal FAIL (pump lemma at `q = 2`: `pumpCode 2` at the empty
oracle already costs `(3,2)`). `breakRel` alone PASS (any oracle, the
same pump code reaches `(3,2)`), but jointly inconsistent with
universal. `breakAlg` PASS on paper given `AEvalnQ` (constant-2 oracle
triggers the extra-query branch, agreement vacuous). Bounded
violators PASS with `N = 6` (false sums 1 and 5). `f` cheap, nonzero,
not in empty range PASS given universal at `(3,0),(3,1)` only, moot
after the universal FAIL. Two codes and nonconstant cost PASS (`q=0`
vs `q=1` pump codes). Checker: finite false set, exact `OCode` and
polynomial UNKNOWN (deciding lemma: exhibit a Mathlib code deciding
equality to two fixed pairs, then `TMConstructive.of_code`). Verdict:
KILL. Cause: pump spectrum saturation at `(3,2)`.

## Candidate C2: algorithmic-method shape (design input only)

- `fuel = 4`; `oracleCost` forced; `algCost` via `AEvalnQ` (value-2
  branch adds queries).
- First version: `Qb c = false` iff `c = (0,1)` or (`c.1 = 4` and
  `c.2 >= 2`). Bounded violators FAIL for this version: falsity at
  arbitrarily large `c.2` makes the property large, and
  `not_natural_of_bounded_violators` / `BarrierFree.not_large` kill it.
- Tinker: bound the false band, `2 <= c.2 <= 5`. Bounded violators
  then PASS with `N = 10`. `f = (0,1)`.
- Universal strategy (intended, from the algorithmic method being
  mimicked as a shape only): every empty-oracle algorithm is sped up
  below 2 queries at clock 4. No runtime claim is made here.

Tests: universal FAIL (pump codes at `q = 2,3,4,5` attain every false
point at the empty oracle). `breakRel` alone PASS (pump code, any
oracle), jointly inconsistent. `breakAlg` PASS on paper given
`AEvalnQ`. Not-large PASS after tinkering. Checker finite-table,
UNKNOWN exact code as in C1. Structural note: the method content
itself (a diagonalizer, a speedup) cannot be encoded in
`Qb : Cost -> Bool`; only the cost spectrum is visible to the form,
and the spectrum is saturated by pump codes that are not method
instances at all. Verdict: KILL. Causes: pump saturation, and
method-invisibility at this grade.

## Candidate C3: self-reference/diagonal

- `fuel = 5`; `oracleCost` forced; `algCost` via `AEvalnQ`.
- Design: a fixed code `D` and an oracle `O_D` read off `D`'s own
  query trace, with `Qb` false at `(5, q*)` where `q*` is `D`'s query
  count under `O_D`, plus `f = (1,1)`.

Tests: statability FAIL as designed. `Qb` sees only the cost pair, so
the self-reference must collapse to a concrete numeral `q*`; there is
no field that can see code identity. UNKNOWN named: an OCode-grade
recursion theorem for query traces (deciding experiment: formalise a
fixed point for the trace function of `OEvalnQ`, or show the fuel
guard `n <= k` blocks it). Even granting that, universal FAIL by the
pump lemma at the numeral `q*`. `breakAlg` PASS on paper given
`AEvalnQ`. Bounded: `N = 7 + q*` once `q*` is a numeral, PASS.
Checker finite-table UNKNOWN. Verdict: KILL. Causes: statability
collapse to a numeral, then pump saturation.

## Candidate C4: algebraic-geometry-flavoured (label only)

- `fuel = 6`; `oracleCost` forced; `algCost` via `AEvalnQ` where the
  value-2 branch is the "border" branch adding queries up to 7.
- `Qb c = false` iff `c = (1,0)` or `c = (6,7)`. `f = (1,0)`.
  The geometric name is a metaphor for the extra-query branch; no
  algebraic structure enters any field.

Tests: universal FAIL (pump at `q = 7`). `breakAlg` PASS on paper
given `AEvalnQ` (constant-2 oracle, agreement vacuous, cost `(6,7)`).
`breakRel` alone PASS, jointly inconsistent. Bounded PASS with
`N = 14`. Checker finite-table UNKNOWN. Necessity bounds: algebraic
non-factoring holds by the value-2 branch design, but moot. Verdict:
KILL. Cause: pump saturation at `(6,7)`; flavour invisible to the form.

## Candidate C5: oracle-separation transplant (BGS shape)

- `fuel = 2`; `oracleCost` forced; `algCost` via `AEvalnQ`.
- `Qb c = false` iff `c = (1,0)` or `c = (2,9)`. `f = (1,0)`.
  Intended `breakRel`: a diagonal oracle that stops a search loop
  after exactly 9 queries, giving `(2,9)`.

Tests: universal FAIL (pump at `q = 9` at the empty oracle). The
diagonal content of the oracle is invisible to `tmCost`, which counts
queries only. Bounded PASS with `N = 12`. `breakAlg` PASS on paper
given `AEvalnQ`. Checker finite-table UNKNOWN. Verdict: KILL.
Cause: pump saturation; oracle identity invisible to the cost.

## Tinkers after the first kills

- T1 fuel 0: every cost `(0,0)`; `cost_nonconstant` FAIL. KILL.
- T2 restrict `Alg` to exclude pump codes: not available. `TMCodeSlot`
  fixes `Alg = OCode x Nat` in both `tm_consistent` and
  `universalProofTM`. A restriction is a form repair (R1 below), not
  a candidate.
- T3 larger fuel, or false point at huge `q`: pump lemma is for all
  `fuel >= 1` and all `q` (code size grows, code size is unbounded in
  `Alg`). KILL.
- T4 false point reached only on fuel exhaustion: exhaustion costs
  `(fuel, 0)`, attained at the empty oracle by the zero code. KILL.
- T5 move to behaviour grade (`CodeBarrierSlot`, free `oracleCost`):
  an explicit engineered inhabitant is kernel-checked in the shadow
  (`engineeredCodeBarrierSlot`). It passes every `CodeBarrierSlot`
  field, but its `oracleCost` is stipulated, not machine-computed:
  `tm_consistent` FAIL, no TM evaluator, no PPT reading. Verdict:
  KILL as a filler candidate; KEEP as evidence that the behaviour
  grade alone is too weak and that `tm_consistent` with a single
  global fuel is the load-bearing joint (and, as shown, too strong).
- T6 form repairs (not candidates in the current form):
  - R1 per-code clock: replace the single `fuel` field by a clock
    `B : OCode x Nat -> Nat` (for example code size plus input plus
    1), cost `(B p, q)`. Pump code for `q` then has a larger clock, so
    the spectrum is no longer a vertical line. The spectrum-gap
    question becomes real and UNKNOWN. Deciding experiment: exhaustive
    small-clock spectrum computation in Lean (`#eval` over bounded
    code size) for the empty spectrum versus oracle spectra at fixed
    bits coordinate.
  - R2 TM2 grade (sister room A territory): cost from `tmStepQ`
    steps and queries, where pumping queries also raises steps.
    UNKNOWN spectrum question, same deciding experiment shape.
  - R3 clocked subclass: restrict `Alg` to codes clocked within a
    polynomial of input size with code size bounded likewise. Pump
    codes for large `q` then need large inputs, moving the bits
    coordinate. UNKNOWN.

## Survivors

None at TM grade. The single sharpest surviving direction is the
repaired-form spectrum question R1/R2/R3: with a per-code or
per-input clock, is some oracle-attainable cost absent from the
empty-oracle spectrum at the same bits coordinate? That question is
open, is not a candidate in the current form, and is decided by the
named spectrum computation, not by further Q invention. Q invention
is finished at this grade: the pump lemma shows no `Qb` choice helps.
