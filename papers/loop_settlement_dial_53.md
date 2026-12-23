# Loop settlement_dial_53: the CORRECT (MIXED) instrument for the Live-Literal core — built, exact, and S1–S6 re-run on it; S5 focus: does the batching primitive admit a sub-budget fold?

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object
(Tier B governs settlement). **Python-first** per user rule (exact filters kill
candidates in seconds; Lean only for survivors). **Records + python only**;
scripts in temp (`…\Temp\opencode\dial53\`, **uncommitted**). **No Lean build;
`lean/*.lean` NOT touched** (sister settlement-dial session owns
`lean/SettlementDialShadow.lean`; its uncommitted edit + untracked
`lean/FrontierB3bShadow.olean` / `lean/buildlog.txt` present throughout,
untouched). **No P=NP/P!=NP claim**, no TC0 claim.

HEAD check: start **`172e2e98`** (`papers tier3_loop_cycle04`). **dial_52
`cda261d9` and cycle05 `4c4d8a82` landed mid-room** (moment/tail axis CLOSED
definitively; route ledger = moment/tail CLOSED, **literal/big LIVE** =
dial_51→53). Finish HEAD **`4c4d8a82`**. This room is the cycle-05 build-out
named in `tier3_loop_cycle04.md` §"Build-out": *build the correct instrument and
re-run the Live-Literal sub-claims on it.*

---

## HONEST FRAMING (stated up front)

`dial_51` proved the dial_48/49 **death families are DEGENERATE** for the
literal/big split (all-big: `R_lit=0`; or all-literal: `R_big=0`; none mixed),
so they **cannot adjudicate** Nag's Live-Literal Lemma (Open Problem 8.2 of
`10.5281/zenodo.22382524`). This room **builds the correct instrument** — a
genuinely **mixed** family of thin high-multiplicity supports (`f_i=4`, `m=n^c`,
`~W/n` gates per live variable, symmetric top) — and re-runs S1–S6 on it, with
the focus on S5 (the advice-budget / batching primitive).

Two findings are forced by the exact tests and were **not** known before:

1. **S5 closes on *some* mixed structures and fails on others, and the
   discriminator is structural, not parametric.** For the *complete* support-4
   family (all 4-subsets) and for product/grid structures the literal-coefficient
   vector `Δ(z)` is (near-)rank-1 and its fold cost is `O(log n)` ⇒ **S5 closes**.
   For Nag's *regular cyclic OR family* (Remark 5.1, the extremal family) `Δ(z)`
   is a genuine `k`-dimensional vector whose image is exponentially large
   (`2^{Θ(n)}`) ⇒ the best fold still costs `Θ(k log n)`-type advice ⇒ **S5
   fails**, exactly where dial_51 located the obstruction.
2. **Nag's range bound `k log₂R_lit` is loose but only by a constant factor on
   the OR family.** The true fold cost is `log₂D` (`D` = `#distinct Δ(z)`); on
   the OR family the fold saves `≈3×` over the range bound, which is far short of
   the `k−σ log n` budget; the gap **grows** with `n`.

---

## §1. THE NEW INSTRUMENT (exact)

**Instrument `MIX(c, structure, gate)`.** `n` variables; `m = n^c` bottom gates
(`c ∈ {2, 2.5, 3}`), each a **support-4 gate** — `OR₄` or `Maj₄` (thin
threshold `≥2`); the supports are arranged by an **overlap structure**:

| structure | supports | gates/live-var | `D=#distinct Δ(z)` |
|---|---|---|---|
| `all4` | all 4-subsets, `m=C(n,4)` | `~C(n,4)·4/n` | `≤ n` (**rank-1**) |
| `cyc` (**Nag Rmk 5.1**) | `q=n²/4` full cyclic orbits, `m=qn=n³/4` | `4q=W/n` | `2^{Θ(n)}` |
| `grid` | product of 4 blocks of size `n/4`, `m=(n/4)⁴` | `(n/4)³` | `≤ (n/4)³` |
| `rand` | `m=n^c` random 4-subsets | `4m/n` | `~2^{n-k}` |
| `disjoint` | disjoint 4-blocks (low-overlap contrast) | `≤1` | `1` |

Each live variable sits in `~W/n = 4m/n` gates (**high multiplicity**);
`R_lit = m·E[lit]/k = Θ(W/n) = Θ(n^{c-1})` (**thin, `f_i=4`**). Top gate =
**symmetric (Maj/threshold) over the count**. This is the **depth-2 restriction
core** that Nag's Open Problem 8.2 is about (the "depth-3" track label refers to
the top gate being the middle layer of the depth-3 circuit). Restriction model =
dial_48 Poissonised (live w.p. `k/n`; fixed0/fixed1 each `(n-k)/(2n)`; per-var
weight live `=2k`, fixed `=n-k`, total `(2n)^n`), identical to dial_51.

**Mixedness (the property the death families lacked).** Both literal and big
gates occur in nontrivial numbers at every `n∈{30,40,60,80}`:

| family | `E[#literal]` n=80,k=1 / k=3 / k=5 | `E[#big]` n=80,k=1 / k=3 / k=5 | mixed |
|---|---|---|---|
| `ORfam_cyc` | 770.4 / 2140.0 / 3295.9 | 29.75 / 263.38 / 719.73 | **yes** |
| `Maj4_c3` | 9244.5 / 25680.0 / 39550.8 | 355.02 / 3106.52 / 8386.72 | **yes** |
| `ORfam_c3` | 3081.5 / 8560.0 / 13183.6 | 119.01 / 1053.51 / 2878.91 | **yes** |

(Contrast dial_51: `repMaj` all-big `R_lit=0`; `ident`/`thrshift` all-literal
`R_big=0`.) So the instrument **really is mixed**, unlike every death family.

**Brute validation.** The per-gate split (nonconst / big / literal) is
re-derived exactly and validated against full `3^n` enumeration of the
restriction model: `or4` and `maj4`, `n∈{9,10,11,12}`, `k∈{1,2,3}` ⇒
**max |diff| = 0.00e+00** (24 cells). (dial_51 validated the same model at
diff 0 on the death families; the mixed instrument re-uses it unchanged.)

---

## §2. S1–S6 RE-RUN ON THE MIXED INSTRUMENT (n=30,40,60,80, exact)

Harness: `dial53/dial53.py` (+`dial53_results.json`), exact `Fraction`
arithmetic. Representative rows (`k=3`, and the dial_51 comparison family):

| family | n | `R_lit` | `c_glob` | S1 | adv_naive | budget `k−log₂n` | **S5 gap** |
|---|---|---|---|---|---|---|---|
| `ORfam_cyc` | 30 | 82.0 | 0.111 | ✓ | 22.10 | −1.91 | **+24.01** |
| `ORfam_cyc` | 80 | 713.3 | 0.071 | ✓ | 31.44 | −3.32 | **+34.76** |
| `ORfam_cyc` | 80 (k=9) | 559.2 | 0.117 | ✓ | 91.16 | +2.68 | **+88.48** |
| `Maj4_c3` | 80 | 8560.0 | 0.209 | ✓ | 42.19 | −3.32 | **+45.51** |
| `Maj4_c3` | 80 (k=9) | 6710.8 | 0.332 | ✓ | 123.41 | +2.68 | **+120.73** |
| `ORfam_c3` | 80 | 2853.3 | 0.071 | ✓ | 37.44 | −3.32 | **+40.76** |

### 2.1 Sub-claim verdict table

| id | sub-claim | test on the mixed instrument | verdict |
|---|---|---|---|
| **S1** | touching union bound | `E[touched] ≤ Σmin(1,kf/n) ≤ kW/n`, exact | **HOLDS** (all 4 families × 4 n × k; brute diff 0) |
| **S2** | zero-bad-columns selection | `#{touched}` is column-independent by definition ⇒ `I₀` with `≤kW/n`; every column `≤kW/n` non-constant | **HOLDS** (structural) |
| **S3** | big-gate rarity `E[big] ≤ c k^{1.5}W/n^{1.5}` | minimal constant over the whole grid | **HOLDS**, `c=1` suffices (`c_global_max=0.3785`, `c_pergate_max=0.5547`, `c_T3_max=0.3090`) |
| **S4** | literal-only knapsack `O(kR_lit)` | exact model counting per column in `2^{n-k}poly` | **HOLDS** (structural; Nag §8 fact 1) |
| **S5** | advice budget `k log₂R_lit ≤ k−σ log n` | naive gap `+24…+121` bits on the OR family; fold gap `+10…+19` bits (§3) | **FAILS on the OR family; CLOSES on `all4`/`grid`** |
| **S6** | exponent `3→3.5 = √(n/k)` | master inequality arithmetic; caps `W≤(n/k)³` vs `W≤(n/k)^{3.5}` | **HOLDS** (conditional implication; ratio `√(n/k)`, e.g. `n=80,k=3`: `×5.16`) |

**S1–S4 and S6 hold exactly at `f_i=4`** — no break of the scaffolding at thin
fan-in. The instrument **moves the failure entirely into S5**, as intended.
(S3's constants are *tighter* than dial_51's death-family grid: `c=1` suffices
with measured sup `0.38`.)

---

## §3. S5 FOCUS — the batching primitive: exact advice cost vs budget

The literal data is `Δ(z)=(Δ_j(z))_{j∈I}`, `Δ_j(z)=Σ_{i∋j}E_i(z)` (signed
incidence sum; `|Δ_j|≤R_lit`). Nag's accounting fact: the row-selection primitive
"caps per-column advice at `k−σ log n` bits, while `Δ(z)∈[R]^k` carries
`k log R` bits". We test whether the **mixed structure admits a sub-budget fold**,
by measuring the **exact** advice cost of concrete batching constructions.
Harness: `dial53/fold53.py`, `extend.py`, `extend2.py`, `extend3.py` — exact by
**subset-sum (zeta) transform over all `2^{n-k}` columns** (no sampling for the
decisive small-`n` results).

**Constructions.** (A) *naive/range*: `k log₂(2R+1)`. (B) *group columns by
`Δ(z)` value*: `log₂D`, `D=#distinct Δ(z)`. (C) *coordinate-wise grouping*:
`Σ_j log₂D_j`. (D) *linear sketch / affine rank*: `rank` of the `Δ`-image.
(E) *rank-one selector sampling*: exactness for all `2^k` selectors forces
`MᵀMΔ=Δ`, hence `r ≥ k` (the `k` coordinate functionals are independent) ⇒
advice `≈k·log(range)`, **no gain**.

### 3.1 Structures compared (exact, `n=16`, `k=3`)

| structure | `R` | `D=#distinct Δ` | rank | adv_naive | **adv_group** | budget | fold? |
|---|---|---|---|---|---|---|---|
| `all4` | 286 | 12 | **1** | 27.49 | **3.58** | −1.00 | **FOLDS** (`log n`) |
| `grid` | 64 | 17 | **1** | 21.03 | **4.09** | −1.00 | **FOLDS** (`log n`) |
| `cyc` (**Nag OR**) | 155 | **3197** | 3 | 24.84 | **11.64** | −1.00 | **FAILS** |
| `rand` | 41 | 1963 | 3 | 19.13 | 10.94 | −1.00 | **FAILS** |
| `disjoint` | 0 | 1 | 0 | 0.00 | 0.00 | −1.00 | `R_lit=0` (trivial) |

`all4`: **exact formula** `Δ_j(z)=C(|Zset|,3)` for **every** `j` (verified
`D=n−k−1` at `n=16,18,20`); `grid`: `Δ_j`= product of the other 3 blocks'
zero-counts. Both are **rank-1** ⇒ the literal advice collapses to `log₂(n)`.
`cyc`/`rand`: rank `k`, `D` large.

### 3.2 `D` growth for Nag's cyclic OR family (exact, zeta transform)

`log₂D` vs `n`, fixed `k`:

| k | n=14 | n=16 | n=18 | n=20 | n=22 |
|---|---|---|---|---|---|
| 2 | 9.33 | 10.41 | 11.81 | 12.90 | 13.34 |
| 3 | 9.96 | 11.64 | 13.62 | 15.34 | 16.41 |
| 6 | 7.56 | 9.80 | 11.88 | 13.94 | — |

`log₂D ≈ c(k)·n` with `c(2)≈0.64`, `c(3)≈0.75`, `c(6)≈0.75` ⇒ **`D = 2^{Θ(n)}`**
(exponential), for every fixed `k≥2`. So **no per-column advice budget of
`k−σ log n = O(n^δ)` can store `Δ(z)`** for the OR family.

### 3.3 Mixed regime `k ~ n/4` (where literal and big coexist), exact

| n,k | `D` | adv_naive | **adv_group** | budget `k` (σ=0) | budget `k−log₂n` (σ=1) | **gap (σ=0 / σ=1)** |
|---|---|---|---|---|---|---|
| 20,5 | 30 391 | 43.16 | **14.89** | 5 | 0.68 | **+9.89 / +14.21** |
| 24,6 | 256 052 | 54.54 | **17.97** | 6 | 1.42 | **+11.97 / +16.55** |
| 26,6 | 1 028 800 | 56.52 | **19.97** | 6 | 1.30 | **+13.97 / +18.67** |
| 28,7 | 2 085 931 | 66.32 | **20.99** | 7 | 2.19 | **+13.99 / +18.80** |

The fold (B) is the best construction and it **saves a constant factor `≈3`**
over the range bound (`adv_naive/adv_group ≈ 2.9–3.2`), but the advice stays
`≫` the budget and the gap **grows** with `n`. Constructions (C)–(E) are
strictly worse than (B) (rank `k`, `r≥k`). **S5 does NOT close on the OR family.**

**Exact failing term (S5, mixed instrument).** On Nag's cyclic OR family the
literal advice `log₂D` is `Θ(k log n)`-type (measured `0.6–0.75·k·log₂n`; naive
range bound `≈2k log₂n`), versus the `k−σ log n` budget; the exact gap is
positive and growing (table §3.3). On the complete/product families
`log₂D = log₂(n−k−1)` and S5 closes for `k ≳ log n`.

---

## §4. TASK 5 — comparison with Nag `22774131` (Hamming-star route)

Nag's later preprint (*Wire–Correlation Tradeoffs at Exponent 7/2*, Zenodo
`10.5281/zenodo.22774131`) proves the **`3.5 = 7/2` wire exponent by a different
route**: partition the cube into products of radius-one **Hamming-code stars**
(`2^{q−k}` cells of `2^{k/2}×2^{k/2}` live points); a bottom threshold
contributes to the **genuinely mixed** dependence of a cell with probability
`O(r^{3/2}f/q^{3/2})`, and its mixed-difference residual
`Δ_i = X_i(z,u,v)−X_i(z,u,0)−X_i(z,0,v)+X_i(z,0,0) ∈ {−1,0,1}`.

The design principle is verbatim *"never pay for what can be absorbed exactly.
The partition **absorbs arbitrary one-sided behavior into exact scores** and
charges only left-right coincidences"*, and *"one fixed sampler serves every
selector, paying a dimension factor in samples rather than a union bound in
error."*

**Does it prove the S5 step?** **No** — it does **not** prove the restriction-route
advice step (the literal coefficients fitting `k−σ log n` bits). It **circumvents**
it: one-sided/literal behavior is absorbed into exact scores by the 2×2
mixed-difference decomposition, so no per-column literal advice is ever paid.
It thereby **realises the "one fixed sampler for every selector" primitive** that
Nag's Open 8.2 says a solution needs — in a *different* frame. **Conclusion: S5
is superseded as a route to `3.5`** (the target is already a theorem by the star
route), but S5 **remains formally open** as the black-box-restriction statement.
This matches dial_51's provenance caveat.

---

## §5. VERDICT

**(a) On the MIXED instrument, is S5 still the failing step or does it close?**
**Both, and the discriminator is the overlap structure.**
- On **Nag's regular cyclic OR family** (the extremal family that exercises the
  core), **S5 remains the failing step.** The naive advice gap is `+24…+121` bits
  (`ORfam_cyc` n=80 k=3 `+34.76`; `Maj4_c3` n=80 k=9 `+120.73`). The best concrete
  fold (grouping by `Δ(z)`-value) reduces this to `+10…+19` bits but does **not**
  close it; `D=2^{Θ(n)}` and the gap grows.
- On the **complete support-4 family** and the **product/grid** family (also
  mixed, same `R_lit=Θ(W/n)`), `Δ(z)` is **rank-1** and the advice is `log₂n` ⇒
  **S5 closes** for `k ≳ log n`. **The mixed structure does NOT generally admit a
  sub-budget fold: it admits one exactly when `Δ_j(z)` collapses to few
  statistics.** Nag's own OR family does not collapse.

**(b) Does S1–S4/S6 still hold or break at `f_i≈4`?** **They all still hold,
exactly** (§2.1): S1 touching, S2 zero-bad-columns, S3 big-gate rarity
(`c=1`, sup `0.38`), S4 literal-only knapsack, S6 exponent arithmetic. Nothing
in the scaffolding breaks at thin fan-in; the entire difficulty is S5.

**(c) Genuinely new proved sub-lemma.** Yes — a small **exact** lemma:

> **Lemma (rank-1 literal collapse; PROVED, new here).** *For the complete
> support-`f` family (all `f`-subsets of `[n]`), under any restriction with live
> set `I` and column `z` (zero-fixed set `Zset ⊆ [n]∖I`), the literal
> coefficient vector is rank-1: `Δ_j(z) = C(|Zset|, f−1)` for **every** `j∈I`.
> Hence `#{distinct Δ(z)} = n−k+1` and the literal advice collapses from
> `k log₂R_lit` to `log₂ n`.*
> *Proof: a gate `S` is literal in `y_j` iff `S∩I={j}` and `S∖{j}⊆Zset`; the map
> `S ↦ S∖{j}` is a bijection onto the `(f−1)`-subsets of `Zset` (since the family
> is complete), so `Δ_j = C(|Zset|,f−1)`, independent of `j`. ∎*

Its corollary — *the mixed instrument admits a sub-budget fold iff `Δ(z)` is
rank-1/low-complexity; Nag's cyclic OR family is not* — is the reason S5 is
structurally open on the extremal family and closed on the complete family. The
negative companion (measured, not proved): for the cyclic OR family
`D = 2^{Θ(n)}`.

**Exact proof-obligation left open (S5, unchanged in shape, now scoped).**

```
OBLIGATION (S5, mixed instrument).  On the REGULAR high-multiplicity supports
  (f_i=4, ~W/n gates per live variable, e.g. Nag Rmk 5.1 cyclic orbits), the
  literal coefficient vector Delta(z) = A^T E(z) has image of size D = 2^{Theta(n)};
  advice log2 D = Theta(k log n) vs budget k - sigma log n.
PROVE:  a batching primitive folding Delta(z) into the top linear form for ALL
        columns within k - sigma log n advice -- equivalently a sampler accurate
        for all rank-one selectors simultaneously WITHOUT enumerating Delta(z).
NOTE:   the star route (22774131) achieves the 3.5 target by absorbing one-sided
        behavior exactly; S5 is the black-box-restriction alternative, now shown
        (here) to fail at the advice budget on Nag's own extremal family.
```

### Lean skeleton SPEC (do NOT build; flag main session)

Only the rank-1 collapse (c) is a fully proved, self-contained finite
combinatorial identity — a natural Mathlib target. **Spec only, NOT built.**

```lean
-- PROPOSED FILE lean/LiteralCollapse.lean  (SPEC ONLY -- do NOT build this room)
-- dial_53, rank-1 literal collapse for the complete support-f family.
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset

namespace LiteralCollapse
open Finset BigOperators

variable {n : ℕ}

/-- Complete support-`f` gate family on `Fin n` (all `f`-subsets). -/
def gates (f : ℕ) : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powersetCard f

/-- `I` = live set, `Zset` = zero-fixed coords; `Delta j` = #gates literal in `y_j`
    (exactly one live coord `j`, the other `f-1` coords inside `Zset`). -/
def Delta (f : ℕ) (I Zset : Finset (Fin n)) (j : Fin n) : ℕ :=
  ((gates f).filter (fun S => S ∩ I = {j} ∧ S \ {j} ⊆ Zset)).card

/-- **Rank-1 literal collapse (dial_53).** For the complete support-`f` family,
    `Delta j` is independent of the live coordinate `j` and equals
    `(Zset.card).choose (f-1)`. -/
theorem delta_rank_one (f : ℕ) (I Zset : Finset (Fin n)) (j : Fin n) (hj : j ∈ I)
    (hZI : Zset ⊆ Iᶜ) :
    Delta f I Zset j = Zset.card.choose (f - 1) := by
  sorry
  -- PROOF OBLIGATION (exact):
  --  bijection  S ↦ S \ {j}  from {literal gates through j} onto
  --  (Zset.powersetCard (f-1));  S = insert j (S \ {j}) since S ∩ I = {j};
  --  uses Finset.card_powersetCard, Finset.card_image_of_injective,
  --  Finset.filter_congr_decidable; no analysis, no probability.
end LiteralCollapse
```

**Flag:** the main session may formalize `delta_rank_one` (kernel-clean once
filled). It is **new but minor** (a finite identity); it does **not** resolve S5.
No other sub-claim is spec-ready (`S3` imports Kane–Williams; `S5` is open).

---

## DOPPLER

Candidates generated: **4 instrument families × 4 n × ~5 k = 80 S1–S6 cells**;
**fold campaign** = 5 overlap structures × {exact `n∈{12,14,16}`×`k∈{1,2,3}`×2
live-sets} + `extend.py` (cyclic `n≤22`, `k≤3`) + `extend2.py` (cyclic `k≤6`) +
`extend3.py` (mixed regime `k~n/4`, `n≤28`) ≈ **300+ exact `D` computations**
(zeta transform over all `2^{n-k}` columns); 5 batching constructions
{naive, group, coord, rank, rank-one}. Filter pass rate: **S1/S2/S4 = 100%**;
**S3 = 100% (`c=1`)**; **S5 = FAILS on the OR family** (naive + best fold),
**CLOSES on `all4`/`grid`**; S6 conditional. Classes covered: 5 overlap
structures × 2 gate types × 3 exponents `c` × 5 fold-constructions. `N_before 1`
(death-family instrument); `N_after 1` (instrument replaced by the mixed one;
S5 verdict **sharpened**: fails on Nag's extremal family, closes on complete/grid;
new rank-1 lemma). zoom +1 (family level → overlap-structure level). error_named
yes (every FAIL ends on an exact `D`, exact advice bits, exact gap). ETA
undefined.

---

## STOP

Correct instrument built and validated (mixed: both `R_lit>0`, `R_big>0`;
brute diff 0). S1–S6 re-run exactly at n=30,40,60,80: S1,S2,S4 hold 100%, S3
holds with `c=1` (sup 0.38), S6 holds (conditional, `√(n/k)`). **S5 does not
close on Nag's regular cyclic OR family** — naive gap `+24…+121` bits, best fold
(grouping) `+10…+19` bits, `D=2^{Θ(n)}`, gap growing — while it **closes** on the
complete support-4 and product/grid structures (rank-1 `Δ`, advice `log₂n`). New
proved sub-lemma: rank-1 literal collapse (spec'd, not built). Hamming-star
`22774131` **supersedes** S5 as a route to `3.5` (absorbs one-sided behavior
exactly) but does not prove S5 as stated. No termination change, no frontier jump.
**No P=NP/P!=NP claim.**

---

## §Receipts

- **Build: NONE** (records + python only, per brief; no slot use; no Lean;
  `lean/*.lean` untouched — sister session's uncommitted
  `SettlementDialShadow.lean` edit + untracked `FrontierB3bShadow.olean` /
  `buildlog.txt` present throughout, untouched).
- **Numerics** (temp, **uncommitted**):
  `dial53/dial53.py` (+`dial53_results.json`) — S1–S6 + mixedness + brute
  validation; `dial53/fold53.py` (+`fold53_results.json`) — 5 structures exact;
  `dial53/extend.py` (+`extend_results.json`) — cyclic `D` to `n=22`;
  `dial53/extend2.py` (+`extend2_results.json`) — cyclic `k≤6`;
  `dial53/extend3.py` (+`extend3_results.json`) — mixed regime `k~n/4`;
  `show.py`/`show2.py`/`final_tables.py` (report dumps).
- **Exactness:** all `Fraction`; brute validation of the per-gate split over
  `3^n` restriction assignments, `or4`/`maj4` × `n∈{9,10,11,12}` × `k∈{1,2,3}`,
  **max |diff| = 0.00e+00**.
- **Disclosed model note:** Poissonised per-var restriction (dial_48) vs Nag's
  exact-`k` uniform subset — boundary difference only; `D` is a structural
  count of `Δ(z)` and is model-independent in the regime measured.
- **HEAD:** start `172e2e98`; dial_52 `cda261d9` + cycle05 `4c4d8a82` landed
  mid-room; finish `4c4d8a82`. This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

---

## SOURCES

Primary (read this room; PDF text previously extracted in `dial51/`):
1. D. Nag, *Wire-Charged Restrictions: Touching and the Root-Fan-In Frontier*,
   Zenodo `10.5281/zenodo.22382524` (Sept 5 2026) — Lemma 3.2, Lemma 6.1,
   Lemma 8.1, Open Problem 8.2, **Remark 5.1 (the regular cyclic OR family)**,
   §8 barrier (`k³W ≲ n³`) and the advice-budget fact (`k−σ log n` vs `k log R`).
2. D. Nag, *Wire–Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold
   Circuits*, Zenodo `10.5281/zenodo.22774131` (Sept 15 2026) — Hamming-code
   star partition; mixed-difference `O(r^{3/2}f/q^{3/2})`; one-sided absorption;
   "one fixed sampler serves every selector".
3. D. Nag, *Almost-Everywhere Near-Cubic Wire Lower Bounds for SYM∘THR and
   THR∘THR*, Zenodo `10.5281/zenodo.21984712` (Aug 17 2026).
4. D. Kane, R. Williams, STOC 2016 (anti-concentration lemma imported as
   Lem 3.2(T3)).

In-repo rows read: `papers/loop_settlement_dial_51.md`;
`papers/tier3_loop_cycle04.md`; `papers/tier3_loop_cycle03.md`;
`papers/loop_settlement_dial_48.md`; `papers/loop_settlement_dial_52.md`.
