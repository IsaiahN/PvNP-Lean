# Loop settlement_dial_60: the DEPTH-STRATUM SWEEP — the ONE quantity that changes at `d=3` is the READ layer's exchangeability defect `χ` (a CROSSING through `χ* = 0`); the count/"scalar-collapse" cover is exact at `d=2` and fails at `d=3`; the exact recursion needs the JOINT state (`D_res = 2^{Θ(n)}`)

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object
(Tier B governs settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned
but carried open). **Python-first** per user rule (exact filters kill candidates in
seconds; Lean only for survivors). **Records + python only**; scripts in temp
(`…\Temp\opencode\dial60\`, **uncommitted**). **No Lean build; `lean/*.lean` NOT
touched** (sister settlement-dial session owns `lean/SettlementDialShadow.lean`; its
uncommitted edit + untracked `lean/FrontierB3bShadow.olean` / `lean/SettlementDialA.lean`
/ `lean/SettlementDialB.lean` / `lean/buildlog.txt` present throughout, untouched).
**No P=NP/P!=NP claim**, no TC0 claim.

HEAD check: start **`3f945744`** (`papers tier3_loop_cycle13: WATSON-8 (8f45748b)
recursion SHAPE/FRAME leg … COVERING reframe: change present at d=2, cover (exact
residualization) absorbs at d=2, fails at d=3; carried-blocker, no kernel evidence,
no P=NP/P!=NP claim`). **dial_59 is NOT landed** (no `papers/loop_settlement_dial_59.md`
at finish-check; sibling generation room's scratch `Temp\opencode\dial59\` present —
its `dial59a/b/c` scripts read this room, not depended on as evidence). Finish HEAD
**`3f945744`** (this room commits only its own record).

```
DECIDES:     if the d=3 change is a NEW ingredient -> build a new state; if it is the
             SAME change as d=2 surfacing (user steer #2) -> find the COVER and where it
             fails.  We find the change is PRESENT at d=2 (χ_1 > 0) and the cover is the
             count/weight-histogram state (exact at d=2, reads layer 0 = x); it fails at
             d=3 (reads layer 1, χ_1 > 0).  So we build the recursion = the cover applied
             per layer and test whether any poly-size state reproduces exact d=3 -> NO
             (the minimal exact state is the JOINT, D_res = 2^{Θ(n)}).
HOURS:       7 exact python campaigns (depth sweep d=2..5; layer structure; moment
             residual; order-parameter/χ crossing; n-persistence multi-seed; structured
             families); no kernel build.
PRIOR CASE:  dial_48 (depth-3 scalar collapse ≤ 2.4e-06 @ n=80), dial_49 (NULL round
             trip, measure-preserving), dial_54 (D_res = 2^{n−k} injective),
             dial_57/58 (partition + charge axes terminal at 7/2), WATSON-8 (F1–F5 shape;
             covering reframe), tier3_loop_cycle13 (dial_59/60 named as the test).
ANALOGUE:    the microcanonical ensemble — a coarse (count) description is exact iff the
             arrangement given the count is uniform; correlated constituents bias the
             arrangement, and the bias is the "hidden" work (Fig 4 :28-32 round-trip gap).
LIMIT:       at n→∞ the exchangeable random ensemble's ACCEPTANCE error vanishes (local
             statistics concentrate, ~n^{−1.5}); structured families keep it.  The
             structural change (χ>0, exact state 2^{Θ(n)}) persists at every n.
```

---

## HONEST FRAMING (stated up front)

The wire-charged restriction route is **exhausted at `E = 7/2`** (dial_55/56/57/58 +
WATSON-6/7; `tier3_loop_cycle12.md` TERMINATION). The user hopes the depth-3 TC0 CAPP
has an **underlying recursive algorithm** and expects it is **not known**
(`tier3_loop_cycle13.md`). WATSON-8 `papers/watson_tier3_recursive.md` fixed the
recursion's **SHAPE** (F1–F5) and named the **COVERING reframe** (user steer 2026-12-23):
*the change is present at `d=2` too; a covering component absorbed it at `d=2`; the
cover fails at `d=3`.* Cycle 13 explicitly names **dial_59 + dial_60** as the test.

This room is the **depth-stratum sweep**: build the exact depth-`d` threshold circuit
for `d = 2,3,4,5`, measure the layer-to-layer structure, and **find the ONE quantity
that changes at `d=3`** by the `n=#` method (compute the exact quantity at small depths,
locate the transition, derive the recursion from it).

**Result, clean and decisive.** The `d=2` circuit is a `THR∘THR`; the recursion
*"propagate the count (weight-histogram) of the layer"* is **exact at `d=2`** and
**inexact at every `d ≥ 3`**. The **ONE quantity that changes is not the correlation**
(a control family with correlation `= 1` is still exact) but the **exchangeability
defect `χ` of the layer the recursion step READS**: `χ_0 = 0` exactly for the raw input
`x` (layer 0), while `χ_1 > 0` for the first hidden layer. **The change is present at
`d=2` too** (`χ_1 > 0` at `d=2`) — the `d=2` recursion simply never READS layer 1 as a
step input; it reads layer 0 = `x`, whose count is a sufficient statistic (the cover).
At `d=3` the second step reads layer 1, whose count is **not** sufficient; the residual
is the joint arrangement beyond the count (`D_res = 2^{Θ(n)}`, matching dial_54's
`2^{n−k}`). The transition is a **CROSSING through the order parameter `χ`, critical
value `χ* = 0`** (verified: the count-recursion gap is exactly `0` iff `χ = 0`), and the
**stratum boundary** (count-class vs joint-class recursion) **coincides** with the
crossing: `d=2` sits AT `χ* = 0`, `d ≥ 3` sits PAST it. The recursion that reproduces
exact `d=3`/`d=4` is the **exact level recursion with the JOINT per-level state**
(`D_res = 2^{Θ(n)}` per level) — **no poly-size count-state recursion reproduces `d=3`**.
This is WATSON-8's F1/F4/F5 made exact and recursive.

---

## §1. THE EXACT FAMILY AND THE COUNT RECURSION

**Circuit.** `n` variables; depth `d` = number of threshold layers.
layer 0 `= x ∈ {0,1}^n` uniform; layer `l = 1..d−1`: `m = n` gates, gate `i` =
`1[ Σ_{j∈S_{l,i}} y^{l−1}_j ≥ b ]` with `S` a random `s`-subset, `b = s//2+1`
(subset-majority THR; OR is the `b=1` special case); top `= 1[ Σ_j y^{d−1}_j ≥ θ ]`.
Families: **IRM** (iterated random-subset Maj — the correlated family), **SYM** (all
gates read all of `x` — a `corr = 1` control), **ID** (degenerate control), and fixed
structured families (`CYCLIC`, `NEST`, `BLOCK`). Exact by full `2^n` enumeration;
`n = 8..16`.

**The count recursion `R` (the "cover applied at each layer").**
```
state  ν_l  = distribution of the layer-l output COUNT W_l   (the weight histogram)
base   ν_0  = Bin(n, 1/2)                    (count of x — EXACT: x exchangeable given count)
step   ν_l  = Σ_w ν_{l−1}[w] · (count dist of layer l over a UNIFORM weight-w
              layer-(l−1) config)            (i.e. ASSUME layer-(l−1) is exchangeable given count)
top    P[ W_{d−1} ≥ θ ]
```
The step is **exact iff the layer it READS is exchangeable given its count**. Layer 0
(`x`) is; layer `≥1` generally is not.

**The quantity of record (the order parameter).**
```
χ_l  := Σ_w P(W_l=w) · TV( P(config_l | W_l=w) , Uniform(C(m,w)) )
```
`χ_0 = 0` **exactly** (`x` is uniform on each weight-`w` slice); `χ_1 > 0` in general.

---

## §2. THE DEPTH-SWEEP TABLE (`d = 2..5`)

**Table 1 — IRM, `n = 12`, `s = 7`, `θ = n//2+1` (exact).**

| `d` | `acc_exact` | `acc_rec` | gap | `corr_l1` | `χ_l1` | `band_l1` | `tv_l1` | `tv_l2` | `tv_l3` | `tv_l4` |
|---|---|---|---|---|---|---|---|---|---|---|
| **1** | 0.387207 | 0.387207 | **+0.00e+00** | — (no hidden layer; top inputs `= x`, corr 0) | — | 0.1934 | — | — | — | — |
| **2** | 0.467041 | 0.467041 | **+0.00e+00** | +0.4246 | 0.4363 | 0.2734 | **0.00e+00** | — | — | — |
| **3** | 0.493896 | 0.490746 | **+3.15e−03** | +0.4246 | 0.4363 | 0.2734 | 0.00e+00 | **1.14e−02** | — | — |
| **4** | 0.498291 | 0.496982 | +1.31e−03 | +0.4246 | 0.4363 | 0.2734 | 0.00e+00 | 1.14e−02 | 1.14e−02 | — |
| **5** | 0.499512 | 0.499114 | +3.98e−04 | +0.4246 | 0.4363 | 0.2734 | 0.00e+00 | 1.14e−02 | 1.14e−02 | 8.69e−03 |

`tv_l` = `TV(true W_l dist, count-recursion W_l dist)`. **Reading.** `d=2` is
**exact** (`gap = 0`, `tv_l1 = 0`, all `n`, all families with `χ_1` finite). `d ≥ 3`
is **inexact** (`tv_l2 > 0`); the layer-2 error is the SAME value at `d=3,4,5`
(layer-2 is built identically regardless of deeper layers — the failure is a property
of the **step**, not the depth). `corr_l1`, `χ_l1`, `band_l1` are **identical across
`d`**: the change is present at `d=2`.

**Table 1b — controls (`n=12`, `d=3`).** The order parameter is `χ`, NOT correlation:

| family | `acc` | `corr1` | `χ_1` | `tv_l2` | gap |
|---|---|---|---|---|---|
| SYM (all gates = whole `x`) | 0.927002 | **+1.0000** | **0.0000** | 0.00e+00 | **0.00e+00** |
| ID (degenerate) | 0.000000 | n/a | 0.0000 | 0.00e+00 | 0.00e+00 |
| IRM | 0.493896 | +0.4246 | 0.4363 | 1.14e−02 | +3.15e−03 |

**`corr = 1` with `χ = 0` is EXACT at `d=3`** (SYM; also the `s = n` IRM cell). So the
correlation is neither necessary nor sufficient; the exchangeability defect `χ` is the
order parameter.

---

## §3. LAYER-TO-LAYER STRUCTURE (what the inputs to layer `d` look like)

**Table 2 — IRM, `n=12`; per layer `l`: `(corr, χ, weight-hist entropy, eff-rank, D_res, band)`.**

| `d` | L1 | L2 | L3 | L4 |
|---|---|---|---|---|
| 2 | (+0.425, 0.436, 2.53, 6.55, 1020, 0.273) | — | — | — |
| 3 | (+0.425, 0.436, 2.53, 6.55, 1020, 0.273) | (+0.825, 0.175, 1.65, 2.19, 298, 0.103) | — | — |
| 4 | (same L1) | (same L2) | (+0.952, 0.057, 1.05, 1.31, 110, 0.028) | — |
| 5 | (same L1) | (same L2) | (same L3) | (+0.987, 0.016, 0.81, 1.09, 42, 0.007) |

**Reading.**
- **`d=2` inputs (layer-1 outputs fed to the top) are correlated** (`corr ≈ 0.43`), the
  weight-histogram entropy `≈ 2.5` nats, effective rank `≈ 6.5`, `D_res = 1020`
  (`log₂ ≈ 10.0 ≈ n−2`, matching **dial_54's `D_res = 2^{n−k}` injective**), and the
  boundary band `≈ 0.27`. This reproduces the `d=2` picture: correlated threshold
  outputs, NOT i.i.d. — yet the recursion is exact.
- **Deeper layers get MORE correlated but LESS exchangeable-defective** (`χ` falls
  0.44 → 0.18 → 0.06 → 0.02; eff-rank falls 6.5 → 2.2 → 1.3 → 1.1; `D_res` falls
  1020 → 298 → 110 → 42): the layers *concentrate*. The single most non-exchangeable
  layer is layer 1 (`χ_1` max) — and it is exactly the layer the `d=3` step must read.
- The **weight-histogram entropy** and **effective rank** are layer *properties* that
  are present at `d=2`; they do not by themselves distinguish `d=2` from `d=3` (layer 1
  is identical). The **boundary-band term** (`band_l1 ≈ 0.27`) likewise is a property of
  the gate, present at both depths (dial_55/56 `p = Θ(K/√L)`).

So the structural candidates (correlation / weight-histogram entropy / effective rank /
boundary band) are **all present at `d=2`**; none of them is the transition. The
transition is **which layer the recursion READS**.

---

## §4. THE TRANSITION — (a) the change, (b) the cover, (c) why the cover fails

### (a) THE CHANGE — the read layer is non-exchangeable (`χ_1 > 0`); present at `d=2` too

`χ_1 > 0` for IRM at every `n` (`0.32 … 0.51`) and is **identical at `d=2` and `d=3`**
(layer 1 is built only from `x`). The `d=2` circuit already has correlated, non-
exchangeable layer-1 outputs feeding the top gate. **The change is present at `d=2`**
(confirmed: user steer #2). The precise change-quantity is `χ` (equivalently
`H(arrangement | count) > 0`; `D_res > 1`), NOT `corr` (SYM has `corr=1, χ=0`).

### (b) THE COVER AT `d=2` — the count/weight-histogram state (exact residualization)

The `d=2` recursion has ONE step, and it **reads layer 0 = `x`**, which is *uniform on
each weight-`w` slice*, so `χ_0 = 0` **exactly** and the count is a **sufficient
statistic**. Equivalently: the top gate is a **single symmetric threshold** and the raw
input is **i.i.d.**, so the count of the (correlated) layer-1 is computed **exactly**
from `x`'s measure. This is the covering component the steer names — the **exact
residualization / scalar collapse** (CTW's collapse of the middle layer to a scalar
offset; the top gate's single-threshold structure; the i.i.d. property of the raw
inputs). **Measured absorption: `tv_l1 = 0.00e+00` and `gap = 0.00e+00` at every `n` and
family** — the residual after covering is exactly `o(1)` (it is `0`).

### (c) WHY THE COVER FAILS AT `d=3` — the read layer is layer 1, `χ_1 > 0`

The `d=3` recursion's SECOND step **reads layer 1**, which is **not** exchangeable given
its count (`χ_1 > 0`): the count is **not** a sufficient statistic for the layer-2 gate
count. The exact failing term is the **arrangement defect `χ_1`** — the joint structure
of layer 1 beyond its count, whose size is `D_res = #distinct layer-1 configs =
2^{Θ(n)}` (measured `1020 @ n=12`, `38425 @ n=18`; `log₂ D_res ≈ n − 2.8`), exactly the
**dial_54 `D_res = 2^{n−k}` injective** residual. This is the same phenomenon as
**dial_48's depth-3 scalar collapse** (`P(L2 scalar collapse) ≤ 2.4e-06 @ n=80`: at
`d=3` an L2 gate's residualization is a scalar offset only if `≤1` of its L1 inputs is
nonconstant, which fails because the L1 inputs are correlated) and as **C8
`MissingLemma_MiddleDecorrelationHyp`** (the middle layer may be treated as independent
inputs of the recursion — the bond that must be forged and that the wall forbids). The
measured residual: `tv_l2 = 1.14e−02`, `gap = 3.15e−03 @ n=12`.

---

## §5. STRATUM BOUNDARY OR CROSSING? — a CROSSING through `χ* = 0`

Tune the read layer's exchangeability `χ_1` and measure the `d=3` count-recursion gap.

**Table 3 — crossing (exact).**

| construction | `χ_1` | `corr1` | `tv_top` | `kolm` / gap |
|---|---|---|---|---|
| i.i.d. layer-1 (disjoint blocks) `n=8,12,16` | **0.0000** | 0.0000 | **0.00e+00** | **0.00e+00** |
| IRM `s = n` (all gates = whole `x`) | **0.0000** | **+1.0000** | **0.00e+00** | **0.00e+00** |
| SYM (all layers whole `x`) | **0.0000** | **+1.0000** | **0.00e+00** | **0.00e+00** |
| cyclic window `w=1` (`n=12`) | **0.0000** | 0.0000 | **0.00e+00** | **0.00e+00** |
| cyclic window `w=2` (`n=12`) | 0.4349 | +0.0606 | 2.10e−02 | 5.31e−03 |
| cyclic window `w=6` (`n=12`) | 0.5002 | +0.3282 | 6.52e−02 | 2.07e−02 |
| IRM `s=7` (`n=12`) | 0.4363 | +0.4246 | 1.14e−02 | 3.15e−03 |

**The gap is exactly `0` iff `χ_1 = 0`** — with `corr` ranging over `{0, 0.06, 0.33, 0.42,
1.0}`. So the order parameter is `χ` (not `corr`), the critical value is **`χ* = 0`**,
and the transition is a **continuous crossing**: the gap grows from `0` as `χ_1` leaves
`0`. It is **also a stratum boundary**, and the two coincide: at `χ = 0` the
**count-state recursion** (poly size `n+1`) is exact (the *count stratum*); for `χ > 0`
the **joint-state recursion** (size `D_res`) is required (the *joint stratum*).
`d = 2` reads layer 0 (`χ_0 = 0`) — it sits **AT** the critical point; `d ≥ 3` reads a
layer with `χ > 0` — it sits **PAST** it. **The stratum change is the crossing.**

---

## §6. THE RECURSION (SPEC) AND ITS EXACT CAP

**Test.** Does the changed quantity as a state reproduce exact `d=3` / `d=4`?

| state | size | `d=2` | `d=3` | `d=4` |
|---|---|---|---|---|
| **S0 count / weight histogram** (the cover) | `n+1` | **exact** (`tv=0`) | gap `3.15e−03` (`tv_l2=1.14e−02`) | gap `1.31e−03` |
| **S2 joint config distribution** | `D_res = 2^{Θ(n)}` | exact | **exact** (`gap=0`) | **exact** |

**Moment residual (`d=3`, IRM, multi-seed ensemble mean).** The count recursion gets
the **mean exactly** (`mean_rel ≈ −0.0000`) and errs on the **2nd moment and above**
(`var_rel ≈ −0.2%`; the acceptance residual is the variance/correlation residual of
dial_58's charge axis — the count state is the *weight-histogram object* of **F4**).

**The recursion (exact).** Applying the covering component per layer with the **joint**
state gives the **exact level recursion**:
```
state  μ_l = joint distribution of the layer-l output CONFIGURATION (over D_res configs),
             NOT just the count  (F1: non-scalar; F4: breaks the weight histogram)
base   μ_0 = x uniform                 (χ_0 = 0 — count sufficient, the cover)
step   μ_l = push μ_{l−1} through the layer-l gate map (exact joint)
top    P[ Σ_j (top inputs) ≥ θ ]       (threshold on the top count)
cost   D_res = 2^{Θ(n)} per level      (dial_54: 2^{n−k}; measured 2^{n−2.8})
```
**This reproduces exact `d=3` and `d=4`** (it is the exact computation organised as a
level recursion). **Where it caps: the JOINT.** The count/weight-histogram state (the
cover) is exact only at `d=2` (reads `x`); from `d=3` the minimal sufficient state is
the layer's joint, size `D_res = 2^{Θ(n)}`. **There is no poly-size count-state
recursion that reproduces `d=3`** — this is the wall, made exact and recursive. The
object the recursion must carry is the **middle-law summary that is not a variance**
(WATSON-8's F1/F4/F5), and it is **import-unavailable** at poly size.

---

## §7. THE `n=#` ANALOGUE — persistent stratum change; family-dependent acceptance gap

**Table 4 — `d=3` persistence (ensemble mean, 48/24 seeds; `kolm = sup|CDF_true − CDF_rec|`).**

| `n` | `χ_1` | `mean_rel` | `kolm` | `gapmax` |
|---|---|---|---|---|
| 8 | 0.357 | −0.0000 | 1.48e−02 | 9.79e−03 |
| 10 | 0.374 | −0.0005 | 1.17e−02 | 7.00e−03 |
| 12 | 0.448 | −0.0000 | 7.49e−03 | 4.84e−03 |
| 14 | 0.448 | +0.0003 | 6.29e−03 | 3.14e−03 |

**Table 5 — structured families (`d=3`).**

| family | `χ_1` (n=8→16) | `kolm` (n=8→16) |
|---|---|---|
| CYCLIC (fixed windows) | 0.32→0.57 | 1.7e−2→0.85e−2 |
| NEST (nested prefixes) | 0.41→0.59 | 2.2e−2→0.92e−2 |
| **BLOCK (piecewise-constant)** | **0.60→0.77** | **4.8e−2 … 8.8e−2 (persistent, large)** |

**Reading.**
- **NOT a small-depth artifact.** The count recursion is exact at `d=2` and inexact at
  `d=3, 4, 5` (Table 1). The stratum change is present at every depth `≥ 3`.
- **The structural change is persistent.** `χ_1` **grows** with `n` (IRM 0.36→0.45;
  NEST →0.59; BLOCK →0.87) and `D_res` grows exponentially (`2^{Θ(n)}`). The exact state
  never becomes poly-size.
- **The ACCEPTANCE-gap manifestation is family-dependent.** For the **exchangeable
  random ensemble (IRM)** the acceptance residual **vanishes** (`kolm ~ n^{−1.5}`,
  `1.5e−2 → 6.3e−3`): the gates' local statistics concentrate, so the count recursion is
  *asymptotically* exact on the acceptance — a **finite-`n` effect on that one metric**.
  For **structured families (BLOCK/NEST/CYCLIC)** the residual **persists**
  (BLOCK `kolm ≈ 0.03–0.09`, non-vanishing). So the depth-3 wall is **not** visible in
  the acceptance of an exchangeable ensemble (which concentrates); it **is** visible as
  the persistent `χ > 0` stratum change and, sharply, for structured middle layers.
- **Verdict (`n=#` analogue).** The depth-3 failure is a **persistent stratum change**
  (like `D_res` at `n=20,26,28`), **not** a small-depth artifact; its acceptance-gap
  magnitude behaves like the `multDet n=3,4` finite-prefix effect for exchangeable
  ensembles and like `D_res` (persistent) for structured ones. The honest summary: the
  **structure** (χ>0, exponential exact state) persists; the **acceptance error** is a
  weak, family-dependent signal.

---

## §8. THE SHIFT OPERATOR (steer #3) — characterize `d=1 → d=2`, then apply it to `d=2 → d=3`

**Steer #3:** *first* characterize the shift already seen (`d=1 → d=2`): what stayed
**invariant**, what **changed**, what **covered** the change; *then* apply the same
operator one level (`d=2 → d=3`); *then* check against the banked depth-3 work.

### 8.1 The `d=1 → d=2` shift table (measured, IRM, `n=12`, `s=7`, `θ=n//2+1`)

| facet | `d=1` (THR∘x) | `d=2` (THR∘THR) | `d=3` (THR∘THR∘THR) | role |
|---|---|---|---|---|
| **top gate** | single symmetric count THR | single symmetric count THR | single symmetric count THR | **INVARIANT** |
| **acceptance** `= P[W ≥ θ]` (a functional of the count dist) | yes | yes | yes | **INVARIANT** |
| **count-recursion base** `ν₀ = Bin(n,½)` | exact | exact | exact | **INVARIANT** |
| **boundary band** `P[count = θ]` (CLT form `≍1/√n`) | 0.1934 | 0.0632 | 0.0203 | **INVARIANT** (form) |
| **residual order** (charge floor `β=1/2`, dial_58) | — | — | 2nd moment | **INVARIANT** (form) |
| **top gate's INPUTS** | `x` | `L1` | `L2` | — |
| **input correlation** | **+0.0000** (i.i.d. raw) | **+0.4246** (correlated THR outputs) | **+0.8247** | **CHANGED** |
| **a hidden layer appears** | none | 1 (layer 1) | 2 | **CHANGED** |
| **count recursion exact?** | **yes** (`tv=0`) | **yes** (`tv_l1=0`) | **NO** (`tv_l2=1.14e−2`) | — |
| **read layer of the step / its `χ`** | — | `x` / **`χ₀=0.000`** | `x`,`L1` / **`χ₁=0.436`** | the operator |
| **residual after covering** | 0 | **0** (o(1)) | **1.14e−2** (NOT o(1)) | — |

### 8.2 The operator, stated once

- **INVARIANT (`d → d+1`).** The top gate is a **single symmetric count THR**; the
  acceptance is a functional of the **top-input count distribution**; the count-recursion
  **base** `Bin(n,½)` is exact (the raw input `x` is always the base); the **boundary-band
  form** (`P[count=θ] ≍ 1/√n`) and the **residual-charge floor** `β=1/2` (dial_58) hold at
  every depth. *Measured at `d=1,2,3` (Table 8.1).*
- **CHANGED (`d → d+1`).** A **hidden gate layer is inserted**; the top gate's inputs
  change from **i.i.d. raw bits** to **correlated threshold outputs** (input correlation
  `0 → 0.42 → 0.82`); the count recursion **gains a step whose READ layer moves one level
  deeper** — from the raw input toward the hidden layers.
- **COVER (`d → d+1`).** The **count / weight-histogram state** (the exact residualization
  / scalar collapse). It is available **iff the recursion's read layer is exchangeable
  given its count** (`χ = 0`). The raw input `x` is *always* exchangeable (`χ₀ = 0`); a
  hidden layer generally is not.
  - **`d=1 → d=2`:** the new step still reads the **raw input** `x` (`χ₀ = 0`) → the cover
    holds → **exact** (residual `0`).
  - **`d=2 → d=3`:** the new step must read **layer 1** (`χ₁ = 0.436 > 0`) → the cover
    **fails** → residual `1.14e−2`.

### 8.3 The extrapolated `d=2 → d=3` shift

Apply the operator once more: a second hidden layer appears, the top's inputs become
`L2` (corr `0.82`), **and** the recursion's second step reads `L1` (`χ₁>0`). The `d=2`
cover (the count state reading the exchangeable raw input) **does NOT generalize** — after
one use the raw-input exchangeability is **exhausted**; there is no exchangeable layer
left to read.
- **CHANGED:** correlation depth `+1` **and** the read layer moves **off the raw input**
  onto a hidden layer with `χ>0`.
- **COVER that would be needed:** a state that carries the read layer's **JOINT
  configuration** (`D_res = 2^{Θ(n)}`), i.e. the weight-histogram must be broken
  (dial_57 / WATSON-8 F4).
- **EXACT TERM where the `d=2` cover fails:** the read layer's exchangeability defect
  `χ₁ = 0.436`; equivalently `D_res = 1020 @ n=12` (`log₂ ≈ n−2.8`; **dial_54 `2^{n−k}`**),
  and the scalar collapse fails (**dial_48 `≤ 2.4e−06`**).

### 8.4 Match against the banked depth-3 work — **MATCH**

| banked object | source | this room's shift quantity | verdict |
|---|---|---|---|
| **C2** `MissingLemma_MidWireRestrictionHyp` (`lean/FrontierTC0Shadow.lean:123`) | the depth-`d → d−1` restriction | **the count recursion step** (restrict + collapse the read layer) | **MATCH** |
| **C8** `MissingLemma_MiddleDecorrelationHyp` (`:148`): *"middle variables may be treated as the inputs of the recursion"* | the decorrelation bond | **the read layer is exchangeable given count (`χ = 0`)** | **MATCH** — holds at `d=2` (middle `= x`, `χ₀=0`), **fails at `d=3`** (middle `= L1`, `χ₁=0.44`) |
| **depth-3 scalar collapse `≤ 2.4e−06 @ n=80`** | dial_48 | **the cover (count/scalar state) fails**; `tv_l2>0` | **MATCH** |
| **NULL coupling / measure-preserving round trip** | dial_49 | the `d=2` cover is **exact** (residual `0`) — a null round trip; the `d=3` round trip is **non-null** (`tv_l2=1.14e−2`) | **MATCH** |
| **`D_res = 2^{n−k}` injective** | dial_54 | **`D_res_l1 = 2^{Θ(n)}`** (`1020@n=12`, `38425@n=18`) | **MATCH** |
| **boundary band `p = Θ(K/√L)`** | dial_55/56 | **INVARIANT** band form `P[count=θ] ≍ 1/√n` | **MATCH** |
| **weight-histogram reduction, product-breaking inert** | dial_57 | the cover **is** the weight histogram; it is insufficient at `d=3` → **break the histogram** | **MATCH** |
| **variance/Pythagoras identity, `β=1/2` floor** | dial_58 | the count-recursion residual is **2nd-order** (mean exact) | **MATCH** |
| **F1 non-scalar per-level object; F4 break the histogram; F5 supply correlation** | WATSON-8 | the exact state is the **JOINT** (non-scalar, breaks the histogram, supplies the correlations) | **MATCH** |

**Verdict of the shift operator.** The extrapolated `d=2 → d=3` shift **MATCHES** the
banked depth-3 work exactly: the failure is the **middle-layer decorrelation (C8)** —
the `d=2` cover (the count state reading the exchangeable raw input) is used up after one
level, and the `d=3` step must read a hidden layer (`χ₁>0`), so the **scalar collapse
(dial_48) fails**, `D_res = 2^{n−k}` (dial_54) becomes the exact state, and the
weight-histogram (dial_57) must be broken. **The operator is confirmed by the manual
depth-3 work it predicts.**

---

## VERDICT

- **The depth-sweep table (`d × family × {acceptance, layer-input correlation, boundary
  term}`)** is Table 1/1b/2. `d=2` exact, `d ≥ 3` inexact; the layer-1 correlation
  (`0.43`), weight-histogram entropy (`2.53`), effective rank (`6.55`), boundary band
  (`0.27`) and `χ_1` (`0.44`) are **all present at `d=2`**.
- **The ONE thing that changes at `d=3`** = the **exchangeability defect `χ` of the layer
  the recursion step READS**. `χ_0 = 0` (layer 0 = `x`, exact); `χ_1 > 0` (layer 1,
  present at `d=2`). The `d=2` step reads `x`; the `d=3` step reads layer 1. Not the
  correlation (a `corr = 1`, `χ = 0` family is exact).
- **Stratum boundary or crossing?** A **CROSSING through `χ* = 0`** — the gap is `0` iff
  `χ = 0` — and the **stratum boundary** (count-state vs joint-state recursion) **is**
  that crossing. `d=2` sits at `χ* = 0`; `d ≥ 3` past it.
- **The recursion.** The covering component = the **count/weight-histogram state** (exact
  residualization / scalar collapse). Exact at `d=2`, fails at `d=3`. The recursion that
  reproduces exact `d=3`/`d=4` is the **exact level recursion with the JOINT per-level
  state** (`D_res = 2^{Θ(n)}` per level). **Cap = the joint**; no poly-size count-state
  recursion. The object to carry is WATSON-8's **non-variance middle-law summary**
  (F1/F4/F5) — **import-unavailable** at poly size.
- **`n=#` analogue.** A **persistent stratum change** (χ grows, `D_res` exponential),
  not a small-depth artifact; the acceptance-gap magnitude is family-dependent (vanishes
  for exchangeable ensembles, persists for structured families).
- **The shift operator (`d=1→d=2`, then `d=2→d=3`; §8).** INVARIANT: the top is a single
  symmetric count THR; the acceptance is a functional of the top-input count distribution;
  the boundary-band form; the residual-charge floor. CHANGED: a hidden layer is inserted
  and the top's inputs become correlated (corr `0→0.42→0.82`); the recursion's READ layer
  moves one level deeper. COVER: the count/weight-histogram state — available iff the read
  layer is exchangeable (`χ=0`); the raw input `x` always is (`χ₀=0`), a hidden layer is
  not. `d=1→d=2` reads `x` (cover holds, exact); `d=2→d=3` reads `L1` (`χ₁=0.44`, cover
  fails). **The extrapolated `d=2→d=3` shift MATCHES the banked depth-3 work exactly**
  (C2/C8, dial_48 collapse, dial_49 NULL, dial_54 `D_res=2^{n−k}`, dial_57 histogram,
  dial_58 variance).

**Flag to the main session.** The recursion's state must be the **layer joint**
(`D_res = 2^{Θ(n)}`, = dial_54's `2^{n−k}`); the count/weight-histogram state is the
cover that fails at `d=3`. The exact, recursive statement of the depth-3 wall is:
**the read-layer exchangeability defect `χ` crosses `0`** (WATSON-8's F1/F4/F5; the
`d=2` cover = the exact residualization reading `x`). No spec exponent, no Lean
skeleton (no poly-size survivor). **No termination change, no frontier jump.**

---

## DOPPLER

Candidates generated: **7 python campaigns** — (1) depth sweep `d=2..5 × n=8..14 ×
{SYM,ID,IRM}` = 45 exact circuit cells; (2) layer structure (corr, `χ`, weight-hist
entropy, eff-rank, `D_res`, band) per layer per cell; (3) moment residual (mean/var/m3/m4
exact vs count-recursion, `d=3` and `d=4`, `n=8..16`); (4) state test (S0 count vs S2
joint); (5) order-parameter / `χ` crossing (i.i.d.-layer-1 × `n=8,12,16`; `s`-sweep
`2..n`; cyclic window `w=1..12`); (6) `n`-persistence multi-seed (48/24 seeds ×
`n=8..14`; 12/6 seeds × `n=8..16`); (7) structured families `{CYCLIC,NEST,BLOCK} ×
n=8..16`. Total ≈ **thousands of exact `2^n`-enumeration cells** + exact `Fraction`/
integer counts. Classes covered: 6 gate-layer families × 4 depths × 5 `n` × the `χ`
sweep. Filter pass rate: **count-state recursion = EXACT at `d=2` (0 residual, all
cells); FAILS at `d≥3`** (IRM `tv_l2=1.14e−2`; BLOCK `kolm≈0.03–0.09`); **joint-state
recursion = EXACT at every `d`** at cost `D_res=2^{Θ(n)}`; **crossing `χ* = 0`
confirmed 4/4 zero-`χ` constructions exact**. `N_before 1` (WATSON-8's named target:
"does a per-level object make the round-trip gap shrink below the flat single-level
reading"; cycle 13: dial_59/60). `N_after 1` (the object is built and measured: the ONE
changing quantity is `χ`; the transition is a crossing at `χ*=0`; the recursion caps at
the joint `2^{Θ(n)}`; the `d=2` cover is the count state reading `x`). zoom +1 (depth
level → the read-layer exchangeability defect `χ`). error_named yes (every FAIL ends on
an exact `χ`, exact `tv`/`kolm`, exact `D_res`, exact moment residual). ETA undefined.

---

## STOP

Built the exact depth-`d` threshold circuit for `d=2,3,4,5` and swept the layer-to-layer
structure. **The count/weight-histogram recursion is EXACT at `d=2` and INEXACT at every
`d ≥ 3`** (Table 1). **The ONE quantity that changes at `d=3` is the exchangeability
defect `χ` of the layer the recursion step READS** — `χ_0 = 0` exactly for the raw input
`x`, `χ_1 > 0` for the first hidden layer; the change (`χ_1 > 0`) is **present at `d=2`
too** (the `d=2` step reads layer 0 = `x`, whose count is sufficient — the cover). Not
the correlation: a `corr = 1`, `χ = 0` family is exact at `d=3`. **The transition is a
CROSSING through `χ* = 0`** (gap `= 0` iff `χ = 0`, verified over `corr ∈ {0,…,1}`), and
the **stratum boundary** (count-state vs joint-state recursion) **coincides** with it:
`d=2` sits at `χ* = 0`, `d ≥ 3` past it. **The recursion** = the covering component
applied per layer; it **caps at the JOINT** — the exact recursion needs the layer's joint
configuration state (`D_res = 2^{Θ(n)}` per level, = dial_54's `2^{n−k}`); **no poly-size
count-state recursion reproduces `d=3`**. **`n=#` analogue:** a **persistent stratum
change** (χ grows with `n`, `D_res` exponential), not a small-depth artifact; the
acceptance-gap magnitude is family-dependent (vanishes `~n^{−1.5}` for the exchangeable
random ensemble by local-statistic concentration, persists `≈0.03–0.09` for structured
`BLOCK`/`NEST`/`CYCLIC` middle layers). **No spec exponent, no Lean skeleton (no poly-size
survivor). No termination change, no frontier jump. No P=NP/P!=NP claim.** Tier B
governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.

---

## §Receipts

- **Build: NONE** (records + python only, per brief; no slot use; no Lean;
  `lean/*.lean` untouched — sister session's uncommitted `SettlementDialShadow.lean`
  edit + untracked `FrontierB3bShadow.olean` / `SettlementDialA.lean` /
  `SettlementDialB.lean` / `buildlog.txt` present throughout, untouched).
- **Numerics** (temp, **uncommitted**): `dial60/d60.py` (shared exact machinery:
  circuit, count recursion, `χ`, corr, eff-rank, weight entropy, `D_res`, band) +
  `d60_selftest.json`; `dial60a.py` (depth sweep `d=2..5`, layer structure, band) →
  `dial60a_results.json`; `dial60b.py` (moment residual + state test) →
  `dial60b_results.json`; `dial60c.py` (`s`-sweep + disjoint) → `dial60c_results.json`;
  `dial60d.py` (i.i.d.-layer-1 + cyclic window) → `dial60d_results.json`; `dial60e.py`
  (`n`-sweep) → `dial60e_results.json`; `dial60f.py` (multi-seed) →
  `dial60f_results.json`; `dial60g.py` (48/24-seed ensemble mean) →
  `dial60g_results.json`; `dial60h.py` (structured families) →
  `dial60h_results.json`; `dial60i.py` (**the `d=1 → d=2` shift table + `d=2 → d=3`
  extrapolation**) → `dial60i_results.json`; `extract_tables.py`, `final_tables.py`
  (report dumps).
- **Exactness.** The circuit, the count recursion, `χ`, the weight histogram, `D_res`
  and the acceptance are computed by **full `2^n` enumeration** with exact integer /
  `Fraction` counts (`n ≤ 18`); no sampling in the decisive small-`n` results. The
  ensemble means (Tables 4/5) average the exact per-draw values over seeds (48/24 seeds
  at `n ≤ 14`, 12/6 at `n ≤ 16`); the per-seed standard error is reported. The count
  recursion reuses dial_59's `exch_step` (independently re-derived here in `d60.py`).
- **Disclosed model note.** The recursion studied is the **count / weight-histogram
  push** — the natural poly-size "cover applied per layer" and the exact proxy for
  dial_48's **scalar-offset residualization** (CTW). It is the `d=2` object CTW solves.
  The `d=2`/`d=3` distinction is the `THR∘THR` vs `THR∘THR∘THR` step; `OR` is the `b=1`
  THR special case (the mechanism is a property of the layer's exchangeability, not the
  gate type). Larger `r`/`s` refine the charge but not the `χ` transition.
- **HEAD:** start/finish `3f945744`. This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward
  Tier C. No kernel evidence.

---

## SOURCES

In-repo rows read this room: `papers/tier3_loop_cycle13.md` (WATSON-8 covering reframe;
dial_59/60 named as the test); `papers/watson_tier3_recursive.md` (WATSON-8 `8f45748b`:
F1–F5 shape, the recursion must be NEW, frame named, object import-unavailable);
`papers/tier3_loop_cycle12.md` (TERMINATION at `7/2`); `papers/loop_settlement_dial_58.md`
(variance/Pythagoras charge floor, S1/S2/S3 absent); `papers/loop_settlement_dial_57.md`
(weight-histogram reduction, product-breaking inert); `papers/loop_settlement_dial_56.md`
(nonlinear non-coset leaves capped at `c = 3/2`, threshold boundary band);
`papers/loop_settlement_dial_55.md`
(`E = 2 + c`, `c = 3/2`, band); `papers/loop_settlement_dial_54.md` (`D_res = 2^{n−k}`
injective); `papers/loop_settlement_dial_53.md` (rank-1 collapse); `papers/loop_settlement_dial_49.md`
(NULL/measure-preserving round trip); `papers/loop_settlement_dial_48.md` (depth-3 scalar
collapse `≤ 2.4e-06`); `lean/FrontierTC0Shadow.lean` (C1–C8 named missing lemmas:
C2 `MissingLemma_MidWireRestrictionHyp` `:123`, C8 `MissingLemma_MiddleDecorrelationHyp`
`:148` — *"middle variables may be treated as the inputs of the recursion"*; C3
`SumConstraintCountHyp`, C5 `RealThrApproxHyp`, etc.).
Sibling scratch read: `Temp\opencode\dial59\dial59a/b/c` (not evidence).
