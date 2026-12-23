# Loop settlement_dial_59: the UNDERLYING RECURSIVE ALGORITHM, mined from the brute-force data — depth as a STRATUM axis; the d=1→d=2 shift and its COVER; the cover FAILS at d=3

Scope: **GENERATION room (Tether-at-depth)** — carried-blocker side-investigation
into the depth-3 TC0 object. **TIER B governs settlement**; depth-3 TC0 is a
MILESTONE toward Tier C (unabandoned, carried open). **Python-first** per user
rule (exact filters kill candidates in seconds; Lean only for survivors).
**Records + python only**; scripts in temp (`…\Temp\opencode\dial59\`,
**uncommitted, not evidence**). **No Lean build; `lean/*.lean` NOT touched**
(sister settlement-dial session owns `lean/SettlementDialShadow.lean`; its
uncommitted edit + untracked `lean/SettlementDialA.lean` /
`lean/SettlementDialB.lean` / `lean/FrontierB3bShadow.olean` /
`lean/buildlog.txt` present throughout, untouched). **No P=NP/P!=NP claim**, no
TC0 claim.

HEAD check at start: **`c0f919a7`** (`loop_settlement_dial_45+46 … S54 Tier B
framing … carried blocker`). Predecessors read first, in full: `dial_48`
(33-pt sweep, exact ground to n=80), `dial_49` (moment hierarchy exact),
`dial_50` (tail), `dial_51` (Live-Literal S1–S6), `dial_52` (hybrid plateau),
`dial_53` (mixed instrument), `dial_54` (22774131 fold, `D_res=2^{n-k}`),
`dial_55` (`(s,h)` ledger `E=7/2`), `dial_56` (nonlinear `α` table, 13/13
`c≤3/2`), `dial_57` (B(V) table + weight-histogram reduction), `dial_58`
(contraction charge, variance/Pythagoras); `tier3_loop_cycle01..12`
(cycle12 = TERMINATION); `watson_tier3_recursive.md` (WATSON-8: the recursion
is C2/C8 and RELOCATES the wall); `lean/FrontierTC0Shadow.lean` (C1–C8).

**HEAD moved mid-room.** While this room ran, the sister session landed
`watson_tier3_recursive` (`8f45748b`, WATSON-8), `tier3_loop_cycle13`
(`3f945744`), **`loop_settlement_dial_60` (`7489bd45`) + its steer-#3 addendum
(`6250e00e`)**, `tier3_loop_cycle14` (`c0531817`), `watson_tier3_symmetrization`
(`e348f7d8`, WATSON-9) and `tier3_loop_cycle15` (`22f41f09`) — finish HEAD
**`22f41f09`**. **`dial_60` is a PARALLEL room doing the SAME depth-stratum
sweep** (cycle 13 named "dial_59/60" as the test). This record is the
**independent second derivation**: it **CONFIRMS dial_60** (the order parameter
is the read layer's exchangeability defect `χ`; the count cover is exact at
`d=2` and fails at `d=3`; the exact recursion caps at the joint
`D_res=2^{Θ(n)}`) from an **independently written** harness (`dial59a..f`), and
adds the **disjoint-MIDDLE-gate control** (the gap is the *read layer's*
non-exchangeability, not the middle gates' overlap). See **§0**.

DECIDES: mine the accumulated brute-force data for the **underlying recursive
algorithm**, using the **n=# method** (user steer): treat **depth `d` as the
stratum axis**, sweep the small cases `d=1,2,3` on instrument families, find the
**one thing that changes** at each shift, identify the **COVERING COMPONENT**
that absorbs the change, and read the recursion (state / step / base / top) off
the transition. Three steers folded in: (1) depth is a stratum axis, not a
parametric dial; (2) the CHANGE is likely present at `d=2` too, absorbed by a
cover that fails at `d=3`; (3) do the `d=1→d=2` shift first (invariant /
changed / cover), then extrapolate `d=2→d=3` and check against the banked
depth-3 work (dial_48 collapse ≤2.4e-6, dial_49 NULL coupling, dial_54
`D_res=2^{n-k}`, dial_55–58, C2/C8). No P=NP/P!=NP claim.

---

## §0. RECONCILIATION WITH `dial_60` (the parallel room) — INDEPENDENT CONFIRMATION

`dial_60` (`7489bd45`, landed mid-room) ran the **same** depth-stratum sweep and
reached the **same** conclusion, with a larger campaign. **This record is the
independent second derivation** (separately written harness `dial59a..f`, no
shared code), and it **CONFIRMS** every load-bearing quantity of `dial_60`:

| quantity | `dial_60` | `dial_59` (this room, independent) |
|---|---|---|
| order parameter | read-layer exchangeability defect `χ` | `nonexch_l1` (= `χ`, same definition) |
| `d=2` cover | count/weight-hist state, exact (`tv_l1=0`) | `tv_l1 = 0.00e+00`, `gap = 0` every `n` |
| `d=3` failure | `tv_l2 = 1.14e-2` (`n=12`) | `tv_l2 = 1.14e-2` (`n=12`) |
| not correlation | SYM `corr=1, χ=0` exact | SYM `corr1=+1.0000`, `D_res=2`, exact all `d` |
| exact state | joint `D_res = 2^{Θ(n)}` (= dial_54 `2^{n−k}`) | `log₂D_res ≈ 0.85n` (linear ⇒ exponential) |
| recursion | cover applied per layer | the `EXCH` recursion (state/step/base/top, §3) |

The **only new measurement** here is the **disjoint-MIDDLE-gate control** (§4):
make the *middle* gates read **disjoint** blocks of layer 1 (so the middle gates
do not overlap) — the `d=3` gap **persists** (`tv_l2 = 1.7e-2`, `2.5e-2` at
`n=8,12`). So the failure is **not** the middle gates' subset overlap; it is the
**read layer's non-exchangeability** (`χ_1>0`), exactly as `dial_60` says.
(`dial_60`'s disjoint control is different — it makes layer **1** i.i.d.
(`χ_1=0`), which is the `χ=0` crossing side; mine keeps `χ_1>0` and removes the
middle overlap. The two are complementary.)

This agreement is **one evidence pool** for the shape claim (two independent
harnesses, same exact numbers), so it counts as **corroboration of the finding**,
not as a second independent route.

---

## §1. THE EXACT DATA TABLE (task 1)

**Instruments (exact, brute over all `2^n` inputs).** A layered threshold
circuit; `d` = number of threshold layers. Layer 0 = `x ∈ {0,1}^n` uniform.
Layer `ℓ` (`ℓ=1..d-1`): `m=n` gates, gate `i = 1[Σ_{j∈S_{ℓ,i}} y^{ℓ-1}_j ≥ b]`,
`S` a random `s`-subset, `b=s//2+1`. Top (layer `d`): `1[Σ_j y^{d-1}_j ≥ θ]`.
Families: **D1** (single gate, `d=1`); **SYM** (all gates read the whole input —
symmetric, function of the global weight); **IRM** (iterated random-subset Maj:
the correlated/hard family; `s=n//2+1` = *thick*, `s=4` = *thin*). Exact
acceptance is a brute enumeration; the recursion is the count-push of §3.

Columns: `acc_exact`, `acc_rec` (count-recursion), `gap`; `tv_l1`/`tv_l2` =
TV(layer-1 / layer-2 count distribution ‖ recursion's); `corr1` = mean pairwise
correlation of layer-1 outputs (**the CHANGE**); `nonexch_l1` = TV(layer-1 output
arrangement given weight `w` ‖ uniform over `C(m,w)`) — **how far layer-1 outputs
are from exchangeable given their count**; `λ3`,`λ4` = standardized cumulants of
the top count (**moment spectrum**); `log₂D_res` = log₂ #distinct layer-1
configurations (**fact-5 cost**).

| family | n | d | acc_exact | acc_rec | gap | tv_l1 | tv_l2 | corr1 | nonexch_l1 | λ3 | λ4 | log₂D_res |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| D1 (single gate) | 8 | 1 | 0.363281 | 0.363281 | 0 | 0 | – | – | – | – | – | – |
| D1 | 16 | 1 | 0.401810 | 0.401810 | 0 | 0 | – | – | – | – | – | – |
| SYM | 8 | 2 | 0.855469 | 0.855469 | +0 | 0 | – | +1.0000 | 0.0000 | −2.022 | +2.088 | 1.00 |
| SYM | 8 | 3 | 0.855469 | 0.855469 | +0 | 0 | 0 | +1.0000 | 0.0000 | −2.022 | +2.088 | 1.00 |
| SYM | 16 | 3 | 0.961594 | 0.961594 | +0 | 0 | 0 | +1.0000 | 0.0000 | −4.804 | +21.077 | 1.00 |
| IRM-thick | 8 | 2 | 0.445312 | 0.445312 | +0 | 0 | – | +0.4565 | 0.3193 | +0.000 | −1.403 | 6.67 |
| IRM-thick | 8 | 3 | 0.488281 | 0.484473 | +3.81e−3 | 0 | 2.25e−2 | +0.4565 | 0.3193 | +0.000 | −1.832 | 6.67 |
| IRM-thick | 10 | 3 | 0.252930 | 0.253321 | −3.91e−4 | 0 | 1.56e−2 | +0.4351 | 0.3797 | +1.048 | −0.699 | 7.99 |
| IRM-thick | 12 | 3 | 0.493896 | 0.490746 | +3.15e−3 | 0 | 1.14e−2 | +0.4246 | 0.4363 | +0.000 | −1.863 | 9.99 |
| IRM-thick | 14 | 3 | 0.272461 | 0.276189 | −3.73e−3 | 0 | 1.07e−2 | +0.3946 | 0.4459 | +0.940 | −0.905 | 11.64 |
| IRM-thick | 16 | 3 | 0.492599 | 0.492927 | −3.28e−4 | 0 | 5.29e−3 | +0.3969 | 0.4845 | +0.000 | −1.840 | 13.57 |
| IRM-thin | 8 | 2 | 0.222656 | 0.222656 | +0 | 0 | – | +0.3506 | 0.3313 | +0.748 | −0.579 | 6.57 |
| IRM-thin | 8 | 3 | 0.167969 | 0.174944 | −6.98e−3 | 0 | 2.09e−2 | +0.3506 | 0.3313 | +1.485 | +0.663 | 6.57 |
| IRM-thin | 10 | 3 | 0.136719 | 0.139914 | −3.19e−3 | 0 | 3.36e−2 | +0.2574 | 0.4648 | +1.626 | +1.368 | 8.11 |
| IRM-thin | 12 | 3 | 0.125977 | 0.133372 | −7.40e−3 | 0 | 2.57e−2 | +0.2339 | 0.5251 | +1.674 | +1.718 | 9.52 |
| IRM-thin | 14 | 3 | 0.101318 | 0.106214 | −4.90e−3 | 0 | 1.45e−2 | +0.1770 | 0.5739 | +1.824 | +2.489 | 11.52 |
| IRM-thin | 16 | 3 | 0.103134 | 0.097341 | +5.79e−3 | 0 | 2.82e−2 | +0.1618 | 0.6376 | +1.776 | +2.416 | 12.96 |

**Scaling (IRM, worst-θ acceptance gap `max_θ|acc_exact−acc_rec|`, exact per
run):** thick `4.79e−3, 6.10e−3, 4.37e−3, 4.97e−3, 2.54e−3, 3.35e−3, 2.22e−3`
at `n=8..20`; thin `9.54e−3, 1.87e−2, 9.60e−3, 6.23e−3, 2.16e−2, 9.86e−3,
1.71e−2`. **Non-vanishing** (Θ(1)-ish, ~`1e−2`), no decay to `0`. `log₂D_res`
grows **linearly** (`6.67→17.16` thick, `6.57→15.96` thin, `n=8→20`) ⇒
`D_res = 2^{Θ(n)}` (`≈2^{0.85n}`) — **exponential**.

**Five facts stand out.** (i) **`tv_l1 = 0` at every `d` and every `n`** — the
count-recursion's *first* step is EXACT. (ii) **`tv_l2 > 0`** — the *second*
step is INEXACT. (iii) **`corr1 > 0` and `nonexch_l1 > 0` at `d=2` too** — the
CHANGE is present at `d=2`. (iv) **`log₂D_res` grows linearly** — the exact
step's cost is exponential. (v) **SYM is exact at all `d`** despite `corr1=+1`
(perfect correlation) — because `D_res=2` (rank-1 / structured correlation).

---

## §2. THE `d=1→d=2` SHIFT (steer #3: do this first)

**INVARIANT (holds at `d=1` and `d=2`).**
- **The top gate reads a COUNT.** At `d=1` a single gate reads the raw input
  weight; at `d=2` the top gate reads the count `S=Σg_i` of the bottom layer.
- **Acceptance = a function of the count distribution** (`P[S≥θ]`).
- **The boundary-band form** (fact 2): a gate is "near its threshold" on a band
  of measure `≍K/√L`; `Δ≠0 ⟺ |ones(z)−θ|≤2K`, `ones(z)~Bin(2L,½)`.
- **The variance identity** (fact 4): the per-layer residual charge is the
  variance `E‖ΣX_i‖²=ΣE‖X_i‖²=B`, additive over layers.

**CHANGED (the one thing).**
- **The top gate's inputs change from i.i.d. raw bits to CORRELATED threshold
  outputs.** At `d=1` the top reads `x` (exchangeable given its count). At `d=2`
  the top reads the bottom layer's outputs, which **share `x`** — measured
  `corr1 ≈ +0.16…+0.46` and **not exchangeable given their count**
  (`nonexch_l1 ≈ 0.32…0.64`). **A "middle" appears.**

**THE COVER at `d=2` (absorbs the change).**
- The bottom gates read the **exchangeable raw input `x`**. Given the input
  weight `w`, `x` is uniform over weight-`w` vectors, so the bottom layer's
  **joint** — hence its count distribution — is **exactly computable** from
  `Bin(n,½)` alone. This is the **exact residualization / scalar-offset
  collapse** (CTW's depth-2 mechanism; dial_48 §2.3 "at depth 2 the per-gate
  scalar-offset form exists"). **Measured: `tv_l1 = 0` at every `d`.** The
  correlated bottom outputs cost nothing, because the top needs only their
  **count**, and the count is a function of the exchangeable input.
- **So the CHANGE is present at `d=2` (corr1>0) but COVERED**: the reading
  layer is the top, and the top reads a count of a layer that is a function of
  the exchangeable raw input.

---

## §3. THE RECURSION (state / step / base / top) (task 3)

The data's pattern is a **self-similar per-layer map on the count distribution**
— the same functional form at every layer. Written explicitly:

```
STATE  (per layer ℓ):  ν_ℓ = the distribution of the layer-ℓ output COUNT
                            W_ℓ = Σ_j y^{(ℓ)}_j  (a vector of length m_ℓ+1).
BASE:                  ν_0 = Bin(n, ½)   (the raw input weight distribution).
STEP  (ℓ → ℓ+1):       ν_{ℓ+1} = EXCH(ν_ℓ) ,  where EXCH assumes the layer-ℓ
                            outputs are UNIFORM OVER WEIGHT-w VECTORS (i.e.
                            exchangeable given their count) and returns the
                            exact distribution of the layer-(ℓ+1) gate count
                            over that uniform family:
                              EXCH(ν_ℓ)[c] = Σ_w ν_ℓ[w]·Pr_{y~U(weight w)}[ Σ_i 1[Σ_{j∈S_i}y_j ≥ b] = c ].
TOP:                   P[ W_{d-1} ≥ θ ]  (read off the last count distribution).
```

**Self-similar?** Yes — the step `EXCH` is the **same functional form at every
layer** (this is the exact-fact F3 `c=3/2 = 1+1/2` invariant read as a
self-similarity). **Does the weight-histogram reduction (F1) imply the state is
exactly the count distribution?** It implies the state is the **weight
distribution** (F1: the mixed-difference measure `B(V)` depends only on the
joint weight histogram). The count distribution **is** the weight distribution
of the layer; so F1 licenses the state. **Does the boundary band (F2) give the
per-layer kernel?** Yes — the `EXCH` kernel's per-weight value is the gate's
**boundary-band measure**: a gate fires iff its subset score crosses `b`, and
the kernel weight is the band `≍K/√L` around the threshold. **F4** makes the
per-layer error **additive** (variance identity), and **F5** fixes the exact
step's cost (`D_res`).

---

## §4. THE TEST: does the recursion reproduce the EXACT probabilities? (task 2)

**Result.** The count-recursion is **EXACT at `d=2` and INEXACT at `d=3`**, for
every tested `n=8..20`:
- **`d=2`: `tv_l1 = 0` and `gap = 0` to machine precision, every `n`** — the
  recursion reproduces the exact acceptance.
- **`d=3`: `tv_l2 > 0` (`5.3e−3…3.4e−2`) and `gap ≈ 3e−4…7e−3`; worst-θ gap
  `≈2e−3…2e−2`, non-vanishing** — the recursion does **not** reproduce the exact
  acceptance. It is a **fixed functional form** that is exact for one step and
  inexact from the second.
- **`tv_l1 = 0` also at `d=3,4`**: the recursion's first step stays exact; only
  the step **from the first hidden layer** fails.
- **SYM (`d=2,3,4`) is exact at all depths** — the cover works when the
  correlation is rank-1 (`D_res=2`).

**Where it breaks:** at the step from layer 1 to layer 2 — the **second hidden
layer**, the first layer whose inputs are **not** the raw input.

**Disjoint-MIDDLE-gate control (the new measurement, §0).** Replace the middle
gates' random `s`-subsets of layer 1 with **disjoint** blocks (so the middle
gates do **not** overlap; only layer 1's internal correlation remains): the
`d=3` gap **persists** (`tv_l2 = 1.7e-2` at `n=8`, `2.5e-2` at `n=12`). So the
failure is **not** the middle gates' overlap; it is the **read layer's
non-exchangeability** (`χ_1 = nonexch_l1 > 0`) — the layer-1 outputs are not
exchangeable given their count, and no choice of middle subsets fixes that.

---

## §5. THE `d=2→d=3` SHIFT; the cover FAILS; check vs the banked work (steer #3)

**Apply the same operator.** The `d=2→d=3` shift **repeats the `d=1→d=2`
change one layer up**: a new middle appears, and the middle layer's inputs are
the **correlated, non-exchangeable** bottom outputs (the CHANGE is *present*
again — `corr1>0`, `nonexch_l1>0`).

**The needed cover.** At `d=2` the cover was "the reading layer's inputs are the
**exchangeable raw input**". At `d=3` the reading layer is the **middle**, whose
inputs are layer-1 outputs — **NOT exchangeable given their count**
(`nonexch_l1 ≈ 0.32…0.64`). So the `d=2` cover **does NOT generalize**: knowing
`ν_1` (the layer-1 count distribution) does **not** determine the layer-1
**joint**, which is what the middle layer's gates read. **Measured: `tv_l2>0`.**

**The exact failing term.** The missing object is the **layer-1 joint** — of size
`D_res` = #distinct layer-1 configurations, measured `log₂D_res ≈ 0.85n` growing
linearly ⇒ **`D_res = 2^{Θ(n)}` (exponential)**. This is the **same object** as
dial_54's `D_res = 2^{n−k}` (the mixed-difference surrogate is maximally
incompressible / injective in the column). Equivalently, the missing information
is the **non-exchangeability gap** `nonexch_l1` (Θ(1)), whose *kernel* is the
**boundary band** (fact 2, `c=3/2`).

**Check against the banked depth-3 work — it MATCHES.**
- **dial_48 §2.3** — depth-3 scalar collapse `≤2.4e−6` at `n=80`: the exact
  residualization (the cover) exists at depth 2 and **dies at depth 3**. My
  `tv_l1=0` (depth-2 cover exact) vs `tv_l2>0` (depth-3 cover fails) is the same
  transition, now measured as a count-distribution TV.
- **dial_49 §5** — restriction is **exactly measure-preserving ⇒ NULL coupling**:
  restriction does not move the layer-1 law; it cannot manufacture the missing
  exchangeability. Consistent — the cover failure is not repairable by restriction.
- **dial_54** — `D_res = 2^{n−k}` **injective**: the missing joint is maximal.
  Matches my `log₂D_res ≈ 0.85n`.
- **dial_55–58** — the flat route caps at `E = 2 + c = 7/2` (`c=3/2` band,
  `β=1/2` charge). My per-layer kernel **is** the band (F2) and my per-layer
  error is **additive** (F4): the recursion's per-layer term **is** the flat
  route's term, re-read at a level. Consistent.
- **C2 / C8** (`lean/FrontierTC0Shadow.lean`) — C2 = mid-wire restriction
  (depth `d→d−1`); **C8 = the decorrelation step** ("middle variables may be
  treated as the inputs of the recursion"). **My cover IS C8.** The measured
  result — **C8 holds at the first hidden layer (`tv_l1=0`) and fails at the
  second (`tv_l2>0`)** — is an exact, quantitative instance of the banked C8
  missing-lemma. `watson_tier3_recursive.md` (WATSON-8) predicted exactly this:
  the recursion is C2∘C8 and **relocates** the wall to C8; the data confirms the
  relocation and pins the failing layer.

**So the extrapolated shift MATCHES the manual depth-3 findings.** The recursion
is the **cover applied per layer**; the cover is **C8**; it holds for one step
and fails at the second hidden layer.

---

## §6. COST (task 4)

- **Count-only recursion (state = `ν_ℓ`):** state size `O(m_ℓ)`; step
  `O(m_ℓ·m_{ℓ+1})` (or `O(m·N)` for the exact kernel) per layer; total
  `O(d·poly(n))` — **sub-exponential**. **But it is INEXACT at `d=3`**
  (`tv_l2>0`, gap non-vanishing). It does **not** reproduce the exact probs.
- **Exact recursion (state = the layer joint):** to make the step exact at
  `d=3`, the state must carry the layer-1 **joint**, of size
  `D_res = 2^{Θ(n)}` (F5; dial_54 `D_res=2^{n−k}`, injective) ⇒ **exponential**.
- **Where it caps:** at the step from **layer 1 to layer 2** (the second hidden
  layer) — the first layer whose inputs are **not** the exchangeable raw input.
- **The exact term:** the **non-exchangeability gap of the layer-1 outputs**
  (`nonexch_l1 = Θ(1)`; kernel = the boundary band, `c=3/2`, fact 2) /
  equivalently the joint size `D_res = 2^{Θ(n)}` (fact 5). This is the **same
  obstruction** the flat route hits at `E=7/2` (dial_55–58), read at the
  recursion level: **the recursion caps at the same term as the flat route.**

**Conclusion:** the count-recursion **does not beat the flat route**. It is
either **polynomial-and-inexact** (count-only, `tv_l2>0`) or
**exact-and-exponential** (joint state, `D_res=2^{Θ(n)}`). **Verdict (b): the
recursion caps at the same term (the C8 decorrelation / the boundary band /
`D_res=2^{Θ(n)}`), at the second hidden layer.**

---

## §7. GENERATIVE — the pattern that would make it NOT cap (task 5)

The recursion's invariant is **not** "decorrelation" but a strictly sharper
property: **the reading layer's inputs must be EXCHANGEABLE GIVEN THEIR COUNT.**
- At `d=2` this holds trivially (the reading layer reads the raw uniform input);
  the **correlation** of the layer-1 outputs is *irrelevant* because the top
  needs only their **count**.
- At `d=3` it fails because the middle reads the layer-1 **joint**, and
  exchangeability-given-count is exactly what is false (`nonexch_l1>0`).

**The self-similar invariant (the fixed point of the layer map).** Define the
**cover operator** `K`: `K(layer inputs) = ` the exchangeable-given-count
surrogate that preserves the count distribution. The `d=2` cover is `K` applied
to the raw input (where it is the identity on the law, because `x` *is*
exchangeable). The recursion is **`K` applied at each layer**. The fixed point
of `K` is "exchangeable given count", and **the raw input is a fixed point; the
layer-1 output is not**. So the recursion's validity is a **one-step** property:
`K` maps the raw input to itself, and the recursion is exact for exactly one
step.

**The object that would make it not cap (the C8 import, in effect terms).**
A transform `T` that maps the correlated layer-1 output **joint** to an
**exchangeable-given-count** surrogate `T(Y)` such that (i) `count(T(Y)) = count(Y)`
in law, and (ii) the **next layer's** law is preserved: `Law(gate(T(Y))) = Law(gate(Y))`.
- **arity:** the transform acts on the layer **joint** (`D_res = 2^{Θ(n)}`
  configurations) — not on the count (which is insufficient) and not on a single
  gate.
- **symmetry:** it must restore **exchangeability under the symmetric counting
  gate** (F1) — the product-breaking couplings (parity/rank/sum, dial_57) are
  **inert** for the boundary measure, so `T` cannot be a "product-breaking"
  coupling; it must act on the **weight-histogram-blind** part.
- **scale:** the per-layer cost of `T` is the open quantity; a **sub-exponential
  `T`** is exactly what would let the recursion beat the flat route (raise `E`
  past `7/2`). The banked verdict is that `T` is the **C8 import** and is
  **not exhibited** (WATSON-8: frame NAMED, object unavailable).

**Proposed recursion shape (even if not proved).** The recursion is
`ν_{ℓ+1} = EXCH_T(ν_ℓ)` where `EXCH_T` = `T` (an exchangeability-restoring
transform) followed by the count push `EXCH`. With `T = id` on the raw input the
recursion is exact (`tv_l1=0`); with `T = id` on layer 1 it is inexact
(`tv_l2>0`). **The recursion beats the flat route iff a sub-exponential `T`
exists; the data says `T` must act on a `2^{Θ(n)}` joint, so it does not (in the
tested class).** The concrete next test: augment the state with the **pairwise
joint** of the layer outputs and re-run the step — does `tv_l2` shrink? (Predicted
**no**, by F1/F5: the boundary measure is weight-histogram-only, so pairwise
augmentation adds no lever.)

---

## §8. VERDICT

**(b) The recursion CAPS at the same term as the flat route.** The count/weight
recursion is the self-similar per-layer map (state = count distribution; step =
exchangeable push = the boundary-band kernel; base = `Bin(n,½)`; top =
`P[ν≥θ]`). It is **exact at `d=2` (`tv_l1=0`, `gap=0`) and inexact at `d=3`
(`tv_l2>0`, gap non-vanishing)**. The exact version needs the layer **joint**,
of size `D_res = 2^{Θ(n)}` (fact 5; dial_54 `2^{n−k}`, injective) ⇒ exponential.
**Failing layer/step: the step from layer 1 to layer 2 (the second hidden
layer). Exact term: the non-exchangeability gap `nonexch_l1` of the layer-1
outputs (kernel = the boundary band, `c=3/2`) = `D_res = 2^{Θ(n)}` = the C8
decorrelation.** This is the **same term** the flat route hits at `E=7/2`
(dial_55–58), re-read at the recursion level.

**(c) A NEW pattern that changes the picture.** The recursion's invariant is
**EXCHANGEABILITY-GIVEN-COUNT** (the cover `K`), strictly sharper than
"decorrelation": the CHANGE (correlated layer inputs) is **present at `d=2`
too** (`corr1>0`) but **covered** because the reading layer reads the raw
exchangeable input; it **bites at `d=3`** because the middle reads the layer-1
joint. The missing object is an **exchangeability-restoring transform `T`**
(the C8 import), which the banked verdict says is not exhibited. **The general
(recursive) algorithm is visible in the `d=2→d=3` transition as the failure of
`K` at the second hidden layer** — the recursion is `K` applied per layer, and
`K` is a one-step fixed point.

**No new spec exponent, no Lean skeleton** (no survivor). Flagged to the main
session: the recursion is the banked C2∘C8, the cover is C8, and the data pins
the failing layer (the second hidden layer) with the exact term
`D_res=2^{Θ(n)}` / the boundary band. **No termination change, no frontier
jump. No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a
milestone toward Tier C.

---

## DOPPLER (breadth metrics)

Candidates generated: **3 instrument families** (D1/SYM/IRM) × **2 gate
regimes** (thick `s=n/2+1`, thin `s=4`) × **3 depths** (`d=1,2,3`, `d=4` spot)
× **`n=8..20`** = ~**60 exact circuit instances** + **30 count-recursion
instances** + **1 disjoint-gate control** + **1 seed-averaged scaling sweep**
(4 configs × `n=8..18` × 10 seeds). Filter pass rate: **count-recursion exact
= 1/1 at `d=2` (`tv_l1=0`); 0/1 at `d=3` (`tv_l2>0`)**; **SYM exact at all `d`**
(rank-1 control). Classes covered: raw-input-read (`d=1`), exchangeable-cover
(`d=2`), non-exchangeable (`d=3`), rank-1-correlated (SYM), thin/thick fan-in.
`N_before 1` (WATSON-8's residual: "does the recursion beat the flat route or
relocate to C8"); `N_after 1` (the recursion is built and tested; verdict
**sharpened**: exact for one step, fails at the second hidden layer, exact term
`D_res=2^{Θ(n)}` = the C8 decorrelation = the flat route's band). zoom +1
(flat-exponent level → level-recursion level). error_named yes (every FAIL ends
on an exact `tv_l2`, exact gap, exact `log₂D_res`, exact `nonexch_l1`). ETA
undefined.

## STOP

Mined the brute-force data for the underlying recursive algorithm, with depth as
a **stratum axis**. **The `d=1→d=2` shift:** INVARIANT = top reads a count /
acceptance = function of the count distribution / boundary band / variance
identity; CHANGED = the top's inputs go from i.i.d. raw bits to **correlated
threshold outputs** (`corr1≈0.16–0.46`, `nonexch_l1≈0.32–0.64`); COVER = the
bottom gates read the **exchangeable raw input** (exact residualization /
scalar-offset collapse) ⇒ `tv_l1 = 0`. **The `d=2→d=3` shift** repeats the change
one layer up; the cover **FAILS** (the middle reads the non-exchangeable layer-1
joint) ⇒ `tv_l2 > 0`, gap non-vanishing, exact step cost `D_res = 2^{Θ(n)}`
(`log₂D_res ≈ 0.85n`). **The recursion** = state (count distribution) / step
(exchangeable push = boundary-band kernel) / base (`Bin(n,½)`) / top (`P[ν≥θ]`),
**self-similar**, exact at `d=2` and inexact at `d=3`. **Verdict (b)** the
recursion caps at the same term as the flat route — the C8 decorrelation /
`D_res=2^{Θ(n)}` / the boundary band (`c=3/2`), at the **second hidden layer**;
**plus (c)** a new pattern: the invariant is **exchangeability-given-count** (the
cover `K`), present-and-covered at `d=2`, failing at `d=3`; the missing object is
an exchangeability-restoring transform `T` (= the C8 import). **Matches the
banked depth-3 work** (dial_48 collapse ≤2.4e−6, dial_49 NULL coupling, dial_54
`D_res=2^{n−k}`, dial_55–58 `7/2`, C2/C8), and **independently CONFIRMS the
parallel room `dial_60`** (order parameter `χ` = the read layer's exchangeability
defect; cover exact at `d=2`, fails at `d=3`; exact state `D_res=2^{Θ(n)}`), with
the new **disjoint-middle-gate control** isolating the read layer's
non-exchangeability as the cause. **No termination change, no frontier jump. No
P=NP/P!=NP claim.**

## §Receipts

- **Build: NONE** (records + python only, per brief; no slot use; no Lean;
  `lean/*.lean` untouched — sister session's uncommitted
  `SettlementDialShadow.lean` edit + untracked `SettlementDialA.lean` /
  `SettlementDialB.lean` / `FrontierB3bShadow.olean` / `buildlog.txt` present
  throughout, untouched).
- **Numerics** (temp, **uncommitted, not evidence**):
  `dial59/dial59a.py` (depth sweep, exact acceptance + count-recursion gap);
  `dial59/dial59b.py` (CHANGE/COVER: corr1, nonexch, tv per layer);
  `dial59/dial59c.py` (cover + fact connections: `D_res`, band, cumulants);
  `dial59/dial59d.py` (scaling `n=8..20`, worst-θ gap, `log₂D_res`);
  `dial59/dial59e.py` (seed-averaged scaling, thin/thick/high-multiplicity);
  `dial59/dial59f.py` (consolidated table, `d=1` baseline); `*_results.json`.
- **Exactness:** the exact acceptance and every layer weight distribution are
  brute enumerations over all `2^n` inputs (integer counts, `n≤20`); the
  recursion's `EXCH` step enumerates the uniform weight-`w` family exactly
  (`C(N,w)` vectors); `tv` = total variation of the two count distributions;
  `corr1`/`nonexch_l1`/`D_res` exact (integer/`Fraction` counts). No sampling in
  the decisive cells.
- **Disclosed model note:** the instruments are a **faithful minimal
  instantiation** of the layered threshold object (thin high-multiplicity `s=4`
  and thick `s=n/2+1`); the top is the symmetric counting threshold (F1's
  symmetric gate). The `d=3` "second hidden layer" is the first layer whose
  inputs are not the raw input — the stratum boundary. The recursion's `EXCH`
  step is the boundary-band kernel (F2).
- **HEAD:** start `c0f919a7`; **finish `22f41f09`** — the sister session landed
  WATSON-8 / cycle13 / **dial_60 `7489bd45`** / cycle14 / WATSON-9 / cycle15
  mid-room (dial_60 is the parallel room doing the same sweep; this record
  independently confirms it, §0). This room's committed file: this record only
  (scripts uncommitted in temp).
- **No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

## SOURCES

In-repo rows read: `papers/loop_settlement_dial_48.md`–`_58.md`;
`papers/tier3_loop_cycle01..12.md`; `papers/watson_tier3_recursive.md`
(WATSON-8); `papers/watson_tier3_residualcharge.md` (WATSON-7);
`papers/watson_tier3_boundaryband.md` (WATSON-6); `lean/FrontierTC0Shadow.lean`
(C1–C8). **Landed mid-room, read at finish-check:** `papers/loop_settlement_dial_60.md`
(`7489bd45`, the parallel depth-stratum sweep this room confirms, §0) + its steer-#3
addendum (`6250e00e`); `papers/tier3_loop_cycle13.md` (`3f945744`);
`papers/tier3_loop_cycle14.md` (`c0531817`); `papers/watson_tier3_symmetrization.md`
(`e348f7d8`, WATSON-9); `papers/tier3_loop_cycle15.md` (`22f41f09`). Raw material
(the exact facts): (F1) dial_57 weight-histogram
reduction; (F2) dial_56 boundary band `Δ≠0 ⟺ |ones(z)−θ|≤2K`, `ones(z)~Bin(2L,½)`;
(F3) dial_55/56 `c=3/2=1+1/2`; (F4) dial_58 `E‖ΣX_i‖²=ΣE‖X_i‖²=B` exact;
(F5) dial_54 `D_res=2^{n−k}` injective.
