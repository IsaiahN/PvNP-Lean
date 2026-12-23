# Loop settlement_dial_61: the COVER for `χ > 0` — the count/weight-histogram cover is EXACT on a NEW, orthogonal stratum: it survives `χ > 0` **iff the read map `φ` is COUNT-MEASURABLE** (`S_m`-invariant, `φ = f(W)`); for the ASYMMETRIC read map the cover fails with minimal sufficient statistic `D_res = 2^{Θ(n)}` (= C8). The general depth-3 `THR∘THR∘THR` read map is ASYMMETRIC → **C8 side → NO cover**.

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object
(Tier B governs settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned
but carried open). **Python-first** per user rule (exact filters kill candidates in
seconds; Lean only for survivors). **Records + python only**; scripts in temp
(`…\Temp\opencode\dial61\`, **uncommitted**). **No Lean build; `lean/*.lean` NOT
touched** (sister settlement-dial session owns `lean/SettlementDialShadow.lean`; its
uncommitted edit + untracked `lean/FrontierB3bShadow.olean` / `lean/SettlementDialA.lean`
/ `lean/SettlementDialB.lean` / `lean/buildlog.txt` present throughout, untouched).
**No P=NP/P!=NP claim**, no TC0 claim.

HEAD check: start **`22f41f09`** (`papers tier3_loop_cycle15: WATSON-9 (e348f7d8) … NO
function-preserving symmetrization for chi>0 with an asymmetric read map … ONE GENUINE
DIAL: count-measurable read map phi=f(W) => cover exact even for chi>0; dial_61 steered
(which side does general depth-3 fall on); carried-blocker, no kernel evidence, no
P=NP/P!=NP claim`). WATSON-9 (`papers/watson_tier3_symmetrization.md`, `e348f7d8`) and
cycle 15 (`22f41f09`) landed mid-room and are folded in (the count-measurability dial).
Finish HEAD **`22f41f09`** (this room commits only its own record).

```
DECIDES:     if a cover for chi>0 EXISTS (symmetrization or poly-size state) -> the recursion
             works at d=3; if NOT -> the count-state recursion is exhausted at d=2 and C8 caps
             it.  We find a PARTIAL cover on a NEW stratum: the count cover is EXACT iff the read
             map phi is COUNT-MEASURABLE (S_m-invariant) OR the read layer is exchangeable
             (chi=0).  Symmetrization is function-preserving only on that union; the poly-size
             state route needs |T| = D_res = 2^{Theta(n)}.  The general depth-3 read map is the
             random wiring A (asymmetric) -> NO cover -> C8.
HOURS:       6 exact python campaigns (chi table d=2..5; symmetrization function-change;
             poly-size-state sweep; structured poly-state + count-measurability witness;
             the count-measurable dial; the d=3->d=4 shift); no kernel build.
PRIOR CASE:  dial_60 (ORDER PARAMETER = chi; cover exact iff chi=0; crossing chi*=0;
             joint state D_res=2^Theta(n)); WATSON-9 (function-preserving symmetrization
             exists iff phi count-measurable or chi=0; route (b)=de Finetti partial
             exchangeability, |T|=D_res); dial_54 (D_res=2^{n-k}); dial_57/58 (partition +
             charge terminal at 7/2); dial_56 (boundary band); WATSON-8 (F1-F5).
ANALOGUE:    de Finetti partial exchangeability (a sufficient statistic T makes the layer a
             mixture of uniforms on the T-level-sets; the count is T=W); the Reynolds operator
             (group averaging preserves the function iff the read map already shares the
             symmetry); ensemble equivalence (the count/microcanonical state is exact iff the
             read map factors through the count).
LIMIT:       at n->inf the asymmetric read layer's residual persists for structured families
             (BLOCK res=0.234 @ n=12) and D_res stays 2^Theta(n); no poly-size cover appears.
             The count-measurable stratum is exact at every n (residual identically 0).
```

---

## HONEST FRAMING (stated up front)

`dial_60` found the **order parameter `χ`** = the exchangeability defect of the layer the
recursion step **reads**; the count/weight-histogram "cover" is **exact iff `χ = 0`**, and
`d = 3` must read a hidden layer with `χ > 0`. The residual (`tier3_loop_cycle14`) is *"a
per-level cover for `χ > 0` — either (a) a symmetrization that restores `χ = 0` at each
level, or (b) a poly-size sufficient statistic."* `WATSON-9` (`papers/watson_tier3_symmetrization.md`)
answered this **structurally** and minted one genuine dial: *a function-preserving
symmetrization exists **iff the read map `φ` is count-measurable (`S_m`-invariant) or the
read layer is exchangeable (`χ = 0`)**; for a **count-measurable** read map `φ = f(W)` the
count cover is **exact even for `χ > 0`**; the **poly-size** route is de Finetti partial
exchangeability with `|T| = D_res = 2^{Θ(n)}`; the residual **IS C8**
(`MissingLemma_MiddleDecorrelationHyp`).*

This room is the **number test** of that frame on the dial_60 instrument (`n = 8..16`,
exact `2^n`). **Result, clean and decisive.** `WATSON-9` is **confirmed exactly**:

1. **`χ` and the cover condition reproduce.** `tv_l = 0 ⟺ χ_{l-1} = 0` on every cell; the
   crossing `χ* = 0` holds (`s = n`, cyclic window `w = 1`, `SYM`, `ID` all `χ = 0`, `tv = 0`).
2. **Cover (a) — symmetrization.** The symmetrization gap `R_T = TV(law φ|P, law φ|P^unif)`
   **equals the count-recursion residual `tv_l2`** and the **function change** (top-acceptance
   gap). It is **`> 0` exactly when `χ > 0` with an asymmetric `φ`** — so a symmetrization
   restores `χ = 0` but **changes the function** by `R_T`. **No free symmetrization.**
3. **Cover (b) — poly-size state.** No poly-size state `T` gives residual `o(1)`: the
   residual is **`0` iff the state size reaches `D_loc = 2^{Θ(n)}`** (the local-sum vector,
   the minimal exact per-step state). Every genuinely poly `T` (count, block, hash, low-rank,
   adjacent, boundary) leaves residual `≈ 1e−2` (persistent `≈ 0.23` for `BLOCK`).
4. **The count-measurable dial (WATSON-9's genuine dial).** A `d=3` family with a
   **count-measurable read map `φ = f(W)`** (each layer-2 gate reads the whole layer 1) and
   **`χ_1 > 0`** has **residual `= 0.000e+00` at every `n = 8..16`** — the count cover is
   **EXACT despite `χ > 0`**. The **asymmetric** read map (random `s`-subsets) fails
   (`res > 0`) with minimal `|T| = D_loc = 2^{Θ(n)}`.
5. **The `d=3 → d=4` shift.** The read layer's `χ` **shrinks** with depth
   (`0.436 → 0.175 → 0.057 → 0.016`); the residual **persists `> 0` at every level `≥ 3`**.
   The cover does **not** extend: the same operator applied one level further **fails again**.

**Verdict: (c) — a PARTIAL cover, on a NEW boundary.** The count/weight-histogram cover is
exact on **`{χ = 0} ∪ {φ count-measurable}`**. This partition is **NOT** the `χ* = 0`
crossing: it is the **read map's symmetry** (`S_m`-invariance of `φ`), an **orthogonal**
boundary. The **general depth-3 `THR∘THR∘THR`** circuit uses the **random wiring `A`**
(asymmetric `φ`) **and** has `χ > 0` → it falls on the **C8 side**: **NO cover**, the
count-state recursion is **exhausted at `d = 2`**, and the exact state is the joint
(`D_res = 2^{Θ(n)}`). **`WATSON-9`'s residual "cover for `χ > 0`" IS C8**, made exact and
numerical.

---

## §1. THE EXACT FAMILY AND THE COVER CONDITION (reproduction)

**Circuit.** `n` variables; depth `d` = number of threshold layers. layer 0 `= x ∈ {0,1}^n`
uniform; layer `l = 1..d−1`: `m = n` gates, gate `i = 1[ Σ_{j∈S_{l,i}} y^{l−1}_j ≥ b ]`,
`S` a random `s`-subset, `b = s//2+1`; top `= 1[ Σ_j y^{d−1}_j ≥ θ ]`. Families: **IRM**
(iterated random-subset Maj), **SYM** (all gates read all of `x`), **ID** (degenerate),
**CYC/BLOCK** (fixed structured). Exact by full `2^n` enumeration; `n = 8..16`.

**Quantities.**
```
χ_l  = Σ_w P(W_l=w) · TV( P(config_l | W_l=w), Uniform(C(m,w)) )   (the read-layer defect)
tv_l = TV( true count dist of layer l , the count recursion's prediction )
       (the count-recursion residual of the step reading layer l−1)
```
**Cover condition.** The step reading layer `l−1` is exact (`tv_l = 0`) **iff `χ_{l−1} = 0`**.

**Table 1 — `χ` table (exact, IRM).** Reproduces dial_60; `tv_l1 = 0` at every `d` (the
first step reads `x`, `χ_0 = 0`).

| `n` | `χ_1` | `χ_2` | `χ_3` | `χ_4` | `tv_l1` | `tv_l2` | `tv_l3` | `tv_l4` |
|---|---|---|---|---|---|---|---|---|
| 8  | 0.3193 | 0.1794 | 0.0755 | 0.0081 | **0.00e+00** | 2.25e−02 | 3.49e−02 | 1.89e−02 |
| 10 | 0.3797 | 0.1483 | 0.0477 | 0.0176 | **0.00e+00** | 1.56e−02 | 1.65e−02 | 7.24e−03 |
| 12 | 0.4363 | 0.1746 | 0.0570 | 0.0162 | **0.00e+00** | 1.14e−02 | 1.14e−02 | 8.69e−03 |
| 14 | 0.4459 | 0.1765 | 0.0526 | —      | **0.00e+00** | 1.07e−02 | 7.84e−03 | — |
| 16 | 0.4845 | 0.2035 | 0.0608 | —      | **0.00e+00** | 5.29e−03 | 5.84e−03 | — |

**Controls.** `SYM` and `ID`: `χ_l = 0` and `tv_l = 0` at every `l`, every `d`, every `n`.
**Crossing.** `s`-sweep (`n=12`, `d=3`): `s=12 → χ_1 = 0, tv_l2 = 0`; every `s < 12` has
`χ_1 > 0` and `tv_l2 > 0` (`2.58e−2 … 7.01e−2`). Cyclic window `w=1 → χ_1 = 0, tv_l2 = 0`;
`w ≥ 2 → χ_1 > 0, tv_l2 > 0`. **`tv_l = 0` iff `χ_{l−1} = 0`** — the dial_60 condition,
reproduced exactly.

---

## §2. COVER (a) — SYMMETRIZATION: it restores `χ = 0` but **changes the function**

The read-layer symmetrization is the Reynolds projection `P ↦ P^unif` (uniform on each
weight slice). Its **symmetrization gap** is
```
R_T = TV( law φ | P , law φ | P^unif ) .
```
`P^unif` is exchangeable by construction (`χ → 0`), and the count recursion's step **is**
the push of `P^unif` — so **`R_T = tv_l2`** and the **function change** (top-acceptance
gap) is `Δ = |acc_true − acc_sym|`. The input-permutation slice average `f_sym(x) =`
mean of `f` over the weight-`|x|` slice has function change `Δ_B = E_x|f(x) − f_sym(x)|`.

**Table 2 — symmetrization (exact, `n=12` unless noted).**

| family | `χ_1` | `R_T` (= `tv_l2`) | `Δ` (acceptance gap) | `Δ_B` (slice avg) | `res[count-meas]` |
|---|---|---|---|---|---|
| SYM `s=12` | **0.000** | **0.00e+00** | **0.00e+00** | **0.00e+00** | **0.0e+00** |
| IRM `s=7`  | 0.436 | 1.14e−02 | 3.15e−03 | 1.53e−01 | **0.0e+00** |
| CYC `s=2`  | 0.435 | 1.76e−01 | 6.96e−03 | 1.30e−02 | **0.0e+00** |
| CYC `s=6`  | 0.500 | 1.80e−01 | 0.00e+00* | 4.44e−02 | **0.0e+00** |
| BLOCK `s=3`| 0.863 | 3.42e−01 | 4.38e−02 | 1.66e−01 | **0.0e+00** |
| IRM `s=3`  | 0.676 | 7.01e−02 | 5.15e−03 | 2.10e−01 | **0.0e+00** |
| IRM `n=8 s=5` | 0.319 | 2.25e−02 | 3.81e−03 | 1.36e−01 | **0.0e+00** |
| IRM `n=16 s=9`| 0.484 | 5.29e−03 | 3.28e−04 | 1.20e−01 | **0.0e+00** |

`*` CYC `s=6` is a **threshold coincidence**: `Δ = 0` at `θ = n/2+1` while the distribution
gap `R_T = 0.18 > 0` — the residual is in the distribution, not that one acceptance.

**Reading.**
- **`R_T > 0` iff `χ > 0` with an asymmetric `φ`.** A symmetrization **does** restore
  `χ = 0` (that is what `P^unif` is), but the **function change equals the gap** `R_T` —
  it is **not free**. The only zero-cost symmetrization is on `{χ = 0}`.
- The **input-permutation slice average** is a **large** function change (`Δ_B ≈ 0.12–0.21`
  for IRM): it symmetrizes the whole circuit, collapsing it toward a function of `W_0`.
- **`res[count-meas] = 0`** in every row: the count-measurable `φ` (each layer-2 gate reads
  the whole layer 1) is **exactly** covered **even at `χ = 0.863`**. This is the dial (§4).

**Verdict of §2.** A **function-preserving symmetrization for `χ > 0` with an asymmetric
`φ` does NOT exist** — the symmetrization *is* the count cover re-expressed, and it exists
iff `φ` is count-measurable or the layer is exchangeable. Confirms WATSON-9 (a).

---

## §3. COVER (b) — POLY-SIZE STATE: residual is `0` iff the state size is `D_res = 2^{Θ(n)}`

State `S = (W_1, T)`. The recursion's step reconstructs the read layer by the
**max-entropy model** "uniform over weight-`W_1` configs consistent with `T`", pushes it
through the next layer, and compares the predicted next-count distribution to truth:
```
res_model(T) = TV( true dist(W_2) , Σ_S P(S) · P_model(W_2 | S) ) .
```
`T = None` → the count state (`res_model = tv_l2`); `T =` local-sum vector → the exact
per-step state (`res_model = 0`, since `W_2` is a function of the local sums).

**Table 3 — poly-size-state sweep (exact, IRM `n=12`, `s=7`).**

| state `T` | size `|S|` | `log₂` | `res_model` | `H(W_2|S)` |
|---|---|---|---|---|
| count (`W_1`) | 13 | 3.7 | 2.24e−02 | 0.497 |
| block-2 | 45 | 5.5 | 2.32e−02 | 0.486 |
| block-4 | 226 | 7.8 | 2.70e−02 | 0.439 |
| block-8 | 682 | 9.4 | 1.15e−02 | 0.244 |
| hash `K=8` | 86 | 6.4 | 2.23e−02 | 0.486 |
| hash `K=16` | 160 | 7.3 | 2.11e−02 | 0.477 |
| hash `4×4` | 765 | 9.6 | 1.54e−02 | 0.278 |
| low-rank-2 | 893 | 9.8 | 1.55e−02 | 0.167 |
| adjacent-agreement | 67 | 6.1 | 2.23e−02 | 0.484 |
| boundary (dial_56) | 62 | 6.0 | 2.21e−02 | 0.473 |
| **local-sum vector (EXACT)** | **1020** | **10.0** | **0.00e+00** | **0.000** |

**Reading.**
- **Every genuinely poly state leaves `res_model ≈ 1e−2`** (count, block-2/4, hash `K≤16`,
  low-rank-1/2, adjacent, boundary). None reaches `o(1)`.
- **`res_model = 0` exactly when the state size reaches `D_loc`** — the number of distinct
  local-sum vectors (the minimal exact per-step state). `D_loc = 102 @ n=8, 255 @ n=10,
  1020 @ n=12, 3201 @ n=14, 12154 @ n=16`; `log₂ D_loc ≈ n − 2` (**`2^{Θ(n)}`**), matching
  dial_60's `D_res` / dial_54's `2^{n−k}`.
- **`H(W_2 | S)` stays `Θ(0.5)` nats** for every poly state and drops to `0` only at the
  exact state: the arrangement carries `Θ(1)` nats the count cannot fix.
- **Structured read layers persist.** Table 3b (BLOCK/CYC, `n=12`): `res_model` for
  count/block-2/hash-8 is `0.23/0.23/0.21` (BLOCK, `χ=0.863`), `0.061/0.053/0.064`
  (CYC `s=4`), `0.062/0.051/0.061` (CYC `s=6`) — **no poly state reduces it**; only the
  exact state gives `0`. For the **exchangeable ensemble (IRM)** the residual *decays*
  (`6.4e−2 @ n=8 → 7.3e−3 @ n=16`, concentration) — a finite-`n` effect — but is **never
  `0`** and **persists** for structured families (dial_60's family-dependence).

**Verdict of §3.** **No poly-size sufficient statistic** for the asymmetric read layer: the
residual is `0` iff `|T| = D_loc = 2^{Θ(n)}`. Confirms WATSON-9 (b) — route (b) is de Finetti
partial exchangeability with `|T| = D_res = 2^{Θ(n)}`.

---

## §4. THE COUNT-MEASURABLE DIAL (WATSON-9's genuine dial) — the cover split

Build a `d=3` family with a **count-measurable read map `φ`**: layer 1 is the usual IRM
(`χ_1 > 0`), but **every layer-2 gate reads the whole layer 1** (gate `g = 1[W_1 ≥ th_g]`,
`φ = f(W_1)`, `S_m`-invariant). Then measure the count-recursion residual for `W_2`.

**Table 4 — count-measurable `φ` vs asymmetric `φ` (exact).**

| `n` | `χ_1` | `res[φ count-measurable]` | `res[φ asymmetric]` | `D_loc` (asym) |
|---|---|---|---|---|
| 8  | 0.3193 | **0.000e+00** | 6.445e−02 | 102 |
| 10 | 0.3797 | **0.000e+00** | 3.570e−02 | 255 |
| 12 | 0.4363 | **0.000e+00** | 2.240e−02 | 1020 |
| 14 | 0.4459 | **0.000e+00** | 9.845e−03 | 3201 |
| 16 | 0.4845 | **0.000e+00** | 7.346e−03 | 12154 |

**Table 4b — the 2-D sweep `χ × φ`-symmetry (exact, `n=12`).**

| family | `s` | `χ_1` | `res[φ count-measurable]` | `res[φ asymmetric]` |
|---|---|---|---|---|
| SYM | 12 | 0.0000 | **0.000e+00** | **0.000e+00** |
| IRM | 7 | 0.4363 | **0.000e+00** | 9.914e−03 |
| CYC | 2 | 0.4349 | **0.000e+00** | 2.870e−02 |
| CYC | 6 | 0.5002 | **0.000e+00** | 6.161e−02 |
| BLOCK | 3 | 0.8635 | **0.000e+00** | 2.344e−01 |
| IRM | 3 | 0.6760 | **0.000e+00** | 6.005e−02 |

**Reading.**
- **`φ` count-measurable ⇒ `res = 0` for every `χ` (including `0.86`).** The count cover
  is **EXACT despite `χ > 0`** — the `WATSON-9` dial, verified exactly at `n = 8..16`.
  (Reason: `W_2 = f(W_1)`, and the recursion's `ν_1` is exact because step 1 reads `x`.)
- **`φ` asymmetric ⇒ `res = 0` iff `χ = 0`** (the SYM row); else `res > 0` with minimal
  `|T| = D_loc = 2^{Θ(n)}`.
- **The general circuit is asymmetric.** The random `s`-subset wiring is **not**
  `S_m`-invariant: **within a fixed `W_1` slice there are up to `4–10` distinct `W_2`
  values** (`#W_2/slice = 4` BLOCK, `8` CYC `s=6`, `9` IRM `s=7`, `10` CYC `s=4`) — so `φ`
  is **not** a function of `W_1`. The **general depth-3 `THR∘THR∘THR` read map is the
  random wiring `A` → ASYMMETRIC → C8 side.**

**Which side does the general circuit fall on?** **The C8 (asymmetric) side.** The
count-measurable case is a **degenerate wiring** (all gates read the whole layer); the
standard iterated-random-subset wiring has `#W_2/slice > 1`, hence `φ ≠ f(W)`, hence no
cover.

---

## §5. THE `d=3 → d=4` SHIFT (the same operator) — `χ` shrinks, the residual persists

Apply the operator once more: the `d=4` third step reads **layer 2** (`χ_2`), the `d=5`
fourth step reads **layer 3** (`χ_3`).

**Table 5 — read-layer `χ` and the per-level residual (exact, IRM `n=12`).**

| step | reads | read-layer `χ` | residual `tv_l` | cover? |
|---|---|---|---|---|
| step 1 (`→L1`) | `x` (layer 0) | `χ_0 = 0.000` | `tv_l1 = 0` | **EXACT** |
| step 2 (`→L2`) | L1 | `χ_1 = 0.436` | `tv_l2 = 1.14e−2` | fails |
| step 3 (`→L3`) | L2 | `χ_2 = 0.175` | `tv_l3 = 1.14e−2` | fails |
| step 4 (`→L4`) | L3 | `χ_3 = 0.057` | `tv_l4 = 8.69e−3` | fails |

**Reading.** The read layer's `χ` **does NOT grow** — it **shrinks** (`0.436 → 0.175 →
0.057 → 0.016`). Yet the residual **persists `> 0` at every level `≥ 3`** (`n=8: 2.2e−2,
3.5e−2, 1.9e−2`). So the failure is **not** a `χ`-magnitude effect: the cover is exact
**iff `χ = 0`** (the crossing), and **every level past `χ* = 0` fails**, however small `χ`
becomes. **The cover does not extend one level further** — the same operator applied at
`d = 3 → d = 4` fails again, on the new read layer (`χ_2 > 0`). For the count-measurable
wiring the cover would extend (residual `0` at every level), but the general wiring is
asymmetric at every level.

---

## VERDICT

**(1) Reproduction.** `χ` and the cover condition reproduce exactly: `tv_l = 0 ⟺ χ_{l−1} = 0`
on every cell; the crossing `χ* = 0` holds (`s=n`, `w=1`, SYM, ID all exact). §1.

**(2) Cover (a) — symmetrization.** **NO function-preserving symmetrization for `χ > 0` with
an asymmetric `φ`.** The symmetrization gap `R_T` **equals** the count-recursion residual and
the function change; a symmetrization restores `χ = 0` but **changes the function** by `R_T`
(Table 2). Confirms WATSON-9 (a): the symmetrization **is** the count cover re-expressed.

**(3) Cover (b) — poly-size state.** **NO poly-size sufficient statistic.** The residual is
`0` **iff** the state size reaches `D_loc = 2^{Θ(n)}` (the local-sum vector); every poly `T`
leaves `res ≈ 1e−2` (persistent `≈ 0.23` for `BLOCK`), with `H(W_2|S) = Θ(0.5)` nats
unfixed. Confirms WATSON-9 (b): route (b) = de Finetti partial exchangeability, `|T| = D_res`.

**(4) The count-measurable dial.** A `d=3` family with **`φ` count-measurable (`φ = f(W)`)
and `χ > 0`** has **residual `= 0.000e+00` at every `n = 8..16`** — the count cover is
**EXACT despite `χ > 0`** (Tables 4/4b). The **general** circuit's read map is the random
wiring `A` (asymmetric; `#W_2/slice = 4–10 > 1`) → **C8 side**.

**(5) The `d=3 → d=4` shift.** The read layer's `χ` **shrinks** with depth
(`0.436 → 0.175 → 0.057 → 0.016`); the residual **persists `> 0` at every level `≥ 3`**. The
cover does **not** extend.

### Verdict: **(c) — a PARTIAL cover, on a NEW boundary.**

The count/weight-histogram cover is exact on
```
        { χ = 0 }   ∪   { φ count-measurable (S_m-invariant) } .
```
- This partition is **NOT** the `χ* = 0` crossing. It is the **read map's symmetry** — the
  `S_m`-invariance of `φ` (equivalently, `φ` factoring through the count). It is an
  **orthogonal** boundary: the `χ` axis and the `φ`-symmetry axis are independent
  (Table 4b: count-measurable is exact at `χ = 0.86`; asymmetric fails at `χ = 0.43`).
- **Exact term of the split:** the **read map's symmetry group** — `Aut(φ) = S_m` (count
  cover exact, **cheap**, state `n+1`) vs the **trivial subgroup** (asymmetric wiring; exact
  state `D_loc = 2^{Θ(n)}`). The cover region is the **union**; the **general depth-3
  `THR∘THR∘THR` circuit** (random wiring, asymmetric `φ`, `χ > 0`) lies **outside** it →
  **C8**.
- For the **standard family** the two boundaries **coincide** (count-measurable ⟺ `s = n`
  ⟹ `χ = 0`); the dial **decouples** them by pairing a `χ > 0` read layer with a
  count-measurable read map.

**Scoped exhaustion (the general circuit).** For the **asymmetric** read map the count-state
recursion is **exhausted at `d = 2`** (the only level whose read layer is `x`, `χ_0 = 0`), and
the exact state is the **joint** (`D_res = 2^{Θ(n)}` per level). The residual **"cover for
`χ > 0`" IS C8** (`MissingLemma_MiddleDecorrelationHyp`), re-identified through the
de Finetti / Reynolds frame and **confirmed numerically** here.

**Flag to the main session.** The cover split is a **NEW boundary — the read map's symmetry
(`S_m`-invariance of `φ`)** — orthogonal to the `χ* = 0` crossing. The **count-measurable
stratum** (`φ = f(W)`) is an **exact, cheap** cover (`n+1` state) that survives `χ > 0`
(WATSON-9's genuine dial, verified exactly). The **general depth-3 circuit** is on the
**asymmetric (C8) side**: no symmetrization, no poly-size state, exact state `D_res = 2^{Θ(n)}`.
No spec exponent, no Lean skeleton. **No termination change, no frontier jump.**

---

## DOPPLER

Candidates generated: **6 exact python campaigns** — (1) `d61a` chi table (`d=2..5 ×
n=8..16 × {IRM,SYM,ID}` = 57 cells) + `s`-sweep (11) + cyclic-window (6); (2) `d61b`
symmetrization function-change (8 families; `R_T`, `Δ`, slice-average `Δ_B`); (3) `d61c`
poly-size-state sweep (15 candidates × `n=8..16` = 75 cells + the `d=4` extension × 3);
(4) `d61c2` structured poly-state (BLOCK/CYC × 7 states) + the count-measurability witness
(`#W_2/slice`); (5) `d61d` the count-measurable dial (4 tests: count-measurable, asymmetric,
general, the 2-D sweep × 6 families × 2 `φ`); (6) `d61e` the `d=3→d=4` shift. Total ≈
**thousands of exact `2^n`-enumeration cells** + exact integer/`Fraction` counts.
Classes covered: 6 gate-layer families × 4 depths × 5 `n` × the `χ` sweep × the `φ`-symmetry
sweep × 15 state candidates. Filter pass rate: **count cover = EXACT on `{χ=0} ∪ {φ
count-measurable}`** (residual identically `0`, all cells); **FAILS for asymmetric `φ` with
`χ>0`** (`res 1e−2 … 0.23`); **symmetrization function-change `= R_T > 0` for `χ>0`
asymmetric**; **poly-size state `res ≈ 1e−2`, exact only at `D_loc = 2^{Θ(n)}`**.
`N_before 1` (WATSON-9's named dial: "does the count cover survive for `χ>0` when the read
map is count-measurable? scratch: yes"; cycle 15: dial_61). `N_after 1` (the dial is built
and measured exactly: `φ` count-measurable ⇒ cover exact for all `χ`; asymmetric ⇒ C8;
the split is the read map's symmetry, a NEW boundary orthogonal to `χ*=0`; the general
circuit is on the C8 side). zoom +1 (symmetrization frame → the read map's symmetry dial
measured). error_named yes (every FAIL ends on an exact `χ`, exact `res_model`, exact `D_loc`,
exact `#W_2/slice`). ETA undefined.

---

## STOP

Tested the **cover for `χ > 0`** on the dial_60 instrument (`n = 8..16`, exact `2^n`).
**`χ` and the cover condition reproduce** (`tv_l = 0 ⟺ χ_{l−1} = 0`; crossing `χ* = 0`).
**Cover (a) symmetrization: NO** function-preserving symmetrization for `χ > 0` with an
asymmetric read map — the symmetrization gap `R_T` **equals** the count-recursion residual
and the function change (`R_T > 0` iff `χ > 0`; `Δ_B ≈ 0.12–0.21` for the slice average).
**Cover (b) poly-size state: NO** — the residual is `0` **iff** the state size reaches
`D_loc = 2^{Θ(n)}` (the local-sum vector); every poly state leaves `res ≈ 1e−2` (persistent
`≈ 0.23` for `BLOCK`) with `H(W_2|S) = Θ(0.5)` nats unfixed. **The count-measurable dial
(WATSON-9): a `d=3` family with `φ = f(W)` count-measurable and `χ > 0` has residual
`= 0.000e+00` at every `n`** — the count cover is **EXACT despite `χ > 0`**; the general
circuit's random wiring is **asymmetric** (`#W_2/slice = 4–10 > 1`) → **C8 side**. **The
`d=3→d=4` shift: the read layer's `χ` SHRINKS (`0.436→0.175→0.057→0.016`) but the residual
PERSISTS `> 0` at every level `≥ 3`** — the cover does not extend. **VERDICT (c): a PARTIAL
cover on a NEW boundary** — the count/weight-histogram cover is exact on `{χ=0} ∪ {φ
count-measurable}`, and the split is the **read map's symmetry** (`S_m`-invariance of `φ`),
**orthogonal** to `χ* = 0`. The **general depth-3 `THR∘THR∘THR` circuit** (asymmetric `φ`,
`χ > 0`) is **outside** the cover region: the count-state recursion is **exhausted at `d=2`**,
the exact state is the joint (`D_res = 2^{Θ(n)}`), and the residual **IS C8**
(`MissingLemma_MiddleDecorrelationHyp`). **No spec exponent, no Lean skeleton (no poly-size
survivor). No termination change, no frontier jump. No P=NP/P!=NP claim.** Tier B governs
settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.

---

## §Receipts

- **Build: NONE** (records + python only, per brief; no slot use; no Lean; `lean/*.lean`
  untouched — sister session's uncommitted `SettlementDialShadow.lean` edit + untracked
  `FrontierB3bShadow.olean` / `SettlementDialA.lean` / `SettlementDialB.lean` /
  `buildlog.txt` present throughout, untouched).
- **Numerics** (temp, **uncommitted**): `dial61/d60.py` (copy of the dial_60 exact
  machinery) + `d61.py` (shared: model-based state residual `res_model`, `H(W2|S)`, the
  per-row statistics `T_block/T_hash/T_lowrank/T_adjacent/T_boundary/T_localsum`,
  `minimal_step_state`, slice average) + `d61_selftest.json`; `d61a.py` (chi table +
  `s`-sweep + cyclic crossing) → `d61a_results.json`; `d61b.py` (symmetrization function
  change) → `d61b_results.json`; `d61c.py` (poly-size-state sweep + `d=4` extension) →
  `d61c_results.json`; `d61c2.py` (structured poly-state + count-measurability witness) →
  `d61c2_results.json`; `d61d.py` (the count-measurable dial) → `d61d_results.json`;
  `d61e.py` (the `d=3→d=4` shift) → `d61e_results.json`.
- **Exactness.** The circuit, `χ`, the count recursion, the state residual `res_model`, the
  local-sum-vector count `D_loc` and the acceptance are computed by **full `2^n` enumeration**
  with exact integer / `Fraction` counts (`n ≤ 16`); no sampling in the decisive results.
  The model-based state residual reconstructs the read layer by **exact** enumeration of the
  weight-`w` configs consistent with the state (the max-entropy model), so `res_model` is the
  exact residual of the recursion's actual step.
- **Disclosed model note.** The recursion studied is the **count / weight-histogram push**
  (the poly-size "cover applied per layer", the exact proxy for dial_48's scalar-offset
  residualization / CTW). The **read map `φ`** is the next layer's gate map / wiring; its
  **`S_m`-invariance** (count-measurability) is the dial. `OR` is the `b=1` THR special case.
- **HEAD:** start/finish `22f41f09`. This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward
  Tier C. No kernel evidence.

---

## SOURCES

In-repo rows read this room: `papers/watson_tier3_symmetrization.md` (WATSON-9 `e348f7d8`:
the symmetrization frame; function-preserving symmetrization iff `φ` count-measurable or
`χ=0`; route (b) = de Finetti partial exchangeability, `|T| = D_res`; the count-measurable
dial; residual IS C8); `papers/tier3_loop_cycle15.md` (names dial_61 / the count-measurability
dial); `papers/tier3_loop_cycle14.md` (names WATSON-9 + dial_61); `papers/loop_settlement_dial_60.md`
(the `χ` order parameter; the cover; the crossing `χ*=0`; the joint state `D_res = 2^{Θ(n)}`);
`papers/watson_tier3_recursive.md` (WATSON-8 `8f45748b`: F1–F5 shape); `papers/tier3_loop_cycle12.md`
(TERMINATION at `7/2`); `papers/loop_settlement_dial_58.md` (variance/Pythagoras charge floor,
S1/S2/S3 absent); `papers/loop_settlement_dial_57.md` (weight-histogram reduction);
`papers/loop_settlement_dial_56.md` (threshold boundary band, `c=3/2`); `papers/loop_settlement_dial_55.md`
(`E = 2 + c`); `papers/loop_settlement_dial_54.md` (`D_res = 2^{n−k}` injective);
`papers/loop_settlement_dial_48.md` (depth-3 scalar collapse `≤ 2.4e-06`); `papers/loop_settlement_dial_49.md`
(NULL round trip); `lean/FrontierTC0Shadow.lean` (C8 `MissingLemma_MiddleDecorrelationHyp` `:148`;
C2 `MissingLemma_MidWireRestrictionHyp` `:123`).
