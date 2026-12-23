# Loop settlement_dial_62: GROUND-TEST of candidate `T` states/transforms for `χ>0` — the GROUND (exact `P[top=1]`, full `2^n`) decides. Verdict: for the **general depth-3 circuit** (random wiring, `χ_1>0`) **NO poly-RANGE state reaches residual 0**; the only exact states (the **local-sum vector** and the **weight histogram**) have **POLY DESCRIPTION but EXPONENTIAL RANGE** (`log₂|S| ≈ 0.83 n`); every **non-natural** candidate (PRF/advice/learned) does **nothing** the natural ones cannot; and a **PARTIAL cover** is confirmed on the **count-measurable stratum** (`φ=f(W)`, state `n+1`).

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object (Tier B
governs settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned but
carried open). **Python-first** per user rule. **Records + python only**; scripts in
temp (`…\Temp\opencode\dial62\`, **uncommitted**). **No Lean build; `lean/*.lean` NOT
touched** (sister session's uncommitted `lean/SettlementDialShadow.lean` edit + untracked
`lean/FrontierB3bShadow.olean` / `lean/SettlementDialA.lean` / `lean/SettlementDialB.lean`
/ `lean/buildlog.txt` present throughout, untouched). **No P=NP/P!=NP claim**, no TC0 claim.

HEAD check: start **`92b5379d`** (`papers tier3_loop_cycle18: WATSON-10 (c5065e4b) — the
non-natural T is the UNBOUNDED OPEN PROBLEM … FINAL TERMINUS for the carried track; no new
room (would rename); carried-blocker, no kernel evidence, no P=NP/P!=NP claim`). Finish HEAD
**`92b5379d`** (this room commits only its own record).

**User steer (2026-12-23):** *"just test it with the ground let the ground decide"* — the
method: **search never certifies, generation never self-certifies, the GROUND certifies.**
This room is that test: instead of a source declaring whether a poly-size `T` exists, the
**ground = exact `P[top=1]` by brute force over `2^n`** adjudicates every candidate.

```
DECIDES:     the depth-d recursion EXCH (state = layer-count distribution; step =
             exchangeable-given-count; top = count>=theta) is EXACT at d=2 and INEXACT
             at d=3 because the read layer is non-exchangeable (chi>0).  T = a POLY-SIZE
             state/transform meant to make EXCH exact at d=3 (and d=4).  We generate a
             SPREAD of candidate T states (a..m, equidistant across the design space),
             compute the EXACT recursion residual vs the ground P[top=1], and let the
             ground decide.  GROUND RESULT: for the general (random-wiring) depth-3
             circuit NO poly-RANGE T reaches residual 0 -- the floor persists (~1e-2,
             decaying ~n^-1 for the exchangeable IRM ensemble); the only exact states
             (local-sum vector, weight histogram) have POLY DESCRIPTION but EXPONENTIAL
             RANGE (log2|S| ~ 0.83n); the moment state reaches 0 only with k growing
             (~n/2); non-natural candidates (PRF/advice/learned) add nothing; the
             count-measurable stratum (phi=f(W)) is an exact poly (n+1) cover -> PARTIAL.
HOURS:       4 exact python campaigns (ground P[top=1] + brute-force validation; the
             a..m candidate x n=8..16 sweep; the supplements S1 count-measurable dial /
             S2 moment-exactness / S3 range-vs-description / S4 d=4 propagation; the
             family floor table); no kernel build.
PRIOR CASE:  dial_61 (cover exact on {chi=0} U {phi count-measurable}; asymmetric = C8;
             D_res=2^Theta(n)); WATSON-10 (non-natural T = the UNBOUNDED OPEN PROBLEM,
             not a bounded stratum); WATSON-9 (no function-preserving symmetrization for
             chi>0; route (b)=de Finetti partial exchangeability, |T|=D_res); dial_60
             (order parameter chi; crossing chi*=0; joint state 2^Theta(n)); dial_59
             (the recursion state/step/base/top); dial_56/57/58 (boundary band / weight
             histogram / variance charge); dial_54 (D_res=2^{n-k}).
ANALOGUE:    de Finetti partial exchangeability (a sufficient statistic T makes the layer
             a mixture of uniforms on the T-level-sets; the count is T=W; the general
             layer needs the arrangement); the Reynolds operator; the microcanonical
             ensemble (a coarse count is exact iff the arrangement given the count is
             uniform); the covering/partition view of a state (a state is a partition of
             the input set; poly-range = poly-many cells).
LIMIT:       at n->inf the floor for the exchangeable IRM ensemble decays (~n^-1) but is
             never 0, and for structured families persists (CYC ~1e-2; dial_60/61 BLOCK
             ~0.23); log2 D_loc stays ~0.83n (exponential RANGE) while the description
             stays O(n log n) bits.  No fixed-parameter (poly-RANGE) candidate reaches 0.
```

---

## HONEST FRAMING (stated up front)

`dial_60`/`dial_61`/`WATSON-9`/`WATSON-10` fixed the residual: the depth-3 count recursion
EXCH is **exact on `{χ=0} ∪ {φ count-measurable}`**, and for the **general asymmetric read
map** it fails with minimal state `D_res = 2^{Θ(n)}`; the residual **IS C8**; WATSON-10 typed
the non-natural `T` as the **unbounded open problem** (no known object is the state). The
user steer this room: **do not let a source (WATSON) certify; let the GROUND certify** — build
the exact `P[top=1]` ground by brute force and run a broad candidate spread through it.

**Result, clean and decisive.** The ground decides:

1. **GROUND.** Exact `P[top=1]` by full `2^n` enumeration for the depth-3 and depth-4
   families (`n=8..16`) and depth-5 (`n=8,10,12`), **brute-validated** against an independent
   pure-Python bitmask count (`n=8,10`, IRM/SYM/ID, `d=2,3`: all 12 cells agree to `1e-12`).
2. **The candidate spread (a..m).** The natural poly-parameter candidates — count, block,
   hash, low-rank, boundary, correlation, random-projection, PRF/PRG, learned — leave a
   **residual `> 0` at every `n`**, decaying slowly but **never 0**. The only candidates that
   reach residual **0** are (i) the **local-sum vector** and the **weight histogram** (both
   **exponential RANGE**, `log₂|S| ≈ 0.83 n`), (ii) **fixed-parameter candidates that happen to
   saturate at `|S| ≈ D_loc`** (small-`n` artifact — they fail as `n` grows), and (iii) the
   **moment state with `k` growing** (`k_min = 2,3,3,4` at `n=8,10,12,14`).
3. **Non-natural (j,k,l).** The **PRF/PRG** state does **no better** than a random hash
   (residual `≈1e-2`); the **advice** (ground-conditional) state gives residual **0 for ANY
   state** — including a constant — by the **law of total probability**, so it is the
   **ground read back**, not a recursion (a **falsifier**); the **learned** best-of-bank state
   does **no better** than a random hash. **No non-natural candidate does anything the natural
   ones cannot.**
4. **Partial (c).** The **count-measurable** read map (`φ = f(W)`) is an **exact poly cover**
   (`residual = 0`, state `n+1`) at every `n` — the ground confirms the conditional stratum.
5. **`d=4` propagation.** Applying even the **exact** state at layer 1 leaves the **depth-4
   top gap `> 0`** (the layer-2→3 step is still inexact) — the cover does not extend.
6. **Persistence.** The count-state residual `tv_l2 > 0` at every `n`; `d=4,5` residuals
   persist — **not** a small-depth artifact.

**Verdict: (b) NO poly-RANGE `T` works for the general circuit — with the exact floor —
plus (c) a PARTIAL/conditional `T` (the count-measurable stratum), plus one sharp
clarification:** the exact states are **poly-DESCRIPTION / exponential-RANGE**, so the
verdict depends on the notion of "size"; under the **recursion-relevant notion (the state's
RANGE, which the recursion must carry as a distribution)** the answer is **(b)**.

---

## §1. THE GROUND — exact `P[top=1]` (brute force, `2^n`)

**Circuit.** `n` variables; depth `d` = number of threshold layers. layer 0 `= x ∈ {0,1}^n`
uniform; layer `l = 1..d−1`: `m = n` gates, gate `i = 1[ Σ_{j∈S_{l,i}} y^{l−1}_j ≥ b ]`,
`S` a random `s`-subset, `b = s//2+1`; top `= 1[ Σ_j y^{d−1}_j ≥ θ ]`. Family **IRM**
(iterated random-subset majority), `s = n//2+1`, `θ = n//2+1`. Exact by full `2^n`
enumeration.

**Table 0 — the GROUND `P[top=1]` (exact).**

| `n` | d=3 | d=4 | d=5 |
|---|---|---|---|
| 8  | 0.488281 | 0.496094 | 0.500000 |
| 10 | 0.252930 | 0.249023 | 0.244141 |
| 12 | 0.493896 | 0.498291 | 0.499512 |
| 14 | 0.272461 | 0.263611 | — |
| 16 | 0.492599 | 0.497238 | — |

**Validation.** `numpy` `2^n` enumeration vs an **independent pure-Python bitmask** count
(all `2^n` inputs, layers by hand) agree to `<1e-12` on all 12 cells
(`n=8,10 × {IRM,SYM,ID} × d=2,3`). The ground is brute-force, not modelled.

**The recursion and the residual.** The count recursion EXCH: `ν_0 = Bin(n,½)`,
`ν_l = exch_step(ν_{l−1})`, top `= P[ν_{d−1} ≥ θ]`. A **candidate `T`** is a state of the
**read layer** (layer 1 for `d=3`); the recursion's step reconstructs the read layer by the
**max-entropy model** "uniform over weight-`W_1` configs consistent with `T`", pushes it
through the next layer, and we compare the predicted next-count distribution to the true one:
```
res_model(T) = TV( true dist(W_2) , Σ_S P(S)·P_model(W_2 | S) ) ,
top_gap(T,θ) = | P_true[W_2 ≥ θ] − P_pred[W_2 ≥ θ] |      (the gap vs the GROUND).
```
`res_model = 0` ⇔ the recursion's step is exact ⇔ the candidate `T` WORKS. (The `top_gap` alone
can vanish by a threshold coincidence — e.g. dial_61's CYC `s=6` — so the arbiter is
`res_model`; both are reported.)

---

## §2. THE CANDIDATE SPREAD (a..m) × `n` — the GROUND's residual table

Each candidate is a poly-parameter **state** `T(Y)` of the read layer; `|S| = #distinct
(W_1,T)` values (**the RANGE** the recursion must carry). "best" = the parameter minimizing
`res_model` (the best case for that family). Exact, IRM, `d=3`.

**Table 1 — candidate × `n`, best-over-params `res_model` | `|S|` (exact).**

| family | n=8 | n=10 | n=12 | n=14 | n=16 | reaches 0? | state size |
|---|---|---|---|---|---|---|---|
| **a** count (`W_1`) | 2.2e−2 \| 9 | 1.6e−2 \| 11 | 1.1e−2 \| 13 | 1.1e−2 \| 15 | 5.3e−3 \| 17 | **NO** | poly (`n+1`) |
| **b** block (nblk grid) | 0.0e+0 \| 102 | 1.1e−2 \| 211 | 1.0e−2 \| 682 | 7.4e−3 \| 1613 | 4.2e−3 \| 79 | only n=8 (saturate) | poly→exp |
| **c** hash (K grid) | 1.3e−2 \| 81 | 1.5e−2 \| 105 | 1.0e−2 \| 160 | 1.1e−2 \| 104 | 5.4e−3 \| 118 | **NO** | poly |
| **d** low-rank (r grid) | 0.0e+0 \| 102 | 0.0e+0 \| 255 | 0.0e+0 \| 1020 | 5.5e−4 \| 3201 | 6.3e−4 \| 12122 | only while saturating | poly→exp |
| **e** moment (k grid) | 0.0e+0 \| 72 | 0.0e+0 \| 168 | 0.0e+0 \| 647 | 0.0e+0 \| 1661 | 0.0e+0 \| 5137 | **only k growing** | exp |
| **f** boundary (dial_56) | 2.5e−2 \| 29 | 1.5e−2 \| 40 | 1.1e−2 \| 70 | 1.1e−2 \| 79 | 5.1e−3 \| 104 | **NO** | poly |
| **g** corr (dial_58) | 1.2e−2 \| 79 | 9.9e−3 \| 192 | 1.2e−2 \| 643 | 7.8e−3 \| 1805 | 5.0e−3 \| 3971 | **NO** | poly→exp |
| **h** weight-hist | 0.0e+0 \| 73 | 0.0e+0 \| 168 | 0.0e+0 \| 647 | 0.0e+0 \| 1661 | 0.0e+0 \| 5137 | **YES (exact)** | **exponential** |
| **i** randproj (D grid) | 0.0e+0 \| 102 | 0.0e+0 \| 255 | 0.0e+0 \| 1020 | 1.8e−4 \| 3200 | 6.0e−4 \| 12145 | only while saturating | poly→exp |
| **j** PRF/PRG | 1.8e−2 \| 98 | 1.6e−2 \| 210 | 1.0e−2 \| 466 | 1.1e−2 \| 684 | 5.3e−3 \| 838 | **NO** | poly |
| **k** advice (ground-cond) | 0.0e+0 | 0.0e+0 | 0.0e+0 | 0.0e+0 | 0.0e+0 | trivially (falsifier) | poly |
| **l** learned (best bank) | 6.5e−3 \| 86 | 1.1e−2 \| 153 | 8.7e−3 \| 286 | 8.3e−3 \| 365 | 4.4e−3 \| 442 | **NO** | poly |
| **exact** local-sum vector | 0.0e+0 \| 102 | 0.0e+0 \| 255 | 0.0e+0 \| 1020 | 0.0e+0 \| 3201 | 0.0e+0 \| 12154 | **YES (exact)** | **exponential** |

**Reading.**
- **Every genuinely poly-RANGE candidate leaves `res_model > 0` at every `n`.** The count,
  hash, boundary, PRF, learned families sit at `≈ 1e−2` (`n=12`), decaying to `≈ 5e−3`
  (`n=16`) for the exchangeable IRM ensemble — a finite-`n` concentration effect — but
  **never 0**.
- **The `res_model = 0` cells are either exponential-RANGE (h, exact) or a small-`n`
  saturation.** `block nblk=8` is exact only at `n=8` (where `nblk=m` = the whole layer);
  `lowrank r=4` and `randproj D=8` are exact while their range saturates at `D_loc` and
  **fail as `n` grows** (`lowrank r=4`: `0` at `n≤12`, `5.5e−4` at `n=14`; `randproj D=8`:
  `0` at `n≤12`, `1.8e−4` at `n=14`). This is the ground killing fixed-parameter candidates:
  a fixed parameter cannot keep up with `D_loc = 2^{Θ(n)}`.
- **The moment state needs `k` growing.** `k_min = 2, 3, 3, 4` at `n = 8, 10, 12, 14`
  (Table 4) — the power sums determine the multiset `{L_i}` (hence `W_2`) only once `k` reaches
  the number of distinct local-sum values (`≈ n/2`). **Not a fixed-parameter poly state.**
- **The exact states (h, local-sum vector) are exponential-RANGE** (`log₂|S| ≈ 0.83 n`,
  Table 4) — consistent with dial_61's `D_res = 2^{Θ(n)}`.

---

## §3. THE NON-NATURAL CANDIDATES (j, k, l) — the ground's answer

The user asked specifically whether a **non-natural** candidate does something the natural
ones cannot. The ground says **no**:

- **(j) PRF/PRG-derived state.** A keyed polynomial hash over the read layer (a PRF-like
  signature). Residual `≈ 1.6e−2 … 5.3e−3` across `n` — **statistically identical to a
  random hash (c)**. A pseudorandom state is no more informative than a random one; the
  ground cannot distinguish them (as expected — that is what pseudorandom means).
- **(k) ADVICE / lookup (non-uniform).** Defined as the state `(W_1, signature)` whose model is
  the **TRUE conditional `P(W_2 | S)` read from the ground**. The ground returns **residual
  `= 0` for every state — including a constant one** — by the **law of total probability**
  (`Σ_S P(S) P(W_2|S) = P(W_2)` identically). **This is the ground read back, not a
  recursion.** It is a **falsifier**: "advice" that is allowed to encode the answer is not a
  candidate `T`; the recursion's step must **derive** `P(W_2|S)` from the structural
  (exchangeable) assumption, not from the ground joint. The ground exposes the triviality.
- **(l) LEARNED statistic.** Best-of-a-bank (120 seeds, `K=32`) non-uniform signature chosen
  **using the ground** to minimize the residual. Best residual `≈ 6.5e−3 … 1.1e−2` — **no
  better than a random hash**, never 0. Fitting a poly signature to the ground does not reach
  exactness.

**Ground verdict on non-natural `T`.** No non-natural candidate (PRF, advice, learned)
**does anything the natural ones cannot**: the PRF and learned states match a random hash;
the advice state is the ground itself. This **confirms WATSON-10 from the ground up** — the
non-natural `T` is not exhibited by any object the ground can test; the poly-size `T` remains
the wall.

---

## §4. THE PARTIAL / CONDITIONAL `T` (candidate m) — the count-measurable stratum

Build a `d=3` family whose read map `φ` is **count-measurable** (`φ = f(W_1)`): every
layer-2 gate reads the **whole** layer 1 (`gate = 1[W_1 ≥ th_g]`, `S_m`-invariant), while the
read layer itself has `χ_1 > 0`.

**Table 3 — the count-measurable dial (exact).**

| `n` | `χ_1` | `res[φ count-measurable]` | `|S|` |
|---|---|---|---|
| 8  | 0.3193 | **0.000e+00** | 9 |
| 10 | 0.3797 | **0.000e+00** | 11 |
| 12 | 0.4363 | **0.000e+00** | 13 |
| 14 | 0.4459 | **0.000e+00** | 15 |
| 16 | 0.4845 | **0.000e+00** | 17 |

**Reading.** `φ` count-measurable ⇒ residual **0** for **every `χ`** (including `0.48`), with
a **poly state `|S| = n+1`**. This is the **PARTIAL cover** — the ground confirms dial_61's
conditional stratum `{χ=0} ∪ {φ count-measurable}`. The **general** circuit's random wiring is
**asymmetric** (`#W_2/slice > 1`) and falls on the **C8 side** (no poly-RANGE `T`).

**Structured alignment (secondary).** For a **structured** circuit whose read map's structure
matches a poly partition, a matching poly state can also be exact (e.g. `BLOCK s=3` with a
block state aligned to the gates, `|S|` small). This is the **same boundary** — exactness
turns on the **read map's symmetry/alignment**, not on the state's size per se; the **general
random wiring has no such alignment**, so its local sums need the **full local-sum vector**
(exp range).

---

## §5. DESCRIPTION vs RANGE — the sharp clarification the ground forces

A candidate `T` has two "sizes":
- **DESCRIPTION length**: bits to write down `T(Y)` for one read layer.
- **RANGE**: `|S| = #distinct (W_1,T)` values — the support the **recursion must carry as a
  distribution** across levels.

**Table 4 — the exact states: poly DESCRIPTION, exponential RANGE.**

| `n` | `D_loc` (local-sum range) | `log₂ D_loc` | `log₂ D_loc / n` | local-sum description (bits) | moment `k_min` (exact) | moment `|S|`@exact |
|---|---|---|---|---|---|---|
| 8  | 102 | 6.67 | 0.834 | 20.7 | 2 | 72 |
| 10 | 255 | 7.99 | 0.799 | 28.1 | 3 | 168 |
| 12 | 1020 | 9.99 | 0.833 | 36.0 | 3 | 647 |
| 14 | 3201 | 11.64 | 0.832 | 44.4 | 4 | 1661 |
| 16 | 12154 | 13.57 | 0.848 | 53.2 | — | — |

**Reading.** The local-sum vector (and the weight histogram) is **cheap to DESCRIBE**
(`n·log₂(s+1) ≈ O(n log n)` bits — 53 bits at `n=16`) but has **exponential RANGE**
(`log₂|S| ≈ 0.83 n`). A **recursion** must carry the **distribution over the range** (it does
not see the actual config — it has a count distribution), so its state space is `2^{Θ(n)}`.
**This is the crux:** the exact state is **poly-DESCRIPTION but exponential-RANGE**; under the
recursion-relevant notion of "size" (**RANGE**), the verdict is **(b) no poly-size `T`**. Under
the description notion the local-sum vector is "poly-size", but it is **not trackable** by a
poly recursion. The ground makes this fork explicit — and it is **not** a loophole: dial_61's
`D_res = 2^{Θ(n)}` is exactly this **RANGE**.

---

## §6. PERSISTENCE — `d = 3, 4, 5` and the `n`-sweep

**Table 5 — the count-state per-level residual `tv_l` and the top gap (exact).**

| `n` | `tv_l2` (d=3) | top gap | `tv_l2, tv_l3` (d=4) | top gap | `tv_l2..tv_l4` (d=5) | top gap |
|---|---|---|---|---|---|---|
| 8  | 2.25e−2 | 3.8e−3 | 2.25e−2, 3.49e−2 | 1.6e−3 | …, 1.89e−2 | 2.0e−3 |
| 10 | 1.56e−2 | 3.9e−4 | 1.56e−2, 1.65e−2 | 5.0e−3 | …, 7.24e−3 | 4.0e−3 |
| 12 | 1.14e−2 | 3.2e−3 | 1.14e−2, 1.14e−2 | 1.3e−3 | …, 8.69e−3 | 4.0e−4 |

**Table 5b — `d=4` propagation (candidate `T` at layer 1, EXCH push to layer 3, vs ground).**

| candidate at layer 1 | n=8 top gap | n=10 | n=12 | n=14 |
|---|---|---|---|---|
| count | 1.60e−3 | 4.99e−3 | 1.31e−3 | 5.58e−3 |
| PRF | 1.55e−3 | 3.32e−3 | 1.84e−3 | 5.87e−3 |
| **exact local-sum (`res_step2=0`)** | **1.07e−3** | **4.94e−3** | **4.68e−4** | **2.17e−3** |

**Reading.** `tv_l2 > 0` at **every `n`** and **every depth `≥3`**; the residual **persists**
(depth-stratum change, **not** a small-depth artifact). Even with the **exact** state at layer 1
(`res_step2 = 0`), the **`d=4` top gap stays `> 0`** — the layer-2→3 step reads a **new**
non-exchangeable layer, so the cover does not extend one level. This reproduces dial_61 §5.

---

## §7. THE FLOOR — best poly-RANGE candidate per family

**Table 6 — the floor (best fixed-poly candidate) vs the exact state (exact).**

| family | `n` | `χ_1` | floor `res` (best poly) | exact `res` | exact `|S|` |
|---|---|---|---|---|---|
| IRM | 8  | 0.319 | 7.8e−3 | 0 | 102 |
| IRM | 10 | 0.380 | 1.6e−2 | 0 | 255 |
| IRM | 12 | 0.436 | 7.1e−3 | 0 | 1020 |
| IRM | 14 | 0.446 | 8.5e−3 | 0 | 3201 |
| CYC `s=3` | 10 | 0.557 | 4.9e−3 | 0 | 334 |
| CYC `s=3` | 12 | 0.656 | 1.5e−2 | 0 | 1046 |
| CYC `s=3` | 14 | 0.727 | 1.2e−2 | 0 | 3308 |

**Reading.** The **floor** for the general IRM ensemble is `≈ 1e−2` (decaying `~n^{−1}` —
a finite-`n` concentration effect), and for the structured CYC family it **persists `≈ 1e−2`**
(never decaying to 0). The **exact** state gives `0` only at **exponential range**
(`log₂|S| ≈ 0.83 n`). (dial_60/61 report `≈ 0.23` for the `BLOCK` family — the floor is
**family-dependent**, as dial_60 found.)

---

## VERDICT (the GROUND's)

**(1) The ground.** Exact `P[top=1]` by brute force (`2^n`), `d=3,4` (`n=8..16`), `d=5`
(`n=8..12`), **validated** against an independent pure-Python count. §1.

**(2) The candidate spread.** Across **13 families** (a..m) the ground finds: **every
genuinely poly-RANGE candidate leaves residual `> 0` at every `n`**; the `res_model = 0` cells
are **either exponential-RANGE (h / local-sum) or small-`n` saturation** (block/low-rank/rand-
projection exact only while their range saturates at `D_loc`, failing as `n` grows); the
**moment** state reaches 0 only with `k` **growing** (`≈ n/2`). §2.

**(3) Non-natural (j,k,l).** **PRF ≈ random hash**; **learned ≈ random hash**; **advice is the
ground read back** (residual 0 for any state, by the law of total probability) — a **falsifier**,
not a candidate. **No non-natural candidate does anything the natural ones cannot.** This
**confirms WATSON-10 from the ground.** §3.

**(4) The partial/conditional `T` (c).** The **count-measurable** read map (`φ=f(W)`) is an
**exact poly cover** (residual 0, state `n+1`) for every `χ`. The **general random-wiring**
circuit is **asymmetric** → C8 side. §4.

**(5) Description vs range.** The exact states are **poly-DESCRIPTION, exponential-RANGE**
(`log₂|S| ≈ 0.83 n`; description `O(n log n)` bits). The recursion must carry the **range** →
verdict **(b)**. §5.

**(6) Persistence.** `tv_l2 > 0` at every `n`; `d=4,5` residuals persist; the `d=4` gap
persists even with the exact state at layer 1. **Not** a small-depth artifact. §6.

### Verdict: **(b) NO poly-RANGE `T` works for the general circuit — with the exact floor —
### plus (c) a PARTIAL/conditional `T` (the count-measurable stratum).**

- **(a) is FALSE for the general circuit.** No candidate of poly **RANGE** reaches
  `res_model = 0` at `d=3` (or `d=4`). The **exact floor** is the count/`corr` residual:
  `≈ 1e−2` (IRM, decaying `~n^{−1}`), persisting `≈ 1e−2` for structured families
  (dial_60/61: `≈ 0.23` BLOCK). **Scoped exhaustion:** for the general (random-wiring,
  asymmetric-`φ`, `χ_1>0`) depth-3 circuit, the count-state recursion is **exhausted at
  `d=2`**; the exact state is the **local-sum vector / weight histogram** at **exponential
  range** (`D_res = 2^{Θ(n)}`); the residual **IS C8** (`MissingLemma_MiddleDecorrelationHyp`).
- **(c) holds on the conditional stratum.** The **count-measurable** read map (`φ=f(W)`) — and
  more generally a read map whose structure **aligns** with a poly partition — admits an
  **exact poly-RANGE `T`** (state `n+1`). This is dial_61's **read-map-symmetry** boundary,
  **orthogonal** to `χ*=0`.
- **Sharp clarification (the ground's fork).** The exact states are **poly-DESCRIPTION /
  exponential-RANGE**; the verdict **(b)** is under the **recursion-relevant RANGE** notion.
  Under the description notion the local-sum vector is "poly-size" but **not trackable** by a
  poly recursion. Not a loophole; it **is** dial_61's `D_res`.

**Flag to the main session.** The **ground** independently certifies dial_61/WATSON-10: **no
poly-RANGE `T`** for the general depth-3 circuit; the exact state is **exponential-RANGE**
(poly-description); non-natural candidates add **nothing**; the **only** poly exact cover is
the **count-measurable / aligned** stratum. **No spec exponent, no Lean skeleton (no poly-size
survivor). No termination change, no frontier jump. No P=NP/P!=NP claim.**

---

## DOPPLER

Candidates generated: **4 exact python campaigns** — (1) `d62.py`: the **ground** `P[top=1]`
(`d=3,4` at `n=8..16`, `d=5` at `n=8..12`) + the **brute-force validation** (12 cells) + the
**a..m candidate × n sweep** (13 families, ~30 parameter cells per `n`, × `n=8..16` ≈ 450
cells) + the **depth sweep** (`d=3,4,5` × `n=8,10,12`); (2) `d62b.py`: the **supplements**
(S1 the count-measurable dial ×5 `n`; S2 the moment minimal exact `k`; S3 description-vs-range;
S4 the `d=4` propagation ×7 candidates ×4 `n`); (3) `d62c.py`: the **family floor** table
(IRM/BLOCK/CYC ×6 poly states × `n=8..14`); (4) `d62_table.py` (the summary). Total
**thousands of exact `2^n`-enumeration cells** + exact integer/Fraction counts.
Classes covered: **13 state families** (count, block, hash, low-rank, moment, boundary,
correlation, weight-histogram, random-projection, PRF/PRG, advice, learned, exact local-sum)
× 3 gate-layer families (IRM/BLOCK/CYC) × 3 depths × 5 `n`. Filter pass rate: **poly-RANGE
candidates = FAIL** (residual `> 0`, floor `≈ 1e−2` IRM / `≈ 1e−2` CYC / `≈ 0.23` BLOCK);
**exact states = PASS at exponential RANGE** (`log₂|S| ≈ 0.83 n`); **count-measurable = PASS
at poly RANGE** (`n+1`); **non-natural (PRF/learned) = FAIL, no better than random**;
**advice = trivially PASS but a falsifier (ground read back)**.
`N_before 1` (WATSON-10's named object: a non-natural poly-size `T`, "import unavailable
here"; the ground is the only certifier per the user steer). `N_after 1` (the ground is run
and decides: **no poly-RANGE `T`** for the general circuit; the exact state is poly-
description / exponential-RANGE; non-natural candidates add nothing; the count-measurable
stratum is the only poly exact cover). zoom +1 (WATSON frame → the **ground** verdict).
error_named yes (every FAIL ends on an exact `res_model`, exact `D_loc`, exact `χ_1`, exact
floor value). ETA undefined.

---

## STOP

Ran the **ground** (exact `P[top=1]`, brute force `2^n`, validated) over a **13-family
candidate spread** (a..m) of poly-size `T` states at `d=3` (and `d=4`). **GROUND VERDICT:
(b) NO poly-RANGE `T` works for the general (random-wiring) depth-3 circuit — with the exact
floor (`≈ 1e−2`, decaying `~n^{−1}` IRM; persisting `≈ 1e−2` structured) — plus (c) a
PARTIAL/conditional `T`** (the **count-measurable** read map `φ=f(W)`: exact, poly state
`n+1`). The only exact states (the **local-sum vector** and the **weight histogram**) have
**POLY DESCRIPTION but EXPONENTIAL RANGE** (`log₂|S| ≈ 0.83 n`); the recursion must carry the
**range**, so they are not poly-size recursions. The **non-natural** candidates (j PRF, k
advice, l learned) do **nothing** the natural ones cannot (PRF/learned ≈ random hash; advice
is the ground read back — a falsifier). The residual **persists** at `d=3,4,5` and every `n`;
the `d=4` gap persists even with the exact state at layer 1. **No spec exponent, no Lean
skeleton (no poly-size survivor). No termination change, no frontier jump. No P=NP/P!=NP
claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel
evidence.

---

## §Receipts

- **Build: NONE** (records + python only, per brief; no slot use; no Lean; `lean/*.lean`
  untouched — sister session's uncommitted `SettlementDialShadow.lean` edit + untracked
  `FrontierB3bShadow.olean` / `SettlementDialA.lean` / `SettlementDialB.lean` / `buildlog.txt`
  present throughout, untouched).
- **Numerics** (temp, **uncommitted**): `dial62/d62.py` (the ground `P[top=1]` + brute-force
  validation + the a..m candidate sweep + the depth sweep) → `d62_results.json`;
  `d62b.py` (the supplements S1–S4) → `d62b_results.json`; `d62c.py` (the family floor) →
  `d62c_results.json`; `d62_table.py` (summary). Reuses `dial60/d60.py` + `dial61/d61.py`
  + `dial61/d61d.py` (the exact circuit, `χ`, the count recursion, `exch_step`, the model
  residual).
- **Exactness.** The circuit, the ground `P[top=1]`, `χ`, the count recursion, the state
  residual `res_model`, the local-sum range `D_loc` and the acceptance are computed by **full
  `2^n` enumeration** with exact integer/`Fraction` counts (`n ≤ 16`); no sampling in the
  decisive results. The model-based state residual reconstructs the read layer by **exact**
  enumeration of the weight-`w` configs consistent with the state (the max-entropy model), so
  `res_model` is the exact residual of the recursion's actual step. The ground is
  **brute-validated** against an independent pure-Python bitmask count (12 cells, `<1e-12`).
- **Disclosed model note.** The recursion studied is the **count / weight-histogram push** (the
  poly-size "cover applied per layer", the exact proxy for dial_48's scalar-offset
  residualization / CTW). The **read map `φ`** is the next layer's gate map / wiring; its
  **`S_m`-invariance** (count-measurability) is the dial. The **advice** candidate is the
  ground-conditional model (a falsifier, not a recursion).
- **HEAD:** start/finish `92b5379d`. This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward
  Tier C. No kernel evidence.

---

## SOURCES

In-repo rows read this room: `papers/tier3_loop_cycle18.md` (WATSON-10: the non-natural `T` is
the unbounded open problem); `papers/watson_tier3_nonnatural.md` (WATSON-10 `c5065e4b`: no
known non-natural object is a candidate `T`; RR is a filter, not a verdict; the frame named,
the object unavailable); `papers/loop_settlement_dial_61.md` (the cover for `χ>0`; exact on
`{χ=0} ∪ {φ count-measurable}`; `D_res=2^{Θ(n)}`; `#W_2/slice=4–10`); `papers/tier3_loop_cycle17.md`
(dial_61); `papers/loop_settlement_dial_60.md` (the order parameter `χ`; the crossing `χ*=0`;
the joint state `2^{Θ(n)}`); `papers/loop_settlement_dial_59.md` (the recursion
state/step/base/top); `papers/watson_tier3_symmetrization.md` (WATSON-9 `e348f7d8`); dial_56
(boundary band `c=3/2`); dial_57 (weight-histogram reduction); dial_58 (variance charge
floor); dial_54 (`D_res=2^{n−k}`); dial_48 (depth-3 scalar collapse); dial_49 (NULL round
trip); `lean/FrontierTC0Shadow.lean` (C8 `MissingLemma_MiddleDecorrelationHyp` `:148`; C2
`MissingLemma_MidWireRestrictionHyp` `:123`).
