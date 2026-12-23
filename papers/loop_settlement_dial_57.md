# Loop settlement_dial_57: the boundary-measure functional `B(V)` for concrete NON-PRODUCT leaves — no escape; the threshold boundary band binds every leaf tested (the partition axis is terminal)

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object
(Tier B governs settlement). **Python-first** per user rule (exact filters kill
candidates in seconds; Lean only for survivors). **Records + python only**;
scripts in temp (`…\Temp\opencode\dial57\`, **uncommitted**). **No Lean build;
`lean/*.lean` NOT touched** (sister settlement-dial session owns
`lean/SettlementDialShadow.lean`; its uncommitted edit + untracked
`lean/FrontierB3bShadow.olean` / `lean/buildlog.txt` present throughout,
untouched). **No P=NP/P!=NP claim**, no TC0 claim.

HEAD check: start **`83228eff`** (`papers tier3_loop_cycle11: WATSON-6`), which
landed **mid-brief**: WATSON-6 `5e1f280f` shows the boundary band is a **known
mechanism** (Littlewood–Offord / Erdős anti-concentration, KKL/BKS/Bollobás–Leader
boundary layer, Nag Lemma A.3 / theorem A.4, active-plank IPS base `1+√2`,
Zhou–Li base `2`) — dial_56's "NEW obstruction" is **new in SCOPE only** — and
predicts the partition axis is **terminal** (escape relocates to the
*residual-charge axis*, Nag §7 item 1). Cycle-11 explicitly names this room:
*"dial_57 partition test pending."* **This room is that test; it confirms the
prediction.** Finish HEAD **`83228eff`** (this room commits only its own record).

---

## HONEST FRAMING (stated up front)

`dial_56` (`49648fff`/`7454e17f`) closed the **nonlinear non-coset count-move**
leaf class at `c = 3/2` (`α = 1/2`) and named the residual as a
**threshold-transverse NON-PRODUCT leaf** — a leaf whose live variety makes every
adversarial threshold cut it in measure `< c·L^{−1/2}` (the `A_L × A_R` product
broken). Cycle 11's `tier3_loop_cycle10.md` §"Build-out" gives this room the
explicit task: *"test concrete NON-PRODUCT leaves (affine subspaces,
error-correcting codes, low-degree varieties) for the boundary-measure bound."*

**Result, clean and decisive.** I formalise the boundary-measure functional
`B(V)` exactly, prove a **weight-histogram reduction** (the mixed difference
under the symmetric counting gate depends on a move pair only through its two
side-weights), and test **fourteen** concrete non-product leaves — affine
subspaces / linear codes, low-degree GF(2) varieties, Hamming balls and spheres,
parity / sum / rank constraints, random subsets, and an extremal two-half leaf.
**Every one has `B(V)·√L` converging to a positive constant** (`α = 1/2`, band
binds). The only leaf with `B(V) = 0` is the **degenerate** one with no
both-nonzero move (`Δ ≡ 0`), which is a single-restriction leaf and **not a
two-half object** (excluded by dial_54/dial_55). **No concrete non-product leaf
escapes the boundary band.** Three families (`sum=|u|+|v|=2`, `sphere r2`,
`ball r3`) show a *finite-`L`* least-squares slope just past `−1/2` (`c ≈ 1.51…1.54`)
— these are **artifacts**: extending to `L = 256` shows `B(V)·√L` converging to a
positive constant (`0.565`, `0.565`, `0.4235`). The cap is the **same** threshold
boundary band as dial_56 (a universal upper bound `B(V) ≤ Pr[Bin(2L,½) ∈ (4K+1)-band]`,
`K` = leaf max side-weight); **no new mechanism**. This **confirms WATSON-6**: the
partition axis is terminal, and the residual relocates to the residual-charge axis.

---

## §1. THE BOUNDARY-MEASURE FUNCTIONAL `B(V)` AND THE WEIGHT-HISTOGRAM REDUCTION

**Cell and leaf (dial_56 formalisation).** Native length `q = 2L`, minimal
faithful `r = 2` two-block cell (one live-left block, one live-right block of
length `L`). A **leaf** is a live variety / move set

```
   V  ⊆  {0,1}^L (left)  ×  {0,1}^L (right)  =  {0,1}^{2L},
```

i.e. a set of joint moves `m = (u,v)`; `z ∈ {0,1}^{2L}` is the uniform cell
centre; `m ~ Uniform(V)`. The adversarial bottom gate is the **symmetric counting
threshold** `T_θ(x) = 1[ popcount(x) ≥ θ ]`. The **mixed difference** (Nag
22774131 §3, the exact-score object; `u` touches only the left block, `v` only the
right):

```
   Δ_T(z,m) = T_θ(z+u+v) − T_θ(z+u) − T_θ(z+v) + T_θ(z)  ∈ {−1,0,1}.
```

**Definition (boundary-measure functional, "the `Δ ≠ 0` region").**

```
   B(V)  :=  max_θ  Pr_{ z ~ U({0,1}^{2L}),  m ~ U(V) } [ Δ_T(z,m) ≠ 0 ].
```

For a **product** leaf `V = A_L × A_R` this is exactly dial_56's `p(θ)`; for a
**non-product** `V` it is the new object the cycle-10 residual asks for.

**Exact weight-histogram reduction.** For a fixed move pair `(u,v)`, `Δ` depends
on `z` only through

```
   a  = popcount(z),   du = popcount(left^u) − popcount(left) = |u| − 2|u ∧ left|,
                       dv = popcount(right^v) − popcount(right) = |v| − 2|v ∧ right|.
```

Writing `x = |u ∧ left|`, `y = popcount(left) − x`, `x′ = |v ∧ right|`,
`y′ = popcount(right) − x′`, the four counts are independent Binomials,

```
   x ~ Bin(|u|,½), y ~ Bin(L−|u|,½), x′ ~ Bin(|v|,½), y′ ~ Bin(L−|v|,½),
   a = x+y+x′+y′,  du = |u|−2x,  dv = |v|−2x′.
```

Hence the **per-move-pair** value `p_θ(u,v)` depends **only on `(|u|,|v|)`**, and

```
   B(V)  =  max_θ  Σ_{w1,w2}  ( N(w1,w2) / |V| ) · p_θ(w1,w2),
   N(w1,w2) = #{(u,v) ∈ V : |u| = w1, |v| = w2}   (the joint weight histogram of V).
```

**Consequence.** `B(V)` is a functional of the leaf's **joint weight histogram
alone** — it is *blind* to the coupling between `u` and `v`. "Breaking the
product" (parity, rank, sum constraints) changes `N(w1,w2)` but gives **no new
lever**: whatever the coupling, `B(V)` is a `N`-weighted average of the same
per-weight values `p_θ(w1,w2)`. This is a **strict strengthening of dial_56**:
under the symmetric counting gate the product-breaking is *invisible* to the
mixed-difference measure. (The dependence is weight-only precisely because the
gate is a *symmetric* function of `popcount`; an asymmetric weighted gate would
lift it — but that is not the Nag count-move gate.)

**Exact band upper bound (universal, dial_56 band lemma).** `Δ ≠ 0` forces
`a ∈ [θ−2K, θ+2K]` with `K = max_{m∈V} max(|u|,|v|)`, and `a ~ Bin(2L,½)`, so

```
   B(V)  ≤  Pr[ Bin(2L,½) ∈ a (4K+1)-band ]  ≍  K/√L   (K = O(1));   ≍ 1  (K ~ L).
```

**Exactness.** `p_θ(w1,w2)` is computed exactly: (i) by the factorised law
`M1[du,s1]·M2[dv,s2]` (`s1 = x+y`, `s2 = x′+y′`) with a precomputed
`Δ`-truth table (fast, `L ≤ 16`), and (ii) for large `L` by
`p_θ = Σ_{x,x′} px[x]px′[x′] Σ_{a: Δ≠0} ps[a−x−x′]`, `ps = pmf(L−w1) ⊛ pmf(L−w2)`
(validated equal to a direct 4-fold joint enumeration at `L = 8,12`, exact
`< 1e−12`). `B(V)` is brute-validated against direct `z × m` enumeration for
`diag`, `parity`, `star` at `L = 3,4` (`match = True`, e.g. `diag` `L=3`
`0.406250 = 0.406250`). **Reproduction of the reference:** `B(star)·√L → 1.1284 =
2/√π` (`L = 8…256` rising `0.878 → 1.119`); the `L = 8` value `0.3103299` equals
dial_56's `star` `p` at `L = 8` to all printed digits.

---

## §2. THE EXACT `B(V)` TABLE PER NON-PRODUCT LEAF FAMILY

`L` = block length (`q = 2L`); `K` = leaf max side-weight; `B·√L` at
`L = 8,10,12,14,16` (exact); `slope_B = d log B / d log L` on `L = 8…16`;
`c = 1+α = 1 − slope_B`; "asympt" = the large-`L` limit of `B·√L` (§3). All
leaves are **genuinely non-product** unless marked control (`N(w1,w2)` is not of
the form `a(w1)a(w2)`).

| family | class | `K` | `B·√L` (8,10,12,14,16) | finite-`L` `c` | asympt `B·√L` | verdict |
|---|---|---|---|---|---|---|
| **star** (product ctrl) | control | 1 | 0.878,0.921,0.951,0.974,0.992 | 1.32 | **1.1284** (`2/√π`) | band binds |
| **subcube** (flat ctrl) | control | L | 0.886,1.002,1.107,1.203,1.292 | 0.96 | — (no decay) | band binds |
| diag code `{(u,u)}` | (i) affine sub | L | 1.005,1.107,1.202,1.290,1.373 | 1.05 | — | band binds |
| diag `wt≤1` | (i) affine sub | 1 | 0.987,1.013,1.031,1.044,1.054 | 1.41 | →1.128 | band binds |
| rand linear code `d=L` | (i) affine sub | L | 0.886,1.002,1.107,1.203,1.292 | 0.96 | — | band binds |
| parity (`\|u\|+\|v\|` even) | (iv) non-product | L | 0.995,1.101,1.197,1.286,1.370 | 1.04 | — | band binds |
| **sum `\|u\|+\|v\|=2`** | (iv) non-product | 2 | 0.592,0.587,0.583,0.580,0.578 | **1.536** | **0.565** | band binds |
| sum `≤2` (ball `r2`) | (iii) ball | 2 | 0.519,0.528,0.534,0.539,0.542 | 1.44 | →0.563 | band binds |
| **ball `r3`** | (iii) ball | 3 | 0.435,0.434,0.433,0.432,0.431 | **1.514** | **0.4235** | band binds |
| **sphere `r2`** | (iii) sphere | 2 | 0.592,0.587,0.583,0.580,0.578 | **1.536** | **0.565** | band binds |
| rank `≤1` (GF(2) 2-col) | (iv) non-product | L | 0.336,0.369,0.401,0.430,0.458 | 1.05 | — | band binds |
| minimal two-half | (v) extremal | 1 | 1.111,1.114,1.117,1.118,1.120 | 1.49 | **1.128** | band binds |
| random subset | (v) random | L | 0.885,1.002,1.108,1.203,1.292 | 0.96 | — | band binds |
| deg-2 variety (GF(2)) | (ii) low-degree | — | (small `L=4,5,6`: `B·√L=0.573,0.653,0.753`) | — | — | band binds |

**Reading.** Two regimes, exactly as the band lemma predicts, now for
**non-product** leaves:
- `K = O(1)` (star, diag `wt≤1`, sum `=2`, ball `r3`, sphere `r2`, minimal
  two-half): `B·√L → const > 0` ⇒ `B = Θ(1/√L)`, `c = 3/2` exactly; the
  constants differ (`1.128`, `0.565`, `0.4235`) but the exponent is fixed.
- `K ~ L` (subcube, diag code, parity, rank `≤1`, random, rand code): `B·√L`
  grows / plateaus, `B = Ω(1)`, `c ≤ 1` — **worse**, not better.

**No family has `B(V)·√L → 0`.** The only leaf with `B(V) = 0` is the
**degenerate** single-restriction leaf (moves only on `{u=0} ∪ {v=0}`; then
`Δ ≡ 0` identically), which is **not a two-half object** and is excluded by
dial_54/dial_55 — recorded explicitly so the exception is not hidden.

---

## §3. THE FINITE-`L` "ESCAPE" IS AN ARTIFACT — LARGE-`L` ASYMPTOTES

Three thin leaves flag a finite-`L` slope past `−1/2` at `L = 8…16`
(`sum=2`: `c = 1.536`; `ball r3`: `c = 1.514`; `sphere r2`: `c = 1.536`). Extending
`L` to `256` (fast exact `p_θ`, §1) shows `B·√L` **converges to a positive
constant** — the finite-`L` slope is the transient of a product of an
`O(1/L)`-falling fraction and an `O(1/L)`-rising per-pair value:

| leaf | `B·√L` at `L = 48,64,96,128,192,256` | limit | `c_tail` |
|---|---|---|---|
| star (ctrl) | 1.0800, 1.0918, 1.1038, 1.1099, 1.1160, 1.1191 | → `1.1284` | 1.479 |
| sum `\|u\|+\|v\|=2` | 0.5686, 0.5675, 0.5664, 0.5658, 0.5653, 0.5650 | → `0.565` | 1.504 |
| sum `\|u\|+\|v\|=3` | 0.4220, 0.4223, 0.4226, 0.4227, 0.4229, 0.4229 | → `0.423` | 1.499 |
| ball `r3` | 0.4263, 0.4255, 0.4247, 0.4244, 0.4240, 0.4238 | → `0.4235` | 1.503 |
| minimal two-half | 1.1254, 1.1262, 1.1269, 1.1273, 1.1276, 1.1278 | → `1.128` | 1.499 |

The `B·√L` sequences are **flat/monotone toward a positive limit**; the `c_tail`
values sit at `≈ 3/2` (`1.479…1.504`). **There is no genuine escape:** all
`B(V) = Θ(1/√L)` with `c = 3/2` (`α = 1/2`).

---

## §4. VERDICT

### (a) Does any concrete non-product leaf escape the boundary band?

**No.** Across **fourteen** concrete leaves — affine subspaces / linear codes
(diag code, random linear code), low-degree GF(2) varieties, Hamming balls and
spheres, parity / sum / rank constraints, random subsets, and an extremal
two-half leaf — `B(V)·√L` converges to a **positive** constant (or `B(V) = Ω(1)`
for `K ~ L`). **No leaf achieves `B(V) = o(L^{−1/2})`.** The three finite-`L`
slopes past `−1/2` are artifacts (§3). **There is no spec exponent and no Lean
skeleton to produce.** Flagged to the main session: the threshold-transverse
non-product leaf named by dial_56 as the residual does **not** escape the band.

### (b) The exact term capping `α`, per leaf family; same mechanism or new?

**The capping term is the threshold boundary band** — the **same** mechanism as
dial_56, now shown to bind non-product leaves too, via the universal upper bound
`B(V) ≤ Pr[Bin(2L,½) ∈ (4K+1)-band] ≍ K/√L` (`K` = leaf max side-weight):

| family | exact capping term | value |
|---|---|---|
| star, diag `wt≤1`, minimal two-half | band `≍ 1/√L`, `K=1` | `c = 3/2` (tight, const `1.128`) |
| sum `=2`/`=3`, ball `r2`/`r3`, sphere `r2` | band `≍ K/√L`, `K=2,3` | `c = 3/2` (consts `0.565`, `0.4235`) |
| subcube, diag code, parity, rank `≤1`, random, rand code | band `≍ K/√L`, `K ~ L` ⇒ `B ≍ Ω(1)` | `c ≤ 1` |
| degenerate (no both-nonzero move) | `Δ ≡ 0` | `B = 0` (excluded: not two-half) |

**It is the SAME boundary-band mechanism, not a new one.** This is *stronger*
than dial_56: the **weight-histogram reduction** (§1) shows `B(V)` depends only
on the joint weight histogram, so the product-breaking coupling is **invisible**
to the mixed-difference measure. The band is a property of the **symmetric
counting gate** (`ones(z) ~ Bin(2L,½)`), not of the cell/leaf geometry — exactly
the Littlewood–Offord / anti-concentration / boundary-layer mechanism named by
WATSON-6. **Consistent with WATSON-6 `5e1f280f`** (band known; dial_56 "new" is
new in scope only; partition axis terminal). No new obstruction in this room.

### (c) The residual object in arity / symmetry / scale terms

**The partition axis is terminal.** The residual for `α > 1/2` cannot be reached
by any non-product coupling of the two-half block split under the symmetric
counting gate. Effect terms:

- **arity.** The unit is still the **cell leaf**, but the reduction shows the only
  dial that reaches `B(V)` is the leaf's **joint weight histogram** `N(w1,w2)`.
  `K = O(1)` gives the floor `c = 3/2`; `K ~ L` gives `c ≤ 1`. The
  **product-breaking is inert**: parity, rank and sum couplings move `N(w1,w2)`
  but not `B`'s exponent. The object must break the **weight-histogram reduction
  itself**, i.e. make `p_θ(u,v)` depend on more than `(|u|,|v|)` — which requires
  an **asymmetric (weighted) gate**, i.e. **not** the Nag symmetric count-move
  gate. That is a different object (a different stratum), not a leaf of this
  partition.
- **symmetry.** The two-half `a ⊗ b` absorption is retained (dial_55), but the
  "break the product `A_L × A_R`" lever is **ruled out** here: `B` is blind to
  the coupling, so no two-half leaf under the symmetric gate lowers the band.
  The only way to force `B = 0` is to kill the two-half product entirely
  (single-restriction, `Δ ≡ 0`), excluded by dial_54/dial_55.
- **scale.** Unchanged: the one-time sampler dimension `Q` and the compiler's
  `√μ` load are inert (dial_55 §1); the only lever is the leaf `q`-exponent `c`,
  and it is pinned at `3/2` for every non-degenerate leaf tested.

**Relocation (confirming WATSON-6).** The escape does **not** live on the
partition axis. It **relocates to the residual-charge axis** (Nag §7 item 1: a
*contraction of the mixed residuals cheaper than the square root* — a residual
charge `o(√)`, which removes part of the denominator in (L3), rather than a leaf
whose probability decays faster). Cycle 12's `dial_58` (contraction charge test)
is the correct next room; `dial_57` closes the partition-axis test **negative**.

---

## DOPPLER

Candidates generated: **14 leaf families** × `L` ladder (`L = 8…16`, exact;
`L = 48…256` asymptote for 5 thin families) × adversarial `θ` window
(`θ ∈ [L−14, L+14]`) = **~1200 exact `B(V)` cells**; plus **9 brute validations**
(reduction vs direct `z × m` enumeration at `L = 3,4`, `match = True`), a
**`p_θ` method cross-check** (factorised table vs direct 4-fold joint
enumeration, exact), and the **degenerate-leaf check** (`B = 0`, `Δ ≡ 0`).
Filter pass rate: **`B(V)·√L → 0` = 0/14 families** (all band-bind: `K=O(1)`
families converge to positive constants `0.4235…1.128`; `K~L` families give
`B = Ω(1)`). Classes covered: 14 leaf geometries × 2 `K`-regimes × `θ` window.
`N_before 1` (dial_56's residual: "threshold-transverse non-product leaf"); 
`N_after 1` (the class is built and measured; verdict **sharpened**: the
weight-histogram reduction makes the product-breaking *inert*, so the partition
axis is terminal — the escape relocates to the residual-charge axis, WATSON-6).
zoom +1 (residual named → residual measured → residual relocated). error_named
yes (every FAIL ends on an exact `B(V)`, exact `B·√L` limit, exact `K`, exact
band bound). ETA undefined.

---

## STOP

**No concrete non-product leaf escapes the threshold boundary band.** Fourteen
exact leaves — affine subspaces / linear codes, low-degree GF(2) varieties,
Hamming balls/spheres, parity / sum / rank constraints, random subsets, extremal
two-half — all have `B(V)·√L → const > 0` (`K = O(1)` ⇒ `c = 3/2`, `α = 1/2`) or
`B(V) = Ω(1)` (`K ~ L` ⇒ `c ≤ 1`). The finite-`L` slopes past `−1/2` are
artifacts (§3). **(a)** no `α > 1/2` → no spec exponent, no Lean skeleton,
flagged to the main session. **(b)** the capping term is the **same** threshold
boundary band (universal upper bound `B(V) ≤ Pr[Bin(2L,½) ∈ (4K+1)-band] ≍ K/√L`),
strengthened by the **weight-histogram reduction** (`B(V)` depends only on the
joint weight histogram — the product-breaking is inert under the symmetric
counting gate). **(c)** the residual cannot be a non-product coupling of the
two-half split; the partition axis is **terminal**, and the escape **relocates to
the residual-charge axis** (Nag §7 item 1), confirming WATSON-6 `5e1f280f`.
**The boundary band is NOT escape-able by any leaf of the tested class.** No
termination change, no frontier jump. **No P=NP/P!=NP claim.**

---

## §Receipts

- **Build: NONE** (records + python only, per brief; no slot use; no Lean;
  `lean/*.lean` untouched — sister session's uncommitted
  `SettlementDialShadow.lean` edit + untracked `FrontierB3bShadow.olean` /
  `buildlog.txt` present throughout, untouched).
- **Numerics** (temp, **uncommitted**): `dial57/dial57.py` (reduction, exact
  `p_θ(w1,w2)` via `(2L+1)^4` Δ-truth table, brute validation, leaf-family sweep,
  affine subspaces, varieties, random); `dial57/dial57b.py` (fast large-`L`
  `p_θ`, `L = 48…256` asymptotes); `dial57/dial57c.py` (consolidated table +
  asymptotes + degenerate check); `*_results.json`.
- **Exactness:** `B(V)` from the exact factorised joint law `Q`/`p_θ` (or the
  large-`L` convolution form), brute-validated against direct `z × m` enumeration
  (`match = True`, `diag`/`parity`/`star` at `L = 3,4`); `p_θ` cross-checked two
  ways (exact). Star asymptote `B·√L → 2/√π = 1.1284` (`L = 256`); dial_56 star
  `L = 8` `p` reproduced exactly (`0.3103299`).
- **Disclosed model note:** the `r = 2` two-block cell is the minimal faithful
  instantiation of the mixed difference; the leaf `V` (a joint move set) is what
  varies across families. The gate is the adversary's full-support counting
  threshold. The **weight-histogram reduction** is exact and is the room's key
  structural finding (it makes the product-breaking inert). Larger `r` refines
  the `(u,v)` index / `r^{3/2}` charge, scale-inert for the exponent.
- **HEAD:** start `83228eff` (cycle11 / WATSON-6 `5e1f280f` landed mid-brief;
  cycle-11 named "dial_57 partition test pending"). This room's committed file:
  this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

---

## SOURCES

Primary (read this room):
1. `papers/loop_settlement_dial_56.md` (dial_56: nonlinear count-move leaves
   capped at `c = 3/2`; the threshold boundary band; residual = threshold-transverse
   non-product leaf).
2. `papers/loop_settlement_dial_55.md` (dial_55: star/affine cap `E = 2 + c`,
   `c = 3/2 = 1 + 1/2`; residual = nonlinear non-coset leaf `c > 3/2`).
3. `papers/tier3_loop_cycle10.md` (cycle 10; §Build-out names dial_57:
   *"test concrete NON-PRODUCT leaves (affine subspaces, error-correcting codes,
   low-degree varieties) for the boundary-measure bound"*).
4. `papers/tier3_loop_cycle11.md` (cycle 11; WATSON-6 `5e1f280f`: band is a known
   mechanism, new in scope only; partition axis likely terminal; escape relocates
   to the residual-charge axis).
5. D. Nag, *Wire–Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold
   Circuits*, Zenodo `10.5281/zenodo.22774131` — §3 mixed difference (`Δ ∈ {−1,0,1}`);
   **theorem A.4**; **Lemma A.3** (`I_L ≤ √f`); §7 item 1 (contraction of mixed
   residuals cheaper than `√`); §7 target 4 (higher-decay partition ⇒ higher wire
   exponent); App I Theorem I.2 (affine-cell obstruction).
