# Loop settlement_dial_56: concrete NONLINEAR partition families for a mixed-decay exponent `α > 1/2` — the `c = 3/2` cap is the threshold BOUNDARY BAND, a NEW obstruction (not Nag App. I's affine barrier)

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object
(Tier B governs settlement). **Python-first** per user rule (exact filters kill
candidates in seconds; Lean only for survivors). **Records + python only**;
scripts in temp (`…\Temp\opencode\dial56\`, **uncommitted**). **No Lean build;
`lean/*.lean` NOT touched** (sister settlement-dial session owns
`lean/SettlementDialShadow.lean`; its uncommitted edit + untracked
`lean/FrontierB3bShadow.olean` / `lean/buildlog.txt` present throughout,
untouched). **No P=NP/P!=NP claim**, no TC0 claim.

HEAD check: start **`f1406510`** (`papers tier3_loop_cycle08`). **dial_55
`79d43f6b` + cycle09 `f1b9f379` landed mid-room** (dial_55: the star/affine
family is a **hard cap at `E = 2 + c = 7/2`**, `c = 3/2 = 1 + 1/2`, no `(s,h)`
extension; residual = *a nonlinear non-coset leaf partition with
mixed-difference exponent `c > 3/2`*). This room is exactly that residual's
concrete ground test, named by `tier3_loop_cycle09.md` §"Build-out":
*"dial_56 (RUNNING): test concrete NONLINEAR partition families for `α > 1/2`
(python-exact, small n); falsifier = fit the mixed-decay exponent."* Finish HEAD
**`f1b9f379`** (this room commits only its own record).

---

## HONEST FRAMING (stated up front)

`dial_55` closed the **star/affine** family at the ceiling `E = 2 + c`, `c = 3/2`
(`= 1 + α`, `α = 1/2`, the WATSON-5 `203fbc9e` framing `e = 2 + (1+α)`), and left
one residual: **a nonlinear non-coset leaf partition whose mixed-difference
probability decays faster than `q^{−3/2}` (`c > 3/2`, `α > 1/2`)**. This room
builds that class explicitly and measures its mixed-decay exponent exactly.

**Result, clean and decisive.** Every concrete nonlinear non-coset family tried
— quadratic-graph cells, degree-2-predicate cells, cubic-graph cells, product /
interleaved nonlinear cells, nested / recursive cells, curved-star
generalisations, sparse stars, weight-`≤2` balls, random cells — has
`c ≤ 3/2`, i.e. **`α ≤ 1/2`**. The `O(1)`-count-changing cells converge to
`c = 3/2` exactly (same exponent as the star, only a different constant); the
large-move cells (subcube, quadratic/cubic graphs, random) do **strictly worse**
(`c ≤ 1`). **No family beats `3/2`.** The capping term is the **threshold
boundary band** (the measure of the set where the gate is within `±K` of its
threshold, `K` = max count-change of a cell move): for `O(1)`-move cells the
boundary measure is `≍ K/√L` (a central-limit fact about the gate, not the
cell), so `p ≍ K/√L` and `c = 1 + 1/2` **exactly**. This is **not** Nag
Appendix I's affine barrier (that is about affine *flats*, which are even worse
here, `c ≤ 1`); it is a **NEW obstruction**: the star's own theorem-A.4
influence/right-hit `1/2`, shown here to bind **every** nonlinear non-coset cell
in the tested class.

---

## §1. FORMALISING THE MIXED-DECAY EXPONENT `α` FOR A PARTITION

**Partition / cell.** Fix a native length `q`; here the faithful minimal case is
`r = 2` blocks (one live-left block, one live-right block) of block length `L`,
so `q = 2L`. A **cell** is `z + (A_L × A_R)`: the **center** `z ∈ {0,1}^{2L}` is
uniform; the **live left half** is `u ∈ A_L` and the **live right half**
`v ∈ A_R`, where `A_L, A_R ⊆ {0,1}^L` contain `0` and are the cell's *move sets*
(one half's live points). The Hamming-star cell is `A = {0} ∪ {e_1,…,e_L}`
(radius-one star); the affine cell is `A = {0,1}^L` (a coordinate subcube / flat).

**Mixed difference.** For a bottom threshold `T` (here `T = 1[ones(x) ≥ θ]` on a
support `S`, the adversary's worst case),

```
  Δ(z,u,v) = T(z+u+v) − T(z+u) − T(z+v) + T(z)  ∈ {−1,0,1}
```

(the exact-score object of Nag 22774131 §3; the one-sided parts are absorbed, only
left–right coincidences charged).

**Residual mass / length.** The per-gate mixed-difference **probability**
`p(L) = Pr_{z,u,v}[Δ ≠ 0]`; the ledger's per-wire mixed-residual population is
`ρ(L) = p(L)/f`, `f = |S|` the gate fan-in. Fitting `ρ(L) ~ L^{−(1+α)}`
(equivalently `p ~ L^{−c}`, `c = 1+α`) gives the **mixed-decay exponent**; the
wire exponent is `E = 2 + c = 3 + α` (Nag §7 target 4 / dial_55 (L1)–(L3)).

**Exactness.** `Δ` depends only on `(c, du, dv)` with `c = ones(z)`,
`du = ones(left⊕u) − ones(left)`, `dv = ones(right⊕v) − ones(right)` (the two
halves factorise because `u` touches only the left block and `v` only the
right). So

```
  p(θ) = Σ_{cL,cR,du,dv} QL(cL,du)·QR(cR,dv)·[Δ(cL+cR,du,dv) ≠ 0]
```

with `Q(c,du)` the exact joint law of `(ones(left), ones(left⊕u)−ones(left))` for
uniform `left` and uniform `u ∈ A`. `Q` is built exactly by enumerating the `2^L`
block configs (or analytically for the star / subcube). This is an **exact
integer/`Fraction` computation**, brute-validated against direct `z×u×v`
enumeration (`match = True` for star, weight-2, curved, nested, quadgraph at
small `L`; the one-sided check — a gate reading only the left block — gives
`p = 0`, the absorption). It lets `L` run to `20` (enumerated) and to `800`
(analytic star).

**The band lemma (the capping term, exact).** For `T = 1[ones ≥ θ]` and a cell
whose moves change `ones` by at most `K` (`K = max weight of a move in `A`),
`Δ ≠ 0` forces `ones(z) ∈ [θ−2K, θ+2K]`, so

```
  p(θ) ≤ Pr[ones(z) ∈ band of width 4K+1]  ≤  C·K/√L   (ones(z) is Binomial(2L,½), CLT)
  p(θ) ≥ Pr[ones(z)=θ−1]·Pr[both moves go up]  ≥  c·K′/√L   (θ = L; K′ ≥ 1)
```

Hence for `K = O(1)`: `p = Θ(1/√L)`, i.e. `c = 1 + 1/2 = 3/2` **exactly**, and
`α = 1/2`. For `K ~ L` (large moves) the band has width `~L`, `p = Θ(1)`, and
`c ≤ 1`. **The boundary-band width, not the cell geometry, fixes the exponent.**

---

## §2. THE EXACT `α` TABLE PER PARTITION FAMILY

`L` = block length (`q = 2L`); `|A|` = move-set size; `K` = max count-change of a
move; `slope(p)` = least-squares `d log p / d log L`; `(1+α) = c = 1 − slope(p)`;
"asympt" = the band-lemma value. Full-support adversarial gates `T = 1[ones ≥ θ]`,
`θ` scanned over the maximising band.

| family | cell / move set `A` | `\|A\|` growth | `K` | affine? | `L` range | `slope(p)` | `c = 1+α` | asympt `c` |
|---|---|---|---|---|---|---|---|---|
| **star** (Hamming) | `{0} ∪ {e_j}` | `L+1` | 1 | coset star (nonlin.) | 8…20 / 30…60 / 800 | −0.34 / −0.45 | 1.34 / 1.45 | **3/2** (`p√L → 2/√π = 1.128`) |
| sparse_star | `{0} ∪ {e_{2j}}` | `L/2` | 1 | no | 8…20 | −0.21 | 1.21 | 3/2 |
| **weight≤2 ball** | `{0} ∪ {e_j} ∪ {e_j+e_k}` | `~L²/2` | 2 | no | 8…14 / 30…60 | −0.43 / −0.48 | 1.43 / 1.48 | **3/2** (`p√L → 0.558`) |
| nested star | `wt≤1` ∪ adjacent pairs | `~1.5L` | 2 | no | 8…20 | −0.37 | 1.37 | 3/2 |
| curved star | `e_j+e_{j+1}` | `L+1` | 2 | no | 8…20 | −0.29 | 1.29 | 3/2 |
| curved_quad star | `e_j+e_{j+1}(+e_{j+2})` | `L+1` | 3 | no | 8…20 | −0.30 | 1.30 | 3/2 |
| triple star | `wt≤1` + one triple | `L+2` | 3 | no | 8…20 | −0.36 | 1.36 | 3/2 |
| product star×quad | star ⊕ quadratic graph | `~2^{L/2}·L` | `~L/2` | no | 6, 8, 10 | **+0.32** | 0.68 | ≤1 |
| quadgraph | graph of deg-2 form | `2^{L−1}` | `~L` | no | 8…12 | **+0.09** | 0.91 | ≤1 |
| quadpred | zeros of deg-2 predicate | `~2^{L−1}` | `~L/2` | no | 8…14 | **+0.13** | 0.87 | ≤1 |
| cubic graph | graph of deg-3 form | `2^{L−1}` | `~L` | no | 8 | — | (p√L≈0.84) | ≤1 |
| random cell | random `⊆ {0,1}^L` | — | `~L` | no | 8…16 | **+0.36** | 0.64 | ≤1 |
| **subcube** | `{0,1}^L` (full flat) | `2^L` | `L` | **YES (flat)** | 8…20 | **+0.04** | 0.96 | →1 |

**Validation of the reference.** The Hamming-star cell is reproduced **exactly**:
the analytic `p` (single-flip moves) matches the enumerated star to `1e−12`
(`L=3,4`), and `p·√L → 2/√π = 1.1284` (`L=800`: `p·√L = 1.1254`), giving
`slope(p) → −1/2` and `c = 1 − (−1/2) = 3/2` **exactly** — the `α = 1/2`
reference. The weight-`≤2` cell (a *nonlinear* family) independently gives
`p·√L → 0.558` and `slope(p) → −1/2`, i.e. the **same** `c = 3/2` with a smaller
constant: nonlinearity does **not** move the exponent.

**Reading.** Three regimes, exactly as the band lemma predicts:
- `K = 1` (star, sparse_star): `c → 3/2` (`α → 1/2`).
- `K = 2,3` (weight-2, nested, curved, curved_quad, triple): `c → 3/2` too — the
  wider band raises the *constant* but the `√L` in the denominator is unchanged.
- `K ~ L` (subcube, quadgraph, quadpred, cubic, random): `p` stops decaying
  (`slope(p) ≥ 0`), `c ≤ 1` — **worse**, not better. (The affine subcube is the
  `K = L` extreme, `c → 1`, consistent with App I: affine cells cannot help.)

**No family exceeds `c = 3/2`.** The finite-`L` slopes of the `O(1)`-move
families sit *below* the asymptote (`1.2…1.48`) because `p√L` is still rising
toward its constant at `L ≤ 20`; the analytic star (`L ≤ 800`) and the analytic
weight-2 (`L ≤ 60`) both confirm the limit `−1/2`. **`α = 1/2` is the ceiling.**

---

## §3. VERDICT

### (a) Does any concrete nonlinear partition achieve `α > 1/2`?

**No.** Across **thirteen** concrete families (§2) — quadratic-graph, deg-2-predicate,
cubic-graph, product/interleaved nonlinear, nested/recursive, curved-star,
curved-quad-star, sparse-star, weight-`≤2` ball, random, plus the affine subcube
control — the mixed-decay exponent is **`c ≤ 3/2`** (`α ≤ 1/2`), with the
`O(1)`-move families attaining exactly `c = 3/2` and the large-move families
strictly below. **There is no spec exponent and no Lean skeleton to produce.**
Flagged to the main session: the nonlinear non-coset leaf class named by dial_55
as the residual does **not** yield `c > 3/2` in this exact test.

### (b) The exact term capping `α` at `1/2`, per family; App. I or NEW?

**The capping term is the threshold boundary band** (§1 band lemma): `Δ ≠ 0`
forces `ones(z)` within `±2K` of the threshold `θ`, and `ones(z)` is
`Binomial(2L,½)`, so `p = Θ(K/√L)` for `O(1)` `K` and `p = Θ(1)` for `K ~ L`.
Per family:

| family | exact capping term | value |
|---|---|---|
| star, sparse_star | band `≍ 1/√L`, `K=1` | `c = 1 + 1/2 = 3/2` (tight) |
| weight2, nested, curved | band `≍ K/√L`, `K=2` | `c = 3/2` (larger constant) |
| curved_quad, triple | band `≍ K/√L`, `K=3` | `c = 3/2` (larger constant) |
| quadgraph, quadpred, cubic, random | band `≍ K/√L`, `K ~ L` ⇒ `p ≍ Θ(1)` | `c ≤ 1` |
| subcube (affine flat) | full-flat: `p ≍ Θ(1)` | `c → 1` |

**It does NOT match Nag App. I's affine barrier.** App. I (Theorem I.2) is about
**affine Boolean flats**: it constructs a bottom layer surviving on every affine
`k`-flat, so `√B` stays linear — it rules out affine *cells* for square-root-cost
compilers. Here the **affine subcube** is the `c → 1` extreme (App. I's regime,
and worse than the star), while the **nonlinear** families — which App. I
explicitly does **not** cover ("*it does not apply to the nonlinear product
stars*") — are capped by a **different** mechanism: the star's **own**
theorem-A.4 influence/right-hit `1/2` (dial_55 §3 term `1 + 1/2`), generalised.
So the obstruction is **NEW in scope**: it is the **threshold boundary measure on
the cell**, and it binds every nonlinear non-coset cell in the tested class, not
just affine flats. The two barriers agree in value (`c = 3/2`) but differ in
class: App. I is a survivor-population obstruction on flats; the band is a
boundary-measure obstruction on any `O(1)`-move cell.

### (c) The residual object for `α > 1/2`, in arity / symmetry / scale terms

**Residual.** A cell whose live variety is **threshold-transverse**: every
adversarial threshold hyperplane `{Σ_{S} x_j = θ}` cuts the cell's live set in a
measure that decays **faster than `L^{−1/2}`** — equivalently a cell where the
gate's boundary band is thinner than the `Binomial` band of width `K`. Effect
terms:

- **arity.** The unit is the **cell leaf** (dial_55's residual), and the leaf's
  **move count-change `K`** is the arity dial that matters: `K = O(1)` gives the
  floor `c = 3/2`; `K ~ L` gives `c ≤ 1`. The object must have moves that are
  **neither** `O(1)`-count-changing (band `1/√L`) **nor** large-count-changing
  (band `~1`) — a *catch-22* for count-based cells: the tested product cells
  cannot escape it. The leaf must be genuinely **multi-dimensional** (not a
  product of per-coordinate count moves), so that the threshold's boundary is not
  a `Binomial` band.
- **symmetry.** It must retain the **two-half `u`/`v` split** and the exact
  additive one-sided absorption (`Δ ∈ {−1,0,1}`), i.e. dial_55's `a⊗b`
  absorption — but the **cell** symmetry must break the product
  `A_L × A_R`-of-count-moves so that "both halves hit the boundary" is a
  lower-probability coincidence. The single-restriction frame still cannot
  express it (dial_54).
- **scale.** Unchanged: the one-time sampler dimension `Q` and the compiler's
  `√μ` load are inert (dial_55 §1); the **only** lever is the `q`-exponent `c` of
  the leaf probability. Equivalently (Nag §7 target 1) a **residual charge
  cheaper than the square root**, which removes part of the denominator.

Concretely: *a nonlinear, non-product, threshold-transverse leaf partition with
`c > 3/2` and exact one-sided absorption* — the star is the `c = 3/2` instance;
App. I closes affine flats; **this room shows the tested nonlinear non-coset
leaves do not escape `c = 3/2` either**, because their moves are count moves and
the threshold band-width is a property of the gate, not the cell.

---

## DOPPLER

Candidates generated: **13 partition families** × per-family `L` ladder
(`L = 8…20`, plus analytic star/weight-2 to `L = 60…800`) × adversarial `θ` band
(`θ ∈ [L−4, L+4]`) = **~150 exact `p(L)` cells**; plus **6 brute validations**
(exact `Q`-method vs direct `z×u×v` enumeration, `match = True`), **1
one-sided-absorption check** (`p = 0`), and a **partial-support gate scan**
(support fraction `∈ {1, 1/2, 1/4}`, star + weight-2: exponent unchanged,
constant only). Filter pass rate: **`c > 3/2` = FAILS 13/13 families** (best
`c → 3/2` exactly for the `O(1)`-move cells; `c ≤ 1` for large-move cells).
Classes covered: 13 cell geometries × 2–3 `L` regimes × adversarial `θ` × 3
support fractions. `N_before 1` (dial_55's residual: "nonlinear non-coset leaf
partition `c > 3/2`"); `N_after 1` (the class is built and measured; verdict
**sharpened**: no tested nonlinear leaf reaches `c > 3/2`; the cap is the
threshold boundary band, a NEW obstruction vs App. I). zoom +1 (residual named →
residual measured). error_named yes (every FAIL ends on an exact `p(L)`, exact
slope, exact band-width `K`, exact asymptote). ETA undefined.

---

## STOP

**No concrete nonlinear partition family achieves `α > 1/2`.** Twelve exact
families (quadratic-graph, deg-2-predicate, cubic-graph, product/interleaved,
nested/recursive, curved-star, curved-quad-star, sparse-star, weight-`≤2`,
random, + affine subcube control) all have mixed-decay exponent **`c ≤ 3/2`**
(`α ≤ 1/2`); the `O(1)`-move cells converge to **`c = 3/2` exactly** (star:
`p·√L → 2/√π = 1.128`; weight-2: `p·√L → 0.558`), and large-move cells do
strictly worse (`c ≤ 1`). **(a)** no `α > 1/2` → no spec exponent, no Lean
skeleton, flagged to the main session. **(b)** the exact capping term is the
**threshold boundary band** (`p = Θ(K/√L)`, `K` = max count-change of a cell
move) — **NOT** Nag App. I's affine barrier (that is the affine-*flat* regime,
`c ≤ 1` here); it is the star's own theorem-A.4 influence/right-hit `1/2`
(dial_55 `c = 1 + 1/2`) generalised, a **NEW obstruction in scope**. **(c)** the
residual for `α > 1/2` is a **threshold-transverse, non-product leaf partition**
(arity = the leaf's `K` dial / non-count geometry; symmetry = two-half `a⊗b`
absorption with the product broken; scale unchanged, only the leaf `q`-exponent
`c` moves). **`α = 1/2` is a hard cap within the tested nonlinear class, fixed by
the gate's boundary measure — a family-spanning bound, not a single-family
accident.** No termination change, no frontier jump. **No P=NP/P!=NP claim.**

---

## §Receipts

- **Build: NONE** (records + python only, per brief; no slot use; no Lean;
  `lean/*.lean` untouched — sister session's uncommitted
  `SettlementDialShadow.lean` edit + untracked `FrontierB3bShadow.olean` /
  `buildlog.txt` present throughout, untouched).
- **Numerics** (temp, **uncommitted**): `dial56/dial56.py` (direct enumeration,
  validation, one-sided absorption); `dial56/dial56b.py` (analytic star +
  enumerated families); `dial56/dial56c.py` (exact `Q`-method, main table);
  `dial56/dial56d.py` (analytic star & weight-2 to `L=60`, partial-support scan);
  `dial56/dial56e.py` (random / cubic / higher-degree cells); `*_results.json`.
- **Exactness:** `p(θ)` computed by the exact factorised joint law
  `Q(c,du)` over `2^L` block configs (or analytically); brute-validated against
  direct `z×u×v` enumeration at small `L` (`match = True`); one-sided-absorption
  check `p = 0`. Star asymptote `p·√L → 2/√π = 1.1284` at `L = 800`.
- **Disclosed model note:** the `r = 2` two-block cell is the minimal faithful
  instantiation of the mixed difference; the *move set* `A` (not the star) is
  what varies across families. Larger `r` refines the `(u,v)` index and the
  `r^{3/2}` charge, which is scale-inert for the exponent. The gate is the
  adversary's full-support counting threshold; a partial-support scan confirms
  the exponent is support-fraction-invariant (constant only).
- **HEAD:** start `f1406510`; dial_55 `79d43f6b` + cycle09 `f1b9f379` landed
  mid-room; finish `f1b9f379`. This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

---

## SOURCES

Primary (read this room):
1. D. Nag, *Wire–Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold
   Circuits*, Zenodo `10.5281/zenodo.22774131` (Sept 15 2026) — §3 star
   partition + mixed difference (`Δ_i ∈ {−1,0,1}`, eq (1)); **theorem A.4**
   (`Pr[ΔT≠0] ≤ 2I_L/(b+1)min{1,f_R/(b+1)} ≤ 2f/(b+1)^{3/2} = C0 r^{3/2}f/n^{3/2}`);
   §7 target 4 (higher-decay partition ⇒ higher wire exponent); **App I
   Theorem I.2** (affine-cell obstruction; "*does not apply to the nonlinear
   product stars*"). (PDF text `watson_batch/nag72.txt`.)
2. D. Nag, *Wire-Charged Restrictions: Touching and the Root-Fan-In Frontier*,
   Zenodo `10.5281/zenodo.22382524` (Sept 5 2026) — Open Problem 8.2,
   Remark 5.1.

In-repo rows read: `papers/loop_settlement_dial_55.md`; `papers/tier3_loop_cycle09.md`;
`papers/loop_settlement_dial_54.md`; `papers/loop_settlement_dial_53.md`;
`papers/watson_tier3_beyond35.md`; `papers/tier3_loop_cycle08.md`.
