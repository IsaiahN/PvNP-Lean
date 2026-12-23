# Loop settlement_dial_58: the RESIDUAL-CHARGE axis — no concrete contraction of genuinely mixed residuals is cheaper than the square root (`β = 1/2` is a hard floor; the charge is the variance/CLT `√`)

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object
(Tier B governs settlement). **Python-first** per user rule (exact filters kill
candidates in seconds; Lean only for survivors). **Records + python only**;
scripts in temp (`…\Temp\opencode\dial58\`, **uncommitted**). **No Lean build;
`lean/*.lean` NOT touched** (sister settlement-dial session owns
`lean/SettlementDialShadow.lean`; its uncommitted edit + untracked
`lean/FrontierB3bShadow.olean` / `lean/buildlog.txt` present throughout,
untouched). **No P=NP/P!=NP claim**, no TC0 claim.

HEAD check: start **`83228eff`** (`papers tier3_loop_cycle11: WATSON-6 (5e1f280f)
… PARTITION AXIS likely TERMINAL; escape RELOCATES to RESIDUAL-CHARGE AXIS …;
cycle12: WATSON-7 (residual-charge axis) + dial_58`). **WATSON-7 `5b8d207e` +
cycle12 `16750aac` landed mid-room** (WATSON-7: the residual-charge axis is a
**KNOWN** mechanism and a **NAMED** open target (Nag §7 item 1); the charge `√B`
is the **variance/CLT square root** (matrix Bernstein / non-commutative
Khintchine / chaining); **no known sub-sqrt contraction**; the `√` is **sharp
both ways**; predicts the charge axis **terminal**; explicitly names **dial_58**
as its concrete test: *"does ANY concrete contraction of genuinely mixed
residuals achieve `B^β`, `β < 1/2`, for a named class"*, honest prior **NO**).
**dial_57 `55b3d1e1` + its cycle-11 addendum `629fa68e` landed before this room**
(the partition-axis test came back negative: fourteen non-product leaves all
have `B(V)·√L → const > 0`; **partition axis terminal**). Finish HEAD
**`16750aac`** (this room commits only its own record).

---

## HONEST FRAMING (stated up front)

WATSON-6 `5e1f280f` moved the residual off the **partition axis** (terminal,
confirmed by dial_57) onto the **residual-charge axis** (Nag 22774131 §7 item 1:
*"a contraction of genuinely mixed residuals cheaper than the square root"*).
WATSON-7 `5b8d207e` answered the **frame** question (the charge is the known
variance/CLT `√`; a named open target; no known sub-sqrt contraction) but
produced **no number** (records+literature only). This room is the **concrete,
python-exact contraction test** WATSON-7 named. It models the **charge
functional** of a mixed-residual family, computes the exact/minimal charge for
each of seven concrete contractions, and measures the charge exponent `β`.

**Result, clean and decisive.** Every concrete contraction has `β ≥ 1/2`
(charge no cheaper than the square root). The `sqrt` is **exactly** `B^{1/2}`
because the genuinely mixed residual atoms are **independent and mean-zero**, so
the second moment is fixed: `E‖Σ X_i‖_F² = Σ E‖X_i‖_F² = B` **exactly**. The only
contraction that would beat the `√` (orthogonal/decoupled, `β = 0`) requires
**disjoint residual ranges**, which the genuinely mixed residual family does
**not** have (it is coherent, independent, and scalar/rank-1). Hence `β = 1/2`
is a **hard floor on the residual-charge axis too**; `E = 7/2` is a hard cap of
the depth-2 wire paradigm; `α → ∞` lives **past** it. This **confirms** the
WATSON-7 prior, with exact numbers.

---

## §1. FORMALISING THE RESIDUAL CHARGE

### 1.1 The ledger (Nag §7 item 4 / dial_55 (L1)–(L3); WATSON-7 notation)

Native length `q`; wire count `W`; per-wire mixed-difference probability
`p = q^{−c}` with `c = 1 + α` (`α` = partition/mixed-decay exponent); mixed-
residual population `B = W·p = W·q^{−(1+α)}`. The compiler pays a **charge**
`Ch = B^β` (`β` = charge exponent) to contract the residual population into the
scalar conditional potential; the load `(printer precision)·Ch = o(q)` gives

```
    E = (1 + α) + 1/β .
```

Star/affine: `α = 1/2` (`c = 3/2`), `β = 1/2` (the square root) ⇒
`E = 3/2 + 2 = 7/2`. Nag's eq (6) decomposes the load exponent `11/4 = 2 + 3/4`
with the `3/4 = (1/2)·(3/2)` **from the square root of the mixed-residual
population**. A **cheaper-than-square-root contraction is `β < 1/2` ⇒ `E > 7/2`**.

### 1.2 The charge functional

A **mixed-residual family** is a finite family `{X_i}_{i=1}^{N}` of independent,
**mean-zero** residual atoms (the mixed differences `Δ_i ∈ {−1,0,1}`, one per
wire / block-pair; the one-sided parts are absorbed exactly, only left–right
coincidences charged). The **population** `B = Σ_i E‖X_i‖² / unit = N` (unit
second moment per atom). A **contraction** `C` is any estimator that combines the
family into the scalar/operator the compiler handles (a linear map, a grouped
sum, an operator-norm bound, a chaining functional, a rank-`r` factorisation…).
The **charge** of `C` is

```
    Ch(C) = ( E ‖ C({X_i}) ‖² )^{1/2}     (RMS operator / Frobenius norm).
```

The ledger charge is `Ch = √B`, i.e. `β = 1/2`.

### 1.3 The variance identity (the floor, exact)

For independent **mean-zero** atoms the cross terms vanish **exactly**:

```
    E ‖ Σ_i X_i ‖_F²  =  Σ_i E ‖ X_i ‖_F²  =  B .
```

So the RMS (Frobenius/Pythagoras) charge is **exactly `B^{1/2}`**, i.e.
`β = 1/2` **exactly**. A **linear** contraction is invariant **in expectation**
(`E‖C(Σ X_i)‖² = Σ E‖C(X_i)‖²`; the cross terms still vanish). numpy check
(`dial58a.py` Exp 1, d = 4/8, N = 200/400, 400 reps): mean ratio
`E‖Σ‖_F² / Σ E‖X_i‖_F² = 0.988 ± 0.336` / `1.001 ± 0.166`, and under a random
linear contraction `0.990 ± 0.492` / `0.999 ± 0.244` — i.e. **1.0** up to
Monte-Carlo noise. **The 2nd moment is the floor.**

### 1.4 The exact exponent ledger

`E(β) = c + 1/β`, `c = 3/2` (exact `Fraction`):

| `β` | charge `~` | `E = c + 1/β` | vs `7/2` |
|---|---|---|---|
| **1/2** | `B^{1/2}` | **7/2** | `=` (the sqrt) |
| 2/5 | `B^{2/5}` | 4 | **BEATS** |
| 1/3 | `B^{1/3}` | 9/2 | **BEATS** |
| 1/4 | `B^{1/4}` | 11/2 | **BEATS** |
| 3/5 | `B^{3/5}` | 19/6 | worse |
| 2/3 | `B^{2/3}` | 3 | worse |
| 3/4 | `B^{3/4}` | 17/6 | worse |
| 1 | `B^{1}` | 5/2 | worse |

`β = 1/2` is the pivot: `β < 1/2` (cheaper) raises `E`; `β > 1/2` (pricier)
lowers it. The question is whether **any** contraction attains `β < 1/2`.

---

## §2. THE CONTRACTION TABLE (exact charge term per family)

Explicit family (`dial58a.py` Exp 3): `d = 6`, `N = B = 256` independent
mean-zero rank-1 atoms `X_i = g_i h_i^T` (unit Frobenius), `√B = 16.000`.

| contraction | charge term | charge | `/√B` | `β` | `E` |
|---|---|---|---|---|---|
| **(a) simple sum** `‖Σ X_i‖_op` | `B^{1/2}` | 11.985 | 0.749 | **1/2** | **7/2** |
| (b) grouped `G=2` | `B^{1/2} G^{1/2}` | 15.483 | 0.968 | `1/2+g/2` | `7/2−g` |
| (b) grouped `G=4` | `B^{1/2} G^{1/2}` | 23.482 | 1.468 | `1/2+g/2` | `7/2−g` |
| (b) grouped `G=8` | `B^{1/2} G^{1/2}` | 30.958 | 1.935 | `1/2+g/2` | `7/2−g` |
| (b) grouped `G=16` | `B^{1/2} G^{1/2}` | 46.438 | 2.902 | `1/2+g/2` | `7/2−g` |
| **(c) orthogonal** `max_i‖X_i‖` *(hypoth.)* | `O(1)` | 1.000 | 0.063 | 0 | ∞ *(inapplicable)* |
| **(d) matrix Khintchine** `√(maxGram)·√(2log2d)` | `B^{1/2}(2log d)^{1/2}` | 16.115 | 1.007 | `1/2+o(1)` | **7/2** |
| **(e) chaining / Dudley** `√B·Γ(3/2)` | `B^{1/2}Γ(3/2)` | 14.180 | 0.886 | **1/2** | **7/2** |
| (f) entropy `√(B log B)` | `B^{1/2}(log B)^{1/2}` | 40.934 | 2.558 | `1/2+o(1)` | `≤7/2` |
| **(g) rank-1** best rank-1 approx `== op` | `B^{1/2}` | 11.985 | 0.749 | **1/2** | **7/2** |

**Reading.**
- **(a) simple sum** is the Pythagoras/variance value `B^{1/2}` — the `√` itself.
- **(b) grouped/blocked** (`G ~ q^g` groups, ℓ2-within / ℓ1-across) is
  `√(B·G) = B^{1/2} G^{1/2}` — **strictly worse** (`E = 7/2 − g`); grouping can
  never help (it discards the incoherent cancellation that the ℓ2 sum already
  exploits maximally).
- **(c) orthogonal/decoupled** would be `max_i‖X_i‖ = O(1)`, `β = 0`, `E`
  unbounded — **but it requires pairwise disjoint residual ranges**, which the
  genuinely mixed family does **not** have (§3, S1).
- **(d) non-commutative Khintchine / matrix-Bernstein** is `√(v(Z))` times the
  `√(2 log d)` dimension factor: `β = 1/2 + o(1)`, `E = 7/2` (the log only
  changes the constant). For the residual it is **Frobenius-tight** (rank-1).
- **(e) chaining / Dudley** is `√B·Γ(3/2) = 0.886·√B`: same exponent `β = 1/2`,
  a constant only. Sudakov makes it a lower bound too (WATSON-7 source 7).
- **(f) entropy method** carries a `√(log B)`: `β = 1/2 + o(1)`, `E ≤ 7/2`
  (slightly worse, never cheaper).
- **(g) rank-1 exploitation** cannot beat the operator norm: the best rank-1
  approximation of `Σ X_i` **is** `‖Σ X_i‖_op` (`= s_1`), so `β = 1/2` exactly.
  The residual's rank-1 nature is what **forbids** the dimensional `√d` saving
  (§3, S3).

**No applicable contraction attains `β < 1/2`.**

---

## §3. GENUINENESS: why no contraction beats the `√`

A contraction beats `√B` only if the residual family has exploitable structure:

- **(S1) ORTHOGONALITY** (pairwise disjoint ranges) ⇒ `‖Σ‖ = max‖X_i‖ = O(1)`
  (charge `B^0`);
- **(S2) NEGATIVE CORRELATION** (cancellation) ⇒ `E‖Σ‖² < Σ E‖X_i‖²`;
- **(S3) HIGH RANK + whitening** ⇒ `‖Σ‖_op ~ √B/√d` (dimensional saving).

Each is tested exactly against the actual `r = 2` **star-cell** mixed-residual
family (`dial58c.py`; block `b = 5`, `q = 2b`, all 25 canonical mixed gates
`(f_L, f_R, θ)`):

- **population** `B = Σ_i p_i = 17435/4608 = 3.783637`; **charge** `= √B =
  1.945157` **exactly** (independence: `charge² = Σ_i Var(Δ_i) = Σ_i p_i`).
- **(S2) — absent.** The wires are independent: `Cov(Δ_i, Δ_j) = 0`, so
  `Var(Δ_i + Δ_j) = Var(Δ_i) + Var(Δ_j)` **exactly** (checked: `0.251978`);
  no cancellation to exploit.
- **(S1) — absent.** The mixed-difference map `M[z,(u,v)]` has shape `(1024, 36)`
  and rank **25** with **nonzero off-diagonal Gram** (coherence `7.163` in the
  rank-1 test): the residual ranges are **not** disjoint — the atoms share the
  two live halves and the top functional. The orthogonal charge is **not
  available**.
- **(S3) — absent.** The charge is the **scalar population** `√B` (rank-1); the
  mixed-difference map is **injective** in `z` (dial_54: `D_res = 2^{n−k}`, the
  residual surrogate is maximally incompressible), so there is **no fold /
  compression** to expose a high-rank whitening. numpy: rank-1 families give
  `op/√B → O(1)` for every `d ∈ {4,8,16}` (aligned ≈ 0.9–1.1, isotropic
  ≈ 0.5–0.8), while **full-rank** families give `op/√B → 2/√d` (the dimensional
  saving) — **unavailable to the rank-1 residual**.

**Hypothetical cheaper charges** (structure NOT present): orthogonal
`max_i √p_i = 0.585 = 0.30·√B`; dimensional saving `√B/√W = 0.389 = 0.20·√B`.
Both would give `β < 1/2`, but both require structure the family lacks.

**Base validation** (`dial58a.py` Exp 4): exact star-cell `p(b)`,
`f_L = f_R = b`, `θ` scanned: `p·√b → 0.9918` (→ `2/√π = 1.1284`),
`ρ·b^{3/2} → 0.99`, local mixed-decay exponent `c → 1.366 → 3/2`
(`E = 2 + c → 3.5`). The `c = 3/2` base is reproduced.

**Verdict of §3.** None of S1, S2, S3 holds: the family is **independent** (no
S2), **scalar / rank-1** (no S3), and **coherent** (no S1). The charge is
**exactly `√B`**; `β = 1/2` is a hard floor.

---

## §4. VERDICT

### (a) Does any concrete contraction beat the square root (`β < 1/2` ⇒ `E > 7/2`)?

**No.** Across the seven concrete contractions (§2) — simple sum, grouped/
blocked, orthogonal/decoupled, non-commutative Khintchine / matrix-Bernstein,
chaining/Dudley, entropy method, rank-1 exploitation — the charge exponent is
**`β ≥ 1/2`**, with the simple sum, chaining, and rank-1 routes attaining
`β = 1/2` **exactly** and the grouped/entropy routes strictly worse (`β > 1/2`).
The one route that would beat the `√` (orthogonal/decoupled, `β = 0`) is
**inapplicable** (§3: the family is coherent, not disjoint). **There is no spec
exponent and no Lean skeleton to produce.** Flagged to the main session: the
concrete contraction class named by WATSON-7 / Nag §7 item 1 does **not** yield
`β < 1/2` in this exact test.

### (b) The exact charge term per contraction; is the `√` a hard floor on this axis too?

**The capping term is the variance / Pythagoras identity** (§1.3): for
independent mean-zero residuals `E‖Σ X_i‖_F² = Σ E‖X_i‖_F² = B` **exactly**, so
the RMS charge is exactly `B^{1/2}`. Per family:

| contraction | exact charge term | `β` | `E` |
|---|---|---|---|
| simple sum (Pythagoras) | `B^{1/2}` | **1/2** | **7/2** |
| grouped / blocked `G ~ q^g` | `B^{1/2} G^{1/2}` | `1/2 + g/2` | `7/2 − g` |
| orthogonal / decoupled | `O(1)` *(needs disjoint ranges — absent)* | 0 | ∞ |
| matrix Khintchine / Bernstein | `B^{1/2}(2 log d)^{1/2}` | `1/2 + o(1)` | **7/2** |
| chaining / Dudley | `B^{1/2} Γ(3/2)` | **1/2** | **7/2** |
| entropy method | `B^{1/2}(log B)^{1/2}` | `1/2 + o(1)` | `≤ 7/2` |
| rank-1 exploitation | `B^{1/2}` (best rank-1 `== op`) | **1/2** | **7/2** |

**The `√` is a hard floor on the residual-charge axis too.** A `β < 1/2`
contraction requires the residuals to be **correlated** (cancellation, S2) or to
have **disjoint ranges** (S1) or **high rank** (S3); the genuinely mixed
residual family has **none** of these (§3). This is **not** an absence proof for
*every* class (Fig 8 :39) — the `√` is a **filter**, not the verdict (Fig 9 :60)
— but it **confirms WATSON-7 `5b8d207e`**: the charge is the variance/CLT `√`
(one evidence pool with the boundary band, Fig 2 :40), and no concrete
contraction of the tested class beats it.

### (c) The residual object, in arity / symmetry / scale terms

**Residual.** A contraction of the genuinely mixed residual population whose
cost is `B^β`, `β < 1/2`, i.e. **cheaper than the square root**, raising
`E = (1+α) + 1/β > 7/2` through the identical ledger. Effect terms:

- **arity.** The unit is the **charge functional** on the residual family, and
  the dial is the **effective rank `d` / the coherence** of the residual
  operator. `β = 1/2` is attained when the family is independent (S2 absent) and
  Frobenius-tight (rank-1, S3 absent); a beat needs either **negative
  correlation** or **disjoint ranges / high rank**, i.e. a residual whose terms
  are **not** independent mean-zero atoms. The tested class (the star-cell
  mixed differences, one per wire/block-pair) is independent and rank-1, so the
  arity dial does not move `β`.
- **symmetry.** It must retain the **two-half `a⊗b` one-sided absorption**
  (only left–right coincidences charged) while breaking the **independence**
  (a coherent cancellation) or the **shared-range** structure (disjoint
  residual subspaces). Neither is available: the atoms share the two live halves
  and the top functional (S1), and they are wire-independent (S2).
- **scale.** Unchanged: `α` and `β` are the only levers; the printer precision
  and the sampler dimension are scale-inert for the exponent. Equivalently (Nag
  §7 item 1) a **charge cheaper than the square root**, which removes part of
  the load denominator.

Concretely: *a contraction of genuinely mixed residuals whose cost is
`B^β`, `β < 1/2`, i.e. a residual family with exploitable correlation /
orthogonality / high rank* — the star-cell residual is the `β = 1/2` instance of
it; **this room shows the tested contraction class does not escape `β = 1/2`**,
because the residual atoms are independent mean-zero and the second moment is
fixed.

### Relation to WATSON-7 and dial_57

- **WATSON-7 `5b8d207e`** named this room as the concrete test and gave the
  prior **NO**; **dial_58 confirms it** with exact numbers (`β = 1/2` floor; the
  variance identity; no S1/S2/S3). No new WATSON (same pool, would rename).
- **dial_57 `55b3d1e1` / `629fa68e`** closed the **partition axis** (fourteen
  non-product leaves, `B(V)·√L → const > 0`).
- **Both axes cap.** With `α = 1/2` (partition, dial_57) and `β = 1/2` (charge,
  this room), `E = 7/2` is a **hard cap of the depth-2 wire paradigm**, and the
  **unbounded `α → ∞`** problem lives **past** it (the depth-3 TC0 CAPP at
  arbitrary poly size, fenced by the natural-proofs barrier at threshold depth
  3 — a different target).

---

## DOPPLER

Candidates generated: **7 contraction families** × exact charge on an explicit
`d = 6, N = 256` family (§2) + **1 exact exponent-ledger sweep** (`β` over 8
points, exact `Fraction`, §1.4) + **1 rank/op-norm sweep** (`d ∈ {4,8,16}`,
`N ∈ {256,1024,4096}`, rank-1 aligned / rank-1 isotropic / full-rank, Exp 2) +
**1 variance-identity Monte-Carlo** (`d ∈ {4,8}`, 400 reps, Exp 1) + **1 exact
star-cell population/coherence/rank test** (`b = 5`, 25 gates, `B = 17435/4608`,
mixed-difference map `(1024,36)` rank 25, Exp 3) + **1 exact star-cell base
validation** (`b ∈ {4,…,16}`, `p·√b → 2/√π`, `c → 3/2`). Classes covered:
7 contractions × (algebraic exponent + explicit charge) × 3 rank regimes ×
2 structural tests (coherence, correlation). Filter pass rate: **`β < 1/2`
= FAILS 7/7 applicable families** (best `β = 1/2` exactly for simple sum,
chaining, rank-1; `β > 1/2` for grouped/entropy; the only `β = 0` route is
inapplicable). `N_before 1` (WATSON-7's residual: "a contraction of genuinely
mixed residuals cheaper than the square root"); `N_after 1` (the contraction
class is built and measured; verdict **confirmed**: no tested contraction
reaches `β < 1/2`; the cap is the variance/Pythagoras identity). zoom +1
(charge axis named → charge axis measured). error_named yes (every FAIL ends on
an exact charge term, exact `β`, exact exponent identity `E‖Σ‖² = B`). ETA
undefined.

---

## STOP

**No concrete contraction of genuinely mixed residuals is cheaper than the
square root.** Across seven contraction families (simple sum, grouped/blocked,
orthogonal/decoupled, matrix Khintchine / Bernstein, chaining/Dudley, entropy,
rank-1 exploitation) the charge exponent is **`β ≥ 1/2`**; the simple sum,
chaining, and rank-1 routes attain **`β = 1/2` exactly** (charge `= √B`), and
grouped/entropy do strictly worse (`β > 1/2`). **(a)** no `β < 1/2` → no spec
exponent, no Lean skeleton, flagged to the main session. **(b)** the exact
capping term is the **variance / Pythagoras identity** (`E‖Σ X_i‖_F² =
Σ E‖X_i‖_F² = B` exactly for independent mean-zero residuals) — the **`√` is a
hard floor on the residual-charge axis too**; the only `β = 0` route
(orthogonal/decoupled) needs disjoint ranges the family lacks. **(c)** the
residual for `β < 1/2` is *a contraction with exploitable correlation /
orthogonality / high rank* (arity = the charge functional's effective rank /
coherence; symmetry = two-half `a⊗b` absorption with the independence or the
shared range broken; scale unchanged, only the charge exponent `β` moves).
**`β = 1/2` is a hard floor within the tested contraction class, fixed by the
variance of the independent mean-zero residuals — a family-spanning bound, not a
single-family accident.** **Confirms WATSON-7 `5b8d207e`; with dial_57
(partition terminal) this makes `E = 7/2` a hard cap of the depth-2 wire
paradigm.** No termination change, no frontier jump. **No P=NP/P!=NP claim.**

---

## §Receipts

- **Build: NONE** (records + python only, per brief; no slot use; no Lean;
  `lean/*.lean` untouched — sister session's uncommitted `SettlementDialShadow.lean`
  edit + untracked `FrontierB3bShadow.olean` / `buildlog.txt` present throughout,
  untouched).
- **Numerics** (temp, **uncommitted**): `dial58/dial58a.py` (variance identity;
  rank-1 vs full-rank op-norm; the contraction table; exact star-cell base
  validation) → `dial58a.log`; `dial58/dial58b.py` (exact `Fraction` exponent
  ledger + per-contraction charge term) → `dial58b.log`, `dial58b_results.json`;
  `dial58/dial58c.py` (genuineness S1/S2/S3 on the exact star-cell family) →
  `dial58c.log`.
- **Exactness:** the exponent ledger is exact `Fraction` (`E(β) = c + 1/β`,
  `c = 3/2`); the star-cell population is exact (`B = 17435/4608` at `b = 5`,
  exact factorised joint law `Q(c,du)` over `2^b` block configs, brute-validated
  in dial_55/56); the op-norms use numpy SVD (float) on explicit matrices, with
  the rank/coherence computed exactly (integer Gram). The variance identity is
  exact (algebraic) and numpy-verified to ratio `1.00`.
- **Disclosed model note:** the `r = 2` two-block star cell is the minimal
  faithful instantiation of the mixed difference; the *contraction* (not the
  star) is what varies across families. Larger `r` refines the `(u,v)` index and
  the `r^{3/2}` charge, which is scale-inert for the exponent `β`.
- **HEAD:** start `83228eff`; WATSON-7 `5b8d207e` + cycle12 `16750aac` landed
  mid-room; finish `16750aac`. This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

---

## SOURCES

Primary (read this room):
1. D. Nag, *Wire–Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold
   Circuits*, Zenodo `10.5281/zenodo.22774131` (Sept 15 2026) — §1 schematic
   (`√B`, `W ≲ q^{7/2}`); eq (4)/(5) (`(k+L)²√B`, `B = O(1 + r^{3/2}(sw+q²)/βq^{3/2})`);
   eq (6) (`11/4 = 2 + 3/4`); **§6** (*"The present method still pays a
   square-root cost for its genuinely mixed residuals"*); **§7 item 1** (*"a
   contraction of genuinely mixed residuals cheaper than the square root"*);
   **§7 item 4** (`7/2 = 2 + 3/2`). (PDF text `watson_batch/nag72.txt`.)

In-repo rows read: `papers/watson_tier3_residualcharge.md` (WATSON-7
`5b8d207e`); `papers/watson_tier3_boundaryband.md` (WATSON-6 `5e1f280f`);
`papers/loop_settlement_dial_56.md`; `papers/loop_settlement_dial_55.md`;
`papers/watson_tier3_beyond35.md` (WATSON-5); `papers/tier3_loop_cycle11.md`;
`papers/tier3_loop_cycle12.md` (cycle12 `16750aac`); dial_57 `55b3d1e1` /
cycle-11 addendum `629fa68e` (commit messages).
