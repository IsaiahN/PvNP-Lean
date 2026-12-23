# Loop settlement_dial_54: the ONE fold dial_53 did NOT try — Nag 22774131's exact-score / mixed-difference mechanism as the S5 batching primitive on the EXTREMAL cyclic OR family

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object
(Tier B governs settlement). **Python-first** per user rule (exact filters kill
candidates in seconds; Lean only for survivors). **Records + python only**;
scripts in temp (`…\Temp\opencode\dial54\`, **uncommitted**). **No Lean build;
`lean/*.lean` NOT touched** (sister settlement-dial session owns
`lean/SettlementDialShadow.lean`; its uncommitted edit + untracked
`lean/FrontierB3bShadow.olean` / `lean/buildlog.txt` present throughout,
untouched). **No P=NP/P!=NP claim**, no TC0 claim.

HEAD check: start **`712fad69`** (`papers tier3_loop_cycle06 addendum`). This is
the cycle-06 build-out named in `tier3_loop_cycle06.md` §"Build-out": *test the
22774131 exact-score / mixed-difference mechanism (Δ_i ∈ {−1,0,1}) as an S5 fold
on the extremal cyclic OR family (python-only).* Finish HEAD **`712fad69`** (this
room commits only its own record). The cycle-06 **falsifier** is the target:
*"an in-frame (single-restriction) exact-score decomposition killing the literal
accumulation would PROVE S5's letter; or a demonstration the star absorption
applies at f_i~4, W~n^{3.5}."*

---

## HONEST FRAMING (stated up front)

`dial_53` built the correct **mixed** instrument and showed S5 (the advice
budget) **fails** on Nag's regular cyclic OR family: the literal-coefficient
image has `D = #distinct Δ(z) = 2^{Θ(n)}`, best in-frame fold (group-by-value)
`log₂ D`, gap `+10…+19` bits and growing. The cycle-06 WATSON leg
(`watson_tier3_batching`, commits `eea3006a`+`ad95bbc9`) sharpened the
disposition: **S5's LETTER** (an in-frame fold of `Δ(z)` in the
single-restriction frame) is held by **no frame**; **S5's INTENT** (one-sided
part free + one sampler for all selectors) **is** held by OBJECT-B in Nag
22774131's **two-half Hamming-star frame**, which folds a **different** object
(the mixed-difference surrogate `Δ_i ∈ {−1,0,1}`).

This room performs the exact test that disposition predicted but did not
measure: **implement the 22774131 mixed-difference mechanism exactly on the
extremal cyclic OR family and measure its advice cost vs the budget.** The
result is clean and decisive: the mixed-difference **surrogate does not fold
either** — its exact configuration count is **maximal** (`D_res = 2^{n−k}`, the
number of columns). So the mechanism closes the budget **only** through its
one-time fixed operator-norm sampler, **not** through any per-column advice
fold. **S5 is superseded (circumvented), not proved.**

---

## §1. THE 22774131 MECHANISM, STATED PRECISELY

Source: D. Nag, *Wire–Correlation Tradeoffs at Exponent 7/2 for Depth-Two
Threshold Circuits*, Zenodo `10.5281/zenodo.22774131` (Sept 15 2026). PDF text
was already extracted in `dial51/wires72.txt`; re-read this room. The mechanism
is four composed pieces.

### 1.1 Star partition (two-half cell)

Partition most input coordinates into an even number `r` of **Hamming blocks** of
size `b = 2s − 1 = Θ(q/r)`. A Hamming-code coset partitions each block into
radius-one stars `{z, z+e₁, …, z+e_b}`; **products** of stars partition the cube
into `2^{q−k}` equal cells of size `2^k`, `k = rs`. **Give half the blocks to a
live left variable `u` and half to a live right variable `v`; each has
`N = 2^{k/2}` choices** (addition is XOR). *"The unused input coordinates remain
part of the cell address."* So a **cell address** is `z`; its live points are the
`2^{k/2} × 2^{k/2}` pairs `(u,v)`.

### 1.2 Mixed difference `Δ_i ∈ {−1,0,1}` (exact-score absorption)

For a bottom threshold `T_i` define the second mixed difference
```
Δ_i(z,u,v) = T_i(z+u+v) − T_i(z+u) − T_i(z+v) + T_i(z).
```
The four corner scores form an **additive rectangle** (adding `u` contributes `ℓ`
on both horizontal sides, adding `v` contributes `ρ` on both vertical sides);
equal diagonal score sums forbid the alternating sign patterns, so
**`Δ_i ∈ {−1,0,1}`** (verbatim: *"Equal diagonal score sums forbid the alternating
sign patterns"*, Fig 2). Writing `Z⁺_i = 1[Δ_i=1]`, `Z⁻_i = 1[Δ_i=−1]` gives the
**exact identity**
```
Σ_i w_i T_i(z+u+v) = A_z(u) + B_z(v) + Σ_i w_i (Z⁺_i − Z⁻_i).            (1)
```
The **one-sided** terms `A_z(u), B_z(v)` *"may be arbitrarily complicated
functions of their own live half and the column z. We never encode a dictionary
of them."* This is the **exact-score absorption**: *"never pay for what can be
absorbed exactly. The partition absorbs arbitrary one-sided behavior into exact
scores and charges only left–right coincidences"*; *"one-sided complexity costs
nothing; only coincidences enter the budget."* The mixed-difference nonzero
probability is `O(r^{3/2} f_i / q^{3/2})`, so the **mean number of nonzero signed
residual coordinates is `O(r^{3/2} W / q^{3/2})`** — the `3/2` that yields the
`W ≲ q^{7/2}` ledger.

### 1.3 "One sampler for every selector" (the primitive)

For a fixed column and state, let `D` be the `N × N` Boolean matrix of
residual-state indicators. After Fourier expansion of the SYM/THR lookup, the
remaining one-sided dependence has the form `a_u b_v` with `|a_u|,|b_v| ≤ 1`. For
a **fixed** sample list of `Q` pairs `(U_j, V_j)`:
```
Ê_D = (Q/N²) Σ_j D(U_j,V_j) e_{U_j} e_{V_j}ᵀ,
error = |aᵀ Ê_D b| / (Q N²) ≤ ‖E_D‖ / (Q N),   simultaneously for ALL a,b.
```
Since entries of modulus ≤ 1 give `‖a‖₂, ‖b‖₂ ≤ √N`, **the operator norm alone
controls every bilinear test at once, including selectors chosen after the sample
list is fixed.** Verbatim: *"There is no independence assumption and no union
bound over a dictionary of selectors … one fixed sample list handles all of it —
accuracy is bought once, with samples, not per selector with error."* The sampler
is a **fixed (column-independent) list**; the one-sided selectors (which may
depend on the column and on all one-sided gate values) are never enumerated.

### 1.4 Fixed trace moment (Tropp) — the cost

For `I = q^{O(1)}` state matrices, Tropp's rectangular matrix-Bernstein
inequality and a **2h-th trace moment** give average maximum operator error `≤ η`
with
```
Q = O( N h η⁻² (4 N² I)^{1/h} ).
```
The **dimension factor `(4N²I)^{1/h}` is paid in the number of samples, never in
the error.** With `h = 4`, `Q ≈ 2^{3k/4} n^{O(1)}` (`N = 2^{k/2}`). This is a
**one-time** list, reused for every column.

### 1.5 What the mechanism is, in one line

The mechanism is **not** a fold of the restriction-route literal vector `Δ(z)`.
It **replaces the frame**: a two-half Hamming-star cell makes every bottom gate's
contribution `one-sided (exact, free) + mixed-difference (∈{−1,0,1})`, and a
**single fixed trace-moment sample list** controls the residual for all rank-one
selectors at once. It realises the *"one fixed sampler for every selector"*
primitive Nag's Open 8.2 says a solution needs — in a **different frame**.

---

## §2. THE EXACT TEST ON THE EXTREMAL CYCLIC OR FAMILY

**Circuit (Nag Remark 5.1).** `q = n²/4` full cyclic orbits of 4-subsets,
`m = q·n` support-4 **OR** gates; live set `I` (`|I| = k`); fixed coords `F`,
`|F| = n−k`. Same circuit as `dial_53` (`build_cyc`, unchanged).

**OR mixed difference is exact and two-sided.** For a support-4 `OR` gate `T_g`
(threshold `1`), the mixed difference collapses to
```
Δ_g(z,u,v) = −1  iff  (fixed part of supp(g) is all-zero)  AND
                      (u hits supp(g)∩I_L)  AND  (v hits supp(g)∩I_R),
           =  0  otherwise,
```
i.e. **`Δ_g ∈ {0,−1}`, nonzero exactly on the both-halves-hit coincidence** —
precisely the "genuinely mixed dependence … charges only left–right
coincidences." Literal gates (one live coord) have one half empty ⇒ `Δ_g ≡ 0`
⇒ absorbed one-sided, at no cost. **This is the mechanism's absorption,
instantiated on the OR family.**

**Two frames compared exactly, same circuit.**

- **SINGLE-RESTRICTION frame (dial_53).** Column `z ∈ {0,1}^F`; literal vector
  `Δ(z) ∈ ℤ^k`, `Δ_j(z) = #{gates literal in y_j}`. Advice (A) naive
  `k log₂(2R+1)`; (B) group-by-value `log₂ D`, `D = #distinct Δ(z)`.
- **TWO-HALF frame (22774131).** Split `I = I_L ⊔ I_R` (`⌊k/2⌋ / ⌈k/2⌉`); cell
  address `z`; live points `(u,v)`. Residual population
  `r(z,u,v) = #{g : Δ_g ≠ 0}`; residual **matrix** `M_z[u,v] = Σ_g Δ_g(z,u,v)`
  (the object the sampler handles for all selectors). (C1) **exact fold cost**
  `log₂ D_res`, `D_res = #distinct M_z over ALL 2^{n−k} columns`; (C2) **native
  one-time sampler cost** `≈ (3/4)k + log₂ n` bits (paid once).

**Exactness.** The residual matrices are computed by a **subset-sum (zeta)
transform over all `2^{|F|}` columns** (`M_z = Σ_{g : (g∩F) ⊆ zeros(z)} h_g`,
`h_g[u,v] = [u hits L_g][v hits R_g]`), no sampling. **Brute-validated** against
direct column×cell enumeration: `n∈{8,9,10,12}` ⇒ `zeta = brute` exactly
(`9,7,22,210`), **match = True** (4/4). The literal `D` reuses `dial_53`
`delta_matrix` (brute diff 0 in dial_53).

---

## §3. EXACT ADVICE TABLE (a)/(b)/(c) — mixed regime `k ~ n/4`

All quantities exact. `R = R_lit = max_j Δ_j`; budget `σ=1` is `k − log₂ n`
(`σ=0` is `k`). `D_res = #distinct mixed-difference residual matrices`.

| `n,k` | `m` | `R` | `D=#distinct Δ(z)` | **(A) naive** | budget `k−log₂n` | **(B) group-by-value** | `D_res` | **(C1) 22774131 fold `log₂D_res`** | **(C2) sampler (one-time)** | gap (B) | gap (C1) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 16,4 | 1024 | 123 | 2 975 | 31.79 | 0.00 | 11.54 | 3 986 | **11.96** | 7.00 | +11.54 | **+11.96** |
| 20,5 | 2000 | 198 | 30 391 | 43.16 | 0.68 | 14.89 | 32 768 | **15.00** | 8.07 | +14.21 | **+14.32** |
| 26,6 | 4394 | 342 | 1 028 800 | 56.52 | 1.30 | 19.97 | 1 048 576 | **20.00** | 9.20 | +18.67 | **+18.70** |
| 28,7 | 5488 | 355 | 2 085 931 | 66.32 | 2.19 | 20.99 | 2 097 152 | **21.00** | 10.06 | +18.80 | **+18.81** |

### 3.1 The decisive fact

```
D_res = 2^{n−k}   EXACTLY   for n = 20, 26, 28   (and 3986/4096 = 97.3% at n=16).
```
That is, the map `z ↦ M_z` (column ↦ residual matrix) is **injective**: **every
column produces a distinct mixed-difference residual matrix.** The surrogate
carries the **full column information** — it is **maximally incompressible**,
with `log₂ D_res = n − k ≈ 0.75 n` at `k ~ n/4`. So:

- **(C1) is *not* smaller than (B).** `log₂ D_res ≥ log₂ D` at every `n`
  (11.96 vs 11.54; 15.00 vs 14.89; 20.00 vs 19.97; 21.00 vs 20.99). The
  mixed-difference residual is **at least as complex** as the literal vector it
  was meant to replace.
- **(C1) is far above the budget** and the gap **grows** with `n`
  (`+11.96 → +18.81` bits), exactly the dial_53 shape.

### 3.2 Robustness

The result is **split- and live-set-independent**: `consecutive` vs
`interleaved` two-half splits and shifted live sets `I = {s,…,s+k−1}` all give
`D_res = 2^{n−k}` (n=20,26) and the same `log₂ D_res`. (`robust.py`.)

### 3.3 Diagnostics

Residual population mean `E[r(z,u,v)]` = 16.06 (n16) / 27.0 (n20) / 54.7 (n26)
/ 84.3 (n28); fraction of cells with `r>0` = 0.56 / 0.66 / 0.77 / 0.82. The
residual is a **real, non-trivial population** (the star-frame object), but its
**configuration space over columns is maximal** — it is the sampler, not a fold,
that makes it usable. (These are plain two-half-split diagnostics; the star-frame
`O(r^{3/2}W/q^{3/2})` bound is a separate, coarser charge and is not what the
advice comparison measures.)

---

## §4. VERDICT

### (a) Does the 22774131 mechanism close S5 on the extremal family (a genuine fold) or only SUPERSEDE the route (prove 3.5 without proving S5)?

**It only SUPERSEDES.** Exact measurement: the mechanism's own fold object — the
mixed-difference residual matrix `M_z` — has **`D_res = 2^{n−k}`** (maximal,
`log₂ D_res ≈ n−k ≈ 0.75n`), which is **≥ the group-by-value fold `log₂ D`** and
**≫ the budget `k − σ log n`**. **The surrogate does not fold; neither does the
literal vector.** The mechanism's budget saving is **not** a per-column advice
fold at all: it is the **one-time fixed operator-norm sample list**
`Q ≈ 2^{3k/4} n^{O(1)}` (C2), reused for every column and every selector, whose
cost is amortised over `2^{n−k}` columns (`→ o(1)` per column). A one-time
*simultaneous-operator-norm sampler* is a **different primitive** from an
in-frame *advice fold*. **Verdict: S5 is superseded (circumvented), not proved.**

This is the exact confirmation of the cycle-06 addendum's sharpening: **the
absorption requires a two-half cell; the single-restriction frame has no second
half**, so the in-frame fold is structurally blocked — and the room now *measures*
that the surrogate available in the two-half frame is itself incompressible.

### (b) If it closes, S5 is PROVED → spec Lean skeleton (do NOT build)

**It does not close.** No new Lean skeleton is produced for S5. The two
existing self-contained PROVED finite-counting specs stand unchanged and remain
the only spec-ready targets: `touching_bound` (`dial_51`, S1) and the
`rank-1 literal collapse` (`dial_53`). No Lean edit made; no slot used.

### (c) If it only supersedes, state the exact residual: what object would fold the extremal family, in arity / symmetry / scale effect terms?

**Residual.** No **per-column advice fold** — of `Δ(z)` (literal `k`-vector) *or*
of the mixed-difference residual matrix `M_z` — can close S5 on the extremal
family, because **both maps are injective on the columns** (`D ≈ D_res ≈ 2^{n−k}`).
The only object that closes the budget is the **fixed, column-independent sample
list `S` of `Q` rank-one `(u,v)`-masks whose operator norm controls the
residual-error matrix for all rank-one selectors simultaneously** (the
22774131 sampler). Effect terms:

- **arity.** Not per-gate (`f_i = 4`) and not per-column. The object is a global
  sample list of size `Q ≈ 2^{3k/4} n^{O(1)}` acting on the `N × N`
  residual-state matrix, `N = 2^{k/2}`. Its arity is the **live-half dimension
  `k/2`** (the `(u,v)` pair count `N² = 2^k`), **not** the bottom fan-in.
- **symmetry.** It must be **universal over all rank-one selectors**
  (`a,b` with `‖a‖,‖b‖ ≤ √N`) — a **two-sided (left×right) operator symmetry**,
  with *no dictionary and no union bound*. This is a strictly larger symmetry
  than the top gate's one-sided count symmetry, and it is exactly what the
  single-restriction frame cannot express (no second half ⇒ no `a⊗b` selector).
- **scale.** Accuracy is bought **once** with samples — a **one-time dimension
  factor** `(4N²I)^{1/h}` in `Q` (`h=4` ⇒ `2^{3k/4}`), amortised over `2^{n−k}`
  columns, so the **per-column** cost is `o(1)`; versus the per-column advice
  budget `k − σ log n`, which is a **per-column count**. The scale shift is
  **per-column advice → one-time sample dimension** (an oblivious, simultaneous
  matrix estimator, not a compression).

### (d) Does the mechanism generalise beyond 3.5 (the real frontier) or is it capped at 3.5?

**Capped at 3.5 = 7/2.** The mechanism's star-cell mixed-difference probability
`O(r^{3/2} f_i / q^{3/2})` produces exactly the `W ≲ q^{7/2}` wire ledger — the
`7/2` exponent, no more. It is the **route that realises** the Live-Literal
target, not a new exponent. Nothing here reaches beyond `7/2`; the object is a
**superseding route to 3.5**, and no beyond-3.5 claim is made.

---

## DOPPLER

Candidates generated: **4 (n,k) cells** at the mixed regime `k~n/4`
(`(16,4),(20,5),(26,6),(28,7)`) × **3 folds** {(A) naive, (B) group-by-value,
(C) 22774131 exact-score} = **12 advice comparisons**; **2 frames** per cell
(single-restriction literal vector; two-half mixed-difference residual matrix);
**~10⁶–2×10⁶ exact residual-matrix rows** per cell (zeta transform over all
`2^{n−k}` columns × `2^k` cells). Plus **4 brute validations** (zeta vs direct,
`n∈{8,9,10,12}`) and **robustness** across `consecutive`/`interleaved` splits and
shifted live sets. Filter pass rate: **(C1) fold = FAILS 4/4** (`D_res = 2^{n−k}`,
gap `+11.96…+18.81` growing); **(C2) sampler = sub-budget as a one-time cost**
(`7.0…10.1` bits once, `o(1)` per column). Classes covered: 1 circuit family
(cyclic OR) × 2 frames × 3 folds × 4 scales. `N_before 1` (dial_53's residual:
"test the 22774131 mechanism"); `N_after 1` (mechanism tested; verdict
**sharpened**: the mixed-difference surrogate is **maximally incompressible**,
so supersession is by the **sampler**, not by a fold). zoom +1 (mechanism stated
→ mechanism measured). error_named yes (every FAIL ends on an exact `D_res`,
exact advice bits, exact gap; every method end is an injective residual map).
ETA undefined.

---

## STOP

**The 22774131 exact-score / mixed-difference mechanism does NOT fold the
extremal cyclic OR family.** Implemented exactly (OR mixed difference
`Δ_g ∈ {0,−1}` = both-halves-hit coincidence; residual matrix by zeta transform
over all columns; brute diff 0), its fold object has **`D_res = 2^{n−k}`
(maximal, injective)** — `log₂ D_res ≈ n−k ≈ 0.75n`, **≥** the group-by-value
fold and **≫** the `k − σ log n` budget, gap `+11.96…+18.81` bits growing. So
**(a) it SUPERSEDES, it does not prove S5**; **(b)** no S5 Lean skeleton;
**(c)** the residual is a **fixed, simultaneous operator-norm sample list**
(two-half, rank-one-selector-universal, one-time dimension cost), which the
single-restriction frame cannot express; **(d)** capped at **3.5 = 7/2**. The
cycle-06 falsifier is answered **negatively**: there is no in-frame exact-score
decomposition killing the literal accumulation, and the star absorption is a
**sampler in a two-half frame**, not an in-frame fold. **No termination change,
no frontier jump. No P=NP/P!=NP claim.**

---

## §Receipts

- **Build: NONE** (records + python only, per brief; no slot use; no Lean;
  `lean/*.lean` untouched — sister session's uncommitted
  `SettlementDialShadow.lean` edit + untracked `FrontierB3bShadow.olean` /
  `buildlog.txt` present throughout, untouched).
- **Numerics** (temp, **uncommitted**):
  `dial54/dial54.py` (+`dial54_results.json`) — two frames, three folds, brute
  validation; `dial54/run_targets.py` (+`partial_runs.json`) — the four target
  cells; `dial54/robust.py` (+`robust.json`) — split/live-set robustness.
- **Exactness:** literal `D` reuses `dial_53` `delta_matrix` (brute diff 0 in
  dial_53); residual matrices by subset-sum (zeta) transform over all `2^{n−k}`
  columns; brute validation `zeta = brute` for `n∈{8,9,10,12}` (`9,7,22,210`),
  **match 4/4**. `D_res = 2^{n−k}` exact at n=20,26,28.
- **Disclosed model note:** the two-half split here is a **plain** live-set
  split, not the full Hamming-code star partition of 22774131; it is the minimal
  faithful instantiation of the **mixed-difference** (the star blocks only refine
  the `(u,v)` index and the `r^{3/2}` charge). The advice comparison (a)/(b)/(c)
  is a **configuration-count** comparison and is frame-robust (splits/live sets
  agree).
- **HEAD:** start/finish `712fad69`. This room's committed file: this record
  only.
- **No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

---

## SOURCES

Primary (read this room):
1. D. Nag, *Wire–Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold
   Circuits*, Zenodo `10.5281/zenodo.22774131` (Sept 15 2026) — §3 star
   partition + mixed-difference (`Δ_i ∈ {−1,0,1}`, Fig 2, eq (1)); §1 design
   principle ("never pay for what can be absorbed exactly"); §4.3 universal
   sampler + eq (the operator-norm bound); App F fixed trace moment (Tropp),
   `Q = O(Nhη⁻²(4N²I)^{1/h})`, `h=4` ⇒ `2^{3k/4}`. (PDF text `dial51/wires72.txt`.)
2. D. Nag, *Wire-Charged Restrictions: Touching and the Root-Fan-In Frontier*,
   Zenodo `10.5281/zenodo.22382524` (Sept 5 2026) — Lemma 3.2, Lemma 8.1,
   **Open Problem 8.2 (Live-Literal Lemma)**, **Remark 5.1 (the regular cyclic
   OR family)**, §8 advice-budget fact (`k−σ log n` vs `k log R`).

In-repo rows read: `papers/loop_settlement_dial_53.md`;
`papers/tier3_loop_cycle06.md`; `papers/loop_settlement_dial_51.md`;
`papers/watson_tier3_batching.md`.
