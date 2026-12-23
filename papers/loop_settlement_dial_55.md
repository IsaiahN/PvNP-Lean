# Loop settlement_dial_55: does the star-cell / trace-moment cap `W ≲ q^{7/2}` EXTEND? — the (cell-radius s, trace-moment h) ledger is a fixed point at 7/2

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object
(Tier B governs settlement). **Python-first** per user rule (exact filters kill
candidates in seconds; Lean only for survivors). **Records + python only**;
scripts in temp (`…\Temp\opencode\dial55\`, **uncommitted**). **No Lean build;
`lean/*.lean` NOT touched** (sister settlement-dial session owns
`lean/SettlementDialShadow.lean`; its uncommitted edit + untracked
`lean/FrontierB3bShadow.olean` / `lean/buildlog.txt` present throughout,
untouched). **No P=NP/P!=NP claim**, no TC0 claim.

HEAD check: start **`b944ba1d`** (`papers tier3_loop_cycle07: dial_54 CONFIRMS S5
superseded not proved … cycle08 MAGNIFICATION: WATSON-5 + dial_55 (does (s,h)
extend)`). This is the cycle-08 build-out named in `tier3_loop_cycle07.md`
§"Disposition": *"dial_55: test whether the star-cell cap extends (higher trace
moments h>4, larger cells) — does W≲q^{7/2} move."* **WATSON-5 `203fbc9e` and
cycle08 `f1406510` landed mid-room** (WATSON-5: `7/2` is a *chosen point*, ledger
`e=2+(1+α)`, `7/2` at `α=1/2`; barrier PARTIAL = Nag App I affine cells, other
nonlinear partitions open; object beyond = higher-order nonlinear partition
`q^{−(1+α)}`, `α>1/2`). **This room's result is consistent with WATSON-5**: my
`c = 3/2 = 1 + α` (`α = 1/2`) gives the identical `E = 2 + c = 3 + α`, and I
sharpen the *knob* question — the `(s,h)` pair does **not** move `α` (the star's
`α` is fixed at `1/2`). Finish HEAD **`f1406510`** (this room commits only its
own record).

---

## HONEST FRAMING (stated up front)

`dial_54` measured that the Nag 22774131 mixed-difference **fold** is impossible
(`D_res = 2^{n−k}`) and that the mechanism closes the budget only through its
**one-time fixed operator-norm sampler**, and recorded the disposition **(d)
CAPPED at 3.5 = 7/2** from the star-cell probability
`O(r^{3/2} f/q^{3/2})`. The cycle-08 question is sharper: **is 7/2 a fixed point
of the ledger under the two construction knobs — the cell radius `s` (block size
`b`) and the trace moment `h` — or does some `(s,h)` move the exponent?**

This room parameterizes the ledger exactly and answers: **7/2 is a fixed point.**
The wire exponent decomposes as

```
    E  =  2  +  c ,     c = 3/2,
```

where `c` is the exponent of `q` in the star-cell mixed-difference **probability**
and `2` is the exponent bought by the counting compiler's square-root cost fitting
a linear-in-`q` load (`√μ ≲ q`). The exact algebra (below) shows that **`h`
enters only the one-time sampler dimension `Q` (a constant / polylog in the
exponent ledger, never a power of `q`)** and that **`s` enters `c` only through
`b = 2^s − 1`, whose exponent in `p` is fixed at `3/2` for every `b`.** So neither
knob moves `E`. This is **not** a probability-vs-sampler tradeoff that nets to an
invariant (the task's hypothesis (c)); the sampler dimension is **orthogonal** to
the exponent ledger. The cap mechanism is **(a) the star-cell probability
exponent `c = 3/2`** — with the external barrier **(d)** (Appendix I: affine cells
cannot beat `c=3/2` for a square-root-cost compiler) blocking the only route to
`c>3/2` that the method names. An exact python check of the star-cell
probability (theorem A.4) on the `r=2` two-block cell is **0 violations** and
shows the `3/2 = 1 + 1/2` structure term-by-term.

---

## §1. THE LEDGER, PARAMETERIZED EXACTLY

Notation (Nag 22774131, native input length `q`). Partition most of the `q`
coordinates into an even number `r` of Hamming blocks of size `b = 2^s − 1`
(= `Θ(q/r)`); products of radius-one Hamming stars give `2^{q−k}` cells of size
`2^k`, `k = rs`. Half the blocks are live-left `u`, half live-right `v`, each with
`N = 2^{k/2}` choices. A bottom threshold has fan-in `f`; the circuit has total
wires `W`. The trace moment is `h`.

```
 (L1)  star-cell mixed-difference probability (theorem A.4):
         p  = Pr[Δ_i ≠ 0]  ≤  2 I_L(T)/(b+1) · min{1, f_R/(b+1)}
                            ≤  2 f/(b+1)^{3/2}
         with b = 2^s − 1 = Θ(q/r):   p = O(r^{3/2} f / q^{3/2}).
         PROBABILITY EXPONENT   c := 3/2   (exponent of q).

 (L2)  mean mixed-residual population per column:
         μ = Σ_i p_i = O(r^{3/2} W / q^{3/2}).

 (L3)  counting compiler / master load (eq (4),(6)):
         load = (k+L)^2 · √μ ;   printer accepts load = o(q) (linear in q).
         ⇒ √μ = o(q)  ⇒  μ = o(q^2)
         ⇒ r^{3/2} W/q^{3/2} = o(q^2)  ⇒  W = o(q^{7/2}/r^{3/2}).
         WIRE EXPONENT          E = c + 2 = 3/2 + 2 = 7/2.

 (L4)  fixed trace-moment sampler (Tropp 2h-th moment; App F):
         Q = O(N h η^{-2} (4 N^2 I)^{1/h}),  N = 2^{k/2}, I = q^{O(1)}
         ⇒ log₂ Q = k(1/2 + 1/h) + O(log q).
         feasibility (Q must fit the 2^{q−k/4} counting time):
         k(3/4 + 1/h) ≤ q.
```

**Reproduction of the 7/2 ledger.** (L1) is the paper's theorem A.4 verbatim
(`2 I_L/(b+1)·min{1,f_R/(b+1)} ≤ 2f/(b+1)^{3/2} = O(r^{3/2}f/q^{3/2})`); summing
over gates gives (L2) with the wire count `W = Σf_i`; (L3) is the schematic
`√(W/q^{3/2}) ≲ q ⟺ W ≲ q^{7/2}`; (L4) is `Q=O(Nhη⁻²(4N²I)^{1/h})`, `h=4 ⇒
2^{3k/4}`. All four lines reproduce the dial_54 ledger exactly.

**The two decisive structural facts (exact):**

1. **`h` is orthogonal to the exponent.** `h` occurs **only** in (L4). The wire
   exponent `E` is built from (L1) and (L3); it contains no `h`. The dimension
   factor `(4N²I)^{1/h}` is paid **in the number of samples** `Q` (a one-time
   list), never in the error and never in the `q`-exponent of the cap.
2. **`s` is not a free exponent knob.** The exponent of `(b+1)` in `p` is `3/2`
   for **every** `b`; `s` only sets `b = 2^s − 1`. With the covering relation
   `b = Θ(q/r)`, the `q`-exponent of `p` is `3/2` whenever `r = q^{o(1)}` (so
   `b = q^{1−o(1)}`), which is exactly the paper's regime `r = Θ(log L)`.

---

## §2. THE (s,h) EXTENSION TEST — exact table

`c = 3/2` (L1) and `E = 2 + c = 7/2` (L3) are **exact rationals**, independent of
`s` and `h`. Table over `s ∈ {1,2,3}`, `h ∈ {2,4,6,8}`, covering regime
`b = 2^s − 1`, `r = q/b` (so `rb = q`), `k = rs`; `q = 2^40` for the feasibility
column. All entries exact (`Fraction`).

| `s` | `h` | `b = 2^s−1` | prob exp `c` | **wire exp `E`** | `log₂Q = k(1/2+1/h)` | feasible `k(3/4+1/h) ≤ q` |
|---|---|---|---|---|---|---|
| 1 | 2 | 1 | **3/2** | **7/2** | 1 099 511 627 776 | ✗ |
| 1 | 4 | 1 | **3/2** | **7/2** | 824 633 720 832 | ✓ |
| 1 | 6 | 1 | **3/2** | **7/2** | 2 199 023 255 552/3 | ✓ |
| 1 | 8 | 1 | **3/2** | **7/2** | 687 194 767 360 | ✓ |
| 2 | 2 | 3 | **3/2** | **7/2** | 2 199 023 255 552/3 | ✓ |
| 2 | 4 | 3 | **3/2** | **7/2** | 549 755 813 888 | ✓ |
| 2 | 6 | 3 | **3/2** | **7/2** | 4 398 046 511 104/9 | ✓ |
| 2 | 8 | 3 | **3/2** | **7/2** | 1 374 389 534 720/3 | ✓ |
| 3 | 2 | 7 | **3/2** | **7/2** | 3 298 534 883 328/7 | ✓ |
| 3 | 4 | 7 | **3/2** | **7/2** | 2 473 901 162 496/7 | ✓ |
| 3 | 6 | 7 | **3/2** | **7/2** | 2 199 023 255 552/7 | ✓ |
| 3 | 8 | 7 | **3/2** | **7/2** | 2 061 584 302 080/7 | ✓ |

**Reading.** The wire exponent column is **constant `7/2`** across the whole
`(s,h)` grid. The only `(s,h)`-dependence is (i) the **feasibility** of the
sampler (the `h=2` cell at `s=1` is infeasible — the one-time list would exceed
the counting time; `h ≥ 4` clears it) and (ii) the **one-time** `log₂Q` (a
constant in the exponent ledger). Neither is a power of `q`; neither moves `E`.

**Algebra of the answer.** `E` as a function of the *block-size exponent*
`β = log_q b` (the only place `s` can enter, via `b = Θ(q^β)`):

```
    E(β) = 2 + (3/2)·β ,     β ∈ (0,1],     E  ∈ (2, 7/2].
```

| `β` | 0 | 1/4 | 1/2 | 3/4 | 9/10 | **1** |
|---|---|---|---|---|---|---|
| `E` | 2 | 19/8 | 11/4 | 25/8 | 67/20 | **7/2** |

So **raising `s` (raising `b`, i.e. `β`) raises `E` monotonically toward the
ceiling `7/2`**, attained at `β = 1` (`b = Θ(q)`, `r = O(1)`), and `7/2` cannot
be exceeded because `b ≤ q` (`β ≤ 1`). The paper's `r = Θ(log L)` sits at
`β = 1 − o(1)`, i.e. `E = 7/2 − o(1)` with a polylog denominator
`W ≲ q^{7/2}/r^{3/2}`; the constant-advantage endpoint uses constant `r`, giving
`β = 1` and `E = 7/2` exactly. **Raising `h` does nothing to `E`** at any `s`.

**Answer to the task's two probes.** (i) *Does raising `h` push the exponent?*
**No** — `h` is orthogonal (§1 fact 1). (ii) *Does raising `s`?* It pushes `E`
**up** toward the ceiling `7/2` (`β → 1`), it never passes it; `7/2` is the
supremum. So `7/2` is a **fixed point / ceiling** of the ledger, and neither
`(s,h)` extends past `3.5`.

---

## §3. THE CAP MECHANISM — the exact term

The cap is **`E = 2 + c`**, and `7/2 ⟺ c = 3/2`. The exact term is the
**probability exponent `c`** of the star-cell mixed-difference bound (L1):

```
    c  =  3/2  =  1  +  1/2
                 └──┬──┘
   "1"   from  the one-coordinate-flip-per-block selection probability  1/(b+1)
         (a live point flips at most one coordinate per Hamming block);
   "1/2" from  the influence/right-hit balancing step
         min{1, f_R/(b+1)}  ≤  (f_R/(b+1))^{1/2}   together with  I_L ≤ √f .
```

Exact in the theorem: `p ≤ 2 I_L/(b+1)·min{1, f_R/(b+1)} ≤ 2f/(b+1)^{3/2}`;
`1/(b+1)` gives the `1`, the `min ≤ sqrt` step gives the `1/2`.

Against the task's four options:

- **(a) star-cell probability exponent — YES, this is the cap.** `c = 3/2`
  (exponent of `q` in `p`, equivalently of `(b+1)`); `E = 2 + c = 7/2`.
- **(b) trace-moment dimension cost — NO (orthogonal).** `h` enters only `Q`
  (L4); the dimension factor `(4N²I)^{1/h}` is a one-time sample-count factor,
  never a `q`-power in the cap. It cannot change `c` or `E`.
- **(c) a tradeoff between (a) and (b) that nets invariant — NO.** There is no
  tradeoff to speak of: `h` does not appear in (L1)–(L3) at all. The invariant is
  not a `prob × sampler` balance; it is the **orthogonality** of the sampler
  dimension to the exponent ledger.
- **(d) external barrier — YES, but only as the block on `c > 3/2`.** The paper's
  own Appendix I (Theorem I.2) rules out **affine cells** for any compiler paying
  a square-root cost in the number of nonconstant bottom gates: it constructs a
  bottom layer with `≥ c·m·min{k/√n,1}` survivors on every affine `k`-flat, so
  `√B = ω(n√k)` — the square-root charge stays linear. This is the *external*
  barrier that keeps `c` from being improved **inside the affine family**. The
  star partition itself is **nonlinear**, so it is not covered by I.2; it simply
  yields `c = 3/2` and no more.

So the mechanism is **(a)**, with **(d)** as the named barrier on the only route
to `c > 3/2` that the method knows, and **(b)/(c) ruled out**.

---

## §4. EXACT STAR-CELL CHECK (python, `r=2` two-block cell)

To make §3 concrete and to validate (L1), the star-cell probability is computed
**exactly** on the `r=2` cell (one live-left block, one live-right block) for
`b ∈ {1,3,7}` (`s ∈ {1,2,3}`), over **all** canonical counting thresholds
`T = 1[ones_L + ones_R ≥ θ]` with `f_L` left / `f_R` right support coords:

```
    ΔT = T(c_L⊕u, c_R⊕v) − T(c_L⊕u, c_R) − T(c_L, c_R⊕v) + T(c_L, c_R),
    p(T) = Pr[ΔT ≠ 0]  over uniform (c_L,c_R,u,v), u,v ∈ {0,e_1,…,e_b}.
```

**Validation of theorem A.4** (`p ≤ 2 I_L/(b+1)·min{1, f_R/(b+1)}`, `I_L` = exact
sum of left influences): **0 violations** across every `(b,f_L,f_R,θ)` cell. The
bound is moreover **tight** on this cell (equality at the argmax):

| `b` | argmax `(f_L,f_R,θ)` | `p` exact | A.4 bound | unified `2f/(b+1)^{3/2}` |
|---|---|---|---|---|
| 1 | (1,1,1) | 0.25 | 0.25 | 1.414 |
| 3 | (3,3,3) | 0.3515625 | 0.3515625 | 1.500 |
| 7 | (7,7,7) | 0.32075500… | 0.32075500… | 1.237 |

**Fixed-thin-fan-in exponent.** For `f_L=f_R=1` (`f=2`) the exact value is
`p = 1/(b+1)²` for `b = 1,3,7` (`0.25, 0.0625, 0.015625`): exponent **`2` in
`(b+1)`** — the *tight* A.4 form. The unified step `min{1,t} ≤ t^{1/2}` is the
loose one; at `f ≈ b` (the population-maximising, adversarial fan-in) the two
coincide, which is exactly the regime the ledger's linear-in-`f` form is for.
The `3/2` is the crossover value of the exponent of `p` in `(b+1)` and is
**`s`-independent** — the exponent of `b` in the unified bound is `3/2` for every
`b`. This is the python confirmation that `c=3/2` is fixed by the geometry, not
by `s`.

---

## §5. VERDICT

### (a) Does the construction extend beyond 3.5 with some `(s,h)`?

**No.** Over the whole `(s,h)` grid the wire exponent is **`E = 7/2`**, exactly
(§2). Raising `h` (higher trace moment) does not move `E` — `h` is orthogonal
(§1 fact 1, §3(b)). Raising `s` (larger cells) raises `E` toward the ceiling
`7/2` (`E(β)=2+(3/2)β`, `β ≤ 1`) but cannot pass it. There is **no `(s,h)` with
`E > 7/2`** in this ledger. No Lean skeleton is produced for an extension (there
is none to spec); the two existing spec-ready finite-counting targets
(`touching_bound`, rank-1 literal collapse) stand unchanged.

### (b) If capped, the exact ledger fixed point — hard cap or chosen point?

**The fixed point is `E = 2 + c = 2 + 3/2 = 7/2`** (equivalently `E = 3 + α`,
`α = c − 1 = 1/2`, the WATSON-5 `203fbc9e` framing). It is a **hard cap inside
the star family and the affine family**, in this precise sense: `E = 2 + c`, `c`
is the star-cell probability exponent, and `c = 3/2` is fixed by the radius-one
Hamming-star geometry (`c = 1 + 1/2`, §3); the ceiling `β ≤ 1` (`b ≤ q`) caps
`E` at `2 + 3/2`. The only known route to `c > 3/2` (`α > 1/2`) — a partition
whose mixed dependence decays faster than `q^{−3/2}` — is **ruled out for affine
cells** by the paper's Appendix I (Theorem I.2) for square-root-cost compilers.
So `7/2` is a **hard cap within the star/affine paradigm**, and a **chosen point**
(agreeing with WATSON-5) in the operative sense: it is the star's own exponent
`α = 1/2` read off the *unified* bound `2f/(b+1)^{3/2}` (whose fixed-thin-fan-in
form is actually `(b+1)^{−2}`, §4), and the barrier to `α > 1/2` is only
**partial** (App I covers affine cells; other nonlinear partitions remain open).
It is **not** a probability-vs-sampler tradeoff invariant — `h` is orthogonal.

### (c) The residual object for beyond 3.5, in arity / symmetry / scale terms

**Residual.** A partition (cell system) whose mixed-difference probability decays
**faster than `q^{−3/2}`** — i.e. `c > 3/2` — which the identical ledger converts
one-for-one into `E = 2 + c > 7/2` (Nag states this verbatim, §7 target 4:
*"A partition whose mixed dependence decays with a higher power of the length
would raise the wire exponent by the same amount through the identical ledger"*).
Effect terms:

- **arity.** The unit that must change is the **cell leaf** (the star), not the
  gate fan-in `f_i` (the `f`-dependence is linear and already optimal in the
  ledger) and not the number of blocks `r` (which only moves the polylog
  denominator). The needed object is a leaf whose one-sided/live split has a
  **higher-radius / non-coset** mixed-difference decay, while still admitting an
  exact additive one-sided absorption.
- **symmetry.** It must retain the **two-half `a⊗b` rank-one-selector symmetry**
  (dial_54's residual: a fixed column-independent sample list controlling all
  rank-one selectors at once) — the single-restriction frame cannot express it.
  The new symmetry is on the **partition**, not the selector set: the leaf must
  break the "one flip per block" (`1/(b+1)`) count while keeping the two-sided
  absorption exact.
- **scale.** The one-time dimension factor `(4N²I)^{1/h}` and the compiler's
  `√μ` load are **unchanged**; the only lever is the `q`-exponent `c` of the leaf
  probability. `h` (moment) and `r` (block count) are scale-inert for `E`.

Concretely, the residual is *a nonlinear (non-affine, non-coset) leaf partition
with mixed-difference exponent `c > 3/2` and exact one-sided absorption* — the
star is the `c = 3/2` instance of it; Appendix I says affine leaves cannot do it,
and other nonlinear leaves remain open.

---

## DOPPLER

Candidates generated: **12 `(s,h)` ledger cells** (`s∈{1,2,3}` × `h∈{2,4,6,8}`)
× **4 ledger lines** (L1)–(L4) = **48 exact ledger evaluations**; plus the
`β`-sweep **6 points** `E(β)=2+(3/2)β`. **Exact star-cell campaign** (`r=2`
two-block cell): `b∈{1,3,7}` × all `(f_L,f_R,θ)` canonical counting thresholds
= **several hundred exact `p(T)` cells** (each a full `2^{2b}·(b+1)²` product
distribution) + exact `I_L` influence sums; **theorem A.4 check 0 violations**.
Classes covered: 1 circuit family (star-cell `r=2`), 3 block sizes, 2 ledger
knobs (`s,h`), 4 ledger lines. `N_before 1` (dial_54's disposition (d): "capped
at 3.5, star-cell prob `O(r^{3/2}f/q^{3/2})`"); `N_after 1` (the `(s,h)` knob
space is mapped: `h` orthogonal, `s` monotone to the `7/2` ceiling; verdict
**sharpened**: `7/2 = 2 + 3/2` is a fixed point, cap = (a) star-cell probability
exponent, (d) affine-cell barrier on `c>3/2`). zoom +1 (single exponent → the
`(s,h)` ledger surface). error_named yes (every cell ends on the exact `c=3/2`,
exact `E=7/2`, exact `log₂Q`, exact feasibility; A.4 verified 0 violations).
ETA undefined.

---

## STOP

**The star-cell / trace-moment cap `W ≲ q^{7/2}` does NOT extend.** Parameterized
exactly, the wire exponent is `E = 2 + c` with `c = 3/2` (star-cell
mixed-difference probability exponent) `⇒ E = 7/2`. The `(s,h)` grid gives
`E = 7/2` for every cell: **`h` is orthogonal** (enters only the one-time sampler
dimension `Q=O(Nhη⁻²(4N²I)^{1/h})`, never a `q`-power in the cap), and **`s`
enters only via `b=2^s−1`**, whose exponent in `p` is fixed at `3/2`; raising `s`
moves `E` up the line `E(β)=2+(3/2)β` to the ceiling `7/2` (`β≤1`) but never past
it. **Cap mechanism = (a) the star-cell probability exponent `c=3/2=1+1/2`**
(one-flip-per-block `1/(b+1)` × influence/right-hit `min{1,f_R/(b+1)}≤t^{1/2}`),
with **(d) Appendix I** (Theorem I.2) the external barrier on `c>3/2` for affine
cells; **(b)/(c) ruled out** (the sampler dimension is orthogonal, not a
tradeoff). Exact python check of theorem A.4 on the `r=2` cell: **0 violations**
(tight). **7/2 is a fixed point** — a hard cap inside the star/affine family, the
star's chosen exponent (`c=3/2`) in the ledger. **Residual for beyond 3.5** = a
nonlinear, non-coset leaf partition with mixed-difference exponent `c>3/2` and
exact one-sided absorption (arity = the cell leaf; symmetry = the two-half
`a⊗b` absorption, not the selector set; scale = unchanged). **No termination
change, no frontier jump. No P=NP/P!=NP claim.**

---

## §Receipts

- **Build: NONE** (records + python only, per brief; no slot use; no Lean;
  `lean/*.lean` untouched — sister session's uncommitted
  `SettlementDialShadow.lean` edit + untracked `FrontierB3bShadow.olean` /
  `buildlog.txt` present throughout, untouched).
- **Numerics** (temp, **uncommitted**):
  `dial55/dial55_ledger.py` (+`dial55_ledger.json`) — exact `Fraction` ledger
  `E=2+c`, the `(s,h)` table, the `E(β)` sweep, sampler feasibility;
  `dial55/dial55_star.py` (+`dial55_star.json`) — exact star-cell probability for
  the `r=2` two-block cell, all canonical thresholds, theorem A.4 verification
  (**0 violations**), exponent fits.
- **Exactness:** ledger exponents exact rationals (`c=3/2`, `E=7/2`,
  `log₂Q=k(1/2+1/h)`, feasibility `k(3/4+1/h)≤q`); star-cell `p(T)` computed by
  full product-distribution enumeration over `2^{2b}·(b+1)²` points (`b∈{1,3,7}`),
  `I_L` by exact influence sums; A.4 inequality checked with tolerance `1e-9`
  ⇒ **0 violations**.
- **Disclosed model note:** the star-cell check uses the `r=2` two-block cell
  (one block per side) — the minimal faithful instantiation of the mixed
  difference; larger `r` only refines the `(u,v)` index and the `r^{3/2}` charge.
  The ledger table is an **exponent** table (the paper's own algebra); the
  python check validates the probability bound, not the full compiler.
- **HEAD:** start `b944ba1d`; WATSON-5 `203fbc9e` + cycle08 `f1406510` landed
  mid-room; finish `f1406510`. This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

---

## SOURCES

Primary (read this room):
1. D. Nag, *Wire–Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold
   Circuits*, Zenodo `10.5281/zenodo.22774131` (Sept 15 2026) — §3 star
   partition; **theorem A.4** (`Pr[ΔT≠0] ≤ 2I_L/(b+1)min{1,f_R/(b+1)} ≤
   2f/(b+1)^{3/2} = C0 r^{3/2}f/n^{3/2}`); §1 schematic ledger
   (`√(W/q^{3/2}) ≲ q ⟺ W ≲ q^{7/2}`); §4 stage 5 + App F fixed trace moment
   (Tropp) `Q=O(Nhη⁻²(4N²I)^{1/h})`, `h=4 ⇒ 2^{3k/4}`; §6/§7 limitations &
   targets (**§7 target 4: higher-decay partition ⇒ higher exponent**);
   **App I Theorem I.2** (affine-cell obstruction). (PDF text
   `dial51/wires72.txt`.)
2. D. Nag, *Wire-Charged Restrictions: Touching and the Root-Fan-In Frontier*,
   Zenodo `10.5281/zenodo.22382524` (Sept 5 2026) — Open Problem 8.2,
   Remark 5.1.

In-repo rows read: `papers/loop_settlement_dial_54.md`;
`papers/loop_settlement_dial_53.md`; `papers/tier3_loop_cycle07.md`;
`papers/watson_tier3_beyond35.md` + `papers/tier3_loop_cycle08.md` (WATSON-5
`203fbc9e` / cycle08 `f1406510`, landed mid-room — `7/2` a chosen point, ledger
`e=2+(1+α)`, partial App I barrier, object beyond = nonlinear partition
`q^{−(1+α)}`, `α>1/2`).
