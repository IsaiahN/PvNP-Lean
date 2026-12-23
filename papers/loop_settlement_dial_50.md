# Loop settlement_dial_50: depth-3 THR∘THR∘THR **TAIL-ONLY** estimator — the Cramér / Littlewood-Offord / truncated-mgf tail objects all **collapse to the Gaussian/CLT** and inherit the **Θ(1) shape floor**; **no single tail object is sub-floor on all 10 death families** → density floor **fundamental for tails** (loop stop-condition (b))

Scope: **carried-blocker side-investigation** into the depth-3 TC0
(THR∘THR∘THR) object. **TIER B governs settlement**; NOT frontier-link
work; carries NO kernel evidence. Python-first per user rule (exact
filters kill candidates in seconds; Lean only for survivors).
Records + python only; scripts in temp
(`…\Temp\opencode\dial50\`, uncommitted). **No Lean build.**
`lean/SettlementDialShadow.lean` NOT touched (sister settlement-dial
session owns it; its uncommitted edits + untracked olean present
throughout, untouched). No P=NP/P!=NP claim, no TC0 claim.
HEAD check: start **`3ac55b59`** (`papers loop_settlement_dial_49`,
the density leg of this same cycle-01 answer); **head moved mid-room** —
the sister session landed cycle02 `0bc57d39` (WATSON-2 tail floor,
FORECAST REFUTED), cycle03 `139389dc` (WATSON-3 import hunt) and the
termination `02a50458` (depth-3 track TERMINATED, loop PAUSED) while this
room ran. **Finish HEAD `02a50458`.** This room's numeric result is the
"final leg / numeric tail-object confirmation" cycle02 names (§7 reconciles).

DECIDES: build the accepted cycle-01 **tail-only candidate** — the top
gate consumes only the CDF value `P[S≥θ]` (a TAIL), so a *coarser* object
than the density might compute it below the density floor — and
ground-test whether any tail object reaches error o(1) at
sub-exponential cost: **(a)** Cramér/large-deviations (exact
`λ(k)=log E[e^{kS}]` + rate `I(a)=sup_k{ka−λ(k)}` + saddle point);
**(b)** Littlewood-Offord / anti-concentration tail bounds;
**(c)** truncated mgf order r (`λ_r` from the first r cumulants; Cramér on
`λ_r`). Report per-family error **vs r** and **vs n**, the exact failing
term, and — per the dial_49 dialogue — **(i)** the LP/Edgeworth split,
**(ii)** survivor vs dichotomy, **(iii)** `|λ4|` sensitivity, **(iv)**
family-adaptive hybrid with a computable proxy.
HOURS: one python campaign (ground + 3 tail objects + θ/z sweeps +
density-route comparison); no kernel build.
PRIOR: dial_49 (density leg: LP needs K=Θ(n); Edgeworth divergent on
O(1)-cumulant families; `corr(|λ4|,LPwidth)=−0.73`; restriction NULL),
dial_48 (exact ground to n=80; 0/33 core PASS), dial_14 (Gaussian Θ(1)
limit bias −0.0353; depth-2 moment survivor), dial_08 (`δ_r=Θ(1/r)`;
`E_d=Θ(min(1,n^{c(d−1)/2}/r))`), `watson_tier3_degree_relocated`
(accuracy floor `r ≥ n^{c(d−1)/2}/δ` ∩ cost ceiling `r·log n ≤ n^{1−Ω(1)}`
= ∅ at d=3), `tier3_loop_cycle01` (spawns this tail test).

## 0. OBJECT + the exact identity that carries everything

Depth-3 object: middle gates `g_i(x)=1[w_i·x≥b_i]∈{0,1}`, i=1..m,
sharing `x∈{0,1}^n`; top gate `T(x)=1[Σ_i α_i g_i(x) ≥ θ]`. For every
death family `α_i=1`, `θ=top` ⇒ `S(x)=Σ_i g_i ∈{0..m}` and ground
acceptance **`= P[S≥θ]`** = dial_48 GROUND (exact; validated vs brute
n≤20 diff 0 there, re-validated here).

The one exact identity: with `S′_u = Σ_{|U|=u} E[∏_{i∈U} g_i]`
(dial_48 `SprimeF`, validated vs brute diff 0), the **exact mgf is a
polynomial in `(e^k−1)`**,

  `M(y)=E[y^S]=Σ_{u=0}^{m} S′_u (y−1)^u`,  `y=e^k`,  `λ(k)=log M(e^k)`,

so the whole tail object (mgf, rate function, all cumulants) reduces to
dial_48's validated gate-product sums — no new sampling, no 2^n at
large n. (Equivalently the exact distribution `P[S=s]=Σ_{u≥s} S′_u
C(u,s)(−1)^{u−s}`; used as ground.) Records + python only.

## 1. GROUND + VALIDATION

Ground = `d48.GROUND[name](n)` re-derived from the exact distribution
`dist_exact(name,n)`; **dist-vs-brute max diff 0.00e+00** (repMaj/ident/
thrshift/nested/exp/expOff/domtail, n≤15); **dist-ground vs dial_48
GROUND max diff 1.11e-16** at n=30..80. Ground table identical to
dial_48/49 (repMaj 0.455536, ident 0.455536, thrshift 0.288215, nested
0.501266, exp 0.506173, expOff 0.407407, domtail 0.250000, randSubEns0
0.493981, randSubEns2 0.469928, shared 0.687499 at n=80).

## 2. TAIL OBJECTS — definitions (exact where possible)

- **(a) Cramér / large deviations.** Exact `λ(k)=log E[e^{kS}]` (§0);
  rate `I(a)=sup_k{ka−λ(k)}`; two readings reported:
  **(a-rate)** the leading exponential `P̂=exp(−I(θ))` (Chernoff/LD rate),
  **(a-saddle)** the Bahadur-Rao lattice saddle point with Gaussian
  handoff, `P̂=min(exp(−I)/((1−e^{−k*})√(2πλ″(k*))), Φ((μ−θ+½)/σ))` for
  the upper tail (`k*` solves `λ′(k*)=θ−½`), the max-form for `θ<μ`.
  In the central regime (`|k*|σ≪1`) this **reduces to the CLT value
  `Φ((μ−θ+½)/σ)`** — verified at n=80.
- **(b) Littlewood-Offord / anti-concentration.** Atom bound
  `B_LO=C(n,⌊n/2⌋)/2^n` (≈√(2/πn)); tail interval
  `[max(0,1−θ·B_LO), min(1,(m−θ+1)·B_LO)]`.
- **(c) Truncated mgf order r.** `λ_r(k)=Σ_{j≤r} κ_j k^j/j!` (first r
  exact cumulants); same regularized saddle construction on `λ_r`.

Cost: (a) exact mgf = the full moment sequence (order m=n; **exp**);
(c) order r = `r·log(mn)` (dial_14 charge; **sub-exponential** for
`r=o(n/log n)`); (b) O(n·log) to form `B_LO` (poly).

## 3. CENTRAL TABLE — canonical θ (=dial_48 top), n=30 → n=80

`λ3=κ3/σ³`, `λ4=κ4/σ⁴`. `aRateErr=|exp(−I)−g|`; `aErr=|(a-saddle)−g|`;
`cErr`=`|(c)−g|` (identical at r=2 and r=12 — **no r-dependence**);
`LOw`=LO interval width; `LPw8`=sharp Chebyshev-Markov width K=8
(dial_49 density LP); `Edg8`=Edgeworth error K=8 (dial_49).

| family | g(80) | λ3 | λ4 | aRateErr | **aErr** | **cErr r2÷r12** | LOw | LPw8 | Edg8 |
|---|---|---|---|---|---|---|---|---|---|
| repMaj | 0.45554 | +0.179 | −1.968 | 0.539 | **0.004** | **0.004** | 1.000 | 0.0000 | 0.001 |
| ident | 0.45554 | 0 | −0.025 | 0.538 | **0.000** | **0.000** | 1.000 | 0.5040 | 0.000 |
| thrshift | 0.28822 | 0 | −0.025 | 0.567 | **0.000** | **0.000** | 1.000 | 0.4474 | 0.000 |
| nested | 0.50127 | 0 | −1.880 | 0.499 | **0.004** | **0.004** | 1.000 | 0.0585 | 0.000 |
| exp | 0.50617 | 0 | −1.200 | 0.494 | **0.002** | **0.002** | 1.000 | 0.2722 | 0.001 |
| expOff | 0.40741 | 0 | −1.200 | 0.542 | **0.033** | **0.033** | 1.000 | 0.2878 | 0.011 |
| domtail | 0.25000 | +1.155 | −0.667 | 0.622 | **0.037** | **0.037** | 1.000 | 0.0000 | 0.024 |
| randSubEns0 | 0.49398 | 0 | −1.219 | 0.506 | **0.002** | **0.002** | 1.000 | 0.2677 | 0.001 |
| randSubEns2 | 0.46993 | 0 | −1.219 | 0.525 | **0.012** | **0.012** | 1.000 | 0.2711 | 0.005 |
| shared | 0.68750 | −0.533 | −0.857 | 0.184 | **0.019** | **0.019** | 1.000 | 0.2614 | 0.010 |

Three facts stand out: **(1)** the pure Cramér rate `exp(−I)` is
**vacuous** at the central θ (error 0.18–0.63; `I=O(1/n)` there so
`exp(−I)→1`); **(2)** the regularized saddle (a) and the truncated mgf
(c) are **identical for every r=2..12** — increasing the order does
**not** move the tail error; **(3)** the LO interval is **[0,1]**
(width 1.000) on 9/10 families (only the small-support `shared`, m=25,
gives 0.445).

## 4. THE DECISIVE TEST — fixed-z n-sweep (is the residual o(1) or Θ(1)?)

`θ = μ + z·σ`, z fixed, n=30,40,60,80; object-(a) error (min over n):

| family | z=−1 | z=−0.5 | z=0 | z=+0.5 | z=+1 | z=+2 |
|---|---|---|---|---|---|---|
| repMaj | 0.361 | 0.236 | 0.054 | 0.101 | 0.266 | 0.297 |
| ident | 0.000 | 0.000 | 0.000 | 0.000 | 0.000 | 0.000 |
| thrshift | 0.000 | 0.000 | 0.000 | 0.000 | 0.000 | 0.000 |
| nested | 0.248 | 0.147 | 0.004 | 0.133 | 0.241 | 0.251 |
| exp | 0.049 | 0.047 | 0.002 | 0.039 | 0.053 | 0.010 |
| expOff | 0.049 | 0.047 | 0.002 | 0.039 | 0.053 | 0.010 |
| domtail | 0.455 | 0.443 | 0.250 | 0.062 | 0.072 | 0.205 |
| randSubEns0 | 0.045 | 0.050 | 0.002 | 0.015 | 0.046 | 0.003 |
| randSubEns2 | 0.045 | 0.050 | 0.002 | 0.015 | 0.046 | 0.003 |
| shared | 0.009 | 0.008 | 0.003 | 0.085 | 0.023 | 0.008 |

**The floor is Θ(1), not o(1), for every non-Gaussian family**, and is
**n-independent** (e.g. expOff z=−1: 0.049, 0.050, 0.050, 0.052 across
n; nested z=+1: 0.244, 0.248; domtail z=+1: 0.072, 0.090; repMaj z=+1:
0.266…0.292). Only the genuinely Gaussian families `ident`/`thrshift`
decay (→1e-4 → 0; z=8: 4e-18). The canonical θ happens to sit **at the
median** for most death families (top=(n+1)/2) — this *flatters* the
Gaussian tail object; the Θ(1) floor is exposed only **off-median**
(expOff 0.05, nested 0.24, domtail 0.07–0.46, repMaj 0.27).

**Exact failing term (a)/(c).** The tail objects collapse to the CLT, so
the error is the Gaussian CDF residual at the threshold,
`|Φ(z) − F_S(θ)| = |φ(z)·Σ_{k≥3} λ_k He_{k−1}(z)/k! + O(λ₃²)|`,
which is **Θ(1)** because the standardized cumulants `λ_k=κ_k/σ^k=O(1)`
are **family-fixed (n-independent)** and `z` is fixed. It does **not**
decay with n (fixed-z sweep) and does **not** decay with r (cErr r2÷r12
identical). This is the dial_08 `δ_r` shape term re-appearing in the
tail: `θ` needs only the CDF, but at the circuit-relevant (central)
threshold the CDF is exactly where the CLT/Edgeworth expansion is
forced, i.e. the *density*-floor object in disguise.

**Exact failing term (a-rate).** `exp(−I(θ))` with `I(θ)=O(1/n)` at the
median ⇒ error `→|1−g|` (0.18–0.63): the LD rate is vacuous exactly in
the regime the circuit uses. **Exact failing term (b).** LO bounds give
`P[S≥θ] ∈ [0,1]` (width 1): anti-concentration bounds the *density/atom*
(the very object the floor is about), not a Θ(1) tail; on the
maximally-dependent death families its assumptions (independent summands)
fail and it yields no information.

## 5. VERDICT — split (i), survivor (ii), sensitivity (iii), hybrid (iv)

**(i) Does the LP/Edgeworth split reappear in the tail objects? NO —
the tail routes are one-sided (Gaussian/CLT-type), not two-sided.**
Class at canonical θ (err ≤ 0.02 at n=30 and n=80):

| family | LP_K8 | Edgeworth_K8 | **tailA** | **tailC_r12** | LO |
|---|---|---|---|---|---|
| repMaj | ✓ | ✓ | ✓ | ✓ | ✗ |
| ident | ✗ | ✓ | ✓ | ✓ | ✗ |
| thrshift | ✗ | ✓ | ✓ | ✓ | ✗ |
| nested | ✗ | ✓ | ✓ | ✓ | ✗ |
| exp | ✗ | ✓ | ✓ | ✓ | ✗ |
| expOff | ✗ | ✓ | **✗** | **✗** | ✗ |
| domtail | ✓ | ✗ | **✗** | **✗** | ✗ |
| randSubEns0 | ✗ | ✓ | ✓ | ✓ | ✗ |
| randSubEns2 | ✗ | ✓ | **✗** | **✗** | ✗ |
| shared | ✗ | ✓ | ✓ | ✓ | ✗ |

The LP route wins on the **2-atom/low-support** families (repMaj,
domtail); the tail routes (a)/(c) are **one and the same Gaussian-type
object** and win only where the canonical θ sits at the **median**
(7/10), failing the **off-median-shape** families (expOff uniform,
domtail 2-atom off-median, randSubEns2 shifted). So the tail route is
closer to the **Edgeworth** side of the dial_49 dichotomy, but with a
**different failure set** — it is **not** the LP/Edgeworth split.

**(ii) Survivor?** **No.** The tail hybrid (a)∪(c) is sub-floor on
**7/10**; it fails `expOff`, `domtail`, `randSubEns2` (§4 Θ(1) floors
0.033/0.037/0.012 at canonical θ, up to 0.46 off-median). LO is
sub-floor on 0/10. **No single tail object is sub-floor on all 10
families** ⇒ **DICHOTOMY-FUNDAMENTAL**, loop **stop-condition (b)**
(genuine-absence / import statement). **No Lean skeleton** (no survivor,
per brief).

**(iii) Sensitivity to the |λ4| proxy — the tail route follows the
INVERTED (vs LP) correlation, but only OFF-median.** n=80:
`corr(|λ4|, aErr@canonical θ) = −0.005` (≈0: the canonical median-mask
hides it); `corr(|λ4|, aErr@z=+1) = +0.82`, `@z=−1 = +0.43`;
`corr(|λ4|, LPwidth) = −0.73`; `corr(|λ4|, Edgeworth err) = −0.13`.
So the **tail route's error rises with |λ4|** (positive), **opposite in
sign to the LP width** — i.e. the tail route sits on the
Gaussianity-*needing* side (same side as Edgeworth), and `|λ4|` predicts
the tail error **only away from the median**. `|λ3|` is not a predictor
(corr +0.02 at z=+1).

**(iv) Family-adaptive hybrid / computable proxy.** A proxy **is**
computable at sub-exponential cost: `λ4` (and every `λ_k`) needs only the
first k gate-product sums `S′_1..S′_k` — poly time (dial_48 `SprimeF`).
The proxy correctly flags non-Gaussian families **off-median**
(`corr 0.82`). **But the hybrid does not rescue the tail:** the adaptive
object can only switch *between* the tail routes, and (a) ≡ (c) is a
**single Gaussian-type object** while (b) is vacuous — there is **no
second tail route** for the proxy to switch **to**. Hence the
family-adaptive tail object collapses to the single object and fails on
`expOff`/`domtail`/`randSubEns2`. (The *density* hybrid LP∪Edgeworth does
cover all 10 at n=80 — `density_hybrid_all=True` — but LP needs
`K=Θ(n)` on the spread families, i.e. super-exponential cost, and
Edgeworth is divergent, dial_49; so the density hybrid is **also** not
sub-exponential.) **No adaptive object survives within sub-exponential
cost.**

**In one sentence.** *The top gate needs only the tail `P[S≥θ]`, and the
tail object (Cramér/LD, Littlewood-Offord, or truncated mgf of any order
r) is genuinely coarser than the density — but at the circuit-relevant
threshold `θ` (acceptance Θ(1), i.e. θ within O(σ) of the median) the
Cramér/LD object degenerates to the CLT and the truncated-mgf object
equals it for every r, so the tail inherits the same Θ(1) shape residual
`φ(z)Σ_{k≥3}λ_k He_{k−1}(z)/k!` (λ_k=O(1), r- and n-independent) that
kills the density route; genuine far-tail θ (z≫1), where the saddle is
valid, gives exponentially small acceptance the circuit cannot use.
Hence the density floor `r ≥ n^{c(d−1)/2}/δ` is **fundamental for tails
too**, and no family-adaptive object with a computable proxy beats it.*
This is a precise genuine-absence statement (stop (b)), NOT a proof and
NOT a frontier jump; no P=NP/P!=NP claim.

## 6. COST / FLOOR CHECK

- Tail object (c) at **r=2** (Gaussian) is already the whole object:
  sub-exponential cost (`2·log n`) and **Θ(1) error** on non-Gaussian
  families. Raising r to 12 changes the error by **0** (§3). The exact-mgf
  object (a) (order m=n, exp cost) has the **same** Θ(1) error. So the
  residual is a **form** obstruction (CLT collapse), not a cost one.
- Accuracy floor `r ≥ n^{c(d−1)/2}/δ` (d=3: `r ≥ n^c/δ`) vs cost ceiling
  `r·log n ≤ n^{1−Ω(1)}`: the tail object cannot reach the floor because
  its error is Θ(1) at **every** r below it (indeed at every r at all, on
  the death families). The set of r achieving o(1) is **empty** —
  matching the density leg (dial_49) exactly.

## 7. RECONCILIATION with WATSON-2 (`0bc57d39`) and the cycle03 termination (`02a50458`)

The sister session closed the loop mid-room: WATSON-2 (`watson_tier3_floor_tails`)
**refuted the tail-beatable forecast** structurally (tail object = c.g.f. =
moment object; required order ALSO `≥ n^{c(d−1)/2}/δ`; LO/AC/Stein return
hardness **bounds**, not values; NULL restriction coupling ⇒ witness must be
**imported** from outside the restriction frame), and cycle03 (`02a50458`)
**TERMINATED** the depth-3 track as a scoped genuine-absence/import (stop (b)+
(c)), naming the missing object `C8 MissingLemma_MiddleDecorrelationHyp`
(non-natural, not exhibited).

**This room's exact numerics CONFIRM the termination verdict:**
no tail object is sub-floor on all 10 families (§5(ii)); LO is vacuous (§2);
the truncated-mgf error is r- and n-independent Θ(1) (§4) — the tail floor
equals the density floor, matching WATSON-2 (ii)/(iii) and dial_49 exactly.
Consistent with the track's disposition: **no Lean skeleton** (no survivor).

**One numeric refinement of WATSON-2 (i).** WATSON-2 (i) asserts the tail
routes "partition **exactly** as the moment routes: Cramér/saddle-point
succeeds precisely on Gaussian-like families …; LP on the discrete/low-support
families." The exact tables here show the tail route (Cramér/saddle-point ≡
truncated-mgf) is **one-sided (Gaussian/CLT-type), not the two-sided split**:
it **also** succeeds on the *2-atom* families at the canonical threshold
(repMaj err 0.004 at n=80, λ4=−1.97 — because θ sits **at the median**, where
`Φ≈F_S`), and it **fails** `domtail` (a 2-atom family the **LP** route wins)
plus `expOff`/`randSubEns2` (which the **Edgeworth** route wins). So the tail
success set is `{ident,thrshift,repMaj,nested,exp,randSubEns0,shared}` — **not**
the LP set `{repMaj,domtail}` nor the Edgeworth set (9/10). The true determinant
is **θ-position × family shape** (the **median-mask**): `corr(|λ4|,tail err)`
is ≈0 at the canonical (median) θ but **+0.82** off-median (§5(iii)), whereas
`corr(|λ4|,LPwidth)=−0.73`. Net: the tail route is a **single Gaussian-type
object on the Edgeworth side** with a **different failure set** `{domtail,
expOff, randSubEns2}` — it does not merely re-instantiate the LP/Edgeworth
partition. This **strengthens** the termination (there is not even a two-sided
tail split for an adaptive import to exploit — §5(iv)) while **correcting** the
claim that the partitions coincide; it does not disturb the verdict (no
survivor; floor fundamental; import needed). No P=NP/P!=NP claim.



Candidates generated: 3 tail objects (a Cramér/LD ×2 readings, b
Littlewood-Offord, c truncated-mgf) × r∈{2..12} × 10 families × 4 n;
+ 12-point θ/(z-)sweep ×10 families × n=80 + 6 fixed-z n-sweeps ×4 n;
+ density-route comparison (LP/Edgeworth from dial_49) = ~1.6k tail
reconstruction instances + 40 exact-ground + 70 z-sweep + 240 fixed-z.
Filter pass rate: **0/3 tail objects survive all 10 families** (a=c:
7/10; b: 0/10). Classes covered: discrete/2-atom, CLT-like, spread
uniform, nested-step, mixture(shared), ensemble(randSub); 3 tail objects
× 11 orders. N_before 2 (density leg + tail leg of the same cycle-01
answer); N_after 2 (both legs now closed: density dial_49, tail dial_50,
**same Θ(1) shape floor, same empty r-set** — contents replaced, count
net 0 by design); zoom +1 (density level → tail level); error_named yes
(every FAIL ends on an exact Θ(1) floor value or an exact vacuous
bound/rate); ETA undefined.

## STOP

Built the cycle-01 tail-only candidate (Cramér/LD, Littlewood-Offord,
truncated mgf) exactly and ground-tested it against the same 10 death
families. Ground exact (vs brute diff 0; vs dial_48 diff 1e-16). **No
tail object reaches error o(1) at sub-exponential cost:** the Cramér/LD
object degenerates to the CLT at the central θ (rate vacuous,
`exp(−I)→1`, err 0.18–0.63); the regularized saddle and the truncated mgf
of **any order r=2..12** coincide and floor at **Θ(1)** (0.023 shared …
0.29 repMaj; 0.033 expOff, 0.037 domtail, 0.012 randSubEns2) with the
exact failing term `φ(z)Σ_{k≥3}λ_k He_{k−1}(z)/k!`, λ_k=O(1),
r- and n-independent (fixed-z n-sweep and r-sweep both flat);
Littlewood-Offord is vacuous (interval width 1). The tail routes are
**one-sided (Gaussian-type)**, not the LP/Edgeworth two-sided split;
`|λ4|` predicts the tail error only **off-median** (+0.82), opposite in
sign to the LP width (−0.73). A computable proxy (λ4, poly cost) exists
but the adaptive tail hybrid collapses (no second tail route). **Density
floor `r ≥ n^{c(d−1)/2}/δ` is fundamental for TAILS** — loop
stop-condition (b), genuine absence. **No Lean skeleton** (no survivor).
No P=NP/P!=NP claim. Tier B governs settlement.
Mid-room alignment: this numeric leg **confirms** the sister session's
cycle03 termination (`02a50458`) and refines WATSON-2 (i) — the tail route
is one-sided (Gaussian-type), not the LP/Edgeworth partition (§7).

## §Receipts

- Build: **NONE** (records+python only, per brief; no slot use; no Lean;
  `lean/SettlementDialShadow.lean` untouched — sister session's
  uncommitted edits + untracked `FrontierB3bShadow.olean`/`buildlog.txt`
  present throughout).
- Numerics: `dial50/dial50.py` (+`results.json`), `dial50/extract.py`
  (+`tables.txt`), `dial50/run.log` in temp, **uncommitted**. Reuses
  dial_48 (`GROUND`,`SprimeF`,`fam_dims`,`shared_params`) and dial_49
  (`moments_S`,`cumulants_from_moments`,`chebyshev_bounds`,
  `edgeworth_tail`,`brute_dist`) — density routes recomputed here for the
  split comparison.
- Disclosed attempts/bug-fixes: (1) first saddle form used the raw
  Bahadur-Rao `exp(−I)/(|k|σ_k√2π)` and **exceeded 1** on 2-atom families
  (lattice span m≫1; the continuous/density form is invalid at the
  central θ) — fixed by (i) the lattice factor `1−e^{−k}` and (ii) the
  Gaussian handoff `min(·,Φ)` (upper tail) / `max(1−·,Φ)` (θ<μ); (2) a
  two-sided form `1−spur` for θ<μ overshot to ~1 near the center — same
  handoff fix; (3) truncated-cgf root-find overflowed while
  bracket-doubling on a non-monotone polynomial `λ_r′` — replaced with a
  grid scan + closest-to-0 bracket; (4) θ-sweep concatenated a list `μ`
  with a float — fixed to `κ_1`. All disclosed; ground and mgf
  independently validated (diff 0 vs brute).
- HEAD: start `3ac55b59` (dial_49); **mid-room**, sister session landed
  cycle02 `0bc57d39`, cycle03 `139389dc`, termination `02a50458` (depth-3
  track TERMINATED) — finish HEAD `02a50458`, committed on top of it. This
  room's committed file: this record only. §7 reconciles with WATSON-2/03.
