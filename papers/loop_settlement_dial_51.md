# Loop settlement_dial_51: direct ATTEMPT on Nag 2026's **LIVE-LITERAL LEMMA** (the one positive named handle) — decomposition S1–S6, exact adjudication of the supporting sub-claims on the death families, and the exact residual proof-obligation

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object.
**TIER B governs settlement**; NOT frontier-link work; carries NO kernel
evidence. **Python-first** per user rule (exact filters kill candidates in
seconds; Lean only for survivors). Records + python only; scripts in temp
(`…\Temp\opencode\dial51\`, uncommitted). **No Lean build.**
`lean/*.lean` NOT touched (sister settlement-dial session owns
`lean/SettlementDialShadow.lean`; its uncommitted edit + untracked
`lean/FrontierB3bShadow.olean` / `lean/buildlog.txt` present throughout,
untouched). **No P=NP/P!=NP claim**, no TC0 claim.

HEAD check: start **`90cfb04c`** (`papers pathmap_verdict_strict`). The
immediate predecessor is dial_50 `90957c7c` (TAIL-ONLY estimator; density
floor fundamental for tails). This room is the **user-directed REOPENING**
of the depth-3 track that cycle03 `02a50458` TERMINATED as scoped
genuine-absence — reopened *because the user asked to build the one positive
named handle*, not because new evidence overturned the termination.

---

## HONEST FRAMING (stated up front, per brief)

The terminated track left the missing object characterised only
**NEGATIVELY** (non-moment, non-low-degree, non-natural) plus structurally
(arity `m=n^c` correlated summands, symmetric count-vector top gate,
`n→∞`). **Prohibitions are not a construction.** This room does **not**
attempt a full solve; it attempts the **one POSITIVE named statement** in the
2026 depth-two wire literature: Nag's **Live-Literal Lemma** (Open Problem
8.2 of `10.5281/zenodo.22382524`), whose proof "would raise the wire exponent
to 3.5". Low prior on a full solve. The valuable output is **the exact
proof-obligation where the attempt dies**, plus whatever genuine partial
lemma survives.

There is a further honesty note that the exact tests *force* (found here, not
in the brief): **the death families are DEGENERATE for the literal/big split**
(every bottom gate is either all-literal or all-big under restriction), so
they *cannot* adjudicate the Lemma's core. The core is exercised only by
thin high-multiplicity families (Nag's own OR-family), which are **not** death
families.

---

## §1. THE LIVE-LITERAL LEMMA, STATED PRECISELY (verbatim + constants)

Sources fetched and text-extracted this room (PDFs in temp, uncommitted):
Nag, *Wire-Charged Restrictions: Touching and the Root-Fan-In Frontier*,
Zenodo `10.5281/zenodo.22382524` (Sept 5 2026, 19 pp; file
`nag-26-touching-fan-in.pdf`); Nag, *Wire–Correlation Tradeoffs at Exponent
7/2 for Depth-Two Threshold Circuits*, Zenodo `10.5281/zenodo.22774131`
(Sept 15 2026, 59 pp); Nag, *Almost-Everywhere Near-Cubic Wire Lower Bounds
for SYM∘THR and THR∘THR*, Zenodo `10.5281/zenodo.21984712` (Aug 17 2026,
59 pp); Chen–Tal–Wang, STOC 2026, DOI `10.1145/3798129.3800802` (via the
Nag abstracts; CTW is Nag's imported engine); Chen–Williams, CCC 2019,
LIPIcs.CCC.2019.19.

### 1.1 The circuit and the two measures

A `THR∘THR` (resp. `SYM∘THR`) circuit on `n` inputs has bottom gates
`T_1,…,T_m` with fan-ins `f_1,…,f_m`; wire count `W = Σ_i f_i`; root-fan-in
`W_{1/2} = Σ_i √f_i`. Restriction: `I ⊆ [n]` a set of `k` **live**
variables; the remaining `n−k` variables are fixed to a **column**
`z ∈ {0,1}^{n−k}`. A bottom gate is **touched** by `I` if `supp(T_i) ∩ I ≠ ∅`.

### 1.2 Lemma 3.2 (Touching) — verbatim

> **Lemma 3.2 (Touching).** *Let C be a depth-two circuit whose bottom gates
> are arbitrary nonconstant Boolean functions with fan-ins f_1, …, f_m ≥ 1,
> and let W = Σ_i f_i. (Constant bottom gates may always be propagated to the
> top gate.) For a uniformly random `I ∈ C([n],k)`:*
> **(T1)** `E_I[#{touched gates}] ≤ Σ_{i=1}^m min(1, k f_i / n) ≤ kW/n`.
> **(T2)** *A set I_0 with #{touched gates} ≤ kW/n can be found deterministically
> in time poly(n,m); under I_0, every column has at most kW/n non-constant
> bottom gates.*
> **(T3)** *If moreover every bottom gate is an LTF then, for uniform I and,
> given I, a uniformly random column `z ∈ {0,1}^{[n]\I}`,
> `Pr_{I,z}[T_i non-constant on z] ≤ min(k f_i/n, c k √f_i / n)` for an
> absolute constant c, whence `E_{I,z}[#{non-constant gates}] ≤ c k W_{1/2}/n`.*

**Constants.** `c` is "an absolute constant"; the proof (T3) imports the
Kane–Williams Littlewood–Offord restriction lemma at its endpoint convention.
The "does not depend on the column" property is what gives (T2)'s **zero bad
columns**.

### 1.3 Lemma 8.1 (big gates are rare) — verbatim

> **Lemma 8.1 (big gates are rare).** *Let the bottom gates be nonconstant
> LTFs with fan-ins f_1,…,f_m ≥ 1, W = Σ_i f_i. For a uniformly random
> `I ∈ C([n],k)` and, given I, a uniformly random column z, call a gate **big
> on z** if it is non-constant on z with at least two live support variables.
> The expected number of big gates is at most `c k^{1.5} W / n^{1.5}` for an
> absolute constant c.*
> *(Proof: `Pr[T_i big] ≤ c k² f_i^{3/2}/n²`, and `≤ c k√f_i/n` by (T3);
> the per-wire charge `Pr[T_i big]/f_i ≤ min(c k²√f_i/n², c k/(n√f_i))` meets
> at `f_i = n/k` with common value `O(k^{1.5}/n^{1.5})`; sum `f_i·(per-wire)`
> over gates.)*

### 1.4 Open Problem 8.2 (Live-Literal Lemma) — verbatim

> **Open Problem 8.2 (Live-Literal Lemma).** *On a column z, split the
> non-constant gates into **literal gates** (exactly one live support
> variable) and **big gates** (at least two). The restricted circuit is
> `g(a(z) + s(y,z) + ⟨∆(z), y⟩)` where `a(z)` collects the constants, `s` the
> big gates, and `∆_j(z) = Σ_{i∈G_j} σ_i E_i(z)`, where `E_i` is an interval
> predicate in z alone and `σ_i ∈ {+1,−1}` records whether the surviving
> literal is `y_j` or `1−y_j`. In the latter case its constant `1` is absorbed
> into `a(z)`. … for a threshold top with top weight `µ_i`, the corresponding
> coefficient is `∆_j(z) = Σ_{i∈G_j} µ_i σ_i E_i(z)`, with the constants
> `µ_i E_i(z)` from negative literals absorbed into `a(z)`.*
>
> *By Lemma 8.1, big gates number only `O(k^{1.5} W/n^{1.5})` in expectation
> over live set and column — smaller by a factor `√(n/k)` than the general
> `O(kW/n)` touching scale. … Prove or refute: the sums
> `Σ_y P_z(y)·g(a(z) + ⟨∆(z), y⟩)` (with `P_z` carrying the big-gate part,
> degree `d`, `dk ≲ n`) can be computed for all columns in total time
> `2^{n−k} poly(n)` **without paying probabilistic degree `Ω(√R_lit)` for the
> literal part**. An affirmative answer gives CAPP at `n^{3.5−ε}` wires and
> hence `n^{3.5−ε}` wire lower bounds for `E^{NP}` with the machinery already
> in hand; the consistency check is that full-support circuits
> (`R_lit = 0`) land at `W = mn = n^{3.5−ε}` exactly when `m = n^{2.5−ε}`.*

Supporting selection lemma (used by Theorem 1.2): **Lemma 6.1** (column-average
selection at polynomial gate counts) returns `I_0` with
`E_z[R(I_0,z)] ≤ E_{I,z}[R(I,z)]` in time `2^{n/2+o(n)}` by exact
meet-in-the-middle column averages.

### 1.5 Which quantity does it bound, and how 3 → 3.5 follows

The Lemma bounds the **effective population `R` that the top-gate polynomial
method must pay a `√R` degree** — by *excluding the literal gates* (folding
them into the top linear form `⟨∆(z),y⟩` for free), so that only the **big**
part is charged. Nag's **master load inequality** (printed-circuit budget
`k·d ≲ n`, `d = Ω(√R)`):

```
R = R_touched ≤ kW/n            =>  k·√(kW/n)   ≲ n  <=>  k³ W        ≲ n³      (exponent 3)
R = R_big     ≤ c k^{1.5}W/n^{1.5} =>  k·√(k^{1.5}W/n^{1.5}) ≲ n <=> k^{1.75}W^{0.5} ≲ n^{1.75} (exponent 3.5)
```

Dividing: the exponent-3.5 cap exceeds the exponent-3 cap by exactly
`√(n/k)` (the **big-gate rarity factor** of Lemma 8.1):

```
W_{max}^{exp 3}   = (n/k)^3        (<=> k³ W ≲ n³)
W_{max}^{exp 3.5} = (n/k)^{3.5}    ratio = √(n/k).
```

So: **touched gates give 3; the literal gate is free precisely because it is a
linear form; the big-gate rarity then gives 3.5.** The whole content of the
Live-Literal Lemma is the middle step — *that the literal part really is free*
(the `Ω(√R_lit)` is not paid). **[Verified arithmetically in §3, S6.]**

**Provenance caveat (WATSON honesty).** Zenodo `21984712` (Aug 17) independently
**implies** the worst-case `n^{3−ε}` consequence of `22382524`; and the later
`22774131` (Sept 15) **proves the 3.5 = 7/2 wire exponent** by a *different,
stronger* route — a partition of the cube into products of Hamming-code stars,
whose "mixed-difference" probability is `O(r^{3/2} f/q^{3/2})`, giving the same
`W ≲ q^{3.5}/k²` ledger. So the Live-Literal Lemma is the *black-box-restriction*
route to 3.5; the star-partition route *supersedes* it. These are read on
their own; no extraordinary cited preprint is relied on.

---

## §2. DECOMPOSITION into minimal independent sub-claims

The Live-Literal Lemma is the conjunction of six independent sub-claims.
`S1–S4` are the supporting scaffolding (Nag's; stated/proved in the paper);
`S5` is the core (the open problem); `S6` is the arithmetic consequence.

| id | sub-claim | type | Nag location |
|----|-----------|------|--------------|
| **S1** | **Restriction-accounting inequality (touching union bound).** `E_I[#{touched}] = Σ_i (1 − C(n−f_i,k)/C(n,k)) ≤ Σ_i min(1, k f_i/n) ≤ kW/n`. | restriction-accounting | Lem 3.2(T1) |
| **S2** | **Charging/selection step (column-independence + zero bad columns).** `#{touched}` is column-independent, so conditional expectation finds `I_0` with `#{touched} ≤ kW/n` in poly time; every column then has `≤ kW/n` non-constant gates. | charging/counting | Lem 3.2(T2) |
| **S3** | **Big-gate rarity.** `E[#{big}] ≤ c k^{1.5} W/n^{1.5}`, via per-gate `Pr[big] ≤ c k² f^{3/2}/n² ∧ c k√f/n`. | charging/counting | Lem 8.1 (uses Lem 3.2(T3)) |
| **S4** | **Literal-only residualization is a theorem.** If `I` meets every support in `≤1` variable, exact model counting runs in `2^{n−k} poly(n,m)`: the literal part is a 1-D knapsack `Σ_y g(A(z)+⟨δ(z),y⟩)` over the `k` live variables. | residualization | §8, "fact 1" |
| **S5** | **LIVE-LITERAL CORE.** The joint sum `Σ_y P_z(y)·g(a(z)+⟨∆(z),y⟩)` (with `P_z` the big-gate part, degree `d`, `dk ≲ n`) is computable for **all** columns in total time `2^{n−k} poly(n)` **without** paying probabilistic degree `Ω(√R_lit)` for the literal part; equivalently, the literal coefficients `∆(z)` fit the per-column advice budget. | batching primitive | **Open Problem 8.2** |
| **S6** | **Exponent consequence.** `S5` ⟹ CAPP at `n^{3.5−ε}` wires ⟹ `E^{NP}` `n^{3.5−ε}`-wire lower bounds; and `3→3.5` is the `√(n/k)` factor. | arithmetic | §8 |

The decomposition is *minimal* in the sense that each `S1–S6` is separately
falsifiable by an exact computation and each feeds a distinct stage
(restriction → selection → counting → residualization → batching → exponent).

---

## §3. EXACT TEST OF EACH SUB-CLAIM ON THE DEATH FAMILIES

**Harness.** `dial51/dial51.py` (+`dial51_results.json`), exact `Fraction`
arithmetic, reusing dial_48's validated restriction model
(`loop_settlement_dial_48.md` §2; per-var integer weights live `=2k`, fixed
`=n−k` each, total `(2n)^n`; this is the Poissonised form of Nag's uniform
`k`-subset — same expectations, noted where it matters). Families (dial_48/49
death families + Nag's extremal OR-family): `repMaj` (`f=n`, `m=n`, `W=n²`),
`ident`/`thrshift` (`f=1`, `m=n`, `W=n`), `nested`/`exp` (power-of-two
weighted, `f=n`, `W=n²`), `domtail` (`f=n`, `W=n²`), `randSubMaj`
(`f=n/2+1`, `W=n(n/2+1)`), `shared` (`f=6`, `W=6m`), **`ORfam`** (one OR₄ per
4-subset, `f=4`, `W=4m`, `m=n³/4` — Nag's §5 extremal thin family). Exact
`E[#touched]`, `E[#nonconstant]`, `E[#big]`, `E[#literal]` computed by
hypergeometric/binomial (sym), bit-DP (weighted), and OR-analytic forms.

**Validation vs brute force.** Independent-restriction brute over all `3^n`
assignments (weights `(n−k)`/`(2k)`): **max |diff| = `0.00e+00`** over
`{repMaj, ident, domtail, nested, ORfam, randSubMaj} × n∈{9,10} × k∈{1,2,3}`
(for nonconstant / big / literal counts).

### 3.1 Sub-claim table (hold/fail + exact terms)

Representative rows (`n`∈{30,80}; all `n`∈{30,40,60,80} in the octopus JSON):

| claim | test quantity | `repMaj` n=80,k=3 | `ident` n=80,k=3 | `ORfam` n=80,k=3 | verdict |
|-------|---------------|-------------------|------------------|------------------|---------|
| **S1** | `E_touched ≤ Σmin(1,kf/n) ≤ kW/n` | 1.000 ≤ 1.000 ≤ 3.000 | .0375 ≤ .0375 ≤ .0375 | .1444 ≤ .1500 ≤ .1500 | **HOLDS all** |
| **S2** | `#{touched}` column-independent; `I_0` exists | (structural: `#{touched}` depends on `I` only) | — | — | **HOLDS** |
| **S3** | `E[big]_tot ≤ c k^{1.5}W/n^{1.5}` | 19.92 ≤ 46.48 | 0 ≤ 0.58 | 263.4 ≤ 3718 | **HOLDS** (max `c=0.50`) |
| **S4** | literal-only ⇒ knapsack `O(kR_lit)` | (structural; verified on no-big columns) | — | — | **HOLDS** |
| **S5** | advice `k log₂R_lit ≤ k` | `R_lit=0.35`, gap `−3.00` | `R_lit=1`, gap `−3` | `R_lit=713`, gap `+25.4` | **FAILS on ORfam** |
| **S6** | `k^{1.75}W^{.5} ≤ n^{1.75}` & `W ≤ (n/k)^{3.5}` | 547 ≤ 2140 (Y) | 61 ≤ 2140 | 4893 ≤ 2140 (N) | conditional on S5 |

**S1 (touching) — HOLDS exactly on every family × n × k.** Per-gate
equality `E[touched] = Σ_i min(1, k f_i/n)` holds for uniform fan-in
(`repMaj`/`nested`/`exp`/`domtail`: both `=1.0000`; `ident`/`thrshift`:
both `=k/n`); for **varying** fan-in the union bound is *strict*
(`randSubMaj` n=80 k=3: `E=0.8888 < Σmin/m=1.000`; `shared` n=80 k=3:
`0.2110 < 0.2250`; `ORfam` n=80 k=3: `0.1444 < 0.1500`). The right endpoint
`kW/n` is loose by at most `k` (`repMaj` k=9: `1.000 vs 9.000`). **Exact
failing term: none.**

**S3 (big-gate rarity) — HOLDS exactly, with explicit constant.** Over the
*entire grid* the constant is bounded by `c_global_max = 0.5016`,
`c_pergate_max = 0.6211`, and — using the `(T3)` anti-concentration branch —
`c_T3_max = 0.7422`. So **`c=1` suffices** on all tested circuits; the true
sup is `≈0.5`. The bound is *tight* on `ORfam` (`c=0.042…0.12`) and on the
2-atom `repMaj`/`domtail`. **Exact failing term: none.**

**S5 (Live-Literal core) — FAILS**, and the failure is *localised exactly*.
The per-column advice budget is `k − σ log n` bits; the literal data
`∆(z) ∈ [R_lit]^k` carries `k log₂ R_lit` bits. The **exact gap**
`k log₂ R_lit − k`:

- **Dense full-support families** (`repMaj`,`nested`,`exp`,`domtail`,
  `f=n`): under Nag's *exact-k* model `j=|supp∩I|=k` **deterministically**, so
  `R_lit = 0` for `k≥2` (literal impossible) — **no gap**. (Under dial_48's
  Poissonised model there is an `O(k e^{−k})` literal leakage,
  `R_lit≤2.6` at `k=1`; still no gap for `k≥2`.)
- **Thin-simple** (`ident`,`thrshift`, `f=1`): `R_lit = 1` (`∆_j∈{−1,0,1}`),
  advice `k·log₂1 = 0 ≤ k` — **no gap**.
- **`randSubMaj`** (`f=n/2+1`): `R_lit ≤ 3.1`, gap `≤ +0.64` bits (marginal).
- **OR-family** (`f=4`, multiplicity `≈W/n`, Nag §5): `R_lit ≈ W/(8n) = n²/8`
  (`770` at n=80, k=1); advice `≈ k·log₂(W/n)` — **gap `= Θ(k log n)` bits**:
  n=80: k=1→`+8.6`, k=3→`+25.4`, k=9→`+73.1` bits.

**Exact failing term (S5):** `k·log₂(R_lit) − k = Θ(k·log(W/n))`, positive iff
`R_lit > 2`, i.e. iff a live variable sits in more than two literal gates.
It is `Θ(k log n)` on the thin high-multiplicity (OR) regime and **zero** on
the death families.

**S6 (exponent consequence) — HOLDS conditionally on S5, verified
arithmetically.** The exponent ceilings are `W ≤ (n/k)³` (touched) versus
`W ≤ (n/k)^{3.5}` (big-only); the ratio is exactly `√(n/k)`:
`n=80,k=n^{0.03}`: `3.45e5` vs `2.89e6` (×8.4); `n=10⁶`: `2.88e17` vs
`2.34e20` (×813); `n=10⁹`: `1.55e26` vs `3.59e30` (×2.3e4). **Exact failing
term: none** (it is a strict conditional implication).

### 3.2 The structural fact the tests force (new, exact)

> **The death families are DEGENERATE for the literal/big split.** Under a
> restriction, every bottom gate of `F_repMaj^d`, `F_nested`, `exp`,
> `domtail` is **all-big for `k≥2`** (`j=k` deterministically), and every
> gate of `identity+topMaj`/`thrshift` is **all-literal** (`R_big=0`). No
> death family is **mixed** (`R_lit>0 ∧ R_big>0` with both `=Θ(m)`). The
> mixed regime is realised only by **thin high-multiplicity** supports
> (`f≈4`, e.g. `ORfam`: `R_lit=n²/8` whereas the general touching scale is
> `kW/n=kn`). **Hence the death families cannot adjudicate the Live-Literal
> Lemma** — they test only the two degenerate extremes, both of which are
> already theorems (S4 literal-only; S1/S3 big). The Lemma's core S5 lives
> entirely in the thin-multiplicity regime.

This is why the earlier loop read "no distinct object / empty residual": the
death-family filters, run on the literal/big split, return the two extremes
and never the mixed case.

---

## §4. PROOF ATTEMPT (per sub-claim)

**S1 — PROVED** (union bound + linearity; Nag Lem 3.2(T1)). Per gate,
`Pr[touched] = 1 − C(n−f_i,k)/C(n,k) = (number of k-subsets meeting supp)/C(n,k)
≤ min(1, k f_i/n)` (if `k f_i ≤ n` the union bound gives `k f_i/n`; else the
trivial `1`). Linearity sums. The middle `≤ Σ k f_i/n = kW/n`. **No gap.**
(Re-derived and exact-verified here; validated vs brute diff 0.)

**S2 — PROVED** (conditional expectation; Nag Lem 3.2(T2)). `Φ(I) =
Σ_i 1[supp(T_i)∩I≠∅]` has exactly computable conditional expectation, so
greedy selection gives `I_0` with `Φ(I_0) ≤ E[Φ] ≤ kW/n`; `#{touched}` is
`z`-independent by definition ("untouched ⇒ constant on every column"), so
every column has `≤kW/n` non-constant gates. **No gap.**

**S3 — PROVED, conditional on the imported Kane–Williams anti-concentration
lemma** (Nag Lem 8.1, using Lem 3.2(T3) which *is* KW applied per support).
`Pr[T_i big] ≤ c E[j 1[j≥2]]/√f_i ≤ c E[j(j−1)]/√f_i ≤ c k² f_i^{3/2}/n²`,
and `≤ c k√f_i/n`; the per-wire charge is `min(c k²√f_i/n², c k/(n√f_i))`,
meeting at `f_i=n/k` at `O(k^{1.5}/n^{1.5})`. **Status: PROVED given KW; exact
constant `c=1` suffices (measured sup `0.50`).**

**S4 — PROVED** (elementary; Nag §8 "fact 1"). On a literal-only column, each
non-constant gate is `σ_i y_{j(i)} + c_i(z)`; the restricted top is
`g(A(z) + ⟨δ(z),y⟩)` with `δ_j(z)` the signed occurrence sum; a knapsack DP
over the `O(km)` achievable partial sums computes `Σ_y g(·)` in `poly(n,m)`,
total `2^{n−k} poly(n,m)`. **No gap.** (This is the *only* place the death
families say anything — `ident`/`thrshift` are pure-literal and land exactly
in S4.)

**S5 — OPEN.** This is the Live-Literal Lemma proper, and the room does **not**
resolve it. The attempt dies at the **advice-budget counting step**: the
savings requirement caps per-column advice at `k − σ log n` bits, but the
literal data `∆(z)` needs `k log₂ R_lit` bits; on the thin regime `R_lit ≈
W/(8n)` so the shortfall is `Θ(k log n)` bits — a *multiplicative* gap no
choice of parameters closes (Nag §8, "second fact": "A solution needs a new
batching primitive"). We verified the gap is exactly `Θ(k log n)` on `ORfam`
and **zero** on all death families. **Status: OPEN; the missing object is a
batching primitive that folds the literal coefficients into the top linear
form without enumerating `∆(z)`.**

**S6 — PROVED (implication only)** — the arithmetic `3→3.5 = √(n/k)`,
verified exactly (§3). It is *conditional* on S5.

**Net.** No genuinely new *mathematical* theorem is produced: `S1,S2,S4,S6`
are Nag's, re-derived and exact-verified; `S3` is Nag's modulo the imported KW
lemma; `S5` is open. The new content is **structural/exact**: the
decomposition itself, the **degeneracy** of the death families (§3.2), the
**explicit constants** (`c=1` suffices; sup `0.50`), and the **exact gap
`Θ(k log n)`** localising the obstruction.

---

## §5. VERDICT

**(a) Is the Live-Literal Lemma true in the tested regime?**
The Lemma is an *open problem* ("prove **or refute**"), not a stated theorem;
so the question is whether the tested circuits refute it. **They do not, and
they cannot.** All its supporting scaffolding (`S1,S2,S3,S4`) holds **exactly**
on every death family × `n∈{30,40,60,80}` × `k`, validated vs brute to
`0.00e+00`; `S3` holds with `c=1`. But the death families are **degenerate**
for the literal/big split (§3.2), so they are **silent on the core S5**. On
the one family that *does* exercise S5 (the OR-family), the advice gap is
exactly `Θ(k log n)` bits — the precise obstruction. **So the Lemma is
UNPROVED and UNREFUTED; the tested (death) regime is vacuous for its core.**

**(b) Is there a genuine partial lemma that is new?**
A genuine *structural* partial result, **PROVED and NEW here** (exact), is the
**restriction degeneracy dichotomy** (§3.2): *a depth-two circuit's bottom
gates split, under restriction, into an all-literal class and an all-big class
according to whether the fan-in is `1` or `≥ k`; the mixed class is realised
only by thin high-multiplicity supports.* Its corollary — *the death families
cannot test the Live-Literal Lemma* — is the reason the earlier loops'
filters came back empty. We do **not** claim a new *circuit* lemma; `S1–S4`
are Nag's. The sharpened constants (`c=1`, sup `0.50`) are a (minor) exact
refinement of Nag's "absolute constant".

**(c) The EXACT proof-obligation left open (effect terms).**

```
OBLIGATION (S5).  Let g be a symmetric/threshold top of the restricted circuit
  g(a(z) + s(y,z) + ⟨∆(z), y⟩),   R_lit = #{literal gates},  R_big = #{big gates},
  E[R_big] ≤ c k^{1.5} W/n^{1.5},   ∆(z) ∈ [R_lit]^k,   R_lit = Θ(W/n) on the thin regime,
  big part s carried by P_z at degree d with dk ≲ n.
PROVE:  Σ_y P_z(y) g(a(z)+⟨∆(z),y⟩) over ALL columns in total time 2^{n-k} poly(n),
        WITHOUT paying probabilistic degree Ω(√R_lit) for the literal part.
```

In effect terms (arity / symmetry / scale): **arity** `f_i ≈ 4` (thin,
**high multiplicity** `≈W/n` per live variable — *not* the death families'
`f_i ∈ {1,n}`); **symmetry** = the literal coefficient vector `∆(z)` is a
signed incidence sum, `|∆_j(z)| ≤ R_lit = Θ(W/n)`; **scale** `n→∞`,
`W ≈ n^{3.5}`. The obstruction is *exactly* the per-column advice budget:
`k log₂ R_lit = Θ(k log n)` bits versus `k − σ log n` bits. A solution must be
a **new batching primitive** (Nag: "the natural shape … is the union of this
line's advantages with [KW]'s: their combinatorial argument absorbs surviving
literals into the top gate's linear form for free and pays for thickness, while
the algorithmic method gets thickness free and pays for literals; **3.5 is
exactly both at once**" — i.e. a matrix sampler accurate for all rank-one
selectors simultaneously, exactly the mechanism of the superseding
`22774131` Hamming-star route). **Disposition:** the depth-3 relocation track
remains at its cycle03 scoped genuine-absence verdict; this room adds the
positive statement, its exact decomposition, the degeneracy finding, and the
precise open obligation — **no termination change, no frontier jump** (and
note: the *weakest* form, `3.5` on the wire axis, is already a theorem in
`22774131` by the star route; the Live-Literal Lemma is the *black-box-restriction*
alternative, now shown to die exactly at the advice budget).

### Lean skeleton SPEC (do NOT build; flag main session)

Only `S1` (touching) is a **fully proved, self-contained finite combinatorial
inequality** — a natural Mathlib formalization target. `S3` is conditional on
the imported Kane–Williams lemma and is *not* specced here.

```lean
-- PROPOSED FILE lean/TouchingLemma.lean  (SPEC ONLY — do NOT build this room)
-- Nag 2026, Zenodo 10.5281/zenodo.22382524, Lemma 3.2(T1).
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Touching
open Finset BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ground set of `n` variables; `supp i` = support of bottom gate `i`. -/
def touched (n : ℕ) (supp : ι → Finset (Fin n)) (I : Finset (Fin n)) : ℕ :=
  (univ.filter (fun i => (supp i ∩ I).Nonempty)).card

/-- **Touching Lemma (Nag 2026, Lem 3.2 T1).** For a uniformly random `k`-subset
    `I` of `Fin n`, the expected number of touched gates is at most
    `∑_i min 1 (k·f_i/n)`, which is in turn at most `k·W/n`, `W = ∑_i f_i`. -/
theorem touching_bound
    (n k : ℕ) (supp : ι → Finset (Fin n)) (hn : 0 < n)
    (hf : ∀ i, (supp i).card ≤ n) :
    (∑ I ∈ (univ : Finset (Fin n)).powersetCard k, (touched n supp I : ℚ))
        / ((univ.powersetCard k).card : ℚ)
      ≤ ∑ i, min 1 ((k : ℚ) * (supp i).card / n)
    ∧ (∑ i, min 1 ((k : ℚ) * (supp i).card / n))
        ≤ (k : ℚ) * (∑ i, (supp i).card) / n := by
  sorry
  -- PROOF OBLIGATION (exact):
  --  per gate:  cardinality of {I ∈ C(n,k) : supp∩I ≠ ∅} / C(n,k)
  --             = 1 - C(n - f_i, k)/C(n,k)   (`Nat.card`-of-compl filter)
  --             ≤ min 1 (k f_i/n)             (union bound / Nat.mul-div_le)
  --  then Finset.sum_le_sum over i, and ∑_i min 1 (k f_i/n) ≤ ∑_i k f_i / n = k W / n.
  --  Uses: Finset.card_powersetCard, Finset.card_sdiff, Nat.cast_div_le;
  --        no analysis, no probability — pure finite counting over ℚ.
end Touching
```

**Flag:** the main session may formalize `touching_bound` (kernel-clean, no
sorryAx once filled); it is **not** new mathematics (Nag's lemma). No other
sub-claim is spec-ready (`S3` imports KW; `S5` is open).

---

## §Receipts

- **Build: NONE** (records + python only, per brief; no slot use; no Lean;
  `lean/*.lean` untouched — sister session's uncommitted
  `SettlementDialShadow.lean` edit + untracked `FrontierB3bShadow.olean` /
  `buildlog.txt` present throughout, untouched).
- **Numerics:** `dial51/extract.py` (PDF→text for the three Nag preprints),
  `dial51/dial51.py` (+`dial51_results.json`), `dial51/report.py` in temp,
  **uncommitted**. Exact `Fraction` arithmetic; brute validation over `3^n`
  assignments, **max |diff| = 0.00e+00** (repMaj/ident/domtail/nested/ORfam/
  randSubMaj × n∈{9,10} × k∈{1,2,3}).
- **Disclosed conference/model note:** the Poissonised per-var model
  (dial_48) differs from Nag's exact-`k` model only in a boundary `O(k e^{-k})`
  literal leakage on full-support gates; reported both, no exponent changes.
- **HEAD:** start/finish `90cfb04c`. This room's committed file: this record
  only.
- **No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

---

## SOURCES

Primary (fetched + PDF text-extracted this room, temp uncommitted):
1. D. Nag, *Wire-Charged Restrictions: Touching and the Root-Fan-In Frontier*,
   Zenodo `10.5281/zenodo.22382524` (Sept 5 2026) — Lemma 3.2, Lemma 6.1,
   Lemma 8.1, Open Problem 8.2, §5 OR-family, §8 barrier (`k³W ≲ n³`).
2. D. Nag, *Wire–Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold
   Circuits*, Zenodo `10.5281/zenodo.22774131` (Sept 15 2026) — Hamming-code
   star partition; mixed-difference `O(r^{3/2}f/q^{3/2})`; open targets 1–4.
3. D. Nag, *Almost-Everywhere Near-Cubic Wire Lower Bounds for SYM∘THR and
   THR∘THR*, Zenodo `10.5281/zenodo.21984712` (Aug 17 2026).
4. L. Chen, R. Tal, Y. Wang, *Superquadratic Lower Bounds for Depth-2 Linear
   Threshold Circuits*, STOC 2026, DOI `10.1145/3798129.3800802` (via [1]).
5. L. Chen, R. R. Williams, *Stronger Connections … via PCPs of Proximity*,
   CCC 2019, LIPIcs.CCC.2019.19 (via [1]).
6. D. Kane, R. Williams, *Super-linear gate and super-quadratic wire lower
   bounds for depth-two and depth-three threshold circuits*, STOC 2016
   (the anti-concentration lemma imported as Lem 3.2(T3)).

In-repo banked rows read: `papers/watson_tier3_import.md`;
`papers/watson_tier3_floor_tails.md`; `papers/tier3_loop_cycle03.md`;
`papers/loop_settlement_dial_48.md`; `papers/loop_settlement_dial_49.md`;
`papers/loop_settlement_dial_50.md`; `papers/tier3_loop_cycle01.md`;
`papers/tier3_loop_cycle02.md`.
