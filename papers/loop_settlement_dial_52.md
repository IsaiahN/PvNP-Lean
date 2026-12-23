# Loop settlement_dial_52: INSTRUMENTED equidistant-candidate / ground-selection / δ-descent loop on the depth-3 THR∘THR∘THR estimator space — **the family-adaptive HYBRID does NOT lower the floor below the best single object with any COMPUTABLE proxy** (support-spread ties Edgeworth; |λ4| is far worse); only the NON-computable oracle lowers it, and **its floor is Θ(1)** → **PLATEAU, stop-condition (b)**

Scope: **carried-blocker side-investigation** into the depth-3 TC0
(THR∘THR∘THR) object. **TIER B governs settlement**; NOT frontier-link
work; carries NO kernel evidence. Python-first per user rule (exact
filters kill candidates in seconds; Lean only for survivors).
Records + python only; scripts in temp (`…\Temp\opencode\dial52\`,
uncommitted). **No Lean build.** `lean/*.lean` NOT touched (sister
settlement-dial session owns `lean/SettlementDialShadow.lean`; its
uncommitted edit + untracked `FrontierB3bShadow.olean`/`buildlog.txt`
present throughout, untouched). No P=NP/P!=NP claim, no TC0 claim.
HEAD check: start **`90cfb04c`** (`papers pathmap_verdict_strict`);
**HEAD moved mid-room** — the sister session landed **dial_51
`fd84ae8e`** (Live-Literal Lemma attempt) and **cycle04 `172e2e98`**
(instrument correction) while this room ran. **Finish HEAD `172e2e98`**
(this record committed on top). **dial_51 DID land** (fd84ae8e); this
room read dial_48/49/50 in full and dial_51/cycle04 at finish-check (see
§7 caveat). Read first (all present):
`papers/loop_settlement_dial_48.md`, `_49.md`, `_50.md`,
`papers/tier3_loop_cycle01..04.md`, `papers/watson_tier3_import.md`,
`papers/watson_tier3_floor_tails.md`,
`papers/watson_tier3_degree_relocated.md`.

DECIDES: run the user's **instrumented equidistant-candidate /
ground-selection / δ-descent loop** on the depth-3 estimator space: (1)
state the candidate space θ exactly and its equidistant grid; (2)
evaluate the exact loss `L(θ)=max_family|estimate−truth|` on the death
families at n=30,40,60,80 (reusing dial_48/49/50 exact machinery,
validated diff 0 vs brute); (3) run ≥5 refinement rounds with the
**Doppler signals per round** (N_before/after, net shift, zoom depth,
error_named, ETA); (4) build the **KEY UNTRIED AXIS** — the
**family-adaptive HYBRID** (choose LP vs Cramér/Edgeworth per family via
a **computable proxy**: support-spread from the exact moments, and
estimated |λ4|) — and test whether it lowers the floor **below every
single-method floor**; (5) verdict (a) survivor or (b) plateau.
HOURS: one python campaign (grid + 5 refinement rounds + hybrid test);
no kernel build.
PRIOR: dial_48 (exact ground to n=80; 0/33 core PASS), dial_49 (density
leg: LP needs K=Θ(n) on spread families; Edgeworth divergent on
O(1)-cumulant families; `corr(|λ4|,LPwidth)=−0.73`; restriction NULL),
dial_50 (tail leg: Cramér/LD ≡ truncated mgf ≡ CLT; Θ(1) shape floor
`φ(z)Σ_{k≥3}λ_kHe_{k−1}(z)/k!`; LO vacuous; adaptive tail hybrid
collapses — no second tail route), `watson_tier3_import`/cycle03
(counting object = (moment object)∘(the wall); import = non-natural
non-moment decorrelation τ), WATSON-2 (tail = c.g.f. = moment object).

## 1. CANDIDATE SPACE θ AND THE EQUIDISTANT GRID

θ = (δ, r, method, rtype):

- **δ — restriction exponent** in (0,1): `K = round(n^δ)` input vars
  fixed (cobble stage (2) "leave n−n^δ live"). Round-1 grid
  **δ ∈ {0.1,0.2,…,0.9}** (step 0.1, 9 values); refined by **halving**
  the step around the best δ each round (0.05, 0.025, 0.0125, 0.005).
- **r — moment/degree order**: round-1 grid **r ∈ {2,3,4,5,6,8,10,12}**
  (8 values); refined to `r0 ± {0,1,2}` (capped at KMAX=12).
- **method ∈ {LP, Edgeworth, Cramér, LO, HYBRID, HYBRID_L4, ORACLE}**
  (7 values). LP = sharp Chebyshev–Markov/Hausdorff moment LP (dial_49);
  Edgeworth = cumulant expansion (dial_49); Cramér = regularised
  truncated-mgf saddle point (dial_50); LO = Littlewood-Offord interval
  (dial_50); HYBRID = per-family LP-vs-Edgeworth via the **computable
  support-spread proxy** (#atoms with prob>1e-12 from the exact
  moments); HYBRID_L4 = per-family LP-vs-Edgeworth via the **computable
  |λ4| proxy** (|λ4|>0.5 → LP); ORACLE = per-family `min` over
  {LP,Edgeworth,Cramér} (NON-computable reference ceiling).
- **rtype ∈ {random, biased, structured}** (3 values): **random** =
  dial_48 symmetric model, exactly measure-preserving (dist unchanged);
  **biased** = fix the K LOW-index vars to 0 (zero-fix, dial_49 Model B);
  **structured** = fix the K HIGH-index vars to 1 (designed).

**Round-1 grid = 9 δ × 8 r × 7 method × 3 rtype = 1512 points**, each
evaluated on 10 families × 4 n = 40 instances → **60 480 θ-family-n
instances** (+ 504 refinement points over rounds 2–6).

**Loss** `L(θ) = max_{family,n, non-trivial} loss`, where
`loss = half-width` of the sharp interval for LP/LO (the **fundamental
resolution** = lower bound on ANY K-moment reconstruction, dial_49 §3;
midpoint-err also recorded) and `loss = |estimate − truth|` for
Edgeworth/Cramér/HYBRID/ORACLE. **Trivial-collapse guard**: an instance
with acceptance `truth ∉ [0.05, 0.95]` is not circuit-relevant
(acceptance must be Θ(1), dial_49/50) and is **excluded from L**
(counted separately). Runtime gap reported = dial_48 `log2cost(MOMLP,
α=0.5)` − shape bound `n − n^δ`.

## 2. GROUND + VALIDATION

Ground = exact `P[S≥top]` from the exact distribution of
`S=Σ_i g_i` (dial_48 `GROUND` re-derived; dial_50 `dist_exact`).
Reused: dial_48 (`GROUND`, `SprimeF`, `fam_dims`, `shared_params`,
`log2cost`, `nested_ts`, `exp_ts`), dial_49 (`chebyshev_bounds_generic`,
`edgeworth_tail_generic`, `brute_dist`), dial_50 (`dist_exact`,
`cramer_tail_trunc`, `lo_interval`).

- **Unrestricted dist vs brute** (n≤13, structured families):
  **max diff 0.00e+00**.
- **Restricted dist vs direct enumeration of the restriction** (n=10,12;
  biased/structured; K∈{2,3}; ident/repMaj/domtail/nested/exp):
  **max diff 0.00e+00** (K=round(n^δ) cells).
- Ground values identical to dial_48/49/50 at n=30..80 (repMaj 0.455536,
  ident 0.455536, thrshift 0.288215, nested 0.501266, exp 0.506173,
  expOff 0.407407, domtail 0.250000, randSubEns0 0.493981, randSubEns2
  0.469928, shared 0.687499).

## 3. THE LOOP — per-round Doppler (5 refinement rounds)

| round | N_before | N_after | Lmin | net shift | zoom depth | error_named | best θ |
|---|---|---|---|---|---|---|---|
| 1 | 1512 | 5 | **0.010301** | — | 0 | shared\|80 | δ0.2 r8 ORACLE structured |
| 2 | 525 | 5 | **0.010288** | **−1.234e−05** | 1 | shared\|80 | δ0.15 r9 ORACLE structured |
| 3 | 525 | 5 | 0.010288 | **+0.000e+00** | 2 | shared\|80 | δ0.125 r9 ORACLE structured |
| 4 | 525 | 5 | 0.010288 | +0.000e+00 | 3 | shared\|80 | δ0.125 r9 ORACLE structured |
| 5 | 525 | 5 | 0.010288 | +0.000e+00 | 4 | shared\|80 | δ0.125 r9 ORACLE structured |
| 6 | 525 | 5 | 0.010288 | +0.000e+00 | 5 | shared\|80 | δ0.125 r9 ORACLE structured |

**Rate → 0 with terms left ⇒ PLATEAU (zoom problem).** The δ-descent
closes after one step (−1.2e−05), then **five consecutive zero net
shifts** while 525 candidates/round remain; the δ-zoom (0.05→0.005) and
the r-zoom (r0±2) find nothing. ETA undefined (rate is 0, not →0 with
terms shrinking). `error_named` is constant = the mixture family
**shared at n=80** — the object the floor is on.

## 4. PER-METHOD FLOORS + the θ × families × n loss tables

**Per-method floors** (min over ALL grid points, all rtype; circuit-
relevant = rtype=random only in brackets):

| method | floor L | θ | worst family |
|---|---|---|---|
| LP | 0.135551 | δ0.7 r8 structured | randSubEns2\|80  [random-only: **0.25199** @ ident\|80] |
| Edgeworth | **0.022158** | δ0.1 r4 random | shared\|80 |
| Cramér | 0.025321 | δ0.7 r2 structured | randSubEns2\|30  [random-only: 0.04499 @ domtail\|30] |
| LO | 0.500000 | δ0.1 r2 random | repMaj\|30 |
| **HYBRID** (support proxy) | **0.022158** | δ0.1 r4 random | shared\|80 |
| HYBRID_L4 (|λ4| proxy) | 0.131687 | δ0.1 r9 structured | randSubEns0\|80 |
| **ORACLE** (non-computable) | **0.010288** | δ0.15 r9 structured | shared\|80  [random-only: **0.010840** @ expOff\|80] |

**Per-family × n loss at the computable-HYBRID best θ (δ0.1, r4,
random)** — LP / Edgeworth / Cramér / HYBRID / ORACLE:

| family | n30 | n40 | n60 | n80 |
|---|---|---|---|---|
| repMaj | .0000/.0009/.0009/.0000/.0000 | .0000/.0006/.0024/.0000/.0000 | .0000/.0017/.0036/.0000/.0000 | .0000/.0021/.0039/.0000/.0000 |
| ident | .2723/.0004/.0002/.0004/.0002 | .2795/.0003/.0001/.0003/.0001 | .2916/.0001/.0001/.0001/.0001 | .2979/.0001/.0000/.0001/.0000 |
| thrshift | .2149/.0013/.0001/.0013/.0001 | .2477/.0009/.0002/.0009/.0002 | .2798/.0006/.0002/.0006/.0002 | .2917/.0004/.0001/.0004/.0001 |
| nested | .0506/.0075/.0109/.0075/.0075 | .0513/.0056/.0082/.0056/.0056 | .0520/.0038/.0055/.0038/.0038 | .0523/.0028/.0041/.0028/.0028 |
| exp | .2079/.0028/.0062/.0028/.0028 | .2112/.0021/.0047/.0021/.0021 | .2149/.0014/.0031/.0014/.0014 | .2168/.0011/.0024/.0011/.0011 |
| expOff | .2182/.0137/.0294/.0137/.0137 | .2228/.0145/.0309/.0145/.0145 | .2284/.0152/.0325/.0152/.0152 | **.2312/.0156/.0332/.0156/.0156** |
| domtail | .0000/.0119/.0450/.0000/.0000 | .0000/.0096/.0417/.0000/.0000 | .0000/.0074/.0384/.0000/.0000 | .0000/.0063/.0367/.0000/.0000 |
| randSubEns0 | .1932/.0043/.0026/.0043/.0026 | .2058/.0022/.0047/.0022/.0022 | .2114/.0014/.0031/.0014/.0014 | .2140/.0011/.0024/.0011/.0011 |
| randSubEns2 | .2013/.0149/.0253/.0149/.0149 | .2113/.0107/.0229/.0107/.0107 | .2141/.0072/.0155/.0072/.0072 | .2156/.0054/.0117/.0054/.0054 |
| shared | .1483/.0142/.0083/.0142/.0083 | .1642/.0186/.0046/.0186/.0046 | .1815/.0205/.0165/.0205/.0165 | **.1884/.0222/.0186/.0222/.0186** |

Worst = **shared**: Edgeworth (=HYBRID) loss **0.0142→0.0186→0.0205→
0.0222** over n=30→80 — **Θ(1), increasing** (not decaying). ORACLE
improves it via Cramér (0.0083/0.0046/0.0165/0.0186).

**Per-family × n at the ORACLE best θ (δ0.15, r9, structured)** — note
**12/40 instances are trivial collapses** (nested, exp, expOff at every
n: structured fixing of the top-K high-weight vars drives their
acceptance to ≈1/≈0), excluded from L; non-trivial worst = shared
(ORACLE 0.010288, = Edgeworth at r9). The **circuit-relevant** (random)
ORACLE floor is **0.010840 @ expOff|80**.

## 5. THE CRUX — FAMILY-ADAPTIVE HYBRID vs SINGLE OBJECTS

**Question (user): does the family-selective HYBRID lower the floor below
every single-method floor?** Answer, exactly:

- **Computable support-spread proxy → NO.** HYBRID floor = **0.022158**,
  **exactly equal** to the best single-method floor (Edgeworth 0.022158).
  Reason: the worst family **shared** has support 26 (>2), so the support
  rule routes it to Edgeworth — the SAME method that already defines the
  single-object floor. The support rule only re-routes the 2-atom
  families (repMaj, domtail) to LP, and those were already at ~0 under
  Edgeworth's floor; it gains **nothing** on the argmax family. Hence
  `hybrid_lowers_every_single = False`, `hybrid_lowers_best_single =
  False` — the computable hybrid **does not beat the single object**.
- **Computable |λ4| proxy → NO (worse).** HYBRID_L4 floor = **0.131687**,
  far ABOVE Edgeworth's 0.022158: |λ4|>0.5 sends nested/exp/expOff/
  randSub/shared (all |λ4|≈0.86–1.88) to **LP**, whose half-widths are
  0.05–0.23 → the proxy misassigns.
- **Non-computable ORACLE → YES, but Θ(1).** ORACLE floor = **0.010840**
  (random) / 0.010288 (structured), strictly below every single-method
  floor (LP 0.252, Edgeworth 0.0222, Cramér 0.045, LO 0.5). So the
  **family-selective advantage is real** (per-family `min` picks LP for
  2-atom, Cramér for the mixture shared, Edgeworth elsewhere) — but it
  is **not realisable by either tested computable proxy**, and its own
  floor is still **Θ(1)**.

**Floor is n-independent (plateau, not decay).** expOff Edgeworth at
r=8: **0.0102, 0.0105, 0.0107, 0.0108** over n=30→80 (Θ(1), slightly
increasing); shared Edgeworth at r=4: 0.0142→0.0222 (Θ(1)); the
computable-HYBRID floor log-log n-slope = **+0.38** (growing, not →0).
Raising r does **not** lower the max-family floor: the Edgeworth series
**diverges** for r≥10 on the non-Gaussian families (domtail r10 0.0828 →
r12 0.2673; expOff r10 0.2409 → r12 0.6987; nested r12 0.1454), so the
oracle min sits at r=8–9 and the residual there is Θ(1). The **axis that
stops improving** is the (method-selection × order-r × family) axis; the
family that stops improving is **shared** (and expOff off-median), and
the **proxy axis** (support / |λ4|) cannot realise the oracle partition.

## 6. VERDICT — (b) PLATEAU

**(b) PLATEAU.** `L(θ)` has a **positive floor** on the family-selection/
order axis after ≥3 refinements (net shift 0 for rounds 3–6).

- **Exact floor value X:** the **best computable object's floor =
  0.022158** (= Edgeworth = computable-HYBRID, family **shared** at
  n=80); the **non-computable ORACLE floor = 0.010840** (family
  **expOff** at n=80, circuit-relevant / rtype=random). Both are Θ(1)
  and n-independent (indeed mildly increasing).
- **Axis Y that stops improving:** the **family-adaptive selection axis**
  — (i) the computable proxies cannot realise the oracle partition
  (support ties Edgeworth; |λ4| is 6× worse), and (ii) raising the order
  r does not lower the max-family floor (Edgeworth diverges r≥10; the
  residual at the oracle r=8–9 is the non-decaying shape term).
- **Import statement (what τ would have to be — arity/symmetry/scale):**
  a **computable family-selective + non-moment tail** functional τ with
  - **arity** m = n **correlated** middle gates (all death families);
  - **symmetry** = symmetric (count-vector) top gate;
  - **scale** n → ∞;
  and τ must be **(1) a computable per-family SELECTOR** that realises
  the oracle partition (LP on the 2-atom laws; Cramér/Edgeworth on the
  mixture/off-median laws — in particular routing the mixture `shared`
  to the low-order route), closing the **0.0222 → 0.0108** proxy gap;
  and **(2) NON-MOMENT**, driving the per-family shape residual
  `φ(z)Σ_{k≥3}λ_kHe_{k−1}(z)/k!` (λ_k=O(1)) below o(1) at sub-exponential
  cost — since even the ORACLE floor 0.0108 is Θ(1), a perfect selector
  alone does not reach o(1).
  This is a **scoped genuine-absence/import verdict** (stop-condition
  (b)), **NOT an absence proof** (Tether Fig 8 :39: "a search that finds
  nothing is never a proof of absence"); the depth-3 relocation track
  remains TERMINATED/PAUSED (cycle03 `02a50458`). **No Lean skeleton**
  (no survivor; nothing to flag to the main session).

## 7. RECONCILIATION

- **dial_49 (density leg).** The LP floor 0.252 (ident|80) reproduces
  dial_49's fundamental `[0.2366,0.7406]` half-width exactly; the
  Edgeworth divergence on O(1)-cumulant families reproduces dial_49
  §3(b). The **new** result is the **hybrid axis**: dial_49 left the
  LP/Edgeworth union as a *possible* escape ("density hybrid covers
  10/10"); dial_52 shows that union is only realisable by a
  **non-computable** oracle, and even then floors at Θ(1).
- **dial_50 (tail leg).** The Θ(1) shape floor and the "adaptive hybrid
  collapses (no second route)" finding are confirmed on the density side
  with the same Θ(1) floor (expOff 0.0108). dial_50's proxy `λ4` is the
  SAME proxy dial_52 tests as HYBRID_L4 — here it is shown **actively
  harmful** (0.1317 ≫ 0.0222).
- **cycle03 / WATSON-3.** The missing object τ (non-natural non-moment
  decorrelation) is consistent: dial_52 adds the **selector** half to
  the import (a computable proxy realising the oracle partition) and
  measures the proxy gap (0.0222 vs 0.0108) exactly.
- **WATSON-2.** Tail = c.g.f. = moment object; the four methods are all
  moment functionals at order r → the floor is the same object's.
- **dial_51 / cycle04 (instrument correction) — SCOPING CAVEAT.** dial_51
  (`fd84ae8e`) proves the dial_48/49 death families are **degenerate for
  the literal/big split instrument** (every family all-big or all-literal,
  none mixed), so cycle03's absence verdict was measured on a degenerate
  instrument. This is a caveat about the **literal/big split** instrument
  (Nag OP 8.2, exponent 3→3.5), **NOT** about the **moment/tail estimator**
  instrument dial_52 tests: the death families are exactly the instrument
  that **exercises** the moment object (dial_49/50 confirmed LP/Edgeworth/
  Cramér floors on them; they are non-degenerate there — the floor is on
  their shape, not on a vacuous regime). So dial_52's plateau is **scoped
  to the moment/tail estimator axis**; it makes no claim about the
  literal/big-split core, which cycle05 (`dial_53` + `WATSON-4`, thin
  high-multiplicity f~4 OR-family) is now building. dial_52 and dial_53
  test different instruments; neither subsumes the other.

## DOPPLER (breadth metrics)

Candidates generated: **1512 round-1 grid points** (9 δ × 8 r × 7 method
× 3 rtype) + **5×525 = 2625 refinement points** = **4137 θ points** ×
10 families × 4 n = 165 480 θ-family-n instances (+ 504 restricted-dist
cells + 20 restricted-enum validation cells). Filter pass rate: **0
survivors** (no θ reaches o(1); best computable object floor 0.0222,
oracle 0.0108, both Θ(1)). Classes covered: 5 single methods + 2
computable-proxy hybrids + 1 oracle; 3 restriction types × δ-descent; 10
death families (2-atom, CLT-like, spread-uniform, nested-step,
mixture(shared), ensemble(randSub)). N_before 2 (density leg + tail leg
of the same cycle); N_after 2 (the hybrid axis is now closed too: no
computable proxy beats the single object; the union is non-computable and
Θ(1) — contents replaced, count net 0 by design); zoom +1 (single-object
level → family-selection level); error_named yes (floor = shared|80
0.0222 / expOff|80 0.0108, exact; axis = selection × order); ETA
undefined (net shift 0 for rounds 3–6).

## STOP

Ran the instrumented equidistant-candidate / ground-selection / δ-descent
loop on the depth-3 estimator space. Ground exact (vs brute diff 0; vs
dial_48 diff 1e-16). **The family-adaptive HYBRID does NOT lower the
floor below the best single object with any computable proxy:** the
support-spread proxy ties Edgeworth exactly (floor 0.022158, argmax
family shared routed to Edgeworth); the |λ4| proxy is far worse (0.131687);
only the non-computable ORACLE lowers it (0.010840) — and its floor is
still **Θ(1)** and n-independent (expOff Edgeworth 0.0102→0.0108 over
n=30→80; log-log n-slope +0.38; Edgeworth diverges r≥10). δ-descent
closes after one step (−1.2e−05) then five zero net shifts ⇒ **PLATEAU,
stop-condition (b)**, scoped genuine-absence/import, NOT an absence proof
(Fig 8 :39). Import: a computable family-selective + non-moment τ
(arity m=n correlated; symmetric count-vector top; n→∞) closing the
0.0222→0.0108 proxy gap AND beating the Θ(1) shape residual. **No Lean
skeleton** (no survivor). No P=NP/P!=NP claim. Tier B governs settlement.

## §Receipts

- Build: **NONE** (records+python only, per brief; no slot; no Lean;
  `lean/SettlementDialShadow.lean` untouched — sister session's
  uncommitted edit + untracked `FrontierB3bShadow.olean`/`buildlog.txt`
  present throughout).
- Numerics: `dial52/dial52.py` (+`results.json`), `dial52/extract.py`,
  `dial52/run2.log` in temp, **uncommitted**. Reuses dial_48/49/50.
- Disclosed attempts/bug-fixes: (1) first loss used LP **midpoint** error
  → artificially small (ident|80 mid-err 0.033 while the sharp half-width
  is 0.252); **fixed** to the fundamental half-width (dial_49 §3) for
  LP/LO (midpoint-err kept alongside); (2) first run's biased-restriction
  LP floor (0.0059) was a **trivial collapse** (acceptance → 0); **fixed**
  by the non-trivial guard `truth ∈ [0.05,0.95]`; (3) pooled-floor
  KeyError (methods missing from per-round top-10) → fixed by tracking
  the running best point **per method over all grid points**; (4) first
  `dist_threshold_fix` had garbled index lines → rewritten; validation
  diff 0 confirms.
- HEAD: start **`90cfb04c`** (`papers pathmap_verdict_strict`); **mid-room**
  sister session landed **dial_51 `fd84ae8e`** + **cycle04 `172e2e98`**
  (finish HEAD `172e2e98`, this record committed on top). dial_51 DID
  land (contrary to the start-of-room expectation). This room's committed
  file: this record only (scripts uncommitted in temp).
