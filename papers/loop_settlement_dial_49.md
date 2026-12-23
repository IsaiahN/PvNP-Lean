# Loop settlement_dial_49: depth-3 THR∘THR∘THR moment-hierarchy residualization — **NO n-independent order K survives**; two opposite exact failure modes (LP needs K~n on spread families, Edgeworth diverges on fixed-shape families)

Scope: **carried-blocker side-investigation** into the depth-3 TC0
(THR∘THR∘THR) object named in `watson_tier3_parallels` (the
"density-evolution-style residualization with a moment hierarchy of
order growing in depth d"). **TIER B governs settlement**; this is
NOT frontier-link work and carries NO kernel evidence. Python-first
per user rule (exact filters kill candidates in seconds; Lean only
for survivors). Records + python only; scripts in temp
(`…\Temp\opencode\dial49\`, uncommitted). **No Lean build.**
`lean/SettlementDialShadow.lean` NOT touched (sister settlement-dial
session owns it; its uncommitted edits + untracked olean present
throughout, untouched). No P=NP/P!=NP claim, no TC0 claim.
HEAD check at start: **`6e2a686a`** (`papers watson_tier3_parallels`,
the dial_49 predecessor).

DECIDES: build the accepted Tier-3 candidate **exactly** and
ground-test whether the moment hierarchy converges: (1) exact ground
P[S≥θ] for the dial_47/48 death families at n=30,40,60,80 (structural
formulas; validated vs brute n≤16 diff 0); (2) exact moments
E[S^k], cumulants κ_k for k=1..8 (exact rational, via dial_48's
validated gate-product sums); (3) reconstruct P[S≥θ] two ways —
**(a)** sharp Chebyshev–Markov/Hausdorff LP bounds on the tail from
the first K moments, and **(b)** Edgeworth expansion in cumulants
truncated at K — and measure |reconstruction − ground| vs K=1..8;
(4) verdict on whether some K=K(δ) **independent of n** gives
error→0 for **all** families, with exact failing terms + Gaussianity
proxy; (5) coupling: does a restriction (live n−n^δ, dial_48) move
families into/out of the truncation-success region.
HOURS: two python campaigns (ground+moments+reconstruction;
restriction coupling); no kernel build.
PRIOR: dial_47 (13-candidate breadth filter, C04 MOMLP sole pass),
dial_48 (33-point pipeline sweep, 0/33 core PASS; depth-3
scalar-collapse ≤2.4e-06 at n=80 = restriction-stage FAIL; exact
ground to n=80), dial_14 (moment-LP δ_r=Θ(1/r), depth-2 only;
Gaussian Θ(1)), dial_08/dial_13 (δ_r values, prescreen classes),
cobble map `f9a94baf`; `watson_tier3_parallels` (five non-math fields
→ distributional residualization; HONEST LIMIT "top-gate high degree
~n moment order").

## 0. OBJECT + the one exact identity that carries everything

Depth-3 object: middle gates g_i(x)=1[w_i·x≥b_i]∈{0,1}, i=1..m,
sharing x∈{0,1}^n; top gate T(x)=1[Σ_i α_i g_i(x) ≥ θ]. For every
death family α_i=1, θ=top ⇒ **S(x)=Σ_i g_i ∈{0..m}** and ground
acceptance **= P[S≥top]** = dial_48 GROUND.

Reconstruction needs moments of S. **Exact identity (all rational):**
with (S)_j=S(S−1)…(S−j+1) the falling factorial,
`E[(S)_j] = j!·S′_j`, where `S′_j = Σ_{|U|=j} E[∏_{i∈U} g_i]` is
exactly dial_48's `SprimeF` (validated there vs brute, diff 0), hence

  **μ_k = E[S^k] = Σ_{j=0}^{k} S2(k,j)·j!·S′_j**, S2 = Stirling-2nd-kind,

and cumulants κ_n by the standard recursion
κ_n = μ_n − Σ_{m=1}^{n−1} C(n−1,m−1) κ_m μ_{n−m}. So the whole moment
hierarchy reduces to dial_48's validated closed forms — no new
sampling, no 2^n at large n.

## 1. GROUND + VALIDATION

Ground (exact, no 2^n, reusing dial_48 `GROUND`; identical to dial_48 §1):

| family | n=30 | n=40 | n=60 | n=80 |
|---|---|---|---|---|
| repMaj (=iterated Maj) | 0.427768 | 0.437315 | 0.448711 | 0.455536 |
| ident (identity gates + Maj) | 0.427768 | 0.437315 | 0.448711 | 0.455536 |
| thrshift | 0.180797 | 0.214795 | 0.259479 | 0.288215 |
| nested | 0.503448 | 0.502564 | 0.501695 | 0.501266 |
| exp | 0.516129 | 0.512195 | 0.508197 | 0.506173 |
| expOff | 0.419355 | 0.414634 | 0.409836 | 0.407407 |
| domtail | 0.250000 | 0.250000 | 0.250000 | 0.250000 |
| randSubEns0 | 0.355657 | 0.488403 | 0.492075 | 0.493981 |
| randSubEns2 | 0.300911 | 0.442116 | 0.460417 | 0.469928 |
| shared | 0.686879 | 0.644556 | 0.687493 | 0.687499 |

Validation vs brute enumeration (n≤16): moments μ_k (k≤8) max diff
**0.00e+00** for repMaj/ident/thrshift/nested/exp/expOff/domtail;
randSubEns ensemble moments vs **200-seed brute average** rel diff
**6.96e-04** (matches dial_48 §1 seed-fluctuation finding — a
single-seed brute is a different object than the ensemble). Ground
structured-vs-brute max diff **0.00e+00**. LP self-check: `domtail`
n=15 K=2 LP solution is the true 2-point {0:0.6976, 15:0.3024},
width 1e-16, ground 0.302368 — LP verified exact on a known case.

## 2. RECONSTRUCTION ERROR vs K (n=80) — the central table

λ3=κ3/σ^3, λ4=κ4/σ^4 (excess kurtosis, standardized). `chebW`=width
of the **sharp** Chebyshev–Markov LP bound on P[S≥θ] (hi−lo); any
K-moment reconstruction has error ≥ chebW/2 (fundamental). `edgeE`=
|Edgeworth−ground|.

| family | ground80 | λ3 | λ4 | chebW K=2 | K=4 | K=8 | edgeE K=2 | K=4 | K=8 |
|---|---|---|---|---|---|---|---|---|---|
| repMaj | 0.45554 | +0.179 | −1.968 | 1.1e-16 | ~0 | ~0 | 3.9e-3 | 2.1e-3 | 1.3e-3 |
| ident | 0.45554 | 0 | −0.025 | 9.5e-1 | 6.0e-1 | 5.0e-1 | 4.6e-5 | 9.2e-5 | 9.1e-5 |
| thrshift | 0.28822 | 0 | −0.025 | 6.9e-1 | 5.8e-1 | 4.5e-1 | 1.4e-4 | 3.9e-4 | 3.9e-4 |
| nested | 0.50127 | 0 | −1.880 | 1.3e-1 | 1.1e-1 | 5.9e-2 | 4.1e-3 | 2.8e-3 | 3.7e-4 |
| exp | 0.50617 | 0 | −1.200 | 6.5e-1 | 4.3e-1 | 2.7e-1 | 2.4e-3 | 1.1e-3 | 9.4e-4 |
| expOff | 0.40741 | 0 | −1.200 | 6.7e-1 | 4.6e-1 | 2.9e-1 | 3.3e-2 | 1.6e-2 | 1.1e-2 |
| domtail | 0.25000 | +1.155 | −0.667 | ~0 | ~0 | ~0 | 3.7e-2 | 6.3e-3 | 2.4e-2 |
| randSubEns0 | 0.49398 | 0 | −1.219 | 6.4e-1 | 4.3e-1 | 2.7e-1 | 2.4e-3 | 1.1e-3 | 9.7e-4 |
| randSubEns2 | 0.46993 | 0 | −1.219 | 6.4e-1 | 4.3e-1 | 2.7e-1 | 1.2e-2 | 5.4e-3 | 4.7e-3 |
| shared | 0.68750 | −0.533 | −0.857 | 5.5e-1 | 3.8e-1 | 2.6e-1 | 1.9e-2 | 2.2e-2 | 1.0e-2 |

Exact sharp LP intervals at n=80, K=8 (fundamental floors):
ident **[0.2366, 0.7406]** (g 0.4555), thrshift [0.0868, 0.5342],
exp [0.3695, 0.6417], randSubEns0 [0.3605, 0.6282], shared
[0.5514, 0.8129], nested [0.4719, 0.5304]; repMaj/domtail tight
(width 0 at K=2).

## 3. VERDICT

**No K = K(δ) independent of n drives the error to 0 for ALL 10 death
families, under either estimator.** The two estimators fail on
**opposite** family classes; every family defeats at least one; three
"spread fixed-shape" families (nested/exp/randSubEns/shared) defeat
**both**.

**(a) Sharp Chebyshev–Markov LP (Hausdorff moment reconstruction).**
Exact failing term = the **half-width of the sharp LP interval at fixed
K**, which is a *fundamental* lower bound on the error of ANY
K-moment reconstruction. Support is {0..m}, m=n ⇒ the LP is exact only
at K=m; for fixed K the width stays **Θ(1)** as n→∞ on every spread
family (ident 0.41→0.50 over n=30→80; randSubEns0 0.23→0.27). Succeeds
only on **2-atom families** (repMaj, domtail): width = 0 at **K=2**
for all n (their probability law is the unique measure with those two
moments on [0,m]). **Exact failing instances (n=80, K=8):** ident
bound [0.2366,0.7406] (floor error 0.252); thrshift 0.447; exp/randSub
0.27; shared 0.261.

**(b) Edgeworth expansion in cumulants.** Exact failing term = the
K-th remainder **φ(z)·(λ_K/K!)·He_{K−1}(z)**, which does **not** decay
when the standardized cumulants λ_k=κ_k/σ^k are **O(1)** in n
(= non-Gaussian shape fixed by the family, not by n). **Exact failing
instances (n=80):** domtail λ3=+1.1547, λ4=−0.6667, edgeE oscillates
3.7e-2(K1)→6.3e-3(K4)→2.4e-2(K8), non-monotone, no convergence;
repMaj λ4=−1.9681, edgeE 3.9e-3→1.3e-3 oscillating; shared λ4=−0.857,
edgeE ~1e-2, non-monotone. Edgeworth **succeeds** (err ~1e-4, stable)
exactly on the **CLT-like** families ident/thrshift, where λ3=0 and
λ4=−2/n → 0.

**Intersection:** 2-atom families kill (b); CLT-like families kill
(a); spread fixed-shape families (nested/exp/expOff/randSubEns/shared)
kill **both**. Hence no bounded-order estimator survives all families.

**Order in depth.** For depth 3 the LP floor forces **K* = Θ(m) = Θ(n)**
(support size); the Edgeworth route needs λ_k→0, i.e. the top gate to
be a near-linear/low-degree function of an *independent-ish* middle
sum, which fails because the middle gates are correlated through the
shared x. This **re-derives, exactly, the predecessor's honest limit**
("top-gate high degree ~n moment order") as a measurable wall: the
"moment hierarchy of order growing in depth d" does grow — **but with
n, not with d alone.** K = K(δ) n-independent is **refuted** for d=3.

## 4. GAUSSIANITY PROXY ↔ SUCCESS

Proxies: λ3, λ4 and (nominal) Berry–Esseen ratio E|S−μ|^3/σ^3. NB
Berry–Esseen *bounds* are inapplicable here: the g_i are perfectly
correlated (repMaj: all copies identical ⇒ S=m·Bernoulli), so the
classical BE ratio is misleading; the **standardized cumulants λ_k**
are the correct diagnostic.

corr(|λ4|, chebW_K8) = **−0.73** — *the LP succeeds on the MOST
non-Gaussian families* (2-atom; 0 cumulant decay) and fails on the
Gaussian ones. corr(|λ4|, edgeworth err ratio E8/E1) = **−0.85**
(large-|λ4| families have Edgeworth error *not* shrinking with K).
So "Gaussianity" plays **opposite roles** for the two estimators:
Edgeworth needs Gaussian-like (λ→0), the LP needs low-support/discrete
(few atoms). Class partition (|λ4|>0.3 ⇔ fixed-shape non-Gaussian):

- **CLT-like (λ4=−2/n→0):** ident, thrshift → Edgeworth ok, LP fails.
- **Fixed-shape non-Gaussian (λ4=O(1)):** repMaj(−1.97), nested(−1.88),
  exp(−1.20), expOff, randSubEns0/2(−1.22), shared(−0.86),
  domtail(−0.67) → LP ok only for repMaj/domtail (2-atom), else fail;
  Edgeworth plateaus/oscillates.

## 5. COUPLING — restriction (live n−n^δ) does NOT reach the success region

**Model A (dial_48 symmetric restriction — the exact dial_48 model).**
Each var left live w.p. (n−K)/n, fixed to 0/1 with **equal** prob
K/(2n). **Measure-preserving, exactly:** P(x_i=1)=K/(2n)+(1/2)(n−K)/n
= 1/2 i.i.d. ⇒ law of x is uniform ⇒ law of S, ALL moments, cumulants
and P[S≥θ] are **identical** to unrestricted. Verified by exact
enumeration at n=8 (3^8 assignments, weighted) for ident/thrshift/
repMaj/nested at δ=0.5,0.9: restricted-ensemble ground − unrestricted
= **0.00e+00** in every cell. Restriction changes only residualization/
collapse **feasibility** (dial_48 §2), never the moment object.
⇒ **NULL coupling.**

**Model B (zero-fix, non-measure-preserving).** Fix K=round(n^δ)
low-index vars to 0; live n−K. (n=80, δ=0.5/0.7/0.9):

| family | λ4 unrestr | λ4 (@δ=.5) | (@.7) | (@.9) | class change? |
|---|---|---|---|---|---|
| ident | −0.025 | −0.028 | −0.034 | −0.071 | no (decaying→decaying) |
| thrshift | −0.025 | −0.028 | −0.034 | −0.071 | no |
| nested | −1.880 | −1.880 | −1.880 | −1.880 | no (unchanged) |
| exp/expOff | −1.200 | −1.200 | −1.200 | −1.200 | no (unchanged) |
| repMaj | −1.968 | **+3.64** | **+522** | degenerate | only intensifies |
| domtail | −0.667 | **+9.26** | **+742** | degenerate | only intensifies |

Restriction **never** moves a family into the truncation-success
region: CLT-like families stay decaying; fixed-shape families
(nested/exp) keep λ **unchanged** (low-bit fixing only samples their
step-function on a lattice finer than the threshold gaps, δ<1); the
2-atom sparse families (repMaj/domtail) become *more* extreme (|λ4|
explodes) and go degenerate in the K→n regime. The LP width *does*
eventually collapse at δ=0.9 (ident n=80: 0.252→1.2e-6) — but **only
because the live support collapses** (live=28 at n=80, δ=0.9): fewer
distinct S-values ⇒ Chebyshev–Markov pins it. That is the supports
becoming low-complexity, **not** the estimator working; the circuit is
by then nearly constant (repMaj δ=0.9 is literally degenerate).
**Tradeoff resolves against the candidate:** cheaper moments (fewer
live vars) buy no Gaussianity and no success; they buy a smaller,
trivial support.

## 6. DEATH-TEST RESULT (exact failing stage)

The accepted Tier-3 candidate **fails at the reconstruction stage**,
for all K, on adversarial families — the expected relocated degree
wall, now measured exactly:

- **Stage:** "reconstruct P[S≥θ] from the first K moments/cumulants".
- **Exact failing term (LP route):** sharp Chebyshev–Markov half-width
  at fixed K = fundamental floor on ANY K-moment reconstruction, Θ(1)
  for K independent of n (ident n=80: [0.2366,0.7406], floor 0.252).
- **Exact failing term (Edgeworth route):** K-th remainder
  φ(z)·λ_K·He_{K−1}(z)/K!, non-decaying because λ_k=O(1) (domtail
  λ3=1.1547, λ4=−0.6667; repMaj λ4=−1.9681).
- **Order:** requires **K=Θ(n)** (support size) — grows with n, not
  with depth alone. "Moment hierarchy of order growing in depth d" is
  **not** n-bounded at d=3.

No survivor ⇒ **no Lean skeleton** (per brief). The precise object the
main session would need to spec a survivor is the **incompatible
pair**: (LP) a moment order K=n^o(1) that pins a measure with Θ(n)
support; (Edgeworth) λ_k(g_correlated)=o(1) for correlated middle
gates — the two cannot hold simultaneously for the death families.

## DOPPLER (breadth metrics)

Candidates generated: 1 object (depth-3 moment-hierarchy residualizer)
× 2 estimators (LP/Hausdorff, Edgeworth) × K∈{1..8} × 10 families
× 4 n = 640 reconstruction instances + 10 exact-ground + 4 n × 8
restriction cells. Filter pass rate: **0/2 estimators survive all 10
families at any n-independent K**; LP survives 2/10 (repMaj, domtail —
at K=2), Edgeworth survives 0/10 as n-independent (CLT-limit only).
Classes covered: 2-atom / CLT-like / spread-uniform / nested-step /
mixture(shared) / ensemble(randSub); 2 restriction models × 3 δ.
N_before 2 (sequential estimation pace); N_after 2 (exact ground to
n=80 banked; the candidate is killed at the reconstruction stage with
exact fundamental floors — contents replaced, count net 0 by design);
zoom +1 (family level → estimator×order level); error_named yes
(every FAIL ends on an exact LP interval or non-decaying λ_K term).
ETA undefined.

## STOP

Built the accepted depth-3 moment-hierarchy residualizer exactly and
ground-tested it. Ground + moments + cumulants exact (validated vs
brute n≤16 diff 0; randSub vs 200-seed avg 7e-4). **No n-independent
K reconstructs P[S≥θ] for all death families:** sharp LP needs
K=Θ(n) (floor error 0.25+ on ident/thrshift/exp/randSub/shared);
Edgeworth diverges on the O(1)-cumulant families (repMaj/domtail/
nested/exp/shared; λ4 O(1)). Restriction (dial_48 symmetric) is exactly
measure-preserving ⇒ no coupling; zero-fix restriction only
*intensifies* non-Gaussianity and never reaches success. This relocates
the wall exactly: depth-3 needs moment order ~n. No Lean skeleton (no
survivor). No P=NP/P!=NP claim. Tier B governs settlement.

## §Receipts

- Build: **NONE** (records+python only, per brief; no slot use; no
  Lean; `lean/SettlementDialShadow.lean` untouched — sister session's
  uncommitted edits + untracked `FrontierB3bShadow.olean`/`buildlog.txt`
  present throughout).
- Numerics: `dial49/dial49.py` (+`results.json`), `dial49/dial49_restriction.py`
  (+`restriction_results.json`), `dial49/table.py`, `dial49/extract.py`,
  `dial49/ground_table.py` in temp, **uncommitted**.
- Disclosed bug-fixes: (1) `edgeworth_tail` indexed `lam[2]` at K=1
  (fixed: guard K≥2); (2) first validation compared randSubEns ensemble
  moments to a **single-seed** brute (diff 4.5e6) — fixed to a
  200-seed average rel diff 7e-4, confirming the dial_48 §1
  ensemble-vs-seed distinction; (3) modelA harness used ident top
  `(n+1)//2` at even n vs dial_48's `n//2+1` (fixed → diff 0);
  (4) degenerate zero-fix `repMaj` dist (var 0 at δ=0.9) guarded
  (λ=None, excluded).
- HEAD: start `6e2a686a`. This room's committed file: this record only.
