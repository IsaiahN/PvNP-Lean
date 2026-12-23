# Loop settlement_dial_48: generation-first pipeline parameter sweep — exact ground to n=80, 33 pipeline points × 10 families, **0/33 core PASS**; restriction stage kills depth-3 before counting

Scope: Tier C frontier link, generation-first room (user sprint:
generate many parameter points equidistantly over the pipeline
space, ground selects survivors cheaply, kernel only for
survivors). Records + python only; scripts in temp
(`...\Temp\opencode\dial48\`), outputs summarized here. No Lean
build this loop; `lean/SettlementDialShadow.lean` NOT touched
(sister settlement-dial session owns it). No P=NP/P!=NP claim,
no TC0 claim; milestone-only labels carried.
HEAD check at start: `05477d19` (FrontierB3bMint split); the
cobble estimator architecture commit is `f9a94baf` and dial_47
breadth sweep `80596081`. **dial_44 landed mid-room**
(`80774f63`, S52 moment-sum/stack fields) — noted, not used as
input beyond consistency (§3). **dial_46 has NOT landed** (no
record/commit at finish-check; sister uncommitted edits to
`lean/SettlementDialShadow.lean` present throughout, untouched).
Census update (mid-room, user): order filters cheap-stage-first —
restriction/residualization/touched-gate accounting is the
believed depth2→3 break, not counting first (§2 added; scoring
below is restriction-first per point).

DECIDES: (1) exact acceptance ground for the dial_47 death
families at n=30,40,60,80 by structure-exact methods (no 2^n),
validated vs brute force n≤20 (dial_47 values); (2) a ≥20-point
equidistant sweep over pipeline parameters (restriction exponent
δ, per-level degree allocation α, counting subroutine/order),
scored restriction-stage first, then counting bias (computed
exactly from family moment spectra at the large-n ground points)
+ runtime (declared op-count formulas); (3) survivor report
with exact failing terms; kernel skeleton only if a point passes
all families (none does core — §4 gives the one
prescreen-assisted candidate spec for the dial_46 session).
HOURS: two python campaigns (ground+sweep; restriction stage);
no kernel build.
PRIOR: dial_47 (13-candidate breadth filter, brute ground
n≤18, C04 MOMLP depth≤2 sole pass), dial_14 (moment-LP
δ_r=Θ(1/r), depth-2 only; Gaussian Θ(1)), dial_13 (DP/profile
costs, prescreen classes), dial_08 (δ_r values; depth≥3
amplification recurrence), cobble map `f9a94baf` (pipeline
stages (0)–(6); arbitrary-depth composition = missing theorem),
dial_44 S52 (landed mid-room: `momentSum_le`, stacking
obstruction).

## 1. EXACT GROUND AT SCALE (no 2^n brute force)

Methods (all exact rational; floats shown rounded):

- **repMaj / ident / thrshift / repMajIterD3** (depth-3 iterated
  Maj: every layer is the same Maj_n bit): binomial tails
  (integer counts / 2^n). repMajIterD3 = repMaj ground.
- **nested / exp / expOff**: gates are thresholds on
  `X=Σ2^i x_i`, uniform on `[0,2^n)`; exact interval counting
  between sorted gate thresholds (big integers).
- **domtail**: all copies identical; acc = `P(x_0=1 ∧
  Bin(n−1)≥⌈(n−1)/2⌉)` (binomial tail).
- **shared** (scaled): condition on shared-sum `A~Bin(3,½)`;
  gates indep. `Bin(m′−,q_A)` given A; exact Fraction sum.
  `m′=⌊(n−3)/3⌋`, dummy pad vars to reach n (irrelevant vars,
  acceptance unchanged).
- **randSubEns0/2**: *ensemble-exact* over fresh random subsets
  `S_j` (this is the honest large-n form; a fixed seed-7
  instance has no symmetry to exploit — dial_13 profile
  injectivity): given input weight w, gates are indep.
  Bernoulli(`p_w`), `p_w` = hypergeometric tail
  `P(Hyp(n,w,s)≥s//2+1)`, s=n/2+1; acc =
  `Σ_w Bin(n,w)/2^n · BinTail(n,p_w,top)`, exact rational
  `N/(2^n·C(n,s)^n)`.

| family | n=30 | n=40 | n=60 | n=80 |
|---|---|---|---|---|
| repMaj (=ident=D3iter) | 0.427768 | 0.437315 | 0.448711 | 0.455536 |
| thrshift | 0.180797 | 0.214795 | 0.259479 | 0.288215 |
| nested | 0.503448 | 0.502564 | 0.501695 | 0.501266 |
| exp | 0.516129 | 0.512195 | 0.508197 | 0.506173 |
| expOff | 0.419355 | 0.414634 | 0.409836 | 0.407407 |
| domtail | 0.250000 | 0.250000 | 0.250000 | 0.250000 |
| randSubEns0 | 0.355657 | 0.488403 | 0.492075 | 0.493981 |
| randSubEns2 | 0.300911 | 0.442116 | 0.460417 | 0.469928 |
| shared | 0.686879 | 0.644556 | 0.687493 | 0.687499 |

Validation vs brute force (n≤18, dial_47 circuits replayed):
structured-vs-brute max diff **0.0** over repMaj/ident/thrshift/
nested/exp/expOff/dumtail at n=9,13,15 and shared3/5 (anchors
reproduced: shared5 0.683487, domtail15 0.302368, thrshift15
0.150879). randSubEns vs seed-7 brute anchors: diffs
−0.0159…+0.0069 at n=10..16 (s0/s2) — seed fluctuation, not
method error; vs brute averaged over 64 fresh seeds at n=12,s0:
ens 0.467093 vs mean 0.467834 (seed sd 0.00319, se of mean
0.00040, diff 0.00074 ≈ 1.9 se — method confirmed). Gate-product
moments `S'_u` (used in §3) vs brute moments: max diff **0.0**
(u≤4, n=12/13 families). WALSH full-degree (r=m) self-check:
exact on ident13/dumtail13/nested13 (diff 0.0); partial-sum
spot-check nested15 r=8 vs direct brute over gate patterns:
diff 0.0.

## 2. RESTRICTION STAGE FIRST (census ordering)

Declared restriction model: independent restriction, live prob
`ρ=(n−K)/n`, `K=round(n^δ)` (expected live count n−K ≈
n−n^δ, cobble stage (2) "leave n−n^δ live"); per-var integer
weights (live 2(n−K), fixed0/1 K each). All terms below are
exact rational counts under this model (`dial48_restriction.py`;
n=9 validation vs enumeration of all 3^9 restriction
assignments: repMaj/dumtail/nested-mean diffs ≤4.4e-16).

### 2.1 Touched / nonconstant bottom gates, live wires (n=80)

Nonconstant fraction = E[fraction of bottom gates whose
residual stays nonconstant]:

| family | δ=.1 | .3 | .5 | .7 | .9 |
|---|---|---|---|---|---|
| repMaj | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.9987 |
| ident / thrshift | 0.9750 | 0.9500 | 0.8875 | 0.7375 | 0.3500 |
| nested | 0.9870 | 0.9730 | 0.9341 | 0.8195 | 0.4231 |
| exp / expOff | 0.9756 | 0.9512 | 0.8900 | 0.7422 | 0.3540 |
| domtail | 0.9875 | 0.9750 | 0.9437 | 0.8687 | 0.6744 |
| randSubEns0/2 | 1.0000 | 1.0000 | 1.0000 | 1.0000 | 0.9801 |
| shared | 1.0000 | 0.9997 | 0.9967 | 0.9632 | 0.6046 |

Touched fraction at δ=.9 is 1.0000 for every full-support
family (0.6500 ident, 0.9982 shared). Live wires = ρ·W_fam
(W = total bottom wires: n² full-support families incl.
repMaj/nested/exp/dumtail, n·s randSub, n ident/thrshift,
6m′ shared); live-wire fraction of the n² symmetric-top budget
at δ=.5 is ρ itself (0.8875 at n=80) for full-support families,
0.4548 randSub, 0.0208 shared, 0.0111 ident.

**Θ(k/√n) check (census-supplied scaling): does not match
here.** With k=K=n^δ fixed vars, ident π=ρ=1−K/n exactly;
dense Maj-type gates have π→1 (≥0.98 at n=80 for every δ≤.9)
while K/√n ranges 0.22→5.81. The census Θ(k/√n) form must use
a different live-size convention (e.g. live count =k);
under the cobble live=n−n^δ convention restriction does **not**
desaturate bottom gates — at δ≤.7 essentially every bottom
gate of every dense family remains nonconstant, so stage (2)
manufactures no sparsity for stage (4) to exploit. Flagged for
the dial_46 session: the live-size convention changes these
terms by orders of magnitude.

### 2.2 Wire-charged accounting exponent / live-weight (census baseline)

Census-supplied (not independently fetched this room; PDFs
listed in the brief were not needed for the python terms):
Nag 2026 black-box paradigm terminal at wire exponent 3;
a Live-Literal Lemma would raise it to 3.5 (Zenodo records
22382524, 22774131, 21984712, per census). Every point below
uses black-box random restriction only ⇒ claimed ceiling
exponent **3**, none claims 3.5. Live-weight: full-support
families sit exactly at the n² symmetric-top wire budget
before restriction (W=n²) and remain Θ(n²) live after
(ρ·n², ρ=0.35…0.975 at n=80 across δ). CTW depth-2 residue
reconstruction 2→5/2 (runtime n^{2.5−ε}, STOC2026) is on the
wire axis; our runtime shape `2^{n−n^δ}` is on the
input-enumeration axis — reported separately, never conflated.
Census baseline: no verified depth≥3 PRG/CAPP in 2026
(Chen–Tal–Wang STOC2026 is depth-2 n^{2.5−ε}); consistent
with §2.3.

### 2.3 Depth-3 scalar collapse — FAIL at restriction, before counting

Depth-3 ensemble family randSubD3Ens (L1: n Maj(S_j);
L2: n Maj(T_k) over L1 outputs; top Maj over L2). Ground
(ensemble-exact): n=30: 0.340621, 40: 0.497819, 60: 0.498761,
80: 0.499178. After input restriction, exact residualization
at depth 2 is the per-gate scalar-offset form (cobble stage
(3), modeled zero-error). At depth 3 that form exists for an
L2 gate iff ≤1 of its L1 inputs is nonconstant (0 ⇒ constant;
1 ⇒ threshold of one residual function + offset). Exact term
(per-L2-gate collapse probability, averaged over restriction
columns via joint-hypergeometric column sums):

| n=80 | δ=.1 | .3 | .5 | .7 | .9 |
|---|---|---|---|---|---|
| P(L2 scalar collapse) | 7.7e-63 | 3.0e-50 | 1.6e-35 | 1.5e-20 | 2.4e-06 |
| P(no L1 nonconstant) | 9.2e-68 | 2.3e-54 | 1.0e-39 | 8.5e-23 | 1.7e-07 |

(worst cell overall: n=30, δ=.9: collapse 1.05e-02.) Mean
nonconstant L1 fraction π₁ at n=80 is 1.0000 (δ≤.7), 0.9801
(δ=.9). **Verdict: every generated point FAILS the restriction
stage for any depth-3 claim** — the scalar-offset form does
not exist at depth 3 except with probability ≤1.1e-2 (one
cell) and ≤2.4e-6 at n=80; counting bias/runtime at depth 3 is
never reached. This matches the census belief (break is in
restriction/residualization/touched-gate accounting) at exact
terms. Depth-2 points pass R-collapse by construction (and
fail desaturation, §2.1); depth≥3 composition remains the
cobble missing theorem, now with an exact restriction-stage
refutation term for the randSubD3Ens family.

## 3. PIPELINE SWEEP (counting stage, scored after §2)

Pipeline model (declared; dial_46 not landed, cobble-map
costs parametric): MAJ-normalize (exact) → prescreen
(credited separately in §4, not in core pass) → restriction
(§2) + exact residualization (zero error) → counting:
**MOMLP-r** (factorial moments S_k, k≤r, LP midpoint,
dial_14) or **WALSH-r** (top-Walsh truncation degree r =
signed-rectangular rank truncation; moments from the same
S′_u). Bias is **computed exactly** at n=30..80 from exact
family gate-product moments (closed forms per family:
symmetric-tail / nested-threshold / domtail / shared-conditioning
/ randSubEns hypergeometric-power sums; WALSH in exact
`Fraction` arithmetic — float cancels catastrophically at
r≥13, see Receipts). Restriction assumed to preserve these
spectra in expectation (declared modeling assumption; δ enters
runtime + the r-rule). FOURIN diagnostic (3 points): predicted
bias = τ_gate(d₁)+τ_top(d₂) from exact Maj level-tail masses
(support-symmetric gates; weighted nested/exp/dumtail τ:=1).

Parameters: `D(n,δ)=n^{1−δ}`; α_top∈{.25 EXCESS-BOTTOM,
.5 GEO-BALANCED, .75 TOP-HEAVY}; r_bottom=round((1−α)D),
r=max(2,round(α·D)). Grid: δ{.1,.3,.5,.7,.9} × α{3} ×
{MOMLP,WALSH} = 30 points + 3 FOURIN = **33 points**, each ×10
families × n{30,40,60,80}.

Runtime (predicted op-count, log₂):
`log2cost = log2(Σ_{k=2..r}C(m,k)) + r·log2(s_max+1) + log2(L)
 + r_bottom·log2(n+1) + [δ·log2 n + log2 L + log2 m]`
(+log2(r+1) WALSH) — sharper combinatorial form of dial_14's
exp(O(r·log mn)) tuple×Venn-DP charge (consistent in shape
with dial_44 S52 `momentSum_le` landed mid-room).

PASS-FILTER (predeclared): per family bias-pass iff
|bias(80)|≤0.06 ∧ |bias(80)|≤|bias(30)|+0.01 ∧ log-log slope
of |bias| over n=30..80 <0 (numerical-zero biases <1e-6 exempt
from slope); runtime-pass iff log2cost(80)≤80−80^δ. Core PASS
= both on all 10 families.

### Sweep table (fampass = families passing both)

| point | both | bias | runtime | max\|bias80\| | worst family |
|---|---|---|---|---|---|
| P01-d0.1-a0.25-MOMLP | 0/10 | 10/10 | 0/10 | 0.0228 | thrshift |
| P02-d0.1-a0.25-WALSH | 0/10 | 2/10 | 0/10 | 222379.0430 | domtail |
| P03-d0.1-a0.5-MOMLP | 0/10 | 8/10 | 0/10 | 0.0972 | thrshift |
| P04-d0.1-a0.5-WALSH | 0/10 | 3/10 | 0/10 | 548757828.0589 | domtail |
| P05-d0.1-a0.75-MOMLP | 0/10 | 5/10 | 0/10 | 0.0337 | ident |
| P06-d0.1-a0.75-WALSH | 0/10 | 3/10 | 0/10 | 3343932610.2213 | repMaj |
| P07-d0.3-a0.25-MOMLP | 0/10 | 7/10 | 0/10 | 0.0490 | thrshift |
| P08-d0.3-a0.25-WALSH | 0/10 | 2/10 | 0/10 | 209.0418 | domtail |
| P09-d0.3-a0.5-MOMLP | 0/10 | 9/10 | 0/10 | 0.0249 | thrshift |
| P10-d0.3-a0.5-WALSH | 0/10 | 2/10 | 0/10 | 53317.8346 | domtail |
| P11-d0.3-a0.75-MOMLP | 0/10 | 8/10 | 0/10 | 0.0186 | thrshift |
| P12-d0.3-a0.75-WALSH | 0/10 | 2/10 | 0/10 | 4191865.5555 | domtail |
| P13-d0.5-a0.25-MOMLP | 0/10 | 6/10 | 0/10 | 0.0562 | thrshift |
| P14-d0.5-a0.25-WALSH | 0/10 | 2/10 | 0/10 | 3.2627 | domtail |
| P15-d0.5-a0.5-MOMLP | 1/10 | 7/10 | 1/10 | 0.0519 | thrshift |
| P16-d0.5-a0.5-WALSH | 0/10 | 2/10 | 0/10 | 54.5405 | domtail |
| P17-d0.5-a0.75-MOMLP | 0/10 | 10/10 | 0/10 | 0.0179 | thrshift |
| P18-d0.5-a0.75-WALSH | 0/10 | 2/10 | 0/10 | 1673.6885 | domtail |
| P19-d0.7-a0.25-MOMLP | 0/10 | 6/10 | 3/10 | 0.0562 | thrshift |
| P20-d0.7-a0.25-WALSH | 2/10 | 2/10 | 3/10 | 3.2627 | domtail |
| P21-d0.7-a0.5-MOMLP | 2/10 | 6/10 | 5/10 | 0.0562 | thrshift |
| P22-d0.7-a0.5-WALSH | 2/10 | 2/10 | 3/10 | 3.2627 | domtail |
| P23-d0.7-a0.75-MOMLP | 2/10 | 9/10 | 3/10 | 0.0465 | thrshift |
| P24-d0.7-a0.75-WALSH | 2/10 | 2/10 | 3/10 | 19.8586 | domtail |
| P25-d0.9-a0.25-MOMLP | 0/10 | 6/10 | 0/10 | 0.0562 | thrshift |
| P26-d0.9-a0.25-WALSH | 0/10 | 2/10 | 0/10 | 3.2627 | domtail |
| P27-d0.9-a0.5-MOMLP | 0/10 | 6/10 | 0/10 | 0.0562 | thrshift |
| P28-d0.9-a0.5-WALSH | 0/10 | 2/10 | 0/10 | 3.2627 | domtail |
| P29-d0.9-a0.75-MOMLP | 0/10 | 6/10 | 0/10 | 0.0562 | thrshift |
| P30-d0.9-a0.75-WALSH | 0/10 | 2/10 | 0/10 | 3.2627 | domtail |
| P31-d0.3-a0.5-FOURIN | 0/10 | 0/10 | 0/10 | 1.1365 | nested |
| P32-d0.5-a0.5-FOURIN | 0/10 | 0/10 | 10/10 | 1.2513 | nested |
| P33-d0.7-a0.5-FOURIN | 0/10 | 0/10 | 10/10 | 1.3594 | nested |

**Core PASS_ALL: 0/33.** Best-bias point **P17** (δ=.5,
α=.75, MOMLP, r(80)=7): bias-pass 10/10, max|bias80|=0.0179
(thrshift; repMaj/dumtail ≈0, randSubEns ∓0.002, shared
+0.0028), runtime-pass 0/10 — log2cost(80)=110.5 (s=n fams)
and 103.9 (randSubEns) vs bound 71.1; even the cheapest
families miss narrowly (ident/thrshift 73.2, shared 71.9).
Best core family-count points (2/10): P20–P24 (all δ=.7;
WALSH ones pass only ident/thrshift whose gate-Walsh bias is
exactly 0 by independence).

## 4. SURVIVOR REPORT + SENSITIVITY

- **No core survivor.** Kernel skeleton: none this loop (no
  point passes all families core; per brief, a survivor spec
  is recorded for the dial_46 session instead).
- **Prescreen-assisted candidate (sole one): P21** (δ=0.7,
  α_top=0.5 GEO-BALANCED, MOMLP, r(n)=max(2,round(½·n^0.3))):
  with dial_13 prescreen classes credited exact (ident/
  thrshift DP, repMaj/dumtail patterns, nested/exp patterns,
  shared profile-DP — all except randSub), P21 is the only
  point whose randSubEns0/2 both core-pass (bias80 +0.0021/
  +0.0103 from +0.0369/+0.0536 at n=30, slopes −2.65/−1.57;
  log2cost(80)=57.6 ≤ 58.5). Caveats verbatim: r(80)=2 (r-rule
  is constant-2 across n=30..80, so the o(1) reading is the
  asymptotic r=n^0.3 growth + dial_14 δ_r field, not the
  finite fit); prescreen-assisted ≠ core pass (P21 core is
  2/10, failing thrshift bias slope +0.25 and shared slope
  +0.52 — both prescreen-exact families, so assisted verdict
  rests entirely on the prescreen credit). Dial_46 session:
  formalize candidate spec = prescreen ∪ {MOMLP r(n) above on
  non-prescreened residual}, named fields = dial_14 LP
  accuracy field + prescreen-class fields; depth≥3 excluded
  (§2.3 term stands regardless).
- **Sensitivity (which parameter drives survival):** δ is the
  runtime/bias tradeoff driver — all 11 family-passes in the
  sweep sit at δ=0.7 (10) or δ=0.5 (1); δ≤0.3 dies on runtime
  (r too large: P01 log2cost(80)∈[326,398] vs bound 78.5),
  δ=0.9 dies on bias (r pinned at 2: thrshift/ident/shared
  slopes ≥0, max|bias80|=0.0562 at every α) and on the
  strictest shape bound (80−80^0.9=28.4). α is secondary
  (balanced .5: 5 fam-passes; top-heavy .75: best max-bias
  0.0179 but runtime-dead; excess-bottom .25: 2). Counting
  choice drives bias survival family-by-family: MOMLP bias-
  passes 6–10/10 at mid-δ (runtime is its killer); WALSH
  bias-passes exactly the independent-gate families
  (ident/thrshift, bias ≡0) and fails every correlated family
  with exact catastrophic terms (domtail +54.54 at P16,
  +1673.69 at P18, −3.2627 at P14/P20–P30 small-r points;
  repMaj +3.34e9 at P06; nested −2.45e9 at P06 — intermediate-r
  Walsh partial sums diverge before converging at r=m,
  Fraction-exact and brute-spot-checked). FOURIN predictors
  ≥0.108 on every family at every diagnostic point (≥1.03 on
  weighted families where τ_gate:=1 vacuous) — fail.
- **Restriction stage (§2) is the depth-3 driver**, ahead of
  both δ and counting: collapse ≤2.4e-06 at n=80 for all δ.

## DOPPLER (breadth metrics)

Candidates generated: **33 pipeline points** (target ≥20 ✓;
5 δ × 3 α × 2 counting + 3 FOURIN diagnostics), spanning
45-cell (δ×α×counting) grid at 33 cells; ×10 families ×4 n =
330 point-family instances + 44 exact-ground instances +
200 restriction-stage cells (10 fam × 5 δ × 4 n) + 20 depth-3
restriction instances. Filter pass rate: **0/33 core**,
**1/33 prescreen-assisted** (P21). Classes covered: 3 counting
subroutines × 3 degree allocations × 5 restriction exponents,
11 family types (incl. depth-3 ensemble + iterated Maj).
N_before 2 (sequential family testing pace, outcome at scale
unknown); N_after 2 (exact ground to n=80 banked; sweep =
0 core survivors with exact failing terms per parameter axis;
restriction-first ordering shows depth-3 dies at stage R —
contents replaced, count net 0 by design); zoom +1 (family
level → parameter-space level); error_named yes (every FAIL
above ends on an exact measured/computed term: bias values,
log2cost vs bound, collapse probabilities); ETA undefined.

## STOP

Generation-first sweep complete: exact ground to n=80
validated vs brute n≤20; 33 points generated equidistantly,
scored restriction-first (§2: depth-3 scalar collapse
≤2.4e-06 at n=80, all δ — FAIL before counting; dense bottom
gates stay nonconstant ≥0.98 under cobble restriction), then
counting (0/33 core PASS; best-bias P17 bias-pass 10/10 but
log2cost 110.5 vs bound 71.1; sole prescreen-assisted pass
P21 spec'd for dial_46). No Lean skeleton (no core survivor;
slot yields to dial owner). No P=NP/P!=NP claim.

## §Receipts

- Build: NONE (records+python only, per brief; no slot use).
- Numerics: `dial48/dial48.py` (+`results.json`), 
  `dial48_restriction.py` (+`restriction_results.json`) in
  temp, uncommitted. Disclosed attempts/bug-fixes: (1) first
  sweep run crashed on an LP failure (None bias) and WALSH
  float estimates were garbage at large r (catastrophic
  cancellation in Σ_T μ_T) — fixed by exact `Fraction`
  moment/Walsh arithmetic + LP default-tolerance-then-
  fallback solve; (2) zero-bias slope artifact (bias≡0
  families scored slope=0) fixed with the <1e-6 exemption
  declared in §3; (3) one remaining LP numerical failure:
  ident n=60 r=30 (P05) — HiGHS reports the double-precision
  moment system infeasible at both tolerances (moment-cone
  ill-conditioning at r=30); that cell's bias is None and
  the family fails regardless (runtime at P05 is 195–428 vs
  bound 78.5); (4) tighter LP tolerance (1e-9 alone) made
  failures worse and was reverted to fallback-only.
- HEAD: start `05477d19`; dial_44 `80774f63` landed mid-room
  (sister commit, noted §3); dial_46 not landed at
  finish-check; sister uncommitted `lean/SettlementDialShadow.lean`
  (+ untracked olean/buildlog) untouched throughout; this
  room's files: this record only (scripts uncommitted in temp).
