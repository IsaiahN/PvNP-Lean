# Loop settlement dial_70: weakest-field-first test (DNF width) + Tal Fourier-concentration check — Python exact, scoped negative

## Scope and evidence stamps (per `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| DNF-field width-budget failure on tested sum bits / symmetric LTFs | **Python exact computation**, tested families only (m≤12 exhaustive, m=16,20 Fourier-exact; DNF widths at m=16,20 analytic where noted) |
| Tal O(√n) insufficiency at field parameters on tested families | **Python exact computation**, tested families only |
| Field ordering (DNF refutation kills Fourier by contrapositive) | **conditional on mint_36's kernel-discharged `fourierField_implies_dnfField`**; no new Lean claim |
| Any P=NP / P≠NP claim | **none made** |
| O'Donnell–Servedio / Tal literature reading | **background only**; verdicts below are from the exact tables, not from cited bounds |

HEAD at test time: `1838990b` (mint_36). Records + Python only; no Lean edits, no build slot.
Scripts (uncommitted, provisional): `C:\Users\Admin\AppData\Local\Temp\opencode\dial70\dial70b.py`,
output `results.json` / `outb.txt` in the same directory. γ = 0.1 nominal (only affects the
budget column B = ⌊m^{1/2+γ}⌋; the width-vs-budget gap is ≈2×–5×, so no γ ≤ 0.5 rescues it).

Field definitions (from mint_34/mint_36, read 2026-12-24): DNF field = per sum bit an exact DNF whose
terms have degree/width `w`, RS repetition `k` with `(1/2)^k ≤ err`, `k·w ≤ m^{1/2+γ}`,
`(m+1)·err → 0`. Fourier field ⇒ DNF field by `w := d` (kernel-discharged `fourierField_implies_dnfField`).

## Task (a): DNF field test (weakest claim first)

Method: exact minimal literal-width of an exact DNF (unlimited terms) = max over 1-inputs of the
minimum width of a pure subcube covering it (exhaustive at m≤12); coverage error at budget width B =
missed-1 rate of the OR of all pure subcubes of width ≤ B (exact at m≤12; for m=16,20 Maj/parity
widths are analytic: Maj needs ⌊m/2⌋+1, parity needs m). Budget check: field needs `k·w ≤ B`,
`k = ⌈log₂(1/err)⌉`, so at err = 1/m (1/m²) need w ≤ B/k = 1/0 at all tested m (d* = 1, resp. 0 —
the budget allows only width 1, resp. 0; see (b)). Even with k=1 the width test already fails.

| family | m=8 wmin (B=3) | m=12 wmin (B=4) | cov-err@B m=8 / m=12 | (m+1)·cov-err | verdict |
|---|---|---|---|---|---|
| Maj_m | 5 | 7 | 0.363 / 0.387 (= balance: zero coverage) | 3.27 / 5.03 | **REFUTED (Θ(1))** |
| Exact_m/2 | 4 | 6 | 0.637 / 0.613 | 5.73 / 7.97 | **REFUTED (Θ(1))** |
| Exact_2m/3 | 6 | 9 | 0.145 / 0.073 | 1.30 / 0.95 | **REFUTED (Θ(1))** |
| sumbit b0 (parity) | 8 | 12 | 0.500 / 0.500 | 4.50 / 6.50 | **REFUTED (Θ(1))** |
| sumbit b1 | 7 | 11 | 0.469 / 0.508 | 4.22 / 6.60 | **REFUTED (Θ(1))** |
| sumbit b2 | 5 | 12 | 0.633 / 0.733 | 5.70 / 9.53 | **REFUTED (Θ(1))** |
| sumbit b3 | 8 (bal 0.004, degenerate) | 8 | 0.004 / 0.194 | 0.04 / 2.52 | degenerate at m=8; **REFUTED** at m=12 |
| sumbit b4 | 0 (constant 0, degenerate) | 0 | 0 / 0 | 0 / 0 | excluded (trivially zero function) |
| iteratedMaj_3block | 4 | 6 | 0.375 / 0.232 | 3.38 / 3.02 | **REFUTED (Θ(1))** |
| randSubsetMaj s0/s1 | 3 | 4 | 0 / 0 (survives: wmin ≤ B) | 0 / 0 | survives (small subset ⇒ narrow width) |
| denseOverlap_cyclic | 5 | 7 | 0.363 / 0.387 | 3.27 / 5.03 | **REFUTED (Θ(1))** (≡ Maj) |
| expanderWeighted | 5 | 8 | 0.281 / 0.500 | 2.53 / 6.50 | **REFUTED (Θ(1))** |
| heavyLight_2heavy | 5 | 7 | 0.172 / 0.188 | 1.55 / 2.45 | **REFUTED (Θ(1))** |
| dictatorPlusNoise | 5 | 7 | 0.250 / 0.250 | 2.25 / 3.25 | **REFUTED (Θ(1))** |
| OS_heavyLight_sqrt | 6 | 9 | 0.332 / 0.314 | 2.99 / 4.08 | **REFUTED (Θ(1))** |

err(m) does not decay: at budget width the pure-DNF coverage error stays at the balance Θ(1)
(and (m+1)·err grows). The minimal exact width grows linearly (Maj ⌊m/2⌋+1, parity m) while
B = ⌊m^{0.6}⌋ grows strictly slower, so k·wmin ≤ B fails for every k ≥ 1 at larger m too.
Survivors: only the small-subset majority families (wmin = 3–4 ≤ B) — an artefact of their
effective n = m/2, not of the symmetric-threshold core the field is about (the field objects are
the sum bits of `oneHotSumBits m x`, all of which fail). ANF degrees corroborate: sum-bit ANF
degree is small (1,2,4) but the *DNF width* is what the field prices, and it is linear.

## Task (b): Tal check — exact Fourier tails

T(m,d) = Σ_{|S|>d} f̂(S)² (Parseval-normalized, Σ = 1). d* = field degree = ⌊m^{1/2+γ}/k⌋,
k = ⌈log₂(1/err)⌉: err=1/m → d* = 1; err=1/m² → d* = 0 at all tested m (per the exact field
formula). T at √m and m^{0.6}, and minimal d with tail ≤ err:

| family | T(√m) m=8/12/16/20 | T(m^{0.6}) m=20 | d_req(1/m) m=8/12/16/20 | d_req(1/m²) m=20 | d*/√m gap | Tal verdict |
|---|---|---|---|---|---|---|
| Maj_m | .284/.218/.211/.221 | .168 | 6/10/13/17 | 20 | ≈3.8× | **REFUTED** |
| Exact_m/2 | same as Maj | .168 | same | 20 | ≈3.8× | **REFUTED** |
| Exact_2m/3 | .141/.081/.102/.071 | .049 | 4/3/7/6 | 20 | ≈1.3× | **LOOSE-BY-FACTOR** (≈3× vs err=1/m²) |
| sumbit b0 | 1.0 all m | 1.0 | 8/12/16/20 (=m) | 20 | ≈4.5× | **REFUTED** (parity: tail = 1 until d=m) |
| sumbit b1 | .856/.927/.962/.994 | .942 | 6/8/11/14 | 16 | ≈3.1× | **REFUTED** (tail grows) |
| sumbit b2 | .304/.241/.234/.241 | .156 | 6/11/14/17 | 19 | ≈3.8× | **REFUTED** |
| sumbit b3 | .013/.184/.211/.139 | .110 | 0/7/13/14 | 20 | ≈3.1× | **REFUTED** (m≥12) |
| iteratedMaj | .340/.226/.254/.279 | .158 | 4/5/7/9 | 15 | ≈2.0× | **LOOSE-BY-FACTOR** |
| randSubsetMaj | .203/.180/.161/.182 | .118 | 4/6/8/10 | 10 | ≈2.2× | **LOOSE-BY-FACTOR** |
| denseOverlap | same as Maj | .168 | same | 20 | ≈3.8× | **REFUTED** |
| expanderWeighted | .333/.227/.235/.240 | .186 | 5/7/9/13 | 17 | ≈2.9× | **REFUTED** |
| heavyLight_2heavy | .290/.136/.131/.136 | .095 | 3/6/9/12 | 20 | — | **REFUTED** (via 1/m²) |
| dictatorPlusNoise | .158/.136/.112/.116 | .088 | 3/6/9/12 | 20 | — | **REFUTED** (via 1/m²) |
| OS_heavyLight_sqrt | .290/.165/.166/.172 | .106 | 5/6/9/12 | 20 | — | **REFUTED** (via 1/m²) |

Tal's O(√n) concentration does not suffice at the field's parameters on any tested family:
T(√m) stays Θ(1) (≈0.09–1.0) with no decay toward err = 1/m or 1/m², and d_req grows like
≈0.6m–m (factor ≈2–4.5× over √m, rising in m). This matches the O'Donnell–Servedio obstruction:
slow-decay LTFs exist, and the exact tables show the decay point is linear, not √m, for the
symmetric/asymmetric bottom LTFs tested — including the explicit heavy+light / dictator+noise
families (tails 0.09–0.17 at m^{0.6}, d_req(1/m²) = m). Tal concentration of degree O(√n) is
therefore **loose-by-factor to refuted** as a route to `fourierTail ≤ err` at d ≲ m^{1/2+γ}/log(1/err):
the field needs the tail below 1/m² at degree ≤ 1 (m≤20), where T* = 0.74–1.0 — off by a factor >100.

## Field-ordering note

- DNF refutations on the field objects themselves (sum bits b0,b1,b2 at m=8,12; Maj/Exact at m=8,12):
  these **kill the Fourier field by contrapositive** via kernel-discharged `fourierField_implies_dnfField`
  (mint_36). The Fourier field, which is strictly stronger (Fourier ⇒ DNF), falls with it.
- Hash route (mint_33 `RemainingField_SymmThresholdBits γ`): priced by the DNF field
  (`dnfField_implies_summ`, kernel-discharged). A DNF-field refutation of the *width form* does not
  by itself refute the hash route's approximation form — but every hash-route priced instance tested
  here (Maj/sum-bit symmetric thresholds) fails the same exact width/degree budgets, and §(b) shows
  no Tal-type Fourier shortcut supplies the missing concentration. No DNF⇒hash or hash⇒DNF evidence
  in either direction from this data (one direction only: Fourier⇒DNF, discharged in Lean, now refuted
  at its weaker end).
- What survives: small-subset majorities and constant sum bits only. The symmetric-threshold core
  of the Õ(√m) engine does not survive at its stated budgets.

## Exact residual for next turn

1. **Close-or-kill decision on `RemainingField_DNFThresholdWidth γ`**: decide whether the field's
   "terms have degree (width) w" intends literal width (refuted above, wmin linear vs B ~ m^{0.6}) or
   F2-degree-of-term (needs a separate ANF-degree-of-term measurement — currently only whole-function
   ANF degree measured: 8–12 for Maj/Exact at m=12, already above B=4). A term-degree reading would
   need Term-ANF-degree enumeration, not whole-function ANF degree — name it explicitly next loop.
2. **No Lean change recommended** from this record alone: the mint_34/36 fields stay NAMED/CAPPED;
   this record prices them as refuted-on-tested-families (Python exact, scoped).
3. Residual is therefore the *degree-vs-width disambiguation* (item 1) plus, if the field is
   amended to width-Θ(m/2) budgets, a re-run of the RS accounting `k·w ≤ m^{1/2+γ}` (which would
   then require γ beyond any standard setting — name the γ value that fits the measured wmin).

## Reproduction

`python C:\Users\Admin\AppData\Local\Temp\opencode\dial70\dial70b.py` → `results.json` (full
weight vectors), `outb.txt` (per-row summary). Exact 2^m enumeration, FWHT tails, subset-Möbius
ANF degree, exhaustive pure-subcube width at m≤12.
