# WATSON distinct constructions: the two remaining Tier B fields (records only)

HEAD at write: `f2d6fa83` (mint_35). No Lean edits, no build slot, no Python —
mint_36/37 run in parallel. Records only.

Targets (mint_35 Tier B open-field list):
1. `RemainingField_DNFThresholdWidth γ` — per-sum-bit exact DNF, width `w`,
   `k·w ≤ m^{1/2+γ}`, `(m+1)·err m → 0`.
2. `MissingLemma_SpectralLO` — per-column ℓ₂-normalized Littlewood–Offord
   bound `min(total, C₁(1+W_I/‖w_J‖₂)·total/√(m_J+1))` + its `k`-average.

Strict WATSON: the figures decide the shape; outside analogues (Fourier,
Stein) only corroborate the class. If a derived shape coincided with a
banked route it would be banked, not re-derived — the audit below checks
every banked room.

## 1. Traversal — Field 1: `RemainingField_DNFThresholdWidth γ`

Prior routes: hash-based (mint_33, capped at
`RemainingField_SymmThresholdBits γ`); RS/DNF composition (mint_34,
PARTIAL, narrowed to this width field).

Figure operators that output construction shapes — and the one NOT used:

- Fig 12 (composition law, used by mint_34): "The arrangement is the
  substance" / "A bond costs what it could have been" /
  `(k+1)·log₂(|atoms|+1) + (k−1)·log₂(|bonds|)` (Fig 12 lines 99–101,
  Operators-table formula). Mint_34's shape *is* this operator: DNF terms
  joined by the disjunction bond, priced by `k·w`. Reusing it coincides
  with the banked route — excluded by the audit rule.
- Fig 14 (reading law, NOT used by mint_33/34): "spectrum / reads the
  ranking: more and less can be said" / "discards the adjacency → it
  re-enters as the relation" (Fig 14 lines 36–38, cf. Fig 13 lines 19–20,
  35–36: "adjacency is not duration, an ordering is not a pathway");
  "Every reading composes the web with the reading term, and every
  composition is lossy" (Fig 14 line 57); "the discarded readings do not
  vanish: the detail a crossing discards reappears above it as noise"
  (Fig 14 lines 58–59). A *reading is a use, not a term* (Fig 14 line 4):
  a projection, not a bond composition.
- Fig 4 (round trip, NOT used by mint_33/34): "So take the round trip and
  measure the gap" (Fig 4 lines 30–32); "the gap is not an error to
  eliminate; it is the measurement of what the coarser description cannot
  hold" (Fig 4 lines 31–32).

**Derived construction shape — SPECTRAL PROJECTION (Fourier/L2 spectrum
reading), named priced leaf `MissingLemma_FourierSpectrumTrunc γ` (priced,
unproved):**

- Object type: NOT a DNF term list, NOT a hash evaluation. The per-bit
  indicator `1[bit_k(oneHotSumBits m x)=1]` read by the spectrum instrument
  (ranked list of Fourier coefficients of the symmetric threshold on the
  hashed scale), truncated to the low-degree spectrum band `deg ≤ D*`.
  Output is a *mass distribution over the ranking* (spectrum of the bit),
  from which the `ZMod 2` polynomial is re-read by inverting a lossy
  projection (T_E over T_A, Fig 4).
- Cost: one projection + one truncation + round-trip inversion. Term cost
  is paid in spectrum support, not in DNF width: `|φ| = |(1447+-band)|`
  bits are the retained coefficients; price formula is the Fig 12
  instrument: `|φ|_spec = D*·log₂(m+1) + log₂(‖f̂‖₂/ε_tail)` — a ranking
  priced by its length and its discarded tail.
- What it preserves: total L2 mass / acceptance probability (Parseval:
  `‖f‖₂² = Σ_S |f̂(S)|²` — the conserved ranking mass, cf. Fig 13
  "energy … conserved, finite"). What it discards: adjacency/interaction
  structure among input coordinates; per Fig 14 lines 58–59 this does not
  vanish — it re-enters as truncation noise.

Outside analogue (corroboration only, NOT the derivation): L2-Fourier
truncation of threshold functions (the AW 2015 symmetric-threshold
polynomials exist precisely because the spectrum of a symmetric threshold
concentrates at low degree). The figure trace above is what makes this
shape distinct from mint_34: reading-project-and-truncate ≠
bond-compose-an-OR.

## 2. Traversal — Field 2: `MissingLemma_SpectralLO`

Prior attempt: spectral window (mint_35, PARTIAL — trivial regime
`√n ≤ k` + spec cap discharged; per-column ℓ₂-normalized window majorant
named, uninhabited). Mint_35's discharged window characterization
`gateNonConstOnColumn_iff` is the "reads the window whose length is
`W_I`" shape (Fig 14 line 36–37 spectrum-of-support). Re-deriving a
window majorant (including its corollaries: Erdős–Littlewood–Offord,
local-limit-as-support-count) would coincide with the banked route.

Other figure operators:

- Fig 13 (lockstep / gradient): "each step acts on one kind and yields
  the other … because each turn leaves a remainder (the residual) that
  re-enters the next, it is also where the randomness comes from"
  (Fig 13 lines 30–32); "gradient / a difference that can be spent"
  (Fig 13 lines 21–22: "What makes a gradient a gradient is that it can
  be spent"). Fig 14 gradient instrument: "reads the spendable: which
  way is better and payable / discards the count → it re-enters as the
  discrete fan" (Fig 14 lines 39–41).
- Fig 11 (habitat): "The habitat is enumerated, never composed" /
  "List everything in contact with the residual … until the cascade stops
  mattering" (Fig 11 lines 43–44).

**Derived construction shape — GRADIENT SPEND / STEIN operator (local
limit in rate form), named priced leaf `MissingLemma_SteinLO` (priced,
unproved):**

- Object type: NOT a window support count. For each column `I`, the
  pushforward law of the outside weighted sum `S_J = Σ_{j∈J} w_j x_j` is
  compared to the Gaussian/lattice target by a *gradient spend*:
  the Stein/exchangeable-pair defect
  `Δ_J = E|E[S|F] - S| + (Σ_{j∈J}|w_j|³)/‖w_J‖₂³`
  (difference that is spent step by step, one leave-one-out step per
  coordinate, Fig 13 lockstep). The bad-spec fraction is then bounded by
  the *smoothing of the spend*, not by counting points in the window.
- Cost: `m_J+1` leave-one-out steps (enumeration cascade, Fig 11 lines
  43–44 — but enumerated as *spend steps*, not composed into an atom worth
  importing); no window oracle, no `W_I` argument at all.
- What it preserves: mean and variance of `S_J` (the conserved state —
  Fig 13 "energy … conserved, finite; directionless alone" — now given a
  direction by the gradient, Fig 13 lines 68–71). What it discards: the
  exact discrete support count; per Fig 14 lines 40–41 the discarded
  count "re-enters as the discrete fan" — priced as a Berry–Esseen
  smoothing term `C_BE/√(m_J+1)`, NOT claimed to be zero.

Outside analogue (corroboration only): Stein's method / Berry–Esseen for
weighted sums. The figure trace is what makes this shape distinct from
mint_35: a spendable-gradient bound on the generator ≠ a majorant on the
window length `W_I/‖w_J‖₂`.

> LIMIT (both fields): these are priced leaves, not discharges. The
> figures decide the *shape*; they do not decide the constants, the tail
> arithmetic, or the averaging over `k`-subsets. Nothing below is
> kernel-proven, and mimicking a figure sentence is not a proof.

## 3. Five-failure audit (divergence from every banked room)

| Banked route | Failure/shape | Derived shape diverges because |
|---|---|---|
| mint_33 hash (AW `1hotSUM`) | hash-atom composition, degree budget via `(2−ε/2)(1/2+γ)<1−ε/6` | Field-1 spectrum reading uses no hash atoms and no hash-gain arithmetic; cost is spectrum support + tail mass, not hash exponent. |
| mint_34 RS/DNF (Fig 12 bond composition) | `{dnfTermGate}` OR, degree `k·w` | Field-1 reading spends no bonds (Fig 14: reading is a use, not a term); output is coefficient mass, not composed term gates; error is truncation noise, not `(1/2)^k`. |
| mint_35 spectral window (Fig 14 spectrum-of-support) | per-column bound in `W_I/‖w_J‖₂` and `√(m_J+1)` | Field-2 Stein spend uses `Σ|w|³/‖w‖₂³` + smoothing; `W_I` never occurs; mint_35's `gateNonConstOnColumn_iff` is not used — the leaf implies the same capped target by averaging, not by window count. |
| dial_48 pipeline sweep | exact ground 0/33 PASS; restriction stage decisive | Estimator pipeline sweep (depth-3 CAPP), not a per-bit polynomial construction nor a per-column restriction bound. |
| dial_49 moment hierarchy | no `n`-independent order `K` survives | Cumulant-moment estimator for acceptance probability; neither derived shape bounds a per-sum-bit pointwise error nor a per-column bad-spec fraction. |
| dial_50 tail objects (Cramér / LO / mgf) | all collapse to Gaussian/CLT, `I~(1)` floor | Tail *estimators* of a top-gate acceptance probability; Field 2 is a *restriction count* per column, Field 1 a *polynomial truncation*, neither estimates a depth-3 acceptance probability. |
| dial_51–54 live-literal / exact-score folds | S5 batching primitive, cyclic families | Recursive CAPP construction for the depth-3 object; no symmetric-threshold polynomial, no LTF bad-spec count. |
| dial_55–58 cap/partition/residual-charge | `c=3/2` band, `I~=1/2` floor | Cell-cap and contraction-charge floors for that estimator's mixing axis; the derived leaves charge a different axis (spectrum tail / gradient spend). |
| dial_59–62 cover / exchangeability | count-measurable cover iff; `D_res=2^{I~(n)}` | Order parameter is a stratum diagnostic; derived leaves are per-bit/per-column constructions, not a state cover. |
| dial_63 SA/TD LP | `I~(1)`-wide LP half-width, zero gain on dense overlap | LP-marginal tightening of a depth-3 counting problem; orthogonal to polynomial spectrum truncation and Stein spend. |
| dial_64 macro-conditioning | `srank=1` collapses dense overlap; ORTH immune | Conditioning move on a covariance macro-variable; not a Fourier truncation of a symmetric threshold, not a weighted-sum Stein defect. |
| dial_65 white-box F1–F6 (incl. F6 spectral sketch) | F6 pays on low-rank IRM, breaks on flat-spectrum ORTH | Closest banked analogue (spectral sketch of a layer matrix for an acceptance estimator) — it sketches *of the layer weights*, whereas Field 1 truncates *the Fourier spectrum of the sum-bit indicator on the hashed scale*. Different object, different label, different failure wall (`ORTH` lattice gap vs. spectrum tail). Banked as analogue, not a coincidence. |
| dial_66 lattice-proxy / distillation | lattice-proxy pays 6/7 families; student does not pay | Ensemble counting proxy + MLP fit for depth-3 acceptance; neither is pointwise polynomial approximation at degree `m^{1/2+γ}`. |
| dial_67 RM enumerator / parity | 4-way residual concentrated on parity class | Coding-theory weight enumerator of layer-1 rows; parity class is not the spectrum tail of a symmetric threshold, and the derived fields carry no enumerator bound. |
| dial_68 tensor network | pays on local families, `2^{I~(n)}` on `ORTH`+`IRM_L1` | Contraction order of a hypergraph arrangement; no degree-`m^{1/2+γ}` polynomial, no per-column restriction fraction. |
| dial_69 rank/equality pricing | 8-way xor-pattern split remains | Equality-pattern bond pricing on `H_{2^k}`; if Field 1's spectrum tail sat in the pair-parity wall the shape would be banked — the tail is a *degree mass*, the xor split is a *correlation class*; recorded as a named risk, not a coincidence. |

Audit verdict: both derived shapes diverge from every banked route
above. No re-bank was triggered; the two priced leaves below are new
closures (Field-1 F6-sketch and Field-2 dial_50 tail are the nearest
misses, both recorded above rather than silently assumed away).

## 4. Path mapping (priced leaves stated with arithmetic)

### Field 1 — `RemainingField_DNFThresholdWidth γ`

- **[kernel-discharged] (via mint_34 D1/D2 imported, NOT re-derived):**
  exact width-`m` DNF encoding `exists_exact_DNF_width_m`; per-bit RS
  degree `deg_dnfRSGate` (`k·w`); per-bit error `(1/2)^k`; mint_33
  union bound (bad-vector ⊆ ⋃ of `m+1` bad bits) giving the vector
  `1hotSUM` engine with error `(m+1)·err m`.
- **[priced] `MissingLemma_FourierSpectrumTrunc γ` (this record, priced
  NOT discharged):** for each bit `k : Fin (m+1)`, the `L2`-truncated
  spectrum polynomial `p_{m,k} = Σ_{|S|≤D*} f̂_k(S)·χ_S` with
  `D* = ⌊m^{1/2+γ}⌋` satisfies pointwise error `err_spec m` with
  `(m+1)·(err_spec m + (1/2)^k) → 0`; priced by the tail budget
  `T(m,D*) ≤ err_spec m := (m+1)^{-1}·ε(m)` where
  `ε(m) = 2^{-Ω(√m)}` is *assumed* as the spectrum-concentration input
  (the AW 2015 thresholds are the corroborating instance). Price:
  support `Σ_{i≤D*} C(m,i)` retained coefficients, stated cost
  `D*·log₂(m+1) + log₂(‖f̂‖₂/ε_tail)` bits. Under this single price leaf,
  `dnfField_implies_summ`-style reduction is discharged *by substitution*
  (mint_33 `tilde_of_remainingField`, mint_34 `synthesis_from_dnfField`):
  the vector error becomes `(m+1)·(err_spec + (1/2)^k) → 0` and the
  corrected CAPP closes from the leaf alone. Leaf implies
  `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — priced, not
  discharged.
- **[external-open]:** the spectrum-concentration input `T(m,D*) ≤
  ε(m)/!(m+1)` itself (AW 2015 §3 instance, uninhabited here); and the
  unrelated capped tail: `MissingLemma_LTFWeightIndepRestriction`,
  Tier C `Tc0OpenHyp`.

### Field 2 — `MissingLemma_SpectralLO`

- **[kernel-discharged] (mint_35):** exact window characterization
  `gateNonConstOnColumn_iff`; spec cap `gateBadSpecs_le_totalSpecs`;
  trivial regime `sum_gateBadSpecs_le_of_large` (`√n ≤ k`); scale
  invariance (`eval_scaleGate`, `absWeightIn_scale`); kernel refutation
  of the uniform weighted fiber bound `not_weightedFiberBound`; reduced
  chain `ltfWeightIndep_of_spectralLO → thm45AvgCoverage /
  thm45PartitionSelection_of_spectralLO`.
- **[priced] `MissingLemma_SteinLO` (this record, priced NOT discharged):**
  for every gate `g`, subset `I`, `J = Iᶜ`,
  `gateBadSpecs g I / 2^{n-|I|} ≤ min(1, C_BE·(Σ_{j∈J}|w_j|³)/‖w_J‖₂³
  + C_BE/√(m_J+1))`; its `k`-average prices to the Mint26 target
  `≤ C0·k/√n·2^{n-k}·C(n,k)` by `Finset.sum_le_sum` over `k`-subsets
  *provided* the uniform price `Σ_{j∈J}|w_j|³/‖w_J‖₂³ ≤ C2/m_J` holds —
  i.e. the leaf is exactly the gradient-spend bound PLUS this
  third-moment-to-count arithmetic, which this record prices but does not
  discharge. Under the leaf, `ltfWeightIndep_of_spectralLO` closes by
  substitution (same reduction as mint_35's `MissingLemma_SpectralLO`),
  with the averaging arithmetic carried as the leaf's second clause.
  Leaf implies `MissingLemma_LTFWeightIndepRestriction` — priced, not
  discharged.
- **[external-open]:** the gradient-spend estimate itself (Stein defect
  per column, uninhabited here); its `k`-average uniformity; and the
  Tier B/C tails: `RemainingField_SymmThresholdBits γ`,
  `RemainingField_DNFThresholdWidth γ`, `Tc0OpenHyp`.

## 5. Doppler

Independent capped constructions/routes banked for each Tier B shape:
`N` counts distinct priced/derived routes to the target, not open-field
items.

| Field | `N_before` | `N_after` | net shift | error_named | ETA |
|---|---|---|---|---|---|
| `RemainingField_DNFThresholdWidth γ` (+ its priced target `symmBits`) | 2 (hash mint_33, DNF/RS mint_34) | 3 (+ spectrum-projection leaf, priced) | +1 route; capped surface of the `Ã√m` engine widens by one priced leaf, narrows in *shape space* by one new operator class (reading ≠ composition) | `err_spec` = spectrum tail `T(m,⌊m^{1/2+γ}⌋)`; total error `(m+1)·(err_spec+(1/2)^k)` (price stated, kernel NOT built) | still-open external `T(m,D*)` tail: one `mint_36`-class loop prices the tail arithmetic; discharge needs an occupied `FourierTrunc` leaf (not scheduled) |
| `MissingLemma_SpectralLO` | 1 (spectral window mint_35, PARTIAL) | 2 (+ gradient-spend/Stein leaf, priced) | +1 route; capped surface of `MissingLemma_LTFWeightIndepRestriction` gets a second independent priced leaf; window route unchanged | `Δ_J` gradient spend + `C_BE/√(m_J+1)` smoothing; averaged error `≤ C0·k/√n·2^{n-k}·C(n,k)` under price `Σ|w|³/‖w‖₂³ ≤ C2/m_J` (arithmetic priced, kernel NOT built) | still-open externals: per-column spend estimate + uniformity + third-moment-to-count price; one `mint_37`-class loop prices the averaging; discharge not scheduled |

Records only; no Lean edits made by this record. No P=NP/P!=NP claim, no
circuit lower bound, no CAPP claim.

---
