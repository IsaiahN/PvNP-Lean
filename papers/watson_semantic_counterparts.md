# WATSON semantic counterparts — the four remaining gaps (records only)

- Date: 2026-12-24. HEAD: `45d6e274` (PvNP-Lean, `git log -1`).
- Method (strict WATSON, figures-primary): web search by mathematical content (theorem
  body, not title words) over arXiv / Zenodo / ECCC / FOCS-STOC proceedings / LIPIcs;
  every candidate verified against the exact statement (quantifiers, conclusion) by
  reading the abstract + full theorem text. Primary traversal verdicts from
  `watson/FIGURES_TEXT.md` (projections are never verdicts; every reading banked with
  its instrument named — the instruments here are: arXiv abs + HTML theorem read,
  LIPIcs HTML theorem read, ECCC search-index abstract, Zenodo record page).
- Read first: `papers/findings_meaning.md`, `papers/cslib_scan_integrated.md`
  (MATH-LEVEL MATCHES), `watson/FIGURES_TEXT.md`.
- Scope: records only. NO Lean edits, NO build slot, NO Python ground tests.

## Gap 1 — Full-cube `1hotSUM` list approximation

Our field (`Mint33.RemainingField_SymmThresholdBits I3`): ∃ finite choice family
`P : Fin Rr → Fin (m+1) → PolyF2Gate`, deg `≤ m^{1/2+γ}`, ∀ `x ∈ {0,1}^m` (WHOLE cube),
each sum-bit correct with probability `≥ 1 − err(m)`, `(m+1)·err(m) → 0`.

### Counterpart found (statement-level DIRECT, already-cited — NOT a new closure)

- Alman–Williams, "Probabilistic Polynomials and Hamming Nearest Neighbors",
  arXiv:1507.05106, FOCS 2015 (DOI 10.1109/FOCS.2015.18), Theorem 1.2 (HTML read
  2026-12-24): *Let R be a field, or the integers. There is a probabilistic polynomial
  over R for any symmetric Boolean function on n variables with error ε and degree
  `d(n,ε) = O(√(n log(1/ε)))`.* A probabilistic polynomial is a distribution 𝒟 over
  degree-≤d polynomials with `Pr_{p∼𝒟}[p(x) = f(x)] ≥ 1 − ε` **for all**
  `x ∈ {0,1}^n` — pointwise on the whole cube, full-cube quantifiers, no subcube.
  Specialised: 1hot bits `Exact_k` are symmetric, so Thm 1.2 applies per bit over
  𝔽₂; take `ε = (m+1)^{-2}` ⇒ `(m+1)ε → 0` and degree `O(√(m log m)) = m^{1/2+o(1)}
  ≤ m^{1/2+γ}` eventually. Finite support: the sampling procedure (random-subset
  recursion, §3) has finite support, enumerable to `Fin Rr`.
- Relation: **PARTIAL→DIRECT at statement level** (bridges still owed for Lean
  inhabitation, none mathematical): (i) MvPolynomial-over-𝔽₂ → `PolyF2Gate`
  degreeBound translation; (ii) sampled distribution → finite enumeration `Rr`;
  (iii) the AW polynomials are NOT symmetric as functions (random-subset
  substitution breaks symmetry) — so `dial_71`'s pointwise-minimax result over
  *symmetric* degree-≤D polynomials (err_pw = 0.5) does NOT touch AW, and
  `dial_71` residual item 2 already flags exactly this scope boundary.
- Five-failure audit: this is the theorem `mint_33` already cites as the capped
  external input. It is NOT a new search hit and NOT banked as a Lean inhabitant
  (field remains NAMED/CAPPED, uninhabited). The dial_63–71 / mint_33–39 bank did
  not discharge it; citing it again would be a renamed-closure error.

### Obstruction (CTW successors do not widen the quantifiers)

- Chen–Tal–Wang ECCC TR26-039 Lemma 5.1 (cslib `ListApproximation`): list
  approximation **on subcubes** only, `m = O(n^{5/2−ε})`. Successors searched
  2026-12-24: Nag, "Almost-Everywhere Near-Cubic Wire Lower Bounds for
  SYM∘THR and THR∘THR", ECCC TR26-167 (depth-2 wire bounds); Reitwießner,
  "Improved Bounds for Depth-Two Threshold Circuits Computing Andreev's Function",
  ECCC TR26-330 (depth-2 gate bounds) — both depth-2 objects, no full-cube
  list-approximation statement. Limaye–Srinivasan–Tavenas (depth-d) is algebraic
  circuits, not threshold bits. **Verdict for the CTW line: OBSTRUCTION**
  (subcube quantifiers; depth-2 objects only).

PATH MAPPING (gap 1): counterpart found — AW15 Thm 1.2 (arXiv:1507.05106, FOCS15)
with receipt above; CTW-successor line: no-counterpart-found (scope: depth-2
THR∘THR wire/gate bounds, ECCC TR26-167 / TR26-330 via search index; full text
unread — ECCC download was 503 on 2026-12-24, error_named below).

## Gap 2 — Per-column σ/ρ majorant LO window bound

Our field (`Mint35/37/38 MissingLemma_SpectralLO[_restriction]`, `LocalLimitLO`):
per-column `gateBadSpecs g I ≤ C₁(1 + W_I/σ_J)/√(supp_J+1) · 2^{n−|I|}` (+ `C₂·ρ_J`
with `ρ_J = Σ|w|³/σ³`, Berry–Esseen ratio — verified in
`FrontierB3bMint37.lean:218-220`), AND k-average of the majorant
`≤ C₀·(k/√n)·2^{n−k}·C(n,k)`.

### Per-column part: PARTIAL (classical form exists; constants differ)

- Erdős–Littlewood–Offord interval bound (1945; restated e.g. arXiv:2601.04384
  Thm 1.1 as read via search snippet): *if `|v_i| ≥ 1` for all i and ξᵢ iid
  Rademacher, then `P(Σ ξᵢvᵢ ∈ I) = O((|I|+1)/√n)` for any interval I.*
  Instantiated: outside weights `w_J` have `|w| ≥ 1` on `supp_J` (nat weights,
  nonzero ⇒ ≥1); `gateBadSpecs / 2^{|J|}` is the probability that the outside sum
  lands in a window of length `W_I`, so per-column (a) follows with the
  `(1+W)/√supp` shape up to universal constants (σ ≥ √supp since weights ≥ 1,
  so our majorant is between the Erdős form and the σ-normalised Peres form).
- Max-atom companions verified by reading: Juškevičius–Kurauskas,
  "On Littlewood-Offord theory for arbitrary distributions", arXiv:1912.08770
  (max-atom bounds, Rademacher case = classical LO); Zaitsev,
  arXiv:1512.00697 (concentration functions of weighted sums). Both are
  max-atom, not window-with-ρ. Kane 2014 / Peres-type weight-independence gives
  the same `(1+W/σ)`-shaped window probability with the Berry–Esseen ρ
  correction for the LocalLimit form (cslib `RademacherBerryEsseen` is the same
  core, already banked as (b) partial).
- Relation: **PARTIAL** — per-column (a) has a classical counterpart in
  Erdős-interval / Peres–Kane window form; exact majorants (`√(supp+1)`, `ρ_J`)
  differ in constants/normalisation. No candidate states our σ/ρ majorant
  verbatim with our `gateBadSpecs` counting.

### k-average part: no counterpart found

- Part (b) (k-average of *our* majorant ≤ `C₀k/√n·2^{n−k}·C(n,k)`) has no
  literature counterpart: it is the novel restriction-averaging claim, and
  `mint_39` already refuted the naive noise→restriction conversion
  (AND-family kernel counterexample). No candidate searched states an average
  over `powersetCard k` of a per-column LO majorant.

PATH MAPPING (gap 2): counterpart found (per-column, classical Erdős/Peres–Kane
form, PARTIAL) / no-counterpart-found (k-average part b; scope: arXiv
Littlewood–Offord / anticoncentration literature, 1912.08770, 1512.00697,
2601.04384, Meka–Nguyen–Vu polynomial LO; method: theorem-content search).

## Gap 3 — Universal output-weight cap / charged size

Our fields: `CorrectedPointwise Iε W0` (universal output-weight cap W0),
`ChargedPointwise Iε K` (`chargedSize = sizeOf + W0of ≤ K`). Note `mint_31`
already **refuted** the uncapped version in the kernel (adversary: output weight
`2^k` at `sizeOf = 4`; no `n^{O(1)}` function of size bounds output weight, even
at fixed n = 16).

### Verdict: OBSTRUCTION (no literature caps arbitrary circuits' output weight by size)

- Muroga (1971, §9.3.2; cslib `WeightedThreshold.Muroga`): *every real-weight LTF
  has an integer-weight representation with weights ≤ (k+1)^{k+1}* — a
  **representation** bound (given a function, find small weights), not a cap on
  the weights of a given circuit. Hypotheses exclude our objects (already-integer
  `XorThrThr2` circuits with adversarial output weights).
- Håstad, "On the Size of Weights for Threshold Gates", SIAM J. Discrete Math
  1994 (verified via Semantic Scholar / SIAM listing): some threshold functions
  *require* weights of size `2^{Θ(n log n)}` — representation-side obstruction
  to any universal small-weight cap.
- Goldmann–Håstad–Razborov 1992, "Majority gates vs. general weighted threshold
  gates" (Comput. Complexity 2:277–300): inclusion characterisation between
  majority and weighted classes; no charged-size measure, no total-weight cap
  by gate count. "Simulating threshold circuits by majority circuits" (Muroga
  cited for weight magnitude) is the same representation direction.
- "Charged size" (`sizeOf + W0of`) is our invention; no "weight complexity" /
  charged-size circuit model with a size cap was found in the searched literature.

PATH MAPPING (gap 3): no-counterpart-found, strengthened to **obstruction** —
every candidate either bounds representational weight (Muroga/GHR, wrong
direction) or lower-bounds required weights (Håstad); none caps output weight
by gate count, consistent with the `mint_31` kernel refutation.

## Gap 4 — Depth-3 TC0 estimator / 8-way parity bond

Our field (`Mint29.Tc0OpenHyp`): `∃ estimate err : Nat → ℝ, Tendsto err atTop
(nhds 0) ∧ ∀ n, |estimate n − err n| ≤ err n`. As literally stated this is
trivially inhabited (take `estimate = err`) — it is a placeholder blocker, not a
theorem. The intended content is `SepTC0Hyp.accurate`: a depth-3 TC0 estimator
(acceptance-probability / #SAT counting) with error → 0.

### Verdict: PARTIAL at best (object mismatch) — no depth-3 counterpart

- Limaye–Srinivasan–Srinivasan, "#SAT-Algorithms for Classes of Threshold
  Circuits Based on Probabilistic Rank", MFCS 2025, LIPIcs vol.345, .67
  (DOI 10.4230/LIPIcs.MFCS.2025.67; full HTML read 2026-12-24): deterministic
  #SAT for polynomial-size `ACC0[MOD_p]∘3-PTF` / `ACC0∘3-PTF` circuits with
  savings `Ω̃(n)` / `Ω(n^ε)` (Thm 1 / Thm 17 / Thm 20), handling exponentially
  large coefficients via probabilistic rank. Overlap: exact counting,
  better-than-brute-force. Mismatch: `3-PTF` = degree-3 polynomial
  threshold (**one** threshold layer of degree 3) under AC0, NOT
  `THR∘THR∘THR` depth-3 TC0; no error→0 estimator statement. Relation:
  **PARTIAL** (nearest analogue in the surveyed literature; hypotheses exclude
  our depth-3 objects).
- Chen–Tal–Wang STOC 2026 / ECCC TR26-039: `2^{n−n^{Ω(ε)}}`-time acceptance
  estimator for **depth-2** (`THR∘THR`) only — no depth-3 extension found
  (Nag TR26-167, Reitwießner TR26-330, Zenodo "Wire-Charged Restrictions"
  record 22382524 all depth-2 wire/gate bounds; ScaleShift arXiv:2612.00239 is
  depth-d wire lower bounds for parity, not a counting estimator).
- 8-way quad-parity bond (dial_69): no literature counterpart — the rank/equality
  pricing and the 8-way split term are our ground measurements (dial_68–69),
  unbanked elsewhere; tensor-network contraction wall (dial_68) likewise
  has no threshold-counting counterpart (cslib TensorNetwork is generic
  contraction accounting, already (d)).

PATH MAPPING (gap 4): no-counterpart-found for depth-3 TC0 estimator as intended
(scope: STOC/FOCS/MFCS/ECCC/Zenodo 2025–2026 depth-3 threshold counting;
method: theorem-content search + full read of the nearest hit
LIPIcs.MFCS.2025.67); PARTIAL analogue recorded
(`ACC0∘3-PTF` #SAT — degree, not depth). `Tc0OpenHyp` itself: trivially
inhabitable as stated (placeholder; inhabitation would be a renamed-closure
error — five-failure audit: `mint_29/32` explicitly do not inhabit it).

## Five-failure audit (renamed closures)

- dial_63–71: our Python ground tests (scoped negatives on tested families).
  None is a literature theorem; the AW15 pointwise claim is NOT refuted by
  dial_71 (symmetric-polynomial scope boundary, residual item 2).
- mint_33–39: mint_33 already cites AW15 (banked citation, uninhabited);
  mint_35/37/38 narrowed LO to per-column + k-average; mint_39 refuted the
  naive conversion. This record adds no Lean claim and re-banks nothing.
- OpenGoat note-126/127: switching/restriction machinery (Håstad) already
  banked via cslib `Hastad`/`RandomRestriction`; not re-searched beyond the
  obstruction check above.

## Doppler

- N_before = 4 gaps unsearched (all Tier B/C fields NO-MATCH in cslib semantic scan).
- N_after: Gap 1 = PARTIAL→DIRECT at statement level (AW15 Thm 1.2,
  arXiv:1507.05106 — already cited in mint_33; Lean inhabitation still owed;
  CTW-successor line OBSTRUCTION/subcube-only). Gap 2 = PARTIAL (per-column
  Erdős/Peres–Kane classical form; k-average no counterpart). Gap 3 =
  OBSTRUCTION (Muroga/GHR representation-only; Håstad weight-necessity).
  Gap 4 = no depth-3 counterpart; nearest PARTIAL analogue
  LIPIcs.MFCS.2025.67 (`ACC0∘3-PTF`, degree≠depth); `Tc0OpenHyp` placeholder
  trivially inhabitable (do not inhabit).
- Net shift: 0 fields discharged in Lean; 1 statement-level DIRECT confirmed
  (Gap 1/AW15 — no new closure, same capped citation), 2 PARTIALs with exact
  modification stated (Gaps 2a, 4-analogue), 1 strengthened OBSTRUCTION (Gap 3),
  2 no-counterpart-found leaves (Gap 2b k-average, Gap 4 depth-3).
- error_named: (i) ECCC report downloads returned 503 on 2026-12-24
  (server update); TR26-167 / TR26-330 verdicts rest on search-index
  abstracts + DBLP, full text UNREAD — treat depth-2-only characterisation
  as index-verified, not body-verified. (ii) AW15 finite-support enumeration
  (distribution → `Fin Rr`) asserted from the §3 sampling procedure, not
  mechanically checked. (iii) Gap-2 per-column Erdős instantiation uses the
  interval form as restated in arXiv:2601.04384 Thm 1.1 (snippet + classical
  Erdős 1945). (iv) `git log -1` HEAD `45d6e274` taken from `PvNP-Lean/`
  (workspace root is not a git repo).
- ETA: Lean inhabitation of the mint_33 symmetric-threshold field from AW15
  Thm 1.2 is the single next loop that moves a gap (bridges i–iii of Gap 1);
  no time estimate — it is one capped loop at a time.

## Receipts

| # | Source | ID | Verified |
|---|---|---|---|
| 1 | Alman–Williams, Probabilistic Polynomials and Hamming Nearest Neighbors | arXiv:1507.05106 / FOCS 2015 | abs + HTML Thm 1.1/1.2, §3 read |
| 2 | Nag, Almost-Everywhere Near-Cubic Wire Lower Bounds | ECCC TR26-167 (2026-09-06) | search-index abstract + DBLP only (503) |
| 3 | Reitwießner, Improved Bounds for Depth-Two Threshold Circuits (Andreev) | ECCC TR26-330 | search-index abstract only (503) |
| 4 | Juškevičius–Kurauskas, LO for arbitrary distributions | arXiv:1912.08770 | abs read |
| 5 | Zaitsev, Bound for maximal probability in LO problem | arXiv:1512.00697 | abs read |
| 6 | Erdős LO interval form | restated arXiv:2601.04384 Thm 1.1 | search snippet + classical |
| 7 | Håstad, On the Size of Weights for Threshold Gates | SIAM JDM 1994 | Semantic Scholar / SIAM listing |
| 8 | Goldmann–Håstad–Razborov, Majority gates vs weighted threshold gates | Comput. Complexity 2:277–300, 1992 | Semantic Scholar listing |
| 9 | Limaye–Srinivasan–Srinivasan, #SAT for ACC0∘3-PTF | LIPIcs.MFCS.2025.67 | full HTML read |
| 10 | Zhou–Li, ScaleShift | arXiv:2612.00239 | abs read |
| 11 | Wire-Charged Restrictions (Zenodo) | zenodo.org/records/22382524 | search snippet only |
