# Loop frontierb3b_mint_34: RS/DNF symmetric-threshold route (distinct construction) — PARTIAL (discharged blocks + one exact named remaining sub-field)

## Verdict: PARTIAL

`lean/FrontierB3bMint34.lean` (namespace `FrontierB3bMint.Mint34`, imports
`FrontierB3bMint33` only; no existing `FrontierB3bMint*.lean` file edited).

Attempt (B) per the 2026-12-23 decision: a DISTINCT construction of
`RemainingField_SymmThresholdBits γ` (Mint33, `88be76a6`) via the
Razborov–Smolensky OR + DNF-expansion symmetric-threshold approximation
(Smolensky-style), respecting one-loop-per-closure: Mint33 attempted the
hash-based construction path and capped it; this run does NOT re-derive
Mint33's discharged blocks B1–B4 (imported via `FrontierB3bMint33` and reused
in D0), but builds the DNF-route reduction around a new minimal sub-lemma.
Time-boxed to one loop with capped reduce-loop: the DNF width budget exceeds
the box at exactly one point, isolated below as
`RemainingField_DNFThresholdWidth γ` — **not** papered over, no `True`-trivial.

### Discharged building blocks (kernel-checked)

- **D0 reuse (Mint33, imported not re-derived)**: `compose_degree_le`
  (exact Boolean composition costs `L·D`), `rs_or_error` (Mint27
  `razborovSmolensky_OR`), `rs_error_tends_zero` (`(1/2)^k → 0`).
- **D1 DNF encoding**: `DNFComputes kbit Q` (the OR over the `T` terms of `Q`
  computes sum bit `kbit` of `oneHotSumBits m x`); `dnfOrBit` (the OR valued
  in `ZMod 2`); exact pattern terms `dnfTermGate a` with
  `eval_dnfTermGate` (`= 1` iff `x = a`) and `deg_dnfTermGate` (`≤ m`);
  `exists_exact_DNF_width_m` — an exact width-`m` DNF for every sum bit
  (pattern terms for all patterns whose sum bit is `1`, else `gateZero`).
  Hence the encoding itself is real; only the width budget below is missing.
- **D2 RS approximation of the DNF OR**: `dnfLinGate` (linear form over
  selected terms) with `eval_dnfLinGate`, `deg_dnfLinGate` (`≤ w`);
  `dnfRSGate` (`1 + ∏_{t<k} (1 + ∑_{i∈S_t} Q_i)`) with `eval_dnfRSGate` and
  `deg_dnfRSGate` (degree `≤ k·w` when every term has degree `≤ w`);
  `card_dnfLinGate_eq_zero` (flip-involution counting: for arbitrary term
  gates with a firing term `j0`, exactly half of the term selections make the
  linear form vanish — the DNF-route analogue of Mint27's
  `card_rsLinGate_eq_zero`); `dnfRS_or_error` (pointwise error
  `≤ (1/2)^k` for `dnfOrBit`, the DNF-route analogue of
  `razborovSmolensky_OR`).
- **D3/D4 wiring**: `dnfField_implies_summ` (`RemainingField_DNFThresholdWidth γ`
  ⇒ Mint33 `RemainingField_SymmThresholdBits γ`: padding each bit's DNF to a
  common term count, RS randomness seeded through `Fintype.equivFin`
  enumeration, degree `k·w`, error `(1/2)^k ≤ err m`);
  `tilde_of_dnfField` (⇒ Mint27 `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`,
  via Mint33's union bound); `synthesis_from_dnfField` (through Mint32's
  corrected CAPP — the corrected Tier B chain closes from the one remaining
  filed sub-lemma); `transfer_from_dnfField` (corrected frontier transfer
  directly).

### The minimal remaining cited sub-lemma (NAMED, uninhabited, CAPPED)

`RemainingField_DNFThresholdWidth γ`: per sum bit, an exact DNF whose terms
have degree (width) `w` with `k·w ≤ m^{1/2+γ}`, and RS repetition `k` with
`(1/2)^k ≤ err m`, `(m+1)·err m → 0`. The exact width-`m` DNF discharged in
D1 shows the encoding is real; the missing content is exactly this width
budget (the AW 2015 symmetric thresholds in DNF form). It is strictly the
DNF-route statement and strictly weaker than the full approximator existence:
every reduction around it (RS-OR error, degree `k·w`, union bound,
synthesis) is discharged.

### What is NOT claimed

- No instance of `RemainingField_DNFThresholdWidth γ` (cited external
  symmetric-threshold width bound; uninhabited here). Consequently
  `RemainingField_SymmThresholdBits γ` remains uninhabited as in mint_33.
- `Mint25.MissingLemma_AlmanWilliamsPointwise ε` (unbounded output weights)
  remains named/superseded as in mint_32/33; the LTF engine remains
  separately capped.
- No P=NP/P!=NP claim.

## Build receipt

- Dependency oleans: Mint33's olean was missing; built via wrapper
  `... -Mode Run -Owner mint-34 -Command "cd lean; lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint33.olean FrontierB3bMint33.lean"`
  → BUILD-END EXIT=0 (Mint25–Mint32 oleans prebuilt).
- Wrapper (owner `mint-34`):
  `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-34 -Command "cd lean; lake env lean -R . FrontierB3bMint34.lean"`
  → BUILD-END EXIT=0, 0 errors, only deprecation/linter warnings on
  `if_neg`/`if_pos`/`dif_neg` aliases and unused simp args.
- 0 `sorryAx`; trio axioms `[propext, Classical.choice, Quot.sound]` for all
  sixteen `#print axioms` entries (`compose_degree_le`, `rs_or_error`,
  `rs_error_tends_zero`, `eval_dnfTermGate`, `deg_dnfTermGate`,
  `exists_exact_DNF_width_m`, `eval_dnfLinGate`, `deg_dnfLinGate`,
  `eval_dnfRSGate`, `deg_dnfRSGate`, `card_dnfLinGate_eq_zero`,
  `dnfRS_or_error`, `dnfField_implies_summ`, `tilde_of_dnfField`,
  `synthesis_from_dnfField`, `transfer_from_dnfField`).

## Tier B open-field list (updated)

1. `RemainingField_DNFThresholdWidth γ` (Mint34) — named, CAPPED; the
   DNF-route symmetric-threshold width bound, sole remaining external input
   of the DNF-route engine. Prices: `RemainingField_SymmThresholdBits γ`
   (Mint33) by `dnfField_implies_summ`; closes the corrected CAPP by
   `synthesis_from_dnfField`.
2. `RemainingField_SymmThresholdBits γ` (Mint33) — named, CAPPED; sole
   remaining external input of the hash-route engine (AW 2015 symmetric
   thresholds). Now additionally priced by field (1) via the DNF route.
3. `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited capped engine;
   *derived* from field (2) (`Mint33.tilde_of_remainingField`) and hence
   from field (1) (`tilde_of_dnfField`), so the capped assumption narrows to
   fields (1)/(2) alone.
4. `MissingLemma_LTFWeightIndepRestriction` — cited, capped (unchanged).
5. `Mint25.MissingLemma_AlmanWilliamsPointwise ε` (`RemainingField_unboundedOut`) — named,
   superseded for any 1hotSUM discharge (unchanged).
6. `Tc0OpenHyp` — Tier C blocker, named NOT inhabited (carried from mint_29/32/33).
7. `dial_46` pipeline — DONE `6cdc6b92` (unchanged).

Net: the Õ(√m) engine now has two independent capped routes (hash route,
Mint33; DNF+RS route, Mint34) converging on the same symmetric-threshold
core; the DNF route additionally discharges the exact width-`m` encoding and
the composed RS error/degree bounds around its width budget. No P=NP/P!=NP
claim.
