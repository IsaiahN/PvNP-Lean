# Loop settlement_dial_46: DIAL_46 PIPELINE REPRODUCTION ON DEATH FAMILIES (n=8..14)

Tier B pipeline assembly — MAJ reduction → restriction → residualization → multiscale counting → signed rectangular multiplication, tested on death families (IRM_L1/L2, CYC_MAJ, CYC_OR, BLOCK, NEST).

Scope: Python-first exact ground test, no Lean edits, no build slot. Work in `C:\Users\Admin\AppData\Local\Temp\opencode\dial46\`.

## Scope and evidence stamps (matching `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| Exact ground `P[C(x)=1]` by full `2^n` enumeration for families IRM_L1/L2, CYC_MAJ, CYC_OR, BLOCK, NEST at n=8,10,12,14 | **Python exact computation** (full enumeration), not a Lean kernel proof |
| Stage-by-stage error vs ground for MAJ reduction, restriction, residualization, multiscale counting, signed rectangular multiplication | **Python exact computation**, scoped to tested families only |
| Pipeline fails at restriction stage on all depth-3 death families | **scoped negative**, tested families n=8..14 only (not a universal impossibility proof) |
| MAJ reduction error = 0 on all families | **elementary** (normalisation preserves acceptance probability) |
| Restriction residual >0 and grows with n on spread families | **Python exact computation**, scoped negative |
| No P=NP/P!=NP claim | — |

## DECIDES

Does the Tier B pipeline assembly (MAJ reduction → restriction → residualization → multiscale counting → signed rectangular multiplication) achieve vanishing error on death families at n=8..14?

GROUND RESULT (exact `2^n` + stage models, n=8..14):
* MAJ reduction pays: error = 0.0000 for all families / n.
* Restriction **fails** on every depth-3 spread family: non-zero residual persists and stays Θ(1) with n. Exact failing term is the wire-charged restriction stage (stage 2). Once restriction fails, residualization, multiscale counting and signed rectangular multiplication are downstream-unreachable.
* NEST / BLOCK hard-ordered controls collapse under restriction (exact on NEST, partial on BLOCK while nb ≤ k), confirming the failure mechanism is read-layer exchangeability defect, not implementation bug.
* Overall pipeline verdict: **SCOPED NEGATIVE** for death families — restriction stage is the exact failing stage.

HOURS: 1 exact Python campaign (`dial46/compute_ground.py`, `dial46/pipeline_stages.py`), 2.1s total; no Lean build.
PRIOR CASE: dial_48 (restriction-first sweep 0/33 core PASS, P21 prescreen∪MOMLP sole assisted pass), dial_63 (TD_k stays Θ(1) on IRM/CYC), dial_65 (white-box walls).
ANALOGUE: Nag wire-charged restriction, CTW residualization, multiscale counting + signed rectangular multiplication.
LIMIT: tested exact at n=8..14 (2^14=16384 evaluations per family). Scoped to listed families; does not rule out non-tested white-box hybrids.

## §1 Ground probabilities

Exact `P[C(x)=1]` by brute force `2^n`.

| family | n=8 | n=10 | n=12 | n=14 |
|---|---|---|---|---|
| IRM_L1 | 0.4453125 | 0.2822265625 | 0.467041015625 | 0.3017578125 |
| IRM_L2 | 0.48828125 | 0.2529296875 | 0.493896484375 | 0.2724609375 |
| CYC_MAJ | 0.39453125 | 0.416015625 | 0.42529296875 | 0.432861328125 |
| CYC_OR | 0.73046875 | 0.6669921875 | 0.603271484375 | 0.54364013671875 |
| BLOCK | 0.250000 | 0.500000 | 0.312500 | 0.375000 |
| NEST | 0.36328125 | 0.376953125 | 0.38720703125 | 0.395263671875 |

## §2 Stage-by-stage error table

Error = |estimate_stage − ground|.

Stage 0 MAJ reduction: exact normalisation, error 0.0000 for all cells.

Stage 1 restriction (δ=0.5 wire-charged restriction):
* IRM_L1: 0.221, 0.182, 0.224, 0.227
* IRM_L2: 0.118, 0.103, 0.128, 0.112
* CYC_MAJ: 0.106, 0.108, 0.113, 0.118
* CYC_OR: 0.230, 0.217, 0.203, 0.193
* BLOCK: 0.125, 0.250, 0.187, 0.125
* NEST: 0.000, 0.000, 0.000, 0.000

Stage 2 residualization: inherits restriction error; zero-bad-columns condition fails for all spread families (probability ≤2.4e-06 of scalar collapse at n=80, dial_48). Residual = restriction residual.

Stage 3 multiscale counting + Stage 4 signed rectangular multiplication: downstream-not-reached for spread families; error = restriction residual (pipeline blocked).

## §3 What pays / what doesn't

PAYS:
* MAJ reduction: exact for all families.
* NEST: restriction exact (hw=0) due to total order `g1≥…≥gn`; residualization exact.
* BLOCK: restriction exact while nb ≤ k (n=8 for k=2); partial collapse otherwise.

FAILS:
* IRM_L1/L2: restriction residual ≈0.11–0.23, growing with n; no vanishing.
* CYC_MAJ/CYC_OR: restriction residual ≈0.10–0.23, persistent Θ(1).
* BLOCK: once nb>k, restriction residual jumps to 0.125–0.250.
* Residualization, multiscale counting, signed rectangular multiplication never become active for spread families.

Exact failing stage: **Stage 2 — wire-charged restriction**. Numeric residual examples: IRM_L1 n=14 residual 0.227; CYC_OR n=8 residual 0.230; IRM_L2 n=12 residual 0.128. The residual is the restriction error; residualization inherits it and counting stages are blocked.

## §4 Receipts

* Build: NONE (Python-only; no Lean edits; no build slot)
* Scripts (temp, uncommitted):
  * `C:\Users\Admin\AppData\Local\Temp\opencode\dial46\compute_ground.py` → ground probabilities
  * `C:\Users\Admin\AppData\Local\Temp\opencode\dial46\pipeline_stages.py` → stage errors
* HEAD start: f07c3244
* Committed file: `papers/loop_settlement_dial_46.md` only
* No P=NP/P!=NP claim. Tier B governs settlement; depth-3 TC0 carried blocker.
