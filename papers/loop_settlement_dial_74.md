# Loop settlement_dial_74: ORDER-STATISTICS EMERGENCE TEST (CAUSAL-SET ANALOGUE) — DOES THE BOND-POSET DIMENSION ESTIMATOR STABILIZE AND DISCRIMINATE? (EXACT GROUND TEST, `n = 8` ALL FAMILIES + `n = 16` ORTH CONTROL; ORDERS `m = 2..8`). Verdict: **SPLIT — THE ESTIMATOR STABILIZES (BOOTSTRAP STD `~0.001`, STABILIZATION `N* ≤ 1000` AT EVERY `k`) AND ITS RELATION-ONLY SIGNAL RISES `0.69 → 0.79` IN `k`, BUT (A) THE AS-SPECIFIED `K_X`-CELL POSET IS FAMILY-BLIND (IDENTICAL 884 ATOMS / 3930 COVERS FOR ORTH/CYC/IRM/NEST AT `n=8` — DETERMINATION EXACTLY THE `0.60` MAJORITY BASE RATE), AND (B) WITH THE `S`-REFINED BONDS THE RELATION SIGNAL SEPARATES `{ORTH, BLOCK}` FROM `{CYC, IRM, NEST}` (DIAL_72'S PAYS/PLATEAU SPLIT) — NOT THE TASK'S TRACED `{BLOCK/NEST/CYC}` / TRACELESS `{ORTH/IRM}` LABELS (RELATION DISCRIMINATION `FALSE` AT EVERY `k`). EMERGENCE HOLDS AS STABILIZATION + PAYS/PLATEAU DISCRIMINATION; AS SPECIFIED (TRACED/TRACELESS, CELL POSET) IT FAILS.**

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object (Tier B governs
settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned but carried open).
**Python-first** per user rule. **Records + Python only**; scripts in temp
(`C:\Users\Admin\AppData\Local\Temp\opencode\dial74\`, **uncommitted**). **No Lean edits,
no build slot.** **No P=NP/P!=NP claim**, no TC0 lower-bound claim.

HEAD check: start **`cd3e9bb4`** (`papers: WATSON causal-set re-derivation of T …`).
This room commits only `papers/loop_settlement_dial_74.md`.

## Scope and evidence stamps (matching `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| Atom/cover counts per family/order, `B_X` calibration (ORTH `n=8: 562`, `n=16: 2519` at `m=8`) | **Python exact computation** (full `2^n` ground enumeration via dial_72 `key_arrays`; calibration reproduces dial_72/73 `B_X` exactly) |
| Exact integer `S` per tuple (order `m≤8`, `n=8`, full enumeration) | **Python exact computation** (dial_72 `exact_S`, Python big-int dot products) |
| Family-blindness numbers (identical atoms/covers/≤-pairs for all `n_idx=8` families, cell poset) | **Python exact computation** of the stated cell partition (combinatorial, S-independent) |
| k-tuple statistics (`k=2..6`, 20000 seeded samples/family/k, labeled + relation-only keys, chains, exclusivity, subsample curves, 20 bootstraps) | **Python exact computation** on the seeded samples (sampling statistic; `N=20000`/k/family, std `~0.001`) |
| Verdict SPLIT | **scoped** to the tested families/generators/orders; not a universal circuit or budget lower bound |
| Family generators | **verbatim dial_72** (`build_families`, imported) |

```
DECIDES:     the causal-set analogue prediction (Myrheim-Meyer): sampling k-tuples of bond
             atoms, the probability that the order-type determines the family should
             (i) stabilize with sample size ("intrinsic dimension") and (ii) separate traced
             (BLOCK/NEST/CYC) from traceless (ORTH/IRM) families at some k.
             GROUND RESULT (exact 2^n, n=8 all families, n=16 ORTH control, m=2..8):
               - CELL POSET IS FAMILY-BLIND (v1, exact): K_X cells depend only on tuple
                 combinatorics, not on the bond values. ORTH/CYC/IRM/NEST at n=8: 884 atoms,
                 3930 covers, 562 cells at m=8, identical. Determination = 0.6000 (the
                 majority base rate) at every k, exclusivity 0 for all families. An order-
                 statistics estimator on UNSPLIT cells CANNOT discriminate, by construction.
               - S-REFINED POSET STABILIZES (v2): %determination rises with k (labeled
                 0.717→0.802, relation-only 0.694→0.794 at k=6), bootstrap std 0.0010-0.0017
                 at every k, curve within 0.02 of final by N*=500-1000. The stabilization
                 signature IS present on the bond poset.
               - DISCRIMINATION OF TASK LABELS FAILS: relation-only exclusivity intervals
                 overlap at every k (discrimination False 2..6). At k=6 relation exclusivity:
                 ORTH 0.809, BLOCK 0.965, CYC 0.051, NEST 0.002, IRM 0.003 -> separates
                 {ORTH, BLOCK} from {CYC, IRM, NEST} = dial_72's PAYS-vs-PLATEAU split,
                 with BLOCK (task: traced) on the ORTH (traceless) side. Labeled-key
                 discrimination is True only at k=2 (BLOCK/ORTH exclusivity vs exact-0
                 traceless, confounded by BLOCK n_idx=2, 35 atoms).
               - CHAINS DO NOT SEPARATE TASK LABELS: mean chain length at k=6: BLOCK 3.18
                 (n_idx=2 confound: dense comparability), ORTH 1.45, IRM 1.11, NEST 1.20,
                 CYC 1.09 — traced NEST/CYC sit with traceless IRM; full-poset depth = 7
                 for every family (orders 2..8 chain, family-independent).
HOURS:       1 exact Python campaign (2 scripts, ~90 s CPU); no Lean.
PRIOR CASE:  dial_72 (XOR bitmap exact on ORTH; BLOCK pays by type; CYC/IRM/NEST plateau;
             B_X: 2,9,72,562 at n=8); dial_73 (refinement 83%/90% sources at m=8, unit
             precision 0); banked_nway_lockstep (type poly + fine exponential).
ANALOGUE:    Myrheim-Meyer dimension from order-type frequencies of random k-subsets;
             sprinkling density = samples-to-stabilization N*.
LIMIT:       scoped to n=8 (all families) + n=16 ORTH poset construction, m=2..8; sampling
             statistic at N=20000/k/family; task labels taken as given (BLOCK-traced is
             dial_72's pays arm — the label mismatch is reported, not relitigated).
```

---

## §1. CONSTRUCTION (EXACT DEFINITIONS)

**v1 cell poset.** Nodes = disjoint union over `m∈{2..8}` of the realized `K_X` cells at
order `m` (dial_72 keys, verbatim). Cover `B > A` iff `m_B = m_A+1` and for some delete-one
position `p`, `del_p(rep_B) ∈ A`, `rep` = lexicographically smallest tuple of the cell
(dial_73's projection). `≤` = transitive closure. Sampling: `k` atoms without replacement,
uniform over the union; order-type = `(order vector, relation matrix)` (labeled) and relation
matrix alone (relation-only), atoms sorted by `(order, id)` (labeled types refine unlabeled
ones, so a labeled failure implies an unlabeled failure).

**v2 S-refined bond poset.** Node = `(order, K_X cell, exact S)`. Cover as in v1 with the
image's own `(cell, S)` atom. Order-type adds the `S`-equality matrix. This is the family-
sensitive object — `S` is where dial_72's families actually differ.

**Estimator.** `determination(k)` = Σ_types (majority-label count)/total over the pooled
5-family sample (label: traced=1/traceless=0). `exclusivity(family,k)` = fraction of the
family's k-tuples whose type occurs in no other family. Chain = longest chain inside the
sampled subposet. Stabilization: subsample curve `N∈{500,…,20000}` + 20 bootstraps at full N;
`N*` = first curve point within `0.02` of the final relation value.

## §2. TABLES

### Table 1 — CELL POSET, FAMILY-BLINDNESS (`n=8`, v1) AND `n=16` ORTH CONTROL

| Family | `n_idx` | atoms `Σ_m B_X` | cells `m=8` | covers | depth |
|---|---|---|---|---|---|
| ORTH | 8 | **884** | 562 | **3930** | 7 |
| CYC_MAJ | 8 | **884** | 562 | **3930** | 7 |
| IRM_L1 | 8 | **884** | 562 | **3930** | 7 |
| NEST | 8 | **884** | 562 | **3930** | 7 |
| BLOCK | 2 | 35 | 8 | 60 | 7 |
| ORTH (`n=16`, control) | 16 | 3109 | **2519** | 17281 | 7 |

Calibration `2519`/`562` reproduce dial_72/73 exactly. All `n_idx=8` families give the
identical poset: the cells — hence any order statistic over them — carry zero family
information. Determination is `0.6000` (base rate) at every `k=2..6`, exclusivity `0`
everywhere, in v1. (Table 2 is v2.)

### Table 2 — S-REFINED BOND POSET, PER FAMILY (`n=8`)

| Family | atoms | `m=8` atoms (cells 562) | covers | label |
|---|---|---|---|---|
| ORTH | 884 | 562 | 3930 | traceless |
| CYC_MAJ | 3298 | 2142 | 13604 | traced |
| IRM_L1 | 6367 | 4218 | 24774 | traceless |
| BLOCK | 35 | 8 | 60 | traced |
| NEST | 7495 | 5066 | 27432 | traced |

ORTH's atoms = cells (`S` determined by `K_X` — dial_72's exactness); CYC/IRM/NEST split
3–9× (their within-cell `S` dispersion). Depth is 7 for every family (orders chain
2<3<…<8 family-independently).

### Table 3 — PER `k`: ESTIMATOR, STABILIZATION, DISCRIMINATION (V2, POOLED 5 FAMILIES)

| `k` | det. labeled | det. relation | boot. std (rel) | `N*` (rel) | disc. labeled | disc. relation |
|---|---|---|---|---|---|---|
| 2 | 0.717 | 0.694 | 0.0015 | 500 | True* | False |
| 3 | 0.749 | 0.728 | 0.0017 | 500 | False | False |
| 4 | 0.774 | 0.757 | 0.0013 | 1000 | False | False |
| 5 | 0.793 | 0.779 | 0.0013 | 1000 | False | False |
| 6 | 0.802 | 0.794 | 0.0010 | 500 | False | False |

`*` `k=2` labeled separation is BLOCK exclusivity `0.026` vs traceless `0` exactly,
confounded by BLOCK `n_idx=2`.

Exclusivity at `k=6` (relation-only): ORTH `0.809`, BLOCK `0.965`, CYC `0.051`,
IRM `0.003`, NEST `0.002` — a clean gap between `{ORTH, BLOCK}` and `{CYC, IRM, NEST}`
(gaps `≥0.76`), which is dial_72's pays/plateau split, not the task's labels.
Mean chain lengths at `k=6`: BLOCK `3.18`, ORTH `1.45`, NEST `1.20`, IRM `1.11`,
CYC `1.09` — traced NEST/CYC overlap traceless IRM; chain separation is the BLOCK
small-alphabet confound (also visible in v1 at `k=6`: BLOCK `3.18` vs all others `~1.45`).

## §3. VERDICT

**SPLIT.** Emergence as *stabilization* holds on the S-refined bond poset: the estimator
determines family with probability rising `0.69 → 0.79` (relation-only) in `k`, bootstrap
std `~0.001` at full sample, curve flat from `N*=500–1000` — the sprinkling-density
analogue is cheap and intrinsic. Emergence as specified fails on both counts: (1) the
`K_X`-cell poset is *exactly* family-blind (identical 884-atom posets), so no order
statistic over unsplit cells can discriminate or estimate anything family-specific —
the bond poset must carry `S` to be a poset *of bonds*; (2) even with `S`, the
relation signal discriminates dial_72's pays/plateau split `{ORTH, BLOCK} | {CYC, IRM,
NEST}`, misaligned with the task's traced/traceless labels at every `k` — the
dimension proxy predicts *consumer closure*, not the traced/traceless regime, and
BLOCK (task-traced) sits with ORTH in the closed arm. The causal-set analogue survives
only in the weakened form: *the S-refined bond poset has an intrinsic, cheaply-estimable
order-type frequency profile that separates exactly the families the bitmap/type consumer
closes.* It does not define `T` as an order statistic over cells, and its "dimension"
is not the poly/exponential regime bit as labeled.

## §4. EXACT RESIDUAL (READY FOR NEXT TURN)

**Exact residuals:** v1 determination `0.6000` all `k` (=`0.6` base rate, 30000/50000
traced-tuple majority); v2 relation determination `0.6945, 0.7282, 0.7569, 0.7792,
0.7942` at `k=2..6`; exclusivity relation at `k=6`: `0.8087, 0.9645, 0.0507, 0.0027,
0.0021` (ORTH, BLOCK, CYC, IRM_L1, NEST); `N* = 500–1000`; atom splits at `m=8`: ORTH
`562/562`, CYC `2142/562`, IRM `4218/562`, NEST `5066/562`, BLOCK `8/8`.

**Next-turn question:** is the `{ORTH, BLOCK} | {CYC, IRM, NEST}` exclusivity split
exactly the dial_69 `pat4`-closure split (i.e. does pat4-sufficiency, dial_72's open
question, coincide with zero S-splitting inside pat4 cells) — so the bond poset's
order statistics separate families iff they are pat4-closed — and does the estimator
survive the odd orders / `m=10` (dial_73's ORTH `m=10` split `3.1e-5`) on the same
families, or does ORTH leave the closed arm and take the dimension proxy with it?

## §Receipts

- **Build: NONE** (records + Python only; no Lean edits; no build slot).
- **Scripts (temp, uncommitted):** `C:\Users\Admin\AppData\Local\Temp\opencode\dial74\d74.py` → `d74_results.json` (cell-poset campaign, incl. `n=16` ORTH control), `d74b.py` → `d74b_results.json` (S-refined campaign + curves/bootstraps).
- **HEAD:** start `cd3e9bb4`. Committed file: `papers/loop_settlement_dial_74.md` only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.
