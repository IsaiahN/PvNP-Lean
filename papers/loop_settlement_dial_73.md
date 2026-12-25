# Loop settlement_dial_73: UNIT-LADDER REMAINDER CHAINING — DOES THE LOCKSTEP SURVIVE UNIT/HALF-ORDER STEPS? (EXACT GROUND TEST, `n = 8, 16`; ORTH `H_{2^k}` PRIMARY, BLOCK + IRM_L1 CONTROLS; ORDERS `m = 2..8` FULL, `9,10` AT `n = 8`). Verdict: **SPLIT — ON THE PRIMARY ORTH ARM THE UNIT CHAIN BREAKS EXACTLY AS THE EVEN CHAIN DID: PRECISION `0` AT EVERY UNIT LINK `3→4 … 7→8` (`n=16`), AND AT EVERY OTHER TESTED STEP SIZE (`σ = 2`, doubling, step `m−1`, step `m−2`: the 4-way counts are *identical* across step sizes, so step size is empirically irrelevant). BLOCK BREAKS AT EVERY LINK (PRECISION `0`, REMAINDER EMPTY AT ALL ORDERS). IRM_L1 SHOWS PARTIAL RE-ENTRY AT EVEN→ODD LINKS ONLY (PRECISION `928934/955200 ≈ 0.973` AT `4→5`, `285344127/285699088 ≈ 0.999` AT `6→7`, `n=16`) BUT WITH RECALL `< 1` (`0.33`/`0.89`), PRECISION `0` AT EVERY ODD→EVEN LINK, AND RECALL `0` AT `2→3` — A PARITY OSCILLATION, NOT A CHAIN: NO LINK IS TRUE AT ANY `σ` FOR ANY FAMILY. CONSUMED DISTINCTIONS *DO* REFINE LOWER-ORDER CONSUMED DISTINCTIONS (`83%` AT `m=8` REFINE AN `(m−1)`-DISTINCTION, `90%` AN `(m−3)`-ONE, CORE SCOPE), BUT THE DISCARDED REMAINDER IS EMPTY ON ORTH/BLOCK, SO THE REFINEMENT SOURCES ARE ALREADY-CONSUMED DISTINCTIONS, NOT DISCARDED ONES — REFINEMENT OF CONSUMED ≠ REMAINDER CHAINING.**

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object (Tier B governs
settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned but carried open).
**Python-first** per user rule. **Records + Python only**; scripts in temp
(`C:\Users\Admin\AppData\Local\Temp\opencode\dial73\`, **uncommitted**). **No Lean edits,
no build slot.** **No P=NP/P!=NP claim**, no TC0 lower-bound claim.

HEAD check: start **`62365f86`** (`papers: settlement dial_72 — general n-way pattern consumer …`).
This room commits only `papers/loop_settlement_dial_73.md`.

## Scope and evidence stamps (matching `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| Exact order-`m` moment numerators `S` for **every** nondecreasing tuple at `m∈{2..8}` (`n=16`: full `490314` tuples at `m=8`) and `m∈{2..10}` (`n=8`), `n=8,16`; budgets `B_T/B_X`; consumer errors (T/X max spread/deviation, full-enumeration, not sampled) | **Python exact computation** (moments via monomial-Gram contraction `A_k^T A_{m−k}` over the full `2^n` ground, float64 with all intermediate integers `< 2^53` so products/sums exact; every order asserted tuple-by-tuple against dial_72's `exact_S` on samples in-run) |
| Lockstep 4-way counts `(A,B,C,D)`, recall/precision at **unit** (`E1(t)=sort(t+(t0,))`), step-2, doubling (`sort(t+t)`), step-`m−1`/`m−2` (`add k` t0-copies) links | **Python exact computation** of dial_72's decomposition (same `K_T`/`K_X` definitions, same group counting) on the enumerated tuple sets |
| CTW-window links `w∈{2,4}` (tuples with support spread `≤ w−1`, grouped by window start; images stay in-window) | **Python exact computation** on the stated windowed tuple subsets |
| Refinement-source fractions (input pairs at order `m` vs `(m−1)`/`(m−3)` projections) | **Python exact computation on core scope** (alphabet `{0..5}` for ORTH/IRM_L1 at `n=16`; full alphabet for BLOCK, `n_idx=5`); every pair checked exactly |
| Verdict SPLIT + unit-chain BREAKS on ORTH/BLOCK | **scoped negative** for the tested families/generators/orders only; not a universal circuit or budget lower bound |
| Family generators, `K_T`/`K_X`/`S` definitions | **verbatim dial_72** (`d72.build_families`, `key_arrays`, `exact_S` — imported, not re-implemented); calibration: even-order `B_T/B_X` and lockstep denominators reproduce dial_72 exactly (ORTH `n=16`: `B_T/B_X` `2/2, 6/9, 14/93, 30/2519` at `m=2,4,6,8`; `4→6: 0/10192`, `6→8: 0/181540` at `n=8`; T-spread `1.9e-6` at `m=8`) |

```
DECIDES:     dial_72 refuted only the EVEN-order lockstep (2→4→6→8→16, precision 0 at
             links). User hypothesis (dial_73): the remainder chain might survive a
             UNIT ladder (m=2,3,4,...,16 by 1) or a HALF ladder (2^k → 3·2^{k-1} →
             2^{k+1} windows): remainder_m promotes to consumed_{m+1} at unit steps
             even where it failed at even steps.
             GROUND RESULT (exact 2^n, n=8/16, ORTH/BLOCK/IRM_L1, m=2..8 full, 9-10 at n=8):
               - ORTH: UNIT CHAIN BREAKS AT EVERY LINK. Precision EXACTLY 0 at
                 3→4 (0/12600), 4→5 (0/955200), 5→6 (0/25006290), 6→7
                 (0/285699088), 7→8 (0/2305777902) at n=16; same shape at n=8
                 (0/588, 0/10192, 0/41868, 0/181540, 0/529283). The ONLY nonzero
                 unit precision on ORTH is 8→9 at n=8: 784/1534008 ≈ 5e-4 with
                 recall 784/784 (recall-only re-entry, dial_72's 8→16 pattern).
                 D_m = 0 at all m ≤ 7 (type consumer already exact), so every
                 new distinction appears ex nihilo — at unit steps too.
               - STEP SIZE IS EMPIRICALLY IRRELEVANT: for every source order m,
                 (A,B,C,D) are IDENTICAL across unit1 / step2 / doubling /
                 add(m-1) / add(m-2) expansions (e.g. ORTH n=16 m=4: 0/955200 at
                 4→5, 4→6, 4→8, 4→7 alike). The image K_X-equivalence on source
                 tuples coincides for all tested expansions; ex-nihilo is not a
                 step-size artefact. The half ladder (2,3,4,6,8) inherits the
                 same zeros link-by-link; doubling (2→4→8) likewise.
               - BLOCK: BREAKS AT EVERY LINK (precision 0 at all unit/step2/dbl
                 links, D_m = 0 at every order — BLOCK pays by type everywhere,
                 T-spread exactly 0 at all m, so the remainder is always empty
                 while K_X distinctions grow: pure ex-nihilo).
               - IRM_L1: PARTIAL RE-ENTRY, PARITY-OSCILLATING. Even→odd unit
                 links: 4→5 prec 928934/955200≈0.973 rec 0.333; 6→7 prec
                 285344127/285699088≈0.999 rec 0.885 (n=16); 8→9 prec
                 1519026/1534008≈0.990 rec 0.938 (n=8). Odd→even links: prec 0
                 (D_odd = 0: K_T is S-exact at every odd order for IRM).
                 2→3: recall 0/5336 (m=2 remainder never re-enters). NO link is
                 TRUE (recall=precision=1) at any σ for any family. The high
                 IRM precision is σ-independent (identical at step2/dbl) and
                 alternates with 0 — a parity oscillation, not a unit chain.
               - WINDOWS (CTW w=2,4): w=2 KILLS the IRM partial chaining
                 entirely (prec 0 at 4→5, 6→7: within a 2-window D_m=0); w=4
                 retains a diluted version (4→5: 353/476≈0.74; 6→7:
                 2245/2641≈0.85, n=16). ORTH/BLOCK windows: prec 0 at every
                 link, both widths. The discarded window residue does NOT chain
                 as a unit at w=2 on any family.
               - REFINEMENT SOURCES (core, exact pairs): consumed distinctions DO
                 refine lower consumed distinctions — at m=8, 47485/56964≈83%
                 refine some (m−1) distinction, 51210/56964≈90% an (m−3) one
                 (ORTH/IRM core; BLOCK full: 79%/86%). But on ORTH/BLOCK the
                 discarded remainder D_m is EMPTY, so the refinement sources
                 are already-consumed (K_T/K_X) distinctions, not discarded
                 ones. Refinement of CONSUMED holds (~83–90%); chaining of the
                 DISCARDED remainder has precision 0. The two must not be
                 conflated — this is the sharpest new distinction of dial_73.
               - BUDGET: B_T(n=16, ORTH) = 2,6,6,14,14,30,30 at m=2..8 (doubling
                 every +2 in m; n-independent = partition-count bounded, but
                 exponential in m); B_X = 2,4,9,25,93,457,2519. Cumulative
                 B_σ(8): unit 3109, even 2623, half 2627, doubling 2530 — all
                 Θ(B_X(8)), ladder-independent. T-error is 0 iff m odd or m≤6:
                 unit ladder is poly-B(n)-exact at 3,5,7,9 but B_T doubles per
                 +2 orders and B_X is exponential in m at every order; even
                 m≥8 splits (1.9e-6 at 8, 3.1e-5 at 10, n=8). NO σ gives
                 poly-in-m budget with error → 0; in n-scaling the odd orders
                 are B_T-exact but B_T's m-growth is untouched by σ.
HOURS:       1 exact Python campaign (1 script + dump, ~2.5 min CPU); no Lean.
PRIOR CASE:  dial_72 (even lockstep breaks, precision 0 at 4→6/6→8; XOR bitmap
             exact all orders on ORTH; BLOCK pays by type; CYC/IRM/NEST plateau);
             banked_nway_lockstep (type poly + fine exponential at every EVEN
             order; remainder re-enters claim — now tested at unit steps).
ANALOGUE:    Walsh/monomial transform; partition-type reading; the bitmap as
             dial_69's 8-way refinement raised to a general consumer.
LIMIT:       exact enumeration scoped to n=8,16, tested generators, m≤10 (m≤8 at
             n=16); refinement-source pairs on core alphabet (0..5) for
             ORTH/IRM_L1; family generators are dial_72's reconstructions. Does
             not rule out untested consumers (problem-matched intake per family),
             untested orders >10/16, or non-test families.
```

---

## §1. DEFINITIONS (VERBATIM DIAL_72, UNIT-STEP EXTENSION)

Consumer `C_m`, level T: predict `S(a)` by mean of `S` over `(partition type, whole-xor parity bit)` cell (`K_T`), `B_T` = #cells. Level X: `(partition type, full even-submask xor pattern)` (`K_X`), `B_X` = #cells. Remainder `D_m` = same-`K_T` pairs with `S` different (4-way counts `A` sameS/sameImg, `B` sameS/diffImg, `C` diffS/sameImg, `D` diffS/diffImg; recall `D/(C+D)`, precision `D/(B+D)`, TRUE iff `B=C=0`). Expansions (all canonical sorted): unit `E1(t)=sort(t+(t0,))`, step-2 `sort(t+(t0,t0))`, doubling `sort(t+t)`, window-steps `add k` t0-copies for `k=m−1, m−2`, half-ladder subsequence `2,3,4,6,8` (links `2→3, 3→4, 4→6, 6→8`).

## §2. TABLES

### Table 1 — ORTH, budget vs error (full enumeration; `n=16`, `m=2..8`)

| `m` | `B_T` | `B_X` | T split cells | T max spread | X max dev |
|---|---|---|---|---|---|
| 2 | 2 | 2 | 0/2 | 0 | 0 |
| 3 | 6 | 4 | 0/6 | 0 | 0 |
| 4 | 6 | 9 | 0/6 | 0 | 0 |
| 5 | 14 | 25 | 0/14 | 0 | 0 |
| 6 | 14 | 93 | 0/14 | 0 | 0 |
| 7 | 30 | 457 | 0/30 | 0 | 0 |
| 8 | 30 | 2519 | 3/30 | 1.907e-06 | 0 |

`n=8` adds `m=9: B_T/B_X 58/1347, T-spread 0; m=10: 50/2938, T-spread 3.052e-05`.
X-level error is **exactly 0 at every order** (bitmap = game, as dial_72). T is
exact iff `m` odd or `m≤6`; even `m≥8` splits. `B_T` doubles every `+2` in `m`
(2,6,14,30,58 at `m=2,3,5,7,9`): exponential in `m` under every `σ`.

### Table 2 — Unit-ladder lockstep (precision / recall; `n=16`)

| Link | ORTH | BLOCK | IRM_L1 |
|---|---|---|---|
| 2→3 | vac / vac | vac / vac | rec `0/5336`, prec vac |
| 3→4 | prec `0/12600` | `0/60` | `0/12600` |
| 4→5 | `0/955200` | `0/400` | prec `928934/955200≈0.973`, rec `0.333` |
| 5→6 | `0/25006290` | `0/679` | `0/25006290` |
| 6→7 | `0/285699088` | `0/2507` | prec `285344127/285699088≈0.999`, rec `0.885` |
| 7→8 | `0/2305777902` | `0/3491` | `0/2305777902` |

`n=8` unit links: ORTH `0/588, 0/10192, 0/41868, 0/181540, 0/529283`, then
`8→9` rec `784/784` prec `784/1534008≈5e-4`, `9→10 0/3395969`; IRM
`4→5 9038/10192≈0.887`, `6→7 175757/181540≈0.968`, `8→9 1519026/1534008≈0.990`.
At step-2/doubling/`add(m−1)`/`add(m−2)` the `(A,B,C,D)` counts are **identical**
to the unit links at every source order (empirical expansion-independence on
tested scope) — e.g. ORTH `4→5/6/7/8` all `0/955200`, IRM `6→7/8/10` all
`285344127/285699088`. No link is TRUE for any family at any `σ` (except vacuous `2→3`).

### Table 3 — CTW windows `w=2,4` (unit links, pooled by window start; `n=16`)

| Link | ORTH w2/w4 | BLOCK w2/w4 | IRM_L1 w2/w4 |
|---|---|---|---|
| 4→5 | `0/15` / `0/476` | `0/4` / `0/80` | `0/15` / `353/476≈0.74` |
| 6→7 | `0/30` / `0/2641` | `0/8` / `0/430` | `0/30` / `2245/2641≈0.85` |

At `w=2` the IRM partial chaining vanishes (window remainder `D_m=0`); the
discarded window residue does not chain as a unit at `w=2` on any family.

### Table 4 — Refinement sources (core exact pairs; fraction of order-`m` input pairs refining an `(m−1)` / `(m−3)` input pair)

| `m` | ORTH/IRM pairs | src `(m−1)` | src `(m−3)` | BLOCK pairs | src `(m−1)` | src `(m−3)` |
|---|---|---|---|---|---|---|
| 4 | 1425 | 750 (0.53) | — | 400 | 200 (0.50) | — |
| 5 | 3304 | 3038 (0.92) | — | 679 | 608 (0.90) | — |
| 6 | 12435 | 9374 (0.75) | 8139 (0.65) | 2507 | 1698 (0.68) | 1598 (0.64) |
| 7 | 23878 | 21912 (0.92) | 23032 (0.96) | 3491 | 3240 (0.93) | 3372 (0.97) |
| 8 | 56964 | 47485 (0.83) | 51210 (0.90) | 8134 | 6395 (0.79) | 6963 (0.86) |
| 3 | 150 | 0 (0.0) | 0 | 60 | 0 | 0 |

(ORTH/IRM share `K_T/K_X` pair structure on the same 16-alphabet, hence identical
source counts; BLOCK on its 5-alphabet, full scope.)

### Table 5 — Budget accounting per ladder `σ` (`B_σ(m)` = cumulative `B_X` to order `m`, `n=16` ORTH)

| Ladder | Orders to 8 | cum `B_X` | cum `B_T` | T-error at 8 |
|---|---|---|---|---|
| unit `σ=1` | 2..8 | 3109 | 102 | 1.907e-06 |
| even `σ=2` | 2,4,6,8 | 2623 | 52 | 1.907e-06 |
| half | 2,3,4,6,8 | 2627 | 58 | 1.907e-06 |
| doubling | 2,4,8 | 2530 | 38 | 1.907e-06 |

Cumulative budgets are `Θ(B_X(8))` under every `σ`; per-order T-error depends
only on `m`, not on the ladder. No `σ` yields poly-in-`m` budget with error
`→ 0` (B_T doubling per +2 orders at all parities; B_X exponential everywhere).

## §3. VERDICT

**SPLIT.** (1) On the primary Walsh-matched arm (ORTH) and the BLOCK control,
the unit/half lockstep **STILL BREAKS at every tested step size**: unit
precision is exactly 0 at every non-vacuous link (n=16, m=3..8), and the
expansion-independence finding (identical 4-way counts for `σ∈{1,2,doubling,
m−1,m−2}`) shows ex-nihilo is not a step-size artefact — dial_72's refutation
extends from even orders to the full unit ladder on these families. The
decisive number is **max over σ of unit-link precision = 0 exactly on ORTH
(n=16) and BLOCK** (5e-4 recall-only at ORTH `8→9`, n=8). (2) IRM_L1 is the
split arm: even→odd precision ≈0.97–0.999 (max over σ at unit links, value
`285344127/285699088` at `6→7`, n=16) but odd→even precision 0, recall <1,
`2→3` recall 0, and no TRUE link at any σ — partial re-entry with parity
oscillation, not a chain; it vanishes at CTW width `w=2`. (3) New positive
structure: consumed distinctions refine lower consumed distinctions at
83–90% (m=8) — refinement of the *consumed* holds at unit steps while
chaining of the *discarded* has precision 0, because `D_m=∅` on ORTH/BLOCK.
The lockstep's remainder identity fails at unit steps for the same reason it
failed at even steps: the next order's distinctions are refinements of what
was already consumed, not promotions of what was discarded. (4) Budget: no
`σ` gives poly-in-`m` budget with error → 0 on any family.

## §4. EXACT RESIDUAL (READY FOR NEXT TURN)

**Exact residuals:** ORTH unit precision `0/12600, 0/955200, 0/25006290,
0/285699088, 0/2305777902` (n=16); `8→9` (n=8) recall `784/784`, precision
`784/1534008`; IRM `6→7` precision `285344127/285699088`, recall
`285344127/322487449`; T-spread ORTH `1.907e-06` (m=8), `3.052e-05` (m=10,
n=8), X max dev exactly 0 at all orders/families except IRM (X-spread =
T-spread: bitmap does not close IRM, dial_72 plateau confirmed at unit orders).

**Next-turn question:** is the expansion-independence (identical 4-way counts
across `σ`) a theorem — i.e. does image `K_X`-equivalence coincide for all
`add-k` expansions because even-submask patterns of `sort(t+(t0,)*k)` determine
and are determined by the pattern of `t` — and does the IRM even→odd
near-chaining (precision →1 as m grows: 0.973 → 0.999 → 0.990) converge to a
true chain in the limit, with the odd→even zero links as the sole obstruction;
and is `D_m=0` at odd `m` for IRM_L1 a consequence of the `(n/2+1)`-subset
parity (odd subset size ⇒ odd-order moments are `K_T`-determined)?

## §Receipts

- **Build: NONE** (records + Python only; no Lean edits; no build slot).
- **Scripts (temp, uncommitted):** `C:\Users\Admin\AppData\Local\Temp\opencode\dial73\d73.py` → `d73_results.json` (full campaign: orders × families × links × windows × refinement sources), `dump73.py` (table extraction).
- **HEAD:** start `62365f86`. Committed file: `papers/loop_settlement_dial_73.md` only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.
