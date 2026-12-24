# Loop settlement_dial_68: TENSOR-NETWORK EXACT CONTRACTION OF THE HYPERPLANE ARRANGEMENT (ANTI-SUMMARY ANALOGUE, PYTHON-FIRST EXACT GROUND TEST, `n = 8, 10, 12, 14`). Verdict: **SPLIT — CONTRACTION PAYS ON 4/6 FAMILIES, FAILS 2^{Θ(n)} ON `ORTH` + `IRM_L1`** — exact cell contraction is exact by construction (`P` matches brute force to all digits on all 24 instances) but its cost splits sharply by locality: **local/count-structured families pay poly** (`CYC_MAJ`, `CYC_OR`: layer-input treewidth `4` constant in `n`, min bond `D ≤ 8` constant; `BLOCK`, `NEST`: layer-2 cell count `4–16` poly, weighted rank `≤ 6`), while **dense families fail doubly** (`ORTH`: input-graph treewidth `n−1` exact, layer-1 bisection rank `5 → 26 → 64 → 128 = 2^{n/2}`, min bond `4 → 16 → 32 → 64 = 2^{Θ(n)}`, fixed-`D=8` error `Θ(1)` `0.017 → 0.165 → 0.119`; `IRM_L1`: layer-2 treewidth `n−1` exact, layer-2 min bond `8 → 16 → 32 → 64 = 2^{Θ(n)}`). The `ORTH` truncation failure **is** dial_67's Wall A (delocalized parity characters, flat singular spectrum to `2^{n/2}`); the `IRM_L1` failure is a **different wall** (dense random overlap, no parity structure). Truncation **pays `CYC_OR`** (min bond `4`) where all moment methods fail dial_65 Wall B — so TN truncation is not Wall B.

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object (Tier B governs
settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned but carried open).
**Python-first** per user rule. **Records + Python only**; scripts in temp
(`C:\Users\Admin\AppData\Local\Temp\opencode\dial68\`, **uncommitted**). **No Lean edits,
no build slot.** **No P=NP/P!=NP claim**, no TC0 lower-bound claim.

HEAD check: start **`8a9edee9`** (`mint_32: wire CorrectedPointwise (universal W0) through CAPP …`).
This room commits only `papers/loop_settlement_dial_68.md`.

## Scope and evidence stamps (matching `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| Exact layer-1/2 sign-cell enumerations, exact cell-contraction `P[C(x)=1]`, exact tensor spectra/ranks, treewidth bounds at `n = 8, 10, 12, 14` | **Python exact computation** (full `2^n` enumeration; cell contraction verified digit-for-digit vs brute force on all 24 instances), not a Lean kernel proof |
| Treewidth upper bounds (min-fill/min-degree), max-clique lower bounds, layerwise frontier | **Python exact computation** of the stated heuristics + exact clique bound; exact treewidth where fill = degree = clique bound |
| Bond-truncation errors (bisection-SVD, `D ∈ {1…128}`) | **Python exact computation** of the stated truncation protocol only (`n = 8..14`); no asymptotic theorem |
| Verdict SPLIT / pays-vs-fails | **scoped negative** for the two failing families and the tested generators only; does not rule out untested TN orders (e.g. count-compressed top gate, PEPS with non-bisecting splits) |

```
DECIDES:     every failed dial so far summarized the depth-3 hyperplane arrangement
             statistically (moments, marginals, Gaussian ensembles, distillation).
             Tensor networks do the opposite: keep the arrangement geometry EXACT and
             CONTRACT it (cell decomposition / treewidth-ordered contraction), never
             summarizing. Does an exact tensor-network contraction of the arrangement
             exist at poly cost (T candidate) for the death families, or is the exact
             cost 2^{Theta(n)} (true wall, confirming C8)?
             GROUND RESULT (exact 2^n, n=8..14, 6 families):
               - CONTRACTION IS EXACT BY CONSTRUCTION: sum over layer-1 (resp. layer-2)
                 sign cells weighted by exact cell counts reproduces brute-force P to
                 all digits on all 24 instances (assertion-checked in-run).
               - CELLS BLOW UP 2^{Theta(n)} at layer 1 for every family
                 (CYC_MAJ 96->3308, CYC_OR 46->842, ORTH 129->7648, IRM_L1/BLOCK/NEST
                 = 2^n exactly since W1 = I). At layer 2 the count stratum PAYS:
                 BLOCK 4->16, NEST 9->15 (poly), others 2^{Theta(n)}.
               - LOCALITY TREEWIDTH (per-layer input graph; full primal incl. dense
                 symmetric top Maj is n-1 for every family by the top clique alone):
                 CYC = 4 constant, BLOCK-L2 = 2, I-L1 = 0; ORTH = n-1, IRM_L1-L2 = n-1,
                 NEST-L2 = n-1 (all exact: fill = degree = clique bound).
               - BISECTION BOND: ORTH layer-1 tensor rank 5->26->64->128 = 2^{n/2}
                 full; min scalar bond D(n) 4->16->32->64 = 2^{Theta(n)}.
                 IRM_L1 layer-2 min bond 8->16->32->64 = 2^{Theta(n)}.
                 CYC_MAJ/CYC_OR min bond <= 8 constant; BLOCK/NEST weighted rank <= 6.
               - TRUNCATION IS NOT WALL B: CYC_OR pays under truncation (D<=4,
                 error ~1e-5 at D=8) where Sheppard/moment propagation fails Theta(1).
                 TRUNCATION IS WALL A ON ORTH: fixed D=8 error 0.017->0.165->0.119
                 Theta(1), flat spectrum to the full 2^{n/2} - the delocalized
                 GF(2)^k parity characters of dial_67.
               - IRM_L1 FAILURE IS A DIFFERENT WALL: dense random overlap
                 (tw = n-1) with no parity-class structure -> two distinct TN walls.
HOURS:       1 exact Python campaign (3 scripts, 24 instances, seconds); no Lean.
PRIOR CASE:  dial_65 (F1-F6 white-box sweep; Wall A lattice gap, Wall B Layer-2
             Gaussian closure); dial_66 (lattice proxy pays 6/7, ORTH 0.047->0.029,
             distillation fails BLOCK Theta(1)); dial_67 (RM(1,k) enumerator exact but
             correction NON-SMOOTH PARITY: off-class moments 0, on-class spread 3/64).
ANALOGUE:    tensor networks / transfer matrices / exact contraction from statistical
             mechanics (keep geometry exact, contract by treewidth); hyperplane
             arrangement cell decomposition; SVD bond truncation.
LIMIT:       exact enumeration at n=8..14 only; scoped to 6 tested families and the
             bisecting-SVD + layerwise contraction protocols. Does not rule out
             count-compressed-top TN orders, non-bisecting splits, or untested families.
```

---

## §1. TEST INSTANCES (DEPTH-3 `THR ∘ THR ∘ THR`, `±1` ENCODING, ZERO-TIE ASSERTED)

Depth-3 circuits rebuilt verbatim from the dial_65 (`ORTH`, `CYC_MAJ`, `CYC_OR`, `IRM`)
and dial_66 (`IRM_L1`, `BLOCK`, `NEST`) generators, seed 0 (odd-integer pre-activations,
zero ties asserted in-run on all `2^n` inputs). Exact grounds cross-validated digit-for-digit against dial_65/66 tables (e.g. `IRM_L1 0.44531`, `CYC_MAJ 0.39453`, `ORTH 0.25000`, `NEST 0.36328`).

| Family | Layer 1 | Layer 2 | Top | Exact ground (`n = 8, 10, 12, 14`) |
|---|---|---|---|---|
| `IRM_L1` | `I` | random `(n/2+1)`-subsets | Maj | `0.44531, 0.28223, 0.46704, 0.30176` |
| `CYC_MAJ` | cyclic Maj `s=3` | cyclic Maj `s=3` | Maj | `0.39453, 0.41602, 0.43115, 0.43970` |
| `CYC_OR` | cyclic OR `s=3` | cyclic 3-AND `s=3` | Maj | `0.73047, 0.79395, 0.80249, 0.82819` |
| `ORTH` | Sylvester/Paley Hadamard | cyclic Maj `s=n/2+1` | Maj | `0.25000, 0.32715, 0.22119, 0.31879` |
| `BLOCK` | `I` | block-Maj `s=3`, `nb=⌊n/3⌋` | Maj | `0.25000, 0.50000, 0.31250, 0.37500` |
| `NEST` | `I` | nested thresholds | Maj | `0.36328, 0.37695, 0.38721, 0.39526` |

**Sanity (contraction is exact by construction):** for every instance, `Σ_cells count(cell)·E[y|cell]/2^n` equals the brute-force `P[C(x)=1]` to `< 10^{-12}` (assertion-checked; exact cell counts reproduced from `2^n` enumeration).

---

## §2. EXACT COMPARISON TABLES

### Table 1 — Exact sign-cell counts (growth test)

| Family | cells L1 `n=8,10,12,14` | cells L2 | `cells L1 / 2^n` (`n=14`) | Growth |
|---|---|---|---|---|
| `IRM_L1` | `256, 1024, 4096, 16384` | `102, 255, 1020, 3201` | `1.00` | **`2^n` exactly** (`W1 = I`) |
| `BLOCK` | `256, 1024, 4096, 16384` | **`4, 8, 16, 16`** | `1.00` | L1 `2^n`; **L2 poly** |
| `NEST` | `256, 1024, 4096, 16384` | **`9, 11, 13, 15`** | `1.00` | L1 `2^n`; **L2 poly `= n+1`** |
| `CYC_MAJ` | `96, 334, 1046, 3308` | `64, 184, 566, 1614` | `0.20` | `2^{Θ(n)}` (`~2^{0.83n}`) |
| `CYC_OR` | `46, 122, 324, 842` | `46, 122, 324, 842` | `0.05` | `2^{Θ(n)}` (`~2^{0.79n}`) |
| `ORTH` | `129, 784, 1015, 7648` | `50, 179, 248, 1162` | `0.47` | `2^{Θ(n)}` (`~2^{0.92n}`) |

Reading: **no family has poly layer-1 cells** — the arrangement is genuinely `2^{Θ(n)}` everywhere at L1. The count stratum (`BLOCK`/`NEST`, layer-2 cells `≤ 16`) is the only poly cell decomposition, and it is exactly the known count-measurable escape.

### Table 2 — Treewidth (per-layer input graph; exact where fill = degree = clique bound)

| Family | L1 input tw | L2 input tw | Full primal tw (min-fill) | Layerwise frontier |
|---|---|---|---|
| `IRM_L1` | `0` (`I`) | **`n−1` exact** (`8→14`: `7,9,11,13` via `n−1`) | `12, 15, 19, 22` | `13, 17, 21, 24` |
| `CYC_MAJ` | **`4` const** | **`4` const** | `11, 15, 17, 21` | `10, 12, 14, 16` |
| `CYC_OR` | **`4` const** | **`4` const** | `11, 15, 17, 21` | `10, 12, 14, 16` |
| `ORTH` | **`n−1` exact** | **`n−1` exact** | `15, 18, 23, 26` | `15, 18, 23, 26` |
| `BLOCK` | `0` | **`2` const** | `8, 10, 12, 14` | `8, 10, 12, 14` |
| `NEST` | `0` | `n−1` exact | `15, 19, 23, 27` | `15, 19, 23, 27` |

Reading: locality treewidth is **constant** for `CYC_*`/`BLOCK` (bandwidth `3` — a genuine 1D transfer-matrix/TN pays) and **`n−1` exact** for the dense layers. The full-primal width is `Θ(n)` for all families because the dense **symmetric** top Maj gate alone is an `(n+1)`-clique — treewidth alone cannot see the Maj's count-compression; that compression is precisely the exchangeability stratum.

### Table 3 — Bond truncation (bisection SVD; `|P_D − P_exact|`, min `D(n)` with error `< 0.01`)

| Family (tensor) | rank `n=8,10,12,14` | min `D(n)` (`<0.01`) | error `D=8` | error `D=32` | Scaling |
|---|---|---|---|---|---|
| `ORTH` L1 | **`5, 26, 64, 128` (`= 2^{n/2}` full)** | **`4, 16, 32, 64`** | `~0, 0.017, 0.165, 0.119` | `—, ~0, 0.0036, 0.0269` | **`2^{Θ(n)}`** |
| `IRM_L1` L2 | `16, 28, 62, 127` | **`8, 16, 32, 64`** | `~0, 0.017, 0.039, 0.068` | `—, ~0, 0.0006, 0.0009` | **`2^{Θ(n)}`** |
| `CYC_MAJ` L1 | `13, 14, 16, 16` | `4, 8, 8, 8` | `0.0003, 0.0043, 0.0026, 0.0048` | `~0` all | **constant `≤ 8`** |
| `CYC_OR` L1 | `9, 9, 9, 9` | `1, 4, 4, 4` | `0.0002, 4e-6, 9e-7, 1e-5` | `~0` all | **constant `≤ 4`** |
| `IRM_L1` L1 (`W1=I`) | `1` | `1` | `~0` all | `~0` | exact rank-1 (uniform counts) |
| `BLOCK` L2 (weighted rank) | `4, 8, 16, 16` | `2, 8, 16, 16` | `~0` all | `~0` | `≤ 16` |
| `NEST` L2 (weighted rank) | `2` | `2` | `~0` all | `~0` | constant |

Reading: bond dimension must grow as **`2^{Θ(n)}` on `ORTH` and `IRM_L1`** (doubling per `+2` in `n`), and is **constant/poly** on the local/count families. `ORTH`'s spectrum is flat to the full `2^{n/2}` — no low-rank structure to truncate into.

### Table 4 — Head-to-head vs dial_66/67 residuals

| Probe | `ORTH` | `CYC_OR` | `BLOCK` |
|---|---|---|---|
| dial_66 sphere proxy | `0.095 → 0.029` (Wall A) | `≤ 0.054` (pays) | `≤ 0.003` (pays) |
| dial_65/66 Sheppard moments | `0.097 → 0.031` (Wall A) | `0.221 → 0.270` (Wall B) | `0.18 → 0.069` (Wall B) |
| dial_67 enumerator correction | `L∞` `11/256 → 21/512` (only `1/22`) | — | — |
| **dial_68 bond truncation** (`D=8`) | **`0.017 → 0.119` `Θ(1)` (Wall A)** | **`~10^{-5}` (pays)** | **`~0` (pays)** |

---

## §3. VERDICT — SPLIT (PAYS `CYC_MAJ`/`CYC_OR`/`BLOCK`/`NEST`; FAILS `ORTH`/`IRM_L1`)

1. **Exact contraction exists but its cost is the wall.** Cell contraction reproduces `P` exactly on all 24 instances (sanity asserted), confirming the anti-summary premise — but the exact cell count is `2^{Θ(n)}` at layer 1 for every family, the dense-layer treewidth is `n−1` exact, and the bisection rank of the `ORTH`/`IRM_L1` tensors is `2^{n/2}`. Contracting exactly *is* pricing the `2^{Θ(n)}` state; there is no free exact TN.
2. **TN truncation pays exactly where statistics paid, and one place more.** `CYC_*` (constant tw/bond), `BLOCK`/`NEST` (poly cells, weighted rank `≤ 16`) — the locality/count-measurable stratum already known. **New:** `CYC_OR` pays under TN truncation (min bond `≤ 4`) while every moment/Gaussian method fails it at `Θ(1)` (dial_65 Wall B) — truncation is *not* Wall B, because the SVD bond keeps the exact arrangement geometry at `D = 4`–`8` instead of closing the Layer-2 pre-activation as Gaussian.
3. **Truncation failure on `ORTH` IS Wall A.** Fixed-`D` error stays `Θ(1)` and the singular spectrum is flat to `2^{n/2}`: the delocalized `GF(2)^k` parity characters of dial_67 (off-class moments exactly `0`, on-class spread `3/64`) have support across every bisection, so no low-rank bond separates them. A bond that *does* resolve Wall A must carry the parity characters explicitly — the `2^{Θ(k)}` character table of dial_67's residual question, not a smooth tensor term.
4. **`IRM_L1` failure is a different wall** (dense random overlap: `tw = n−1`, min bond `2^{Θ(n)}`, no parity structure) — so exact TN contraction has (at least) two distinct exponential mechanisms, both confirming **C8** for the general circuit: the exact state is `2^{Θ(n)}`, whether by parity delocalization or by dense unstructured overlap.

## §4. EXACT RESIDUAL (READY FOR NEXT TURN)

**Exact residuals:** `ORTH` layer-1 rank `5, 26, 64, 128` with min scalar bond `4, 16, 32, 64` (error `< 0.01`); `IRM_L1` layer-2 min bond `8, 16, 32, 64`; `CYC_MAJ`/`CYC_OR`/`BLOCK`/`NEST` min bond `≤ 16` constant. Cell counts: L1 all `2^{Θ(n)}`; L2 `BLOCK ≤ 16`, `NEST = n+1` poly. Locality treewidth: `4` const (`CYC`), `2` (`BLOCK`-L2), `n−1` exact (dense layers).

**Next-turn question:** can a TN contraction with a **count-compressed top gate** (`Maj` over `s2` → `(n+1)`-class count tensor, exact and poly) plus a **parity-character bond** on `ORTH` (bond indexed by `a⊕b⊕c⊕d` classes, `2^k` labels) price dial_67's within-class spread `3/64` in poly time — i.e. is the Wall-A bond exactly the finite character table (`2^{Θ(k)}`, which *is* `2^{Θ(n)}` at `k = log2(n)` for Sylvester), or does a smooth-in-`k` bond suffice? The `IRM_L1` arm must then be settled separately: is its `2^{Θ(n)}` bond a provable tensor-rank lower bound for random dense threshold layers, or an artifact of the bisecting split?

## §Receipts

- **Build: NONE** (records + Python only; no Lean edits; no build slot).
- **Scripts (temp, uncommitted):** `C:\Users\Admin\AppData\Local\Temp\opencode\dial68\d68.py` (builders + exact cell contraction sanity + primal/layerwise treewidth + bisection spectrum → `d68_results.json`), `d68b.py` (exact ranks, weighted ranks, scalar bond errors → `d68b_results.json`), `d68c.py` (per-layer input-graph treewidth, best-split ranks → `d68c_results.json`).
- **HEAD:** start `8a9edee9`. Committed file: `papers/loop_settlement_dial_68.md` only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C.
  No kernel evidence.
