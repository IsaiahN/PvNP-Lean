# Loop settlement_dial_72: THE GENERAL n-WAY PATTERN CONSUMER — ORDER-m CONSUMPTION, BUDGET-vs-ERROR CURVE, AND THE LOCKSTEP IDENTITY TEST ON TRACELESS FAMILIES (EXACT GROUND TEST, `n = 8, 16`; `H_{2^k}` ORTH `k = 3, 4`; STRATA `m = 2, 4, 6, 8, 16`). Verdict: **SPLIT — THE XOR BITMAP CONSUMER IS EXACT AT EVERY ORDER ON ORTH (`Xmax = 0` at all `m`, `B_X` exponential), WHILE THE POLY TYPE CONSUMER PAYS ONLY UP TO ORDER 6 AND SPLITS AT 8 AND 16 (SPREAD `1.9e-6`, `1.9e-8`); BLOCK PAYS AT ALL ORDERS BY TYPE; CYC/IRM/NEST NEVER PAY AT ANY POLY OR XOR BUDGET (RELATIVE ERROR HOLDS `Θ(0.1–0.5)`, PLATEAU, WHILE `B_X` EXPLODES). THE LOCKSTEP IDENTITY TEST — "REMAINDER AT ORDER `m` EQUALS INPUT AT ORDER `m+2`" — BREAKS: PRECISION `0` AT EVERY NON-VACUOUS LINK (4→6: `0/10192`, 6→8: `0/181540`, 8→16: `14/58716`) — DISTINCTIONS APPEAR EX NIHILO; RE-ENTRY HOLDS ONLY AS RECALL AT 8→16 (`14/14`) BURIED IN NEW DISTINCTIONS.**

Scope: **carried-blocker side-investigation** into the depth-3 TC0 object (Tier B governs
settlement; **depth-3 TC0 is a MILESTONE toward Tier C**, unabandoned but carried open).
**Python-first** per user rule. **Records + Python only**; scripts in temp
(`C:\Users\Admin\AppData\Local\Temp\opencode\dial72\`, **uncommitted**). **No Lean edits,
no build slot.** **No P=NP/P!=NP claim**, no TC0 lower-bound claim.

HEAD check: start **`30310d05`** (`papers: bank the n-way lockstep generalization …`).
This room commits only `papers/loop_settlement_dial_72.md`.

## Scope and evidence stamps (matching `papers/findings_meaning.md`)

| Claim | Stamp |
|---|---|
| Exact order-`m` moment tensors (integer numerators `S` vs denominator `2^n·scale^m`), budget counts `B_T/B_X` at `m∈{2,4,6,8}` (full nondecreasing tuple enumeration), `n=8,16` | **Python exact computation** (full `2^n` ground enumeration; moments exact integers over all enumerated tuples) |
| Consumer error (avg/max/spread, both levels) from exact moments on **stratified per-cell reps** (≤48/cell for `m≤8`, ≤24/cell at `m=16`) | **Python exact computation** of moments on the stated reps; admitted to be a stratified-sample statistic, not a full-tuple average |
| Order `m=16` budget `B_X` / error and 16-way probe | **Python exact computation on core+ample scope**: full core enumeration over 6 span values `{0,1,2,3,4,8}` (20349 tuples, moments exact for all) + 2500 random multisets; `B_X` is a lower bound over that scope, stated where used |
| Lockstep identity numbers (pair counts `A/B/C/D`, recall/precision) | **Python exact computation** of the stated 4-way decomposition on the enumerated tuple sets (full for `n=8, m≤8`; core-scope for `n=16`) |
| 16-way self-similarity (`d72b`: pat4 vs pat8 decomposition) | **Python exact computation** on the full core set (all 20349 core tuples, all moments exact) |
| Verdict SPLIT + lockstep BREAKS | **scoped negative** for the tested families/generators only; not a universal circuit or budget lower bound |
| Family generators for `CYC/IRM_L1/BLOCK/NEST` | **reconstructions from dial_68 descriptions** (circulant 3-windows, seeded random `(n/2+1)`-subsets seed 0, block size-3, prefix/nested sums); `CYC_MAJ/CYC_OR` share the pre-activation (identical bottom-layer measurements, see §1) |

```
DECIDES:     the general n-way pattern consumer — intake = order-m monomials'
             parity-pattern classes (partition type + parity + xor-pattern
             bitmap) — and whether its ground error shrinks with order on
             traceless families, plus (amended headline) the LOCKSTEP identity:
             does the order-m discarded remainder EQUAL order-(m+2)'s measured
             input under the canonical expansion maps E(t)=sort(t+(t0,t0)) (+2)
             / E2(t)=sort(t+t) (doubling)?
             GROUND RESULT (exact 2^n, n=8/16, families above):
               - XOR CONSUMER EXACT ON ORTH AT EVERY ORDER: X-level max error
                 EXACTLY 0 at m=2,4,6,8,16 (n=8 and 16). B_X: 2,9,93,2519,10630
                 (n=16; exponential, doubling per +2). It IS the bitmap —
                 it covers the whole game at every order on the Walsh-matched
                 family, at exponential budget.
               - TYPE CONSUMER PAYS <=6, SPLITS AT 8 AND 16: T-level max spread
                 exactly 0 at m=2,4,6 (both n), 1.9e-6 at m=8, 1.9e-8 at m=16
                 (n=16). Absolute spread DECAYS with m while B_X EXPLODES;
                 error does NOT stay Theta(1) — it decays smoothly — but it
                 NEVER RETURNS TO 0 once order 8 is crossed. No poly-budget order
                 m>=8 closes.
               - 16-WAY SELF-SIMILARITY: NEGATIVE on core scope. At m=16, 10/180
                 (type,parity) cells split (deficit>0), but within EVERY cell
                 the 4-SUBMASK pattern already determines S EXACTLY
                 (n_pat4_with_split=0 over all cells); 8-submask refinement
                 ADDS NOTHING (n_pat4_resolved_by_pat8=0). The 16-way split is
                 the SAME 4-block feature as the 8-way, not a second-order
                 8-block split. Lockstep compounds FALSE here; it plateaus.
               - LOCKSTEP IDENTITY: BREAKS AT 4->6. Precision 0/10192 (4->6),
                 0/181540 (6->8), 14/58716 (8->16, recall 14/14 re-enters but
                 buried). Distinctions at order m+2 do NOT come from order-m's
                 remainder — they appear ex nihilo. Vacuuous only at 2->4.
               - FAMILY SPLIT: BLOCK pays at TYPE at all orders (error 0,
                 B_X=B_T, e.g. n=16 m=8: 22/134). CYC_MAJ/CYC_OR: Trel
                 0.27-0.37 PLATEAU, Xrel ~same while B_X 2->10630 (xor intake
                 mismatched — the error does not drop, the budget doubles).
                 IRM_L1: 0.10-0.24 plateau. NEST: 0.44-0.54 plateau (m=16
                 sampled avg small, see scope note).
HOURS:       1 exact Python campaign (3+2 scripts, seconds-high-minutes CPU);
             no Lean.
PRIOR CASE:  dial_67 (RM(1,k) enumerator exact for average; on-class spread by
             rank); dial_68 (TN pays CYC/BLOCK/NEST, fails ORTH/IRM_L1:
             2^{Theta(n)} bonds); dial_69 (4-way EQUALITY priced, 8-way splits
             by 4-subset xor; Fourier-in-s1 residual nonzero); banked_nway_
             lockstep (type poly + fine exponential at every even order).
ANALOGUE:    Walsh/monomial transform; parity-character bonds; partition-type
             reading; the bitmap as dial_69's 8-way refinement raised to a
             general consumer.
LIMIT:       exact enumeration scoped to n=8,16, tested generators, m<=16;
             sampled-moment statistics at m=16 (core+ample); family
             generators reconstructed from dial_68 descriptions. Does not
             rule out untested consumers (e.g. a problem-matched intake per
             family), untested orders >16, or non-test families.
```

---

## §1. THE CONSUMER AND ITS READINGS (NAMED PER ORDER, AMENDED #1)

**Target.** For a bottom (or named test) layer with integer pre-activations
`V` (rows = the `2^n` ground inputs), `u_a = V_a/scale`, the order-`m` moment
entry `T(a_1..a_m) = E_x[∏ u_{a_i}]` over the exact `2^n` ground (Sylvester ORTH:
`V = (Hx)/2`, `scale = n/2`; CYC: circulant 3-window sums, `scale 3` — the same
pre-activation for `CYC_MAJ` and `CYC_OR`, so the bottom-layer consumer
**cannot distinguish them at all** (identical rows in every table below, a
finding in itself: the pre-activation layer is blind to the sign); `IRM_L1`:
layer-2 random `(n/2+1)`-subsets, seeded; `BLOCK`: block-3 sums; `NEST`:
prefix sums).

**Consumer `C_m`, level T (poly).** Predict `T(a)` by the mean of `T` over its
`(partition type, whole-xor parity)` cell. Budget `B_T(m)` = #cells (measured).
**Level X (bitmap).** Predict by the mean over `(partition type, full even-
submask xor pattern)` — every even submask's vanishing-xor bit, canonical on
the sorted tuple (the dial_69 refinement generalized: at `m=8` these include
the 4-subset xors). Budget `B_X(m)` = #cells (measured). **Full (identity
bitmap):** error `0` by construction, budget = #tuples.

**Reading names** (Tether vocabulary, labels on the measured partitions;
the numbers are the content):
`m=2` TIME (Mono-time): pairwise cost-ordinal, equality vs separation;
`m=4` SPACE+spectrum: equality-partition regions + parity as spectral label;
`m=6` SPECTRUM: partition-type spectral accumulation;
`m=8` SPECTRUM+network: xor-pattern web (4-block relations);
`m=16` NETWORK+energy: full xor-relation closure, budget `B(16)` as energy.

## §2. TABLES — PER ORDER PER FAMILY: BUDGET vs ERROR

### Table 1 — ORTH (the traceless/Walsh-matched arm; decisive)

| `m` | `B_T` | `B_X` | type avg (norm.) | type max / spread | xor max | tuples (enum.) |
|---|---|---|---|---|---|---|
| 2 (`n=16`) | 2 | 2 | 0 | 0 | **0** | 136 |
| 4 | 6 | 9 | 0 | 0 | **0** | 969 |
| 6 | 14 | 93 | 0 | 0 | **0** | 13504 |
| 8 | 30 | 2519 | 1.1e-8 | 9.5e-7 / 1.9e-6 | **0** | 490314 |
| 16 | 268 | 10630 | 5.7e-11 | 1.5e-8 / 1.9e-8 | **0** | core 20349 + 2500 rand (budget = lower bound) |

`n=8` (exact full): same shape — `B_X` 2,9,72,562,10415; type spread 0,0,0,
1.2e-4,4.8e-7; xor max **exactly 0** everywhere. **Error-vs-budget:** type
absolute spread decays `~n^{-m/2}`-like while `B_X` doubles per step —
the curve never returns to zero at poly budget once `m>=8`; the bitmap's
budget buys exactness at every order. The consumer does **not** appreciate
granularity at poly (error re-enters at 8 and stays); the bitmap covers the
whole ORTH game at every order.

Core-scope check (all core moments exact, `d72b`): at `m=16`, 10/180
(type,parity) cells split (spreads `~1e-9..1e-8`, e.g. type `[6,6,2,2]`
`99077/17592186044416`); the split is **fully resolved by the 4-submask
pattern** (every cell: 0 pat4-subcells split), **8-submask adds nothing**.
SELF-SIMILARITY (second-order `8`-split) **FALSE** on core scope.

### Table 2 — Family split (type-level relative error `avg_rel`, `n=16`; `B_X` growth)

| Family | `m=2` | `m=4` | `m=6` | `m=8` | `m=16` | `B_X: 2→16` | reads |
|---|---|---|---|---|---|---|---|
| `BLOCK` | 0 | 0 | 0 | 0 | 0 | 2→2396 | **PAYS** by type |
| `CYC_MAJ/CYC_OR` | 0.27 | 0.31 | 0.30 | 0.28 | 0.29 | 2→10630 | plateau, never |
| `IRM_L1` | 0.11 | 0.13 | 0.13 | 0.13 | 0.24 | 2→10630 | plateau, never |
| `NEST` | 0.44 | 0.54 | 0.49 | 0.44 | 0.09* | 2→10630 | plateau, never |
| `ORTH` | 0 | 0 | 0 | 0.0007 | 0.0000 | 2→10630 | pays ≤6, splits 8,16 |

`*` `NEST m=16` avg is over sampled reps with signal ~2.7e-8 — dilution
artefact, not closure (max spread nonzero; scope note).

### Table 3 — LOCKSTEP IDENTITY (amended headline; exact pair counts)

Remainder `D_m` = same-`(type,parity)` pairs with different exact `S`.
Input `= K_X` cells of image tuples under `E(t)=sort(t+(t0,t0))` (+2) /
`E2(t)=sort(t+t)` (doubling). Link TRUE iff recall `=1` AND precision `=1`.

| Link | `D_m` pairs | recall | precision | TRUE? | class-deficit at `m` |
|---|---|---|---|---|---|
| ORTH `2→4` | 0 | vacuous | vacuous | vacuous-TRUE | 0/2 |
| ORTH `4→6` | 0 | vacuous | `0/10192` | **FALSE** | 0/6 |
| ORTH `6→8` | 0 | vacuous | `0/181540` | **FALSE** | 0/13 |
| ORTH `8→16` (core) | 14 | `14/14` | `14/58716` | **FALSE** | 1/25 (8), 10/180 (16) |
| CYC `4→6` / `6→8` | 13560 / 183648 | `0.60` / `0.85` | `0.80` / `0.86` | FALSE | 5/6, 25/27 |
| BLOCK `4→6` / `6→8` | 0 | vacuous | `0/1`, `0/2` | FALSE | 0/5 |

`n=8` ORTH numbers match `n=16` shape (`0/10192`, `0/181540`). Chain
`(reading, remainder, match)`: (TIME,∅,✓-vac) → (SPACE,∅,✗) → (SPECTRUM,∅,✗)
→ (SPEC+NET,14wk,recall-only) → (NET+ENR,10/180,—). **The remainder chain
does not hold: the next order's input is not the previous remainder.**

## §3. VERDICT

1. **Original question (budget-vs-error): SPLIT.** On the Walsh-matched
   traceless arm (ORTH) the xor bitmap covers the whole game at *every*
   order (error identically 0 at {2,4,6,8,16}) while type pays only ≤6 and
   splits at 8/16 with decaying-but-nonzero spread — **the poly consumer
   does not appreciate granularity; the bitmap IS the game at order ≥8.**
   `BLOCK` pays by type everywhere (disjoint supports ⇒ equality-determined
   moments). `CYC/IRM/NEST`: Θ(0.1–0.5) plateau at both levels while budget
   explodes — the parity-pattern intake is mismatched to their geometry
   (cyclic/overlap/prefix), not merely under-budgeted.
2. **Lockstep verdict (amended headline): BREAKS AT ORDER 6.** The first
   non-vacuous links (4→6, 6→8) show precision exactly 0: new distinctions
   appear at the next order that are *not* the remainder (remainder empty,
   input grows by 10192/181540 distinctions). The 8→16 link shows recall
   `14/14` (the old remainder re-enters) but precision `14/58716` — no
   equality of sets, a change of regime, not a chain. The 16-way probe
   confirms the mechanism: the split at 16 is re-expression of the *4-block*
   feature (pat4 resolves fully, pat8 redundant), so there is no second-order
   compounding — the lockstep **plateaus at the 4-block level** on core scope
   rather than critiquing 8-block types. The wall sits between orders (at
   6), not inside the remainder chain.
3. What the bitmap proves (scoped): on ORTH, every order's moment law *is*
   its xor-pattern bitmap, exactly. Whatever the n-way consumer's intake
   beyond parity/xor patterns could be, it cannot pull an *order-≥8*
   poly reading out of these families at these budgets (numbers above) —
   and the reading that would be needed is precisely the bitmap (exact,
   exponential). Where intake is mismatched (cyclic/overlap), not even the
   xor bitmap suffices (CYC/IRM/NEST, ~`Theta(0.1–0.5)` at level X) — only
   the identity bitmap works. That is a *matching* wall, not a *budget*
   wall, and it is why verdict is SPLIT rather than NEVER PAYS.

## §4. EXACT RESIDUAL (READY FOR NEXT TURN)

**Exact residuals:** ORTH type spread `1.9e-6` (m=8), `~2e-8` (m=16, core
spreads `99077/17592186044416` etc.); xor max residual **exactly 0** at all
m. Lockstep: precision `0/10192`, `0/181540`, `14/58716`; CYC recall
`156196/183648` (6→8) / precision `156196/181540`. `B_X` (n=16): 2,9,93,2519,
10630 vs `2^m`: 4,16,64,256,65536 — budget exceeds `2^m` from m=8 on measured
scope; identity budget (all tuples) is combinatorial `C(n+m-1,m)`.

**Next-turn question:** is the lockstep chain's ex-nihilo growth exactly the
dial_69 `(4+4)`-block term at each step (i.e., do the 58716 new distinctions
at 16 equal the type classes' block-xor orbit of the 4-way bond), or does
the input at order m+2 equal the *identity* remainder (full tuple law) —
closing the question as "bitmap-or-identity, nothing in between" at every
order; and does K_T + pat4 = K_X exactly (pat4-sufficiency as theorem), so
the true levels are type → pat4 → identity, with 8-submask levels provably
redundant for Sylvester?

## §Receipts

- **Build: NONE** (records + Python only; no Lean edits; no build slot).
- **Scripts (temp, uncommitted):** `C:\Users\Admin\AppData\Local\Temp\opencode\dial72\d72.py` → `d72_results.json` (consumer campaign: families × orders × levels), `d72c.py`/`d72c_fix.py` → `d72c_results.json` (lockstep pair identity + deficits), `d72b.py` → `d72b_results.json` (16-way pat4-vs-pat8 self-similarity).
- **HEAD:** start `30310d05`. Committed file: `papers/loop_settlement_dial_72.md` only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.
