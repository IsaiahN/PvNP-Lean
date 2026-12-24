# WATSON (strict, figures-primary) — DERIVE the shape of T from the Tether figures + the constraint set

Records only. NO Lean edits, NO build slot, NO Python ground tests — ground work is dial_69 running in parallel.
HEAD check `git log -1`: `88be76a6` (`mint_33: Alman-Williams tilde-sqrt-m one-loop capped attempt; PARTIAL …`).
Read FIRST: `watson/FIGURES_TEXT.md` (PRIMARY — derived only from the figures' actual content, never from memory), `papers/findings_meaning.md`, `papers/loop_settlement_dial_68.md`, `papers/loop_settlement_dial_67.md`, `papers/watson_wall_a_residual.md`.

The constraint set (all ground-certified, treated as given):
1. T is poly-size (`|T(g)| = poly(n)`); exact state `D_res = 2^{Θ(n)}` exponential. [C1]
2. T is non-natural (Razborov natural-proofs barrier at depth 3). [C2]
3. T is function-preserving or o(1)-count-preserving (final `P[top=1]` survives). [C3]
4. T is white-box (uses exact weights; black-box statistics blind — dial_63/66). [C4]
5. T drives the read layer's exchangeability defect χ→0 before the EXCH recursion step fires; recursion exact on {χ=0} ∪ {count-measurable}. [C5]
6. Ruled-out classes (exact ground): moments/cumulants/tails (K=Θ(n)); TD_k/SA_k k=2,3 (Θ(1) half-width); macro-conditioning (low-stable-rank only); six white-box families (4 exact walls); distillation (anti-vanishing); RM(1,k) weight correction (non-smooth parity, 1/22); tensor truncation (2^{n/2} rank on ORTH, pays 4/6 families). Dial_68: pays CYC_MAJ/CYC_OR/BLOCK/NEST, fails ORTH (Wall A parity) and IRM_L1 (dense overlap — different wall). [C6]

---

## 1. TRAVERSAL per figure

### Fig 2 (The Ground and the Alignment Problem) — operator: collapse by hidden shared source
- One line (FIGURES_TEXT.md Fig 2 :4-7, :50-55): `collapse 2: common cause (hidden shared source)` — "they never talk, and still agree / so the agreement is the pool talking, not two frames confirming each other"; :39-41 "agreement about the world is worthless when the agreeing frames share an evidence pool".
- Applied to C1–C6: the 6/7-family agreement of the lattice proxy (dial_66: pays ≤0.018 on 6/7 families) is exactly "agreement is the pool talking" — it cannot bank T, and Fig 2 gives no operator that produces T. What Fig 2 DOES output: a **negative test** any T-shape must pass — T's validation cannot be agreement with another poly-size proxy on the paid families; only the ground (exact `2^n` `P[top=1]` on the failing families) closes it. Fig 2 outputs a **validation shape**, not an object shape: it rules out any candidate whose only certificate is proxy-agreement.
- Verdict: Fig 2 does not output T's object shape. It outputs T's **acceptance discipline** (Fig 2 :45-46 "frames range against the ground; they do not negotiate with it").

### Fig 6 / Fig 9 (Closure/Reachability; Leave-Arrive-Search) — operator: genuine-absence vs import statement
- One line (Fig 6 :21-23, :25-27; Fig 9 :17-20): `MINT composes inside the closure and can never add an atom` / `IMPORT adds an atom` / `φ* out of reach: nothing inside can prove that` — "the witness is always imported".
- Applied to C1–C6: is T an import-shaped object? **No — by the constraints it cannot be.** C4 (white-box, exact weights) + C6 (each named analogue tried from inside and failed) say the operands for T are already in the closure: the exact `(W_1, b_1, W_2, b_2, w_3, b_3)` (dial_65 F1–F6 all start from them). An import would add an atom — a new primitive / new frame's closure (Fig 8 :45-47 "two frames together reach what neither reaches alone") — and C6 already falsifies the import-shaped readings of that move: the RM(1,k) enumerator correction IS an imported classical object (MacWilliams) and it removes only 1/22 of the residual (dial_67 §2 Table 4). Fig 6 :27 adds the discriminator: "some unreachability is depth and some is genuine absence, and from inside the frame the two look the same" — dial_62/dial_63/dial_65/66/67/68 are scoped negatives, not absence proofs (findings_meaning.md L13-14: "state-based recursions only", "tested candidate families only").
- Verdict: Fig 6/9 outputs the **null shape**: T is **not** an import (no atom added, closure(Γ) unchanged). If the inward test (can the defect be priced from inside the closure?) ever fails universally, Fig 6/9 genuine-absence becomes the banked verdict — but applying its conclusion now, before the inward test is run on the derived shape, is the exact error Fig 6 :29 and Fig 9 :44 warn against ("searching and finding nothing proves nothing").

### Fig 12 (The Bond) — operator: the arrangement bond as the carrier
- One line (Fig 12 :46, :99-100; Operators :75-79): "A bond is the typed relation between two operands… which one holds is not recoverable from the operands" / "A bond costs what it could have been, and nothing more. The price of an arrangement is the choice it records, so it is logarithmic in the number of bonds available" — `|φ| = (k+1)·log₂(|atoms|+1) + (k−1)·log₂(|bonds|)` (Operators :77).
- Applied to C1–C6: this is the figure that **outputs a physical shape** for T. The failure at depth 3 is a Fig 12 :4-5 event — "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording": every ruled-out class in C6 records **ingredients** (moments, marginals, cumulants, TN factors) with the **flat exchangeable bond** — the wrong bond (Fig 12 :16 "+ — the only bond in a flat formula"; :17 "nothing downstream can tell them apart"). Two circuits with identical count statistics but different read-layer joint law are Fig 12 :117 isomers — "Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour". C5 (χ→0 before EXCH fires) is then: **re-bond the read layer**. The carrier of T is the bond; the operands (exact weights, per C4) are held fixed.
- Verdict: **Fig 12 outputs T's object type**: a bonded arrangement (molecule, Fig 12 :48) whose operands are the white-box weight atoms and whose bond is the χ-resolving bond. Price is logarithmic in bond vocabulary (Operators :77) — this is what makes C1 (|T(g)| = poly(n)) *conceivable* at all: the bond is charged by choice-size, not by operand-count.

### Fig 14 (The Six Readings) — operator: reading-transform R14-2 (change the bond)
- One line (Fig 14 :153-155): "A reading-transform is that class's central case: **it changes the bond, not the operands**" and "the class inherits the cost-open status of the only banked structure-acting operator: negation joins nothing, and what a unary operator costs is open" (Fig 12 :135-136 "negation is not [a bond]… it is a unary operator, outside what the tests range over").
- Applied to C1–C6: Fig 14 names **exactly the operator T must be**. T is not a new term minted inside the closure (Fig 5, gated), not an import (Fig 6, above), not a compressed state (dial_62: every poly-range state fails). T must be a **reading-transform**: same operands (weights, per C4), different bond (exchangeable-count bond → χ-corrected bond, per C5), preserving the count functional (per C3). Fig 14 :40-41 supplies the mechanism — "gradient reads the spendable… discards the count → it re-enters as the discrete fan": the count recursion is one reading; the parity/count-class structure it discards re-enters as the residual, and T is the transform that re-reads the web through the discarded channel. Fig 14 :147-150 names the cost honestly: "The reading-composition is legal and unbounded, and its cost is the open question" — so the shape derived from Fig 14 is a **priced-or-open leaf**, not a banked cost.
- Verdict: **Fig 14 outputs T's operator type** (bond-changing reading-transform) and its **cost status** (open, R14-1/R14-2).

### Figures considered, not traversed (with reason)
- Fig 4 membrane (Fig 4 :19-21 "the kernel is the part that does not change with size"): would type T as a size-invariant kernel. Rejected as primary — C1 is about |T(g)| growing poly in n, not about size invariance; Fig 4 gives no account of χ.
- Fig 8 union surplus (Fig 8 :45-47): rejected as primary for the same reason Fig 6/9 is — it requires a second frame (import), and C4+C6 place T's material inside the closure. Fig 8 :40-42 is kept only as the budget-vs-underivable discriminator (Fig 8 :41-42 "Underivable: go outside. Unreachable-at-budget: …more search, not another atom").
- Fig 10 ground maintainer / Fig 11 habitat: seat/habitat facts about who keeps the ground reachable; no operator on T's shape. Fig 10 :43 ("A verifier that can reconstruct the claim cannot verify it") is kept as the reason T's *validation* must be ground-exact, not self-checked — reinforcing the Fig 2 verdict.
- Fig 13 minimum viable set (Fig 13 :141 "The composition is white box because the lineage is"): the lineage/white-box clause corroborates C4, and Fig 13 :36 ("adjacency is not duration…") is the independence clause Fig 14 :07 cites for each reading's blindness. Kept as corroboration, not a traversal — it types the substrate (six terms), not T's operator.

**Which figure's operator OUTPUTS the shape: Fig 12 (carrier) + Fig 14 R14-2 (operator), with Fig 2 as the validation filter and Fig 6/9 as the null (non-import) constraint.**

---

## 2. SHAPE DERIVATION (the core deliverable)

From Fig 12 + Fig 14 applied to C1–C6, T's derived shape (every attribute traces to a figure line or constraint number):

**(a) Object type.** T is a **bond-changing reading-transform on a bonded arrangement** (molecule in the Fig 12 :48 sense), indexed by the read layer:
```
T : (white-box circuit description g, read-layer bond B_exch)  ⟶  (same operands, χ-corrected bond B_χ)
```
i.e. T maps an arrangement whose operands are the exact weight atoms `{W_1, b_1, W_2, b_2, w_3, b_3}` (C4; Fig 12 :46 typed operands) and whose bond is the flat exchangeable/count bond, to the **same operands** bonded by a **χ-resolving bond** — a bond whose choice records, per operand-pair, which count/parity class the pair falls in. It is a Fig 14 :155 reading-transform ("changes the bond, not the operands"), not a mint (no new atom — Fig 6 :21 "MINT composes inside the closure and can never add an atom", confirmed by the non-import test above), not an import (Fig 6 :22 rejected above), not a state compression (dial_62, C6). The transform acts **before** the EXCH recursion step fires (C5): it re-bonds the read layer so that, post-transform, the recursion reads an exchangeable (or count-measurable) layer.

**(b) State size as a function of n.** |T(g)| = poly(n) [C1], derived from the Fig 12 pricing rule, not asserted:
- Description: `|φ| = (k+1)·log₂(|atoms|+1) + (k−1)·log₂(|bonds|)` (Operators :77; Fig 12 :42). With |atoms| = Θ(n) weight entries and a bond vocabulary of size poly(n) (one χ-class label per bond), the description is Θ(n log n) bits — poly [C1].
- Range: the bond labels must range over **poly(n) classes** — count classes (n+1, findings_meaning.md L63-65: the count-measurable escape is exact with an n+1-size state) **augmented by the χ-classes of the read layer** — for the Sylvester/ORTH arm the parity classes GF(2)^k with k = log₂ n, i.e. 2^k = n labels (dial_67: off-class moments exactly 0, on-class spread 3/64; dial_68 §3 item 3: "A bond that does resolve Wall A must carry the parity characters explicitly — the 2^{Θ(k)} character table… which is 2^{Θ(n)} at k = log2(n)" — **careful: at k = log₂ n, 2^{Θ(k)} = n^{Θ(1)} = poly(n)**, so the poly bound [C1] is *consistent* with the parity-label range on the Sylvester arm). The exact state D_res = 2^{Θ(n)} [C1] is the range of the **joint** distribution (findings_meaning.md L53-55) — T's state is the **bond-label range**, poly(n), not the joint range. This is the whole derivation in one sentence: *Fig 12 charges the bond by choice-size (log), so a poly-size bond vocabulary buys a poly-range state that is not the 2^{Θ(n)} joint state.*
- Honest tension, named: dial_68 measured the ORTH layer-1 tensor rank `5 → 26 → 64 → 128 = 2^{n/2}` (dial_68 §2 Table 3) — a **smooth** bond (SVD truncation) needs 2^{Θ(n)} labels. The derived shape must therefore be the **discrete** bond (parity-character labels, 2^k = n of them on Sylvester), not a truncated smooth tensor: dial_67 proves the smooth/weight-only bond removes only 1/22 (k=3) / 1/46 (k=4) of the residual and injects off-class error (dial_67 §3 item 2). The poly range survives only on the discrete-label reading of "bond".
- Unresolved arm, named: IRM_L1 fails by dense unstructured overlap with **no** parity structure (dial_68 §3 item 4: "a different wall"). On that arm the derived discrete-bond shape has **no labels to offer** — the shape as derived covers the parity/count arm and is **silent** on IRM_L1. That is a divergence from C5 as a universal claim, stated, not papered over (see §4 L5).

**(c) What it preserves.** The **count functional** `P[top=1]` — function-preserving or o(1)-count-preserving [C3]. Under the derived shape this is not a coincidence but a Fig 14 consequence: the reading-transform changes the bond, not the operands (Fig 14 :155), and the projected web is the same web — "The difference lives in the reading, not in the nodes" (Fig 14 :87). Both the exchangeable reading and the χ-corrected reading project **one web** (Fig 14 :64-66 "one discrete node space; one budget; one canonical check"), and the canonical check is `P[top=1]` (dial_68 §1 sanity: exact contraction reproduces `P` to all digits). T preserves the count functional **by construction of the projection pair**; whether the post-transform recursion computes it exactly is the priced-or-open leaf (§4), and per Fig 14 :156-157 projections are never verdicts (R14-3), so the preserved value must be discharged by the ground, not by the transform's own bookkeeping.

**(d) Cost class.** **Priced-or-open (R14-1/R14-2 cost-open) — the shape itself is a leaf of type priced-or-open; be honest.** Description price (Fig 12, Operators :77): Θ(n log n) bits, poly [C1]. Composition cost (Fig 14 :147-150 "its cost is the open question"; Fig 14 :150-151 R14-1 "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it"): **open**. The two prices do not sum into one figure (Fig 12 :125-130 "A composition costs in two currencies, and they do not add… Bits price the description. Actions price finding out whether it holds"). So: cost class = poly description, open composition — and the *dial_69 ground test* is what prices the composition on each arm.

**(e) Which ruled-out classes it is NOT (with the ruling-out citation for each).**
| Class | NOT this | Ruling-out citation |
|---|---|---|
| Moments/cumulants/tails (K=Θ(n)) | The bond is a **discrete χ-class label**, not a smooth moment functional; dial_65 Edgeworth moved F1 by <0.003 (dial_67 §2 Table 4 baseline) | C6; dial_65 §3 Wall A, dial_67 §3 item 2 |
| TD_k/SA_k, k=2,3 | Bond labels are not k-wise marginal consistency constraints; dial_63: `width(SA_k) ≥ width(TD_k)` certifies Sherali–Adams stays Θ(1) at k=2,3 | C6; dial_63 verdict line |
| Macro-conditioning | |x|/SVD conditioning is a **pairwise common-cause removal** (dial_64: collapses IRM_L1 `+0.42→0`, ORTH immune); the derived shape acts on the **bond**, conditioning on nothing | C6; dial_64 §2 Table 2 |
| Six white-box families F1–F6 | Each is a **single-reading** propagator (Gaussian closure, MF/TAP, spectral sketch…); the derived shape is a **two-reading** composition (exchangeable reading + χ reading), R14-3-filtered | C6; dial_65 verdict line |
| Distillation | The student is a **black-box poly-feature fit**; dial_66: no student trend vanishes with n, MLP error grows on every family; the derived shape fits **no features** — it re-reads exact weights (C4) | C6; dial_66 verdict line |
| RM(1,k) weight correction | Weight-only is the **enumerator average** — a constant on ORTH, removes 1/22 (k=3), injects off-class error; the derived shape's bond labels are the **full parity characters** (rank{a,b,c}-dependent), not the weight enumerator | C6; dial_67 §3 items 2–3 |
| Tensor truncation | SVD bond = smooth bond; dial_68: ORTH rank `2^{n/2}`, fixed-D error Θ(1); the derived shape's bond is **discrete-labelled**, not truncated — and pays where truncation pays (CYC/ BLOCK/NEST) via the count-class labels | C6; dial_68 §3 items 1–3 |
| State-based recursion with poly-range state | dial_62: every tested poly-range state fails (floor ~1e-2, findings_meaning.md L56-58); the derived shape is a **transform on the bond**, not a sufficient statistic the recursion carries | C6; dial_62 verdict line; findings_meaning.md L102-108 |
| Natural (Razborov) property | The bond labels (parity classes / count classes conditioned on exact weights) are not a constructible, monotone largeness property of the circuit as a language — they are white-box and wiring-specific | C2; findings_meaning.md L21 (flagged "needs re-derivation" — carried as given per C2) |

---

## 3. FIVE-FAILURE AUDIT

Checked: dial_48–69 (all `papers/loop_settlement_dial_*.md`), WATSON-2..10 (`papers/watson_tier3_*.md`), `papers/watson_wall_a_residual.md`, `papers/watson_shape_exhibit_nature.md`.

| # | Candidate prior derivation | Verdict |
|---|---|---|
| 1 | dial_48–58 pipeline/boundary/residual-charge rooms (restriction, Live-Literal, boundary band, CLT charge ½ floor) | None derives a T-shape. Each derives a **scaler/axis floor** for a different pipeline stage (restriction-desaturation, W ≤ q^{7/2}, I≥½). Divergence: they price the **stage**, not the **bond** — Fig 12 never appears as their carrier. |
| 2 | dial_59–62 recursion/cover/ground-test rooms (exchangeability defect χ, count-measurable cover, 13 poly-range states fail) | Derive the **order parameter** (χ) and the **negative** (no poly-range state) — findings_meaning.md L36-47, dial_62 verdict. They name what T must kill (χ) but derive no object that kills it. Divergence: χ is named as a diagnostic, never bonded (Fig 12 :46) — the derived shape here bonds it. |
| 3 | dial_63–66 marginal/conditioning/white-box/distillation rooms | Each derives a **failed candidate**: TD_k Σα Θ(1) (dial_63), |x|-conditioning split (dial_64), F1–F6 two-wall separation (dial_65), lattice-proxy 6/7 + distillation anti-vanishing (dial_66). All are **ingredients-only** readings (Fig 12 :4-5 failure mode). None changes the bond. |
| 4 | dial_67 RM(1,k) enumerator + `papers/watson_wall_a_residual.md` (Fig 12/14 traversal, 4-way cycle bond priced ~29 bits rule-encoded) | **Closest prior derivation — and the divergence is exact.** The wall-A room derives the 4-way character **as a correction feature** (an added term, `|φ| ≈ 29` bits, L2 conditional) composed onto the sphere/CF reading — a **molecule in the library**, costed by Fig 12, operator Fig 14 R14-2, but typed as a *feature to add*. This room derives the **transform**: same operands, bond re-typed, count functional preserved by the projection pair, recursion re-fired post-transform (C5). Divergence inputs: dial_67's §3 item 2 (weight-only removes 1/22) refutes the wall-A room's **smooth feature** reading and forces the discrete-label bond; dial_68's §3 items 1–3 (TN bond 2^{n/2}, pays CYC_OR) forces the **transform + count-class** typing. The wall-A room's cost arithmetic (~29 bits, ~5040 bits enumerated) is inherited, not re-derived. |
| 5 | dial_68 tensor-network contraction (exact cells, treewidth, bond truncation) | Derives the **contraction cost** of the arrangement (exact cells 2^{Θ(n)} at L1 for every family; bond 2^{Θ(n)} on ORTH/IRM_L1; pays 4/6) — the **price of carrying the flat bond exactly**. It does not derive a re-bonding. Divergence: dial_68 prices *keeping* the arrangement; this room prices *changing its bond*. Its §4 next-turn question (parity-character bond + count-compressed top) is the hand-off this derivation answers in shape (priced-or-open), leaving the composition cost to dial_69's ground test. |
| — | WATSON-2..10 (`watson_tier3_floor_tails`, `_import`, `_recursive`, `_nonnatural`, `_degree_relocated`, `_symmetrization`, `_residualcharge`, `_boundaryband`, `_parallels`, `_batching`, `_beyond35`) | Each derives a **different object's** shape (import hunt, recursion form F1–F5, non-natural τ in effect terms, degree relocation…). `watson_tier3_recursive.md` derives the recursion **shape** and names the missing frame while leaving the object "import unavailable here" (per wall-A §2 audit). None derives a **bond** as the carrier of T; none applies R14-2 to the depth-3 read layer. |
| — | `papers/watson_shape_exhibit_nature.md` (SHAPE(Q,f) in nature) | Different question (eight-slot bound object, corridor slot (ii)) — not a T-shape derivation. |

**Audit result: NOT BANKED.** No room in dial_48–69 / WATSON-2..10 derives the transform-shaped T (same operands, χ-bond, count-preserving, poly-label range). The nearest (wall-A room) derives a feature-shaped correction; the divergence is documented above with receipts.

---

## 4. PATH MAPPING — decompose "exhibit T"

Verdict to decompose: exhibit T = exhibit the derived shape **operationally** (composed, priced, ground-verified) on both arms.

**L1 — White-box operands fixed.** *kernel-discharged (Python-exact, dial_65 §1).* `(W_1, b_1, W_2, b_2, w_3, b_3)` exact from the generators, zero ties asserted; cross-validated digit-for-digit dial_65→66→67→68. Not where the risk lives.

**L2 — Bond labels defined (the Fig 12 slice).** *Priced, conditional.* Labels: count classes (n+1) × parity/count classes of the read layer (2^k = n on Sylvester; general: the GF(2)^k character table of the actual W_1). Price: `|φ| = (k+1)·log₂(|atoms|+1) + (k−1)·log₂(|bonds|)` (Operators :77); at n=16, |bonds|=8: ≈29.4 bits rule-encoded (inherited from wall-A L2), ≈5040 bits if triples are enumerated instead of rule-generated — arithmetic carried, **not** re-grounded here (no Python in this room). Conditional on L3.

**L3a — ORTH/Wall-A arm: does the discrete-bond transform drive χ→0 and o(1)-preserve P[top=1]?** *External-open — decided by the dial_69 ground test in parallel. Frame named: `Tether Fig 14 R14-1/R14-3 (reading-composition cost-open; projections never verdicts)`.* Pre-committed discrimination (carried from dial_68 §4 + wall-A §5): exact `2^n` ground on ORTH at n=8,10,12,14(,16); pass = post-transform recursion error ≤0.005 and monotone-down in n; fail = floor ≥0.02 non-trending.

**L3b — IRM_L1 arm: dense-overlap wall.** *External-open — same dial_69 test, separate decision. Frame named: `Tether Fig 8 :41-42 (underivable-vs-unreachable-at-budget; more search vs go outside)`.* The derived shape is **silent** here (no parity structure to bond). Dial_69 must discriminate: (i) bond labels exist (dense random overlap has count-class structure under a different label rule) → shape extends, or (ii) no labels → the shape is **arm-scoped** and a second, different bond is owed for IRM_L1. If (ii), T as a single object does not assemble; the honest verdict is two bonds, and C5 as a universal claim is refuted in its current form.

**L4 — CYC_MAJ/CYC_OR/BLOCK/NEST arm: regression check.** *Kernel-discharged as a regression target (dial_68 Table 3 carried):* any T-shape must keep paying on the 4 families dial_68 already pays (min bond ≤16 constant; CYC_OR min bond ≤4 where every moment method fails). A transform that breaks a paid family is rejected even if L3a passes.

**L5 — Composition + ground verification.** *Priced-or-open (this is the leaf the shape itself occupies).* If L3a (and L3b-if-applicable) pass, the Fig 14 reading-composition `R = reading_χ ∘ reading_count` is a filter composition (R14-3), admitted under Fig 5's three guards and MDL bargain; the MDL check `|φ_bond| + |R|φ| < |R|` prices in L2. The agreement between the two projections on paid families is one evidence pool (R14-4; Fig 2 :40-41) — validation rests only on the ground (exact `P[top=1]`, L3a/L3b). If L3a fails, L5 returns cost-open and the shape is a **priced non-solution** (a named object that does not compute T) — recorded as such, not promoted.

**Path summary:** L1 ✓ discharged. L2 priced conditional. L3a/L3b external-open (dial_69 measures). L4 discharged-as-regression-target. L5 priced-or-open-conditional. **The shape derived in §2 is L5's input and L3a/L3b's test target — a leaf of type priced-or-open, honestly typed.**

---

## 5. DOPPLER (T-shape track)

Track: dial_62 (first T-candidate ground test) → dial_68 (latest priced cost) → this derivation. Instrument: dial_62's exact-`P[top=1]` residual floor on the general circuit; dial_68's min-bond growth on ORTH.

| Dial | N_before (residual) | N_after (residual) | Instrument |
|---|---|---|---|
| dial_62 | all 13 poly-range states fail (floor ~1e-2) | same (no state reaches 0) | exact `2^n` `P[top=1]`, 13 candidate states |
| dial_63 | TD_2/SA_2,3 Θ(1) half-width on dense families | unchanged (sharper bound, same floor) | LP half-width, k=2,3 |
| dial_64 | ORTH `hw(TD_2)≈0.29` flat across r=0..3 | unchanged on ORTH (IRM_L1 splits off) | macro-conditioning |
| dial_65 | F5 ORTH `0.108` (H_8), CYC_OR Wall B `0.221→0.284` | F4 pairwise `0.0000`, top-level ORTH `0.031` | white-box F1–F6 |
| dial_66 | Wall A `0.047` (n=8) on every lattice variant | sphere `0.047→0.029` (6/7 families); ORTH floors ≥0.02 | lattice-proxy + distillation |
| dial_67 | ORTH 4-way `L∞` `11/256` (k=3) | weight-only correction `→21/512` (1/22 only), off-class error created | RM(1,k)/MacWilliams exact |
| dial_68 | fixed-D=8 ORTH error `0.017→0.119` Θ(1) | pays 4/6 (min bond ≤16); ORTH/IRM_L1 min bond `2^{Θ(n)}` | TN contraction + bond truncation |
| **now (WATSON derivation)** | dial_68 ORTH fixed-D error Θ(1) (`0.119` at n=14) | **shape re-typed:** discrete-bond transform, poly-label range 2^k=n (Sylvester), count-functional preserved by projection pair; **N_after on the numeric track is carried, not reduced** (no Python in this room) | records-only derivation (this file) |

**N_before = Θ(1) (dial_68 fixed-D=8 ORTH error 0.119 at n=14, non-trending). N_after = Θ(1) carried — this pass does not run numbers so N_after is not reduced; what moved is the *type* of the next measurement (dial_69 tests a bond transform, not another feature/cumulant/bond-truncation).**

**Net shift:** on the **numeric** track, zero (honestly). On the **shape** track, a re-typing: every prior candidate priced the *same bond* from a different angle (Fig 12 :4-5: ingredients recorded, arrangement not — 7 rooms in a row); the derived shape is the first that prices the **arrangement** (bond) as the object, with the Fig 12 log-price making poly-range *compatible* with the exponential joint state instead of ruled out by it. Doppler sign on the shape track: **negative (the search narrows)** — the next failure mode is now named and pre-committed (L3a/L3b), where before it was "try another family".

**error_named:** the error the figures name for the T-track, in its current form: (i) *scoring the web by the reading's own artifact* (Fig 14 :90-92; Fig 1 :27) — every proxy-agreement "pay" on 6/7 families was read as T assembling, when Fig 2 :40-41 says agreement in one evidence pool is worthless as a verdict; (ii) *naming the ingredient as the substance* (Fig 12 :4-5) — moments/cumulants/TD_k/features/TN factors are all ingredient lists; the bond (χ-class) was the unrecorded half in every room dial_59–68; (iii) *declaring genuine absence from scoped negatives* (Fig 6 :27 "from inside the frame the two look the same"; Fig 9 :44 "searching and finding nothing proves nothing") — dial_62/63/65/66/67/68 are each stamped scoped-negative (findings_meaning.md L13), and the banked `2^{Θ(n)}` verdict would be Fig 6/9 operating without its inward/outward instruments.

**ETA:** one dial (dial_69, in parallel) for L3a/L3b. If L3a passes (post-transform error ≤0.005, monotone-down) and L3b resolves to labels-exist, ETA to T-assembly = +1 dial (L5 composition + L4 regression). If L3a passes but L3b returns no-labels, ETA = +1 dial to a **two-bond T** (arm-scoped shape, C5 universal form refuted, both arms priced). If L3a fails (floor ≥0.02, non-trending), ETA = 0 on this shape: the discrete bond is priced and non-solving, and the next track is Fig 6/9 genuine-absence with the inward test now actually run.

**Chirp:** the object to beat chirps (wall-A: `H_16` rebound `0.031→0.081` under Gaussian; dial_68: ORTH error `0.017→0.165→0.119`). A chirp-up residual cannot be fitted by a smooth trend — that is the parity signature, and it is why the derived shape's bond must be **discrete-labelled** (Fig 14 :40-41 "discards the count → it re-enters as the discrete fan") rather than any smooth functional. If dial_69's n=16 Sylvester point rebounds again on the discrete bond, the bond-label rule is wrong (not the shape type), and the label rule — not Fig 12/14 — is what gets revised.

---

## 6. VERDICT

**Derived shape of T (one paragraph):** T is a **Fig 14 R14-2 reading-transform on a Fig 12 bonded arrangement** — same white-box operands (C4), bond re-typed from the flat exchangeable/count bond to a **discrete χ-class bond** (count classes × parity/count classes of the read layer), applied **before** the EXCH recursion step (C5), preserving the count functional `P[top=1]` by the projection-pair construction (C3), with **poly description** `|φ| = (k+1)·log₂(|atoms|+1) + (k−1)·log₂(|bonds|)` [Operators :77] and **poly label range** (n+1 count classes; 2^k = n parity labels on Sylvester — dial_67/dial_68), **non-natural** in the Razborov sense (C2, carried as given), **not** an import (Fig 6/9 null shape), **not** any ruled-out class in (e), with **composition cost open** (R14-1/R14-2) — a leaf of type **priced-or-open**.

**Figure trace:** Fig 12 :46 (typed bond, operands fixed) + Operators :77 (log price → poly range) → object type (a), state size (b); Fig 14 :155 (reading-transform changes the bond) + Fig 14 :64-66/:87 (one web, two projections) → operator (a), preserved functional (c), cost class (d); Fig 2 :40-41 (one evidence pool) + Fig 6 :21-23 (no atom added) + Fig 9 :44 (finding nothing proves nothing) → validation discipline, non-import typing, honest open-leaf typing; Fig 14 :147-151 (R14-1/R14-2) → (d) cost-open; Fig 12 :125-130 (two currencies do not add) → (d) description-vs-composition split.

**Audit result:** NOT BANKED (dial_48–69, WATSON-2..10 checked; closest prior — wall-A 4-way cycle bond — diverges: feature-added vs transform-retyped, receipts in §3).

**Path map:** L1 ✓ / L2 priced-conditional / L3a+L3b external-open (dial_69) / L4 regression-target / L5 priced-or-open. The shape is L5's input, L3's test target.

**Doppler:** numeric N unchanged (Θ(1) carried, honestly); shape-track narrowed from "another family to try" to a named, pre-committed bond transform with two arms (ORTH parity / IRM_L1 dense) and a priced non-solution escape hatch.

---

## Receipts

- **Build: NONE** (records only; no Lean edits; no build slot; no Python ground tests — dial_69 runs in parallel).
- **HEAD:** `88be76a6` at start.
- **Sources (primary figures first):** `watson/FIGURES_TEXT.md` (Figs. 2, 6, 8, 9, 10, 12, 13, 14, Operators, Symbols — quoted by line); `papers/findings_meaning.md`; `papers/loop_settlement_dial_67.md`; `papers/loop_settlement_dial_68.md`; `papers/watson_wall_a_residual.md`. C1–C6 as given in the task brief, not re-derived.
- **Committed file:** `papers/watson_T_shape_derivation.md` only.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.
