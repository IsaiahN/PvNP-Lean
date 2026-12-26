# WATSON (strict, figures-primary + KK physics) — re-derive T as a Kaluza-Klein dimensional reduction

Records only. NO Lean edits, NO build slot, NO Python.
HEAD check `git log -1`: `3f368a62` (`papers: settlement dial_73 - unit-ladder remainder chaining breaks on ORTH/BLOCK at every step size …`).
Read FIRST: `watson/FIGURES_TEXT.md` (PRIMARY), `papers/findings_meaning.md`, `papers/watson_T_shape_derivation.md`, `papers/banked_nway_lockstep.md`, `papers/loop_settlement_dial_72.md`, `papers/loop_settlement_dial_73.md`. Wall-A: `papers/watson_wall_a_residual.md`. Audit range: dial_63–73, mint_33–46.

KK CORE (the move applied, per brief): a theory with an extra microscopic dimension compactified on S¹; below the compactification scale an observer sees a 4D effective theory whose "gauge bosons" are the KK excitation levels (quantized momentum around the circle) — internal labels carried by the compact fiber; reduction derived (`g = g₄ + Φ²dy²`, integrate over fiber), not postulated. No new physics is claimed below: every object named in §2 is already in the banked record; KK is the organizing wrap.

---

## 1. TRAVERSAL per figure (one line each, applied to T)

- **Fig 12 (bond = fiber):** operator — typed relation between operands, unrecoverable from them (Fig 12 :46, :99-100, Operators :77 `|φ|=(k+1)·log₂(|atoms|+1)+(k−1)·log₂(|bonds|)`) → T's hidden-layer bond is the compact fiber: the internal label that distinguishes isomers with identical count statistics.
- **Fig 14 (reading = projection):** operator — reading-transform R14-2 "changes the bond, not the operands" (Fig 14 :153-155), projection never the web (Fig 14 :57-58, :87) → the counting reader's recursion is the 4D effective theory read off T by projecting out the fiber; it is complete for one question, blind to the rest.
- **Fig 13 (tower = remainder per level):** operator — lockstep alternation, each crossing discards detail which "re-enters as noise" / remainder (Fig 13 :27-32, :88-89) → the n-way levels are candidate KK tower levels, each level's discarded fine structure is the next level's input — **as Fig 13 states it. dial_72/73 measure this identity FALSE (see §2d); the tower shape below carries that falsification, it does not assume the identity.**

## 2. DERIVE the T-KK shape (ordinary term, wrapped as KK reduction)

Starting point (from `watson_T_shape_derivation.md` §2): T is a bond-changing reading-transform on a bonded arrangement — same white-box operands, bond re-typed flat-exchangeable → χ-class, before EXCH fires, count-functional preserving, poly description, open composition. The KK wrap re-types that same object:

**(a) Bulk** = the depth-3 threshold circuit + its weight space: exact `(W₁,b₁,W₂,b₂,w₃,b₃)`, ground `2ⁿ` inputs with pre-activations `V` (dial_65 §1, cross-validated dial_65→68; findings_meaning.md §setup). In KK language the bulk theory is the full `(4 + fiber)` dynamics; its content is the joint law of the read (hidden) layer — range `2^{Θ(n)}` (findings_meaning.md L53-55). Not a state T carries: the domain T acts on.

**(b) Fiber** = the hidden layer's parity-class structure of the read layer — the compactified direction. Concretely: whole-subset parity class `a₁⊕…⊕a_{2^j}=0` + partition typology (banked_nway_lockstep.md L12-24); on Sylvester ORTH the GF(2)ᵏ character labels, `k=log₂n` (dial_67: off-class moments exactly 0). Compactness = the fiber has finitely many classes at fixed order j (n+1 count classes × `2^k=n` parity labels), so the fiber volume is poly at the order T is tested. The KK "circle" is this class set: periodic in the sense that re-entering it returns to a class, not to a new joint atom.

**(c) Moduli** = the χ/bond parameters: count classes, partition types at each order, parity/parity-pattern labels, i.e. the bond vocabulary of Fig 12 (Operators :77). Moduli Φ in `g = g₄ + Φ²dy²` correspond to the bond-label choice per operand-pair; the KK scalar (the fiber size) is the log-price `log₂|bonds|`. The reduction is derived as Fig 12 prices it: the 4D effective description costs `(k+1)·log₂(|atoms|+1)+(k−1)·log₂(|bonds|)` — integrating over the fiber charges only the fiber's choice-size, which is exactly why the 4D state range is poly while the bulk joint range is `2^{Θ(n)}` (T_shape_derivation.md §2b). This is the derivation, not a postulate: no bulk field is written down beyond the measured `(partition, parity, xor-pattern)` cells.

**(d) KK tower** = the n-way lockstep LEVELS indexed by order m (2,4,6,8,16 … unit 2..10): each level is a remainder from the level below in Fig 13's sense — **with the banked correction**: dial_72 Table 3 / dial_73 Table 2 measure the remainder-identity FALSE at every non-vacuous link (precision exactly `0/10192` 4→6, `0/181540` 6→8; unit links `0/12600 … 0/2305777902` n=16; expansion-independent across σ). New distinctions at order m+2 appear ex nihilo; they are refinements of already-consumed distinctions (83–90% at m=8, dial_73 Table 4), not promotions of discarded ones. Tower masses = bond storage B(m): level-T (type) budget `B_T`=2,6,14,30 (m=2,4,6,8, n=16, dial_72 Table 1) — **poly at ≤6, exponentially growing in m (doubling per +2, dial_73 Table 1) — while level-X (xor bitmap) budget `B_X`=2,9,93,2519,10630 is exponential ≥8** (dial_72 Table 1; banked_nway_lockstep.md L26-34 "exponential in the order index j"). So the KK tower's masses are **not** the KK spectrum `m_n=n/R` (equal spacing set by one radius R): the spacing here is set by two different storage laws — poly type up to order 6, bitmap-exponential from order 8 — and the tower does not close as a remainder chain (dial_72 §3 item 2: "the wall sits between orders (at 6), not inside the remainder chain"). The KK wrap is therefore a **tower of readings with a measured break between levels 6 and 8**, not a derived KK spectrum; claiming the Fig 13 identity for it is the one move this record refuses.

**(e) 4D observer** = the counting reader consumer: `countState`, `P[top=1]` (T_shape_derivation.md (c); findings_meaning.md §setup). Below the compactification scale (= at poly budget, m≤6 type reads) this observer sees an effective theory — the EXCH recursion on the re-bonded layer — whose "gauge bosons" are the KK levels ≤6. It never sees the fiber directly (Fig 14 :57-58: projection is never the web); the fiber labels re-enter for it as the residual (Fig 14 :59-60, :40-41 "discards the count → it re-enters as the discrete fan"). At m≥8 the observer's effective theory is incomplete by the measured spread `1.9e-6` (m=8), `1.9e-8` (m=16) — the KK modes it cannot resolve are not absent, they are above its compactification scale at exponential price.

## 3. RADIUS BOUND (the discriminator)

KK: "no excitations below 1 TeV" bounds the compactification radius R (heavier towers ⇔ smaller R). Banked analogue:

**"No bond below `2^{n/2}`"** — dial_68 §2 Table 3: ORTH layer-1 bisection rank `5→26→64→128 = 2^{n/2}`, min bond `2^{Θ(n)}`; fixed-D=8 error Θ(1) (`0.017→0.165→0.119`). This is the banked lower edge on any SMOOTH bond: the fiber's smooth section cannot be resolved below `2^{n/2}` labels. It bounds the radius in the same posture as the TeV bound: an absence below a scale, not a measured spectrum.

What would bound the radius (falsifier of the bound): **a poly-bond T** — a bond vocabulary of size poly(n) whose 4D projection is exact (error ≤0.005, monotone-down) at order ≥8 on ORTH. That would be the KK bound holding with a small tower: T_shape_derivation.md §2b shows it is *compatible* with the exponential joint state only on the discrete-label reading (parity characters, `2^k=n` labels on Sylvester), and dial_72/73 show it is *not* achieved by type (splits at 8) nor by any σ ladder. So: the radius is bounded below by `2^{n/2}` smooth labels (dial_68); a poly discrete-bond T would move that bound to poly — currently open (R14-1/R14-2), pre-committed test dial_69 L3a, ungrounded in this records-only pass.

## 4. FIVE-FAILURE AUDIT (vs banked records)

Checked: dial_63–73 (all `papers/loop_settlement_dial_*.md`), mint_33–46 (`papers/loop_frontierb3b_mint_*.md`), `papers/watson_wall_a_residual.md`, `papers/watson_T_shape_derivation.md`, `papers/banked_nway_lockstep.md`. No renamed closure: every prior derivation is checked on its own operator, not re-typed.

| # | Candidate prior derivation | Verdict |
|---|---|---|
| 1 | dial_63–66 marginal/conditioning/white-box/distillation (TD_k Θ(1), \|x\| split, F1–F6 two walls, lattice 6/7 + anti-vanishing student) | Failed candidates, ingredients-only (T_shape_derivation.md §3 #3). None bonds the fiber. KK wrap adds no new ingredient — displaces none. |
| 2 | dial_67 RM(1,k) weight-only (1/22, 1/46) + dial_69 equality-pattern pricing + 8-way split | Prices the fiber's labels (who lives on the circle) order-by-order; breaks the tower at 8 (xor pattern, dial_69). The KK "tower masses" in (d) are exactly this pricing. Not displaced — consumed as (d)'s data. |
| 3 | dial_68 tensor contraction (pays 4/6, `2^{n/2}` on ORTH) | Prices *keeping* the flat bond (T_shape_derivation.md §3 #5). The KK wrap prices *changing* it; the `2^{n/2}` number becomes the radius bound in §3. Divergence documented there. Not displaced. |
| 4 | dial_72/73 n-way consumer + lockstep identity | **Falsifies the Fig 13 remainder identity** the KK tower would otherwise assume (§2d). This record's tower is therefore *additive to*, not a rename of, banked_nway_lockstep.md (which states the identity as general form; dial_72/73 measure it false — the KK wrap inherits the measurement, not the claim). |
| 5 | mint_33–46 (Alman-Williams, RS/DNF, Fourier, local-limit, Kane-Williams field closed mint_40, CTW/covering refutes, AW15 recursion stages) | Frontier-B3b symmetric-threshold / whole-cube track — a **different circuit object** (restricted symmetric LTFs, Tier B→C milestone), not the general depth-3 read layer. mint_35's "EO fiber route REFUTED as weight-independent path" is the closest lexical neighbour (fiber) and is a *refutation* of a weight-independent fiber, which is why (b) here is white-box/weight-indexed, not weight-independent. No overlap: displaces nothing. |
| — | wall-A 4-way cycle bond (~29 bits, `watson_wall_a_residual.md`) | Feature-shaped correction (added term). The KK wrap types that feature as the fiber's lowest KK mode (m=4). Divergence same as T_shape_derivation.md §3 #4: feature-added vs transform-retyped. Not displaced — demoted to a mode. |
| — | T_shape_derivation.md (Fig 12+14 transform) | **This record is ADDITIVE to it.** It re-wraps the derived T in KK vocabulary ((a)–(e)) and adds the radius bound (§3). It displaces **no room**: the priced-or-open leaf, the two arms (ORTH parity / IRM_L1 dense — on IRM_L1 the fiber has no labels and the tower is silent, T_shape_derivation.md §2b), and the open composition cost are carried verbatim. |

**Audit result: NOT BANKED as a new closure; ADDITIVE wrap of a priced-or-open object.** No dial_63–73 / mint_33–46 / wall-A room derives the KK-typed T ((a)–(e)) or the radius bound; none is contradicted by it.

## 5. PATH MAP + DOPPLER

**Path map** (decompose "exhibit KK-T" — one live leaf, rest carried):
- L1 bulk operands exact — kernel-discharged (dial_65 §1, carried).
- L2 fiber labels defined (count × parity classes) — priced conditional, Fig 12 (T_shape_derivation.md L2: ~29.4 bits rule-encoded at n=16; ~5040 bits enumerated).
- L3a ORTH arm — external-open, frame `Fig 14 R14-1/R14-3`; pre-committed: post-transform error ≤0.005 monotone-down = KK bound holds with poly R; floor ≥0.02 = radius bound stands.
- L3b IRM_L1 arm — external-open, frame `Fig 8 :41-42`; fiber label-less here — KK-T is arm-scoped unless labels are found.
- L5 composition + ground verification — priced-or-open (this record's leaf). No new Python/Lean in this room.

**Doppler** (track: dial_68 `2^{n/2}` → dial_72/73 tower break → this wrap):
- **N_before** = 1 object T, derived, priced-or-open (T_shape_derivation.md: discrete-bond transform, poly labels, open composition) — shape known, tower untyped.
- **N_after** = KK T derived with named (a) bulk, (b) fiber, (c) moduli, (d) tower-with-measured-break, (e) 4D observer; plus the radius bound "no bond below `2^{n/2}`" with named falsifier (poly-bond T).
- **Net shift:** numeric track zero (records only, honestly — same as T_shape_derivation.md Doppler). Shape track: the tower's break point is now a named KK compactification scale (m≤6 poly / m≥8 exponential), and the search narrows from "another family" to "does a poly discrete bond hold the radius bound at m≥8" (L3a).
- **error_named:** (i) *assuming the Fig 13 remainder identity for the tower* — dial_72/73 measure precision 0; the KK spectrum `m_n=n/R` is exactly such an assumption (equal spacing, one R) and is FALSE on the banked numbers — the tower's masses follow two storage laws, not one radius. (ii) *scoring the web by the reading's own artifact* (Fig 14 :90-92) — reading the 4D observer's poly success at m≤6 as the bulk being poly (it is `2^{Θ(n)}`). (iii) *declaring genuine absence from scoped negatives* (Fig 6 :27, Fig 9 :44) — dial_63–73 are scoped to tested families/generators (findings_meaning.md stamps).
- **ETA:** 1 dial for L3a (ORTH poly-bond test at m≥8, exact `2^n` ground) + 1 dial for L5 (composition + dial_68 4-family regression) if L3a passes; 0 on this shape (radius bound stands as banked verdict) if L3a fails.

## Receipts

- **Build: NONE** (records only; no Lean edits; no build slot; no Python).
- **HEAD:** `3f368a62` at start.
- **Sources:** figures primary (`watson/FIGURES_TEXT.md` Figs. 12–14, Operators, Symbols); banked records as named above; C1–C6 from `watson_T_shape_derivation.md` carried as given.
- **Committed file:** `papers/watson_kk_reduction_T.md` only.
- **No P=NP/P!=NP claim; no TC0 lower-bound claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. KK is an organizing wrap over banked measurements, not a physics claim about the circuits.
