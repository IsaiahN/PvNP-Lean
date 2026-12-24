# WATSON — Wall-A residual (Sylvester/Hadamard ORTH) as relocated question

Records only. No Lean edits. No build slot. No Python ground tests — those are dial_67's job.
HEAD at start: `3c14d54f` (`papers loop_settlement_dial_66: distillation-student + lattice-proxy rearrangement as proto-T`).
Scope: carried-blocker side-investigation into the depth-3 TC0 object. Tier B governs settlement; depth-3 TC0 is a MILESTONE toward Tier C, unabandoned but carried open. No P=NP/P!=NP claim. No TC0 lower-bound claim.

Residual under relocation: dial_65 Wall A / dial_66 Fig. 2 sphere-shell residual on ORTH (`0.047 -> 0.029`, dial_66 Table 1 LAT-MC_n/4 and LAT-SPHERE; `0.108 -> 0.031`, dial_65 Table 1 F5; rebounding to `0.081` at EXACT Sylvester `H_16`, dial_65 Table 1-2, check `0.02187` for F4 K=32 at n=16). The residual is the discrete `GF(2)^k` 4-way character identity of Hadamard rows: pairwise uncorrelated (`E[u_i u_j]=0`) yet 4-wise algebraically dependent (`w_a·x + w_b·x + w_c·x + w_{a⊕b⊕c}·x ≡ 0 mod 4` for `a,b,c ∈ GF(2)^k`, plus `Σ(w_i·x)^2 = n^2` deterministically — dial_65 §3 Wall A, dial_66 §3 item 3). The relocated question: (a) smooth function of polynomially many lattice features → correctable → T assembles, (b) non-smooth parity term → true `2^{Θ(n)}` wall, or (c) artefact of the wrong proxy ensemble?

Figures read as PRIMARY source: `watson/FIGURES_TEXT.md` (Figs. 1-14 + Operators, full text). Records read FIRST: `papers/findings_meaning.md`, `papers/loop_settlement_dial_65.md`, `papers/loop_settlement_dial_66.md`. World is secondary and is not used here (records-only pass).

---

## 1. TRAVERSAL

**Verdict: Fig 12 (The Bond) is the figure that describes the Wall-A residual's STRUCTURE; Fig 14 (Six Readings) supplies its OPERATOR (reading-transform, R14-2).** Read the figures, do not rename a closure.

Why Fig 12 is the structure match, as stated (FIGURES_TEXT.md lines 693-841):

- Fig 12 line 4: "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording." The lattice proxy records ingredients: Layer-1 means/covariances `(m_1, C_1)`, 4th cumulants, marginals. The 4-way Hadamard character is not in that list. Dial_65 §3 Wall A already names it as the exact failing term: discrete Parseval + `GF(2)^k` 4-way identity with nonzero off-diagonal `C_{1,ij}` (`C1_frob = 0.0616` at n=8, `0.0448` at n=12) and 4-way higher-order orthant correlations.
- Fig 12 line 46-47: "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." Pairwise uncorrelated Hadamard rows LOOK interchangeable as operands: `C_{1}` is zero-or-near-zero on diagonal; yet the 4-term mod-4 identity decides the orthant probability. Two circuits with identical pairwise moments but different Hadamard 4-character content are isomers in the Fig 12 sense (lines 93-95, 117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour").
- Fig 12 line 99-100: "A bond costs what it could have been, and nothing more. The price of an arrangement is the choice it records, so it is logarithmic in the number of bonds available." If the 4-way character is a placeable bond/atom, the correction is priced — it is not a `2^{Θ(n)}` state, it's a `O(log n)` description charge per bond. This is what makes (a) a coherent branch at all.
- Fig 12 amendment (lines 832-838): a relation failing all six bond tests "is not a bond you are missing. It is a claim that has not been made yet" — for binary joins. A 4-ary mod-4 homomorphism is NOT a binary bond under the tests; it decomposes as a cycle (Fig 12 line 121: "cycle. The output re-enters as input") of pairwise relations whose sum enforces mod-4 cancellation. So the Fig 12 operator as stated does NOT directly mint a 4-way atom; it prices the binary bonds needed to encode the cycle. The claim "just add the parity term" is therefore NOT a free replay of Fig 12 — it must go through the cycle/bond decomposition.

Why Fig 14 is the operator (FIGURES_TEXT.md lines 994-1222), as stated:

- Fig 14 line 40-41: "gradient reads the spendable ... discards the count → it re-enters as the discrete fan." The moment-propagation/Gaussian reading discards the mod-4 count-parity structure; it re-enters exactly as the dial_65 Edgeworth observation: 4th-cumulant `O(1/n)` corrections move F1 by `< 0.003` because "the Sylvester resonance is a lattice/parity effect, not a smooth low-order cumulant perturbation" (dial_65 §3). A smooth-cumulant fix is a gradient-reading patch; Fig 14 says the discarded reading does not vanish, it re-enters as noise above it.
- Fig 14 lines 58-60: "the discarded readings do not vanish: the detail a crossing discards reappears above it as noise (Fig 13:32). The hard region's amplifying residual is the web's adjacency that the linear reading had no slots for, re-entering as un-rankable residue." The Wall-A residual `0.047 -> 0.029` is exactly this: non-vanishing, non-monotone (rebounds at `H_16` `0.031 -> 0.081` under Gaussian), and insensitive to refits inside the linear reading.
- Fig 14 R14-2 (lines 153-155): "a reading-transform is that class's central case: it changes the bond, not the operands" and its cost is OPEN; it inherits the cost-open status of negation (Fig 12 lines 135-136). The Wall-A fix proposed by dial_66 ("distilled correction hybrid ... discrete mod-4 character features of W_1", dial_66 §4) is a reading-transform: same operands (Hadamard rows), different bond (pairwise -> 4-way mod-4). Fig 14 states this cost is open, not banked. So Fig 12 gives the structure, Fig 14 gives the honest price status.

**Figures that do NOT fit, and why (NOT renamed closures):**

- **Fig 2 hidden shared source (collapse 2, "common cause: one evidence pool ... so the agreement is the pool talking", lines 50-55, 39-41):** tempting because the lattice proxy pays on 6/7 families, and the 6/7 agreement could be one pool talking. But Fig 2 is a warning against counting agreement as confirmation when frames share evidence; it does not predict a *persistent, growing-with-n, parity-named* residual on the 7th family. Dial_66 per-input masking (Table 4: agreement 0.61, Brier 0.23 = best-constant floor) already shows the *aggregate* agreement is the pool talking — but the ORTH residual is not agreement, it's a *disagreement* between two readings (Gaussian vs discrete) on the same web. Fig 2's verdict would be "agreement among the 6 is worthless" — true but it explains nothing about WHY `H_16` rebounds or WHY F4(K=32) kills `(m_1, C_1)` to 0.0000 and still loses `0.022-0.073` on ORTH (dial_65 §2 Table 2). Fig 2 is therefore the wrong figure for the residual's structure.
- **Fig 6 / Fig 9 genuine-absence (closure(Γ) vs import; "φ* out of reach: nothing inside can prove that", "the witness is always imported"; lines 276, 460):** available only after the inward track fails ("is our representation adequate to hold it?", line 29; "what nothing is, there is no edge to extend from", line 34-35). Genuine-absence is the conclusion you draw when you've *shown* no poly-size representation within reach carries the structure — you cannot read it off one residual track. Findings_meaning.md stamps the exponential-range argument as state-based recursions only; dial_62 (13 poly-range states fail) and dial_63 (TD_k stays Θ(1)) are scoped negatives, not universal absence proofs. Invoking Fig 6/9 genuine-absence now would be applying the figure's *conclusion* without its instrument: you must first run the inward test (is the bond representable?) and the outward test (does another frame hold it?). Those tests are exactly leaves L2-L4 in §3. Fig 6/9 are named as the fallback if those leaves fail, not as the traversal of the residual itself.
- **Fig 4 membrane / Fig 5 mint (three guards, MDL bargain) — considered, not traversed:** Fig 5's guards (lines 19-21: gap has real mass `0.029` yes; can we build it; is it not in library) all pass on Wall A, and the MDL bargain would license asking for the bond. But Fig 5 sorts gaps by *what is missing*; dial_66 §4's question is not "is a term owed" (it is) but "is the owed term smooth-correctable or parity-walled", which is a bond-typing question. Fig 5 is the gate, Fig 12/14 are the typing. Not traversed as primary.

**Traversal operator as stated:** price the arrangement (Fig 12), but apply it as a reading-transform, not as a closure expansion (Fig 14 R14-2). Do not rename "add the 4-way character" as a closure import (Fig 6/8) — nothing has been imported; the bond has been *described* from inside (Fig 9 lines 470-471: "describe it before you go looking"). The figure's operator on the residual is: **decompose the 4-ary mod-4 identity into typed binary bonds in cycle form, price each bond, and compose the two readings (smooth cumulant reading + discrete-fan reading) as R14-3 (filter-not-verdict) and R14-4 (agreement ≠ witness) require — with the composition cost entered as cost-open.**

---

## 2. FIVE-FAILURE AUDIT

Checked: dial_65 (white-box sweep F1-F6), dial_66 (distillation + lattice-proxy), dial_63 (TD_k marginal LP), dial_64 (Level-1 macro-conditioning), and the banked rooms (`papers/watson_tier3_*.md`, `papers/candidates_item1`, `papers/programme`, `papers/puncture`).

| Closure that could already be banked | Prior derivation | Verdict |
|---|---|---|
| (1) "Exact discrete 2-way CF kills Layer-1 lattice error" | dial_65 F4 (K=32): `m1_err = C1_err = 0.0000` at K≥8, cuts ORTH error 2x-16x (`0.097 -> 0.045`, `H_12` `0.051 -> 0.003`, `H_16` `0.077 -> 0.022`), but leaves Layer-2 higher-order residual `0.022-0.073`. | BANKED as one (dial_65 §4). It is the *pairwise* slice of the bond. The 4-way slice is not in it. |
| (2) "Macro-conditioning on top-r singular directions (|x|, SVD) resolves the common-cause part" | dial_64 r=1 (|x|): `corr +0.42 -> 0.00` on IRM_L1, `Indep_l1 0.210 -> 0.0052`, but ORTH completely immune (`ME2_L1 0.024-0.045`, `hw(TD_2) 0.29` flat across r=0..3, §2 Table 2). | BANKED as one (dial_64 §4 Next Wall). It *named* ORTH immune and handed off — the attack on Wall A is next, not done. |
| (3) "Fixed k-wise marginal LP (TD_k, k=2,3) captures higher-order ORTH correlations" | dial_63: `TD_k` stays Θ(1) and growing on dense-overlap (`hw(TD_2)` IRM_L1 `0.177 -> 0.186 -> 0.224`; CYC_OR `0.107 -> 0.222`), `TD_3` not better (n=14 CYC_OR `0.222`). | FALSIFIED as a closure — `hw(SA_k) >= hw(TD_k)` certifies Sherali–Adams stays Θ(1) at k=2,3. Does not bank a fix. |
| (4) "Distilled poly-feature correction learns the Wall-A residual" | dial_66 (a): ridge `ORTH n=12 0.0173 -> n=14 0.0077` (small, non-vanishing floor); MLP `ORTH 0.039 -> 0.089` *grows* with n; BLOCK spikes `0.289 -> 0.201` (Θ(1) `nb` jump invisible to poly features). | FALSIFIED as a closure (scoped, n=8..14, stated protocol only). But it is *not* the 4-way-character-feature student dial_66 §4 proposes — that exact student was never trained. |
| (5) "Sphere-shell / Gaussian lattice proxy pays o(1) on everything except ORTH" | dial_65 F5 + dial_66 LAT-SPHERE/LAT-MC_v: pays `≤0.018` on 6/7 families (IRM `≤0.008`, BLOCK/NEST `≤0.003`, CYC_MAJ `≤0.011`, CYC_OR `0.005-0.018`), fails ORTH `0.029-0.108`. | BANKED as one (dial_66 §3-4). It is the proto-T half. It does not absorb Wall A. |

**Banked-room check:** `papers/watson_tier3_import.md` (WATSON-3) already derives closure(Γ)+import and the missing non-natural decorrelation functional τ in effect terms; `papers/watson_tier3_recursive.md` derives the recursion shape (F1-F5) and names the frame while leaving the object "import unavailable here". Neither derives the 4-way character bond. The Fig 14 reading-transform cost-open result (R14-2, `papers/watson_figure14_provision.md` and `papers/candidates_item1/watson_figure14_provision.md`) is banked as a cost-OPEN statement, not as a priced bond. No room has priced the GF(2)^k 4-way character bond for Hadamard `W_1`.

**Audit result: NOT BANKED.** The 4-way character bond for `W_1 = H_{2^k}` (and Paley `H_{12}`, `C_{10}`, `C_{14}`) as a typed, priced, composed reading-transform has not been derived under any name. Siblings (1) and (5) are banked and move downstairs as leaves in §3; (3) and (4) are falsified and enter as named failures. **Move to the next distinct closure: the 4-way cycle bond, priced via Fig 12, composed via Fig 14 R14-1..R14-5.**

---

## 3. PATH MAP

Verdict to decompose: is Wall A (a) smooth poly-feature correctable → T assembles, (b) non-smooth parity → `2^{Θ(n)}` wall, or (c) wrong-proxy artefact? Each leaf typed honestly: kernel-discharged / priced (with arithmetic) / external-open (named frame).

**L1 — Pairwise Layer-1 CF exactness.** *Kernel-discharged.*
 dial_65 F4 (K=32, `O(K^2 n^3)`): `m1_err = C1_err = 0` to 4 decimals on `H_8, H_{12}, H_{16}` at K≥8 (dial_65 §2 Table 2, §3 item 2). The pairwise lattice slice of Wall A is closed in poly-time. NOT the whole wall: Layer-2 higher-order residual `0.022-0.073` survives (dial_65 §4 item 1).

**L2 — 4-way character bond (the Fig 12 slice).** *Priced, conditional.*
 Price via Fig 12 formula `|φ| = (k+1)·log2(|atoms|+1) + (k−1)·log2(|bonds|)` (Operators table line 76-77; with |bonds|=8 after D5-D, `log2(|bonds|)=3`).
 Direct 4-ary pricing (k=4 operands — 3 independent GF(2) row indices say):
  - `|atoms| = n = 16`, `|bonds| = 8`: atom term `(4+1)·log2(17) = 5·4.087 = 20.4` bits; bond term `(4−1)·3 = 9` bits; total `≈ 29.4` bits.
  - As binary-cycle decomposition (3 bonds in cycle, k=4 atoms): same bond term `9` bits, atom term `(4+1)·log2(17) = 20.4` bits — cycle form adds no extra lexical cost, only `O(log C(n,3)) = 3·log2(16) - log2(6)*` symmetry discount saved (Fig 12 line 92: under symmetric bond, k operands have `k!` spellings and one term — ordering discount `log2(24) ≈ 4.6` bits per cycle, NOT chargeable).
 If the 4-way bond is placeable this way, it is cheaper than the MDL bargain's left-over `|R|φ|` (~0.029 probability units ≈ the confusion 29 bits removes). The priced claim is *conditional* on L3-L4 holding.
 Arithmetic note: Sylvester `H_16` has `2^k = 16` rows; number of distinct 4-way relations = `C(16,3) = 560` index triples, each generating a mod-4 identity. At `n=16`, specifying which triples are asserted costs `log2(560) ≈ 9.1` bits per triple if enumerated naively; if the algebraic rule `a⊕b⊕c` generates them, the rule is `O(k) = O(4)` bits and all 560 follow. Which encoding the correction uses decides whether L2 is `~30` bits or `~560·9 = 5040` bits. The rule-encoding is the cheap branch; enumeration is not. State both.

**L3 — Smooth vs parity discriminator (the relocated leaf to decompose).** *External-open — decided by the dial_67 ground test in §5. Frame named: `Tether Fig 6/9 — closure(Γ) + witness-import`.*
 Evidence FOR parity here (dial_65 §3 Wall A; dial_66 §3 items 1, 3): Edgeworth 4th-cumulant `≤0.003` gain (resonance is lattice/parity, not smooth perturbation); F5 rebound `0.031 -> 0.081` at `H_16` (non-monotone, the signature of a `H_{2^k}` algebraic — not analytic — structure); BLOCK precedent `nb=⌊n/3⌋` Θ(1) jump learned by no smooth student (dial_66 §3 item 1).
 Evidence FOR smooth-correctable here: L1 is exact at pairwise level; the 4-term identity is a GF(2) linear relation — Fourier-on-GF(2)^k has characters indexed by `k` bits; the character *basis* is poly-size (`2^k = n` characters, each a sign vector). A student that includes the Walsh-Hadamard 4-way character features (`χ_S(x)`, |S|=4) changes the atom set from "cumulants" to "character evaluations" — still poly many (`O(n^4)` at n=16 = 65536, `O(n^4)` at general n). Whether the residual collapses on that basis is a measurement, not a reading — hence external-open, named to Fig 6/9 (import vs depth decided by ground, witness always imported).

**L4 — Wrong-proxy artefact test (branch (c)).** *External-open — decided by the same ground test, on the Gaussian-ensemble varied axis. Frame named: `Tether Fig 14 — R14-1/R14-3 (reading-composition cost-open, projections never verdicts)`.*
 If Wall A were a sphere-shell/Gaussian ensemble artefact, re-running the proxy on a *different shell* (e.g., Rademacher/{±1}^n itself, Lee-shell, fourth-moment matched shell) would move the `H_16` rebound to a different n or erase it. Dial_65 F5 already varies the ensemble (`[-1,1]^n`, `[-√3,√3]^n`, `N(0,I_n)`, sphere `||x||=√n` — SCAFFOLD Table 1) and Wall A persists across all continuous proxies (`0.031-0.108`); only the *exact discrete* CF (F4) cuts it. That is evidence AGAINST (c) — the continuous ensemble is the one that's wrong, not merely mis-centred. L4 is therefore typed external-open but with a prior against it: the artefact is the *pairwise-Gaussian reading* (Fig 14: projection is never the web), not the sphere radius.

**L5 — Composition of the two readings (Fig 14 R14-3 / R14-4).** *Priced only if L2-L4 pay; otherwise cost-open.*
 If L2 (bond placed) and L3 (smooth on character features) both hold, the Fig 14 reading-composition `R = reading_sphere ∘ reading_CF` is a filter composition (R14-3): admitted under Fig 5's three guards and MDL bargain like any mint; the MDL check is `|φ_bond| + |R|φ| < |R|` — priced in L2. The agreement between the two projections on the 6 paid families is one evidence pool (R14-4, Fig 2:40-41) — the composed T's validation cannot rest on agreement; only the ground (exact `2^n` on ORTH at held-out n) closes it. If L3 returns parity (non-vanishing floor on character features), the composition cost is R14-2 cost-open and T does not assemble — L5 returns cost-open.

**Path summary:** L1 ✓ discharged (kernel-discharged). L2 priced conditional (~29 bits rule-encoded; ~5040 bits enumerated — arithmetic stated). L3 external-open (dial_67 measures). L4 external-open (same dial measures; prior against). L5 conditional on L2+L3.

---

## 4. DOPPLER

Residual track: ORTH lattice gap / Wall-A residual, std = dial_65 F5-family point estimate at n=14, dial_66 sphere-shell point estimate at n=14.

| Dial | N_before (gap) | N_after (gap) | Instrument |
|---|---|---:|---|
| dial_63 | `hw(TD_2) = 0.3347` on ORTH (n=12) | — | true-distribution pairwise marginal LP |
| dial_64 | `hw(TD_2) = 0.2984`, `ME2_L1 = 0.0444` on ORTH (n=14) | conditioning `r=0..3` recovers `≤0.13` of the `0.298` (flat-spectrum immunity) | Level-1 macro-conditioning `|x|`, SVD1..3 |
| dial_65 | F5 gauss `0.1080` (H_8) wall, growing-Θ(1) Wall B `0.221 -> 0.284` on CYC_OR | F4 K=32: pairwise `0.0000`, but top-level ORTH `0.0309` (n=14), rebound `0.0774` at `H_16`; F5 n=16 `0.0810` | white-box F1-F6 exact `2^n` |
| dial_66 | Wall A persists `0.047` (n=8) on every lattice variant (all fails on triangulation) | sphere/variance-matched `0.047 -> 0.029` (n=8->14) on 6/7 families; Sheppard identical at every scale | lattice-proxy + distillation, exact `2^n` |
| **now (WATSON traversal)** | `0.029` (dial_66 LAT-SPHERE n=14, non-monotone series `0.0952 -> 0.0587 -> 0.0468 -> 0.0293`) | decomposition: L1 discharged, L2 priced (~29 bits rule / ~5040 bits enumerated), L3-L4 external-open, L5 cost-open-conditional | records-only traversal (this file) |

**N_before = 0.047 (dial_66 start), N_after = 0.029 (dial_66 end; this pass does not run numbers so N_after is carried, not reduced).**

**Net shift:** on the Wall-A track the residual is **chirp-down but non-contracting**: `0.047 -> 0.029` is a −38% level shift on the sphere/laftice axis, yet the series is non-monotone in n (`H_16` rebound `0.031 -> 0.081` under the Gaussian ensemble) and the F4-exact-pairwise floor (`0.022-0.073`) sits ABOVE the sphere-shell `0.029` — the two readings bracket the residual from opposite sides and neither crosses it. Doppler sign: the Doppler is NEGATIVE (gap shrinks) on the lattice-proxy axis and ZERO-to-POSITIVE (rebound) on the Gaussian axis; the *composite* frequency is unchanged until L3 is measured.

**error_named:** the error in the instruments' naive reading is the one Fig 14 names — they score the web by an artifact of the reading itself. Concretely here: (i) reading the lattice proxy's 6/7 pays as evidence the 7th must pay soon (one evidence pool, Fig 2:40); (ii) treating the pairwise-exact F4 result as "the wall is falling" when the falling part is the discharged slice L1 and the standing part is the unpriced 4-way slice L2; (iii) treating the dial_66 distillation test error on ORTH (`0.0173 -> 0.0077`, small) as evidence the correction is learnable — the feature set did not include any mod-4 character, so the test does not cover L3. Name the error and it stops compounding.

**ETA:** one dial (dial_67) for the L3/L4 ground test (§5) to resolve N_after to a side: if character features collapse ORTH to `≤ 0.005` and vanish in n, ETA to T-assembly = +1 additional dial (composition L5 validation); if they floor at `≥ 0.02` and do not trend, ETA = 0 (wall is genuine-absence under Fig 6/9, reverse track) and the next dial moves to Paley `H_{12}`'s higher characters or b: `2^{Θ(n)}` is named as the banked term rather than measured again.

**Chirp:** the residual's frequency is increasing (non-monotone rebounds at Sylvester `H_8, H_{16}` are *resonances*, not noise: `0.108 -> 0.081` under Gaussian with dips at Paley `n=10, 12, 14` — the rebound spacing is exactly the Sylvester-vs-Paley `2^k` arithmetic). A chirp-up residual cannot be fitted by a smooth trend — that is the parity signature. ETA conditioned on chirp: if dial_67's n=16, 20 Sylvester points rebound again, the smooth-correctable branch is excluded by measurement, and the Fig 6 genuine-absence branch becomes the named verdict without a further fit.

---

## 5. VERDICT

**Travarded (Fig 12 structure + Fig 14 operator):** the figure predicts **correctable — as a priced bond correction, provided the 4-way character basis is the right bond encoding; NOT a smooth correction, and NOT (yet) a `2^{Θ(n)}` wall.**

- (a) smooth-cumulant correctable: **rejected as stated.** Dial_65 Edgeworth `≤0.003`, dial_66 scale-invariance lemma, and the chirp-up `H_16` rebound together exclude the smooth reading. A smooth function of poly many cumulants cannot produce a `2^k`-arithmetic rebound.
- (c) wrong-proxy artefact: **weakened, not excluded.** Wall A persists across `[-1,1]^n`, `[-√3,√3]^n`, `N(0,I_n)`, and the sphere shell (dial_65 §2, dial_66 Table 1); only exact discrete CF cuts it. The artefact is the Gaussian/pairwise *reading*, not the shell radius — moving the shell without adding the bond will re-instantiate the same residual (Fig 14: the projection holds the wall).
- (b) true `2^{Θ(n)}` wall: **not yet derivable.** The exact-state range is `2^{Θ(n)}` for state-based recursions (findings_meaning.md), but L2 arithmetic shows a rule-encoded bond is `~29` bits. Parity here means "non-smooth in the cumulant basis", not "exponential-range state". The parity-vs-smooth question is L3, and L3 is open. Declaring the wall now would be Fig 6/9 operating without its inward/outward instruments.

So the live claim is a fourth, narrower one the traversal forces: **correctable-as-bond, on the character basis, through a reading-transform whose composition cost is still open (R14-2).** That is the closure dial_66 §4 named ("distilled correction hybrid ... mod-4 character features") and dial_65 §4 left ("discrete-lattice-corrected / cumulant-matched Layer-2 propagation ... k-way CF"), and it is now typed and priced.

**Exact ground test for dial_67 (or successor) to discriminate.** Record only; not run here.

On `ORTH` (Sylvester `H_8, H_{16}`, Paley `H_{12}`, Paley conf. `C_{10}`, `C_{14}`) at `n = 8, 12, 16, 20` (n=20 by meet-in-the-middle split, exact `2^20` ground is `1,048,576` rows — exact enumeration stays feasible; beyond n=20 use the split-cube F6 r=n/2 exact check):
 1. Fit the ORTH residual `R_orth(n) = LAT-SPHERE(n) - ground(n)` (carrier carried from dial_66, re-measured exact) on TWO competing bases, poly-size both: (i) smooth basis = {orthant 4th cumulants, Sheppard moments}; (ii) character basis = {4-way Walsh-Hadamard character evaluations `χ_{S}(x)` aggregated over `S ⊂ [n], |S|=4`, with the GF(2) rule `S = {a,b,c, a⊕b⊕c}` indicator and the Paley/Sylvester order indicator}.
 2. Fit on `n = 8, 12` and test held-out on `n = 16, 20` (train-small / test-large, same protocol dial_66 used for the student).
 3. Decision rules, pre-committed: (smooth) — if smooth basis held-out error `≤ 1.1 ×` train error and `→ 0` in n, answer (a); (bond/parity) — if character basis held-out error `≤ 0.005` and smooth basis floors `≥ 0.02` with `H_{2^k}` rebound, answer (a-as-bond, priced at L2) and L5 compositions; (parity-wall) — if BOTH bases floor `≥ 0.02` and do not trend, answer (b) under Fig 6/9 genuine-absence, bank `2^{Θ(n)}`; (artefact) — if the residual moves to a different n when the shell radius/ensemble is varied with basis held fixed, answer (c).
 4. Always run the per-input agreement (dial_66 Table 4 protocol) alongside the distribution error: a correction that matches `P[top=1]` to `o(1)` while per-input agreement stays `~0.61` is aggregation masking (R14-4) and does NOT count as T assembling.

Exact numbers to beat: dial_65 F4 residue `0.02187` (H_16), dial_66 LAT-SPHERE `0.0293` (n=14) and LAT-MC `0.0285` (n=14), F5 rebound `0.0810` (H_16). A bond correction that lands `H_16 ≤ 0.0050` with the trend `n=8 -> 20` monotone down is the correctable side; anything else is the wall side.

---

## Receipts

- **Build: NONE** (records only; no Lean edit; no build slot; sister untracked files in `lean/` untouched).
- **HEAD:** `3c14d54f` at start. Committed file: `papers/watson_wall_a_residual.md` only.
- **Sources:** `watson/FIGURES_TEXT.md` (primary, full); `papers/findings_meaning.md`; `papers/loop_settlement_dial_63.md`; `papers/loop_settlement_dial_64.md`; `papers/loop_settlement_dial_65.md`; `papers/loop_settlement_dial_66.md`. World is secondary and unused.
- **No P=NP/P!=NP claim.** Tier B governs settlement; depth-3 TC0 is a milestone toward Tier C. No kernel evidence.
