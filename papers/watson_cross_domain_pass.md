# WATSON Cross-Domain Pass — Live Residues T-B1 … T-C1

Scope note (research-only): no Lean/Mint/Tier file is touched by this pass.
It fills context/pretext/subtext, partials and the right terms to shorten each
path to import or composition. No P=NP/P!=NP claim is made.

Sources read first (current live residues only, not closed/refuted history):
REMAINING_TASKS.md latest Tier B entries (1DF) mint_131 … (1DH) mint_133
(lines 967–1010, plus the (1DI)–(1DL) follow-ons at lines 1011–1045) and the
Tier C entries (1P-TIER)…(1DL-TIER) tierc-11 … tierc-25 (lines 1179–1369).
Corpus: watson/FIGURES_TEXT.md and watson/THE_FORMULA.md.

Conventions enforced throughout:

- "Search of the problem space" is WATSON's job (where to look).
  "Search of the solution space" is Mint's/TierC's job (which candidate
  survives). The two are never read against each other.
- Sliderule/degree-of-tolerance rule: the tolerance (ε, the 1−ε reading
  fraction, the Dfun89 budget) is fixed before any candidate is tested and is
  never re-widened after seeing a failure. A candidate that misses at the
  fixed tolerance is dead at that tolerance, not "almost". (The corpus has no
  separate sliderule entry; this rule is applied procedurally here and no
  row below re-widens a tolerance.)
- Verdict vocabulary per row: IMPORT-THE-ATOM (names the import),
  DEAD (refuted — corpus or kernel closes it), KEEP-OPEN (minimal remaining
  step, stated in effect-terms). Corpus quotes are verbatim with file+line.

---

## T-B1. Uniformity core — Mint112.PointwiseOnWindow112 alias chain (UniformPointwise167…169 / PerCoinSelector family)

Claim (live): there is ONE selector-free Dfun89-bounded gate per coin reading
thrBit on every window-good x. The residue has only narrowed — Mint131 five-
level budget (REMAINING_TASKS.md:967–976), Mint132 four-level (977–993),
Mint133 five-level (994–1010), Mint134 six-level (1011–1021), Mint139
launch (1022–1024) — never closed: the per-coin gate must read thrBit on every
window-good x, outside the Mint131/132/133/134 explicit budget regimes.
Context from the chain: the canonical-coins reduction
`canonical112_of_pointwise112` (REMAINING_TASKS.md:718–729), the uniformity
posture `UniformPointwise113` (730–741), the per-coin window forcing
`k=0, width > n` unless per-pair (766–778), and the final pinning
`pointwise127_iff_perCoinGate127` + `PerCoinGate127` =
"one Dfun89-bounded gate per canonical coin reading thrBit on every
window-good x" (915–926), capped by Mint140's verdict that the ∀ᶠ families
clause is NOT in closure(Γ) (1034–1045).

| # | Domain | Question in the domain's native vocabulary | Prescription — in this frame, the target is X, not Y | Verdict |
|---|---|---|---|---|
| 1 | Pure Logic | Is there a constructor `∃ P : (coin, j) → PolyF2Gate` with `DegreeBound (Dfun89 n ε) P`, `∀ x window-good, eval (P r j) x = thrBit j x`, fixed before x — and if so which closure already derives it, otherwise which import supplies it? | The target is an explicitly constructed existential witness (a DECIDES form: if the Mint73/Mint89 closure derives it, build the gate; if it does not, import the family), not an alias chain that renames `PointwiseOnWindow112` again. | KEEP-OPEN — minimal step in effect-terms: exhibit one gate per canonical coin, bounded by the Dfun89 sequence actually computed, that evaluates to thrBit on every window-good input; the alias chain (`PerCoinGate127 ≡ Pointwise126`, REMAINING_TASKS.md:924–926) is a relabelling, not a witness. |
| 2 | Chemistry (substrate/bonds, T1-molecule analogy) | Which bond of the composed molecule (sample → NEAR band → interpolator) must be paid for, and what does it cost in description bits? | The target is a bonded arrangement whose bonds are charged: the molecule `NEAR A B * G` (Mint74 pattern, REMAINING_TASKS.md:319–325) is X; a bare list of ingredients — sampling fractions, tails, degree bounds with no arrangement — is Y. Per Figure 12, the arrangement is priced, not free. | KEEP-OPEN — minimal step in effect-terms: pay the one unpriced bond — the coin→window positioning bond — without charging a selector bond (see Symmetry row); the price formula is `(k+1)·log₂(|atoms|+1) + (k−1)·log₂(|bonds|)` (FIGURES_TEXT.md:740–742), and the budget bound it must fit under is the Dfun89 closed form `≤ 400·√(n(L+30))` (REMAINING_TASKS.md:491–498). |
| 3 | Biology (habitat: enumerate, never compose) | Which actors are in contact with the residual R, what is each actor's valence *relative to R*, and whose introduction would have to lift here? | The target is an enumerated habitat — canonical coins, window-good predicate, the Mint88 engine, the Dfun89 envelope — X; a composed shortcut that skips enumeration (assuming an actor is a benefactor in general) is Y. Capped window residents (per-pair windows, positioned by the sampled mean of unknown x) are malfactors relative to R; full-range residents (Mint88 engine over (0,n+1), Mint88–invariant) are the actors whose introduction would have to lift here. | KEEP-OPEN — minimal step in effect-terms: enumerate the actors in contact with R (canonical coins, window-good coins, the catalog, the budget envelope) and introduce no actor whose valence has not been read against R; introduction is available, exclusion is not (THE_FORMULA.md:86). |
| 4 | Calculus (growth/decay envelopes) | For which (n, ε) does the Dfun89 envelope actually dominate the width the per-coin gate needs, i.e. where does each candidate's scale law kill it? | The target is a scale-law comparison — `O(√n)` Dfun89 growth vs `O(s)` selector width vs `O(n)` full-range width — X; a single budget number extrapolated across regimes is Y. The filed calibrations only: Mint129's lower bound `⌈√(n·(ln(1/ε)+30))⌉ ≤ Dfun89` (REMAINING_TASKS.md:938–943); Mint130's two-level unrolling (954–958); the refuting instance at n=10⁹, ε=1/5 where `s=10⁸ > Dfun89 ≤ 7.4·10⁷` (834–838), and the four-level dominating Mint133 bound subject to `n ≥ 100000` (994–1001). No new asymptotic bound is asserted here. | KEEP-OPEN — minimal step in effect-terms: for the residual regime (middle thresholds, outside the six-level budget), a lower and an upper envelope at the same fixed (n, ε) that meet — the budget integration Mint131–134 perform level by level; the selector cost `≥ s` (Mint122) is the death threshold for any selector-priced candidate. |
| 5 | Geometry (quotienter space) | Does the target descend to the sampled-weight quotient `t ∈ {0,…,s}` as an algebraic set — is the residual x-dependence exactly `t`, and is the "intersection" reading (gate meets window) preserved under composition? | The target is the quotient gate indexed by (n, ε, t, j) — a 1-parameter curve of windows over t — X; a gate family indexed by x is Y. Mint117 already discharges half of this: the per-pair window is positioned from the sampled mean alone, "the residual x-dependence is exactly the sampled weight t ∈ {0,…,s}" (REMAINING_TASKS.md:779–791); Mint118 wires the t-quotient gate as a function of (n, ε, t, j) alone (793–807). The geometric surface is that t-curve of catalog entries (`k ≤ n`, Mint114, REMAINING_TASKS.md:742–753). | KEEP-OPEN — minimal step in effect-terms: pass from the t-quotient wiring (which covers what Mint118 discharged) to a single x-independent gate per coin; the quotient fixes the *position* of the window but Mint118's gate still depends on t, and intersection (window ∋ weight x) is preserved only within a slice. |
| 6 | Symmetry (S_s × S_{n-s} stabilizer / gauge) | Is the per-coin gate `f_j` invariant under the stabilizer of the sampled coordinates, and does the stabilizer representation force degree ≥ s? | The target is a gate whose invariance under the sampled-coordinate stabilizer is compatible with Dfun89 degree — X; a gate selected per coin (charged with the selector representation, degree ≥ s per Mint122's lower bound at REMAINING_TASKS.md:843–855: "any gate computing the sampled-weight indicator … has degree ≥ s") is Y. Necessity is not sufficiency: a settled (paid) gate need not be composable. | KEEP-OPEN — minimal step in effect-terms: a selector-free gate whose stabilizer invariance is discharged *without* an exact sampled-weight indicator (degree ≥ s would refute the budget at 10⁹,1/5); the selector route is DEAD per Mint122, so the surviving object must be invariant for a different reason than indicator-selection. Corpus: "Settling is necessary for a term to be composed over and it is NOT SUFFICIENT. A library that grows is not a reach that grows." (THE_FORMULA.md:43–45). |

WATSON analysis (T-B1). Problem space (WATSON, where to look): enumerate the
agents in contact with R — canonical coins, window-good predicate, catalog,
budget envelope — and ask which of them could lift the positioning bond. The
search of the problem space points at the t-quotient (Mint117) as the only
contact that is x-independent, and at the empty region beyond the Mint134
budget (Mint140: presence of the ∀ᶠ clause in closure(Γ) REFUTED,
REMAINING_TASKS.md:1034–1045). Solution space (Mint, which candidate
survives): every candidate inside the current closure has failed at the fixed
tolerance — per-coin preset windows (Mint116/87), exact selectors (Mint122),
full-range gates (Mint121/123), budget enlargement (Mint131–134 narrow but do
not close). Corpus anchors: "Habitat. Enumerate, never compose. …
Valence is relative to R, not carried." (THE_FORMULA.md:86); "REACHABILITY
φ ∈ closure(Γ)" (THE_FORMULA.md:30); "A set of ingredients is not one. The
bond is the rest of the information, and it is the half nothing was
recording." (FIGURES_TEXT.md:703). The sliderule rule holds: ε and the
1−ε fraction were never re-widened; each failure was recorded at the fixed
tolerance and the search moved, rather than the tolerance.

Summary verdict T-B1: KEEP-OPEN. One selector-free Dfun89-bounded gate per
canonical coin reading thrBit on every window-good x, outside the six-level
budget — no corpus or kernel result closes it, and Mint140 certifies its
absence from closure(Γ).

---

## T-B2. Panel/sampled family — ProductCoin123 / Mint75.ProductCoin75 Dfun89

Claim (live): the selector-free panel sufficient condition — a family
`P r j = ComposedGate74 (A r j) (B r j) (G r j)`, one gate per (r, j) fixed
before x, no t-selector and no quotient mixture, DegreeBound ≤ Dfun89,
pointwise thrBit reading on two-sided-good coins in the exhibited Bset
(REMAINING_TASKS.md:872–886) — remains the open panel route to OneStep123,
while Mint124's remaining step is exactly to "upgrade the panel's
fractional, sigmaOf-relative reading to exact reading on every window-good
canonical coin (Mint112.PointwiseOnWindow112)" (883–886).

| # | Domain | Question in the domain's native vocabulary | Prescription — in this frame, the target is X, not Y | Verdict |
|---|---|---|---|---|
| 1 | Pure Logic | Does `∃ P : (r, j) → PolyF2Gate`, `DegreeBound (Dfun89 n ε) P`, with pointwise reading on the two-sided-good Bset coins, hold without any ∀x ∃P in its antecedent? | The target is an existential whose witness is fixed before x (the panel family `panelFamily124`) — X; a per-(j,x) existential with x-dependent witnesses (the Mint68 posture) is Y. Mint68's record is explicit: "Uniform upgrade NOT unconditionally derived (per-(j,x) presentation admits x-dependent witnesses" (REMAINING_TASKS.md:261–268). | KEEP-OPEN — minimal step in effect-terms: the panel reading is currently fractional and sigmaOf-relative (Mint124); the minimal step is exact reading on every window-good canonical coin. |
| 2 | Chemistry (substrate/bonds) | What is the price, in bonds, of composing the panel gate as `NEAR(A,B) · G`, and which bond carries the missing information? | The target is the bonded molecule `ComposedGate74` with typed bonds (band THEN interpolator) — X; the checklist of discharged parts (fractions, tails, degree absorption) treated as a free sum — Y. The price rule is verbatim: "(k+1)·log₂(|atoms\|+1) + (k−1)·log₂(|bonds\|); one bond type costs nothing; seven cost 2.8 bits each → the arrangement is priced or it is free" (FIGURES_TEXT.md:740–742). | KEEP-OPEN — minimal step in effect-terms: price the band-to-interpolator bond at the Dfun89 budget (degree absorption `2D+r ≤ Dfun89`, Mint90/102 chain, REMAINING_TASKS.md:503–513, 621–629); a bond priced above budget is the death cost. |
| 3 | Biology (habitat) | Which actors touch R (panel, budget envelope, Bset, sigmaOf), and what is each one's valence relative to the upgrade step? | The target is the enumerated habitat of the panel residue — panel family, Bset, sigmaOf-relative fractions, canonical coins — X; importing a σOf chosen after seeing x (a composed actor) is Y. "The habitat is enumerated, never composed. List everything in contact with the residual, then what is in contact with those" (FIGURES_TEXT.md:660–662). Valence relative to R: the panel is a benefactor to the fractional reading, a malfactor (so far) to the exact reading; sigmaOf is in contact but its valence is unproven — introduction is available, exclusion is not. | KEEP-OPEN — minimal step in effect-terms: enumerate and introduce the actor that makes the sigmaOf-relative reading x-independent; the canonical σOfCanon (Mint111, REMAINING_TASKS.md:703–717) is the candidate whose introduction would have to lift here. |
| 4 | Calculus (scale laws) | How do the panel's error fractions (ε/8 + ε/4 + ε/8, Mint124) and degree envelope scale against the Dfun89 envelope, and where do they cross? | The target is the two-envelope comparison — fractional reading error adding to ≤ ε (Mint124 accounting, REMAINING_TASKS.md:872–886) vs the Dfun89 closed form `≤ 400·√(n(L+30))` — X; a re-widened ε after a fractional failure is Y (never done). The filed scale instances are the Mint123 refutations: at (10⁹, 1/5) the full-range gate needs `n ≤ Dfun89`, refuted since `Dfun89 < 10⁸` (REMAINING_TASKS.md:856–871). | KEEP-OPEN — minimal step in effect-terms: meet the two envelopes simultaneously — degree ≤ Dfun89 while the reading upgrades from fractional to exact, both at the fixed (n, ε); no asymptotic bound is invented here. |
| 5 | Geometry (quotienter space) | Does the panel family descend to the sampled-weight quotient t ∈ {0,…,s} as an algebraic set, and does its intersection reading survive composition over the quotient? | The target is the panel as a *section over the t-quotient* — one composed gate per (r, j), its band firing on a slice of the quotient — X; a panel indexed by x-slices is Y. Mint117's quotient result is the load-bearing fact: "the residual x-dependence is exactly the sampled weight t ∈ {0,…,s}" (REMAINING_TASKS.md:779–791). The intersection reading (sampled mean ∈ open band ⇒ window contains weight) is preserved per slice but composes only if the same (A, B, G) works on all slices. | KEEP-OPEN — minimal step in effect-terms: exhibit the panel as one algebraic family over the t-quotient curve, not one family per slice; composition over the quotient is the unproved step. |
| 6 | Symmetry | Is the panel gate invariant under the sampled-coordinate stabilizer S_s × S_{n-s}, and does it avoid the degree ≥ s obstruction? | The target is a stabilizer-invariant panel that pays no selector degree — X; a panel smuggling the sampled-weight indicator (degree ≥ s, Mint122) is Y. Corpus: "Under a symmetric bond, k operands have k! spellings and one term" (FIGURES_TEXT.md:790–791) — the stabilizer identifies the panel's operand spellings, so the panel family must be charged as one term, not k!. Necessity vs sufficiency: settling the panel fractions is necessary, never sufficient — "Settling is necessary for a term to be composed over and it is NOT SUFFICIENT" (THE_FORMULA.md:43). | KEEP-OPEN — minimal step in effect-terms: panel invariance under the stabilizer discharged with degree ≤ Dfun89 *without* the selector bond (DEAD per Mint122); the panel's stabilizer invariance is the live question. |

WATSON analysis (T-B2). Problem space: the panel habitat is the only
selector-free contact enumerated in the live chain (Mint124 discharged the
family, the fractions and the Mint54 composition; the exact reading is the
sole named remainder at REMAINING_TASKS.md:883–886). Solution space
(Mint): the panel survives every fixed-tolerance test so far (fractions
ε/8+ε/4+ε/8, degree absorption, Mint54 threading) but has not survived the
exact-reading test — which Mint124 itself names as the remaining step.
Corpus anchors: "Figure 12 says what it is, and what the arrangement costs,
so Figure 8's surplus can be a bond the other frame holds and you do not"
(FIGURES_TEXT.md:831); "A term is a molecule: atoms joined by typed bonds,
and the bond carries information the operands do not" (THE_FORMULA.md:97);
"Nothing composes over what was never admitted as a part" (FIGURES_TEXT.md:804,
same passage at :260).

Summary verdict T-B2: KEEP-OPEN (IMPORT-THE-ATOM candidate FORM: the only
live selector-free candidate). Minimal remaining step: upgrade the panel's
fractional, sigmaOf-relative reading to exact reading on every window-good
canonical coin — exactly Mint124's named remainder; equivalently T-B1's
PointwiseOnWindow112.

---

## T-B3. AGAIN, kept distinct from T-B1 — the ternary mixture (arbitrary distributions)

Claim: over the t-quotient (or any finite witness family containing an
x-independent mass distribution), no mixture of slice gates certifies
probability ≥ 1−ε. This is certified DEAD, not merely open: Mint118's
naive-mixture no-go — enlarged (r,t) witness card = RrCanon n, fraction
`1/(s+1) ≤ 1/2 < 1−ε` (REMAINING_TASKS.md:793–807) — and Mint119's arbitrary-
distribution no-go: `minProb_le119, twoAtom_min119, tDistribution_noGo119`
— "every x-independent mass on Fin(s+1) has an atom ≤ 1/(s+1), and at one
extreme atom ≤ 1/2 < 1−ε realized by a window-good cube extreme", "the
distribution route over the t-quotient is now certified dead for every
reweighting, not just uniform" (806–819; repeated Mint123's `mixture_noGo123`
at 856–871). Per instructions, this T3 residue is kept distinct from T-B1;
a selector-free non-mixture construction is a T-B1 object, not a rescue of
this one. Do not re-propose.

| # | Domain | Question in the domain's native vocabulary | Prescription — in this frame, the target is X, not Y | Verdict |
|---|---|---|---|---|
| 1 | Pure Logic | Does `∃ μ : Fin(s+1) → [0,1]`, `Σ μ = 1`, such that the μ-mixture of slice gates reads thrBit with probability ≥ 1−ε on every window-good x? | The target is that existential — X; a per-x choice of atom (which is exactly the selector, DEAD per Mint122) is Y. It is answered NO unconditionally: "every x-independent mass on Fin(s+1) has an atom ≤ 1/(s+1)" (REMAINING_TASKS.md:808–813). | DEAD — corpus+kernel: `tDistribution_noGo119` closes the arbitrary-distribution question; no mixture reweighting rescues it. |
| 2 | Chemistry (substrate/bonds) | What would the mixture cost as a molecule, and which bond is unpayable? | The target would be a bond (the convex combination over slices) priced by the arrangement — X; treating probability reweighting as a free ingredient shuffle is Y. Per Figure 12 the arrangement is never free: "(k+1)·log₂(\|atoms\|+1) + (k−1)·log₂(\|bonds\|) … → the arrangement is priced or it is free" (FIGURES_TEXT.md:740–742). | DEAD — the bond is priced at an atom the budget cannot carry: the extreme atom supplies the counterexample within the habitat, so no arrangement exists at any price. |
| 3 | Biology (habitat) | Which actors are in contact with R for a proposed mixture, and what is their valence relative to R? | The target is the enumerated habitat — slice gates, the mass μ, the window-good extremes — X; imagining a distribution whose valence is good in general is Y. "An actor's valence is relative to the residual, not a property it carries. The same actor is a benefactor to one residual and a malfactor to another" (FIGURES_TEXT.md:666–667). In R's habitat the extremes are malfactors (they realize the ≤1/2 atom), and they are present, not excludable. | DEAD — the inhabitant extremes are enumerated (Mint119's twoAtom argument); no introduction removes them. |
| 4 | Calculus (scale laws) | What is the mixture's scale law — the atom bound `≤ 1/(s+1)` with `s = ⌈n/10⌉` — against the required 1−ε? | The target is the comparison — X; a softened threshold would be Y (and is forbidden by the tolerance rule). The filed numbers: the extreme atom is `≤ 1/2 < 1−ε` (REMAINING_TASKS.md:808–813), and Mint121's budget instance has `s = 10⁸` at n=10⁹ (834–838), so `1/(s+1)` is far under 1−ε for any 0<ε<1/4. No new asymptotics asserted. | DEAD — the envelope never crosses 1−ε at any scale: absorption ratio `1/(s+1)` decays in s while the target 1−ε is fixed. |
| 5 | Geometry (quotienter space) | Does the mixture descend to the t-quotient as a probability measure, and can its intersection reading be preserved under composition? | The target is a measure on the quotient curve — X; a per-x measure selection is Y. The quotient result is Mint117's (REMAINING_TASKS.md:779–791); the mixture's failure is Mint119's: the measure must place an atom ≤1/(s+1) somewhere, and composition over the quotient cannot move an atom's mass. | DEAD — the algebraic set (quotient curve) admits no measure with every slice's intersection reading, by the atom bound. |
| 6 | Symmetry (stabilizer/gauge) | Is a mixture invariant under the sampled-coordinate stabilizer, and does the representation force a degree the budget cannot pay? | The target is an x-independent (hence stabilizer-invariant) measure — X; note invariance itself is the problem: a symmetric measure must spread mass over the s+1 slices, so the stabilizer representation *forces* the atom bound. Corpus: "Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means." (FIGURES_TEXT.md:414) — search within the mixture family is closed and cannot leave the closed set of x-independent masses. | DEAD — stabilizer invariance certifies the bound rather than escaping it. |

WATSON analysis (T-B3). Problem space and solution space collapse here —
that is the point of the certification. The problem space (where to look)
contains the full closed set of x-independent measures on Fin(s+1), and the
solution space (which candidate survives) is empty: the `minProb` bound is a
theorem over that whole closed set, not a failed search in it. Corpus
anchors: "the set of kinds is closed; the arrangements over it are not"
(THE_FORMULA.md:55); "Underivable-in-principle and unreachable-at-this-budget
are different facts" (FIGURES_TEXT.md:422) — this is the first kind, and the
instruction is to go outside, not to search inside. The tolerance was never
re-widened: the 1−ε target stands and the mixture misses it.

Summary verdict T-B3: DEAD. `tDistribution_noGo119` (mint_119,
REMAINING_TASKS.md:806–819) — do not re-propose the ternary/arbitrary-
distribution mixture in any reweighting.

---

## T-C1. The faithful-class identification — MH11ID G / MH12ID G = G ↔ ProgClass ↔ BitProgClass

Claim (live): the identification of the genuine class with a computational
model. Name fix: the task's "MH11ID G / MH12ID G" are the live residues
`TierC11ID G` (tierc-11, fd173d7a — "Residue reduced to one named sub-field
TierC11ID G (class identification alone), with joint_iff_id", REMAINING_
TASKS.md:1179–1191) and `TierC12Exp G` (tierc-12, 0a4a0449 — carries
expEst as the minimal remaining step, 1192–1202); after the value-
faithfulness fix (MH10 = tierc-13's BitProg/BitProgClass: "class = program +
poly-cost conjunct, so pow2∘pow2 excluded, as genuine FP requires",
1203–1217), the identification target is `TierC13ID G` / TierC15ID package
and, at the end of the filed chain, TierC25/TierC26's `TierC24Joint G`
(1350–1380). Current shape at the head: `TierC26Sharp G := ¬ G satCircuit`,
iff to TierC25Sharp, minimal remaining step exactly TierC25Joint G
(1370–1380).

| # | Domain | Question in the domain's native vocabulary | Prescription — in this frame, the target is X, not Y | Verdict |
|---|---|---|---|---|
| 1 | Pure Logic | Does `∀ est, G est ↔ ProgClass est` hold (TierC11ID), and in the faithful model `∀ est, G est ↔ BitProgClass est` thereafter? | The target is the biconditional — an identification, decidable by DECIDES form: if the class is ProgClass, build the identification proof; if it is BitProgClass (the value-faithful one), import that model's adequacy — X; the hardness conjunct `SharpPHardCircuitCountP` (¬ BitProgClass admCircuit, tierc-13/14) is Y, and must not be conflated with identification. TierC11 already separated them: "Remaining: TierC11ID G := (∀ est, G est ↔ ProgClass est) ∧ SharpPHardCircuitCountP ProgClass" before joint_iff_id split ID from hardness (1170–1177). | KEEP-OPEN — minimal step in effect-terms: the two conjuncts are separable and only the ID conjunct is the T-C1 residue; hardness (`TierC26Sharp G`, REMAINING_TASKS.md:1377–1380) is a different residue and not claimed here. |
| 2 | Chemistry (substrate/bonds) | Which bond does the identification have to pay for — the program-to-value binding — and is the bond priced by the model's combinators? | The target is the molecule `program + cost conjunct` joined by the payment bond (`eval_payment`, `eval_cost_poly`, TierC10, REMAINING_TASKS.md:1165–1171) — X; a list of class names (FP, #P, ProgClass, BitProgClass) with no bond is Y. Corpus: "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands" (FIGURES_TEXT.md:744–746). In the unfaithful model the bond was unpaid: TierC11's calibration — the growth argument "excludes the trivially-computable n ↦ 2^(n−1) … ProgClass is polynomial-valued, not poly-time-faithful" (1180–1188); TierC13's fix — `pow2` charging output bit-length (1203–1217). | KEEP-OPEN — minimal step in effect-terms: pay the payment bond in the faithful model (already discharged for BitProg: `bitProgClass_adequate/honest`, 1208–1214) and exhibit the identification over that bonded molecule — not over ProgClass. |
| 3 | Biology (habitat) | Which actors are in contact with R (the identification residue), what is each actor's valence relative to R, and whose introduction would have to lift here? | The target is the enumerated habitat — ProgClass, BitProgClass, FP, #P-hardness citations, the satCircuit exhibit — X; a generic "FP-faithful class" actor assumed without enumeration is Y. Valence relative to R: ProgClass is a malfactor relative to the ID residue (TierC12: "id_imp_not_exp — identification → ¬ G expEst" with expEst polling poly bit-length, the model "value-unfaithful, not size-unfaithful", 1192–1202); BitProgClass is the benefactor actor whose introduction has already lifted here (tierc-13, 1203–1217). Corpus: "The habitat is enumerated, never composed" (FIGURES_TEXT.md:660); "No standing list of good actors survives a change of residual" (FIGURES_TEXT.md:668). | KEEP-OPEN — minimal step in effect-terms: enumerate the actors in contact with the ID residue and introduce the faithful-class actor (BitProgClass or genuine FP); ProgClass's introduction must not be re-proposed. |
| 4 | Calculus (scale laws) | What are the growth laws of the classes — polynomial-valued vs poly-bit-length (2^(n−1) has bit-length n) — and where does the identification die by scale? | The target is the scale-law separation: ProgClass excludes 2^(n−1) because it is polynomial-*valued* (tierc-11, REMAINING_TASKS.md:1180–1188); the faithful class must permit exponential values at polynomial bit-length. Corpus anchor is the settled/​sufficient distinction rather than an asymptotic: "Settling is necessary for a term to be composed over and it is NOT SUFFICIENT. A library that grows is not a reach that grows." (THE_FORMULA.md:43–45) — a class that grows by growth-trivial discharge has settled the wrong thing. No new asymptotic bound asserted. | KEEP-OPEN — minimal step in effect-terms: the threshold to meet is bit-length cost, not value growth: a class where `pow2` costs its output bit-length (tierc-13, 1203–1217) so that 2^(n−1) is a member and #P-hardness is not growth-trivial. |
| 5 | Geometry (quotienter space) | Does the ID biconditional descend to a quotient — ProgClass ↔ BitProgClass as an identified quotient of models — and is the "intersection" reading (a family counted both ways) preserved under composition? | The target is the quotient of the two models by their common genuine-FP referent — X; two coexisting models with no quotient map is Y. Under composition: TierC10 discharged the index reflection `DetAddTiedField K ProgClass ↔ SharpPHardCircuitCountP ProgClass (1≤K)` (1165–1177) and TierC13 discharged `detAddTiedField_iff_sharpP_bitProgClass` (1208–1214), so the intersection (sharp index) is preserved across the model quotient. The curve to name: the identification as a section over the model parameter — one bit per est, x-independent. | KEEP-OPEN — minimal step in effect-terms: the quotient section for BitProgClass is wired (TierC13 index discharged); the remaining geometry is one line — the genuine class G's descent onto it, i.e. `TierC13ID G`, unproved. |
| 6 | Symmetry (stabilizer/gauge) | Is the identification invariant under the model's symmetries (per-(j,x) vs uniform presentation), and does the stabilizer representation force the identification to be stated over BitProgClass rather than ProgClass? | The target is a gauge-fixed identification: the faithful-class symmetry (value↔bit-length gauge) fixed once — X; a representation-dependent identification (stated over ProgClass, whose gauge is value, not time) is Y. Corpus anchors: necessary vs sufficient fixing — "Settling is necessary for a term to be composed over and it is not sufficient" (FIGURES_TEXT.md:257); closure never leaves closure — "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom" (FIGURES_TEXT.md:414): the ID cannot be composed from inside ProgClass, whose gauge excludes expEst; the atom must be imported (the faithful model). | KEEP-OPEN — minimal step in effect-terms: a gauge-fixed statement `∀ est, G est ↔ BitProgClass est` (the T-C1 object). IMPORT-THE-ATOM candidate: the bit-length-charged atom already discharged as BitProg (tierc-13) — the import is of that *atom*, and the remaining step is the identification line over it. |

WATSON analysis (T-C1). Problem space (WATSON): the habitat enumeration
shows ProgClass is a malfactor relative to the ID residue (it cannot host
expEst; TierC12, REMAINING_TASKS.md:1192–1202) while BitProgClass is the
benefactor already introduced (TierC13, 1203–1217) — so WATSON's where-to-
look says: the ID must be sought over BitProgClass, and the two conjuncts
(ID vs hardness) must never be read against each other. Solution space
(TierC): the hardness candidate satCircuit survives every fixed-tolerance
test so far (`TierC26Sharp G := ¬ G satCircuit`, all iff to earlier tiers,
1377–1380) but is never inhabited — "G external, never inhabited"
(tierc-25, 1362–1368). Corpus anchors: "where the atom comes from, and in
which direction it is found … Figure 8 says why nothing else can"
(FIGURES_TEXT.md:437); "No frame escapes its own closure. The bound moves
only on contact with a frame whose closure differs" (FIGURES_TEXT.md:293);
"OUTWARD IMPORT. Characterize R in effect terms, then find the frame whose
closure predicts its shape" (THE_FORMULA.md:64–65); "importing against a
budget limit adds an atom that was not needed, and a wrong atom costs more
than starting from primitives" (THE_FORMULA.md:70–72). Tolerance rule: no
class was re-widened after the TierC12 refutation — the model was replaced
(value-faithfulness fix), not relaxed.

Summary verdict T-C1: KEEP-OPEN with an IMPORT-THE-ATOM inside it. The
atom is discharged (BitProg's bit-length-charged pow2, TierC13); the
minimal remaining step in effect-terms is the identification line
`∀ est, G est ↔ BitProgClass est` (the analogue of TierC13ID G at
1208–1217, carried to the head as the ID conjunct of TierC25Joint G,
1366–1380) — needed to shorten the path from TierC13's discharged index to
a genuine class identification.

---

## Cross-residue summary

| Residue | Verdict | Minimal remaining step (effect-terms) |
|---|---|---|
| T-B1 Uniformity core | KEEP-OPEN | One selector-free Dfun89-bounded gate per canonical coin reading thrBit on every window-good x, outside the six-level budget (Mint134/139 posture; Mint140 certifies absence from closure(Γ)). |
| T-B2 Panel/sampled family (ProductCoin123) | KEEP-OPEN (lead IMPORT candidate) | The panel molecule promoted from fractional, sigmaOf-relative reading to exact reading on every window-good canonical coin — Mint124's named remainder, equivalent to T-B1. |
| T-B3 Ternary/arbitrary-distribution mixture | DEAD | None — `tDistribution_noGo119` certifies it for every reweighting (REMAINING_TASKS.md:806–819). Do not re-propose. |
| T-C1 Faithful-class identification | KEEP-OPEN (atom imported) | The identification line `∀ est, G est ↔ BitProgClass est` over the already-discharged BitProg atom (TierC13); never over ProgClass. |

Distinction preserved throughout: WATSON searches the problem space
(where to look: habitat enumeration, closure walls, import direction);
Mint/TierC search the solution space (which candidate survives at the
fixed tolerance). The sliderule/degree-of-tolerance rule was never
violated: no tolerance was re-widened after any failure in the filed lines.

No Lean/Mint/Tier files were modified by this pass. Research-only
deliverable: `papers/watson_cross_domain_pass.md`.
