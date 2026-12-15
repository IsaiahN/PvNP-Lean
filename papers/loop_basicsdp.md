# WATSON–Tether loop: the BasicSDP approximation threshold for fixed finite Max-CSPs, and its relation to UGC

Read-only loop. No records edited, no commits, no builds. Every trace claim is marked
`VERIFIED`, `UNVERIFIED`, or `OUT OF SCOPE` until a real source decides it.

---

## QUESTION

For a fixed finite alphabet `D` and a fixed finite predicate set `Γ ⊆ {f : D^k → {0,1}}`, let
`α_Γ = inf { OPT(I) / BasicSDP(I) : I over Γ, BasicSDP(I) > 0 }` (reward-ratio convention,
`BasicSDP` = the vector + per-constraint-local-distribution relaxation written out in the prompt).

**Assertion.** For every such `D, Γ` and every rational `r` with `α_Γ < r < 1`, there are rational
`s < c < 1` with `s < r c` such that `OPT(I) ≥ c` versus `OPT(I) ≤ s` is NP-hard.

Two readings of the question:
1. **Prove/refute without UGC.** Is ordinary NP-hardness at the BasicSDP threshold available with
   no Unique Games assumption?
2. **Relation to UGC.** Is the assertion equivalent to UGC, implied by it, or independent of it?

Context: an OpenAI summarized chain of thought ("BasicSDP threshold and Unique Games",
local at `...\Temp\opencode\bsdp_text.txt`) explored exactly this and, by its own words,
"ends this exploration with the global consistency obstacles unresolved" (trace :227–228).

---

## DOMAIN CENSUS

### R, described (Fig 9 :21–24: arity · symmetry · scale)

- **arity** — the residual is not one quantity. It is the triple
  `(SDP_gap, algorithmic_gap, hardness_gap)`:
  - `SDP_gap`: `OPT/BasicSDP` can be as low as `α_Γ` (the integrality gap; Max-Cut: `α_GW ≈ 0.878567`);
  - `algorithmic_gap`: `Raghavendra`'s rounding achieves `α_Γ − η` unconditionally (algorithm side is tight);
  - `hardness_gap`: the largest `r` for which no `r`-approximation is NP-hard-provable unconditionally.
  These are three readings, and they are never averaged: the third is the open one.
- **symmetry** — relabelling `D` and permuting `Γ` leaves `α_Γ` and the assertion invariant; the SDP is
  equivariant under the domain's permutation group. The prove/refute pair is *not* symmetric: a single
  `(Γ, r)` counterexample refutes the universal assertion, but proving it needs every `Γ`.
- **scale** — `|D|`, `k = max arity` and the truth tables of `Γ` are fixed; `n`, `m` grow; the ratio
  constants `r, c, s` are fixed before the instance grows. This is a fixed-language problem, not a
  growing-alphabet one.

### Domains (actors / currency / anchor)

- **actors** — the constraint language `Γ`; the BasicSDP relaxation; the optimal assignment; the
  reduction from SAT; the dictatorship test; the Unique Games instance it is fed.
- **currency** — the approximation ratio `r` (a real number in `(α_Γ, 1)`); and NP-hardness itself.
  Fig 12 :125–130 names two currencies, bits (description) and actions (finding out), that do not add.
  Here the description is the SDP (cheap, computable) and the action is the hardness reduction (expensive).
- **anchor** — `BasicSDP(I)` is a semidefinite program: polynomial-time computable, so it is an anchor
  (a measurement that does not move). `OPT(I)` is NP-hard to compute in general and is *not* an anchor.
  `α_Γ` is an infimum over instances: defined, not necessarily attained, not itself a number the SDP hands you.
  Fig 2 :29: "An anchor is whatever settles the question and does not change its answer because of what
  any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome."

---

## TETHER SEARCH (primary)

The Tether figures are read before the literature. Relevant figures: Fig 12 (the comparison bond,
`⋛`), Fig 6 (closure and reachability), Fig 2 (the ground), Fig 9 (leave/arrive), Fig 5 (mint pipeline),
Fig 8 (union surplus), Fig 1 (per-slot residual).

### Fig 12 :85–89 — a threshold is a comparison bond

> `⋛` … **comparison** … "a threshold relation between two quantities" … `no` … "is it about which is
> larger, rather than both being present? Yes."

**Strain test.** `α_Γ` is literally a threshold inside the comparison `OPT ⋛ r · BasicSDP`.
A ratio is not a number sitting in the instance; it is the *bond* between two readings
(integral optimum and SDP optimum). Fig 12 :99: "A bond costs what it could have been, and nothing
more." The bond's price is the choice it records: which relaxation, which local-distribution
convention, which ratio convention. Two papers with the same ingredients but a different bond
(additive `η`-gap vs multiplicative ratio, `[−1,1]` GCSP vs `{0,1}` Max-CSP) are *different terms*,
not variants of one. Fig 12 :95–96: "Two entries with an identical ingredient set are not variants
of one thing. They are different things whose notation cannot tell them apart."

**Verdict from the figure:** the question is a bond question, and the bond must be stated exactly
(the relaxation, the duplicate-scope convention, the ratio convention) before any hardness proof is
comparable. This matches the prompt's insistence on the exact BasicSDP.

### Fig 6 :14, :21, :23 — closure and reach

> :14 "the only operator that moves the wall" (IMPORT)
> :21 "MINT composes inside the closure and can never add an atom."
> :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

**Strain test.** A hardness proof built *inside* the UGC assumption is a mint inside the closure:
it composes `UGC + Raghavendra` but adds no atom. Unconditional hardness requires an **import**: a
new PCP atom, e.g. the 2-to-2 games theorem, a proof of UGC, or a new near-perfect-completeness
projection game. This is exactly the shape of the trace's search (shortcodes, inverse theorems,
parallel repetition): it is searching for an atom to import. The figure says the wall does not move
by more search at the same reach (Fig 6 :48–49), which is the precise verdict on a long search that
returns nothing.

### Fig 2 :29, :39–40, :45 — the ground and correlated agreement

> :39 "Correlation has valence."
> :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames
> share an evidence pool"
> :45 "Frames range against the ground. They do not negotiate with it."

**Strain test.** Two conditional hardness results that both assume UGC are not independent
corroboration: they share the UGC evidence pool. Likewise a trace that cites Raghavendra, KKMO,
KMS and the UGC survey is one pool. Agreement of such frames is not a verdict. The ground for any
claim here is the refereed source, not the consensus of conditional statements.

### Fig 9 :6, :30–32, :42 — verdict, lookup, narrowing

> :6 "1 · the verdict: is φ* in here at all?"
> :30–32 "your words are borrowed too, so describe the effect rather than the cause → you get a kind
> of thing, never the answer itself"
> :42 "→ narrowing gets you close, the ground decides"

**Strain test.** The effect to describe is: "no polynomial-time algorithm achieves ratio `r` on `Γ`"
(or "some algorithm does"). Describing it by the *cause* ("UGC is false", "projections are hidden")
picks a frame before the residual is described. The loop should keep the effect description
(the hardness gap at `r`) fixed and let the frame (UGC, 2-to-2, trace-style gadget) be looked up.

### Fig 5 :11–14, :42, :69–72 — sorting the gap

> :11–14 "held: the model was right, nothing owed / new: extend perception, aim the probe here /
> mis-attached: refit what you have, do not invent / mechanism broken: a new term is owed"
> :42 "The acceptance test is a bargain, not a threshold."

**Strain test.** The trace's obstacles (projection-hiding, global consistency, Gaussian correlations,
UGC-motivated converse, SoS refutations) are *not* all the same kind. Projection-hiding and global
consistency are "mechanism broken" candidates (a new term is owed); Gaussian correlations and SoS are
"new" (aim the probe); the UGC converse is "mis-attached" if it is really a restatement of the
question. Treating them as one list averages the residual, which Fig 1 :22 forbids.

### Fig 8 :32–44 — what cannot be certified from inside

> :32–38 (rules 1–3) closure is idempotent; a frame cannot reach its own metaframe; a frame cannot
> certify its own limit.
> :40–43 "Underivable-in-principle and unreachable-at-this-budget are different facts … Underivable:
> go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the
> remedy is more search, not another atom."

**Strain test.** The BasicSDP threshold is a derived quantity: `α_Γ` is computed from SDP duality and
gap instances. But "no algorithm beats `α_Γ`" is a lower bound, and a frame cannot certify its own
limit: the SDP's own gap instance shows `OPT/BasicSDP ≤ α_Γ` on *that* instance, never that no
algorithm beats `α_Γ` on *all* instances. That needs a reduction (an import). And the open Max-Cut
interval `(α_GW, 16/17)` is undecided between "underivable-in-principle" and "unreachable-at-budget";
the figure says these issue different instructions and the loop must not conflate them.

**Tether verdict.** The figures decide the *shape*, not the mathematical threshold: the question is a
comparison bond inside an SDP closure; unconditional hardness needs an imported atom; conditional
agreement is one evidence pool; and a lower bound cannot be self-certified. They are silent on the
numerical value of `α_Γ` for any specific `Γ`.

---

## WORLD SEARCH (secondary, 5 searches used)

What I actually opened and read (abstracts/extended abstracts; not full proofs):

1. **P. Raghavendra, "Optimal algorithms and inapproximability results for every CSP?", STOC 2008,
   pp. 245–254, DOI 10.1145/1374376.1374414** (abstract + extended-abstract excerpt read).
   Quote: "If UGC is true, then for every constraint satisfaction problem (CSP) the best
   approximation ratio is given by a certain simple SDP." Also: "Unconditionally, for all 2-CSPs the
   algorithm achieves an approximation ratio equal to the integrality gap of a natural SDP used in
   literature."
2. **S. Khot, G. Kindler, E. Mossel, R. O'Donnell, "Optimal Inapproximability Results for MAX-CUT
   and Other 2-Variable CSPs?", SIAM J. Comput. 2007, DOI 10.1137/S0097539705447372** (abstract read).
   Quote: "if the Unique Games Conjecture of Khot … holds then the Goemans–Williamson approximation
   algorithm is optimal"; and "1 − ε vs. ε hardness for MAX-2LIN(q) is equivalent to the Unique
   Games Conjecture."
3. **S. Khot, D. Minzer, M. Safra, "Pseudorandom Sets in Grassmann Graph have Near-Perfect Expansion",
   FOCS 2018** (abstract read). Quote: "This completes the last missing piece of the proof of the
   2-to-2-Games Conjecture (albeit with imperfect completeness)." The DKKMS STOC 2018 companion
   (abstract read) says the theorem yields "an NP-hardness gap of 1/2 − ε vs. ε for unique games"
   and "optimal NP-hardness for approximating the max-cut-gain problem".
4. **J. Thapper, S. Živný, "The complexity of finite-valued CSPs", J. ACM 2016 (arXiv:1210.2987)**
   (abstract read). Quote: "every constraint language Γ either admits a binary symmetric fractional
   polymorphism in which case the basic linear programming relaxation solves any instance of
   VCSP(Γ) exactly, or Γ satisfies a simple hardness condition that allows for a polynomial-time
   reduction from Max-Cut to VCSP(Γ)."
5. **UGC status (secondary pages, not primary).** A Theory of Computing 2025 exposition states UGC as
   an unresolved conjecture; the status pages (Aug–Dec 2026) record: full 1-to-1 UGC open; 2-to-2
   theorem with imperfect completeness (KMS, Annals 2023); 4-to-1 with perfect completeness claimed
   (Fei–Minzer–Wang, ECCC TR26-179, Sept 2026, unrefereed); a claimed UGC proof by OpenAI (Oct 2026)
   with a human exposition by D. Moshkovitz (ECCC TR26-353, 28 Nov 2026) presenting it as proved,
   **no refereed verification**. I did **not** read the claimed proof.

Also read in the search surface: Khot's UGC survey (excerpt) stating the Max-Cut SDP integrality gap
`α_MC` equals the Goemans–Williamson value and that `UGC` implies NP-hardness at any factor below it;
and Dartmouth lecture notes stating: "Without assuming UGC, it is known that Max Cut is NP-hard to
approximate better than 16/17 = 0.94… This latter result is from another seminal paper by Håstad."

Not read (so not cited as evidence): Rao's projection-game repetition, Dinur–Steurer repetition,
Khot–Vishnoi, Barak–Kothari–Steurer, Minzer–Zheng, Håstad's paper itself, the OpenAI UGC manuscript.

---

## TRIANGULATE

### 1. Figures' verdict (first)

- The question is a **comparison bond** with a price (Fig 12 :85–89, :99): the ratio convention and the
  SDP convention are part of the term, not notation.
- **Unconditional hardness is an import** (Fig 6 :14, :21, :23); composing UGC-conditional theorems
  adds no atom.
- **Conditional agreement is one pool** (Fig 2 :40); it is not triangulation.
- **A lower bound cannot be certified from inside the SDP's own gap witness** (Fig 8 :32–38).
- The figures are **silent** on the numerical value of `α_Γ`.

### 2. World verdict

- `α_Γ` is the exact approximation threshold **on the algorithm side**: Raghavendra's rounding achieves it unconditionally (2-CSPs exactly; general CSPs within `η`). [1]
- **UGC ⟹ the assertion**: Raghavendra gives NP-hardness at the SDP threshold for every CSP; KKMO give it for Max-Cut at `α_GW`. [1,2]
- **Unconditionally**, Max-Cut is only NP-hard at `16/17 ≈ 0.941`, strictly above `α_GW ≈ 0.8786`; the interval is open. [5, Khot survey / lecture notes]
- **2-to-2 games** (imperfect completeness) yield unique games `1/2 − ε` vs `ε`, and already optimal NP-hardness for **max-cut-gain**; this is a real unconditional instance of "hardness at the BasicSDP threshold" for one CSP, without UGC. [3]
- **Finite-valued CSP dichotomy**: `Γ` is tractable exactly when BLP solves it (binary symmetric fractional polymorphism), else NP-hard via Max-Cut. For the tractable `Γ`, `BasicSDP = OPT` (sandwiched between BLP and OPT), so `α_Γ = 1` and the assertion is vacuous. [4]
- **UGC status**: open in the literature; a 2026 claimed proof exists but is unrefereed. [5]

### 3. Corroborates / silent / conflicts

| Reading | Figures | World | Verdict |
| --- | --- | --- | --- |
| threshold is a bond, conventions matter | Fig 12 :85–99 | Raghavendra's exact SDP form; prompt's duplicate-scope convention | **corroborates** |
| unconditional hardness needs an import | Fig 6 :14–23 | only conditional theorems at the threshold; 2-to-2 at `1/2` | **corroborates** |
| conditional results are one pool | Fig 2 :40 | Raghavendra, KKMO, KMS all draw on UGC machinery | **corroborates** |
| SDP gap witness ≠ lower bound | Fig 8 :32–38 | `α_Γ` is an infimum; gap instances do not exclude algorithms | **corroborates** |
| numerical `α_Γ` | silent | known exactly for Max-Cut (`α_GW`), open in general form | **figures silent** |
| trace's "completeness must approach one" | Fig 5 :14 (mechanism broken) | KMS is `1/2`; near-1 remains "the central challenge" (status pages) | **plausible, unverified** |

### 4. Trace claim ledger (every claim marked)

| # | Trace claim | Status | Why |
| --- | --- | --- | --- |
| T1 | Raghavendra's optimal CSP theorem depends on UGC | **VERIFIED** | Raghavendra abstract: "If UGC is true…" [1] |
| T2 | Repeated variables / occurrence-specific `μ_e` do not weaken the relaxation | **UNVERIFIED** | trace's own reasoning; no source read decides the convention |
| T3 | Finite-valued CSP dichotomy leaves no tractable-language loophole | **PARTLY VERIFIED** | dichotomy is real [4]; "no loophole for the BasicSDP threshold" is unverified inference (though `α_Γ = 1` for tractable `Γ` is a short sandwich argument) |
| T4 | KMS 2-to-2 does not directly give completeness near 1 | **VERIFIED (scope)** | KMS theorem is `1/2 − ε` vs `ε`, imperfect completeness [3] |
| T5 | Baseline `T = 1/3` with three dummy labels retains a Khot–Vishnoi gap | **UNVERIFIED** | construction not checked; Khot–Vishnoi gap exists but I did not open it |
| T6 | If the assertion forces hardness near the baseline, completeness must approach 1; enough for UGC via parallel repetition | **UNVERIFIED** | sketch; Rao/Dinur–Steurer repetition not read; documented equivalence is Max-2Lin only [2] |
| T7 | Projection-hiding is the central obstacle | **UNVERIFIED** | real theme (shortcode/inverse theorems), not decided by any source read |
| T8 | Global consistency (local consistency ≠ one global labeling) is the final obstacle | **UNVERIFIED** | trace's own words :224–228; no source read decides it |
| T9 | Gaussian correlations defeat naive testers; need rank-one/linearity structure | **UNVERIFIED** | trace's own reasoning |
| T10 | SoS refutations / hypercontractive graphs obstruct a polynomial algorithm | **UNVERIFIED** | relevant literature exists but was not opened |
| T11 | The exploration ends unresolved | **VERIFIED (document fact)** | trace :227–228 says so |
| T12 | The 2026 UGC claim settles it | **OUT OF SCOPE / UNVERIFIED** | unrefereed; not read; I make no claim about it |

No trace claim about the *mathematics* is verified beyond the scope facts T1, T3 (dichotomy), T4, T11.

---

## THE LEGO LIST (recursive narrowing)

### Level 0 → Level 1

Split the assertion by `Γ`:

- `Γ` tractable (binary symmetric fractional polymorphism): `α_Γ = 1`, assertion vacuous. **HELD.**
- `Γ` NP-hard: `α_Γ < 1` may or may not hold; the assertion is the claim. **OWED** in general.

### Level 1 → Level 2 (the NP-hard branch)

- **HELD** (proven, sourced):
  - `UGC ⟹` the assertion for every `Γ` (Raghavendra) and for Max-Cut at `α_GW` (KKMO). [1,2]
  - Algorithm side: `α_Γ` is achievable unconditionally by Raghavendra's rounding (2-CSPs exactly, general `η`-close). [1]
  - Max-Cut: the BasicSDP integrality gap equals `α_GW` (Feige–Schechtman; Khot–Vishnoi), and `GW` attains it. [Khot survey]
  - Unconditional: Max-Cut is NP-hard to approximate within `16/17` (Håstad). [lecture notes quoting Håstad]
  - 2-to-2 games theorem: unique games `1/2 − ε` vs `ε`; optimal NP-hardness for max-cut-gain. [3]
  - UGC remains unproven in the refereed literature. [5]
- **OWED** (named, open):
  - `O1`. The universal assertion for all `Γ` without UGC (the question).
  - `O2`. Max-Cut hardness for any `r ∈ (α_GW, 16/17)`.
  - `O3`. A near-perfect-completeness projection/unique game (completeness `1 − ε`), or another imported atom with the smoothness the dictatorship test needs.
  - `O4`. A proof that the universal assertion is *equivalent* to UGC (the trace proposes it; only Max-2Lin equivalence is documented [2]).
  - `O5`. Refereed verification of the 2026 UGC claim (outside object: not mine to mint).
  - `O6`. Whether the repeated-variable convention is handled by Raghavendra's transfer (T2).
- **UNREACHABLE** (reading named):
  - `U1`. A lower bound at `α_Γ` derived from the SDP's own gap instance alone. The reading needed is "no algorithm beats `α_Γ`"; it is not a reading the gap instance can supply (Fig 8 :32–38).
  - `U2`. "Projections are hidden" proved from inside the same shortcode frame that uses them. The reading needed is an inverse-shortcode decoding theorem at the required parameters; the trace itself names Minzer–Zheng, Barak–Kothari–Steurer as the frames it borrows.
  - `U3`. Distinguishing "underivable-in-principle" from "unreachable-at-budget" for the Max-Cut interval with current instruments (Fig 8 :40–43).
- **GAP**:
  - `G1`. The step from "local consistency of the vector solution" to "one global labelling" (the trace's final unresolved obstacle).
  - `G2`. Full completeness vs imperfect completeness: the 2-to-2 atom lands at `1/2`, and the transfer at `1/2` is not the transfer at the threshold.
  - `G3`. The claimed UGC proof: unrefereed, and whether its Lean statement encodes the conjecture is itself unchecked (status pages).

### Level 2 → Level 3 (smallest live piece)

The smallest live piece is **O3 for a single `Γ`**, stated as a yes/no question:

> *Does Raghavendra's dictatorship test, fed a 2-to-2 (or 4-to-1) unique-game at its actual completeness,
> yield a ratio `r > α_Γ` for some fixed `Γ`?*

It is live because: the atom (2-to-2) exists [3]; the transfer (Raghavendra) exists [1]; the only missing
reading is the quantitative one at imperfect completeness. The trace's exploration is exactly a
long search in this region (T5–T10), and per Fig 6 :48–49 more search at the same reach does not move
the wall: it needs either the parameter computation for O3 or a new atom.

---

## VERDICT

**What is actually proven about the BasicSDP threshold.**

- *With UGC*: the threshold is `α_Γ` for every fixed finite `Γ`; NP-hardness at any `r > α_Γ` follows
  (Raghavendra 2008), with Max-Cut as the canonical case (KKMO 2007 at `α_GW`). This is the assertion,
  proved conditionally.
- *Without UGC*: the threshold is `α_Γ` as an **algorithmic** bound, unconditionally. As a **hardness**
  bound it is proved for Max-Cut only up to `16/17`, and for max-cut-gain it is matched unconditionally
  by the 2-to-2 games theorem. The universal assertion is **open**.

**Which of the trace's obstacles are real and documented vs speculative.**

- *Documented in the literature I read*: UGC-dependence of the threshold theorem (T1); imperfect
  completeness of the 2-to-2 line (T4); the dichotomy/no-loophole background (T3, dichotomy only);
  the summary's own unresolved ending (T11).
- *Speculative / unverified*: the baseline `1/3` construction (T5); "assertion ⟹ UGC via repetition"
  (T6); projection-hiding, global consistency, Gaussian correlations, SoS as the decisive obstacles
  (T7–T10); the repeated-variable convention (T2).
- The trace is a *summary of a chain of thought*, and by its own account it ends unresolved. It
  establishes no theorem. Its value is as a map of the search region.

**Smallest live piece**: O3 above, for one fixed `Γ` (Max-Cut is the natural first object), i.e. the
quantitative transfer of the existing 2-to-2/4-to-1 atoms through Raghavendra's dictatorship test.

**Reversal conditions** (what would change this verdict):

1. If the 2026 UGC claim survives refereeing (and its formal statement matches the conjecture), the
   assertion follows for all `Γ` from Raghavendra + UGC; the "without UGC" question then dissolves
   into the UGC theorem, and the documented Max-2Lin equivalence [2] becomes the cleanest statement of
   the relation.
2. If a polynomial-time algorithm beats `α_Γ` for some `Γ` (e.g. Max-Cut beyond `α_GW`), the assertion
   is refuted for that `Γ`.
3. If O3 is answered positively for some `Γ`, that `Γ`'s threshold is proved without UGC.
4. If the trace's proposed equivalence (T6) is proved, the assertion in its universal form is
   equivalent to UGC.

No claim about `P` vs `NP` is made here; the inapproximability reading of the assertion uses the
assumption exactly as the question states it, and nothing in this loop decides that assumption.

---

## SOURCES

Primary (opened and read, abstract/extended abstract level):

1. P. Raghavendra. *Optimal algorithms and inapproximability results for every CSP?* STOC 2008,
   245–254. DOI 10.1145/1374376.1374414.
2. S. Khot, G. Kindler, E. Mossel, R. O'Donnell. *Optimal Inapproximability Results for MAX-CUT and
   Other 2-Variable CSPs?* SIAM J. Comput. 37(1), 2007. DOI 10.1137/S0097539705447372.
3. S. Khot, D. Minzer, M. Safra. *Pseudorandom Sets in Grassmann Graph have Near-Perfect Expansion.*
   FOCS 2018; I. Dinur, S. Khot, G. Kindler, D. Minzer, M. Safra. *Towards a proof of the 2-to-1 games
   conjecture?* STOC 2018 (Theory of Computing 21, 2025).
4. J. Thapper, S. Živný. *The complexity of finite-valued CSPs.* J. ACM 63(4), 2016. arXiv:1210.2987.
5. *On the Unique Games Conjecture* (S. Khot survey, excerpt); Theory of Computing 21 (2025) UGC
   exposition; status pages dated Aug–Dec 2026 (UGC open, 2-to-2 proved, 4-to-1 perfect-completeness
   claimed, UGC claimed and unrefereed). D. Moshkovitz, *On the Proof of the Unique Games Conjecture*,
   ECCC TR26-353, 28 Nov 2026 (abstract read only).
6. *SDPs, Max Cut, and Goemans–Williamson* (Dartmouth lecture notes) quoting Håstad's unconditional
   `16/17` Max-Cut hardness.

Tether:

7. `C:\Users\Admin\Desktop\decode\watson\FIGURES_TEXT.md` (Figs 1, 2, 5, 6, 8, 9, 12 and the
   Operators table, quoted by figure and line).

Context (not evidence):

8. `C:\Users\Admin\AppData\Local\Temp\opencode\bsdp_text.txt` (OpenAI summarized chain of thought,
   unverified; every claim marked in the ledger above).
