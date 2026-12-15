# The SZK-equivalence room

The next room after `loop_canonical_form.md`. That loop established the shape of the obfuscation ladder: an efficient canonical form SUFFICES for statistically best-possible obfuscation (hence iO), while the NECESSARY condition Goldwasser-Rothblum prove is a **statistical zero-knowledge (SZK) proof for the equivalence problem**. The necessary target was left as a GAP. This room fills it: can circuit equivalence be in SZK, and what would it mean? Read-only: no builds, no record edits, no commits. No P = NP or P ≠ NP claim is made or implied anywhere, and no lower bound against any circuit class is attempted.

The figures are the arbiter (`watson/FIGURES_TEXT.md`, cited `Fig N :line`); the world only corroborates, and only sources actually opened this loop are quoted. Each field is kept separate; nothing is averaged across fields.

---

## QUESTION

Let `CIRCUIT-EQUIV` be the decision problem: given two Boolean circuits `C, C′` over the same inputs, is `f_C = f_{C′}`? The room asks:

1. **Is circuit equivalence in SZK?** SZK is the class of (promise) problems having a statistical zero-knowledge interactive proof: a PPT verifier is convinced of the statement with the help of an unbounded prover, and the verifier's whole view is statistically simulable without the witness.
2. **If it were, what would it mean?** `CIRCUIT-EQUIV` is coNP-complete, and SZK sits inside AM ∩ coAM. Putting a coNP-complete problem inside SZK is not a local statement about circuits; it pulls all of coNP down into AM.
3. **Is there any restricted circuit class whose equivalence IS in SZK?**

In effect terms: the statement (`C ≡ C′`) is the reading; the witness is what a ZK proof must refuse to let the verifier reconstruct (Fig 10 :42, :84); the equivalence test is a filter, the canonical form a witness (Fig 9 :60). The key asymmetry: a *non-equivalence* witness (a differing input) is short and checkable; an *equivalence* witness (a proof that all `2^n` inputs agree) is the universal statement with no short certificate. That asymmetry is exactly why the natural proof of equivalence is not an NP witness but an SZK proof.

---

## DOMAIN CENSUS

**R, the reading.** Arity: the equivalence relation is binary at the pair level (`C ≡ C′`), but the class of circuits computing one function is a set of unbounded arity; an SZK proof is a relation between prover and verifier. Symmetry: `≡` is symmetric (Fig 12 :65-69, the identity bond). Scale: circuit size `n`; the fibre (all circuits computing the same function) is infinite.

**Domains (actors / currency / anchor):**

- **the equivalence problem** - actors: a decider / currency: one bit / anchor: the function (the truth table).
- **the SZK prover** - actors: unbounded / currency: messages / anchor: the statement `C ≡ C′`.
- **the SZK verifier** - actors: PPT / currency: coins and messages / anchor: must learn nothing but the bit (Fig 10 :84).
- **the simulator** - actors: PPT / currency: a distribution on transcripts / anchor: statistical closeness to the real view, *without* the witness.
- **the collapse** - actors: the polynomial hierarchy / currency: alternations / anchor: whether coNP ⊆ AM.
- **the restricted class** - actors: a sub-class of circuits / currency: its equivalence bit / anchor: whether it stays below coNP-hard.

Dependency order: circuit → function (class) → equivalence problem → SZK proof (if one exists) → coNP ⊆ SZK → coNP ⊆ AM → PH collapse. The SZK proof is the *middle* link: it is a proof about a coNP statement that a verifier can check without being handed the universally quantified witness.

**The anchor.** The function, not the circuit. A ZK proof for equivalence is an anchor only if it is sound for the function and leaks nothing about the circuit's syntax or the function beyond the bit.

---

## TETHER (primary, verbatim)

Read from `watson/FIGURES_TEXT.md`. Each quote is given with its figure line, then what it says here. Strain-tested per quote.

### The verifier must be unable to reconstruct what it checks

Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it."
Fig 10 :42-43 "A verifier that can reconstruct the claim cannot verify it. Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."

→ Here: this is the SZK condition stated as a principle. A zero-knowledge verifier must not be able to produce the witness; if it could, it would have learned it. For circuit equivalence the witness is the function / the fact that all inputs agree, and the verifier must not be able to reconstruct it - only to check that it is so. The figure says this is a requirement for soundness, not a courtesy.

### ZK is the figure's own named example of verifier non-access

Fig 10 :84 "see also. Zero-knowledge proof systems, where the verifier’s non-access to the witness is what makes the verification sound rather than a limitation it tolerates."

→ Here: the figure names ZK explicitly. The verifier's non-access is not a tolerated limitation; it is what makes the verification sound. This is the governing line for the room: SZK is exactly the setting the figures already name, and the binding constraint is the verifier's denial of the witness, not the prover's power.

### What the verifier may see

Fig 9 :51 "what the verifier may see: evidence bearing on the residual is admissible; evidence bearing only on its maker is a stake-inducing channel, and the verifier is denied it"

→ Here: the verifier may see evidence bearing on the statement (the residual), and is denied evidence bearing on the maker (the prover / the witness-producing side). For an SZK proof of equivalence, the verifier sees the verdict and is denied the truth table or any encoding of it.

### The witness is always imported; "it is not in here" cannot be proved from inside

Fig 9 :13 "the witness"
Fig 9 :14 "a frame whose"
Fig 9 :15 "closure differs"
Fig 9 :16 "the edge can only be named from beyond it"
Fig 9 :19 "the witness is always imported"
Fig 9 :20 "→ \"it is not in here\" cannot be proved from inside"

→ Here: this is the sharpest line for the room. Equivalence is a universal claim ("no input differs"). Its refusal ("not equivalent") has a local witness (one input), but its assertion ("equivalent") has none - "it is not in here" (there is no differing input) cannot be proved from inside. So a proof of equivalence must import something: a canonical form, or a ZK argument whose soundness comes from the imported structure. This is exactly why the necessary condition is an SZK *proof* and not an NP *witness*: the positive side has no witness to hand over.

### Underivable vs unreachable-at-budget

Fig 8 :39 "So a search that finds nothing is never a proof of absence."
Fig 8 :40-41 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. ..."

→ Here: "no SZK proof of equivalence is known" is an *unreachable-at-this-budget* fact, not an *underivable* one - unless the collapse argument (below) turns it into a conditional. The honest status without the collapse is "not found, more search"; with the collapse it is "not without collapsing PH."

### No frame is a sealed room

Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."

→ Here: equivalence quantifies over an exponential input space; the verifier cannot exhaust it. The SZK proof is a way to certify the universal claim without the search - which is exactly the "witness imported" move.

**Strain test.** Every quoted line governs the quantity this room decides: the verifier's non-access (Fig 10 :42-43, :84), what the verifier may see (Fig 9 :51), the missing positive witness and the imported witness (Fig 9 :13-20), the un-sealed search (Fig 9 :44), and underivable vs unreachable (Fig 8 :39-41). No line is stretched across a different quantity. Where no figure line governs - the actual complexity of SZK, the containment SZK ⊆ AM ∩ coAM, the collapse - that is reported below as a WORLD fact, not delegated to the figures as a verdict.

---

## WORLD (secondary, opened sources only)

Four searches were run this loop (one returned an error and no page); the pages below were opened and are quoted verbatim with authors, venue and year where the page gives them.

**A. SZK is inside AM ∩ coAM, is closed under complement, and holds GI/GNI.**
- "Statistical zero-knowledge", cryptology.city (reference article, accessed this loop): "SZK ⊆ AM ∩ coAM — [AH91] (AM), [For87] (coAM); in particular SZK does not contain NP-complete problems unless PH collapses — [BHZ87]". And: "SZK is closed under complement (SZK = coSZK) — [Oka96] for honest verifiers, [GSV98]". And: "Graph non-isomorphism has a perfect zero-knowledge proof, so it lies in SZK — [GMW91]".
- Salil Vadhan, complexity-ZK lecture notes ("http://people.seas.harvard.edu/~salil/research/complexityZK.pdf"): "SZKP is known to contain a number of other specific problems believed to be hard, such as Graph Isomorphism [GMW], Quadratic Residuosity and Quadratic Nonresiduosity [GMR], a problem equivalent to the Discrete Log [GK2], approximate versions of the Shortest Vector Problem and Closest Vector Problem in high-dimensional lattices [GG], and various group-theoretic problems [AD]." And: "SZKP is contained in AM ∩ coAM ... and consequently deduced that SZKP is unlikely to contain NP-hard problems."
- Predicts: SZK is low in the hierarchy; putting anything NP-hard (or coNP-hard, by closure under complement) inside it forces AM = coAM-type collapse.

**B. Circuit equivalence is coNP-complete.**
- S. P. Jordan, "Strong equivalence of reversible circuits is coNP-complete", arXiv:1307.0836 (2013), NIST: "It is well-known that deciding equivalence of logic circuits is a coNP-complete problem." And: "Proving containment in coNP is easy; if two Boolean circuits are inequivalent then there exists an input on which their outputs differ, which serves as a concise, efficiently-verifiable proof of inequivalence. The coNP-hardness follows directly from Cook's 1971 result that the logical non-tautology problem is NP-complete."
- "Boolean equivalence checking", algorithm.tamnd.com: "For circuits and formulas the problem is coNP-complete, because two descriptions differ exactly when their XOR is satisfiable." And: "Reduced ordered BDDs are canonical (Bryant 1986, Theorem 1), so equal functions have isomorphic graphs. In a shared store with a unique table the test is O(1), and for separate stores it is O(|f| + |g|)."
- Predicts: `CIRCUIT-EQUIV` is coNP-complete; restricted representations with a canonical normal form (ROBDD) make equivalence cheap.

**C. Restricted bases: equivalence tractable exactly when the basis is weak; else coNP-complete.**
- C. Beyersdorff et al., "Complexity classifications for different equivalence and audit problems for Boolean circuits", arXiv:1009.1208 / LMCS (2018): "The equivalence problem for propositional circuits or formulas is one of the standard coNP-complete problems." And Theorem 4.11: "Let B be a finite set of Boolean functions. (1) If B ⊆ E or B ⊆ V or B ⊆ L then EQ_C(B) and ISO_C(B) are tractable. (2) In all other cases EQ_C(B) is ≤^log_m-complete for coNP ..."
- Predicts: there is a sharp boundary - equivalence is in P for essentially affine / monotone / one-sided bases, and coNP-complete otherwise. No intermediate SZK class is shown for circuits here.

**D. A restricted equivalence problem that IS in SZK (and not known in P): permutation code equivalence.**
- "Symmetric Conjunctions of NP-Complete Relations: A Complexity Collapse Phenomenon and Its Limits", CEUR-WS Vol-4269 (2026): "Over every fixed finite field, the latter target admits a perfect zero-knowledge proof and hence belongs to Statistical Zero Knowledge (SZK)." And the table: "SubcodeEq swap ⟨C, D⟩ PermCodeEquiv in PZK ⊆ SZK for fixed F_q". And: "The non-empty equivalence targets GraphIso and PermCodeEquiv are not known to be in P or NP-complete. In addition, for every fixed finite field, PermCodeEquiv belongs to PZK ⊆ SZK."
- Predicts: there *is* a restricted equivalence problem in SZK that is not known to be in P - permutation code equivalence - precisely because it is a sub-instance that is not coNP-hard. This is the honest home of the SZK target.

**E. SZK's complete problems are about distributions, not circuits.**
- A. Sahai, S. Vadhan, "A Complete Problem for Statistical Zero Knowledge", FOCS 1997 / ECCC TR00-084 / ePrint 2000/056: "The promise problem we show to be complete for SZK is STATISTICAL DIFFERENCE. An instance of STATISTICAL DIFFERENCE consists of a pair of circuits, each of which defines a probability distribution on strings by selecting the input uniformly at random and taking the output." And: "Theorem 1 SD is complete for SZK."
- Predicts: the canonical SZK-complete object is a *distribution* problem (statistical difference of two samplable distributions), not circuit equivalence. `CIRCUIT-EQUIV` is not the natural occupant of SZK; it is a coNP-complete problem that one may only *ask* about.

**F. coNP inside AM collapses the hierarchy.**
- "The Complexity Zoo" (S. Aaronson & G. Kuperberg, as compiled; PDF hosted at cse.unl.edu, 2005): under AM: "If AM contains coNP then PH collapses to Σ2P ∩ Π2P [BHZ87]." And under GI: "Contains GA and is contained in NP and in coAM (indeed in SZK). So in particular, if graph isomorphism is NP-complete (that is, if GI = NP), then PH collapses."

---

## TRIANGULATE

Each row: the figure verdict, then the world's contribution (corroborates / silent / conflicts). Each row is one evidence pool; rows are not averaged.

- **A ZK verifier is defined by what it cannot reconstruct.** Figures: Fig 10 :42-43 (checker unable to produce what it checks), Fig 10 :84 (ZK named; verifier's non-access), Fig 9 :51 (what the verifier may see). World: SZK definition (verifier's view simulable without the witness, Sahai-Vadhan / cryptology.city). → **Triangulated; the world's definition is the figure's principle made formal.**

- **Equivalence has no positive witness in the frame, so a proof must import one.** Figures: Fig 9 :13-20 (witness always imported; "it is not in here" cannot be proved from inside), Fig 9 :44 (no sealed room). World: Jordan (inequivalence has a short witness; equivalence is the universal side, coNP-complete). → **Triangulated: the asymmetry the figure names is exactly the NP-witness/coNP asymmetry.**

- **`CIRCUIT-EQUIV` is coNP-complete.** Figures: silent (no figure line names circuit equivalence). World: Jordan; algorithm.tamnd.com; Beyersdorff et al. → **World supplies it; figures silent.**

- **SZK ⊆ AM ∩ coAM.** Figures: silent (the figures do not name complexity classes). World: cryptology.city (AH91, For87), Vadhan notes, Complexity Zoo. → **World supplies it; figures silent.**

- **If circuit equivalence were in SZK, PH collapses.** Figures: Fig 8 :39-41 (underivable vs unreachable; a conditional is a different instruction than an impossibility). World: circuit equivalence coNP-complete (D) + SZK ⊆ AM ∩ coAM (A) + coNP ⊆ AM ⇒ PH = Σ2p ∩ Π2p (F). → **Triangulated as a conditional: the figures say it is not an impossibility verdict, the world gives the conditional collapse.**

- **Restricted classes can be in SZK without collapse.** Figures: Fig 6 :23 (the wall moves only on contact with a frame whose closure differs), Fig 9 :19 (witness imported). World: ROBDD equivalence in P (algorithm.tamnd.com); basis classification (Beyersdorff); permutation code equivalence in PZK ⊆ SZK (CEUR). → **Triangulated: the SZK target lives on the restricted side, where equivalence is not coNP-hard.**

- **No source proves circuit equivalence ∉ SZK.** Figures: Fig 8 :39 ("a search that finds nothing is never a proof of absence"). World: every source states containments and collapses *conditionally*; none gives an unconditional separation. → **The room is open conditionally, not closed negative. Triangulated.**

---

## THE LEGO LIST

Recursion to the smallest pieces. Each piece is one term, with status: **HELD** (established), **OWED** (a term is missing; mint named), **UNREACHABLE** (a reading names it out of reach), **GAP** (no governing line or source).

| # | Piece | Status | Why (line / source) |
|---|---|---|---|
| 1 | `CIRCUIT-EQUIV` is coNP-complete | **HELD** | Jordan 2013; algorithm.tamnd.com; Beyersdorff et al. |
| 2 | `SZK ⊆ AM ∩ coAM` | **HELD** | cryptology.city (AH91, For87); Vadhan notes |
| 3 | `SZK = coSZK` (closed under complement) | **HELD** | cryptology.city (Oka96, GSV98) |
| 4 | `coNP ⊆ AM ⇒ PH = Σ2p ∩ Π2p` | **HELD** | Complexity Zoo (BHZ87) |
| 5 | `CIRCUIT-EQUIV ∈ SZK ⇒ coNP ⊆ SZK ⊆ AM ⇒ PH` collapses | **HELD** | #1 + #2 + #4; and #3 makes coNP ⊆ SZK equivalent to NP ⊆ SZK |
| 6 | `GI ∈ SZK` and `GNI ∈ SZK` | **HELD** | cryptology.city (GMW91); Vadhan notes |
| 7 | `STATISTICAL DIFFERENCE` is SZK-complete | **HELD** | Sahai-Vadhan (FOCS 1997; Theorem 1) |
| 8 | `CIRCUIT-EQUIV` is SZK-complete | **not held** - refused: would collapse PH by #5 | it is coNP-complete (#1); SZK-complete would put coNP in SZK |
| 9 | `CIRCUIT-EQUIV ∈ SZK` | **OWED** - mint: *the zero-knowledge proof for general circuit equivalence* | unknown; and #5 says it cannot be had without a collapse |
| 10 | A ZK verifier for equivalence cannot reconstruct the function | **HELD** | Fig 10 :42-43, :84; SZK definition |
| 11 | Equivalence has no short positive witness in the frame | **HELD** | Fig 9 :13-20; Jordan (inequivalence has one, equivalence is the universal side) |
| 12 | ROBDD equivalence is in P (hence in SZK) | **HELD** | algorithm.tamnd.com (Bryant 1986); P ⊆ BPP ⊆ SZK |
| 13 | Equivalence for bases E, V, L is tractable; otherwise coNP-complete | **HELD** | Beyersdorff et al., Theorem 4.11 |
| 14 | Permutation code equivalence is in PZK ⊆ SZK, not known in P | **HELD** | CEUR-WS Vol-4269 (2026) |
| 15 | Some restricted circuit class has equivalence SZK-complete (not just in SZK) | **OWED** - mint: *an SZK-complete restricted equivalence* | no source read shows it; SD is the only SZK-complete object read |
| 16 | An SZK proof of equivalence is necessary for iO (as opposed to statistically best-possible obfuscation) | **GAP** - the prior room's #10, still not discharged for iO itself | GR's necessary condition is stated for *statistical* best-possible obfuscation; #5 shows the general-circuit version is collapse-conditional |

**Where it sits.** The smallest open pieces are #9, #15, #16. #9 is the general-circuit SZK proof and is collapse-blocked (#5). #15 is the honest restricted route. #16 is the real question for iO: whether the SZK condition is necessary for iO or only for the stronger statistical object. The held skeleton (#1-#8, #10-#14) is: equivalence is coNP-complete, SZK is below AM, so SZK-completeness would collapse PH; a ZK verifier is defined by non-reconstruction; and restricted equivalence problems genuinely live in SZK.

**No piece is UNREACHABLE.** Nothing read this loop names an SZK proof for equivalence out of reach absolutely; #5 is a conditional (a collapse), not an impossibility. The distinction matters (Fig 8 :39-41): a conditional is a different instruction than "go outside."

---

## VERDICT

**1. Is circuit equivalence in SZK? Not known, and for general circuits it cannot be without collapsing PH.**
`CIRCUIT-EQUIV` is coNP-complete (Jordan). SZK ⊆ AM ∩ coAM (AH91/For87). If `CIRCUIT-EQUIV ∈ SZK` then coNP ⊆ SZK ⊆ AM, and BHZ87 gives PH = Σ2p ∩ Π2p. So the honest statement is a conditional, not a separation:

    CIRCUIT-EQUIV ∈ SZK  ⇒  coNP ⊆ AM  ⇒  PH = Σ2p ∩ Π2p.

Since SZK is closed under complement, this is the same as "the NP-complete complement is in SZK," matching the Complexity Zoo's "SZK does not contain NP-complete problems unless PH collapses." No source read proves `CIRCUIT-EQUIV ∉ SZK`; the room is collapse-conditional, not closed negative (Fig 8 :39-41).

**2. What would it mean?** It would mean a statistical zero-knowledge proof exists for a universal statement that has no short positive witness - the verifier is convinced that all `2^n` inputs agree while being unable to reconstruct the function (Fig 10 :42-43, :84; Fig 9 :13-20). And as a consequence it would pull coNP into AM and collapse the polynomial hierarchy to the second level. That is why it is a striking object rather than a routine one: the SZK proof is a proof about the one side of equivalence that has no witness to hand over.

**3. What is the HONEST necessary target for iO?** The SZK proof is necessary for **statistically best-possible obfuscation**, which is stronger than iO; the general-circuit version of it is collapse-conditional (#5, #16). So the honest necessary target for iO is *not* "SZK for general circuit equivalence." It is one of:
- for iO in general: the efficient best-possible / canonical-representation condition, whose necessity for iO is itself not established (the prior room's open pieces #5, #11);
- if one insists on the SZK route: it can only be honest for a **restricted class** whose equivalence is not coNP-hard - and there the world already exhibits cases (ROBDD equivalence in P; permutation code equivalence in PZK ⊆ SZK, not known in P).

**One line:** circuit equivalence can be in SZK only if coNP ⊆ AM, i.e. only under a collapse of PH to Σ2p ∩ Π2p; so an SZK proof for general circuit equivalence is a collapse-conditional, not a viable necessary condition for iO - the honest SZK target lives on restricted classes, where equivalence is not coNP-hard and permutation code equivalence is already in PZK ⊆ SZK.

**Cost if wrong.** High. If the SZK condition is treated as necessary for iO when it is only necessary for the statistical object, the search aims at an object that would collapse PH and is not iO's target - and Fig 6 :24 "A wrong atom costs more than starting from primitives" prices that. If, conversely, a restricted-class SZK proof is the real route, abandoning it abandons the only witness-based route into the positive side of equivalence.

**Undoable?** Yes. A target choice, not a record edit: nothing here writes to the record, and the room can be re-entered from either side.

**Reversed by:**
- an SZK proof for circuit equivalence (would, by #5, also be a proof that PH collapses - a major event, not a small step);
- a proof that iO exists while no SZK proof for equivalence does (would show the SZK condition is not necessary for iO, discharging #16 in the negative);
- a restricted circuit class whose equivalence is shown SZK-complete (moves #15 from OWED);
- a polynomial-time algorithm for permutation code equivalence (would move #14 from "in SZK, not known in P" to P);
- any unconditional proof that `CIRCUIT-EQUIV ∉ SZK` (none read; would close the room negative, contrary to Fig 8 :39-41).

Nothing here moves the ladder's legs. It fills the prior room's GAP #10: the SZK-equivalence target is real and figures-governed (Fig 10 :84), but for general circuits it is collapse-conditional, so it is not iO's honest necessary target - the honest SZK target is the restricted-class one.

---

## SOURCES

Figures: `watson/FIGURES_TEXT.md` (Fig N :line). Prior rooms: `PvNP-Lean/papers/loop_canonical_form.md`, `loop_green_separators.md`, `loop_io_concrete_forms.md`.

World (opened this loop):
- "Statistical zero-knowledge", cryptology.city, https://cryptology.city/Complexity/statistical-zero-knowledge (accessed 2026-12-15).
- S. Vadhan, complexity-ZK lecture notes, http://people.seas.harvard.edu/~salil/research/complexityZK.pdf.
- S. P. Jordan, "Strong equivalence of reversible circuits is coNP-complete", arXiv:1307.0836 (2013), https://arxiv.org/html/1307.0836v1.
- "Boolean equivalence checking", algorithm.tamnd.com, https://algorithm.tamnd.com/boolean-equivalence-checking.
- C. Beyersdorff et al., "Complexity classifications for different equivalence and audit problems for Boolean circuits", arXiv:1009.1208 / LMCS (2018), https://lmcs.episciences.org/1172/pdf.
- "Symmetric Conjunctions of NP-Complete Relations: A Complexity Collapse Phenomenon and Its Limits", CEUR-WS Vol-4269 (2026), https://ceur-ws.org/Vol-4269/paper33.pdf.
- A. Sahai, S. Vadhan, "A Complete Problem for Statistical Zero Knowledge", FOCS 1997 / ECCC TR00-084 / IACR ePrint 2000/056, https://eccc.weizmann.ac.il/report/2000/084 and https://eprint.iacr.org/2000/056.
- "The Complexity Zoo" (PDF), https://cse.unl.edu/~cbourke/latex/ComplexityZoo.pdf (AM, AM ∩ coAM, GI entries).

Named, not opened this loop (no quote attributed): Goldwasser-Rothblum, "On Best-Possible Obfuscation" (quoted in the prior room; the exact scope of its necessary condition - statistical vs efficient - is the GAP #16, not re-read here); Okamoto "On Relationships between Statistical Zero-Knowledge Proofs"; Sahai-Vadhan "A Complete Problem for Statistical Zero Knowledge" full version beyond the abstract/Theorem 1.
