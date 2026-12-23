# WATSON-4 — Tier-3 S5 residual: is there a BATCHING object that folds Delta(z)
# into the top linear form for ALL rank-one selectors at once, and does any
# non-math field already build it?

Date: 2026-12-23. HEAD at write: **`172e2e98`** (`papers tier3_loop_cycle04:
INSTRUMENT CORRECTION from dial_51 (fd84ae8e)`) + uncommitted tree (sister
session's uncommitted `lean/SettlementDialShadow.lean` edit + untracked
`lean/FrontierB3bShadow.olean`, `lean/buildlog.txt` present throughout,
**untouched by this record**). **§3 addendum:** dial_53 `4dabca09` landed after
this record's first commit (`eea3006a`); §3 folds its exact findings in (S5
fails on Nag's cyclic OR family, `D=2^{Theta(n)}`; S5 closes on `all4`/`grid`;
new rank-1 collapse lemma). The §3 addendum's own commit is this record's second
commit.

Scope: **CARRIED-BLOCKER side-investigation.** Per user ruling 2026-12-23,
TIER B (depth-2 THR∘THR CAPP) GOVERNS the frontier-link done-when; depth-3 TC0
(THR∘THR∘THR) is UNABANDONED but carried open, NOT the settlement gate. This is
NOT frontier-link work and carries **NO kernel evidence**. Records + websearch/
webfetch only; python scratch in `Temp\opencode\watson_batch\` uncommitted.
**No Lean build, no Lean edit, no slot.** No P=NP/P!=NP claim, no TC0 claim.
Mode: **specified** (the object is the depth-2 wire-exponent route at the S5
batching step; the field's standard objects — subspace embeddings, rank-one
trace estimation, folded Reed-Solomon list decoding, Nisan-Wigderson PRGs,
universal traversal sequences, Tropp matrix Bernstein — are the ground for the
readings).

Reader note: this is the **WATSON-4** room named by cycle 04
`papers/tier3_loop_cycle04.md` §Build-out item 2 and by the brief. Predecessors
read first, in order: `papers/loop_settlement_dial_51.md` (S1..S6 decomposition;
S5 the core batching primitive) and `papers/tier3_loop_cycle04.md` (instrument
correction; the S5 residual handed here).

---

## QUESTION

Effect terms. dial_51 reduced Nag 2026's **Live-Literal Lemma** (Open Problem
8.2 of Zenodo `10.5281/zenodo.22382524`) to six sub-claims `S1..S6`, of which
**`S5` is the core** and the only open one:

```
OBLIGATION (S5).  Let g be a symmetric/threshold top of the restricted circuit
  g(a(z) + s(y,z) + <Delta(z), y>),  R_lit = #{literal gates}, R_big = #{big gates},
  E[R_big] <= c k^{1.5} W/n^{1.5},  Delta(z) in [R_lit]^k, R_lit = Theta(W/n) on the thin regime,
  big part s carried by P_z at degree d with dk <~ n.
PROVE:  Sum_y P_z(y) g(a(z)+<Delta(z),y>) over ALL columns in total time 2^{n-k} poly(n),
        WITHOUT paying probabilistic degree Omega(sqrt(R_lit)) for the literal part.
```

The exact failing term dial_51 measured: literal data `Delta(z) in [R_lit]^k`
needs `k log2 R_lit = Theta(k log n)` advice bits versus a per-column budget
`k - sigma log n`; positive iff `R_lit > 2`, i.e. only on thin high-multiplicity
supports (`f_i ~ 4`, `R_lit = Theta(W/n)`; OR-family `n^2/8` at n=80). Zero on
all death families.

**The question this loop decides:**

> **(1)** Is there a BATCHING object that folds `Delta(z)` into the top linear
> form for **ALL rank-one selectors at once**, within budget — and does any
> non-math field already build it?
> **(2)** Is `S5` still **OPEN**, or is it **SUPERSEDED** by Nag's Hamming-star
> route (Zenodo `10.5281/zenodo.22774131`)?

Options and where each leads:
- **OBJECT EXISTS (import):** the batching primitive is a real, exhibited object;
  `S5`'s obligation is discharged (or discharged in an adjacent frame); the
  depth-2 wire exponent 3.5 is proved, and the depth-3 relocation track's
  "missing object" is at least partly held by a named frame (Fig 6 :23).
- **OBJECT ABSENT:** no frame holds it; "import unavailable here"; `S5` stays a
  clean live import.

**Answer up front (found here, decisive):** the object EXISTS and is
EXHIBITED — in Nag's own superseding preprint `22774131`, verbatim: *"A matrix
sampler with one fixed trace moment is accurate for all rank-one selectors
simultaneously, so the absorbed one-sided behavior never has to be enumerated."*
`S5` is therefore **superseded as a route** (the exponent 3.5 is proved by the
star route) and its **object is built** (the fixed-trace-moment simultaneous
matrix sampler), while `S5` *as literally stated inside the black-box-restriction
frame* remains an open sub-problem that is no longer load-bearing. Details §1.

---

## §0. HEAD CHECK + what this room reads

`git log` at start: HEAD = `172e2e98` (`papers tier3_loop_cycle04`), predecessor
`fd84ae8e` (`papers loop_settlement_dial_51`). Working tree uncommitted (sister
session's `lean/SettlementDialShadow.lean` edit; untracked
`lean/FrontierB3bShadow.olean`, `lean/buildlog.txt`), **untouched**.

Sources opened this room (verbatim in §WORLD and §1): Nag `22774131` **full PDF
text extracted** (`nag-26-wires-7-2.pdf`, 59 pp, 852 kB, in temp uncommitted);
Woodruff-Zhang subspace embeddings (arXiv:1305.5580); Bujanović-Kressner
rank-one trace estimation (arXiv:2004.06433); Guruswami-Rudra folded RS +
Goyal et al. fast list-decoding (arXiv:2311.17841) + Brakensiek et al. RS to
capacity (arXiv:2609.08005); Trevisan pseudorandomness/NW survey
(arXiv:cs/0601100); Xin universal exploration sequences (arXiv:1204.5442).

---

## DOMAIN CENSUS (R = arity / symmetry / scale)

- **R (the object).** A **batching primitive / simultaneous sampler**: an object
  that folds the literal coefficient vector `Delta(z) in [R_lit]^k` into the top
  linear form `g(a(z)+<Delta(z),y>)` for **all** columns `z in {0,1}^{n-k}` at
  once, in total time `2^{n-k} poly(n)`, within advice `k - sigma log n`.
  **Arity** `f_i ~ 4` (thin, **high multiplicity** `W/n` per live variable — the
  OR regime, *not* the death families' `f_i in {1,n}`). **Symmetry** = `Delta(z)`
  is a signed incidence sum of interval predicates, `|Delta_j(z)| <= R_lit =
  Theta(W/n)`. **Scale** `n->infty`, `W ~ n^{3.5}`.
- **Domains, actors / currency / anchor:**
  - circuit complexity (home): columns / selectors; currency = advice bits +
    samples; anchor = the exact `acceptProb`.
  - streaming / sketching: vectors / queries; currency = **sketch dimension**;
    anchor = the exact query answer.
  - JL / subspace embedding: points / subspaces; currency = target dimension
    (rows) and distortion `eps`; anchor = the true norm.
  - error-correcting codes (folded RS, list decoding): evaluations / messages;
    currency = **alphabet size** and **list size**; anchor = the codeword.
  - PRGs (Nisan-Wigderson): tests / circuits; currency = **seed length**; anchor
    = the distinguisher.
  - derandomization (advice-folding, UTS): instances / graphs; currency =
    **advice length / sequence length**; anchor = the covering property.
- **Partition or union.** The object is a **UNION of two pieces** —
  **(A) an ABSORPTION** (a partition/restriction that makes the *one-sided* part
  exactly representable, so it never has to be enumerated) and **(B) a SAMPLER**
  (one fixed sample list accurate for all selectors, with a dimension factor in
  samples rather than a union bound in error). Keep them separated; the whole
  finding is that (A) is the star partition and (B) is the fixed-trace-moment
  sampler.
- **Order by dependency.** (A) absorption is upstream (it fixes what is exactly
  representable); (B) the sampler is downstream (it fixes how many samples); the
  transfer (keeping the gain) is last. The S5 advice budget sits on (B).

---

## TETHER (primary — the figures decide)

Verbatim from `watson/FIGURES_TEXT.md`. Strain-tested line by line: each quoted
line must govern the **arrangement / sampler / instrument / residual** quantity,
not a different quantity, or the domain is re-censused.

- **Fig 12 :5** "A set of ingredients is not one. The bond is the rest of the
  information, and it is the half nothing was recording."
  **Fig 12 :94** "The arrangement is the substance."
  **Fig 12 :44** "the arrangement is priced or it is free"
  **Fig 12 :125-126** "A composition costs in two currencies, and they do not
  add. Bits price the description. Actions price finding out whether it holds."
  → The batching object **IS a bond**: the per-column coefficient vector
  `Delta(z)` is the ingredients; the *arrangement* is a **single shared sample
  list** that makes the same information serve every column. Nag's own design
  principle is verbatim the priced bond: *"never pay for what can be absorbed
  exactly … One fixed sampler serves every selector, paying a dimension factor
  in samples rather than a union bound in error."* The two currencies are
  exactly Nag's: bits = the sample list / seed / precision; actions = the
  counting pass. *Governs the arrangement/price quantity -> no strain.*

- **Fig 4 :22** "Only methods cross up. Only head starts come down."
  **Fig 4 :27-28** "The transform between scales loses information, and that is
  the point. Going up throws away detail; that is what makes the result
  reapplicable. But it means the trip is not reversible, and something carried up
  and brought back down will not match what was sent."
  **Fig 4 :31** "The gap is not an error to eliminate. It is the measurement of
  what the coarser description cannot hold, and it is the only honest report of
  how much was given up."
  → The **round trip** is `Delta(z)` (fine, per column) -> shared sample list
  (coarse). The transform is **lossy**: the shared list cannot hold the exact
  per-column coefficient data. That loss is **measured** as the sampler's
  operator error tolerance `eps` and the dimension factor `Q`. Fig 4 says the gap
  is the honest report, not an error to eliminate — exactly the sampler's
  error-vs-samples trade. *Governs the round-trip-loss quantity -> corroborates.*

- **Fig 5 :42-45** "The acceptance test is a bargain, not a threshold. A new term
  is worth having when stating it, plus what remains unexplained after it, costs
  less than what was unexplained before … This is minimum description length,
  Rissanen 1978."
  **Fig 5 :48** "Its own output is never a measure of success."
  → The batching object is admitted iff its **description cost** (sample list,
  seed, dimension factor) is less than the **confusion it removes** (the
  `k log2 R_lit = Theta(k log n)` per-column advice). Nag makes exactly this
  exchange (samples for a union bound). *Governs the MDL/compression quantity ->
  corroborates.*

- **Fig 14 :59-60** "And the discarded readings do not vanish: the detail a
  crossing discards reappears above it as noise (Fig 13 :32). The hard region's
  amplifying residual is the web's adjacency that the linear reading had no slots
  for, re-entering as un-rankable residue."
  **Fig 14 :147** "The reading-composition is legal and unbounded, and its cost
  is the open question."
  **Fig 14 :154-155 (R14-2)** "the class inherits the cost-open status of the
  only banked structure-acting operator … A reading-transform is that class's
  central case: it changes the bond, not the operands."
  → The sampler is a **reading-transform**: it changes the **bond** (per-column
  coefficient data -> one shared sample list), not the **operands** (the gates).
  The discarded per-column detail **re-enters as noise** = the operator error /
  dimension factor. The figures name the reading-transform's **cost OPEN**; here
  the world *names and pays it* (`Q = 2^{3k/4} q^{O(1)}`), which is the figures'
  gap closed by the ground, not a figure overturned. *Governs the
  reading-transform/cost quantity -> corroborates.*

- **Fig 9 :19** "the witness is always imported"
  **Fig 9 :22** "arity · symmetry · scale"
  **Fig 9 :60** "Use filters for the budget and witnesses for the verdict. Never
  let a filter hand you a verdict."
  → The sampler is a **filter** (an estimate within tolerance), never the
  verdict (`acceptProb`). The residual is described **arity · symmetry · scale**
  before a frame is matched: arity `f_i~4` high multiplicity `W/n`, symmetry =
  signed incidence `Delta(z)`, scale `n->infty`, `W~n^{3.5}`. The **witness** (the
  3.5 lower bound) is **imported** from `22774131`. *Governs the
  filter/witness + residual-description quantity -> corroborates R14-3.*

- **Fig 6 :21** "MINT composes inside the closure and can never add an atom."
  **Fig 6 :23** "No frame escapes its own closure. The bound moves only on
  contact with a frame whose closure differs."
  **Fig 6 :32** "An instrument is not built from a description. It is improved
  from a worse instrument already returning something."
  → `S5`'s object is an **instrument improvement**: from the **worse instrument**
  (enumerate `Delta(z)` per column, `k log R_lit` advice) to the **better one**
  (one fixed-trace-moment sampler). Fig 6 :32 is the exact governing line cycle
  04 already cited; here it is *realised* — the better instrument exists. The
  star-partition frame differs from the black-box-restriction frame, so this is
  an **import** (Fig 6 :23). *Governs the instrument-improvement/import quantity
  -> corroborates.*

- **Fig 8 :39** "So a search that finds nothing is never a proof of absence."
  **Fig 8 :53** "Residual first, frame second."
  → The residual (the S5 advice gap, `Theta(k log n)`) is described **first**;
  the frame (fixed-moment sampler inside the star-partition absorption) **second**.
  No absence is claimed. *Governs the residual-vs-frame order -> corroborates.*

**Triangulation.** Figs 12 (:5/:44/:94/:125-126 priced arrangement, two
currencies), 4 (:22/:27-28/:31 lossy round trip = sampler error), 5 (:42-45 MDL
bargain), 14 (:59-60 discarded detail re-enters as noise; :147 cost open; R14-2
reading-transform changes the bond), 9 (:19 witness imported; :22 residual
described; :60 filter-not-verdict), 6 (:21 closure; :23 import; :32 instrument
improved from a worse one), 8 (:39 no absence proof; :53 residual first) concur
with **LOW mutual overlap**: the batching object is a **priced arrangement** (one
shared sample list) that **improves a worse instrument**, **imported** from a
frame whose closure differs, whose **discarded per-column detail re-enters as the
operator error**, and it is a **filter, not a verdict**, with the residual
described before the frame. **TRIANGULATED.**

**Gap named.** No figure fixes the *numeric* dimension factor `Q` or the sample
count; the figures name the reading-transform's **cost OPEN** (Fig 14 :147) and
are SILENT on the exponent. Here the **world supplies the number** (`Q =
2^{3k/4} q^{O(1)}`, seed `O(k+log Q)`). That is the world corroborating, not
deciding — the figures fix the SHAPE.

### All-figures compliance (the all-figures rule)

| Fig | governing line (verbatim) | upheld here |
|---|---|---|
| 1 :27 | "a frame cannot score itself with a quantity it also produces" | the sampler's own error bound cannot certify the verdict |
| 2 :40 | "agreement … worthless when the agreeing frames share an evidence pool" | the world analogues share the "oblivious sketch" pool; they corroborate, they do not decide |
| 3 :19 | "Optimising a link that already works cannot rescue one that does not." | improving the sampler does not repair the depth-3 decorrelation link |
| 4 :31 | "The gap is not an error to eliminate … what the coarser description cannot hold" | the sampler's operator error IS the round-trip gap |
| 5 :43-45 | MDL bargain, Rissanen 1978 | samples bought for the union bound are priced against the advice removed |
| 6 :21,:23,:32 | closure / closure differs / instrument improved from a worse one | S5 object = instrument improvement; star frame is the differing closure |
| 7 :35 | "A room's agreement is variation, not a verdict." | the many sketch analogues are variation, not a witness |
| 8 :39,:53 | "never a proof of absence" / residual first, frame second | residual described first; no absence claimed |
| 9 :19,:22,:60 | witness imported / arity·symmetry·scale / filter-not-verdict | residual described; sampler is a filter; the 3.5 witness imported |
| 10 :42 | "A verifier that can reconstruct the claim cannot verify it." | a sampler that builds the selector cannot certify the count |
| 11 :39 | "capability is a property of agent-and-habitat, never of the agent alone" | the object is a property of circuit-and-absorption-frame, not the sampler alone |
| 12 :5,:44,:94,:125-126 | ingredients not one / arrangement priced / substance / two currencies | the object is a priced arrangement; bits vs actions kept apart |
| 13 :115,:118 | "The set is closed. The arrangements are not." / finite reach | depth-3 is a new arrangement over the closed gate set |
| 14 :59-60,:147,:154-155 | discarded detail re-enters / cost open / reading-transform changes the bond | the sampler is a reading-transform; discarded detail = operator error |
| Op :80 | "A relation that fails all seven … is a claim that has not been made yet." | no eighth operator inside the closure |

No figure is strained.

---

## §1. THE ANSWER TO (2) — `S5` OPEN or SUPERSEDED?

Read directly this room: Nag, *Wire–Correlation Tradeoffs at Exponent 7/2 for
Depth-Two Threshold Circuits*, Zenodo `10.5281/zenodo.22774131` (Sept 15 2026),
**full 59-page PDF text extracted** (temp, uncommitted).

**Verbatim (abstract / §1), the decisive sentence:**

> "A matrix sampler with one fixed trace moment is accurate for all rank-one
> selectors simultaneously, so the absorbed one-sided behavior never has to be
> enumerated."

**Verbatim (§1 design principle):**

> "One design principle runs through every stage: never pay for what can be
> absorbed exactly. The partition absorbs arbitrary one-sided behavior into exact
> scores and charges only left–right coincidences. … One fixed sampler serves
> every selector, paying a dimension factor in samples rather than a union bound
> in error."

**Verbatim (§5 pipeline, stage 5 "universal sampler"):**

> "State matrices and the universal sampler. Boolean residual-state matrices,
> mask included; one fixed 2h-moment sample set with h = 4 and
> Q = 2^{3k/4} q^{O(1)}. Guarantee: average maximum error uniform over all
> rank-one selectors — no dictionary, no union bound."

**Verbatim (appendix F, the mechanism):**

> "This is the sampler's instance of the absorption principle: the arbitrary
> one-sided behavior absorbed in section 3 reappears here inside the selectors,
> and one fixed sample list handles all of it — accuracy is bought once, with
> samples, not per selector with error."

> "… the operator norm alone controls every bilinear test at once, including
> selectors chosen after the sample list is fixed. In particular, a selector may
> depend on the column, on the chosen sampler, and on all one-sided gate values.
> **There is no independence assumption and no union bound over a dictionary of
> selectors.**"

> "The proof never asserts that the individual matrices have low rank. It
> approximates their action on rank-one coefficient masks. It also never lists
> all possible selectors: their number and description complexity do not occur
> in [the bound]."

**Reading (what it says here).** Nag `22774131` replaces the black-box
restriction route of `22382524` with a **partition of the cube into products of
Hamming-code stars**. In that frame the *one-sided* (literal) behavior is
**absorbed into exact scores** and *never enumerated*; only *left-right
coincidences* (genuinely mixed dependence) are charged, with mixed-difference
probability `O(r^{3/2} f / n^{3/2})`. The batching step `S5` was about — folding
the literal part into the top linear form for all columns — is exactly what the
**one fixed 2h-trace-moment sample list** does: it is accurate for **all rank-one
selectors simultaneously** (all bounded one-sided coefficient masks, including
selectors chosen after the sample list is fixed), with **no dictionary and no
union bound**. The cost is paid as a **dimension factor in samples**
(`Q = 2^{3k/4} q^{O(1)}`, `h = 4` fixed, seed `O(k+log Q)`), not as per-column
coefficient advice.

**Precise disposition of `S5`:**

1. **The consequence `S5` was for is PROVED (superseded).** `22774131` proves the
   `7/2 = 3.5` wire exponent (and the near-cubic `n^{3-ε}` earlier, `21984712`)
   by the star route, independent of the Live-Literal Lemma. So the *outcome* is
   not open.
2. **The object `S5` names is EXHIBITED.** `S5` asks for "a matrix sampler
   accurate for all rank-one selectors simultaneously" (dial_51 §5, quoting
   Nag's own "second fact"). `22774131` builds exactly that: the fixed
   trace-moment simultaneous matrix sampler. The object exists.
3. **`S5` *as literally stated inside the black-box-restriction frame* remains an
   open sub-problem** — `22382524`'s per-column advice budget `k - sigma log n`
   is a statement about the restriction route, which `22774131` does not use.
   But it is **no longer load-bearing**: the frontier it fed is reached another
   way, and the primitive it asked for is realised in the adjacent frame.

**One-line answer to (2):** `S5` is **superseded as a route** (the 3.5 exponent
is proved) and its **object is built** (the fixed-trace-moment simultaneous matrix
sampler); it survives only as an open sub-problem *within the superseded
restriction frame*, no longer on the critical path.

**Honesty caveat (WATSON).** `22382524` was read only through dial_51's
extraction; `22774131` was read in full (PDF text). The two are the same author,
adjacent in time (Sept 5 -> Sept 15 2026), and `22774131`'s abstract itself
frames the matrix sampler as *"the absorbed one-sided behavior never has to be
enumerated"* — the direct answer to `S5`. No extraordinary third-party claim is
relied on.

---

## WORLD (secondary — each source read; corroboration only)

For each: what it PREDICTS here (does a rank-one-selector-accurate sampler fold
`Delta(z)` within budget?), then corroborates | conflicts.

**1. Streaming / sketching — oblivious subspace embeddings.** Woodruff & Zhang,
*Subspace Embeddings and ℓ_p-Regression Using Exponential Random Variables*,
arXiv:1305.5580 (2013/2014). Verbatim (abstract): *"we can choose a matrix `Π`
… so that **simultaneously for all** `x ∈ R^d`, `‖Mx‖_p ≤ ‖ΠMx‖_∞ ≤
poly(d)‖Mx‖_p`."* *Predicts:* a **single, data-oblivious** sketch is accurate for
**all queries at once** — the exact "all rank-one selectors simultaneously"
pattern — at a **dimension `poly(d)`** (a dimension factor). *Corroborates:* the
object's shape (one fixed object, all selectors) and its cost structure (a
dimension factor, matching Nag's "paying a dimension factor in samples"). Does
**not** conflict.

**2. Rank-one trace estimation.** Bujanović & Kressner, *Norm and trace
estimation with random rank-one vectors*, arXiv:2004.06433 (2020). Verbatim
(abstract): *"the use of rank-one instead of unstructured random vectors still
leads to good estimates … our rank-one estimators multiplied with a modest
constant constitute, with high probability, upper bounds"*; and (intro):
*"the rank-one structure **significantly complicates the theory** because the
techniques used in existing work … do not carry over."* *Predicts:* a **rank-one
(Kronecker) measurement** scheme estimates a trace/norm with few products, but
the rank-one structure **degrades the constants** (their bound pays a
`(2+ln(1+2θ))` penalty). *Corroborates:* Nag's sampler is literally a **fixed
trace moment** over rank-one pairs `(U_ℓ, V_ℓ)`, and it pays the same kind of
dimension/constant penalty. *Names the cost* the figures leave open. No conflict.

**3. Error-correcting codes — folded Reed-Solomon, list decoding.**
Guruswami & Rudra, *Explicit codes achieving list decoding capacity*, IEEE
Trans. IT 54(1) 2008 (folded RS; the first explicit capacity-achieving codes);
Goyal, Harsha, Kumar & Shankar, *Fast list-decoding of univariate multiplicity
and folded Reed-Solomon codes*, arXiv:2311.17841 (2024): *"FRS codes … can be
list decoded … in `Õ(n)` time"*; Brakensiek, Chen, Putterman, Zhang & Zheng,
*Algorithmic List Decoding of Reed–Solomon Codes up to Capacity*,
arXiv:2609.08005 (2026): *"a deterministic polynomial-time list decoding
algorithm … that approaches list decoding capacity."* *Predicts:* **folding**
batches many evaluations into a single symbol over a larger alphabet (the literal
"fold `Delta(z)`" operation), and list decoding returns **a list covering all
messages at once**. *Corroborates the fold/batch shape*; **names the cost** as
alphabet size `n^{Θ(1/ε)}` and list size. The word "fold" in the brief is the
field's own word for the batching move. No conflict.

**4. PRGs — fooling all tests at once; Nisan-Wigderson.** Trevisan,
*Pseudorandomness and Combinatorial Constructions*, arXiv:cs/0601100 (ICM 2006);
Nisan-Wigderson generator. Verbatim (abstract): the NW construction *"introduced
a new (conditional) pseudorandom generator construction"*; the survey: one
**seed** fools an **entire class** of tests simultaneously, via a **combinatorial
design** (an arrangement). *Predicts:* a **single seeded object** looks random to
**every test in a class at once** — precisely "accurate for all selectors at
once" — with the design as the bond. *Corroborates strongly:* this is Nag's
verbatim property *"no dictionary, no union bound over a dictionary of
selectors."* No conflict.

**5. Derandomization — advice-folding, universal traversal sequences.** Xin,
*Faster Treasure Hunt and Better Strongly Universal Exploration Sequences*,
arXiv:1204.5442 (2012); Aleliunas-Karp et al. (UTS origin). Verbatim (abstract):
*"we also propose a much better explicit construction for strongly universal
exploration sequences."* *Predicts:* **one fixed sequence per size** covers
**every instance** (every `d`-regular graph) — a universal object over the whole
instance family; advice-folding hard-codes a small string. *Corroborates the
universal-over-all-instances shape*; the cost is the sequence length (poly). No
conflict.

**6. Matrix concentration (the engine Nag imports).** Tropp's rectangular matrix
Bernstein / *User-friendly tail bounds for sums of random matrices* (2012) — the
tool named in `22774131` appendix F: *"The concentration inequality in this
appendix is Tropp's rectangular matrix Bernstein theorem."* *Predicts:* a
**trace moment** turns an operator norm into a polynomial in sample-position
indicators that a `2h`-wise independent seed reproduces exactly; the trace is
nonnegative, so greedy conditional expectation fixes the seed bit by bit.
*Corroborates:* this is the exact mechanism by which the sampler is a **fixed
sample list** built once. No conflict.

**World tally.** 6 threads read (5 non-math/adjacent-math fields + the imported
engine). Grading: **every** opened source **corroborates** the figures' reading —
the batching object is a **fixed, oblivious, shared object accurate for all
queries/selectors at once** (sources 1, 2, 4, 5), the **fold** is the field's own
word for the move (source 3), and the engine is a **fixed trace moment** (source
6). The one recurring **conflict** is internal to the naive S5 framing, not to
the world: a *per-column* advice budget of `k - sigma log n` is incompatible with
the world's shared-object designs, which pay **once, in samples/dimension**. That
is a **frame shift** (Fig 14 R14-2: the reading-transform changes the bond, not
the operands), and it is exactly the shift Nag makes — so the conflict resolves
in favour of the object, not against it.

---

## §2. THE ANSWER TO (1) — the batching object, in effect terms

**(i) Does the object exist, and does a non-math field build it?**
**Yes, and yes** — but the field that *builds* it is the **same math field**
(Nag's star-partition + fixed-trace-moment sampler); the non-math fields
(sketching, JL/OSE, folded RS, PRG, UTS) **corroborate the shape and price** of
such a shared object, they do not independently build Nag's. The verbatim object
is Nag's *"matrix sampler with one fixed trace moment … accurate for all rank-one
selectors simultaneously."*

**(ii) The exact shape of the batching object, in effect terms:**

```
OBJECT (the batching primitive).  A FIXED sample list S = {(U_l, V_l)}_{l=1}^Q of
Q rank-one masks (U_l, V_l) in [N]^2, N = 2^{k/2}, SHARED across all columns z and
all selectors, together with Boolean state matrices D_sigma(z) and the absorption
that makes the one-sided part exactly representable.

  SLOTS (the parts):
   - the fixed sample list S: Q = 2^{3k/4} q^{O(1)} rank-one pairs, seed O(k+log Q);
   - the state matrices D_sigma(z) (Boolean N x N), one per column z and selector-state;
   - the SELECTOR SET = all bounded one-sided coefficient vectors a(z), b(z) with
     |coords| <= 1, i.e. all rank-one coefficient masks (Delta(z)'s role);
   - the absorption (star partition) that assigns the one-sided behaviour exact scores.

  BONDS (the relations that carry the meaning):
   - the fixed 2h-th TRACE MOMENT: accuracy is a bound on ||D(z) - sample-average||_op,
     uniform over selectors (Tropp matrix Bernstein); h = 4 fixed;
   - the ABSORPTION: one-sided complexity costs nothing, only left-right coincidences
     are charged (mixed-difference prob O(r^{3/2} f / n^{3/2})).

  FALSIFIERS (what would break it / what it fails on):
   - a selector (rank-one mask) on which the FIXED list's operator error exceeds eps,
     i.e. a requirement of a dictionary / union bound over selectors (the object
     forbids exactly this: "no dictionary, no union bound");
   - a column z where the sample-average deviates beyond tolerance;
   - a dimension factor Q or seed length exceeding the budget;
   - any object needing per-selector error rather than one shared sample list.

  PRICES (two currencies, NOT summed -- Fig 12 :125-126):
   - BITS (description): the sample list / seed / precision: Q = 2^{3k/4} q^{O(1)},
     seed O(k + log Q), precision O(k + L);
   - ACTIONS (finding out whether it holds): the counting pass,
     2^{q - k/4} q^{O(1)} time per column;
   - the exchange Nag makes: "paying a dimension factor in samples rather than a
     union bound in error."
```

**(iii) Does it fold `Delta(z)` within `k - sigma log n` advice?** In the
restriction frame the naive per-column advice is `k log2 R_lit = Theta(k log n)`,
over budget. The batching object **does not pay that advice at all**: it converts
per-column coefficient data into a **one-time shared sample list plus a dimension
factor in samples** (`Q`). That is the whole content of Nag's absorption
principle and it is why the object is within budget — the advice is **amortised
across all columns and all selectors** (Fig 12 :44 "the arrangement is priced or
it is free"; here it is priced, once). So: **yes, within budget, by amortisation,
not by a smaller per-column encoding.**

---

## §3. ADDENDUM — dial_53 (commit `4dabca09`, `papers/loop_settlement_dial_53.md`)
## reconciliation, and the three explicit questions

Read this room: dial_53 built the **correct MIXED instrument** (support-4 gates
`f_i=4`, high multiplicity `~4m/n`, Nag cyclic OR family; mixedness validated,
brute diff `0`) and re-ran `S1..S6` on it. This section folds its exact findings
into the batching verdict.

**What dial_53 found (exact).**
- `S1,S2,S4` hold 100%; `S3` holds with `c=1` (sup 0.38); `S6` conditional.
  **The entire failure is in `S5`** — as intended.
- `S5` **FAILS** on Nag's regular **cyclic OR** family: naive gap `+24..+121`
  bits; the best concrete fold (group-by-`Delta(z)`-value, advice `log2 D`) still
  `+10..+19` bits and **growing**; `D = #distinct Delta(z) = 2^{Theta(n)}`
  (`log2 D ~ 0.64-0.75 n` for `k>=2`).
- `S5` **CLOSES** on the complete support-4 (`all4`) and product/`grid`
  structures: `Delta(z)` is **rank-1**, advice `log2 n`.
- **Discriminator (structural, not parametric):** a sub-budget fold exists
  **iff** `Delta(z)` collapses to few statistics. Nag's extremal family does
  **not** collapse.
- New PROVED sub-lemma: **rank-1 literal collapse** for the complete support-`f`
  family (`Delta_j(z)=C(|Zset|,f-1)`), advice `k log2 R_lit -> log2 n`.
- `22774131` **supersedes `S5` as a route to 3.5** (absorbs one-sided behavior
  exactly), **does not prove `S5` as stated** (formally open).

**Reconciliation with my §1.** My §1 said "the object `S5` names is EXHIBITED (the
fixed-trace-moment sampler)." dial_53 sharpens this decisively: the exhibited
sampler folds the **mixed-difference surrogate**
`Delta_i = X_i(z,u,v)-X_i(z,u,0)-X_i(z,0,v)+X_i(z,0,0) in {-1,0,1}` (mass
`O(r^{3/2}f/q^{3/2})`), **not** the restriction-route `Delta(z)`. The exhibition is
real; the *literal* "fold `Delta(z)`" is **not** what the star sampler does. Both
readings stand: the **effect-shape** object is built; the **literal in-frame**
fold is not.

### (1) Is there a batching object that folds `Delta(z)` for the EXTREMAL cyclic
### family (`D=2^{Theta(n)}`), beyond group-by-value?

**No — not as a compression of `Delta(z)`.** The obstruction is structural and is
confirmed by the world classes:

- **Group-by-value** is already the information-optimal fold of the *image*: it
  needs `log2 D = Theta(n)` bits (dial_53, exact). No relabelling of the image
  beats the image entropy.
- **Linear sketch / subspace embedding** (Woodruff-Zhang OSE, arXiv:1305.5580):
  exactness for all `2^k` rank-one selectors forces `MᵀM Delta = Delta` on a
  spanning set, hence `MᵀM = I`, hence `r >= k` (dial_53 construction (E);
  self-contained linear algebra). A linear sketch cannot go below `k` dimensions,
  and each costs `log R` bits -> **worse** than group-by-value. This is the
  world's own bound: a subspace embedding preserving all of `R^k` needs `>= k`
  rows ("poly(d) rows", `d=k`).
- **Folded Reed-Solomon / list decoding** (Guruswami-Rudra 2008; arXiv:2311.17841;
  arXiv:2609.08005): folding **regroups** `k` evaluations into one larger-alphabet
  symbol; it **preserves entropy** and gains only through **redundancy /
  error-correction**, which the batching step does not have. No compression of a
  `2^{Theta(n)}`-image.
- **PRG / Nisan-Wigderson** (Trevisan, arXiv:cs/0601100): one seed fools a whole
  test class, but **fooling is `eps`-indistinguishability, not exact counting**;
  the seed must still resolve the test class, and for a `2^{Theta(n)}`-image
  `Delta` the seed is `Theta(n)` bits. No gain for the exact CAPP.
- **Universal traversal sequences** (Xin, arXiv:1204.5442): universal **over
  instances** at poly length; the restriction-route `Delta(z)` is not an
  instance-universal object.

**The one candidate dial_53 did NOT test (flagged, not resolved).** A
**low-degree polynomial / Fourier representation of the map `z -> Delta(z)`**.
Here `Delta_j(z)=Sum_{i ni j} E_i(z)` with `E_i` an interval predicate on 4 fixed
coords, so `z -> Delta(z)` is a **degree-`(f-1)=3` polynomial map**, and its
*image size* (`2^{Theta(n)}`) is the **wrong invariant** — the *degree* is 3.
**But this does not obviously help:** the `S5` obstruction lives on the **`y`-side**
(the top gate's `Omega(sqrt(R_lit))` degree over the middle distribution), not on
the `z`-side complexity of `Delta`; the `y`-degree of `<Delta(z),y>` is 1, and the
degree that blows up is the top gate's. So a low-degree `Delta(z)` is a genuine
**open candidate**, not a resolution. Marked: **unclosed gap** (Fig 8 :39, no
absence proof).

### (2) Does the `22774131` exact-score (mixed-difference) mechanism constitute
### such a fold, and is `S5` thereby PROVED (not just superseded)?

**It constitutes a batching object of the same EFFECT-SHAPE, but it is a fold of a
DIFFERENT object, so it does NOT prove `S5`.**

- The mechanism (verbatim): "the partition **absorbs arbitrary one-sided behavior
  into exact scores** and charges only left-right coincidences"; "one fixed sampler
  serves every selector." This is a genuine fold of the **one-sided part** — the
  same role `Delta(z)` plays in the restriction route — plus one sampler for all
  selectors. As an *effect-shape*, it is exactly what `S5` asks for.
- But the object it folds is the **mixed-difference surrogate** on a **two-half
  Hamming-star cell**, not the single-restriction-route `Delta(z)`.
- `S5` is a **frame-specific** statement: that the restriction-route `Delta(z)`
  fits `k - sigma log n` advice. The star route never forms or folds that
  `Delta(z)`; it **circumvents** the need for it.
- **Therefore: `S5` is NOT proved; it is superseded (circumvented).** The star
  route achieves the *target* (3.5) and the *effect-shape object* — elsewhere.
  **Sharpening:** the absorption **requires a two-half cell** (a second live half
  to difference against). The single-restriction frame has **no second half**, so
  the in-frame fold is not merely unproved — it is **structurally blocked as
  measured** (the raw literal structure has no small-norm mixed-difference). This
  is why `S5`'s letter is the wrong frame for its own intent.

### (3) The exact shape of the missing batching object, and the frame

Two objects, kept apart (the whole finding):

```
OBJECT-A (the LITERAL S5 object, in-frame).  An object that folds the
  restriction-route Delta(z) (image D = 2^{Theta(n)}) into the top linear form
  for ALL rank-one selectors within advice k - sigma log n.
  SLOTS:   Delta(z) in [R_lit]^k (D = 2^{Theta(n)} distinct); the top linear form
           <Delta(z),y>; the per-column advice (budget k - sigma log n); the 2^k
           rank-one selectors y.
  BONDS:   a fold/sketch relation Delta(z) -> (sub-budget object) preserving
           <Delta(z),y> for ALL rank-one selectors (exactness for all selectors).
  FALSIFIERS:  a linear sketch needs r >= k (M^T M = I; dial_53 (E));
           group-by-value needs log2 D = Theta(n); the affine rank of the image is
           k; so any object exact for all selectors must resolve k independent
           coordinate functionals -> advice Theta(k log n), over budget.
  PRICES:  bits (advice) vs actions (per-column poly-time computation); the fold
           must be sub-budget in bits.  On the extremal family: NOT met.
  FRAME:   none found.  "Import unavailable here" (names no frame) for OBJECT-A:
           no frame we found holds an in-frame fold of the restriction-route Delta(z).

OBJECT-B (the EFFECT-SHAPE object, adjacent frame).  The one fixed-trace-moment
  matrix sampler + the mixed-difference exact-score absorption.
  SLOTS:   a fixed shared sample list S of Q rank-one masks; Boolean state
           matrices D_sigma(z); the mixed-difference residual Delta_i in {-1,0,1};
           the all-rank-one-selector set.
  BONDS:   the fixed 2h-th trace moment (Tropp matrix Bernstein) + the absorption
           (one-sided costs nothing; only left-right coincidences charged).
  FALSIFIERS:  a selector where the fixed list's operator error exceeds eps (any
           dictionary/union bound); a cell where the mixed-difference mass exceeds
           O(r^{3/2}f/q^{3/2}); over-budget Q/seed.
  PRICES:  bits (sample list / seed / precision) vs actions (counting pass
           2^{q-k/4}q^{O(1)}), not summed.
  FRAME:   NAMED -- the Hamming-star partition / two-half mixed-difference frame
           (Nag 22774131), imported from a closure that differs (Fig 6 :23).
```

**The one-line reconciliation:** `S5`'s **letter** (fold the restriction-route
`Delta(z)` in-frame) is **not held by any frame -> "import unavailable here"**;
`S5`'s **intent** (get the one-sided/literal part free, one sampler for all
selectors) **is held by OBJECT-B in the star frame**, which folds a *different*
object (the mixed-difference surrogate) and therefore **supersedes rather than
proves** `S5`.

**Tether re-read for this addendum.** The two-object split is Fig 6 :23 "the
bound moves only on contact with a frame whose closure differs" (OBJECT-B is the
differing-closure frame; OBJECT-A is not in the home closure and not found
elsewhere). The absorption-is-two-half fact is Fig 12 :103-104 "Composition is
recursive, and the level decides what is irreducible" — the *level* (one-half vs
two-half cell) decides what can be absorbed. The discriminator (fold iff
`Delta(z)` collapses) is Fig 5 :43 "A new term is worth having when stating it …
costs less than what was unexplained before" — the fold is admitted only when the
statistic collapses. The measured `D=2^{Theta(n)}` (not an absence proof) is
Fig 8 :39. No figure is strained.

**Updated verdict on `S5` (refines my §1).** **Formally OPEN as stated**
(restriction frame, `k - sigma log n` advice on the extremal cyclic family,
`D=2^{Theta(n)}`); **SUPERSEDED as a route** (3.5 proved by the star route); its
**effect-shape object is BUILT** in the star frame (OBJECT-B); its **in-frame
object (OBJECT-A) is unavailable in every frame searched**. My §1's "the object is
exhibited" is thereby refined to: *the effect-shape object is exhibited in an
adjacent frame; the in-frame object is not.*

---

## VERDICT (from the figures)

The figures decide; the world and the repo corroborate.

**The batching object exists and is exhibited. `S5` is superseded as a route and
its object is built.**

1. **Object, verbatim (Fig 12 priced arrangement; Fig 6 :32 instrument improved
   from a worse one).** Nag `22774131`: *"A matrix sampler with one fixed trace
   moment is accurate for all rank-one selectors simultaneously, so the absorbed
   one-sided behavior never has to be enumerated."* This is the **effect-shape**
   object `S5` asks for, realised as the **improvement of a worse instrument**
   (per-column `Delta(z)` enumeration) into a **shared fixed sample list** — but
   (§3, dial_53) it folds the **mixed-difference surrogate**, not the
   restriction-route `Delta(z)`. So the effect-shape object is built; the literal
   in-frame fold is not.
2. **It is an import from a frame whose closure differs (Fig 6 :23; Fig 9 :19).**
   The star-partition absorption frame replaces the black-box-restriction frame
   of `22382524`; the 3.5 witness is imported from `22774131`.
3. **It is a filter, not a verdict (Fig 9 :60; R14-3).** The sampler returns an
   estimate within `eps`; only the exact `acceptProb` is the verdict.
4. **The discarded per-column detail re-enters as the operator error (Fig 14
   :59-60).** The round-trip gap (Fig 4 :31) is the sampler's tolerance and
   dimension factor — measured, not eliminated.
5. **The figures' "cost open" (Fig 14 :147) is answered by the world:** the cost
   is `Q = 2^{3k/4} q^{O(1)}` samples, seed `O(k+log Q)` — a dimension factor in
   samples, not a union bound in error.

**Answer to the brief's two questions:**

- **(i) Is `S5` open or superseded by Hamming-star?** **Superseded as a route**
  (the `7/2` wire exponent is proved by the star route, `22774131`); its
  **effect-shape object is built** (the fixed-trace-moment simultaneous matrix
  sampler, folding the mixed-difference surrogate); its **literal in-frame object
  (fold the restriction-route `Delta(z)`) is not held by any frame searched**
  (§3). `S5` survives only as an **open sub-problem inside the superseded
  black-box-restriction frame** (formally open, `D=2^{Theta(n)}` on the extremal
  cyclic family; dial_53), no longer load-bearing.
- **(ii) The shape of the batching object** is the block above: **slots** = a
  fixed shared sample list `S` of `Q` rank-one masks + Boolean state matrices +
  the all-rank-one-selector set + the star absorption; **bonds** = the fixed
  `2h`-th trace moment (Tropp) + the absorption (one-sided costs nothing);
  **falsifiers** = any selector where the fixed list's operator error exceeds
  `eps`, i.e. any need for a dictionary/union bound, or an over-budget `Q`/seed;
  **prices** = bits (sample list / seed / precision) vs actions (counting pass),
  not summed.
- **(iii) The frame that holds it:** **named, not unavailable.** The frame is the
  **simultaneous fixed-trace-moment matrix sampler (Tropp matrix Bernstein)
  inside Nag's Hamming-star absorption frame** (`22774131`). In Tether terms it
  is an **import from a frame whose closure differs** (Fig 6 :23) — the
  star-partition frame in place of the restriction frame. This is NOT "import
  unavailable here."

**cost if wrong:** loops spent re-deriving an object that is already built and
banked in `22774131` (a Fig 1 :22 rename). **undoable:** yes — record-only, no
kernel claim, no Lean, no slot. **reversed by:** (i) a proof that the
fixed-trace-moment sampler's operator bound does **not** hold uniformly over all
rank-one selectors in the S5 regime (would contradict Lemma F.1/E.3 of
`22774131` as read here); or (ii) an explicit demonstration that the star
absorption cannot be applied to the OR-family `f_i~4` regime at `W~n^{3.5}`
(would reopen `S5` as load-bearing); or (iii) a statement in a later Nag preprint
retracting the matrix sampler.

---

## DISTANCE (iterative question: the depth-3 / S5 track)

- **N_before -> N_after.** Before: one named open term (`S5` = a batching
  primitive, advice `k - sigma log n`). After: **`S5` closed as a route** (the
  3.5 exponent is proved) and its **object located and named** (fixed-trace-moment
  simultaneous matrix sampler). Net shift: **positive (blueshift)** — one open
  term closed, zero spawned.
- **Depth.** Zoom = the **depth-2 wire-exponent route** (not the depth-3 TC0
  wall). Verdicts kept per zoom: this room's verdict is at the depth-2 route
  zoom; the depth-3 TC0 wall (C8 decorrelation) is **unmoved** by this room and
  remains at its cycle-03/04 scoped genuine-absence status.
- **error named.** Specific: the sampler's operator bound and the star
  absorption (Lemma F.1 / E.3 / §3 of `22774131`), not a vague obstruction.
- **ETA / triangulation.** Term count (one closed), closure rate (one loop), and
  error specificity (named object) agree -> the estimate is real. Cross-blocker:
  the depth-3 TC0 blocker (C8) does **not** share this induction shape and its
  distance is unchanged.

---

## §RECEIPTS / SOURCES

- **Build: NONE.** Records + websearch/webfetch only. **No Lean build, no Lean
  edit, no slot.** `lean/*.lean` untouched (sister session's uncommitted
  `SettlementDialShadow.lean` edit + untracked `FrontierB3bShadow.olean` /
  `buildlog.txt` present throughout, untouched).
- **Scratch (python-only, uncommitted, NOT cited as evidence):**
  `Temp\opencode\watson_batch\` — `nag72b.pdf` (Nag `22774131`, 852 kB, full),
  `nag72.txt` (extracted text), `ctx.txt` / `ctx2.txt` (quote contexts),
  `ctx_ascii.txt`. No number here is produced by this room as evidence; the
  quoted constants are Nag's.
- **HEAD:** start/finish `172e2e98`. This room's committed file: this record only.
- **No P=NP/P!=NP claim.** Tier B governs settlement. No kernel evidence.

**Tether figures (PRIMARY):** `watson/FIGURES_TEXT.md` — Fig 12 :5,:44,:94,
:125-126; Fig 4 :22,:27-28,:31; Fig 5 :42-45,:48; Fig 14 :59-60,:147,:154-155;
Fig 9 :19,:22,:60; Fig 6 :21,:23,:32; Fig 8 :39,:53; plus all-figures table
(1,2,3,7,10,11,13,Op).

**World (SECONDARY; each read, quoted above):**
1. D. Nag, *Wire–Correlation Tradeoffs at Exponent 7/2 for Depth-Two Threshold
   Circuits*, Zenodo `10.5281/zenodo.22774131` (Sept 15 2026), full PDF text
   extracted — the matrix sampler with one fixed trace moment (abstract, §1,
   §5 pipeline stage 5, appendix E.3/F.1/F.2). **Primary for §1.**
2. D. Nag, *Wire-Charged Restrictions: Touching and the Root-Fan-In Frontier*,
   Zenodo `10.5281/zenodo.22382524` (Sept 5 2026) — Open Problem 8.2 (read via
   dial_51's extraction, not re-opened this room).
3. D. P. Woodruff & Q. Zhang, *Subspace Embeddings and ℓ_p-Regression Using
   Exponential Random Variables*, arXiv:1305.5580 (2013/2014) —
   https://arxiv.org/abs/1305.5580 (oblivious subspace embedding; "simultaneously
   for all x").
4. Z. Bujanović & D. Kressner, *Norm and trace estimation with random rank-one
   vectors*, arXiv:2004.06433 (2020) — https://arxiv.org/html/2004.06433v2
   (rank-one trace estimation; rank-one structure "significantly complicates the
   theory").
5. V. Guruswami & A. Rudra, *Explicit codes achieving list decoding capacity*,
   IEEE Trans. Inform. Theory 54(1) 2008 (folded Reed-Solomon); R. Goyal,
   P. Harsha, M. Kumar & A. Shankar, *Fast list-decoding of univariate
   multiplicity and folded Reed-Solomon codes*, arXiv:2311.17841 (2024) —
   https://arxiv.org/abs/2311.17841 ; J. Brakensiek, Y. Chen, A. Putterman,
   Z. Zhang & K. Z. Zheng, *Algorithmic List Decoding of Reed–Solomon Codes up to
   Capacity*, arXiv:2609.08005 (2026) — https://arxiv.org/html/2609.08005v1
   (folding + list decoding = batch many evaluations, cover all messages).
6. L. Trevisan, *Pseudorandomness and Combinatorial Constructions*,
   arXiv:cs/0601100 (ICM 2006) — https://arxiv.org/abs/cs/0601100
   (Nisan-Wigderson; one seed fools an entire test class; combinatorial design).
7. Q. Xin, *Faster Treasure Hunt and Better Strongly Universal Exploration
   Sequences*, arXiv:1204.5442 (2012) — https://arxiv.org/abs/1204.5442
   (universal exploration sequences; one object for all instances).
8. J. A. Tropp, *User-friendly tail bounds for sums of random matrices* (2012) —
   the imported engine named in `22774131` appendix F (rectangular matrix
   Bernstein).

**In-repo banked rows (read):** `papers/loop_settlement_dial_51.md`;
`papers/loop_settlement_dial_53.md` (commit `4dabca09`; §3 addendum);
`papers/tier3_loop_cycle04.md`;
`papers/watson_tier3_import.md`;
`papers/watson_tier3_degree_relocated.md`; `papers/watson_tier3_parallels.md`;
`papers/tier3_loop_cycle03.md`.
