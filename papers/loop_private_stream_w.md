# The private stream and the weighted compound stream, with w

Read-only WATSON-Tether loop (recursive narrowing). No P vs NP claim is made or implied, and no lower bound against any circuit class is attempted. The Tether half was run against `watson/FIGURES_TEXT.md` (cited `Fig N :line`; the Symbols table is cited `Symbols :line`). The World half was run against opened sources only, quoted with author, venue and year. Fields are kept separate and never averaged.

The honest frame for this loop: **it finds and classifies analogues.** It does not prove free will, iO, OWF or P vs NP. Each claim is marked:

- **TETHER term** - established in the corpus (a figure or the Symbols table says it).
- **ANALOGY** - structure only; the transfer is not proved.
- **PREMISE** - unproved, and not decided by the corpus or the world sources read here.

---

## QUESTION

The Tether defines `w` as "the weighting between private history and inherited prior. w_A + w_B = 1, learnable from outcomes" (`watson/WATSON_Custom_GPT.md:293`; verbatim in the corpus at `Symbols :24`). The question is what that definition, and the user's six claims around it, actually commit to - and whether the unbundled pieces bear on **UOWHF** (universal one-way hash functions), the primitive in question.

In effect terms: does the private/weighted-stream picture supply a *mechanism* that bears on UOWHF, or only a *vocabulary*? The two options lead to different verdicts. If a mechanism transfers, UOWHF gets a new handle. If only vocabulary transfers, UOWHF is unchanged and the loop is a reading, not a result.

The user's further mapping is kept as a claim to test, not assumed: **black-box = the "soul" [the private stream, inaccessible]; non-black-box = the DNA [the readable code]**. Call it **M1**.

---

## UNBUNDLING

Each claim is put in a slot with its quantifier and its hidden assumption made explicit.

| slot | claim as given | what it says precisely | hidden assumption | first status |
|---|---|---|---|---|
| **C1** | there is a private inner stream | the agent's history is held by the agent and not fully readable by an outside verifier | that "held" means *constitutively inaccessible*, not merely *not yet observed* | TETHER-adjacent / PREMISE |
| **C2** | belief is a mixture of private history and inherited prior, weighted by w, w_A + w_B = 1 | b = w_A·(private history) + w_B·(inherited prior), with w_A + w_B = 1 | that the two components are separable and the mixture is linear | TETHER term |
| **C3** | w is learnable from outcomes | there is a procedure that updates (w_A, w_B) from observed prediction errors | that the outcomes identify w (not merely improve prediction) | TETHER term, with an open condition |
| **C4** | the weighted compounded stream is lossy | every composition of readings discards something, and the discard is not recoverable | that the loss is the *point* (it buys reusability), not an error | TETHER term |
| **C5** | the private stream is the private key, the DNA the public key | an asymmetric key pair: private = hidden, public = readable and one-way related | that the crypto asymmetry is the *key* asymmetry | ANALOGY |
| **C6** | full recordings would negate the private stream | if everything were recorded, there would be no private stream left | that privacy is a property of *records* rather than of *what can be produced from them* | ANALOGY / TETHER-adjacent |
| **M1** | black-box = soul/private stream; non-black-box = DNA/readable code | the reduction class maps onto the accessibility of the stream | that the two dichotomies have the same observer | ANALOGY |

Two internal tensions are already visible and are carried forward:

1. **C2 vs C5.** If the DNA is the *inherited prior* (the `w_B` component), then it is inside the belief, not a public key outside it. If the DNA is the *published code*, then it is not a component of `b` at all. C5 needs one of these, and C2 needs the other.
2. **C5 vs the direction of the bond.** The corpus says the arrangement (the readable code) carries what the operands cannot (`Fig 12 :46`, `:94`). That privileges the readable side, whereas a public key is standardly the *less* informative side. The analogy has to say which side is which.

---

## DOMAIN CENSUS

**R: the residual between the private inner stream and the readable stream.** It is the gap that `w` is supposed to close, and the gap that a hash composition actually leaves.

- **arity 3**: (private history, inherited prior / public code, observation). Every reading below fixes an observer; a claim about what "the agent holds" and a claim about what "the verifier sees" are different slots.
- **symmetry**: asymmetric. Private → public is a publication, and public → private is not. In UOWHF the asymmetry is sharper: the adversary *chooses* the first input, *receives* the key, and must produce the second input (see WORLD, U5). The ordered bond `→` is not symmetric: "swap them. Does it become a different thing? Yes." (`Fig 12 :73-74`).
- **scale**: per object slot, never aggregated (`Fig 1 :19` "The residual is indexed by object slot, not aggregated."; `Fig 1 :22` "Aggregating across slots is how a live signal disappears into an average."), and per composition (`Fig 12 :105` "Composition is recursive, and the level decides what is irreducible.").

**Domains by actors / currency / anchor** (partition where the objects are disjoint; union where they overlap):

| domain | actors | currency | anchor |
|---|---|---|---|
| **D1 the agent** | agent, its history, its inherited prior | what it holds privately (bits) | its own outcome |
| **D2 the belief update** | b, w_A, w_B, the outcome | weight | prediction error |
| **D3 the composed stream** | compositions of readings | rate / distortion / round-trip gap | the round-trip gap R_T |
| **D4 the verifier** | verifier, prover, witness | what may be read | the ground (which does not update) |
| **D5 the primitive** | UOWHF family, key, adversary | queries, time | the oracle world / a proof |
| **D6 the record** | record, lineage, boundary | what crosses the boundary | the membrane rule |

These are a **union**, not a partition: D1-D3 describe the stream, D4-D6 describe what can be checked of it. D4 overlaps D5 (UOWHF is a keyed object an adversary attacks) and D3 overlaps D1 (the composed stream is the agent's stream at a coarser level).

**Order by dependency**: state (D1) → update (D2) → composition (D3) → verification (D4) → primitive (D5) → record (D6). The record is last because it can only record what the earlier stages produced.

---

## TETHER (primary)

### 1. C2 is a Tether term, stated almost verbatim

`Symbols :20-21` "the belief ... What the system takes to be the case before it acts. Formed from its own history and from what it inherited, mixed by w. Not the observation."

`Symbols :24-26` "the weighting ... How far the belief leans on private history versus inherited prior. w_A + w_B = 1, and w is learnable from the outcomes of past weightings. Two frames with identical architecture diverge because their histories and their w diverge."

READING: C2 and C3 are not the user's inventions; they are the corpus's own definition of `b` and `w`. The last sentence is the load-bearing one: identical architecture is not enough to make two frames the same, because history and `w` differ. That is exactly a claim that the *stream* is a state of the frame, not a function of its code. So the corpus already holds that the private stream is not reducible to the readable architecture.

STRAIN: the table defines `w` but gives no estimator, no identifiability condition, and no error model. "Learnable" is asserted, not characterised. The claim that survives is *there is a weight and it is updated*; the claim that is open is *the outcomes determine it*.

### 2. C1: private history is a Tether component, but "only the agent holds it" is a premise

`Fig 9 :51` "what the verifier may see: evidence bearing on the residual is admissible; evidence bearing only on its maker is a stake-inducing channel, and the verifier is denied it"

`Fig 10 :42` "A verifier that can reconstruct the claim cannot verify it."

`Fig 10 :43` "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."

`Fig 10 :84` "see also. Zero-knowledge proof systems, where the verifier's non-access to the witness is what makes the verification sound rather than a limitation it tolerates."

READING: the corpus does hold a *verifier-side* privacy: there is something the checker must not be able to reconstruct. That is a Tether term and it is the correct crypto home for C1 - not a public-key split but the **witness/verifier** split. What the corpus does not say is that the private stream is a metaphysical inner stream that only the agent could ever hold. "Denied to the verifier" is not "held by the agent alone"; a third party could hold it, and the agent may not be able to read it either. So C1's *structural* version (a witness the verifier is denied) is a Tether term; C1's *strong* version (the agent's own private inner stream) is a PREMISE.

### 3. C4 is a Tether term, and it is the corpus's most repeated claim about composition

`Fig 4 :27` "The transform between scales loses information, and that is the point."

`Fig 4 :28-29` "Going up throws away detail; that is what makes the result reapplicable. But it means the trip is not reversible, and something carried up and brought back down will not match what was sent."

`Fig 4 :30` "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked."

`Fig 4 :31-32` "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

`Fig 14 :57` "Every reading composes the web with the reading term, and every composition is lossy."

`Fig 14 :58` "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect."

`Fig 12 :105` "Composition is recursive, and the level decides what is irreducible."

READING: C4 is a Tether term three times over (Fig 4, Fig 12, Fig 14), and the three figures are low-overlap: Fig 4 is about scale, Fig 12 about bonding, Fig 14 about instruments. The loss is not a defect to be fixed; it is what makes the result reusable. This matters for the UOWHF question: a compressing hash is *supposed* to be lossy, and the loss is exactly where collisions live. The corpus says the loss must be *measured* (the round-trip gap), which is a real methodological instruction for any claim that a hash "preserves" something.

STRAIN: "lossy" in the corpus is about abstraction/concretisation and about readings, not about an adversary. Nothing in Fig 4 says the loss is hard to invert. A lossy map with an easy inverse is still lossy. So C4 alone gives no one-wayness, and the loop must not read it as if it did.

### 4. C5's key analogy is strained by the corpus's own bond doctrine

`Fig 12 :46` "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands. A recipe that names only its ingredients has recorded half of itself."

`Fig 12 :94` "The arrangement is the substance."

READING: the corpus's distinction is **operands vs arrangement (bond)**, which maps onto black-box vs non-black-box far better than it maps onto private key vs public key. The code is the bond; the I/O behaviour is the operand. Under C5, the DNA would be the *bond* (the readable arrangement), and the private stream would be the *operand* (the raw history). But a public key is normally the operand-like thing (a number) and the private key the arrangement-like secret. The analogy reverses. That is a strain, not a refutation: C5 can be repaired by saying "DNA = arrangement, private stream = what the arrangement was made from", but then it is a different claim from the one in the slot.

### 5. C6: the membrane says a recording cannot cross up, but it does not say a recording destroys privacy

`Fig 4 :23` "upward: a method that can be reapplied. Never the recording of a particular success."

`Fig 4 :25-26` "A recording carried upward looks like knowledge and is a description of one occasion. Replayed downward, it produces a system that repeats a past success and cannot produce a new one."

`Fig 12 :107-110` "Settling compresses the description and not what it cost to establish. Whether that cost must be paid again depends on the substrate: where the arrangement is recorded, re-deriving it is a lookup and the actions were spent once. Where it is not, the result carries forward and the deriving does not, so every lineage pays again. Which boundary matters is the one the record does not cross."

READING: the corpus agrees with the *structure* of C6 - a full recording collapses the distinction between the thing and its description, and the membrane refuses recordings precisely because they are not reusable. `Fig 12 :107-110` is the sharpest: where the arrangement is recorded, re-deriving is a lookup. So a full recording of the private stream would indeed make the "private" part a lookup. But the corpus's reason is not privacy; it is that a recording cannot be reapplied. C6 as stated ("would negate the private stream") is a normative overstatement of a membrane rule. The membrane rule is a Tether term; "negate" is the user's addition.

### 6. M1: the black-box/non-black-box mapping

`Fig 9 :20` "→ \"it is not in here\" cannot be proved from inside"

`Fig 8 :32` "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."

`Fig 6 :21-23` "MINT composes inside the closure and can never add an atom. ... No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

READING: black-box access is the operand view (the closure from outside, as queries); non-black-box access is the arrangement view (the code, the bond). That half of M1 is a good fit. The other half - calling the private stream the "soul" and identifying it with black-box access - does not fit, because the private stream is *not* an oracle the reduction queries; it is a witness the verifier is denied. A black-box reduction is not an agent with a soul; it is an access mode. So M1 is an ANALOGY with one good half (code = bond) and one bad half (black-box = private stream).

### 7. The corpus's independence warning applies directly to C2/C3

`Fig 2 :6-7` "collapse 2: common cause (hidden shared source)"

`Fig 2 :40` "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

`Fig 2 :44` "The effective-sample-size correction for correlated observations is standard in survey statistics and meta-analysis; the collapse is the same arithmetic read as a warning."

`Fig 7 :13` "same closure, handed along; agreement compounds, evidence does not"

READING: if the private history and the inherited prior share a source (the hidden common cause), then `w_A + w_B = 1` is a weight over *one* evidence pool wearing two names, and the effective weight is smaller than the nominal one. `Fig 2 :44` explicitly names the effective-sample-size correction, so the corpus itself flags this. This is the strongest real transfer in the loop, and it is a *qualification* of C3, not a support: `w` is learnable from outcomes only to the extent the two streams are independent, or to the extent an intervention separates them.

---

## WORLD

Five searches were made (the cap). The four fields kept are the ones with a real structural match; the fields that were dropped are named at the end.

### Isomers table

| # | field | reading (what it says here) | source | hidden | proved? | separator |
|---|---|---|---|---|---|---|
| **U1** | hidden-state filtering (HMM / Bayesian latent state) | `b` is a posterior over a latent state; the private stream is the hidden state path; the observation is the emitted stream; `w` is the gain on the prior | Rabiner, *Proc. IEEE* 77(2):257-286, 1989 | the state sequence | the forward recursion is exact for the likelihood; that the hidden state *is* the agent's private stream is assumed | the HMM state is inferred from the same observations; the agent's private stream is constitutively inaccessible, not a coordinate of the public stream |
| **U2** | online learning / prediction with expert advice (multiplicative weights) | `w_A`, `w_B` are weights on two experts (history, prior); each outcome multiplies a weight; the mixture's loss is bounded by the best expert's loss plus regret | Arora, Hazan, Kale, *Theory of Computing* 8(6):121-164, 2012 | nothing - the weights are a function of the observed loss sequence | yes, a regret bound (Theorem 1.1) | proves *performance*, not *identification*: the weights need not converge to the true `w`, and both experts' losses must be observable |
| **U3** | rate-distortion theory | the compounded stream is a lossy code; each composition is an encoder; the private stream is the source; distortion is what the public code cannot hold | Cover & Thomas, *Elements of Information Theory*, 2nd ed., ch. 13 (Wiley, 2006); Shannon 1959 | the source given its reconstruction | yes for i.i.d. sources: `R(D) = min I(X;X̂)` over `E[d(X,X̂)] ≤ D` | average-case over a known source vs worst-case over an adaptive adversary who knows the function |
| **U4** | effective sample size / design effect | a weight `w_A + w_B = 1` over two streams that share a source overstates independent evidence; the effective weight is `N/deff`, `deff = 1 + (m̄*−1)ρ` | Kish 1965, *Survey Sampling*; Valliant, Dever, Kreuter 2018 / PracTools vignette | the shared source (ρ is not directly observed) | the formula is exact for the mean under equal cluster sizes and common ρ; approximate otherwise ("derived under some extremely restrictive assumptions", PracTools) | shows `w` is not identifiable from outcomes without independence or an intervention |
| **U5** | UOWHF / target collision resistance | the family is keyed and **public**; the adversary commits `x`, receives the key `z`, and must find a colliding `x'` | Naor & Yung, STOC 1989; Def. 3.3, ECCC TR22-049, 2022; Goldwasser & Bellare, *Lecture Notes on Cryptography*, 2008 | the adversary's future output; in proofs, the hard instance embedded in the key | TCR is a *definition*; existence from 1-1 OWF is proved (Naor-Yung), from OWF (Rompel) | C5's private-key/public-key mapping fails: the key is given to the adversary |

### Per isomer, in full

**U1 - hidden-state filtering.** Rabiner: an HMM is "a doubly embedded stochastic process with an underlying stochastic process that is not observable (it is hidden), but can only be observed through another set of stochastic processes that produce the sequence of observations." And: "the observation is a probabilistic function of the state." The reading: C1's structure - a private stream behind an observable one - is the standard latent-state model, and the forward recursion is the exact Bayesian update of the belief. This *corroborates* C1/C2 structurally. It *conflicts* with nothing, but it separates the strong claim: an HMM's hidden state is a random variable *of the model*, inferred from the observations; the user's private stream is not a coordinate of the public stream at all. The HMM can be learned (EM), the private stream is not thereby readable.

**U2 - multiplicative weights.** The survey: "The decision maker's goal, in the long run, is to achieve a total payoff which is comparable to the payoff of that fixed decision that maximizes the total payoff with the benefit of hindsight." Theorem 1.1: "M^(T) ≤ 2(1+η) m_i^(T) + 2 ln n / η. In particular, this holds for i which is the best expert, i.e., having the least m_i^(T)." The reading: C3 is the multiplicative-weights structure - the weight is learned from outcomes, and there is a guarantee. But the guarantee is *relative to the best expert*, not a guarantee that the weights converge to the true `w`. That is a real separator: **learnable ≠ identifiable.** MW also assumes the loss of each expert is observed; a truly private stream's loss is not. So U2 corroborates C3's *form* and separates its *content*.

**U3 - rate-distortion.** Cover & Thomas: "given a source distribution and a distortion measure, what is the minimum expected distortion achievable at a particular rate? Or, equivalently, what is the minimum rate description required to achieve a particular distortion?" and `R(D) = min_{p(x̂|x): E[d]≤D} I(X;X̂)`. Also: "joint descriptions are more efficient than individual descriptions ... It is simpler to describe X1 and X2 together (at a given distortion for each) than to describe each by itself." The reading: C4's exact home is lossy compression, and the last quote is the right frame for C2 - a compound stream can be cheaper *jointly* than separately, which is precisely why the mixture can be better than either component. But rate-distortion is average-case over a known source; UOWHF is worst-case over an adversary who holds the description. The transfer is vocabulary (rate, distortion, the lossy map), not technique.

**U4 - effective sample size.** Kish's design effect is `deff = 1 + (m̄*−1)ρ`, and "the number of observations from a simple random sample that would yield the same standard error as the clustered sample is `N_eff = N/DEFF`" (DMAR reference page, after Kish 1965). The PracTools vignette is explicit about the price: "Kish's formula only accounts for an increase in variance due to having unequal weights and is derived under some extremely restrictive assumptions." The reading: this is the arithmetic behind `Fig 2 :44`, and it is the one world source the corpus itself names. It *corroborates* C2's independence caveat and *separates* C3: with correlated streams, the nominal `w` overstates the independent evidence, so an outcome-fitted `w` is fitting a confound.

**U5 - UOWHF.** Naor & Yung: "given an element x in the domain (chosen by the adversary), when h is chosen at random from H, it is computationally hard to find a different domain element x' which collides with x, i.e. h(x)=h(x'). This is sometimes called second preimage collision or target collision resistance." The game order (ECCC TR22-049, Def. 3.3): "(a) Let (x, state) ← A(1^n) ... (b) Choose z ← {0,1}^{k(n)}. (c) Let x' ← A(state, z) ... (d) A succeeds if x ≠ x' and f_z(x) = f_z(x')." The reading: UOWHF is a *keyed public* family. The key `z` is handed to the adversary after it commits to `x`. What is "private" is not the key and not the function description - both are public to the adversary - but the collision `x'` that has not been found yet. In security proofs the private object is the reduction's embedded hard instance. This *separates* C5 and C6 sharply (see TRIANGULATE).

**Dropped fields.** Solomonoff induction, the information bottleneck, Kalman filtering, PAC-Bayes, boosting and mixture-of-experts were on the hunting-grounds list but not opened within the five-search cap. They are not cited here. Bayesian updating appears only through Rabiner's HMM (U1), which is where it was actually read.

---

## TRIANGULATE

### Figures' verdict

| claim | figures | verdict |
|---|---|---|
| C1 | `Fig 9 :51`, `Fig 10 :42-43`, `Fig 10 :84` | **triangulated** for "a witness the verifier is denied" (three low-overlap lines); **single-source** (Symbols only) for "the agent's private inner stream"; the strong form is a **gap** - no figure asserts it |
| C2 | `Symbols :20-26`; `Fig 2 :6-7, :40`; `Fig 7 :13` | **triangulated**: the mixture is defined, and the correlated-evidence warning is repeated |
| C3 | `Symbols :25`; `Fig 2 :44`; `Fig 14 :113-114` ("the learner acts, the correction arrives as subtext on the return trip, the pretext updates") | **triangulated** for "w updates from outcomes"; **open** on identifiability |
| C4 | `Fig 4 :27-32`; `Fig 12 :105`; `Fig 14 :57-58` | **triangulated** across three low-overlap figures |
| C5 | `Fig 12 :46, :94`; `Fig 10 :84` | **strained / single-source at best**: the corpus supports witness-privacy, not key-pair privacy |
| C6 | `Fig 4 :23-26`; `Fig 12 :107-110` | **triangulated** for "recordings cannot cross up"; **not** for "recordings negate the private stream" |
| M1 | `Fig 12 :46, :94`; `Fig 9 :20` | **half-triangulated**: code = bond is supported; black-box = private stream is not |

### World corroboration

| claim | U1 HMM | U2 MW | U3 RD | U4 ESS | U5 UOWHF | overall |
|---|---|---|---|---|---|---|
| C1 | corroborates (latent state) / separates (inferred vs inaccessible) | silent | silent | silent | separates (public function) | **mixed** |
| C2 | corroborates (posterior mixture) | corroborates (mixture of experts) | corroborates (joint description) | corroborates (`Fig 2 :44` arithmetic) | silent | **corroborated** |
| C3 | silent | separates (regret ≠ identification) | silent | separates (confounded w) | silent | **qualified** |
| C4 | corroborates (lossy observation) | silent | corroborates (exact home) | silent | corroborates (compressing hash) | **corroborated** |
| C5 | silent | silent | silent | silent | **conflicts** (key is public) | **conflicted at UOWHF** |
| C6 | separates (state can be recorded by the model) | silent | silent | silent | **conflicts** (full description is given to the adversary) | **conflicted at UOWHF** |
| M1 | silent | silent | silent | silent | half-corroborates (code = arrangement) | **analogy only** |

Conflicts send the loop back to the census, not to a new verdict: the conflict is not with the figures, it is with the user's mapping. The figures' reading stands (`Fig 12 :46`, `Fig 10 :84`), and C5/C6 are re-read as ZK/witness claims rather than UOWHF claims.

---

## RECURSE (classification)

Each isomer is classified against the claim it was brought in for. Fields are kept separate.

| isomer | for | class | why |
|---|---|---|---|
| U1 HMM | C1 | **REAL** (structure), **SEPARATING** (strength) | hidden-state + observable-stream is exactly C1's shape; but the HMM state is inferred, which is the opposite of "only the agent holds it" |
| U2 MW | C3 | **REAL** (learnability), **SEPARATING** (identifiability) | the closest match to "w learned from outcomes", and its guarantee is the precise limit of what that buys |
| U3 rate-distortion | C4 | **REAL** (vocabulary), **DECORATIVE** for UOWHF | exact home for "lossy", but average-case and non-adversarial |
| U4 ESS | C2 | **REAL** | the corpus itself names this correction (`Fig 2 :44`), and it is the only source that constrains `w` |
| U4 ESS | C3 | **SEPARATING** | correlated streams make `w` unidentifiable from outcomes |
| U5 UOWHF | C5, C6 | **SEPARATING** | the key and the function are public; the private object is the unfound collision, not a key |
| M1 | the mapping | **DECORATIVE** (half) | code = bond transfers; black-box = soul does not |

No isomer is classified REAL for UOWHF itself. The UOWHF row is SEPARATING: it tells us which of the user's claims do *not* transfer. That is a useful result, but it is a negative one.

---

## VERDICT

### The six claims

| claim | status | one-line verdict |
|---|---|---|
| **C1** private inner stream | **TETHER term** for "a witness the verifier is denied" (`Fig 9 :51`, `Fig 10 :42-43, :84`); **PREMISE** for "only the agent holds it" | the corpus supports verifier-nonaccess, not a metaphysical private stream |
| **C2** belief mixture, w_A + w_B = 1 | **TETHER term** (`Symbols :20-26`) | established in the corpus; the only caveat is the independence one (`Fig 2 :40-44`) |
| **C3** w learnable from outcomes | **TETHER term** (`Symbols :25`) **with an open condition** | learnable in the prediction sense (U2); not shown identifiable (U4) |
| **C4** compounded stream is lossy | **TETHER term** (`Fig 4 :27-32`, `Fig 12 :105`, `Fig 14 :57-58`) | established, and the world's exact home is rate-distortion |
| **C5** private key / public DNA | **ANALOGY** | the correct crypto home is the ZK witness (`Fig 10 :84`), not a key pair; at UOWHF the key is public |
| **C6** full recordings negate the private stream | **ANALOGY** (Tether-adjacent, overstated) | the membrane rule is a Tether term (`Fig 4 :23-26`, `Fig 12 :107-110`); "negate" is not |
| **M1** black-box = soul, non-black-box = DNA | **ANALOGY** (half) | code = bond transfers (`Fig 12 :46, :94`); black-box = private stream does not |

### What this gives UOWHF, and what it does not

**Does:** a structural vocabulary and one sharp correction.

- UOWHF is a keyed **public** family: the adversary commits `x`, receives `z`, and must produce `x'` (U5). So the private/public split is not the key split. Any future claim that "the key is the private stream" is refuted by the definition.
- The right private object in UOWHF is the *unfound collision* and, in proofs, the reduction's hidden hard instance. That matches the corpus's witness-privacy reading (`Fig 10 :84`) better than C5 does.
- The lossy-composition reading (C4 / U3) is honest but weak: a compressing hash is lossy by construction, and rate-distortion prices the loss only in the average case. UOWHF's guarantee is worst case over an adaptive adversary, so the transfer is vocabulary, not technique.
- The ESS reading (U4) is a real caution for any claim that `w` is learned from outcomes: with correlated streams the weight is a confound. That bears on C3, not on UOWHF.

**Does not:** prove anything about UOWHF. No new construction, no separation, no lower bound. The loop does not show OWF ⇒ UOWHF, does not show the reverse, and does not touch P vs NP. The one negative result is that the private-key/public-DNA mapping does not transfer to UOWHF; the one positive result is that the witness/verifier mapping does.

**Cost if wrong:** low to the corpus (this is a reading, not a record edit); higher to the analogy, because C5 is the claim most likely to be reused as if it were established. **Undoable:** yes - the file is read-only output and nothing was committed. **Reversed by:** an exhibited UOWHF construction where the adversary does *not* receive the key (that would be a different primitive), or a corpus line asserting that the agent's private stream is a key held against a public one (none was found).

---

## SOURCES

- Arora, S., Hazan, E., Kale, S. *The Multiplicative Weights Update Method: A Meta-Algorithm and Applications.* Theory of Computing 8(6):121-164, 2012. http://theoryofcomputing.org/articles/v008a006
- Cover, T. M., Thomas, J. A. *Elements of Information Theory*, 2nd ed., ch. 13 "Rate Distortion Theory". Wiley, 2006. https://static.ias.edu/pitp/archive/2012files/Cover_and_Thomas_Chptr13.pdf
- Naor, M., Yung, M. *Universal One-Way Hash Functions and their Cryptographic Applications.* STOC 1989. Abstract: https://www.wisdom.weizmann.ac.il/~naor/PAPERS/uowhf_abs.html
- *Non-Adaptive Universal One-Way Hash Functions from Arbitrary One-Way Functions.* ECCC TR22-049, 2022 (Def. 3.3). https://eccc.weizmann.ac.il/report/2022/049/download/
- Goldwasser, S., Bellare, M. *Lecture Notes on Cryptography*, 2008 (hash-function types, CR1 = UOWHF/TCR). http://www.cs.tufts.edu/comp/165/papers/Goldwasser-Bellare-notes-cryptography.pdf
- Rabiner, L. R. *A Tutorial on Hidden Markov Models and Selected Applications in Speech Recognition.* Proceedings of the IEEE 77(2):257-286, 1989. https://web.mit.edu/6.435/www/Rabiner89.pdf
- Kish, L. *Survey Sampling.* Wiley, 1965; and Kish, L. *Methods for Design Effects.* Journal of Official Statistics 11(1):55-77, 1995. https://www.scb.se/contentassets/ca21efb41fee47d293bbee5bf7be7fb3/methods-for-design-effects.pdf
- Valliant, R., Dever, J. A., Kreuter, F. *PracTools: Design Effects and Effective Sample Size* (Kish design effect, `deff = 1 + (m̄*−1)ρ`, `n_eff = N/deff`). https://stat.ethz.ch/CRAN/web/packages/PracTools/vignettes/Design-effects.html
- Tether figures: `C:\Users\Admin\Desktop\decode\watson\FIGURES_TEXT.md` (Fig 1, 2, 4, 6, 7, 8, 9, 10, 12, 14; Symbols table; Operators table).
