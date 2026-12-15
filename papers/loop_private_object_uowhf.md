# The private object in a proof: what "private" means in a reduction

Read-only WATSON-Tether loop (recursive narrowing), the room after `loop_private_stream_w.md`. No P vs NP claim is made or implied, and no lower bound against any circuit class is attempted. The Tether half was run against `watson/FIGURES_TEXT.md` (cited `Fig N :line`; the Symbols table is cited `Symbols :line`). The World half was run against sources opened in this session only, quoted with author, venue and year where the venue was read. Fields are kept separate and never averaged.

Classification used throughout: **TETHER term** (a figure says it), **PROVED** (a definition or a proof in the sources read establishes it), **ANALOGY** (structure only, transfer not proved), **OPEN** (not decided by corpus or sources).

---

## QUESTION

The prior room (`loop_private_stream_w.md`) established that for UOWHF the key and the function are public to the adversary, so the private/public-key mapping does not transfer, and that the correct private object is the unfound collision - and, in proofs, the reduction's embedded hard instance.

This room unbundles "private" as it appears in a cryptographic **proof**. A reduction embeds a hard instance inside the oracle or view it simulates; the adversary cannot find it; that is loosely called the proof's "private stream." The question is what the precise structure is, and what the Tether says about it. Five claims are supplied (D1-D5) and each is put in a slot before anything is concluded.

---

## UNBUNDLING

| slot | claim as given | what it says precisely | hidden assumption | first status |
|---|---|---|---|---|
| **D1** | the simulated view is indistinguishable from the real one [the adversary cannot tell] | for every efficient distinguisher the advantage between the simulated and the real view is negligible | that "cannot tell" is a *distributional* fact, not a fact about a mind | PROVED as a proof obligation; TETHER-adjacent |
| **D2** | the reduction KNOWS the embedded instance; the adversary does not | R holds auxiliary input y (and often a trapdoor); A's view V(y,r) does not determine y | that "knows" is one thing - but R knows the *image and its location*, not the *preimage* | PROVED, with the split |
| **D3** | that asymmetry is the source of the proof's power [not the adversary's stupidity] | the gap between R's knowledge and A's knowledge is what makes the argument work | that the gap is a single quantity, and that it is *knowledge* rather than *complementary abilities* | ANALOGY / half |
| **D4** | the "private stream" of a proof is therefore the reduction's knowledge, not the agent's | the private object is R's, and the agent's private stream is a different thing | that a proof has a "stream" at all, and that "the agent" is a party to the proof | ANALOGY / OPEN |
| **D5** | UOWHF is a target-collision game: the adversary commits first, then the key is random - so the private object changes role | the quantifier order is `A` commits x, then `z ← key`, then `A` outputs x' | that this order is what lets the reduction embed, rather than merely what weakens the adversary | PROVED (definition) |

Two tensions are already visible and are carried forward:

1. **D2 vs D3.** If R "knows the embedded instance," that is knowledge of the *problem*, not of the *answer*. A reduction that knew the answer would not need A at all. So the asymmetry cannot simply be "R knows more"; it must be "R knows a different side."
2. **D2 vs D4.** In the zero-knowledge reading the *prover* holds the witness and the *verifier* is denied it. In the reduction the party holding the hidden thing is R, which is on the challenger/checker side, while the adversary A is the one denied. The holder is inverted between the two pictures, so "private stream" cannot be the same slot in both.

---

## DOMAIN CENSUS

**R: the residual between the adversary's view and the embedded instance.** It is the gap between what A's view determines and what R actually holds, and it is the quantity the proof must bound.

- **arity 3**: (reduction R, adversary A, embedded instance y with its trapdoor/planting). Every reading fixes a party; a claim about "what R knows" and a claim about "what A sees" are different slots.
- **symmetry**: asymmetric, and in two directions at once. R -> A: the view is a function of y (publication). A -> R: A's output x' is read by R (production handed back). Neither direction is invertible: A cannot recover y from the view (D1), and R cannot produce x' itself (Fig 10 :43). The ordered bond is not symmetric: "swap them. Does it become a different thing? Yes." (`Fig 12 :73-74`).
- **scale**: per instance, per reduction, per query - never aggregated. `Fig 1 :19` "The residual is indexed by object slot, not aggregated."; `Fig 1 :22` "Aggregating across slots is how a live signal disappears into an average." A bound on the *average* distinguishing advantage is not a bound on the one hybrid where the planted instance sits.

**Domains by actors / currency / anchor** (a union, not a partition):

| domain | actors | currency | anchor |
|---|---|---|---|
| **D1 the game** | challenger, adversary A, key z | queries, time, advantage | the target-collision event `f_z(x)=f_z(x')` |
| **D2 the reduction** | R, A, instance y, planting map | what is known / what is recognised | the solution test `Check(y, ·)` |
| **D3 the view** | simulator, distinguisher, hybrids | distinguishing advantage (a distance) | the real game's distribution |
| **D4 the proof** | author, reader, reduction, theorem | validity | the assumption (OWF) |
| **D5 the primitive** | UOWHF family, key, x, x' | collision | the definition |

These overlap: D2 and D3 share the same view; D4 is what makes D2 a proof rather than an algorithm; D5 is the object D1-D4 are about. **Order by dependency**: primitive (D5) -> game (D1) -> view (D3) -> reduction (D2) -> proof (D4).

---

## TETHER

Each line is quoted verbatim before any conclusion is drawn from it.

### 1. D1: indistinguishability is a projection, not identity

`Fig 14 :58` "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect."

`Fig 4 :27-32` "The transform between scales loses information, and that is the point. ... So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked. The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

READING: the simulated view is a *projection* of the real game, and the proof's obligation is exactly `Fig 4`'s: measure the round-trip gap, which in the cryptographic language is the distinguishing advantage. `Fig 14 :58` supplies the discipline that the proof must keep the *lineage* (which hybrid is which), even when two views are perfectly indistinguishable. That is the hybrid argument stated as a figure.

STRAIN: the corpus says the gap is "not an error to eliminate." A cryptographic proof does try to make the advantage negligible - it does eliminate it. The corpus's point is about *reusability* (a lossy abstraction is what travels), not about adversarial security. So the match is structural, not normative: the proof measures the gap per hybrid, as the corpus says, but it also drives it to zero.

### 2. D2: the verifier's non-access, and the checker that cannot produce

`Fig 9 :51` "what the verifier may see: evidence bearing on the residual is admissible; evidence bearing only on its maker is a stake-inducing channel, and the verifier is denied it"

`Fig 10 :42` "A verifier that can reconstruct the claim cannot verify it."

`Fig 10 :43` "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."

`Fig 10 :84` "see also. Zero-knowledge proof systems, where the verifier's non-access to the witness is what makes the verification sound rather than a limitation it tolerates."

READING: the corpus holds a verifier-side privacy, and it holds it in a sharp form: the checker must be *unable to produce* what it checks. Applied to the reduction, R is the checker and the collision x' is what it checks. R must not be able to produce x'. This is the opposite of the naive D2: R does **not** know the answer. What R knows is y and where y sits - the *instance* and its *lineage* - and that is what lets it recognise a winning x' when A returns one.

So D2 splits: **R knows the image and the planting; R does not know the preimage.** The source-level structure confirms it. The reduction in the UOWHF-from-OWF construction *plants* the challenge: "Given input y, we choose random x1,x2 and plant y in G_{h,x1,x2}. That is, we choose a random h conditioned on the event that h(x1,f(x2)) = h(x'1,y) for some x'1 ∈ f^{-1}(f(x1)). Since there are about n such pairs, we can hope that the planted pair (x'1,y) will be output by A with good probability." (Barhum & Maurer, *J. Cryptology* 2024.) R knows y and the event it conditioned on; it does not know x'1.

STRAIN: `Fig 10 :43` is about a *soundness* checker, whereas R in a reduction is a simulator of the challenger, not a verifier of the theorem. The transfer is one of role-shape (cannot produce what it checks), not of identity. And `Fig 10 :42` cuts the other way: R knows y, which is part of A's generating process - but R does not *read A's interior*, only its I/O, so it stays outside in the sense `Fig 10 :50-51` requires: "Looking inside the frame it grades is how the seat stops being outside."

### 3. D2/D4: the lineage is the term, and provenance is not the verdict

`Fig 13 :129` "Nothing about a composed term tells you, from looking at it, which route produced it or whether that route was available. ... It is recoverable from the lineage."

`Fig 13 :130` "A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term."

`Fig 10 :65-66` "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that, and a wrong ruling stays wrong however clean its record."

READING: this is the closest Tether statement to D4. What the adversary holds is the *term* (the view); what R holds is the *lineage* (the planting route). The corpus says the lineage is not commentary on the term - it is the term. Read in the proof, that says the simulated view is not "the real view plus a secret"; the secret route *is* the object. But `Fig 10 :65-66` is the brake: the lineage shows the simulation was reached legitimately, never that A's collision is a valid solution. The ground - the solution test `Check(y,·)` - does that. So R's private knowledge is *provenance*, and provenance is explicitly not a verdict.

### 4. D3: independence, and the hidden shared source

`Fig 2 :6-7` "collapse 2: common cause (hidden shared source)"

`Fig 2 :40` "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

`Fig 9 :60` "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

READING: in a reduction the simulated and real views *share* the embedded instance as a common cause. `Fig 2 :40` would call that disqualifying - if A's success were being used as *corroborating evidence*. But it is not: R does not infer "the instance is hard" from A's success; R *tests* A's output against y. The shared source is the channel, and the verdict comes from the test. So `Fig 2 :40` applies as a warning against a *bad* reduction that treats A's success as independent confirmation, and `Fig 9 :60` states the correct discipline: A's output is a filter input, the witness test is the verdict.

STRAIN: this is a real qualification of D3. "The asymmetry is the source of power" reads the shared hidden source as an asset. The corpus reads a hidden shared source as a hazard first. Both are true in different places: the hazard is to the *inference*, the asset is to the *transfer of success*. They must not be averaged.

### 5. D4/D5: the witness is imported, and the public commitment is what buys the privacy

`Fig 9 :19-20` "the witness is always imported / → \"it is not in here\" cannot be proved from inside"

`Fig 6 :21-23` "MINT composes inside the closure and can never add an atom. ... No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

READING: for UOWHF the "witness" (a colliding x') is not derivable by R from what it holds; R must get it from A, i.e. it is imported. That is exactly `Fig 9 :19`. And the import works because A's closure differs from R's: A holds the production ability R lacks. So the proof is a *contact* between two frames with different closures, which is `Fig 6 :23`'s only mechanism that moves a bound.

The definitional order is what makes the contact possible. Mironov (*Eurocrypt* 2001) quantifies it: "the only difference between them is in the degree of freedom that the adversary has in choosing one of the colliding elements. In case of a UOWHF, the adversary commits to x before he knows the key ... This difference can be easily quantified by specifying how many bits of x the adversary commits to before he knows the key." The ECCC definition fixes the order as a game: "(a) Let (x, state) ← A(1^n) ... (b) Choose z ← {0,1}^{k(n)}. (c) Let x' ← A(state, z) ... (d) A succeeds if x ≠ x' and f_z(x) = f_z(x')." (Mao, Mazor & Zhang, ECCC TR22-049, Def. 3.3, 2022.)

So the private object's role does change (D5), and the change is precise: A's *public* commitment x is what lets R choose where to plant y, *after* seeing x. The privacy is purchased by publication. A's own act of committing is the resource R spends.

---

## WORLD

Five searches were made (the cap). Sources are quoted from what was opened; where a venue was not read it is not asserted.

| # | source | quote (verbatim) | what it establishes here |
|---|---|---|---|
| **W1** | Naor & Yung, *Universal One-Way Hash Functions and their Cryptographic Applications*, STOC 1989 (abstract) | "given an element x in the domain (chosen by the adversary), when h is chosen at random from H, it is computationally hard to find a different domain element x' which collides with x, i.e. h(x)=h(x'). This is sometimes called second preimage collision or target collision resistance." | the primitive's definition; the adversary chooses x *first* |
| **W2** | Mao, Mazor & Zhang, *Non-Adaptive UOWHF from Arbitrary OWF*, ECCC TR22-049 / eprint 2022/431, 2022 (Def. 3.3, Algorithm 3) | "(a) Let (x, state) ← A(1^n) ∈ {0,1}^{m(n)} × {0,1}^*. (b) Choose z ← {0,1}^{k(n)}. (c) Let x' ← A(state, z) ∈ {0,1}^{m(n)}. (d) A succeeds if x ≠ x' and f_z(x) = f_z(x')." | the exact quantifier order (D5), as a game |
| **W3** | Rogaway & Shoup, *Using Hash Functions as a Hedge against Chosen Ciphertext Attack* (tcr-hash) | "The adversary must choose one point, say M, in a way which does not depend on K, and then, later, given K, the adversary must find a second point M' ... While it might be easy to find a collision M,M' in F_K by making both M,M' depend on K, the adversary may be unable to find collisions if she is forced to 'commit' to one point of the collision before seeing K." | why the commitment order is the whole weakening |
| **W4** | Mironov, *Hash Functions: From Merkle-Damgård to Shoup*, EUROCRYPT 2001 | "In case of a UOWHF, the adversary commits to x before he knows the key ... This difference can be easily quantified by specifying how many bits of x the adversary commits to before he knows the key." | UOWHF = CR^0, the zero-flexibility end; the order is a *parameter* |
| **W5** | Rompel, *One-Way Functions are Necessary and Sufficient for Secure Signatures*, STOC 1990 | "we construct a series of functions, each one closer to our goal of a one-way hash function. ... Next, ... we construct a function f2 such that most siblings under f2 are provably hard to find. Then ... f3 with the property that almost all the time, it is hard to find any sibling." | the reduction is a chain of hybrids; each step narrows what A can find |
| **W6** | Haitner, Holenstein, Reingold, Vadhan & Wee, *Inaccessible Entropy II*, Theory of Computing 16(8), 2020 (Eurocrypt 2010) | "we show (rather easily) that it is hard to sample x' with almost full entropy among all the possible such values of x'. The rest of our construction simply amplifies and exploits this basic property." | the mechanism is an *entropy gap*, not a knowledge gap: A can produce x' but not with full entropy |
| **W7** | Barhum & Maurer, *Simple Constructions from (Almost) Regular OWFs*, J. Cryptology 2024 | "Given input y, we choose random x1,x2 and plant y in G_{h,x1,x2}. That is, we choose a random h conditioned on the event that h(x1,f(x2)) = h(x'1,y) for some x'1 ∈ f^{-1}(f(x1)). Since there are about n such pairs, we can hope that the planted pair (x'1,y) will be output by A with good probability." | the embedding made explicit: R knows y and the conditioning event, not the preimage |
| **W8** | Lindell, *How To Simulate It - A Tutorial on the Simulation Proof Technique*, ECCC 2017/112 | the simulator's three tasks: "1. It must generate a view for the real adversary that is indistinguishable from its real view; 2. It must extract the effective inputs used by the adversary in the execution; and 3. It must make the view generated be consistent with the output that is based on this input." | D1 is one of *three* jobs, and the other two are extraction and consistency - not knowledge of the answer |
| **W9** | Bhattacharyya & Mukherjee, *Non-Adaptive Programmability of Random Oracle*, 2015 | "In the security game in WNAPRO model, the reduction gets access to all three interfaces of the RO whereas the adversary can only access the interface R.eval." Also: "In contrast, the adversary can compute the hash function herself in the standard model." | the asymmetry is *model-dependent*: the ROM gives R a trapdoor A lacks; the standard model does not |
| **W10** | Bellare & Rogaway, *Random Oracles are Practical*, CCS 1993 | "Since the random oracle is part of the view, it must also be part of the output of the simulator; i.e. the simulator is allowed to construct a 'simulation' of the oracle." | in the ROM the simulator *authors* part of the view |
| **W11** | Gerhart, *Simulating Bulletproofs Under Adaptive Corruptions* (blog, 2026) | "The simulator has access to a trapdoor, a piece of secret information that lets it produce proofs without the witness. At the same time, no real prover has access to the trapdoor ... the reduction can first use the NIZK's simulator to generate proofs without knowing a valid witness, and then embed a challenge element in the NIZK's statement." | the trapdoor picture, and the two-step embed |
| **W12** | *A Survey on Security Reductions in Post-Quantum Cryptography*, CWI, 2026 | reduction B^A satisfies "(a) The view of A in the simulated experiment is indistinguishable from its view in a real execution of Π. (b) The algorithm B^A runs in probabilistic polynomial time ... (c) ... Adv_X(B^A) ≥ f(Adv^sec_Π(A))" | the formal shape of D1 plus the advantage transfer |

**Dropped.** Sources on indistinguishability obfuscation, extractability, and meta-reductions were on the hunting-grounds list but not opened within the five-search cap; they are not cited. The random-oracle sources W9-W11 were opened; the standard-model side rests on W9's own contrast sentence and on W1-W8, which are standard-model.

---

## TRIANGULATE

### Figures' verdict

| claim | figures | verdict |
|---|---|---|
| **D1** | `Fig 14 :58`; `Fig 4 :27-32` | **triangulated** (two low-overlap figures: instruments and scale) for "indistinguishable is a projection with a measured gap"; the normative "do not eliminate the gap" is **not** carried into crypto |
| **D2** | `Fig 9 :51`; `Fig 10 :42-43, :84`; `Fig 13 :129-130` | **triangulated** for "the checker is denied the witness and cannot produce it"; **single-source** for "R knows the instance" - no figure speaks of a reduction |
| **D3** | `Fig 2 :6-7, :40`; `Fig 9 :60`; `Fig 6 :21-23` | **strained**: the corpus treats a hidden shared source as a hazard, and independence as what makes agreement mean anything; "asymmetry is the source of power" is not a figure claim |
| **D4** | `Fig 10 :84`; `Fig 13 :130`; `Fig 10 :65-66` | **half-triangulated**: non-access is supported; "the private stream is the reduction's knowledge" is not, and the role inversion (prover/verifier vs adversary/reduction) is unaddressed |
| **D5** | `Fig 12 :73-74` (ordered bond); `Fig 9 :19-20`; `Fig 6 :23` | **triangulated** for "the order matters and the witness is imported"; the definitional order is **PROVED** in W2, not a figure claim |

### World corroboration

| claim | W1-W4 (defs) | W5-W8 (reduction) | W9-W12 (ROM / formal) | overall |
|---|---|---|---|---|
| **D1** | silent | W5 (hybrid chain) corroborates | W8, W12 state it as a requirement | **PROVED as obligation** |
| **D2** | W2 (R's input) | W7 corroborates the planting; W6 *separates* (entropy, not knowledge); W8 separates (three tasks) | W9 corroborates a model-dependent surplus | **PROVED, but split** |
| **D3** | silent | W6 separates: the gap is entropy, not knowledge | W9 separates: the gap is a ROM artifact | **ANALOGY / half** |
| **D4** | silent | W8 separates: the simulator's knowledge is instrumental | W11 corroborates the trapdoor picture | **ANALOGY / OPEN** |
| **D5** | W1-W4 corroborate; W4 quantifies it | W5-W7 corroborate the embedding use | silent | **PROVED** |

### Recurse: classification of D1-D5

| slot | class | why |
|---|---|---|
| **D1** | **TETHER term + PROVED** | `Fig 14 :58` and `Fig 4 :27-32` give the structure; W8/W12 make it a proof obligation |
| **D2** | **PROVED, split** | R knows the image and planting (W7), cannot know the preimage (`Fig 10 :43`); "knows the embedded instance" is true only of the instance |
| **D3** | **ANALOGY** | the "not stupidity" half is right (D1 is distributional); "asymmetry is the source" is not established, and W6/W9 give two different sources |
| **D4** | **ANALOGY / OPEN** | the non-access structure transfers (`Fig 10 :84`), but the "stream" does not, and the holder is inverted |
| **D5** | **PROVED** | W1-W4, W2's game, W4's flexibility parameter |

---

## VERDICT

### What "private" means in a proof, precisely

Unbundled, a proof's "private" is **three different things**, and only one of them is knowledge:

1. **Non-determination (D1).** The adversary's view is a random variable `V(y,r)` whose distribution is (computationally) independent of the embedded instance `y`. "The adversary cannot tell" is exactly: for every efficient distinguisher the advantage is negligible (W12 (a); W8 task 1). This is a statement about a *distribution*, not about a mind.
2. **Auxiliary holding (D2).** The reduction holds `y`, the planting map, and its own coins. It does **not** hold the preimage/witness: `Fig 10 :43` "Soundness requires the checker to be unable to produce what it is checking." W7's planting shows the same split - `y` and the conditioning event are R's; `x'1` is not. In the ROM, R additionally holds the oracle's programming interface, which A lacks (W9), and in the standard model it does not (W9's contrast).
3. **Recognition without production (D2/D3).** R can *test* A's output against `y`; A can *produce* an output but cannot test it against `y`. The two abilities are complementary, and the proof is their composition across an indistinguishable interface. This is `Fig 9 :60` "Use filters for the budget and witnesses for the verdict" and `Fig 10 :42-43` read together.

So the precise structure is: **a hidden variable `y` known to one algorithm and not determined by the other's view, plus a predicate that only the first can evaluate, plus a producer that only the second can be.** The "private stream" is the conditional information `I(y ; V(y,r))` held to be negligible, together with the auxiliary input `y` itself. It is not a stream of experience; it is a pair (hidden variable, asymmetry of access).

D3's "not the adversary's stupidity" is **right**, and it is the strongest part of the supplied framing: A is a PPT algorithm, and its failure is a computational-indistinguishability fact, not a lack of intelligence. But "the asymmetry is the source of the proof's power" is **too coarse and partly wrong**. The power is in the *joint* structure, and the sources are plural and must be kept separate:
- transfer of success needs D1 (indistinguishability);
- extraction needs recognition (R can test);
- the simulation's existence needs the planting (R knows where `y` is);
- and the whole thing needs A's production, which R lacks.

W6 adds a fourth source the "knowledge" picture misses entirely: in the inaccessible-entropy construction "it is hard to sample x' with almost full entropy among all the possible such values of x'." That is an *entropy* gap, not a knowledge gap. W5's chain of `f1, f2, f3, f4` is a chain of such gaps. A proof's privacy is thus better described as **a gap in accessible entropy plus a gap in recognition**, than as "R knows, A does not."

### Is the proof's privacy the agent's privacy?

**Different notion, sharing one structural feature.** Stated plainly:

- The **agent's private stream** (`Symbols :20-26`) is a *state of a frame*: its own history, mixed with an inherited prior by `w`, from which its belief is formed. It is first-person, indexed to the agent, and it is what makes two identically-architected frames diverge. It is the thing the *verifier* is denied (`Fig 9 :51`), and the agent is the one who *holds* it.
- The **proof's private object** is a *relation between two algorithms' inputs* inside an argument: the embedded instance is fixed but not determined by the adversary's view. It is third-person, indexed to a quantifier order, and it is not an experience - the adversary has none. And the holder is **inverted**: in the ZK/proof picture the verifier is denied the witness (`Fig 10 :84`); in the reduction it is the *adversary* who is denied the instance, while the reduction holds it.

The shared feature is real and is the one the corpus names: **non-access** - the checker must be unable to reconstruct what it checks (`Fig 10 :42-43`), and the witness is what the verifier may not see (`Fig 10 :84`, `Fig 9 :51`). Both are corrected against a ground that does not update (`Fig 10 :22` "the ground does not update"; `Symbols :102-106`). But sharing "non-access" is not sharing "privacy of a stream." One is a property of an agent's condition; the other is a role inside a proof, and it disappears when the proof is written out: the proof is public, and the "private" instance is private only *to the adversary within the argument*, not to the reader.

There is one further honest limit. The agent's private stream, in the corpus's own account, is *learnable in prediction but not identifiable* (`Fig 2 :40-44`, and the prior room's U2/U4). The proof's private object is not learned at all; it is *chosen* by the reduction. So the two notions differ even in their epistemology: one is inferred from outcomes, the other is constructed and hidden.

### D5, and what the UOWHF setting does to "private"

D5 is the cleanest **PROVED** item. The game is public: A commits `x` (W2 (a)), the key `z` is sampled (W2 (b)), A returns `x'` (W2 (c)), and the win is `x ≠ x' ∧ f_z(x)=f_z(x')` (W2 (d)). The key and function are given to A (W1, W3, W4). Nothing about the primitive is private except the *future output* - which is private because it does not exist yet.

In the proof, the private object changes role exactly because of that order. A's commitment `x` is public, and it is precisely what allows R to place `y` (W7's conditioning event). `Fig 9 :19-20` names the consequence: the witness "is always imported," and "it is not in here" cannot be proved from inside. `Fig 6 :23` names why the import works: "The bound moves only on contact with a frame whose closure differs." R and A have different closures - R can test, A can produce - and the proof is the contact.

So the refined statement of the prior room's finding is: **in UOWHF, the private object in the proof is not the collision and not the key; it is the reduction's planting/lineage, and the collision is the public event the adversary produces and the reduction reads.** Privacy in this proof is *purchased by publication*: the adversary's own commitment is the resource that makes the embedding possible.

**Cost if wrong:** low to the corpus (a reading, not a record edit); higher to any claim that reuses "the private stream of a proof" as if it were the agent's private stream - D4 is exactly that claim, and it is the one most likely to be reused as established. **Undoable:** yes - the file is read-only output and nothing was committed. **Reversed by:** a proof in which the adversary holds an auxiliary secret the reduction lacks (that would invert the holder and make D4's slot the agent's), or a corpus line identifying the agent's private stream with a hidden variable of a game rather than a state of a frame (none was found).

---

## SOURCES

- Naor, M., Yung, M. *Universal One-Way Hash Functions and their Cryptographic Applications.* STOC 1989. Abstract: https://www.wisdom.weizmann.ac.il/~naor/PAPERS/uowhf_abs.html ; full text https://www.wisdom.weizmann.ac.il/~naor/PAPERS/uowhf.pdf
- Mao, X., Mazor, N., Zhang, J. *Non-Adaptive Universal One-Way Hash Functions from Arbitrary One-Way Functions.* ECCC TR22-049, 2022; eprint 2022/431 (Def. 3.3, Algorithm 3). https://eccc.weizmann.ac.il/report/2022/049/download/
- Rogaway, P., Shoup, V. *Using Hash Functions as a Hedge against Chosen Ciphertext Attack* (TCR formalization). https://cseweb.ucsd.edu/~mihir/papers/tcr-hash.pdf
- Mironov, I. *Hash Functions: From Merkle-Damgård to Shoup.* EUROCRYPT 2001. https://www.iacr.org/archive/eurocrypt2001/20450165.pdf
- Rompel, J. *One-Way Functions are Necessary and Sufficient for Secure Signatures.* STOC 1990. https://www.cs.princeton.edu/courses/archive/spr08/cos598D/Rompel.pdf ; full proof: Katz, J., Koo, C.-Y., eprint 2005/328. https://eprint.iacr.org/2005/328
- Haitner, I., Holenstein, T., Reingold, O., Vadhan, S., Wee, H. *Inaccessible Entropy II: IE Functions and Universal One-Way Hashing.* Theory of Computing 16(8), 2020 (Eurocrypt 2010 preliminary version). https://theoryofcomputing.org/articles/v016a008
- Barhum, K., Maurer, U. *Simple Constructions from (Almost) Regular One-Way Functions.* Journal of Cryptology, 2024. https://link.springer.com/article/10.1007/s00145-024-09507-4
- Lindell, Y. *How To Simulate It - A Tutorial on the Simulation Proof Technique.* ECCC 2017/112. https://eccc.weizmann.ac.il/report/2017/112/download/
- Bhattacharyya, R., Mukherjee, P. *Non-Adaptive Programmability of Random Oracle.* 2015. https://pratyay.net/wp-content/uploads/2017/03/tcs.pdf
- Bellare, M., Rogaway, P. *Random Oracles are Practical: A Paradigm for Designing Efficient Protocols.* CCS 1993. https://cseweb.ucsd.edu/~mihir/papers/ro.pdf
- Gerhart, P. *Simulating Bulletproofs Under Adaptive Corruptions.* Blog, 18 September 2026. https://www.paul-gerhart.de/blog/adaptive-bulletproofs
- *A Survey on Security Reductions in Post-Quantum Cryptography.* CWI, 2026 (reduction definition). https://ir.cwi.nl/pub/36856/36856.pdf
- Tether figures: `C:\Users\Admin\Desktop\decode\watson\FIGURES_TEXT.md` (Fig 1, 2, 4, 6, 9, 10, 12, 13, 14; Symbols table).
- Prior room: `C:\Users\Admin\Desktop\decode\PvNP-Lean\papers\loop_private_stream_w.md`.
