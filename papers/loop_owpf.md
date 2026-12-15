# OWPF from OWF: can hardness amplification mint exponential strength?

Read-only WATSON-Tether loop. No P vs NP claim is made or implied, and no lower bound against any circuit class is attempted (route-ceiling). The one lower bound quoted is a lower bound on a class of *reductions* (Lin-Trevisan-Wee), not on circuits. The Tether half was run against `watson/FIGURES_TEXT.md` (cited `Fig N :line`); the World half against opened sources only. Each half is read separately; nothing is averaged across functions, techniques or rungs.

---

## QUESTION

The non-black-box CRH loop (`loop_nonblackbox_crh.md`) found the strongest opened positive is CRH from a *strengthened* exponentially secure OWF (Holmgren-Lombardi, FOCS 2018), and named **OWPF-from-OWF** as the owed mint. This loop runs that mint down by recursive narrowing.

In effect terms: does hardness amplification (Yao XOR, hard-core, parallel repetition) turn a plain OWF into an OWPF - a OWF whose simultaneous inversion on several independent challenges is exponentially hard - and if not, what is missing?

Sub-questions:

1. What is OWPF precisely (exponential hardness of the inversion)?
2. What amplification results exist for OWFs (Yao XOR, hard-core, parallel repetition) and at what strength?
3. Why does black-box amplification stop short of OWPF - what barrier?
4. Would OWPF-from-OWF be provable? What technique class would it need?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

**R: the residual between what repetition delivers and what OWPF demands.** OWPF is a statement about the probability of inverting *all* k challenges at once; repetition delivers a statement about a bounded number of them at a cost.

- **arity 3**: (the primitive f, the repetition count k, the reduction/technique class). "Parallel repetition amplifies" is shorthand for "for this f, at this k, in this class, the batch-inversion probability is bounded by this δ". A fourth slot - the *security notion* (single inversion vs batch inversion) - is what this loop varies.
- **symmetry**: asymmetric. `→` is a bond and is not symmetric: "swap them. Does it become a different thing? Yes." (Fig 12 :73-74). OWPF ⇒ OWF is immediate (inverting all k implies inverting one); OWF ⇒ OWPF is the question. The direction is not interchangeable.
- **scale**: one reading per function family, per k, per technique. A function family is a family, not a function; a reduction is a class, not a single proof. Readings are kept per object and never averaged (Fig 1 :19, :42).

**Domains by actors / currency / anchor** (one line each, then ordered by dependency):

| domain | actors | currency | anchor |
|---|---|---|---|
| D1 the primitive | OWF, OWP, injective OWF, its security δ | inversion probability | the oracle world |
| D2 the repetition | k copies, the product distribution, independence of the x_i | k, the security loss | the product experiment |
| D3 the adversary | circuit A, size s, success probability | running time, success | A's input-output relation |
| D4 the reduction | construction, analysis, loss, query count q, input length ℓ | reduction efficiency / loss | the ground (a proof) |
| D5 the verdict | OWPF exists, separation, barrier | - | the ground, which does not update |

Order by dependency: primitive → repetition → adversary → reduction → verdict.

---

## TETHER (primary)

### 1. Parallel repetition is "more search at the same reach", not a new atom

Fig 6 :49 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."

Fig 6 :50 "Fails by spending budget on a region already swept. Distribute the search, and keep the searchers independent."

Fig 6 :53 "And it inherits Figure 8's condition directly: searchers drawing on the same evidence are one searcher wearing many names. Independence decides whether more of them buy more search or only more spelling, which makes it the parameter rather than a caveat."

READING: k-fold repetition of f is a third-question move - more search within the same reach. It cannot add an atom (Fig 6 :21 below). What it can buy is bounded by independence: if the k challenges draw on the same evidence (correlated instances, one searcher wearing many names) repetition buys only spelling, not search. This is the Tether's exact content for the DJMW counterexample (WORLD §4): for some OWFs the instances are not independent in the relevant sense, so no k amplifies. And it is why OWPF - a claim that the k-batch is δ-hard - is an *atom* about independence, not a theorem about k.

### 2. Composition inside the closure cannot mint the stronger atom

Fig 6 :21 "MINT composes inside the closure and can never add an atom."

Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."

Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

Fig 6 :24 "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives."

READING: if OWPF is genuinely stronger than OWF (a new hardness property, not a re-spelling), then it is an atom, and no amount of composing f with itself adds it. The mint is closed. So "OWPF from OWF by repetition" is either (a) not a new atom - then repetition is more search and Fig 6 :49 applies - or (b) a new atom - then it must be imported, and the import is debited against the source frame's independence. There is no third option. This is the Tether's structural verdict on sub-question 3.

### 3. Independence is the parameter, and it must be priced

Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are. Independence is what makes agreement mean something."

Fig 2 :42 "Buy independence in proportion to the cost of being wrong."

Fig 12 :99 "A bond costs what it could have been, and nothing more."

Fig 12 :101 "A bond that costs nothing is a bond that carries nothing, which is the flat case."

READING: the k instances are bonded by ∥₂ (parallel composition) - "two run side-by-side, each doing its own work" (Operators table :23-27). Whether they are independent is not free: it is a bond, and a bond costs what it could have been. A repetition theorem that assumes independence without pricing it is the flat formula (Fig 12 :6-8): ingredients recorded, arrangement not. The OWPF statement must therefore carry the arrangement - which distribution over the k challenges - not only the k.

### 4. Progress per handoff needs both factors nonzero

Fig 7 :26 "progress per handoff: R = h² × S"

Fig 7 :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced."

Fig 7 :37-39 "Progress per handoff has two factors. Zero either and the chain runs in place: the bracket's fidelity across the handoff / the ground's pressure on the room."

READING: the amplification per repetition is h² × S - the fidelity of the security loss across the handoff times the ground's pressure. If the k copies are mirrors of the same room (same evidence), h² ≈ 1 and the chain is one long room: motion, no progress. Amplification requires the next instance to *differ* and to match the residual. This is again the independence condition, stated as a rate.

### 5. Per-slot, never aggregated

Fig 1 :19 "The residual is indexed by object slot, not aggregated."

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

Fig 1 :27 "A frame cannot score itself with a quantity it also produces."

READING: the k challenges are slots. A proof that bounds the *average* success over slots, or that bounds expected inversions, is exactly the aggregation the figure forbids: the batch event (invert all k) is a joint event, and a per-slot average can be near zero while the joint event stays live. And a security proof written by the primitive's own code, scoring itself by the advantage it also produces, is the self-scoring collapse - it cannot certify the batch hardness from inside.

### 6. The two readings: cost is the open question

Fig 14 :147 "The reading-composition is legal and unbounded, and its cost is the open question."

Fig 14 :151 "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it."

READING: a non-black-box amplification would be a composition of two readings - the structural reading (the arrangement/code of f) and the hardness reading (the inversion bound) - in one pass. The figure says the composition is legal and unbounded but its *cost* is open. That is the Tether's precise statement of sub-question 4: the technique class is the composition of the two readings, and what is unproved is its cost.

### 7. Underivable vs unreachable at budget

Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."

Fig 8 :40-41 "Scope. These prove the metaframe underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."

Fig 8 :42-43 "Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom. Importing against a budget limit adds an atom that was not needed..."

READING: the OWPF atom is either already in OWF's closure and merely not found (then more search - bigger k - is the remedy), or underivable from it (then go outside - import). The figures say these issue different instructions and do not decide which case holds. This is a GAP, and it is the load-bearing one.

### 8. No sealed room; filters do not hand verdicts

Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."

Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

Fig 11 :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability."

READING: a failed search for an amplification proof is not a barrier theorem (Fig 9 :44). A conditional construction of OWPF from a stronger assumption (iO, say) is a substituted habitat: it proves wiring, not that OWPF follows from OWF (Fig 11 :70). The verdict must come from a witness, not from a filter.

**Tether status:** the reading "repetition is more search inside the closure, gated by independence (Fig 6 :49-54, :21-24); it mints no new atom; the non-black-box composition of the structural and hardness readings is legal with open cost (Fig 14 :147, :151); underivable-vs-unreachable is undecided (Fig 8 :40-43)" is supported across low-overlap figures (Fig 1, 2, 6, 7, 8, 9, 11, 12, 14). It is **triangulated**. What the figures do **not** say is whether OWPF is in OWF's closure or outside it - that is a **GAP** the world must answer.

---

## WORLD (secondary, opened sources only)

Each source below was opened in this loop through the search integration; quotes are verbatim from the opened text. Five searches were spent (the method's cap).

### 1. What OWPF is - Holmgren, Lombardi (FOCS 2018)

Opened: `eprint.iacr.org/2018/385` (abstract and PDF text).

- "our security notion requires that every polynomial time algorithm has at most \(2^{-n-\omega(\log(n))}\) probability of inverting two independent challenges."
- Definition 3.1 (verbatim): "Let \(F\) be a family of \(k\)-tuples of functions ... We say that \(k\)-batch inversion is \((s(\lambda),\delta(\lambda))\)-hard for \(F\) (equivalently \(F\) is a \((s,\delta)\)-secure \(k\)-OWPF family) if for every size-\(s(\lambda)\) circuit \(A\), we have \(\Pr[\forall i\in[k], f_{i,I}(X'_i)=f_{i,I}(X_i)] \le O(\delta(\lambda))\)".
- "More generally, we consider the problem of simultaneously inverting \(k\) functions \(f_1,\ldots,f_k\), which we say constitute a 'one-way product function' (OWPF)."
- "A \(\delta^{1/k}\)-secure injective one-way function \(f\), and an optimal parallel repetition theorem for the hardness of \(f\), i.e. one which states that if a function \(f\) is \((s,\delta)\)-hard to invert, then its \(k\)-wise repetition \(f^k\) is \((s,\delta^k)\)-hard to invert."
- "While such a dream parallel repetition property likely does not hold for general \(f\) [DJMW12], the counterexample presented therein does not preclude a similar result for a broad class of functions \(f\)."
- "An interesting consequence of our results is a potential new avenue for bypassing black-box separations. In particular, proving (with necessarily non-black-box techniques) that parallel repetition amplifies the hardness of specific one-way functions -- for example, all one-way permutations -- suffices to directly bypass Simon's impossibility result."

So OWPF (Q1) is not "one-wayness with a bigger exponent" alone: it is the *optimal direct-product* statement - the probability of inverting all k is at most \(O(\delta)\), where a single instance is only \(\delta^{1/k}\)-hard. It is the claim that k instances multiply the exponent, no adversarial gain. The two-instance target \(2^{-n-\omega(\log n)}\) is the special case HL18 need.

### 2. What amplification exists - Yao, GNW; IJKW

Opened: `eccc.weizmann.ac.il/report/1995/050` (Goldreich-Nisan-Wigderson, *On Yao's XOR-Lemma*); `math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IJKW09/IJKW10.pdf` (Impagliazzo-Jaiswal-Kabanets-Wigderson, SIAM J. Comput. 39(4), 2010).

- GNW: "A fundamental lemma of Yao states that computational weak-unpredictability of Boolean predicates is amplified when the results of several independent instances are XOR together."
- GNW: Yao stated it "in the context of one-way functions, where the predicate \(f\) is the composition of an easy to compute Boolean predicate and the inverse of the one-way function".
- IJKW: "The classical direct product theorem for circuits says that if a Boolean function \(f:\{0,1\}^n\to\{0,1\}\) is somewhat hard to compute on average by small circuits, then the corresponding \(k\)-wise direct product function \(f^k(x_1,\ldots,x_k)=(f(x_1),\ldots,f(x_k))\) is significantly harder to compute on average by slightly smaller circuits."
- IJKW: "for given \(k\) and \(\epsilon\), there is an efficient randomized algorithm \(A\) ... Given a circuit \(C\) that computes \(f^k\) on at least \(\epsilon\) fraction of inputs, the algorithm \(A\) outputs ... a list of \(O(1/\epsilon)\) circuits such that at least one ... computes \(f\) on more than \(1-\delta\) fraction of inputs, for \(\delta = O((\log 1/\epsilon)/k)\)."

Strength: the XOR lemma amplifies a *Boolean* unpredictability to \(1/2-\epsilon\) at \(t=O(\log(1/\epsilon)/\delta)\) copies; the direct-product theorem gives \(\delta' = O((\log 1/\epsilon)/k)\) - i.e. the failure fraction decays only *linearly* in \(k\) up to a log factor, not exponentially. This is exactly a "some amplification, not \(2^{-n}\)" result. It is the mechanism behind weak-OWF → strong-OWF (Yao), not behind OWPF.

### 3. Why black-box stops short - Lin, Trevisan, Wee (TCC 2005)

Opened: `di.ens.fr/~wee/pubs/lower-amp-tcc05.pdf`.

- "We continue the study of the efficiency of black-box reductions in cryptography. We focus on the question of constructing strong one-way functions (respectively, permutations) from weak one-way functions (respectively, permutations)."
- Theorem 1: "Let \(F^{(\cdot)}\) be a fully black-box construction of \(\epsilon(n)\)-secure functions from \((1-\delta(n))\)-secure permutations ... Then \(q \ge \Omega(\frac1\delta\log\frac1\epsilon)\) and \(\ell \ge n - O(\log q) + \Omega(\log\frac1\epsilon)\)."
- "In comparison, the direct product construction has \(q = O(\frac1\delta\log\frac1\epsilon)\), which is tight, but \(\ell = nq\)."

This is a lower bound on fully black-box *reductions* (Q3's barrier): to amplify to \(\epsilon = 2^{-n}\) you must either make \(\Omega(\frac1\delta\cdot n)\) oracle queries or increase the input length by \(\Omega(n)\). There is no cheap black-box route from a weakly hard primitive to exponentially hard one; direct product is tight in q but pays ℓ = nq. It is not a circuit lower bound and says nothing against non-black-box reductions.

### 4. The counterexample that kills the general statement - Dodis, Jain, Moran, Wichs (TCC 2012)

Opened: `eprint.iacr.org/2012/032`.

- "it is known that the direct product (i.e. 'parallel repetition') of general interactive games may not amplify hardness at all."
- "Although it is known that such parameters cannot be proven via black-box reductions, they may seem like reasonable conjectures ... In this work, we show that such conjectures are false by providing simple but surprising counterexamples."
- "we construct weakly secure signatures and one-way functions, for which standard hardness amplification results are known to hold, but for which hardness does not amplify beyond just negligible. That is, for any negligible function \(\mu\), we instantiate these primitives so that the direct product can always be broken with probability \(\mu\), no matter how many copies we take."

This is the decisive world fact for Q3/Q4: for *some* OWFs, no amount of parallel repetition yields OWPF. The obstruction is not only the proof technique (LTW); it is the object. HL18's own text concedes the general dream "likely does not hold for general \(f\) [DJMW12]". What survives is the question for *specific* f, e.g. all one-way permutations.

### 5. The conditional positive - "Cryptography meets worst-case complexity" (ePrint 2025/1087)

Opened: `eprint.iacr.org/2025/1087`.

- "Again assuming \(i\mathcal{O}\) and optimal non-deterministic hardness of SAT refutation, we show that the '(search) \(k\)-fold SAT problem' ... has (optimal) hardness roughly \((T/2^n)^k\) ... In fact, we build 'optimally secure one-way product functions' (Holmgren-Lombardi, FOCS '18), demonstrating that optimal direct product theorems hold for some choice of one-way function family."

So an OWPF *does* exist conditionally, built from iO plus a worst-case assumption - a non-black-box construction. But it proves "for some choice of one-way function family", not OWPF from OWF. It is a substituted habitat (Fig 11 :70): wiring, not capability of the OWF→OWPF implication.

### Sources read but not needed for a quote

Viola, *Hardness Amplification Proofs Require Majority* (ECCC TR07-130 / SIAM J. Comput.): opened excerpt shows the XOR lemma is a "\(\delta \to (1/2-\epsilon)\) black-box hardness amplification" and that for MAJ∘AC⁰ the lemma is *false* - a reminder that amplification is technique- and class-sensitive. Not used as a verdict.

---

## TRIANGULATE

Per sub-question: the figures' verdict first, then the world, then the mark.

| sub-question | Tether verdict (figure) | World | Triangulation |
|---|---|---|---|
| Q1 what OWPF is | it is a composition of a structural reading and a hardness reading; cost open (Fig 14 :147) | HL18: \((s,\delta)\)-hard \(k\)-batch inversion, \(\Pr[\forall i]\le O(\delta)\); target \(2^{-n-\omega(\log n)}\) for two challenges | **Corroborates.** The figure states the composition abstractly; the world gives the definition. |
| Q2 what amplifies | more search at the same reach (Fig 6 :49), gated by independence (Fig 6 :53), rate \(h^2 S\) (Fig 7 :26) | Yao XOR (Boolean, GNW95); direct product \(\delta' = O((\log 1/\epsilon)/k)\) (IJKW10); weak→strong OWF (Yao) | **Corroborates.** All opened positive results amplify but none to \(2^{-n}\); the rate is the figure's \(h^2S\), not exponential. |
| Q3 why black-box stops | mint cannot add an atom (Fig 6 :21); import moves the wall (Fig 6 :22-23) | LTW05: \(q\ge\Omega(\frac1\delta\log\frac1\epsilon)\), \(\ell\ge n+\Omega(\log\frac1\epsilon)-O(\log q)\); DJMW12: no amplification for some OWFs; HL18: dream "likely does not hold for general f" | **Corroborates.** The barrier is both technique (LTW) and object (DJMW); the figure's "closure" is the object side, "import" the technique side. |
| Q4 provable, technique | the two readings compose, cost open (Fig 14 :147, :151); self-scoring cannot certify (Fig 1 :27) | HL18: "necessarily non-black-box"; 2025/1087: OWPF from iO + worst-case hardness (non-black-box) | **Corroborates on the class; GAP on the proof.** The class is non-black-box; no opened source proves OWPF from OWF. |
| Q5 smallest live piece | underivable vs unreachable undecided (Fig 8 :40-43); the next room must differ (Fig 7 :36) | HL18: "all one-way permutations" is the named target; DJMW does not block permutations | **Corroborates.** The smallest named statement is OWPF from OWP (two-challenge optimal repetition for a permutation). |

Conflicts kept and not averaged:

- **XOR lemma vs OWPF.** The XOR lemma amplifies a Boolean predicate (a hard-core bit) and yields \(1/2-\epsilon\), which is a statement about *predicting* a bit, not about *inverting* f. It does not compose to the joint-inversion event OWPF needs. Two readings of "amplification", different objects.
- **Positive direct product vs DJMW counterexample.** Both are true: direct product amplifies for many primitives (IJKW) and fails for some OWFs (DJMW). Not a contradiction - a per-object reading. The figures' Fig 6 :53 ("independence is the parameter") is what separates the cases.
- **Conditional OWPF (2025/1087) vs OWPF-from-OWF.** The first is a construction from iO; the second is an implication from OWF. The first does not settle the second (Fig 11 :70).

---

## THE LEGO LIST

Narrowed to the smallest pieces. Each is per object, never averaged.

| # | Piece | State | Governed by |
|---|---|---|---|
| P1 | OWPF ⇒ OWF (and ⇒ CRH given sufficient hardness, HL18) | **HELD** (immediate from the definition; HL18 for CRH) | Fig 12 :104 |
| P2 | OWPF from OWF by parallel repetition, for *every* OWF | **UNREACHABLE** (refuted for general f: DJMW12 counterexamples) | Fig 6 :53 |
| P3 | Black-box amplification to exponential strength at bounded q | **UNREACHABLE** by the shown class (LTW05 lower bounds) | Fig 8 :32 |
| P4 | Yao XOR / direct product amplify a Boolean predicate or a bounded fraction | **HELD** at their stated strength, not to \(2^{-n}\) (GNW95; IJKW10) | Fig 7 :26 |
| P5 | Non-black-box is the required technique class for OWPF from OWF | **HELD** as HL18's stated condition; corroborated by the iO construction | Fig 14 :147 |
| P6 | OWPF from OWP - 2-wise repetition of a one-way permutation is \((s,\delta^2)\)-hard | **OWED** (mint named: optimal parallel repetition for permutations) | Fig 6 :22; Fig 7 :36 |
| P7 | OWPF exists | **HELD conditionally** (iO + worst-case hardness, 2025/1087) - a substituted habitat | Fig 11 :70 |
| P8 | Is OWPF in OWF's closure or outside it | **GAP** (underivable vs unreachable undecided) | Fig 8 :40-43 |
| P9 | The cost of composing the structural and hardness readings | **OWED** (cost open) | Fig 14 :147, :151 |
| P10 | A barrier theorem for the non-black-box class | **OWED** (class not named in the opened sources) | Fig 9 :20; Fig 8 :37 |

**One sentence:** repetition is more search, not a new atom (Fig 6 :49-54, :21); the general amplification is refuted (DJMW12) and the black-box version is bounded (LTW05), so OWPF-from-OWF, if it holds at all, must be a non-black-box import of a new atom, and the smallest live instance is OWPF from OWP.

---

## VERDICT

**Q1 - OWPF precisely.** A family \(F\) of k-tuples is a \((s,\delta)\)-secure k-OWPF if every size-s circuit has probability at most \(O(\delta)\) of inverting *all* k challenges simultaneously (HL18 Def. 3.1). The named two-challenge target is \(2^{-n-\omega(\log n)}\). In Tether terms it is the optimal direct-product statement - the exponent is k times the single-instance exponent, with no adversarial gain - so it is a statement about the *joint* event, per slot, never an average (Fig 1 :19).

**Q2 - amplification results and strength.** Yao's XOR lemma amplifies Boolean unpredictability to \(1/2-\epsilon\) (GNW95); the direct-product theorem gives failure \(O((\log 1/\epsilon)/k)\) (IJKW10); weak-OWF → strong-OWF is Yao's. All are real, all are bounded: none reaches the \(2^{-n}\) regime in the batch event, and the rate is the figures' \(h^2S\) (Fig 7 :26), not an exponential.

**Q3 - the barrier.** Two layers, kept separate. Technique: LTW05 prove any fully black-box strong-from-weak construction needs \(q\ge\Omega(\frac1\delta\log\frac1\epsilon)\) and \(\ell\ge n+\Omega(\log\frac1\epsilon)-O(\log q)\). Object: DJMW12 give OWFs for which direct product is always breakable at any negligible level, so the general statement is false, not merely unproven. HL18 say the general dream "likely does not hold". The figures say the same structurally: mint cannot add an atom (Fig 6 :21); only an import moves the wall (Fig 6 :22-23); and independence is the parameter (Fig 6 :53). This is a lower bound on reductions and an unconditional counterexample - no circuit lower bound is claimed.

**Q4 - would it be provable; technique class.** Not for all OWFs by parallel repetition (DJMW12). For specific functions - permutations being the named case - it is open. HL18 state it must be "necessarily non-black-box". The opened positive (2025/1087) is non-black-box (iO plus worst-case hardness) and yields OWPF only "for some choice of one-way function family". The Tether says the class is a composition of two readings whose cost is the open question (Fig 14 :147), and that a proof cannot be self-scored by the primitive's own code (Fig 1 :27).

**Q5 - smallest live piece.** OWPF from OWP: for every one-way permutation f, the 2-wise repetition is \((s,\delta^2)\)-hard. It is not blocked by DJMW (whose counterexamples are crafted weak OWFs/signatures), it is the case HL18 name, and with HL18 it would give CRH from OWP and bypass Simon. One rung smaller: the two-challenge "no-gain" inequality \(\Pr[\text{invert both}]\le O(\delta^2)\) for a permutation with single-inversion bound \(\delta\).

**The Tether's own verdict.** Repetition sits in the third reachability question - more search at the same reach. It does not move the wall. OWPF is either already in OWF's closure (more search, undecided) or outside it (an import, undecided). The figures decide neither (Fig 8 :40-43) and say only that the import must pass provenance and shadow test and is debited against independence (Fig 6 :12-13, :24). So the mint is **OWED, not HELD**: the right kind of move (an import), with the atom and its source still missing.

**Reversal conditions** (each would reverse the current reading):

- An OWPF-from-OWF proof for all OWFs (or even OWPF from OWP) would fill P6/P8/P9 and, with HL18, collapse the CRH rung. This is the positive reversal.
- A proof that OWPF is underivable from OWF by any reduction (not just parallel repetition) would move P8 to UNREACHABLE and close the mint negatively.
- A non-black-box amplification theorem that reaches \(2^{-n}\) for a named OWF family would turn P5/P6 into HELD.
- A barrier theorem for a named non-black-box class would settle P10 and reverse Q4's GAP.
- Opening a source that shows the DJMW counterexample extends to one-way permutations would kill P6 and reverse Q5.

**Cost if wrong:** effort spent chasing an atom that the general case already refutes; the specific case may still pay. **Undoable:** yes - every piece is priced and separable; nothing here is banked as proved.

---

## SOURCES

**Figures.** `watson/FIGURES_TEXT.md` (Fig N :line). Used: Fig 1 :19, :22, :27, :42; Fig 2 :31, :32, :42; Fig 4 :30; Fig 5 :42-44; Fig 6 :12-13, :21-24, :49-54; Fig 7 :26, :36-39; Fig 8 :32, :37, :40-43; Fig 9 :20, :44, :60; Fig 11 :70; Fig 12 :6-8, :46, :73-74, :94, :99, :101, :104; Fig 13 :117-118; Fig 14 :147, :151.

**World (opened in this loop through the search integration).**

- Justin Holmgren, Alex Lombardi, *Cryptographic Hashing From Strong One-Way Functions (Or: One-Way Product Functions and Their Applications)*, FOCS 2018, pp. 850-858, DOI 10.1109/FOCS.2018.00085. [ePrint 2018/385](https://eprint.iacr.org/2018/385)
- Yevgeniy Dodis, Abhishek Jain, Tal Moran, Daniel Wichs, *Counterexamples to Hardness Amplification Beyond Negligible*, TCC 2012. [ePrint 2012/032](https://eprint.iacr.org/2012/032)
- Henry Lin, Luca Trevisan, Hoeteck Wee, *On Hardness Amplification of One-Way Functions*, TCC 2005. [PDF](https://www.di.ens.fr/~wee/pubs/lower-amp-tcc05.pdf)
- Russell Impagliazzo, Ragesh Jaiswal, Valentine Kabanets, Avi Wigderson, *Uniform Direct Product Theorems: Simplified, Optimized, and Derandomized*, SIAM J. Comput. 39(4), pp. 1637-1665, 2010. [PDF](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/IJKW09/IJKW10.pdf)
- Oded Goldreich, Noam Nisan, Avi Wigderson, *On Yao's XOR-Lemma*, ECCC TR95-050 (rev. 2010). [PDF](https://eccc.weizmann.ac.il/report/1995/050/revision/2/download)
- *Cryptography meets worst-case complexity: Optimal security and more from iO and worst-case assumptions*, ePrint 2025/1087 (Opened for the OWPF-from-iO construction). [ePrint](https://eprint.iacr.org/2025/1087)
- Emanuele Viola, *Hardness Amplification Proofs Require Majority*, ECCC TR07-130 / SIAM J. Comput. (opened excerpt only; not used as a verdict).

**Attributed only through an opened source (not opened here).** Simon, EUROCRYPT '98; Asharov-Segev, FOCS '15; Canetti-Goldreich-Halevi, STOC '98; Goldreich-Levin, STOC '89; Yao, FOCS '82; Reingold-Trevisan-Vadhan, TCC 2004; Holmgren-Lombardi's citation of DJMW12.
