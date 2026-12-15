# OWPF from OWP: can parallel repetition amplify a ONE-WAY PERMUTATION to exponential hardness?

Read-only WATSON-Tether loop. No P vs NP claim is made or implied, and no lower bound against any circuit class is attempted (route-ceiling). The only lower bounds quoted are lower bounds on a class of *reductions* (Lin-Trevisan-Wee), not on circuits. The Tether half was run against `watson/FIGURES_TEXT.md` (cited `Fig N :line`); the World half against sources I actually opened and read. Each domain is read separately; nothing is averaged across domains, functions or rungs.

Seat header (compact):

```
DECIDES:     if the permutation's injectivity blocks the DJMW mechanism -> OWPF-from-OWP is OWED (open, non-black-box per HL18);
             if not -> OWPF-from-OWP is UNREACHABLE by the same counterexample as OWPF-from-OWF.
HOURS:       one loop; the World half costs 5 searches (capped).
PRIOR CASE:  loop_owpf.md - OWPF-from-OWF OWED, general amplification REFUTED (DJMW12), black-box BOUNDED (LTW05); smallest live piece named: OWPF from OWP.
ANALOGUE:    a lock (permutation) vs an unordered bag (function): a lock keeps every key distinct, so no two keys "collide" onto one door - the collision exploit has nowhere to attach.
LIMIT:       k grows without bound: the batch event is one term under the k! symmetry, so a proof must not charge per ordering; cost of a proof, not of the object.
```

---

## QUESTION

The OWPF loop (`papers/loop_owpf.md`) found OWPF-from-OWF **OWED, not HELD**: the general amplification is refuted (DJMW12), the black-box version is bounded (LTW05), and the smallest live piece it named is **OWPF from one-way permutations (OWP)** - which, with Holmgren-Lombardi (CRH from OWPF), would bypass Simon's separation.

In effect terms: **for a one-way permutation f, is the k-fold batch event - inverting all k independent challenges at once - optimally hard, i.e. at most a constant times δ^k where δ is the single-inversion hardness?** OWPF is exactly the optimal direct-product statement: no adversarial gain over solving the k instances independently.

Why permutations may differ from general functions: a permutation is injective (no collisions), information-preserving (no entropy loss), and invertible. The DJMW counterexamples, which break direct product for general functions, must exploit something - and if that something is a collision or an entropy drop, a permutation has none.

Sub-questions:

1. What is known about direct product / parallel repetition for one-way permutations specifically?
2. Do the DJMW counterexamples apply to permutations (do they exploit non-injectivity or structure a permutation lacks)?
3. What amplification strength is achievable for permutations by known techniques?
4. If OWPF-from-OWP is provable, would it need non-black-box techniques, or is a black-box proof conceivable?
5. What is the smallest live piece - the concrete statement?

---

## DOMAIN CENSUS

**R: the residual between what is *known* for permutations and what OWPF *demands*.** The known is a hardness bound on a permutation under amplification; the demand is the optimal *product* bound on the batch event.

- **arity 3**: (the permutation f, the repetition count k, the reduction/technique class). A fourth slot - the *security notion* (single inversion, ε-security, vs batch optimal-product) - is what this loop turns on, and I keep it explicit because the two notions are not the same object (see the conflict in TRIANGULATE).
- **symmetry**: asymmetric in the implication direction (`→` is not a symmetric bond: "swap them. Does it become a different thing? Yes." Fig 12 :73-74). OWPF ⇒ OWF is immediate; OWF ⇒ OWPF is the question. But the *batch event itself* is symmetric under the k! permutations of the k instances - a fact I use in the Tether half (Fig 12 :92-93).
- **scale**: one reading per (function family, k, technique). A family is a family, a reduction is a class. Readings are kept per object, never averaged (Fig 1 :19, :42).

**Domains by actors / currency / anchor** (one line each, then ordered by dependency):

| domain | actors | currency | anchor |
|---|---|---|---|
| D1 the primitive | a OWP f, its injectivity, its single-inversion hardness δ | inversion probability | the oracle world (a random permutation) |
| D2 the repetition | k copies, the product distribution, the k! symmetry of the batch event | k, the security loss | the product experiment |
| D3 the adversary | circuit A, size s, batch success ε | running time, success | A's input-output relation |
| D4 the reduction | construction, analysis, loss, query count q, input length ℓ | reduction efficiency / loss | the ground (a proof) |
| D5 the verdict | OWPF exists, separation, barrier | - | the ground, which does not update |

Order by dependency: primitive → repetition → adversary → reduction → verdict.

---

## TETHER (primary)

### 1. A permutation is the identity-like, information-conserving arrangement

Fig 12 :65-69 (identity `≡`) "two names, one referent" ... "substitute one for the other. Is anything lost? No."

Fig 12 :94 "The arrangement is the substance."

Fig 13 :14 "conserved, finite, directionless alone" (of energy)

Fig 14 :23 "read by the conserved count over the succession (Noether)"

READING: a permutation is a bijection on one set: the *multiset is conserved* and the *count is conserved* (Noether's conserved count). It is the arrangement `≡` - nothing lost on substitution. This is the Tether's account of "information-preserving": the permutation is exactly the case where the membrane's loss does **not** occur.

### 2. The membrane loses information - but a permutation is the reversible case

Fig 4 :27 "The transform between scales loses information, and that is the point."

Fig 4 :28-29 "Going up throws away detail... it means the trip is not reversible..."

Fig 10 :70 "If levels were copies there would be one lineage drifting and no branches. The tree of life is what a non-invertible transform looks like from outside."

READING: the figures put *loss of information* and *non-invertibility* on the same side. A permutation is the one primitive that sits on the other side: invertible (`f^{-1}` exists), no entropy loss. Whatever DJMW exploit, it lives where the transform is lossy; a permutation is the case the figure says is *reversible*. This is a structural reason the counterexample need not extend - not a proof that it doesn't.

### 3. Parallel repetition is "more search at the same reach", gated by independence

Fig 6 :49 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."

Fig 6 :50 "Fails by spending budget on a region already swept. Distribute the search, and keep the searchers independent."

Fig 6 :53 "And it inherits Figure 8's condition directly: searchers drawing on the same evidence are one searcher wearing many names. Independence decides whether more of them buy more search or only more spelling..."

READING: k-fold repetition of f is a third-question move - more search within the same reach; it adds no atom. What it can buy is bounded by independence. For a *permutation* the k challenges are independent *by construction* (uniform points, distinct preimages, no shared evidence), so the independence condition is met maximally - which is the Tether's exact content for "permutations may differ": the searchers are not one searcher wearing many names, because a permutation cannot map two inputs to one output.

### 4. The batch event is one term under the k! symmetry - do not charge per ordering

Fig 12 :92-93 "Symmetry is what decides whether an arrangement is a new thing. Under a symmetric bond, k operands have k! spellings and one term, so a code that charges for the sequence overcharges by log₂(k!) while the bond term undercharges. Both wrong, in opposite directions, and only one is usually noticed."

READING: inverting *all* k challenges is invariant under permuting which challenge is which - the symmetric group S_k is exactly a set of permutations, and the batch event is a symmetric arrangement with k! spellings and one term. A proof that treats the k inversions as an ordered sequence overcharges by log₂(k!); a proof that names only the ingredients (k copies) undercharges the arrangement. OWPF is the claim about the *arrangement* (the product distribution and the joint event), not the ingredients - which is why "k copies of a OWP" is not yet a statement.

### 5. Progress per handoff needs both factors nonzero

Fig 7 :26 "progress per handoff: R = h² × S"

Fig 7 :37-39 "Progress per handoff has two factors. Zero either and the chain runs in place: the bracket's fidelity across the handoff / the ground's pressure on the room."

READING: amplification per repetition is h²·S. If the k copies are mirrors of one room (same evidence) h² ≈ 0 for progress; if the ground's pressure is absent no chain travels. For a permutation the handoff fidelity is high (distinct instances) but the *ground's pressure* - a proof that the joint event is at δ^k - is exactly what is missing. So the chain travels (independence holds) but has not closed the gap (no ground yet).

### 6. Per-slot, never aggregated; a frame cannot score itself

Fig 1 :19 "The residual is indexed by object slot, not aggregated."

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

Fig 1 :27 "A frame cannot score itself with a quantity it also produces."

READING: the batch event is the joint event over slots. A proof bounding the *average* success over slots, or the expected number inverted, is exactly the aggregation the figure forbids - the joint event (all k) can be far smaller than the average. And a proof scored by the primitive's own advantage is the self-scoring collapse; it cannot certify the batch hardness from inside.

### 7. Underivable vs unreachable at budget

Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."

Fig 6 :21 "MINT composes inside the closure and can never add an atom."

Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."

Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

READING: if optimal-product hardness for permutations is genuinely stronger than what repetition composes (a new atom), then no amount of repetition adds it, and it must be imported. If it is already in the closure and merely unfound, more search (bigger k) is the remedy. The figures say these issue different instructions and do not decide which holds. This is the load-bearing GAP.

### 8. Filters do not hand verdicts; a harness proves wiring

Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

Fig 11 :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability."

READING: a failed search for the OWPF-from-OWP proof is not a barrier theorem. A construction of an OWPF from iO (or any stronger assumption) is a substituted habitat: it proves wiring, not that the product of a permutation is optimally hard. The verdict must come from a witness.

**Tether status:** the reading - "a permutation is the information-conserving, invertible, identity-like arrangement (Fig 12 :65-69, :94; Fig 13 :14; Fig 14 :23; Fig 4 :27-29; Fig 10 :70); repetition is more search gated by independence, which a permutation meets maximally (Fig 6 :21-23, :49-54); the batch event is one term under k! symmetry (Fig 12 :92-93); progress needs the ground's pressure, which is missing (Fig 7 :26, :37-39); per-slot, never averaged (Fig 1 :19, :22, :27); underivable-vs-unreachable undecided (Fig 8 :32; Fig 6 :21-23)" - is supported across low-overlap figures (Fig 1, 4, 6, 7, 8, 10, 12, 13, 14). It is **triangulated** on: *permutations are structurally the reversible/no-collision case*, and *repetition is independence-gated more-search*. What the figures do **not** say is whether the optimal-product atom is in a permutation's closure or outside it - a **GAP** the world must address.

---

## WORLD (secondary, opened and read sources only)

What I could actually open and read: the ePrint **HTML abstract pages** of DJMW12 and HL18, and the **full text** of LTW05 (downloaded as PDF and text-extracted with pypdf). The full DJMW and HL18 PDFs were behind a Cloudflare challenge page (I read the challenge HTML, not the paper), and the Goldreich-Levin / Yao-XOR-lemma PDFs did not open. I therefore quote only what I read and do **not** cite the unread ones.

### 1. What is known about direct product for permutations - Lin, Trevisan, Wee (TCC 2005)

Read: full text of `di.ens.fr/~wee/pubs/lower-amp-tcc05.pdf` (16 pages, extracted).

- "For one-way permutations, we do have a security-preserving construction due to Goldreich et al. [GIL+90] based on random walks on expanders. We stress that our results do not rule out fully black-box security-preserving hardness amplification for one-way functions..." (lines 140-144)
- Theorem 1 (verbatim): "Let F (·) be a fully black-box construction of ϵ(n)-secure functions from (1 − δ(n))-secure permutations, let ℓ be the input length of F (), n the length of inputs of the oracle function, and q be the number of oracle queries. Then q ≥ Ω(1/δ log 1/ϵ) and ℓ ≥ n − O(log q) + Ω(log 1/ϵ)." (lines 167-170)
- "In comparison, the direct product construction has q = O(1/δ log 1/ϵ), which is tight, but ℓ = nq. The construction of [GIL+90], that only works if the oracle is a permutation, has q = O(1/δ log 1/ϵ), which is tight, and ℓ = O(n + log 1/ϵ) for δ = n^{−O(1)}, which is nearly tight." (lines 171-174)
- "It should be noted that our result applies even to constructions that require the oracle to be a permutation and that do not guarantee the new function to be a permutation." (lines 175-177)

What this establishes: for the **weak→strong** amplification of a permutation (from (1−δ)-secure to ε-secure), the expander-walk construction of [GIL+90] is *nearly optimal among black-box reductions* - it pays only ℓ = n + O(log 1/ε) input length and a tight q. This is a genuine positive that the general-function case does not have (there, direct product pays ℓ = nq and LTW prove you cannot do better black-box). It predicts: *some black-box amplification of a permutation to exponential ε-security at linear input length is possible.* It does **not** address the optimal *product* / batch event.

### 2. Do the DJMW counterexamples apply to permutations - Dodis, Jain, Moran, Wichs (TCC 2012)

Read: abstract of `eprint.iacr.org/2012/032` (HTML). Full text not opened (blocked).

- "In this work, we show that such conjectures are false by providing simple but surprising counterexamples. In particular, we construct weakly secure signatures and one-way functions, for which standard hardness amplification results are known to hold, but for which hardness does not amplify beyond just negligible."
- "for any negligible function ε(n), we instantiate these primitives so that the direct product can always be broken with probability ε(n), no matter how many copies we take."
- "the direct product does amplify hardness for many basic primitives such as one-way functions/relations, weakly-verifiable puzzles, and signatures."

What this establishes (and its limit): the counterexamples are for **signatures and one-way functions**, stated per object - and the same abstract says the direct product *does* amplify for "many basic primitives". The abstract does **not** name permutations. Since I could not read the construction, I do **not** assert its mechanism. What I can say: the object they break is a general OWF (a function, not stated to be injective), and no opened source says the counterexample extends to permutations.

### 3. The named target and the technique class - Holmgren, Lombardi (FOCS 2018)

Read: abstract of `eprint.iacr.org/2018/385` (HTML). Full text not opened (blocked).

- "our security notion requires that every polynomial time algorithm has at most 2^{−n−ω(log(n))} probability of inverting two independent challenges. More generally, we consider the problem of simultaneously inverting k functions f_1,...,f_k, which we say constitute a 'one-way product function' (OWPF)."
- "An interesting consequence of our results is a potential new avenue for bypassing black-box separations. In particular, proving (with necessarily non-black-box techniques) that parallel repetition amplifies the hardness of specific one-way functions - for example, all one-way permutations - suffices to directly bypass Simon's impossibility result."

What this establishes: (a) OWPF is precisely the k-fold simultaneous-inversion event, not merely "a bigger exponent"; (b) HL18 explicitly name **all one-way permutations** as the surviving specific case; (c) HL18 assert the proof would be **"necessarily non-black-box."** (c) is their claim, and the LTW05 reading in §1 is in apparent tension with it - see the conflict below.

---

## TRIANGULATE

Per sub-question: the figures' verdict first, then the world, then the mark. Kept per object.

| sub-question | Tether verdict (figure) | World (read) | Triangulation |
|---|---|---|---|
| Q1 direct product for permutations | more search at the same reach, independence-gated (Fig 6 :49-54); batch is one term under k! (Fig 12 :92-93) | LTW05 Thm 1: weak→strong for permutations is nearly optimal black-box at ℓ = n + O(log 1/ε), q tight ([GIL+90]) | **Corroborates** on the weak→strong leg; the optimal *product* leg is untouched by both. |
| Q2 does DJMW extend to permutations | a permutation is the reversible, no-collision, conserved case (Fig 12 :65-69; Fig 4 :27-29; Fig 13 :14; Fig 10 :70) | DJMW abstract names signatures and one-way functions; does not name permutations (full text unread) | **Corroborates weakly.** The figures give the structural reason (no collisions to exploit); the world source does not contradict but I did not read the mechanism. Mark: the *reason* is Tether-supported, the *claim* is not world-verified. |
| Q3 achievable amplification strength | repetition buys by independence, rate h²·S (Fig 6 :53; Fig 7 :26) | weak→strong to ε-security at linear ℓ is HELD (LTW05/GIL+90); the optimal batch at δ^k is not shown | **Split.** Exponential single-instance security: HELD. Optimal-product (OWPF): OWED. |
| Q4 black-box or non-black-box | mint cannot add an atom (Fig 6 :21); import moves the wall (Fig 6 :22-23); two readings compose, cost open (Fig 14 :147, :151) | HL18 assert "necessarily non-black-box"; LTW05 show black-box is nearly tight for the weak→strong leg | **Conflict kept, not averaged** (below). |
| Q5 smallest live piece | underivable vs unreachable undecided (Fig 8 :32); the next room must differ (Fig 7 :36) | HL18 name all OWPs; LTW05 give the tight weak→strong yardstick | **Corroborates.** The smallest statement is the two-instance batch inequality for a permutation. |

**Conflicts kept and not averaged:**

- **HL18's "necessarily non-black-box" vs LTW05's nearly-tight black-box amplification for permutations.** Both are read statements. They are not the same object: LTW05 amplifies a *weak* permutation to an *ε-secure* one (single-instance security); HL18 need the *optimal product* (the k-batch at δ^k). A construction can be exponentially secure as a single permutation and still not be an OWPF. The reading I take: HL18's non-black-box claim is about the optimal-product demand, and LTW05's positive is about single-instance security - two readings of "amplification", different objects. Neither source settles the other.
- **Positive direct product vs DJMW counterexample.** Both true: direct product amplifies for many primitives (DJMW abstract; IJKW for general functions) and fails for some OWFs (DJMW). Per object, not a contradiction. The figure that separates the cases is Fig 6 :53 (independence is the parameter) - and a permutation's instances are maximally independent.
- **Yao XOR / Goldreich-Levin.** I could not open these sources this loop (blocked), so I make no claim from them. The XOR lemma amplifies a *Boolean hard-core bit* to 1/2−ε; that is a statement about *predicting a bit*, not about the *joint-inversion event* OWPF needs. If the batch could be inverted, all bits - hence the XOR - could be computed, so batch-hardness ⇒ XOR-bit-hardness; the converse fails (predicting a bit does not invert). Two readings, one direction only. Marked SINGLE-SOURCE-BY-DERIVATION, not world-read.

---

## THE LEGO LIST

Narrowed to the smallest pieces. Each is per object, never averaged.

| # | Piece | State | Governed by |
|---|---|---|---|
| L1 | OWP is a OWF; OWPF ⇒ OWF | **HELD** (immediate from definitions) | Fig 12 :104 |
| L2 | From a OWP, black-box amplification reaches exponential single-instance ε-security at ℓ = n + O(log 1/ε), nearly optimal | **HELD** ([GIL+90] as read in LTW05 Thm 1; not a circuit lower bound - a reduction lower bound) | Fig 6 :49-54 |
| L3 | For any f, the k-batch success ε satisfies δ₁^k ≤ ε ≤ δ₁ (δ₁ = single-inversion hardness) | **HELD** (elementary derivation: lower by independent solving; upper by the k−1-known-preimages reduction) | Fig 1 :19; Fig 12 :92-93 |
| L4 | DJMW counterexamples extend to one-way permutations | **UNREACHABLE-BY-READING** in this loop: no opened source shows it; the Tether reading (no collisions) says the mechanism has nowhere to attach - but the DJMW construction was not read | Fig 4 :27-29; Fig 10 :70 |
| L5 | OWPF from OWP: for every OWP f, the k-batch is (s, δ^k)-hard, i.e. ε ≤ O(δ^k) | **OWED** (mint named: *optimal direct product for permutations*) | Fig 6 :21-23; Fig 7 :26 |
| L6 | Whether the optimal-product atom is in a permutation's closure (more search) or outside it (import) | **GAP** (underivable vs unreachable undecided) | Fig 8 :32; Fig 6 :21-23 |
| L7 | The technique class for L5: black-box or non-black-box | **OWED / CONFLICT** (HL18 say non-black-box; LTW05 show black-box nearly tight for the weaker leg - no opened source decides L5's class) | Fig 14 :147, :151; Fig 1 :27 |
| L8 | OWPF from OWP + HL18 ⇒ CRH from OWP ⇒ bypass Simon | **HELD conditionally** (the implication is HL18's, read in the abstract; the antecedent is L5, OWED) | Fig 12 :104 |

**One sentence:** for a permutation the instances are maximally independent and information is conserved (Fig 6 :53; Fig 12 :65-69; Fig 13 :14), so repetition is honest more-search and the DJMW collision exploit has nowhere to attach; the weak→strong leg is genuinely solved black-box and nearly tight (LTW05/GIL+90), but the *optimal-product* leg - the batch event at δ^k - is neither proved nor refuted, and that is the live piece.

---

## VERDICT

**Q1 - direct product for permutations.** Two layers, kept apart. *Weak→strong (single-instance):* from a OWP, black-box amplification to ε-secure is possible and nearly optimal at ℓ = n + O(log 1/ε), q tight ([GIL+90], as read in LTW05 Thm 1). *Optimal product (batch):* no opened source proves the k-fold batch is at δ^k for permutations. The Tether reads the batch event as one term under k! symmetry (Fig 12 :92-93), so the arrangement - not the count k - is the object.

**Q2 - do the DJMW counterexamples apply to permutations.** No opened source says they do; DJMW's abstract names signatures and one-way functions, and the same abstract says direct product *does* amplify for many primitives. I did not read the construction, so I do not assert its mechanism. The Tether's structural reason they need not extend: a permutation is the reversible, information-conserving, collision-free arrangement (Fig 12 :65-69; Fig 4 :27-29; Fig 13 :14; Fig 10 :70) - the membrane's information loss, which a counterexample would exploit, is absent. This is a Tether-supported *reason*, not a world-verified *fact*: mark it OWED to a reading of the DJMW full text.

**Q3 - achievable amplification strength.** Exponential *single-instance* security: HELD (LTW05/GIL+90, nearly tight). Optimal *batch* hardness (OWPF): not shown. The elementary bracket δ₁^k ≤ ε ≤ δ₁ (L3) is all that is proved for the batch; OWPF asks the top of that bracket to meet the bottom.

**Q4 - black-box or non-black-box.** HL18 assert "necessarily non-black-box"; LTW05 show black-box is nearly tight for the weaker single-instance leg. Kept as a conflict, not averaged: they concern different objects (optimal product vs ε-security). No opened source decides the class for the optimal-product statement. The Tether says the two readings (structural arrangement, hardness bound) compose legally with *open cost* (Fig 14 :147, :151), and that a proof cannot be self-scored by the primitive's own advantage (Fig 1 :27).

**Q5 - smallest live piece.** The two-instance batch inequality for a permutation:

> For every one-way permutation f that is (s, δ)-hard to invert, the 2-fold product f×f is (s', O(δ²))-hard to invert *both* challenges - i.e. no batch adversary beats independent solving by more than a constant.

Equivalently L5 at k = 2. It is not blocked by DJMW (which is stated for OWFs/signatures), it is the case HL18 name, and with HL18 it would give CRH from OWP and bypass Simon.

**The Tether's own verdict.** A permutation is the one primitive whose arrangement conserves information and whose instances are independent by construction, so the collision-based obstruction has nowhere to attach and the DJMW reading does not carry over. Repetition remains a third-reachability move - more search, no new atom - and the optimal-product atom is either already in the permutation's closure (more search, undecided) or outside it (an import, undecided). The figures decide neither (Fig 8 :32) and say only that an import must pass provenance and shadow test and is debited against independence (Fig 6 :12-13, :24). So the mint is **OWED, not HELD**: the right kind of move, with the atom and its source still missing. This is a narrower OWED than the OWF case - the general refutation does not reach it, and the weak→strong leg is already tight black-box.

**Reversal conditions** (each would reverse the current reading):

- A proof of L5 (optimal direct product for permutations) would make OWPF-from-OWP HELD and, with HL18, collapse the CRH rung (L8). The positive reversal.
- Reading the DJMW construction and finding it uses only injective structure would move Q2 to "extends" and make OWPF-from-OWP UNREACHABLE like OWPF-from-OWF. Requires the full text.
- A proof that the batch can be δ₁ (not δ₁^k) for some OWP - i.e. a permutation analogue of DJMW - would refute OWPF-from-OWP outright.
- A black-box reduction achieving the optimal product for permutations would reverse HL18's non-black-box claim (Q4) and turn L7 to "black-box".

**Cost if wrong:** effort spent chasing an optimal-product atom that the general case already refutes - but the specific case is genuinely different (injective, conserved, independent instances), so it may still pay. **Undoable:** yes - every piece is priced and separable; nothing here is banked as proved.

---

## SOURCES

**Figures.** `watson/FIGURES_TEXT.md` (Fig N :line). Used: Fig 1 :19, :22, :27, :42; Fig 2 :31, :42; Fig 4 :20, :27-29; Fig 6 :12-13, :21-24, :49-54; Fig 7 :26, :36-39; Fig 8 :32, :37; Fig 9 :60; Fig 10 :70; Fig 11 :70; Fig 12 :65-69, :73-74, :92-94, :104, :117; Fig 13 :14; Fig 14 :23, :58, :147, :151.

**World (opened and read in this loop).**

- Justin Holmgren, Alex Lombardi, *Cryptographic Hashing From Strong One-Way Functions (Or: One-Way Product Functions and Their Applications)*, FOCS 2018. **Abstract read** at [ePrint 2018/385](https://eprint.iacr.org/2018/385) (full PDF blocked).
- Yevgeniy Dodis, Abhishek Jain, Tal Moran, Daniel Wichs, *Counterexamples to Hardness Amplification Beyond Negligible*, TCC 2012. **Abstract read** at [ePrint 2012/032](https://eprint.iacr.org/2012/032) (full PDF blocked).
- Henry Lin, Luca Trevisan, Hoeteck Wee, *On Hardness Amplification of One-Way Functions*, TCC 2005. **Full text read** from [di.ens.fr PDF](https://www.di.ens.fr/~wee/pubs/lower-amp-tcc05.pdf) (text-extracted).

**Searched but not opened (PDF blocked) - not used as verdict.** Goldreich-Levin (STOC '89), Goldreich-Nisan-Wigderson *On Yao's XOR-Lemma* (ECCC TR95-050), Impagliazzo-Jaiswal-Kabanets-Wigderson (SIAM J. Comput. 2010). Attributed here only through LTW05's citation of [Yao82] and [GIL+90], never quoted directly.
