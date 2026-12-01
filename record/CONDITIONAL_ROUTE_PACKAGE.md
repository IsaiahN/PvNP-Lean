# Package — the conditional P≠NP route and why it cannot be made unconditional by its own premises

Compiled 2026-11-26. All sources read in full; see `TETHER_VPVNP_TRANSFER_RECORD.md` for lineage.

## 0. The ground-certified conditional theorem

Goldberg–Juvekar–Kabanets, ECCC TR26-091 (2026) and STOC 2027 paper 1012:

> subexponentially secure iO **and** no infinitely-often subexponentially-optimal
> propositional proof system ⇒ NP ⊄ io-SIZE[2^{n^{o(1)}}] ⇒ NP ⊄ P/poly ⇒ **P ≠ NP**.

Stronger variants: UP ∩ coUP gets the same lower bound under an added derandomization
assumption (promise-BPP ⊆ promise-P); NP ∩ coNP under additional WE+NIWI / derandomization.
Mechanism: fooling efficiently computable Π₁ properties; circumvents the
Bitansky–Degwekar–Vaikuntanathan black-box barrier, so the route is necessarily
non-black-box. The implication is ground-checkable; the premises are conjectures.

## 1. Cut A — premise 2 already proves P≠NP

no i.o. subexp-optimal PPS ⇒ no polynomially optimal PPS (poly overhead n^a is
eventually below 2^{n^{1/c}} for every c) ⇒ NP ≠ coNP (Krajíček–Pudlák 1989)
⇒ P ≠ NP (P=NP would give a poly-bounded PPS for TAUT, hence a poly-optimal one).

Proving premise 2 unconditionally is itself a P≠NP proof. Not an easier subgoal.

## 2. Cut B — premise 1 already proves P≠NP

Subexp iO is constructed from subexp LWE + LPN over Z_p + NC⁰ PRG with stretch
n^{1+τ} + DLIN (Jain–Lin–Sahai, JACM 2026). Proving any of these unconditionally
gives a non-uniform one-way function; non-uniform OWF ⇒ NP ⊄ P/poly ⇒ P ≠ NP
(Synergy IO/MCSP, APPROX/RANDOM 2023, pp. 31:6). That paper explicitly notes the
circularity: "given an IO, one-way functions exist iff NP ⊄ P/poly."

## 3. Cut C — the constructive instantiation is circular too

The GJK Lemma 29 premise is used non-constructively: the PPS L whose proofs are
WE collisions (φ,r,r′) with Enc(φ,0,r)=Enc(φ,1,r′) is fixed by the WE scheme, and
KP89 supplies P-uniform hard tautologies ψ_n only under the global non-optimality
assumption. STOC 2027 notes the resulting hard instances are non-constructive.

Proposed weaker target: construct hard tautologies directly for this specific
WE-collision PPS family. This ALSO already implies P≠NP:

- L's proof relation is deterministic polynomial-time: UNSAT would be in NP if L
  were p-bounded (guess r,r′ and check the collision), so NP = coNP.
- Therefore any hard sequence for L ⇒ L not p-bounded ⇒ NP ≠ coNP ⇒ P ≠ NP.

So every constructive discharge of premise 2 is strength-preserving. Independent
confirmation from the literature: Krajíček (Bull. LMS 2014) says deriving hard
formulas from non-optimality "amounts just to restating the assumption in a
different terminology." The constructive strengthening is a *recursive jump
operator* (ICALP 2026); there is an oracle with PH infinite, no optimal PPS, and
no recursive jump operator, so that strengthening is not relativizable — and it
still implies NP ≠ coNP.

## 4. Cut D — our algebraic result consumes an unconditional win-win

Chukhin–Gajulapalli–Golovnev–Mihajlin, arXiv 2611.07972 (2026):
unconditionally, either NE ⊄ SIZE[2^n/(2n)] (whose padding implies NP ⊄ SIZE[n^k]
for every k) or VP_Z^0 ≠ VNP_Z^0 (constant-free Valiant over the integers).

The second disjunct is already known: it follows from VP_F ≠ VNP_F for any field
(Proposition 8.7 of that paper), and VP ≠ VNP over every field is the ground-
certified algebraic theorem. Hence the win-win is satisfied by its arithmetic
side and conveys no information about the Boolean side. Affirming the consequent
again — the same logical seam as item 3 of the original ledger.

## 5. Verdict

The conditional theorem is the strongest result obtained in this project, but it
is a strength-preserving reformulation, not a shortcut: each premise, and every
known constructive weakening of a premise, already implies the conclusion. There
is no route from conditional to unconditional by discharging premises. What
remains ground-certified is the implication; what remains uncertified is the
antecedent. Union horizon: this is a mapped boundary, not a proof of impossibility.
