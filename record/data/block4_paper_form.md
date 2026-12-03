# B4 — THE STEP-CASE ASSEMBLY: the paper-form (run 358)
## C1 ∧ C2 ∧ C3 from B1–B3 — the induction's step-case theorem

**Provenance:** the body draft's one-step statement; B1's arithmetic
(kernel-complete: B0 + B1a + B1b's eight proven pieces); B2's paper-form
(the stall's biconditional, run 355); B3's paper-form (the
counting-selection, run 356); C1's `sep_extend` (kernel-certified in
Statement). **No P vs NP claim.**

---

## 1. THE ASSEMBLY'S STATEMENT (the one-step theorem)

> **The step-case theorem:** given a certificate A_s with
> (P1) every point OFF-separated from every other distinct point,
> (P2) every point's toy-label ON,
> (P3) ν*(A_s) ≥ s+1,
> the rule's extension to rung s+1 produces A_{s+1} = A_s ∪ {p} (p the
> rule's selected new point) such that:
> (C1) A_{s+1} remains mutually OFF-separated,
> (C2) p's label is ON,
> (C3) ν*(A_{s+1}) ≥ s+2 — i.e. the track law's value at s+1.

Then the loop closes (B5): TrackInv(s) holds for all s by induction, the
base cases certified (the s=1 receipts).

## 2. THE WIRING MAP (which proven piece feeds which conjunct)

| conjunct | the input piece | state |
|---|---|---|
| (C1) the separation preservation | `sep_extend` (kernel-certified, Statement.lean) reduces C1 to: p differs from every existing point — the rule's domain guarantee | ✅ the mechanical half done; the domain lemma is B3's selection half |
| (C2) the label preservation | the rule's domain (the selection from the ON-point set) — B3's validity predicate's label half | ✅ mechanical (B3's V's label clause) |
| (C3) the track law's step — the INTEGRAL case | **B1's arithmetic (kernel-complete)**: the unit-extension via the adjustment rule + the slack condition | ✅ the arithmetic done; the slack's guarantee (B1b's O1′) and the totalDelta-bridge remain |
| (C3) the track law's step — the FRACTIONAL case | **B2's stall-characterization**: the +1/2 stall + the next-rung repair (the staggered-pair netting +1/rung) | 🔶 the paper-form banked; the Lean work (the deepest block) remains |

## 3. THE ASSEMBLY'S TWO-CASE STRUCTURE (the step's proof shape)

The step-case splits by the rung's kind (the body draft's C3 structure):
- **the integral rungs (the common case):** B1's unit-extension delivers
  C3 directly (the adjustment rule + the slack);
- **the fractional rungs (the island):** B2's stall-characterization
  delivers C3's +1/2, with the next rung's repair (+1/2 + +3/2 = the
  +1/rung average) — the staggered-pair structure.

The assembly's Lean shape: the case-split on the rung-kind, each case
composed from its block's theorem, the conjunction C1 ∧ C2 ∧ C3 assembled
from the three conjunct-proofs.

## 4. THE FALSIFIER (pre-registered)

A step-case where the three conjunct-proofs compose but the track law's
value misses (the composition's gap — the wiring's bug class); the
staggered-pair's arithmetic failing to net +1/rung (the census's 0-misses
is the empirical shadow).

## 5. THE LEAN ROUTE

Block4: the one-step theorem's statement (the P1–P3/C1–C3 shapes on the
B0/B1b structures) + the two-case assembly + the wiring lemmas. Est.:
1–2 sessions AFTER B1's assembly (A2) and B2's Lean work — the wiring is
mechanical once the inputs are theorems.

*Circle unchanged. No P vs NP claim.*
