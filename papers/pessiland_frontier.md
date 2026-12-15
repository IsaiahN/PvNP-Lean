# The Pessiland frontier - third assembly (Run 1441)

The chains from Runs 1435-1440, consolidated. Every reading is per loop and none is averaged.

## The two chains

**Chain one: primitives.**
OWPF from OWF [1435]: OWED - the general amplification REFUTED (Dodis-Jain-Moran-Wichs TCC 2012), the black-box version BOUNDED (Lin-Trevisan-Wee TCC 2005).
OWPF from OWP [1436]: OWED but NARROWER - for permutations the weak-to-strong leg is already nearly optimal black-box (LTW05 Thm 1); the DJMW counterexamples are not stated for permutations.
The two-instance inequality [1437]: OWED in the exponential regime - the only counterexamples are non-injective, and injectivity blocks them.
The sharp XOR at 2 [1438]: NO-SLACK FALSE in general; OPEN for injective f; best proved alpha_2 <= alpha_1^2 + 1/p (GNW95).
Removing the 1/p slack [1439]: the general case PRUNED (Viola 2026, ECCC TR26-033, refutes the dream XOR lemma; GSV18 bars black-box proofs); the injective one-way case OPEN.
**Surviving atom: injective sharp t=2 XOR** - a super-polynomial gain for permutations.

**Chain two: average-case approximation.**
Room B [1431]: the Pessiland gap is the CMMSA interval l^{1-o(1)} vs O(l).
The approximator [1440]: under no OWF the only known approximator is O(l) (HN26 Thm 1.5); at l^{1-o(1)} its existence is EXACTLY Pessiland's exclusion (Cor 1.6); closing gives a conditional NP-hard-on-average => OWF, never an unconditional OWF.
**Surviving atom: the polylog improvement O(l) -> l/polylog l of the no-OWF learner** - with HN26's own open sub-question below it: a relativizing proof, or a relativizing barrier?

## The convergence

Both chains end at THE AVERAGE-CASE GAP: OWF versus merely hard-on-average NP.
- Chain one reaches it as "a separator strictly stronger than OWF" (every OWF-equivalent rung is exhausted; the surviving atom is a stronger statement).
- Chain two reaches it as "Pessiland's exclusion" (the exact endpoint of the approximation interval).

These are the same frontier in two languages: if Pessiland is excluded, NP-hard-on-average implies a OWF; if the primitive separator exists, the same follows. Neither chain proves either.

## What the six loops pruned (banked negatives)

- The general OWPF-from-OWF amplification is REFUTED, not open.
- The dream XOR lemma for general f is REFUTED (Viola 2026).
- Black-box proofs of the remaining XOR bound are BARRED (GSV18).
- Black-box amplification of OWFs is BOUNDED (LTW05).
- The direct-product counterexamples are NON-INJECTIVE only.

## What a closing would and would not give

- An injective sharp XOR / OWPF-from-OWP proof -> CRH from OWPF (Holmgren-Lombardi) -> SIMON's separation bypassed. CONDITIONAL structure, no unconditional OWF.
- The polylog improvement -> Pessiland's exclusion -> NP-hard-on-average => OWF. Also conditional on average-case hardness.
- NEITHER gives an unconditional one-way function. The premise [a fixed family with proven average-case hardness] stays the root mint.

## The honest state

Not answered, not exhausted, not declared unfindable. The recursion pruned the general cases, narrowed the injective cases to two named atoms, and showed both chains land on one frontier. The next step needs either a proof at that frontier or an import from a frame whose closure differs. The record carries every step.

P vs NP: open. No claim anywhere. The kernel is the arbiter.
