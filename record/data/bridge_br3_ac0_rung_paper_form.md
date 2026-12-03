# B6 / BR3 - THE BRIDGE'S THIRD RUNG: S1 -> S2 (s-size DNF-circuits -> s-size AC0 depth-3) - the paper-form
## pricing the rung where the class GENUINELY widens, before any Lean work

**Provenance:** `bridge_circuit_substrate_paper_form.md` (the substrate ladder: §2's S2 with the
switching lemma held as UNDEPLOYED calibration, §4's barrier discipline, §5's receipt-ladder
plan) is the ground plan. `Bridge.lean` (BR2, BANKED) is the S1 ground this rung stands on:
`evalDNFC = dnfVal` unconditional, `s0_s1_class_iff`, the junk-DNF slack (off-width terms
inert, no circuit image), `ResistsCirc` / `CertInvCirc` / `TrackInvCirc` (the G_S1^win(s)
schema), `bridge_BR2_rung1`. `Block5c.lean` supplies the invariant-side vocabulary the schema
must preserve (`CertInvC`, `ResistsC`, `defPairF`, `errsSet`, condition F). `trackinvc_step_paper_form.md`
supplies the certificate-side constraints (Route B, the tower + OFF-ball, condition F, F1-F6).
Numbering note: the rung numbering follows the banked ladder (BR1 the toy lift, BR2 the S0->S1
transport); the substrate paper-form §5's BR3 slot (the literal-leaves census) rode the BR2-side
harness data and is consumed here only through the C2 expressibility census (§5).
**FILTERS-LEVEL PLAN ONLY. There is NO P = NP claim and NO P != NP claim of any kind here or
downstream; every schema, measure and route below is a FILTER, an instrument for reading the
receipts, never a claim about SAT or circuits. A rung that fails is a banked negative.**

---

## 1. THE TARGET

The S1 schema (`Bridge.lean`'s `TrackInvCirc`, mirroring `B5C.ResistsC` verbatim) with the
attacked class changed and NOTHING else:

```
def ResistsAC0 (cert : List (List Bool)) (s : Nat) : Prop :=
  ∀ C : Ac0Circ3, ac0Size C = s →
    ∃ a ∈ cert, evalAC0 C a ≠ satOfBits a

def CertInvAC0 (s n : Nat) (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsAC0 cert s

def TrackInvAC0 (s : Nat) : Prop :=  -- G_S2^win(s), the window form
  ∃ (n : Nat) (cert : List (List Bool)), CertInvAC0 s n cert
```

Three clauses preserved exactly: uniform length, `MutuallySep`, and the resistance clause
"every class member errs on SOME certificate point". Only the quantified class changes from
s-term DNFs to s-size depth-3 AC0 circuits. The certificate families are UNCHANGED: the same
tower + OFF-ball candidates the S0/S1 receipts use (the trackinvc paper-form's compatibility
conditions carry over verbatim; the schema must remain statable against those families).

**THE MEASURE MUST BE PINNED BEFORE THE SCHEMA IS WRITTEN.** `Ac0Circ3` and `ac0Size` are not
bookkeeping at this rung; the measure choice decides whether the rung is live at all (§2, the
M1 catastrophe). The schema above is stated with the measure as an explicit parameter so the
decision is revisable without re-cutting the schema. Candidate default: total gate count
(literal inputs free, AND/OR gates counted), with the support-restricted fragment (every
middle gate reads at most w distinct wires) as the Route-A class.

## 2. THE CLASS GAP (the honest core - this rung is NOT a transport)

BR2 banked a transport because S0 and S1 are the same class under two readings
(`s0_s1_class_iff`). S2 is NOT: a depth-3 circuit does things no s-term DNF does. The gap is
real, and its SIZE depends entirely on the measure.

**THE M1 CATASTROPHE (the measure falsifier, provable in one session).** Under a top-fan-in-only
measure (the S1 measure re-used), S2 is the class of ALL Boolean functions at s >= 1, and
`G_S2^win(s)` is FALSE at every width for every s >= 1. Proof shape: for any uniform cert with
an ON point, the point-term DNF (one full-width term per ON point, listing the point's own
bits) is correct on cert and reads as a depth-3 circuit with top fan-in 1 (one middle OR
gathering the point-terms); pad to exact fan-in s with inert middle gates. An all-OFF cert is
defeated by s inert off-width terms (the junk slack BR2 named, now on the attacking side).
Lean name: `defeats_by_pointTerms` / `ac0_m1_dead`. CONSEQUENCE: the rung's measure cannot be
the S1 measure; this lemma is itself the first bankable object of BR3 (a provable negative
that forces the measure decision).

**The three gap items, each priced:**

- **Item 1: a bottom AND-gate layer wider than the DNF's term width.** As banked, NOT a gap:
  S1's term width is unbounded and unmeasured (`termWidth` is recorded, never counted). The
  honest re-cut: the gap is the middle layer's EXISTENCE (grouping many bottom gates under one
  top-level disjunct), and bottom width enters only through the measure's budget. Does the
  errs-set argument survive? The errs-set is definable verbatim,
  `E(C) = {a in cert | evalAC0 C a <> satOfBits a}`. But condition F's repair structure does
  NOT transfer: the DNF repair is "or in one term", whose cover shape is a subcube; a depth-3
  repair gadget (a new middle gate) covers a union-of-subcubes or an arbitrary w-local set.
  The certificate needs MORE STRUCTURE (a family resisting the richer cover shapes).
  OPEN QUESTION + falsifier F-BR3-a: an explicit (cert, pair) row where a depth-3 (F)-analogue
  pair's covering gate label-covers an E(C) that NO single term covers.
- **Item 2: ORs of ANDs over shared literal wires at depth 2.** One middle OR over bottom
  ANDs sharing a w-wire support computes an ARBITRARY function of those w wires (the
  truth-table OR-of-ANDs form). This is the crisp widening, and it is exactly what the s*2^w
  flattening prices (§3 Route A). The toy errs-set argument does NOT survive unchanged: a
  single w-local middle gate can repair an errs-set no subcube-covering term repairs, so the
  resistance clause must be carried against the BLOWN-UP class (Route A's price) or the family
  must be genuinely richer (Route B's bet). Minimal exhibit: XOR on 2 wires is ONE middle gate
  of support 2 (`(x1 ∧ ¬x2) ∨ (¬x1 ∧ x2)`) and no 1-term DNF computes it. Falsifier F-BR3-b:
  an expressibility census row contradicting the flattening constant (§3).
- **Item 3: the middle-layer fan-in decoupling the top size from the bottom width.** This item
  IS the measure decision. Under a gate-count measure the decoupling is bounded (each middle
  gate pays for its own bottom gates, and the OR-OR-AND shape flattens to a DNF with one term
  per bottom gate, so OR-OR-AND adds nothing beyond the budget); under a top-fan-in measure it
  is unbounded and kills the rung (M1). The honest gap under a gate-count measure lives in the
  OR-AND-OR shape (clause-terms): a middle AND of m OR-gates of width w flattens to up to w^m
  DNF terms, exponential in the gate count. The gap is REAL and LARGE there; the s*2^w figure
  holds only on the support-restricted fragment.

## 3. THE LIFT MECHANISMS (priced honestly)

**Route A (the DNF-flattening route; the recommended first bank).** On the support-w fragment
(every middle gate reads at most w distinct wires): a middle gate is an arbitrary function of
its support, hence a DNF with at most 2^w terms (one per satisfying support assignment). So
every s-size support-w depth-3 circuit EXACTLY flattens:

```
flatten C : term list, |flatten C| ≤ s * 2^w,   evalAC0 C = dnfVal (flatten C)   (pointwise)
```

The transport then mirrors BR2's `resistsCirc_of_resistsC` with the size blown up:
`ResistsC cert (s * 2^w) → ResistsAC0w cert s`. Exact quantifier form: for all s, w, n, cert
(uniform, separated), IF cert resists every (s*2^w)-term DNF THEN cert resists every s-size
support-w depth-3 circuit. Two honest pins. (i) The word "approximated" is disallowed: the
resistance clause is worst-case pointwise, so only EXACT flattening transports; any
correlation or error-prone form does NOT bank. (ii) The transport CONSUMES, never produces,
the DNF receipts: the rung's receipt is the DNF receipt against the BLOWN-UP class, at sizes
s*2^w the banked receipts do not reach (banked: s = 1 kernel-proven, s = 19 empirical at
n = 16). At rung one (s = 1, w = 1) the consumed receipt is `ResistsC A3set 2`, which is NOT
banked and is new toy-side work (the S0 frontier `trackInvC_step_exists` re-priced at s' = 2).
What Route A does NOT give: the unblown class (middle gates of support > w), the unrestricted
OR-AND-OR fragment (flattening up to w^m per middle gate, super-polynomial in the gate count),
and any receipt at sizes the S0 receipts have not reached.

**Route B (the direct antichecker route).** The family resists depth-3 circuits DIRECTLY: no
encoding, no blow-up, the resistance clause against `Ac0Circ3` itself. What the tower +
OFF-ball structure would need: (i) the depth-3 analogue of condition F, the repair gadget
being a middle gate, `coversE` restated as "the gadget label-covers E(C)"; (ii) a forcing
shape: the tower's free-bit argument is subcube geometry, and clause-gates and shared-wire
OR-gates escape subcube forcing (Item 1's cover-shape escape), so the OFF-ball's placement
must dodge w-local cover shapes, not just subcubes; (iii) the DATA does not exist yet: the
sweep's WITNESS rows (s = 14..19, the A-set growth) were produced against TERM families; no
depth-3 sweep row exists. What is missing is the census itself: the C2 harness extended to
enumerate depth-3 circuits at the pinned measure (enumerate / dedup / target-check, the BR2
template). Until then Route B is census-shaped receipts only: witness-set statements, never
claims.

**Route C (the switching-lemma calibration).** Status per the substrate §2: UNDEPLOYED,
tier-2 filter F-T2-01, hypothesis, not deployed until its check_step runs on held ground. As
an INSTRUMENT, not a proof vehicle. The exact calibration question: at the pinned measure,
up to what blow-up s' does every s-size depth-3 circuit agree with SOME s'-term DNF on a
large measure or a large subcube-restriction; the antichecker's errs-set must live OUTSIDE
that collapse region. The hypothesis to calibrate: the OFF-ball's observed 0.77-0.80 density
band sits outside the depth-3 collapse window at the sweep's widths. Falsifier F-BR3-c: a
restriction row where the collapse region swallows the ball at a width where the DNF receipt
stands. Route C banks no receipts; it locates where Route B's family must place them.

## 4. THE BARRIERS CHECK (the substrate §4 discipline, per route)

- **Algebrization (the exposure is the LP arm; LP-only receipts above S1 do not bank as
  structural findings).** BR3 is above S1, so every receipt names its arm. Route A's own
  content is arm-free: exact flattening is class inclusion plus evaluation equivalence, no LP
  anywhere (BR2's transport shape). But the RECEIPT Route A consumes is an S0 receipt at
  blown-up size, and it banks only if the S0 side carries it on the Route-B arm (the
  trackinvc verdict: the combinatorial forcing carries the proof-load); an LP-only blown-up
  receipt is flagged algebrization-exposed and banks as an instrument reading only. Route B is
  the Route-B arm by construction. Route C is instrument-only and banks nothing.
- **Natural proofs.** The witness-set form stays fixed-language: the schema is "every circuit
  errs on some point of the certificate for the FIXED label function", a statement about
  explicit point sets, never a property over the function space and never a distinguisher.
  Property-drift check restated for depth-3: a receipt phrased as "most depth-3 circuits are
  resisted" or as a function-space property is rejected at review, exactly as at S3 in the
  substrate §4. H-CONSTR carried openly: the resistance check is poly in |cert| and |C|
  (evaluation only) at any pinned measure. H-UNIF unchanged: per-n nonuniform certificates, no
  generator claimed, the Kabanets-Cai hinge not triggered.

## 5. THE COST / SESSIONS + THE FALSIFIERS

- **BR3-a, the measure decision (1 session, provable).** The M1-kill lemma
  (`defeats_by_pointTerms`, `ac0_m1_dead`); the `Ac0Circ3` inductive with `ac0Size` pinned
  (default: gate count); the schema §1 stated measure-parameterized; the support-w fragment
  defined. NO receipt claimed. Falsifier F-BR3-1: the M1-kill fails to formalize (a padding
  gap under an exact-fan-in measure) or a census row shows a uniform cert resisting
  top-fan-in circuits under M1; instrument failure is checked before math failure
  (the F2/F5 rule).
- **BR3-b, the flattening + transport (1-2 sessions, the rung's genuine math).** `flatten`,
  the exactness lemma (`evalAC0 C = dnfVal (flatten C)`), the size bound, and
  `resistsAC0w_of_resistsC`. Falsifier F-BR3-2: a C2 expressibility row with a support-w
  circuit whose flattened DNF exceeds s*2^w terms, or an evaluation-mismatch row.
- **BR3-c, the consumed receipt (open-ended, the honest floor).** `ResistsC A3set 2` (rung one
  of Route A at w = 1), then the blown-up sizes the transport prices. This is the S0 frontier
  BR3 actually stands on. Falsifier F-BR3-3: a 2-term DNF correct on A3set (one harness run
  decides); if it exists, Route A's rung one dies at w = 1 and the floor moves to w = 0 or to
  larger certificates.
- **BR3-d, the direct route's first statement (after a-c; expected deepest).** The depth-3
  `defPairF` analogue (gadget = middle gate), stated, plus the census rows for the cover-shape
  escape. Falsifier F-BR3-4 (the H-TRANS falsifier at depth 3): a depth-3 circuit of pinned
  size correct on the tower + OFF-ball candidate family at a window where the DNF receipt
  stands. Route C's falsifier is F-BR3-c (§3).
- **The census's role (BR2's data, carried forward).** The SAT_5 non-monotone finding (no
  monotone formula in any stratum computes it) fixes the stratum: BR3's census rows must come
  from the literal-leaves class (negations at the inputs; the monotone stratum's negative data
  does NOT transfer to depth-3). The non-monotone depth law (tau_lit(3) = 1, tau_lit(4) = 5,
  tau_lit(5) = 4) is the standing warning: no monotone law in s or w may be assumed when
  pricing the blown-up receipts; the flattening constant is checked per stratum, never
  extrapolated.

## 6. THE RECOMMENDATION

**Route A banks first, and its first session is BR3-a (the measure decision), not a receipt.**
It is the cheapest honest rung: the M1-kill is a provable negative that banks regardless of
which way the measure debate lands; the flattening lemma is the rung's one piece of genuine
new mathematics and is exact, arm-free, and census-checkable; the transport mirrors banked BR2
wiring. BR3's first Lean session's precise target: (1) `defeats_by_pointTerms` /
`ac0_m1_dead`, (2) `Ac0Circ3` + `ac0Size` pinned at the gate-count default with the support-w
fragment defined, (3) the measure-parameterized §1 schema, and (4) NO receipt. Route B opens
only after the C2 harness grows depth-3 rows; Route C stays a named filter.

**What BR3 does NOT claim:** no receipt against the unblown class; no S3 content and no
general-circuit statement; no switching-lemma deployment (Route C is calibration only); no
uniform antichecker family and no generator; nothing past the toy language until H-ENC's
discharge (BR5); no P vs NP claim of any kind. A failed rung is a banked negative: the rung,
the measure, the falsifier that fired, recorded here and in the record exactly as F1-F6 were.

*The circle is unchanged. Toy-and-filter work only; every measure, schema, route and
calibration above is a FILTER on the receipts, never a claim about SAT or circuits.*
