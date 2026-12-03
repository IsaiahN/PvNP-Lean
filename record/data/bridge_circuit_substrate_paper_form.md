# B6 - THE BRIDGE: THE CIRCUIT SUBSTRATE INSTANTIATION - the paper-form (the body's step 4, the make-or-break item)
## lifting the toy ladder's window statements to the general model, substrate by substrate

**Provenance:** `trackinvc_step_paper_form.md` (the corrected invariant's step argument, banked at
the salvage run 383: Route B, the tower + OFF-ball route, condition (F), the falsifiers F1-F6) is
the invariant-side's input; the bridge builds ON TOP of that shape and cites it as the step engine.
`Statement.lean` (TrackInvC / MutuallySep / offSeparated / satOfBits / termSat / dnfVal / subcubes)
is the toy vocabulary being lifted. `monotone_harness.py` v1-v3 (runs 361-366: the coverage census
5 / 25 / 105 / 365 distinct functions per stratum against the function-space 2^32; the SAT_5
non-monotone expressibility finding; the monotone stratum excluding the target; the literal-leaves
threshold tau_restricted = 4) is the existing bridge-instrument substrate, the v3 basis.
`Block2.lean` (admissible / loadW / collide / stallCond) is the stall-characterization's formal
vocabulary; its window-specific and generalizing parts are split in section 3.
`web_filters_deploy.json` (tier 1 / tier 2) is the FILTERS discipline's operational form: every
lift hypothesis below enters as a tier-2-shaped filter with a check_step on the held ground BEFORE
it deploys.
**FILTERS-LEVEL PLAN ONLY. There is NO P = NP claim and NO P != NP claim of any kind here or
downstream; every schema, substrate and hypothesis below is a FILTER, an instrument for reading
the receipts, never a claim about SAT or circuits. A rung that fails is a banked negative. The
DEPRIORITIZED items are NOT re-opened: the vp-vnp algebraic artifact (kernel-verified as a receipt
IN THE ALGEBRAIC FRAME only, deprioritized per the user's correction); the Riemann / GCT material
(run 36 closed: no A, no crossing); MOVE 4 (run 217's EF-proof-object checker banked as a
well-formedness instrument only, the size premise frontier-priced, the move parked).**

---

## 1. THE TARGET

The bridge must deliver a formal statement schema G_S(s), one per substrate S, with two properties.

**(a) THE SOUNDNESS OF THE LIFT: the toy is a genuine instance.** Setting the language to
`satOfBits` (the toy's prefix-decode window), the substrate to s-term DNFs (`List Lit` patterns,
`dnfVal` the evaluation), and the certificate to fixed-width Bool lists under `MutuallySep`, the
DNF instance of G below IS `TrackInvC`'s shape: `exists n cert, (uniform lengths) /\
MutuallySep cert /\ (resistance: every terms-list of length s errs on some a in cert, i.e.
dnfVal terms a <> satOfBits a)`. The soundness anchor at rung one is `ReceiptGeneral`
(kernel-proven by case analysis, no enumeration): the canonical 3-point antichecker `A3set(k)`
resists every 1-term pattern of length k+4 at EVERY width. The toy window's receipts are
instances of the schema, not an analogy for it.

**(b) THE COMPLEXITY-THEORETIC CONTENT at the general model.** The DNF replaced by s-size
circuits over the chosen substrate S; the toy's `satOfBits` replaced by the window language's
own witnesses (the actual SAT language restricted to length-n encodings). The toy's
prefix-decode is ONE encoding of that language; the encoding mismatch is a named hypothesis
(H-ENC, section 3), never a silent identification.

**The schema candidates, stated precisely:**

- `G_S^win(s)` := exists n, exists cert, (uniform: every a in cert has a.length = n) /\
  (packing: MutuallySep cert) /\
  (resistance: every size-s circuit C over substrate S at width n errs on some a in cert,
  evalCirc C a <> label a). The toy's TrackInvC quantifier.
- `G_S^inf(s)` := for INFINITELY MANY n, the same body. The honest general-model form.
- `G_S^all(s)` := forall n >= n0, the same body. The full lift; the ladder's top.

The window form is what the toy already proves per-rung (empirically to s = 19 pending kernel
lift, provably at rungs 0-1); the lift direction (window to uniform-n) is NEW WORK at every
rung, powered by the family structure of section 3, and the TrackInvC step argument (the
trackinvc paper-form's Route B, condition (F)) is the invariant-side engine whose survival
under each substrate change is exactly the transfer hypothesis H-TRANS.

## 2. THE SUBSTRATE CHOICE (the ladder)

The candidates for "s-size" on the general side, weakest to strongest:

- **S0, the s-term DNF, made width-free.** The toy's own class with the length-mismatch route
  (`termSat_len_ne`) removed: at general n every pattern has length n, so the toy's escape
  hatch is a window artifact. The LP / antichecker machinery (the cover system, loadW, the
  dual mass, Block1b/Block2's arithmetic) is DEFINED here and nowhere else.
- **S1, the s-size DNF circuit.** The same class read as a circuit (a top OR of fan-in s over
  ANDs of unbounded width). Same receipts, new reading; the bookkeeping rung.
- **S2, the s-size AC0 fragment, depth d fixed (d = 3 first).** The switching lemma's shape
  enters as calibration (tier-2 filter F-T2-01's toy translation, HYPOTHESIS, not deployed
  until its check_step runs on the held ground).
- **S3, the s-size general circuit over {AND2, OR2, NOT}, unrestricted fan-out** (the De
  Morgan DAG class). What the P vs NP question actually quantifies over. NO proven dual
  object exists here (`song_circuit_forms.md` section 1.1); receipts are census-shaped,
  never claims.
- **S4, the TC0 fragments.** Named for completeness, DEPRIORITIZED; no receipt class opened.

**The honest trade-off:** the DNF side (S0/S1) keeps the LP / dual-certificate machinery alive
but does not quantify over what P vs NP quantifies over; the general-circuit side (S3) is the
honest target and breaks the LP machinery (the admissible-cube cover system is DNF-specific).
**THE RECOMMENDATION: the LADDER S0 -> S1 -> S2 -> S3, one separate receipt class per rung,
never skipping a rung, never claiming a rung's content at a rung above it.**

## 3. THE LIFT MECHANISM

A toy receipt is a fixed-window object: a specific SAT_n window's antichecker with a resistance
clause against one substrate's s-size class. The lift to the general model adds exactly three
things.

**1. THE FAMILY STRUCTURE (uniform over n).** The certificate is no longer a point set at one
width; it is a family n |-> cert_n. The toy's existing forall-k object (`ReceiptGeneral`'s
`A3set(k)`: four concrete heads plus the replicate tail, no arithmetic in the definitions) is
the prototype of the family form; the salvage's tower + OFF-ball supports at n = 16 are the
empirical candidate for the s > 1 family's shape (per the trackinvc paper-form's section 3:
an OFF point from the ball adjacent to the tower's new tip).

**2. THE KERNEL-CHECKABLE FORM.** A general-model receipt is a Lean statement schema:

```
def Lift_S (s : Nat) : Prop :=
  forall (n : Nat) (C : CircS s n),
    exists a : List Bool, a.length = n /\ certFamily n a /\
      evalCirc C a <> label a
```

`certFamily n` is the definitional certificate family (arithmetic-free where the canonical heads
allow), `evalCirc` the substrate's evaluation; the kernel checks the instance, the FILTERS
discipline checks the schema's hypotheses, neither stands in for the other.

**3. THE NAMED HYPOTHESES (each a FILTER, tier-2-shaped, with a check_step before deployment):**

- **H-ENC (the encoding hypothesis):** the toy's satOfBits window is a genuine encoding of the
  window language. Until discharged, every receipt is a TOY-LANGUAGE receipt; the discharge is
  itself a receipt class (BR5, section 5).
- **H-TRANS (the transfer hypothesis):** the toy's tower + OFF-ball structure survives the
  substrate change. The lift's central bet: Route B's forcing shape (the term that repairs the
  tower's new tip leaves a free bit, and the free bit lands in the ball) is DNF-geometry; a
  general circuit can cover the tip and the ball simultaneously. Falsifier: a substrate-census
  row (the C2 harness's enumerate / dedup / target-check shape) exhibiting a size-s circuit
  correct on the candidate family at a window where the DNF receipt stands.
- **H-UNIF (the nonuniformity hypothesis):** the certificates are per-n, nonuniform advice; NO
  uniform generation is claimed (F-T2-04's constraint: the web's own locality-barrier satellite
  excludes a uniform efficiently-generatable antichecker family; only an average-case version
  holds). Any candidate generator claim is barred outright.
- **H-CONSTR (the constructivity hypothesis):** the certificate is an explicit point set and
  the resistance check is poly-time in |cert| and the circuit's size (R2's checkability).
  Carried openly; it is exactly the natural-proofs exposure, section 4.

**Block2's vocabulary, split honestly:**

- WINDOW-SPECIFIC (does not generalize past S0/S1): `admissible` (the OFF-avoiding subcube
  system), `covers`, `loadW`, `collide`, `stallCond`, the cap / scaled-integer conventions tied
  to the rung-12 receipt's scale, and the fractional-rung framing 2*M = cap*(2s+1). The cover
  LP these live in exists only where the attempt class is a term family.
- GENERALIZING (the shape survives the substrate change, wherever a cover-LP exists): the
  mass-net bridge's form (the unit nets iff the promoted part covers the demoted part,
  `mass_net_iff_parts`), the collision / degeneracy condition as a nonexistence predicate over
  legal adjustments, the localization core (`stallCond_collides`: no collision means the empty
  classes are a witness), and the falsifier structure. These transcribe to S0/S1 and partially
  to S2; NOT to S3, where no cover-LP exists.

## 4. THE BARRIERS POLICING (the plan's own falsifier apparatus)

- **RELATIVIZATION (Baker-Gill-Solovay; satellite inv-003).** The receipts are concrete
  point-set / circuit evaluations at explicit widths; no oracle access is quantified over and no
  diagonalization step appears anywhere in the mechanism. Assessment: NOT CROSSED, and nothing
  in the plan has the argument shape relativization excludes; the honest residual is that no
  receipt here says anything about oracles, which is correct, because none is claimed to.
- **NATURAL PROOFS (Razborov-Rudich; satellites inv-006, inv-007, en-004; PRG-conditional).
  THE EXPOSURE IS REAL AND NAMED.** The resistance property is (i) constructive (explicit cert,
  poly-time check: H-CONSTR, and Williams's constructivity result blocks the nonconstructive
  escape) and (ii) large in the direction that matters (whether the property holds for a random
  function must be checked PER RUNG, not asserted). The plan's structure: the ladder lives on
  RESTRICTED substrates (S0-S2) where the barrier does not apply to the substrate's smallness;
  S3 is exactly where a constructive large useful property would break PRGs, so at S3 the
  deliverable is a certificate statement about a FIXED language's witnesses, NOT a
  distinguishing property over the function space, and any drift toward the property form is
  itself a falsifier: a receipt at S3 phrased as a property of functions rather than a witness
  set for the language is rejected at review. The Kabanets-Cai hinge (an efficient
  hardness-certifying test IS an easy natural property; all four antichecker-generator routes
  hit this wall) is respected by H-UNIF: no generator is claimed, so the hinge is not triggered.
- **ALGEBRIZATION (Aaronson-Wigderson; satellite inv-004). THE EXPOSURE IS THE LP ARM.**
  LP-duality and complementary-slackness arguments are the canonical algebrizing class, and
  the plan's Route A (the cover LP, nu*, the dual mass, Block2's machinery) is exactly that
  class. The policing rule, a constraint on the receipt classes themselves: every general-model
  receipt names WHICH arm carries it; a receipt resting only on the LP arm at any rung above
  S1 is flagged algebrization-exposed and does not bank as a structural finding, only as an
  instrument reading. Per the trackinvc paper-form's verdict, Route B (the combinatorial
  forcing) carries the proof-load and Route A is the instrument and the fractional-rung
  mechanism only. The B2 stall-characterization's named remainder (the complementary-slackness
  extraction) sits exactly on this exposure and is marked accordingly.
- **PICH-SANTHANAM (inv-005, the hypothesis-drop exclusion).** NOT TOUCHED: the plan drops no
  hypothesis of a proof-system-to-circuit implication; no such implication appears anywhere in
  the ladder.

## 5. THE INCREMENTAL RECEIPT LADDER (the concrete sub-goals, in order)

Numbered BR1-BR5 to avoid collision with the body's Block1-Block5.

- **BR1, THE TOY LIFT TO UNIFORM-n DNF-CIRCUITS (the width-free form).** Statement: for every
  s below a window's certified ceiling and every width n, a certificate family member of size
  bounded per the uniform-ladder shape (at most 2(s+1) points, `UniformLadder`) such that no
  s-term DNF of length-n patterns is correct on it. DEPENDS ON: the TrackInvC step's outcome
  directly; the step's falsifiers F1-F6 apply verbatim underneath. Rung one does NOT wait for
  the step: **BR1-rung-one is already banked, kernel-proven at every width: `forall (k : Nat)
  (p : List Lit), p.length = k + 4 -> exists a in A3set k, termSat p a <> satOfBits a`
  (ReceiptGeneral).** FALSIFIER: a certified COLLAPSE row at a window (n = 7 kills every s >= 3;
  `ReceiptCollapse8` kills every s >= 6): the ladder may not claim a rung at a window whose
  certified collapse kills it.
- **BR2, THE MONOTONE-SUBSTRATE RECEIPT (the C2 harness's v3 basis).** The banked data: the
  coverage census at n = 5 (5 / 25 / 105 / 365 distinct functions per size stratum, fractions
  of the function-space 2^32 vanishing); the expressibility finding (SAT_5 is NON-MONOTONE, no
  monotone formula in any stratum computes it, the monotone stratum excludes the target
  entirely). ROLE: the first substrate-CHANGE datum and the template for every later rung's
  census form. HONEST SCOPE (run 363): the vacuously-strong defeat is a SCOPE datum, not a
  lower-bound datum. FALSIFIER: a dedup or evaluation bug in the census machinery; an
  instrument failure precedes any math failure (the trackinvc paper-form's F2/F5 rule).
- **BR3, THE NOT-GATES' INCLUSION (the literal-leaves family).** The banked data: the {AND2,
  OR2, NOT} census at n = 5, the expressibility threshold tau_restricted = 4 (size 4: 22.4M
  formulas, 29696 distinct, SAT_5 EXPRESSIBLE, run 364b), and the tau_lit(n) census (the
  non-monotone depth law: tau_lit(3) = 1, tau_lit(4) = 5, tau_lit(5) = 4). Statement form: the
  R^circ_s honest ceiling, the mu-object defeats the size-s formulas for s < tau_lit(n) (the
  vacuous regime) and the non-vacuous tests begin at s = tau_lit(n). DEPENDS ON: BR1's
  resistance schema. FALSIFIER: a tau_lit value flipping under the census's next-stratum
  extension; no monotone law in s may be assumed (the trackinvc paper-form's section 4
  compatibility condition).
- **BR4, THE GENERAL-CIRCUIT STATEMENT (S3).** The schema G_CKT stated and CENSUSED at the toy
  ground (n <= 5, the catalog wall), never claimed: no proven dual object exists at S3, the
  natural-proofs exposure is at its maximum here, and the deliverable is the census plus the
  named exposure, not a bound. DEPENDS ON: BR1-BR3 landing the schema's clauses on the
  restricted substrates. FALSIFIER: a size-s general circuit correct on the candidate family at
  a window where the restricted receipts stand (the H-TRANS transfer failure, measured).
- **BR5, THE LANGUAGE DISCHARGE (H-ENC's transcription map, the toy language to the window
  language at general n).** The lift's own honest gate; until it lands, every receipt is a
  toy-language receipt. Named last because it is independent of the substrate order, not
  because it is least.

## 6. WHAT THIS DOCUMENT DOES NOT CLAIM

- This is a FILTERS-level plan. No P vs NP claim is made, implied, approached, or priced.
- The barriers may stop the whole ladder at any rung: natural proofs conditionally cap S3
  (PRG-dependent), algebrization caps every LP-carried receipt above S1, and H-TRANS may fail
  at the first substrate change. Any such stop is a BANKED NEGATIVE FINDING: the rung, the
  substrate, the falsifier that fired, recorded in the record exactly as the TrackInv
  refutation and the salvage's F1-F6 apparatus were.
- The window receipts stay window receipts: the n = 7 / n = 8 / n = 10 collapses and the
  rung-one general receipt are the only kernel-banked objects the ladder stands on today.
- No uniform antichecker family, no generator, no proof-system implication, and no
  DEPRIORITIZED item is re-opened.

*The circle is unchanged. Toy-and-filter work only; every model, frame, schema and hypothesis
above is a FILTER on the receipts, never a claim about SAT or circuits.*
