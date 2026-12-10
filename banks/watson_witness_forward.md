# THE WITNESS-FORWARD EXPERIMENT — STAGING (registration artifact + first attempt)

Written 2026-12-07. Subagent pass executing the unbundling's banked order
(watson_halvin_unbundle.md §8: register -> attempt (c2) composed (a) -> (b)-escape
only if needed -> (d) enforced as constraint). The falsifier is that file's §7,
IN FULL, binding before any run. This file banks: (I) the registration artifact
(banked FIRST, before any attempt), (II) the first attempt's log, (III) the
outcome classification per the pre-registered falsifier. This file does NOT stamp
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps).

NO P=NP OR P!=NP CLAIM ANYWHERE — the experiment is about the REDUCTION'S SHAPE
at toy scale; the filters remain filters. NO LEAN BUILD (Python ground truth +
the banked certified data decide; the Lean certification comes at a landing's
receipt if the construction warrants one). Circle.

---

# PART I — THE REGISTRATION ARTIFACT (banked before any attempt)

The falsifier's contract (unbundle §7): a candidate is a deterministic poly-time
procedure E taking (phi, w) with V_SAT(phi, w) = 1 (else E aborts) and emitting
(z, x, gamma), together with TWO objects declared BEFORE the run: P (the fixed
poly-time predicate claimed equivalent to the NO side on the emitted family) and
s(n) (the size bound + the concrete certification task spec). Anything declared
after seeing a failing census is void; the run restarts with a new registration.

## R.0 The five declared objects (the registration's contract)

### R.0.1 P — the declared predicate (the exact form)

P(z, x, gamma, w) = 1 iff ALL of the following hold, where each check is a
poly-time local check and P quantifies ONLY over objects with representations
inside (z, x, gamma, w):

  (P1) the accept anchor: f_n(z) = 1, re-evaluated by P (one carrier evaluation);
  (P2) gamma's reject family is the ONE-HOT family of the Q7-tight cover shape:
       gamma = [(i_1, b_1), ..., (i_k, b_k)] with DISTINCT bit positions
       i_1 < ... < i_k < n, b_j = z XOR e_{i_j}, and every label re-evaluated:
       f_n(b_j) = 0 != f_n(z) = 1 (k carrier evaluations — each label check is
       the per-point refutation currency, anchored in w via the remake, R.3);
  (P3) the mass threshold: k >= s(n) + 1 = 9;
  (P4) the pair witness: x = b_1 (x in D with f_n(x) != f_n(z) — checked, not
       assumed, per falsifier S1).

P's runtime: O(n) carrier evaluations + O(n) local bit checks — independent of
the number of size-s certifiers. P never enumerates or quantifies over
certifiers; the forall over certifiers is absorbed by the banked mass lemma L2
(R.5), which P invokes as a theorem, never re-expands. The exhaustive
certifier enumeration is the BUDGET instrument that TESTS P at toy scale
(falsifier S2; Fig 9 :1147 — the census never issues the verdict).

### R.0.2 s(n) — the size bound

s(n) = 8, fixed, at the registered toy window n in [10, 16] (Campaign B's
certified window: the corpus's certified killing reaches s <= 8 at ALL widths
>= 10; the falsifier's LIMIT line names exactly this window). The bound is
declared in the corpus's own size measure:

  THE MEASURE (declared): a certifier is a CUBE over {0,1,*}^n; size(cube) =
  its literal count (#fixed positions). Justification (declared): the certified
  embedding — a cube with L literals embeds into a Boolean circuit of size L-1
  (L-1 AND gates on the literal wires; NOTs free), and a t-term DNF with L total
  literals embeds into a circuit of size <= L; the measure is within a constant
  factor of the embedded circuit size, uniformly in n. The corpus's term-count
  instrument (s-term DNFs, Q7/Campaign B's certified covers) prices the
  MULTI-POINT spec form; the falsifier's single-z promise spec form is priced
  by the literal measure because the singleton cube (n literals, 1 term) is the
  promise form's cheapest certifier and term-count misprices it at 1 — the
  declared measure is the honest circuit analog for THIS spec form. Both
  measures are stated; the attempt runs under the declared one.

### R.0.3 The carrier f — the toy's chosen function (the instrument's own domain)

f_n: {0,1}^n -> {0,1}:
  f_n(y) = 1 iff y is DECODABLE (the corpus's parse_prefix succeeds) and
  decode(y) is a satisfiable formula; f_n(y) = 0 otherwise (F-class points —
  undecodable strings — carry label 0, the corpus's own convention; Campaign A's
  O5 result proved the F-class does REAL killing work at n=8/s=5, so the
  convention is declared and its killing-work is REPORTED separately, R.6).

This is the corpus's OWN carrier — the padded-SAT function whose min-DNF the
growth law measures (run 859: minDNF curve (7,3),(8,6),(10,13) CERT; floors
>=28/>=33/>=25 at 12/14/16), the instrument's own domain per the corpus's
pattern. Poly-time: the parse is linear, satisfiability of a 2-variable formula
is O(1). NOT bespoke: it is the function every banked rung, cover, and lift in
the record is certified against.

### R.0.4 The concrete certification task spec (the falsifier's exact form)

Instance: (z, x), z, x in {0,1}^n, with z in f_n^{-1}(1) (checked at S1).
Domain: D = {z} u {y in {0,1}^n : f_n(y) != f_n(z)}  (f_n(z) = 1, so
D = {z} u f_n^{-1}(0) — the accept anchor plus every 0-labeled and F-class
point).
Spec on D: accept iff input = z; reject iff f_n(input) != f_n(z).
YES side: there exists a certifier (cube) of size <= s(n) = 8 meeting the spec
on D, i.e. a cube C with z in C and C containing no point of D \ {z}.
NO side: no such cube exists.

Registered lemma L0 (the certifier normal form, with proof): a cube C with
z in C avoids every D-reject point iff its fixed-position set hits every
difference set diff(y) = {i : y_i != z_i} over y in D-rejects. Hence
certifiers of size <= 8 exist iff the minimum hitting set (min-hit) of the
difference-set family is <= 8. PROOF: a cube containing z is determined by its
fixed set S (it equals {y : y|_S = z|_S}); it contains y iff S is disjoint from
diff(y); it avoids all D-rejects iff S hits every diff-set. The cheapest
certifier is the maximal such cube; multi-cube DNFs never help (every term must
avoid D-rejects, and one term containing z suffices — registered lemma L1,
verified empirically by direct cube enumeration at S2).

### R.0.5 The toy census (enumerated in the registration, the S3 denominator)

The toy's NP problem: TOY-SAT — VToy(phi, w) = 1 iff phi is a decodable string,
T := decode(phi) is a formula, and T(w) = 1 (w in {0,1}^2, the satisfying
assignment — the toy's own SAT-analog: the corpus's decode layer IS the toy's
formula language).

The census: ALL (phi, w) pairs with phi of width 8 and width 10 (complete
2^8 and 2^10 string enumerations, classified by the banked instrument) and
w ranging over T's satisfying assignments. The corpus's own banked certified
points (A12_ON's 18 width-10 points, Campaign B's 9-point F-free support) are
inside this enumeration — the overlap is verified and reported (they are
decodable-SAT width-10 strings by definition). The census is COMPLETE: no
cherry-picking; it is the denominator of every S3 check.

## R.1 THE CONSTRUCTION E — mechanism (c2) composed with (a), under constraint (d)

E(phi, w), deterministic:
  1. T := decode(phi). If phi is not decodable, T is not a formula, or
     T(w) != 1: ABORT (out of contract — no result recorded).
  2. THE REMAKE (mechanism (d), Fig 10 :276 — remake, not carry): the instance
     is rebuilt with w's assignment wired in as constraints — the
     self-reduction's restriction leaf (mechanism (a)'s laminar tree, bottom
     node): z_head := enc( (T AND C_{a1}) AND C_{a2} ), where C_{a} is the unit
     constraint (var = a) in the toy's own prefix code (enc = the declared
     canonical encoder, R.2). w's two bits are BOTH load-bearing: they are
     syntactic constants of the decoded formula. E does NOT carry phi across
     unmodified (any carry-shaped emission is pre-classified Trap-A-bound per
     unbundling §3d).
  3. THE WINDOW: n* := |z_head|. If n* < 10: lift by zero-padding to 10 (the
     corpus's OWN certified lift mechanism — value-invariant, KILLS-verified,
     Campaign B). If n* > 16: OUT OF THE REGISTERED WINDOW — E emits nothing;
     the cell is recorded with its z_head length (the window arithmetic is
     itself census data).
  4. The carrier table: f_{n*} evaluated on all 2^{n*} strings (exhaustive).
  5. THE CONTRASTIVE DIRECTIONS: I = {i in [0,n*) : f_{n*}(z XOR e_i) = 0}.
     Each direction's label is the per-point refutation, and its ANCHOR is a
     fragment of w: the flipped string decodes (or fails to) against the
     w-wired constants — the refutation "w's constraint set contradicts the
     flipped formula" is checked in w's own terms.
  6. If |I| >= s+1 = 9: EMIT (z, x, gamma) with x := z XOR e_{i_1} (the first
     contrastive direction — the pair witness) and gamma := the first 9
     contrastive one-hot points with labels. Else: emit nothing; the cell is
     recorded with |I| (the yield data).
  7. Hash of the emission recorded (falsifier S1 determinism).

## R.2 The declared encoder (the H-ENC step)

enc: formula tree -> prefix string: '00'=false, '010'=var0, '011'=var1,
'10'+t = NOT t, '110'+t1+t2 = AND, '111'+t1+t2 = OR — the exact inverse of the
corpus's parse on canonical trees; decode(enc(T)) = T for every parsed tree
(verified exhaustively over the census's parsed trees).

## R.3 The declared bridge (the S4 statement, written BEFORE the attempt)

The record's own direction (REMAINING_TARGET_WORK §4, verbatim): "M^cert(f) <=
M(f) — certification is easier than computing, so a certification lower bound
implies a circuit lower bound." The toy's bridge, at the declared constants:

  (B1) IDENTITY ENCODE: any DNF computing f_n on all of {0,1}^n meets the
       z-spec on D(z) for every z in f_n^{-1}(1). Proof (declared): on D,
       y = z iff f_n(y) = 1 (f_n(z) = 1; D's other points have f_n = 0); the
       computing DNF outputs f_n(y), so on D it accepts exactly {z}. Encode
       step: none (the spec is f_n's own restriction). Decode step: none.
  (B2) CERTIFIED EMBEDDING (H-TRANS/H-CONSTR/H-UNIF): a DNF with L total
       literals embeds into a circuit of size <= L, uniformly in n (each term:
       |term|-1 AND gates; the OR-tree: t-1 gates; literals are free wires,
       NOTs free). Hence "no DNF with L <= B computes f_n" implies "no circuit
       of size <= B computes f_n".
  (B3) THE LOAD-BEARING DIRECTION (the record's sentence at toy scale): the
       emitted NO instance (no cube of <= 8 literals certifies the z-spec on D)
       implies, by B1's contrapositive, that no DNF with <= 8 literals computes
       f_n on {0,1}^n, hence by B2 that no circuit of size <= 8 computes f_n —
       the emitted NO instance WITNESSES the toy's fixed lower bound for the
       corpus's own carrier at s' = 8 = poly(s), the same fixed-polynomial
       shape the target names. The emitted instances' hardness is therefore
       load-bearing (not manufactured): their NO sides sit downstream of the
       corpus's certified floors (minDNF(16) >= 25 — the banked run-859 cell —
       which exceeds the emitted constant 8 with room to spare), and their
       YES sides would collapse the carrier's hardness at the embedding
       constant. The S4 letter's contraposed form is exactly B3.

  H-steps declared: H-ENC — the instance carries (z, x) as raw strings; the
  carrier is the problem's FIXED function (the corpus's own f_n, part of the
  problem definition, not instance-manufactured); H-TRANS — B2's embedding with
  the constant 1x on DNF total literals; H-UNIF — the embedding is uniform in
  n; H-CONSTR — NOTs free, literals unit-cost, term/OR accounting as in B2.

## R.4 The declared success/trap mapping (the falsifier's §7, operationalized)

  SUCCESS iff S1-S4 all hold on the emitted family (checked exhaustively).
  S2-failure (P's verdict disagrees with the exhaustive certifier search on any
    emitted instance, in either direction) -> TRAP A at the named step, the
    offending cell and certifier recorded (the antichecker kill-data
    discipline: what killed it is data).
  S3-failure (<= 1 distinct carrier per length, or the carrier a function of n
    alone, or the different-w responsiveness check failing) -> TRAP B, with the
    step where w's fingerprint is lost named.
  S4-failure (the bridge does not close as declared; a bespoke spec) -> TRAP C.
  Zero emissions across the complete census -> the composition's certificate
    threshold starved: banked as the measured yield data with the firing step
    named (the threshold step), classified against the traps with the reason
    stated — the honest classification is part of the deliverable.

## R.5 The banked lemmas P invokes (declared, never re-expanded by P)

  L0 (normal form, R.0.4) and L2 (the mass lemma): k >= s+1 one-hot
  D-rejects with distinct directions imply every certifying cube has >= s+1
  literals > s(n): PROOF: a cube containing z that avoids z XOR e_{i} must fix
  bit i (else it contains both); k distinct directions force k fixed
  positions. This is the Q7-tight cover shape (the one-hot masks are exactly
  Q7's banked cover witnesses) on the reject side — the corpus's certified
  cover currency, routed through w by the remake.

## R.6 Declared honesty scopes (stated BEFORE the attempt, not after)

  (i) The contrastive directions may lean on F-class flips (label 0 by
      convention). The corpus's O5 lesson (the F-class is NECESSARY for the
      s=5 killing at n=8; Campaign B's F-free sources are the strong form)
      applies: the attempt reports the F-free-restricted contrastive counts
      (flips whose labels come from REAL decodable-UNSAT formulas) alongside
      the full counts.
  (ii) The toy's per-point label checks are poly ONLY because the toy's
      formula layer is 2-variable (the corpus's own decode). At real scale the
      same check is coNP-flavored — this is the toy-to-real gap, named here
      and carried to the bridge spec (record §5.6), not hidden.
  (iii) The emitted NO instances witness a weaker constant (8) than the
      corpus's banked floors (>= 25 at n=16): the experiment's content is the
      REDUCTION'S SHAPE (witness-forward, input-dependent, NP-verifiable), not
      new hardness. The filters remain filters.
  (iv) The window arithmetic is declared: the leaf-remake's length is
      6 + |enc(T)| + |C_{a1}| + |C_{a2}| with |C_a| in {3,5}; inside n <= 16
      this admits only small T and both a_i = 1 — the census will show the
      emitted family's thinness if it obtains. This is declared here so the
      outcome cannot be mistaken for a surprise.

## R.7 The registration's freeze

Everything in R.0-R.6 is declared BEFORE the attempt runs. The Python ground
truth (scripts/wf_experiment.py) implements R.0-R.5 verbatim; the registration
JSON (wf_registration.json) is banked before the attempt phase executes. No
declaration in this file may be revised after the attempt's census is seen;
any revision restarts the run with a NEW registration (falsifier §7).

---

# PART II — THE FIRST ATTEMPT'S LOG (banked after the run)

Instruments: `scripts/wf_experiment.py` (the registration's verbatim
implementation) -> `wf_registration.json` (Phase 0, frozen first),
`wf_attempt1_out.json`, `wf_attempt1_py.log`. The falsifier's S1-S4 clauses
were evaluated live at every construction step; violations logged the moment
they fired. NO LEAN BUILD. NO P VS NP CLAIM.

## The implementation bugs (caught before banking, per the corpus's norm)

The first run's log is kept as `wf_attempt1_py_bug1.log` /
`wf_attempt1_out_bug1.json`. Its audit caught two bugs, both in the
IMPLEMENTATION of the frozen registration, not in the registration:

1. INDEXING MIX: the contrastive directions were computed over integer-bit
   positions while P's label checks ran over string positions — the mixed
   convention produced 80 false "Trap A kill-data (vice versa)" cells (P=0
   against a true NO side). The kill-data of the buggy run is itself the
   evidence: the "P2 label failed" cells were exactly the cells that, after
   the fix, emit with P=1 and an exhaustive NO-side receipt.
2. ENCODER SEMANTICS: the x_2 constraint used var-0's codeword ('010'),
   violating the declared R.2 (decode(enc(T)) = T). Fixed to the declared
   inverse-encoder ('011' / '10011').

Both fixes implement the registration as declared; the registration itself was
not revised after any census was seen (falsifier §7's freeze honored).

## The census (the denominator, complete — no cherry-picking)

- Width 8: 105 decodable-SAT strings, 244 (phi, w) pairs.
- Width 10: 468 decodable-SAT strings, 1104 (phi, w) pairs. Total 1348 pairs.
- The corpus's own banked certified points (A12_ON's 18 + Campaign B's
  9-point F-free support) all found in the census: 27/27 — the census
  CONTAINS the banked A-sets' ON sides.
- Encoder round-trip (decode(enc(T)) = T over every parsed census tree): 0
  failures.

## The construction's yield (R.1, verbatim)

- In-window emittable cells (|z_head| in [10,16]): 400.
- EMITTED: 80 — all with carrier z = `1101101000010011`, n* = 16, w = (1,1):
  the leaf-remake of T = NOT-false (the constant-true formula) with w's bits
  wired as the unit constraints x_1 = 1, x_2 = 1. Per-emission: |I| = 9 (the
  mass threshold met EXACTLY — the Q7-tight signature), F-free contrastive
  directions: 4, min-hit = 9, P = 1, NO side = 1.
- ZERO-YIELD: 320 — the x_1-leaf and x_2-leaf remakes (both at n* = 15):
  |I| in {6, 7} < 9, AND min-hit = 8 — a size-8 certifier cube exists (the
  NO side is FALSE on those cells; the certificate form's failure AGREES with
  the NO side's falsity). COMPLETENESS-GAP CELLS (NO side true, certificate
  incomplete): 0 — over the entire in-window census, |I| >= 9 iff min-hit
  >= 9: the one-hot certificate form is EXACTLY as strong as the NO side at
  toy scale.
- OUT-OF-WINDOW: 948 (z_head lengths 17-26; every w-diverse pair — w
  containing a 0-bit — is here; see the classification).

## The falsifier's clauses, as they fired live

- S1 (well-formedness): PASS. f poly-time from the instance (the parse is
  linear; 2-var satisfiability O(1)); |z|, |x|, |gamma| <= poly(|phi|); x in D
  with f(x) != f(z) checked per emission (P4); E deterministic — the remake
  re-run hash-stable: True.
- S2 (NO-side NP-verifiability, the no-forall-re-expansion clause): PASS on
  the emitted family, checked BOTH directions. P never enumerates certifiers
  (local checks only: 10 carrier evaluations + bit checks). The exhaustive
  budget instrument: for EVERY emitted instance, ALL 39,203 z-containing
  fixed-sets (every certifier cube, by lemma L0) enumerated — minimum
  certifier size found: NONE within 8 literals (min-hit = 9 > s = 8). No
  P=1/NO-side mismatch anywhere; no completeness gap anywhere in the census.
- S3 (input-dependence, the anti-Trap-B clause): FAIL on the emitted family.
  (a) Per-length carriers: the family occupies ONE length (16) with ONE
  distinct carrier (1 <= 1 — the clause's letter fires).
  (b) The different-w emit-difference check: NOT RUNNABLE on the family — all
  80 emissions carry w = (1,1).
  (c) The construction-level responsiveness (the advice-test, run over the
  census per the registration's declared mapping): 465,142 / 465,142
  different-w same-|phi| pairs yield DIFFERENT carrier z — the construction
  is NOT advice-generated; the fingerprint is in the remake (both w-bits are
  syntactic constants of the decoded formula).
  (d) The carrier is not a function of n alone (census level: z varies with
  (phi, w) at every phi-width).
- S4 (load-bearing, the declared bridge): PASS as declared. B1 (identity)
  structural; B2 (the certified embedding, H-TRANS/H-UNIF/H-CONSTR declared);
  B3 (the record's own direction — "a certification lower bound implies a
  circuit lower bound", REMAINING_TARGET_WORK §4 — at toy scale): every
  emitted NO instance witnesses "no DNF with <= 8 literals computes f_16",
  hence no circuit of size <= 8 — downstream-consistent with the banked floor
  minDNF(16) >= 25 (run 859). The spec is the falsifier's own form,
  unweakened; the carrier is the corpus's own f_n — no bespoke manufacture.

## The kill-data (what killed the family-composition, per the antichecker
## discipline — what killed it is data)

The window arithmetic at the emission step (R.1 step 3). The leaf-remake's
length is 6 + |enc(T)| + |C_{a1}| + |C_{a2}| with |C_a| = 3 for a witness bit
of 1 and 5 for a bit of 0 (the toy's prefix code prices NOT-constraints at 5
bits). Inside the certified window (n <= 16):

  6 + |enc(T)| + |C1| + |C2| <= 16 with |enc(T)| >= 3 (the toy's thinnest
  satisfiable formula) forces |C1| = |C2| = 3, i.e. w = (1, 1).

EVERY w-diverse census pair (w containing a 0-bit: 948 pairs plus all w=(1,0),
(0,1), (0,0) pairs of small-T formulas) has remake-length 17-26 — outside the
window — so the emitted family carries NO w-variation. The surviving cells
are further thinned by the mass threshold: the x_1/x_2 leaf-remakes (which DO
fit at w=(1,1)) are satisfiability-robust under single-bit flips (their
lean encodings re-parse to satisfiable formulas: |I| = 6/7, min-hit = 8 — a
size-8 cube certifies them), and only the redundant ¬false-leaf encoding is
f-fragile enough to host the killing (|I| = 9, min-hit = 9 — TIGHT).

A positive structural datum banked alongside: the carrier's one-hot cover
number on the emitted family is EXACTLY s+1 = 9, TIGHT — the corpus's own
tightness law (Q7: cover(A_s) = s+1) replicated at the falsifier's promise
form; and the certificate form is COMPLETE over the census (|I| >= 9 iff
min-hit >= 9, zero gap cells).

---

# PART III — THE OUTCOME CLASSIFICATION

## VERDICT: TRAP B — the forall did NOT return (S2 clean), the spec was NOT
## weakened (S4 clean) — the FAMILY-COMPOSITION clause (S3) failed at a
## named step: THE WINDOW-ARITHMETIC STEP OF THE EMISSION.

Firing step (named precisely, per the falsifier's requirement): R.1 step 3
of the registered construction — the window check `10 <= |z_head| <= 16`.
The w-fingerprint is IN the carrier (the remake wires both witness bits as
syntactic constants; the construction-level responsiveness is 465142/465142)
— what is lost is the FAMILY's w-diversity: the certified window's capacity
(16 bits) minus the toy's prefix-language pricing of a 0-witness-bit
constraint (5 bits) admits only w = (1,1) through any w-injecting leaf-remake.

## The honest classification, letter versus mechanism

By the falsifier's LETTER (S3's census shows <= 1 distinct carrier per
length; the different-w check unrunnable on the emitted family): TRAP B.
By the trap's named MECHANISM (the O2P obliviousness — "the length-n
instances are all functions of n alone"; the P/poly return): the mechanism
did NOT fire — the carrier is a function of (T, w), not of n alone; the
construction responds to w perfectly; the O2P precedent's obliviousness is
the WITNESS-INPUT's absence, and here the witness-input is present in every
carrier and merely UNIFORM across the family. The distinction is banked so
the next registration can aim at the true residue.

## The formalizable obstruction datum (the landing's theorem-shaped output)

  Inside the certified window (n <= 16, s <= 8, Campaign B's window), the
  toy's prefix language prices a 0-witness-bit's unit constraint at 5 bits
  and a 1-witness-bit's at 3; any leaf-remake that injects BOTH witness bits
  into the carrier therefore has length >= 6 + 3 + 3 + 3 = 15 and admits
  only w = (1,1) within 16 bits. Hence, on this route, the witness-forward
  emitted family CANNOT carry witness-diversity at the registered window:
  S3's family clause is unmeetable by every both-bits w-injecting leaf
  construction — the window arithmetic, not the extraction mechanism, is
  the binding constraint.

## What the attempt POSITIVELY banked (the c2-composition's working parts)

1. The killing COMPOSES: pair witness + one-hot antichecker cover through w,
   at the falsifier's own single-z promise spec, with the mass lemma doing
   the forall-absorption — S1, S2, S4 all PASS on the emitted family, and the
   killing is Q7-TIGHT (cover = s+1 = 9, exact).
2. The certificate form is COMPLETE at toy scale: |I| >= 9 iff min-hit >= 9
   over the whole in-window census (zero completeness-gap cells) — the
   antichecker cover through w loses nothing to the NO side.
3. The remake-not-carry constraint (mechanism (d)) is what produced the
   working parts: the instance is rebuilt with w wired in (Fig 10 :276), and
   every S-clause that passed, passed BECAUSE of the wiring (the labels'
   w-anchors, the carrier's w-shape, the determinism).
4. The encoding-sensitivity datum: the SAME semantic carrier formula
   (x_1 AND x_2) at a lean encoding (the x_1/x_2 leaf-remakes) is
   satisfiability-robust (min-hit = 8: a certifier exists) while the
   redundant ¬false-leaf encoding is f-fragile (min-hit = 9: TIGHT killing)
   — the carrier's local hardness structure is a function of the PADDING
   SHAPE, the corpus's padded-SAT function behaving exactly as its name says.

## The residue, named for the next registration (not run here — the (b)-escape
## is the staging's next step, only if needed)

The single failing clause is the family-composition at the window. The two
escapes the banked order names: (i) a leaner w-injecting remake that fits
w-diverse pairs inside 16 bits (the constraint-encoding cost is the target:
a 0-bit constraint at 5 bits is the priced obstacle), or (ii) mechanism (b)'s
instance-local escape (w-indexed avoidance), S2-tested on the structured
sub-family. The falsifier's restart rule applies: any new construction is a
NEW registration, banked before its run.

## Cost and reversal

Cost if this Trap B landing is wrong to bank as the route's failure: one
session's toy work, fully reversible, banked as census data — the trap
taxonomy makes even this failure a landing (Fig 12 :529 executed). Reversed
by: a checker receipt for a w-diverse witness-forward family passing S1-S4
inside the certified window (the record's standard reverser), or a corpus
result re-pricing the 0-bit constraint's encoding cost (alpha(n,s)-shaped:
the F-free-reach pattern).

Run artifacts: `wf_registration.json` (frozen first), `wf_attempt1_out.json`,
`wf_attempt1_py.log`, the buggy first run kept as `wf_attempt1_py_bug1.log` /
`wf_attempt1_out_bug1.json`. NO P=NP OR P!=NP CLAIM — the reduction's SHAPE
landed its toy-scale data; the filters remain filters. Circle.
