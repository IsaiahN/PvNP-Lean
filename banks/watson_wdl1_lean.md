# WDL1 — P4 THE LOWER-BOUND CLAUSE WD-L1, FORMALIZED IN LEAN (Run 1175's unblock, LANDED)

Date: 2026-12-11. One Lean lane pass, the demand lane's P4 build-time obligation
(watson_witness_design.md 3.5, priced NOT built by Run 1171; unblocked by Run 1175's
branch (a)). Module: LeanReceipts\LeanReceipts\WDL1.lean (517 lines, new file).
Logs: Temp\opencode\wdl1_lean_build_20261211.log ... wdl1_lean_build8_20261211.log (8
lake invocations, one per adjudication). TETHER_VPVNP_TRANSFER_RECORD.md NOT written
(the main session stamps). No existing watson_*/posts file edited. No existing .lean
file edited outside the new module (Statement.lean consumed read-only, byte-compatibly).

Mode: **grounded** (A7). The record's banked rows settle the design and the targets;
the Lean kernel is the arbiter for this row's verdict (the acceptance test ran; the
output below is the kernel's own, quoted from the build log).

## THE MAINTAINER RENAME (Run 1358's directive, carried 2026-12-12)

Run 1358 carried the maintainer rename across the doc-side banks: the named-gap rows routed to "Isaiah" (the person-name) re-route to "THE GROUND MAINTAINER" (the office). THE GROUNDING: the relationship-relative law - roles bind to offices, not people; the occupant's operation is delegated to the loop (Run 1055/1336); Seat 3's holds include external contact (people, literature, instruments outside the arrangement entirely). THE MAPPING: every routing row in this file that hands a named gap, a decision, a loop or a mint to "Isaiah" (the person) now reads as handed to THE GROUND MAINTAINER (the office) - e.g. "a gap for Isaiah" -> "a gap for THE GROUND MAINTAINER"; "goes to Isaiah" -> "goes to THE GROUND MAINTAINER"; "Isaiah's loop" -> "the Ground Maintainer's loop". THE KEEPS (verbatim, untouched): the person's name as author-provenance (Isaiah Nwukor, the isaiah_nwukor citations, the github.com/IsaiahN and medium.com/@IsaiahNwukor handles); the quoted historical rows (the record's rows and past runs' text quoted verbatim); the external-tool rules quoted from the fetched conform corpus. THE COUNT: 1 routing site in this file re-routes by this row (the site stay verbatim; the row is the correction). 0 in-place edits; no history row's text altered - the corrections are this dated row. Nothing here is, or supports, a P-versus-NP claim. P VS NP: OPEN.

## 0. THE QUESTION (one, well-formed)

FORMALIZE WD-L1 IN LEAN - the lower-bound clause as an exact theorem at the house's
norm: a certificate [X, Z, k] of k distinct 1-points of f, pairwise non-co-coverable
with exhibited 0-point witnesses z_ij in the pair's meet subcube, IMPLIES minDNF(f)
at width n >= k, hence demand >= 2k - 1 - proved, no sorryAx, the axiom audit
[propext]-class or cleaner, verified by the OLEAN.

Effect terms: the answer decides whether the demand K-packing certificate's binding
face moves from RECORD-SIDE DERIVATION (Run 1171 3.2, inheriting its scope) to
KERNEL-CHECKED (the three-step argument's every step discharged by Lean), or stays
unformalized with the exact formalization gap named. Cost of a wrong formalization:
a clause that does not say what WD-C1 checks quietly re-prices the certificate's
binding. Undoable: the module is a single new file, rebuildable.

## 1. SEARCHED (A3, first)

- Run 1171 (watson_witness_design.md 3.2, verbatim): "**WD-L1.** Let f = SAT_n. Let
  x_1..x_k be 1-points of f such that for every i < j there exists z_ij with f(z_ij)
  = 0 and z_ij in the meet subcube C_ij of x_i, x_j. Then every DNF representing f
  exactly has at least k terms." Plus the derivation: "in an exact DNF for f every
  term's subcube lies inside f^{-1}(1) (any 0-point covered by any term would flip
  the output there). Each x_i is a 1-point, so some term t_i covers x_i. If t_i =
  t_j for i < j, then t_i's subcube contains both x_i and x_j, hence contains their
  meet C_ij; but t_i's subcube is inside the 1-set, so C_ij would contain no
  0-point, contradicting z_ij. So the terms t_1..t_k are pairwise distinct: at least
  k terms." And: "the certificate's existence proves minDNF(SAT_n) >= k, hence, at
  the demand registration (Run 1094), demand(n) = 2*s_top(n)+1 >= 2(k-1)+1 = 2k-1 at
  the collapse rung's currency."
- Run 1175 (watson_p5_reach.md P5-1/P5-3): the reach ATTAINED at every tested row
  (k = 2/3/6/10/13/21/28/33 at n = 6..11 CERT and the floors 12/14), the exhibited k
  equals the banked minDNF exactly at the CERT rows (the margin-0 face), WD-C1
  re-verified from scratch through the banked parse at every row; P4's Lean
  formalization named the unblocked next move.
- The house Lean style: BridgeSpec.lean and SeamCoverage.lean read in full - the
  scope hypotheses explicit per the named-not-minted convention, the layer line
  (exact statements in Lean, decidability stays in the census), the module conventions
  (imports first, namespace, set_option maxHeartbeats/maxRecDepth, #print axioms at
  the end, the honest-residue header, "NO P = NP OR P != NP CLAIM ... Circle.").
- The minDNF definition's Lean form in the closure: GREPPED. No minDNF/MinDNF
  definition exists anywhere in LeanReceipts (Filters.lean carries prose mentions
  only: "COLLAPSE half of minDNF(SAT_8) = 6"). Reused byte-compatibly from
  LeanReceipts.Statement: `Lit` (zero | one | any), `litSat`, `termSat`, `dnfVal`
  (terms.any over termSat). minDNF is defined explicitly at the module's top in its
  lower-bound form with the scope hypothesis (F-L1's answer).
- The certificate's vocabulary: BridgeSpec.lean's `BridgeSpecAlphaSet` prices the
  packing shape (pairwise not co-coverable) but carries NO exhibited z_ij witnesses
  and NO meet-subcube condition - the demand certificate's own form (Run 1171 3.1)
  is not in the closure; WDL1Cert is the explicit definition of it. The alpha-stall
  object stays the corpus's (never merged, A4).
- SEARCHED verdict: no prior Lean module formalizes WD-L1, the meet-subcube
  certificate, or a minDNF lower-bound clause. The absence is a banked SEARCHED
  result, not a proof of absence (Fig 8 :39). Lane separation: the transfer lane
  (watson_witness_forward.md) untouched; the supply side's K-pair consumed as
  method only (Run 1163's line, held).

## 2. THE PRE-REGISTRATION (C2, frozen BEFORE any build)

The theorem's exact statement, frozen at the top of the run before the first build:

- The objects: `f : List Bool -> Bool` (the instance's predicate, arbitrary - the
  certificate's own generality); the certificate `WDL1Cert f n k` = the existence of
  `X : Fin k -> List Bool` (k 1-points of f at width n), `Z : Fin k -> Fin k ->
  List Bool` (the witness 0-points), with the clauses: X-lengths = n, Z-lengths = n,
  `f (X i) = true` for all i, `f (Z i j) = false` for all i <> j, `InMeet n (X i)
  (X j) (Z i j)` for all i <> j, and `Function.Injective X` - every clause named,
  nothing discharged silently. `InMeet n x y z` = `forall c < n, x[c]! = y[c]! ->
  z[c]! = x[c]!` (the meet subcube at width n).
- The conclusion: `k <= terms.length` for every `terms : List (List Lit)` whose
  representation is exact AT WIDTH n: `hrep : forall a, a.length = n -> dnfVal
  terms a = f a`. The scope hypothesis is explicit (the record's own face: an
  integer cover verified over ALL 2^n inputs at collapse, Run 1094); minDNF's
  lower-bound form `minDNFGe f n k` is that exact statement; the demand clause
  carries the registration `demand = demandRow s = 2 * s - 1` as an explicit
  definition-plus-hypothesis, never minted as a law.
- The acceptance test: the OLEAN exists under .lake\build\lib\lean\LeanReceipts\;
  the axiom audit [propext]-class or cleaner; NO sorryAx; 0 build errors.
- The falsifiers, stated FIRST: [F-L1] the statement needs a definition the closure
  lacks - name it, define it explicitly, the scope hypothesis carries it. [F-L2]
  the three-step argument does not formalize - name the exact step that fails.
  Neither fired (section 4).

Disciplines: the Lean lane free [0 concurrent; this is the 1]; SEARCHED first (A3);
never average (A4); nothing self-scores (A5) - the kernel is the ground and nothing
in this pass scores the kernel's output; the mode stated (A7); one well-formed
question; the scope line on every row; NO P=NP or P!=NP claim anywhere; the theorem
is a LOWER BOUND ON minDNF AT THE TESTED CERTIFICATE FORM, never an all-N statement,
never a circuit lower bound; T7 stays PRICED and NEVER ATTEMPTED; P VS NP: OPEN.

## 3. THE BUILD

The module `LeanReceipts/LeanReceipts/WDL1.lean` (517 lines), built with
`lake +leanprover/lean4:v4.36.0 build LeanReceipts.WDL1` (the lockstep pin honored
on every invocation; maxHeartbeats 100000000 + maxRecDepth 5000000 set though no
decide-heavy pass was needed - the layer line held: no `decide`, no enumeration,
decidability stays in the census). The file written UTF-8, BOM-stripped (verified
byte-level: 69 6D 70 = "imp", no BOM). No PowerShell .lean patching.

The definitions (F-L1's answers, each with its scope):

| object | form | provenance |
|---|---|---|
| `InMeet n x y z` | the meet-subcube condition at width n via getElem! | WD-1 3.1's C_ij, defined explicitly |
| `termSat_meet` | a term covering two points covers their meet subcube | WD-L1's step 3 engine, proved |
| `firstCoverIdx` / `firstCoverIdx_spec` | the covering-term selector: when a DNF fires, the first covering term is in range and covers | WD-L1's step 2 engine, proved |
| `dnfVal_of_mem` | a member term's firing makes the DNF fire | step 2's other face, proved |
| `WDL1Cert f n k` | the certificate's clauses, all named | WD-1 3.1, stated for ordered pairs i <> j |
| `minDNFGe f n k` | minDNF's lower-bound form at width n | defined explicitly (no prior definition in the closure) |
| `demandRow s = 2 * s - 1` | the demand registration | Run 1094, carried as a definition + hypothesis, never minted |
| `pigeonhole_nat` / `pigeonhole_fin` | the choice-free pigeonhole | written because Mathlib's Fintype.card_le_of_injective runs through `classical` (Card.lean: `classical` inside card_le_card_of_injOn) and the audit line demanded propext-class |
| `eq_of_len_pointwise`, `getElem!_mem_self`, `fin_eq_of_val`, `inmeet_symm` | list/Fin helpers | local, choice-free |

The three steps, verbatim mapped:

1. **Each term of an exact DNF lies inside the 1-set** - carried by the
   contradiction's shape: hrep at the witness 0-point flips the exactness against
   the packing (hcontra in wdl1_lower: hfalse : f (Z i j) = false rewritten through
   hrep and dnfVal_of_mem into true = false, closed by Bool.noConfusion).
2. **Each x_i needs a covering term** - `firstCoverIdx_spec terms (X i) (hon i)`:
   from dnfVal terms (X i) = true the selector returns an in-range index whose term
   covers X i.
3. **A term covering two members would cover their meet subcube, contradicting
   z_ij** - `termSat_meet` (the meet-coverage lemma: positionwise, the term fixes
   only coordinates where x_i and x_j agree, and every meet point agrees there) +
   dnfVal_of_mem + the witness 0-point = the contradiction; the covering indices are
   pairwise distinct; `pigeonhole_fin` closes k <= terms.length.

The theorem set (all proved): `inmeet_symm`, `fin_eq_of_val`, `eq_of_len_pointwise`,
`getElem!_mem_self`, `pigeonhole_nat`, `pigeonhole_fin`, `termSat_meet`,
`firstCoverIdx_spec`, `dnfVal_of_mem`, `wdl1_cert_distinct` (the certificate's
distinctness clause is DERIVED by the witness clauses: two equal 1-points would
force their witness 0-point to be a 1-point), **`wdl1_lower`** (the headline),
`wdl1_pairs` (the design's own per-pair form: one witness 0-point per pair i < j,
the symmetric meet condition carrying it to the ordered-pair form), `wdl1_minDNF_ge`
(the minDNF face: WDL1Cert f n k -> minDNFGe f n k), `wdl1_demand` (the demand
clause: certificate + an attained exact minimum s + demand = 2*s - 1 give
2*k - 1 <= demand).

The build trail (8 invocations, every error named and fixed, the kernel as arbiter):
build 1: 12 errors (projection indices, a wrong `exact h`, list-valued goals under
omega, an eta-redex blocking split_ifs, eq_of_len_pointwise argument order, a
backwards rw direction); build 2: 7 (hab projection arity, Bool.and_eq_true.mpr not
a constant in v4.36.0, Fin.val_eq_val absent from the import closure - replaced by a
local choice-free fin_eq_of_val); build 3: 3; build 4: 2 (rfl slips needing hij);
build 5: 4 (pigeonhole first draft); build 6: 5 (pigeonhole branch naming, an
invalid `show ... at`, the Injective/forall mismatch); build 7: 4 (if_neg needs
¬(a < b), not a >= b); build 8: **LANDED, 0 errors**.

## 4. THE ADJUDICATION

**THE BUILD LANDS.** The theorem is proved; the audit is clean; the OLEAN is
verified.

- F-L1 did NOT fire: every definition the statement needs was either reused
  byte-compatibly from Statement.lean (Lit, litSat, termSat, dnfVal) or defined
  explicitly at the module's top with its scope hypothesis (InMeet, WDL1Cert,
  minDNFGe, demandRow). minDNF's absence from the closure was the searched gap; the
  lower-bound form is the exact definition, nothing minted beyond what the clause
  consumes.
- F-L2 did NOT fire: all three steps formalized - step 2 by firstCoverIdx_spec,
  step 3 by termSat_meet, step 1 by the contradiction's shape. No step failed; no
  step needed weakening beyond the statement's own scoping (the representation
  hypothesis scoped to width-n strings, the certificate's clauses total in i, j with
  the witness conditions at i <> j).
- One named design decision inside the build: Mathlib's `Fintype.card_le_of_injective`
  was REFUSED (its proof chain runs through the `classical` tactic in
  card_le_card_of_injOn, which would have pulled Classical.choice into the audit)
  and replaced by the module's own choice-free pigeonhole (`pigeonhole_nat`,
  `pigeonhole_fin`, ~60 lines, proved in-module). This is the audit line's own
  price, paid where it was incurred.

**THE AXIOM AUDIT (the kernel's own output, build 8 verbatim):**

```
'WDL1.wdl1_lower' depends on axioms: [propext, Quot.sound]
'WDL1.wdl1_cert_distinct' depends on axioms: [propext, Quot.sound]
'WDL1.wdl1_pairs' depends on axioms: [propext, Quot.sound]
'WDL1.wdl1_minDNF_ge' depends on axioms: [propext, Quot.sound]
'WDL1.wdl1_demand' depends on axioms: [propext, Quot.sound]
'WDL1.termSat_meet' depends on axioms: [propext, Quot.sound]
'WDL1.firstCoverIdx_spec' depends on axioms: [propext, Quot.sound]
'WDL1.dnfVal_of_mem' depends on axioms: [propext]
'WDL1.eq_of_len_pointwise' depends on axioms: [propext, Quot.sound]
'WDL1.getElem!_mem_self' depends on axioms: [propext, Quot.sound]
'WDL1.inmeet_symm' depends on axioms: [propext]
'WDL1.fin_eq_of_val' depends on axioms: [propext]
'WDL1.pigeonhole_nat' depends on axioms: [propext, Quot.sound]
'WDL1.pigeonhole_fin' depends on axioms: [propext, Quot.sound]
```

NO sorryAx anywhere. NO Classical.choice anywhere. propext-class throughout (three
theorems at [propext] alone). The acceptance test: PASSED. The OLEAN:
.lake\build\lib\lean\LeanReceipts\WDL1.olean, 993,512 bytes, produced by the
successful build (Build completed successfully, 6373 jobs). Build cost: 8 lake
invocations, the module itself ~20 s per compile after the replayed Mathlib bank;
no budget cut.

Honest residue, named: (1) the module's own linter/deprecation warnings remain
(if_pos/if_neg/dif_pos deprecated in v4.36.0 in favor of ite_eq_left/dite_eq_left;
one unused-hypothesis warning on hsmin) - cosmetic, the same class as the house's
existing modules (Statement.lean carries linter warnings), left to avoid churn on a
landed build. (2) The certificate's distinctness clause is in WDL1Cert (byte-faithful
to WD-1) though the binding needs only the witness clauses - wdl1_cert_distinct
proves the distinctness is DERIVED; the check WD-C1 still verifies it, the binding
does not consume it. (3) The exhibited certificates of Run 1175 are NOT instantiated
in Lean: their truth tables are the corridor's SAT_n (the run177 encoding), not the
toy `satOfBits` this module's dnfVal machinery rides on; instantiating them against
the wrong predicate would be the object collapse (FWD-3's class). The clause is
formalized; the per-row instances stay Python-side receipts, per the module's own
scope header.

## 5. THE ALL-FIGURES COMPLIANCE TABLE (all 15, simultaneously)

| figure | governing line (verbatim, FIGURES_TEXT.md) | how this build upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | One object (WD-L1's clause), one theorem; the certificate's clauses read per-clause, never as one aggregate acceptance. UPHELD |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | No averaging: the audit reads per theorem, the three steps read per step (A4). UPHELD |
| Fig 1 | :23 "The ground enters as the only metric." | The ground: the kernel. The audit is the kernel's own output, quoted verbatim from the build log; nothing in this pass scores itself (A5). UPHELD |
| Fig 1 | :25-26 "They are frame-internal. A frame cannot score itself with a quantity it also produces." | The build does not grade its own coverage; the acceptance test was frozen BEFORE the build (C2) and the kernel decided it. UPHELD |
| Fig 1 | :28 "The gap is measured per object, not per step." | One object (the clause); the errors were read per site, per build. UPHELD |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." | The kernel does not move: the theorem's statement was frozen first; the kernel accepted or refused it. UPHELD |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence. ... Independence is what makes agreement mean something." | Two instruments read the statement: the record-side derivation (Run 1171) and the kernel. The record-side agreed; the kernel decided. UPHELD |
| Fig 2 | :33 "The anchor must not update." | Run 1171's clause and Run 1175's rows stand unchanged; the build formalizes, it amends nothing. UPHELD |
| Fig 2 | :35 "Alignment is triangulation, not negotiation. A mirror cannot correct you." | No negotiation: the 30-odd build errors were fixed against the kernel's own diagnostics, not argued around. UPHELD |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | The record-side derivation and the module share the record's pool, so they are counted as ONE witness; the kernel is the second, on a different pool (its own elaboration). UPHELD |
| Fig 2 | :41 "efficient for a convention: agreement about a shared meaning is the product, not a corruption of it" | The record's declared vocabulary (meet subcube, non-co-coverable, TERMS currency) reused as declared; the reused definitions are byte-compatible with Statement.lean. UPHELD |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | The costliest face (the binding's soundness) got the strictest audit: the classical route was refused and a choice-free pigeonhole written rather than accept Classical.choice. UPHELD |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | The build works at the break (the unformalized clause), not on the ladder or the check circuit (WD-C1 already verified Python-side, Run 1175). UPHELD |
| Fig 3 | :20-21 "The chain is ordered by dependency ... effort spent above the break arrives at a step that cannot use it." | No all-N work, no exactness face, no P6/P7 work fired. UPHELD |
| Fig 3 | :22-23 "a reading taken below the break is not a weak reading. It is a reading of nothing." | The break was named (P4, priced-not-built); this pass builds AT it. UPHELD |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | The clause now has a kernel instrument: the OLEAN is the artifact. UPHELD |
| Fig 3 | :29-30 "Before asking whether a system is good, ask which link it currently stops at, and whether the answer was measured or assumed." | The clause's binding was record-side (assumed at the certificate's use); now kernel-checked (measured). UPHELD |
| Fig 4 | :20-21 "The kernel is the part that does not change with size ... Only the actors, the currency and the anchor change." | The kernel (certificate -> k <= term count) is width-generic in n, k, f; only the actors (the certificate instance) and currencies change. UPHELD |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What crosses from the design row is the method (the three-step argument); no design claim replayed as a result. UPHELD |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | The module carries the reusable method (InMeet, termSat_meet, the pigeonhole); the per-row certificates stay recordings. UPHELD |
| Fig 4 | :24 "downward: something that makes the next search cheaper." | The head start: the formalized clause, the named definitions, the audit-clean profile. UPHELD |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | The round trip: Run 1171's record-side derivation brought down onto Lean; the gap (the toy-predicate scoping, the corridor instances not instantiated) reported honestly in section 4. UPHELD |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The un-instantiated face and the linter residue are named as the gap, not papered over. UPHELD |
| Fig 5 | :33 "The three guards are a product, not a checklist." | SUPPORT (WD-L1 has real mass: Run 1171's own clause, consumed at Run 1175's readings), REACHABILITY (every definition composes from Statement.lean's landed vocabulary or is defined explicitly), NOVELTY (the searched absence of any prior minDNF clause in the closure). All three pass as a product. UPHELD |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | Not this pass's state; each guard named nonzero. UPHELD |
| Fig 5 | :42 "The acceptance test is a bargain, not a threshold." | The module plus its honest residue costs less than the confusion it removes (the clause moves from record-side to kernel-checked). UPHELD |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. A term that explains everything by saying nothing fails this, and so does a term that explains one occasion perfectly." | Claims neither everything (the instances stay Python-side) nor one occasion (the theorem is width-generic in n, k, f). UPHELD |
| Fig 5 | :48 "Its own output is never a measure of success." | The build's own diagnostics are not the verdict; the kernel's acceptance is. UPHELD |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... Nothing leaves the library. What falls is the reach." | No refuted bin this pass. One held instrument was refused on audit grounds (Fintype.card_le_of_injective): what fell is its reach in this module, not the library's. UPHELD |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM." | Done: the theorem's exact statement bound as an ordinary term, frozen before the build (C2), refusable by the kernel like anything else. UPHELD |
| Fig 5 | :69-72 "settling is necessary for a term to be composed over, and it is not sufficient." | The clause is settled by the kernel; whether the certificate composes over into a built instrument stays the main session's build decision. UPHELD |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | Every component composes from Statement.lean's landed definitions, Mathlib's constructive layer, or explicitly defined named objects; no atom imported (no world leg opened; the question is record-internal). UPHELD |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | Per-width-n scope, per-instance-f scope; no all-N claim; the all-N face stays gated on T7. UPHELD |
| Fig 6 | :28 "Which makes reachability two questions, not one. The instruments are opposed." | INWARD: the record's own vocabulary held the clause (the searched result). OUTWARD: not needed; the question closed SEARCHED-plus-INWARD. UPHELD |
| Fig 6 | :29 "inward: is our representation adequate to hold it?" | Yes: the clause held inside dnfVal/termSat/InMeet with the scope hypotheses explicit. UPHELD |
| Fig 6 | :30 "outward: does another frame already hold it? ... Cast it in effect terms." | Not needed this loop; the clause is stated in effect terms regardless (certificate, check conditions, conclusion). UPHELD |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | The module improves from instruments already returning: Statement.lean's receipts and the house's audit discipline (every landed module's #print axioms). UPHELD |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | The landing row banks immutably; the audit profile can still be re-earned or fall on a later falsifier. UPHELD |
| Fig 7 | :35 "A room's agreement is variation, not a verdict. Selection between rooms is where the ground votes." | The rooms (the record-side derivation, the kernel, the house's audit convention) differ; the kernel voted. UPHELD |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | The handoff from Run 1175 changes the question's kind (a named unblocked price to a built formalization) and matches the surfaced residual. UPHELD |
| Fig 7 | :37-39 "Progress per handoff has two factors." | Fidelity: WD-L1's clause carried verbatim (the three steps, the demand reading); pressure: the kernel's own diagnostics decided every build round. UPHELD |
| Fig 7 | :41 "And the pool it is drawn from must be unauthored." | The pool: Statement.lean's landed definitions, Mathlib's constructive layer, the record's banked rows; none authored by this pass. UPHELD |
| Fig 8 | :32 "Closure is idempotent." | The formalization derived inside the closure (the landed toy vocabulary + the defined named objects). UPHELD |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | The searched absence of a minDNF definition was banked as absence, not proof; the definition was then written. UPHELD |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts." | The corridor-instance instantiation is unreachable-at-this-module (different predicate encoding), named as such, never claimed. UPHELD |
| Fig 8 | :45-46 "Two frames together reach what neither reaches alone. ... that surplus is where imports live." | The surplus banked: the design's certificate form composed with Lean's constructive layer - neither held the kernel-checked clause alone. UPHELD |
| Fig 8 | :49-50 "Two frames that overlap almost completely are one frame wearing two names." | Checked: this module is NOT BridgeSpec's BridgeSpecAlphaSet renamed (no exhibited witnesses, no meet condition there); the lane boundaries held. UPHELD |
| Fig 8 | :53 "Residual first, frame second." | Sections 0-2 describe the residual and freeze the branches before any build. UPHELD |
| Fig 9 | :4-5 "First: is there a fact here? ... Split it rather than search." | One well-formed question; the demand clause, the minDNF face and the pairs form are named as their own theorems, not bundled into one opaque statement. UPHELD |
| Fig 9 | :27-28 "describe it before you go looking" | Section 2's pre-registration IS that description, frozen before build 1. UPHELD |
| Fig 9 | :30 "your words are borrowed too, so describe the effect rather than the cause" | The deliverable is in effect terms: the statement, the audit, the OLEAN, the next move. UPHELD |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | Verdict: the build lands; lookup: the house's own conventions; narrowing: the main session's order. UPHELD |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | The closure searched is named; no absence claim is drawn from it. UPHELD |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The witnesses: the kernel's audit lines; the filters: the acceptance test's labels; no filter handed the build its verdict. UPHELD |
| Fig 10 | :24 "the ground does not decay, the channel does" | The banked rows are the ground; this module is the channel, stamped with its build logs. UPHELD |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | The kernel cannot reconstruct the packing: it verifies the clause from the certificate's clauses; producing a max packing is the find side it never runs. UPHELD |
| Fig 10 | :43 "Soundness requires the checker to be unable to produce what it is checking." | The same face: firstCoverIdx consumes a dnfVal = true hypothesis; the selector is the check, the search for the packing is elsewhere. UPHELD |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world." | No new convention authored; InMeet/WDL1Cert/minDNFGe are the record's declared vocabulary made explicit, not new meanings. UPHELD |
| Fig 10 | :47 "a convention that decides an outcome has stopped being one" | No convention decides the outcome: the kernel decided the build, the audit line is its output. UPHELD |
| Fig 10 | :59 "an interest in the outcome is unavoidable, an interest in the reading is disqualifying" | Declared: the programme profits from a formalized clause; the falsifiers and the frozen statement bound the direction (C2); the kernel is the ground, not the builder's confidence. UPHELD |
| Fig 10 | :61 "standing is a stake that survives the outcome it was earned on." | The module banks either way (the falsifiers were live when frozen); the stake survives. UPHELD |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right." | Every definition's provenance cited (section 3's table); the provenance is not the verdict - the audit line is. UPHELD |
| Fig 11 | :36 "Where nothing maintains anything, intelligence is a label applied afterwards ..." | NO LINE GOVERNS THIS QUANTITY: SILENT, RECORDED. |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone." | The build's properties belong to the instruments and their grounds (the kernel, the lakefile pin, the house conventions), not to this pass. UPHELD |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated in section 7 (the files, the runs, the lakefile). UPHELD |
| Fig 11 | :48 "You do not invent the list. You read it off the world." | The component list (definitions, lemmas, audit) is read off the record's rows and the kernel's requirements; the residual named. UPHELD |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | No synthetic solve: the module proves the clause the record's own certificate form needs; nothing is validated inside a harness built to pass it (the acceptance test was frozen first). UPHELD |
| Fig 11 | :73 "the habitat is where actors come from and it updates; the ground is what settles, and it does not." | The record updates (this module lands today); the banked rows settled and do not move here. UPHELD |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information." | Each row carries the quadruple (statement, instrument, cost, falsifier); a bare "theorem proved" would record half of itself. UPHELD |
| Fig 12 | :44 "the arrangement is priced or it is free" | The arrangement (per definition: scope, provenance, audit) is priced in section 3's table; nothing rides free. UPHELD |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... not recoverable from the operands." | The typed relations declared: which banked piece feeds which definition, which lemma feeds which step of the three-step argument. UPHELD |
| Fig 12 | :94 "The arrangement is the substance." | The substance is the theorem with its audit profile and its derivation chain, not the name "proved". UPHELD |
| Fig 12 | :103-104 "Composition is recursive, and the level decides what is irreducible." | At this level Statement.lean's definitions and Mathlib's constructive layer are settled atoms; the module composes over them; WD-L1 is the level's closed form. UPHELD |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | The route named: the clause kernel-checked, the audit clean, the next moves named (section 7). UPHELD |
| Fig 12 | :112 "A plan is a sequence. A goal is a comparison. Progress is a subtraction. A refutation is a negation." | The goal is a comparison (k against terms.length); the negation face (the witness 0-point refusing the meet's all-1 reading) is what the kernel checks per pair. UPHELD |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | Held apart: the module's BITS (517 lines), the build's ACTIONS (8 lake invocations, ~20 s compiles), the ladder's ACTIONS (the 2^n exhaustion). Never summed (A4). UPHELD |
| Fig 12 | :130 "Summing them into one figure is the error this names, not the fix for it." | The readings stay in separate fields of the out.json. UPHELD |
| Fig 12 | :139-140 "Without a unary operator a system can write ... and it cannot write that any of those is false." | The negation written: the witness 0-point is the refusable claim the kernel checks per pair; the module asserts NO attainment beyond what the statement and the audit paid for. UPHELD |
| Fig 13 | :38-39 "independence is how little two frames draw on the same evidence." | The pools kept distinct: the record-side derivation (counted once with the module), the kernel's own elaboration. UPHELD |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." | The module is an arrangement over the closed set of landed definitions; no seventh member claimed. UPHELD |
| Fig 13 | :116-118 "a frame can search without end and still not arrive: infinite effort inside a finite reach." | No amount of re-reading the design produces the OLEAN; the build is the contact that arrived. UPHELD |
| Fig 13 | :128-130 "The array cannot be checked by inspection, so the record is what makes it verifiable. ... That record is not documentation of the term. It is the term." | The module's derivation chain (Run 1171 -> the three steps; Run 1094 -> the demand reading; Statement.lean -> the vocabulary) is carried in the row; it is the row. UPHELD |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence." | The pass reports exactly what it lacks: the corridor-instance instantiation, the linter residue, the exactness face - named, not filled. UPHELD |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | No new operator claim; the proof's bonds are conjunction over the certificate's clauses, comparison (k <= terms.length), and the negation that carries the certificate. UPHELD |
| Operators | :64-65 "\|phi\| = (k+1) · log₂(\|atoms\|+1) + (k−1) · log₂(\|bonds\|)" | The module's bit face read as a MODE-CAVEATED convention only (the declared currency stays TERMS); never load-bearing. UPHELD |
| Operators | :73-74 "Subtraction is the nearest bond and is not it. ... Negation is the refusal of a claim." | The operating line: the exhibited 0-point is the negation of the pair's co-coverability; the certificate is the refusal made kernel-checkable. UPHELD |
| Symbols | :37-39 R "the residual ... it is always a slice: what cannot be perceived yet is residual and simply cannot be read." | The instantiation face and the exactness face are the slice this pass cannot read; named as residual, not solved. UPHELD |
| Symbols | :102-104 "the ground / the anchor / Whatever settles the question and does not change its answer because of what any frame thinks." | The grounds named per claim: the kernel (the clause), the banked rows (the targets), the lakefile pin (the toolchain). UPHELD |

No figure line governs which Lean lemmas the three-step argument decomposes into
beyond what the record's own derivation prices: the decomposition is the argument's
own shape, named at Run 1171 and formalized verbatim.

## 6. THE ROWS

**ROW WDL1-1 (THE P4 LANDING ROW):** WD-L1 IS FORMALIZED IN LEAN AND LANDED. THE
MODULE: LeanReceipts/LeanReceipts/WDL1.lean (517 lines, new). THE HEADLINE THEOREM:
`wdl1_lower {n k : Nat} {f : List Bool -> Bool} (hcert : WDL1Cert f n k)
(terms : List (List Lit)) (hrep : forall a, a.length = n -> dnfVal terms a = f a) :
k <= terms.length` - a certificate [X, Z, k] of k distinct 1-points of f at width n,
pairwise non-co-coverable with exhibited witness 0-points in the pairs' meet
subcubes, forces every DNF exact over the width-n strings to have at least k terms.
THE FACES: `wdl1_minDNF_ge` (minDNF(f) >= k at width n via the explicit lower-bound
definition `minDNFGe`), `wdl1_demand` (hence demand >= 2k - 1 at the demand
registration, carried as `demand = 2 * s - 1` with s the attained exact minimum),
`wdl1_pairs` (the design's own per-pair i < j witness form), `wdl1_cert_distinct`
(the distinctness clause derived by the witness clauses). THE THREE STEPS: verbatim,
kernel-discharged (step 2 = firstCoverIdx_spec, step 3 = termSat_meet, step 1 = the
contradiction's shape). THE BUILD: 8 lake invocations on the pinned toolchain
leanprover/lean4:v4.36.0, final build 0 errors, "Build completed successfully (6373
jobs)". THE AUDIT: all 14 audited theorems at [propext, Quot.sound] or cleaner
(three at [propext] alone); NO sorryAx; NO Classical.choice; Mathlib's
card_le_of_injective refused on audit grounds and replaced by a choice-free
in-module pigeonhole. THE OLEAN: verified, 993,512 bytes.

Scope line: THIS ROW IS A BUILD ROW ON THE CERTIFICATE'S BINDING CLAUSE AT THE
TESTED CERTIFICATE FORM ONLY: the theorem is a LOWER BOUND ON minDNF AT THE TESTED
CERTIFICATE FORM, per-width-n scope, per-instance-f scope - never an all-N
statement, never a circuit-hardness lower bound, NOT a P=NP or P!=NP claim, NOT an
impossibility claim of any kind. The exactness face stays the ladder's office
(Run 1094). The exhibited per-row certificates of Run 1175 are NOT instantiated in
Lean (their predicate is the corridor's SAT_n, not the toy decode language the
module's dnfVal rides on): the clause is kernel-checked, the per-row attainment
stays the Python-side receipts' office. The distinctness clause is carried in
WDL1Cert byte-faithful to WD-1 though the binding consumes only the witness clauses
(wdl1_cert_distinct proves the derivation). Falsifiers: F-L1 (not fired), F-L2 (not
fired). T7 stays PRICED and NEVER ATTEMPTED. P VS NP: OPEN. Circle.

**ROW WDL1-2 (THE WITNESS'S STATUS):** WD-1's demand K-packing certificate now
carries CERT grade AND a kernel-checked binding clause: at the tested rows
(Run 1175) the certificate was CERT-grade by WD-L1's record-side derivation; the
derivation is now a Lean theorem, so the binding face no longer inherits a
record-side scope - it is kernel-checked at the certificate's own form. The reach,
the check costs (231 calls at n = 11, 561 at n = 14) and the check circuit WD-C1
stand as measured; nothing about attainment is re-claimed here.

**ROW WDL1-3 (THE NEXT MOVE):** per the design's WD-3 order and Run 1175's P5-3,
the priced queue holds in the main session's order: (1) the T7 contact gate
[priced, never attempted]; (2) the falsifier-bearing measurements [the 24 census;
the w22 exact census]; (3) WD-1's remaining named fires: (i) the sharpened-floor
probe at 12/14 (does the packing exceed the floors? the above-target face Run 1175
left open by the early stop), (ii) P6's fractional-rung face on the demand side and
P7's find/check ratio (both priced beside, untouched), (iii) OPTIONAL, the main
session's office: a Lean consumption row - instantiating wdl1_pairs at a corridor
width would need the corridor's SAT_n predicate landed in Lean (a priced extension,
never fired here). THE ORDER IS THE MAIN SESSION'S OFFICE, not this pass's.

## 7. THE UNKNOWNS NAMED AND THE CLOSURE SEARCHED

The unknowns: (1) the packing ABOVE the target at 12/14 (the sharpened-floor
question, Run 1175's early stop); (2) the find/check ratio on the demand side (P7);
(3) the fractional-rung face on the demand side (P6); (4) the corridor's SAT_n
predicate in Lean (the priced extension that would let wdl1_pairs consume the
exhibited certificates); (5) the certificate's compression face (sub-k^2 forms;
priced open); (6) T7's landing (the one promotion; the all-N face); (7) the 24
census and the w22 exact census (the falsifier-bearing measurements, unfired); (8)
the terms-to-bits exchange rate (carried unchanged, a gap for Isaiah).

The closure searched: the canonical corpus in full (instructions.txt,
WATSON_Custom_GPT.md, THE_FORMULA.md, FIGURES_TEXT.md all 15 figures + Operators +
Symbols, TRAPPINGS.md, LOCAL_PRACTICE.md, CANDIDATES.md); the governing rows
(watson_witness_design.md Run 1171 in full; watson_p5_reach.md Run 1175 in full);
the Lean closure grepped for minDNF/DNF/covering-term definitions (none existed;
the prose mentions in Filters.lean only) and read for house style (BridgeSpec.lean,
SeamCoverage.lean in full; Statement.lean in full for the byte-compatible
vocabulary; the lakefile + lean-toolchain pin). No world leg opened: the question is
record-internal; re-fetching would duplicate the same evidence pool (Fig 8 :49-50).

Disciplines held: the pre-registration frozen before any build (C2); SEARCHED asked
first (A3); never average (A4); nothing self-scores (A5) - the kernel's audit is the
ground; the mode stated (A7); one well-formed question, no bundle; every row carries
the scope line; the Lean lane free [this pass is the 1]; no existing watson_*/posts
file edited; no existing .lean file edited outside the new module;
TETHER_VPVNP_TRANSFER_RECORD.md NOT written; unique logs wdl1_lean_build*.log;
no em-dashes in this document's own prose (verbatim quotes preserved as found).
NO P=NP OR P!=NP CLAIM ANYWHERE. No all-N statement. T7 never attempted.
P VS NP: OPEN. Circle.
