# T2-Q3 — THE TOY-SCALE INDEPENDENCE PROBE (the WATSON refine, no builds)

Probe: does the record bank a toy version of Razborov's conditional unprovability —
UNDER [the toy's pseudorandomness analog], the toy's proof system CANNOT prove
[the toy's hardness statements]? Design/decomposition pass only.

## THE FIVE-LINE HEADER

```
DECIDES:     if the PRG-analog slot is inhabited by a banked object -> stage the
             four-piece build (def + indistinguishability + unprovability + wall-link);
             if the slot is empty/refuted (the census verdict below) -> bank the schema
             + the refuted-hypothesis instances + the defendant choice, park the
             bridge. A = B at the scheme level: either way the conditional-chain
             mirror (ConditionalComplementSeal) is the pattern's carrier; what this
             pass decides is the SLOT's occupancy and the DEFENDANT's identity.
HOURS:       census ~2 h (six modules + the record's witness-record lines read
             verbatim); one web pass (Razborov 1995 + Razborov-Rudich 1997); the
             bank ~40 min. No build scheduled this pass; the staged shape prices
             the build (~1-2 passes if the main session calls it).
PRIOR CASE:  ConditionalComplementSeal.lean (the canary -> not-p-bounded ->
             PremiseEFTaut chain: the same ASSUMPTION -> SYSTEM-CANNOT shape, all
             hypotheses named-not-assumed); ToyEFSep.lean (no_frege_Astar: the
             soundness-based unprovability engine, banked); ToyEFSizeGap.lean
             (twr_head_cut: the forced-cut lower-bound cascade, staged);
             BridgeSpec.lean's H-CONSTR gap (the Kabanets-Cai wall, named never
             claimed); ToyS12.lean's own scoping ruling (toy-EF REJECTED as the
             bounded-arithmetic defendant because the 2-atom language cannot
             express the mass argument's content — the same obstruction decides
             this probe's defendant question).
ANALOGUE:    Razborov, "Unprovability of lower bounds on circuit size in certain
             fragments of bounded arithmetic" (Izv. Math. 59:1, 1995): if strong
             pseudorandom generators exist, S_2^2(alpha) cannot prove / cannot
             refute the circuit-size statements for SAT; Razborov-Rudich, Natural
             Proofs (JCSS 55:24-35, 1997): a large, constructive property useful
             against P/poly breaks every poly-time PRG (Theorem 4.1) — the
             mechanism whose toy form this probe prices. The toy analogue needs
             no living-system excuse beyond these: the defendant (bounded
             arithmetic -> ToyS12), the assumption (PRG hardness -> a named,
             UNINHABITED indistinguishability condition), the conclusion
             (no short proofs of the lower-bound statements).
LIMIT:       at 10^6 toy cells the cost stays flat: the schema is a def + one
             counting inequality per instance; the hypothesis slot is refuted
             PER GENERATOR by small census checks, never asserted; no unbounded
             scan enters. The toy statement never evidences about the real
             program — the filters remain filters (verified at the bottom).
```

## QUESTION (effect terms)

Razborov's program banks CONDITIONAL UNPROVABILITY: under a pseudorandomness
assumption, a weak proof system cannot prove super-polynomial circuit lower
bounds (Razborov 1995: strong PRGs exist => S_2^2(alpha) ⊬ LB(t,S,alpha);
also the dual unrefutability form in the abstract). The record's question: is
there a TOY version bankable from the landed machinery — i.e. the three slots
(the pseudorandomness analog, the defendant, the hardness statements) each
occupied by a landed object — such that the conditional is a new formal object
the record can mint? Each option leads somewhere different: an inhabited
three-slot mapping -> a staged build; an empty hypothesis slot -> the bank is
the schema + the refutations, and the probe's finding is itself the negative
result (all banked generators are distinguishable — the toy-scale wall).

## DOMAIN CENSUS (read verbatim, file:line)

**The independence-adjacent banked objects:**

- THE KABANETS-CAI WALL — BridgeSpec.lean:521-538, verbatim: "THE H-CONSTR GAP —
  the Kabanets-Cai wall (named, NEVER claimed): the WITNESS leaf at k >= 2
  uniformly in n. The certified reason no efficient procedure finds hardness
  certificates: an efficient hardness-certifying test IS an easy natural
  property (the natural-proofs exposure — Razborov-Rudich ...)"; the price note
  :540-555 keeps "the natural-proofs largeness side (checked PER RUNG, never
  asserted)". THE WALL IS BANKED AS A FILTER, not as a theorem.
- THE PROOF SYSTEMS — ToyEF.lean:90-131: ToyEFProof, the 13 sequent rules
  (ax, lfls, lneg/rneg, lconj/rconj, ldisj/rdisj, wkl/wkr, cut, defAxL/defAxR —
  the defAx pair IS the extension ingredient) + ToyFregeProof (11 rules, the
  extension-free fragment); efPSize/frPSize; pBoundedToy :181-182 (the toy's
  linear band). ToyS12.lean:102+: ToyS12Proof — the bounded-arithmetic
  derivation-tree with axBInd (the bounded-induction rule, the S1_2 analog's
  defining feature) and aform_sound (the theory's soundness).
- THE UNPROVABILITY ENGINES — ToyEFSep.lean:92-101: `no_frege_Astar :
  ¬ Nonempty (ToyFregeProof [Astar] [])` — the soundness route (the mass
  argument) proving a NEGATIVE-EXISTENCE at full strength; ToyEFSizeGap.lean:37:
  `no_proof_empty`; :50-69 `twr_head_cut`/`twr_size_lb_step` — the FORCED-CUT
  head analysis, the toy's lower-bound argument's first step;
  `TwrMinimality` :79-80 (the toy's own open center, staged not discharged).
- THE CONDITIONAL CHAIN — ConditionalComplementSeal.lean: the banked shape
  `ToyNPneCoNPCanary -(toy_complement_seal)-> ¬ ToyPBounded
  -(premiseEFtaut_of_not_pbounded)-> PremiseEFTaut` (:296-304), with the
  forward engine `toyNP_of_pbounded` (:204-249: p-bounded + sound + checkable +
  size-convention => the language is in toy-NP) and the canary NEVER discharged
  (:40-49, the three-way must-fail). THIS is the pattern whose analog the
  Razborov statement would mirror.
- THE HARDNESS STATEMENTS — the strata receipts' form: `¬ ∀ a ∈ cert,
  dnfVal terms a == satOfBits a` with |terms| = s (ApexPacking.lean:188,
  ApexInstances*.lean, Rung{2,3,4,5,12}Assembly.lean, ScratchS.lean's
  `no_correct_12_dnf` — run 210: "no 12-term DNF of length-10 terms is correct
  on A12w ... the mass argument: any correct 12-term DNF covers all 25 scaled
  weight; each term carries load <= 2; 12 x 2 = 24 < 25 - False"); the ∀-form
  `kills_spine` (WFamilyDefs.lean:564-578) and the capstone
  `covered_grid_unconditional` (WFamilyPadSlotVal.lean:276-285).

**The PRG-adjacent candidates, classified:**

- (a) GENWINDOW — WFamilyDefs.lean:106-111: `genWindow base d := padFamD d base`,
  the padding descent's iterate; :156-171 `padFamD_pt_append`: EVERY generated
  point decomposes as `p ++ zeros d` (a banked theorem). The generator's
  outputs are therefore accepted by a ONE-TERM test (the all-false-tail
  conjunction, within the toy's own s-term band) on 100% of its outputs —
  the record banks the generator's MAXIMAL distinguishability as a theorem.
- (b) F-FREE SOURCES — WFamilyCoverage.lean:173-175: `CovFfree base := ∀ p ∈
  base, ∃ f j, parseLen p = some (f, j)` — a syntactic DECODE-SCOPE condition;
  corpusB_ffree_search.py:9-16: A_max(n) = (every decodable-SAT string,
  every decodable-UNSAT string) is the LARGEST F-free sample, one number per
  width settling the extraction question. No reference distribution, no test
  class, no acceptance gap — a scope boundary, not a randomness claim.
- (c) THE PADDING FAMILY — the same mechanism as (a) (padFam/padFamD, the
  tower/ladder accretion; the banked structure theorems: length invariance
  :127-136, width carry :139-154, embedding :175-178, weight carry :379-385).
- (d) THE RUN-194/S2 WITNESS-RECORD GENERATOR — TETHER_VPVNP_TRANSFER_RECORD.md
  run 482 (:17270-17290): "+1 PER STEP EXACTLY (one errs point per cover event,
  all 6 rungs); THE HAMMING-1 GREEDY EXPANSION: EVERY errs point in EVERY rung
  enters at Hamming distance 1 from the prior A-set (15/15 at ham 1) —
  THE LOCAL-GROWTH STRUCTURE"; the record banks this as "A DESCRIBABLE
  STRUCTURE (the seed-star + the Hamming-1 expansion + the axis tower)" —
  a maximally STATABLE generator (the banked empirical law is its own
  distinguisher's description).

**The missing measure (census finding):** the record has NO banked
indistinguishability/distribution measure — no reference set, no acceptance
gap, no counting-fraction def on the Lean side (the record's measures are the
additive loadG/wtSumG and the Python-side LP duals nu*; the measure-invariance
talk lives in md, not in a def). At toy scale probability is COUNTING over a
finite set — formalizable with small new counting defs, but not banked today.

## TETHER (primary)

Figure-text sources are not locally available this pass (no FIGURES_TEXT.md in
the workspace; the canonical SVGs live outside it) — the lines below are cited
from the seat-reasoning skill's own quotations, marked as such, and the verdict
does not rest on them: this probe's decision is carried by the landed objects
census + the world corroboration, per the authority order (the record's banked
kernel objects are this domain's figures-analog).

- Fig 9 (filters vs witnesses, per the skill): the PRG-analog slot is a FILTER
  shape — an assumption named to constrain, never a minted witness. The record's
  discipline (BridgeSpec's "named, NEVER claimed"; the canary "never
  discharged") already speaks this; the probe's classification follows it.
- Fig 8 (absence vs not-found, per the skill): the hypothesis slot is not
  merely unsearched — it is REFUTED for every banked generator (each carries a
  banked distinguisher or describable-structure law). That is an absence with a
  certificate, the strongest negative shape the record banks.

triangulation: the three low-overlap sources (the census's banked theorems;
the world's Razborov 1995/Razborov-Rudich texts; the record's own scoping
rulings) agree on the shape; single-source for the missing-measure finding.

## WORLD (secondary, each source read)

- A. A. Razborov, "Unprovability of lower bounds on circuit size in certain
  fragments of bounded arithmetic", Izvestiya Math. 59:1 (1995) 205-227 (read
  via the Karlin/Prague mirror text): "if strong pseudorandom generators exist
  then the statement 'alpha encodes a circuit of size n^(log* n) for
  SATISFIABILITY' is not refutable in S_2^2(alpha)"; body Corollary 6.5:
  "if sufficiently strong pseudorandom generators exist, then
  S_2^2(gamma) ⊬ LB(t,S,gamma)" under G_k poly-time with H(G_k) >= 2^(k^Omega(1));
  the weaker generator (depth-secure) gives the S_1^2(α) form (Corollary 6.3);
  the constant-depth no-assumption form for S(S_2) (Theorem 6.1). Mechanism:
  split theories + interpolation; NB the defendant is BOUNDED ARITHMETIC, not a
  Frege system. PREDICTS here: the toy defendant should be ToyS12, the
  assumption a hardness/indistinguishability condition on a CONSTRUCTIBLE
  generator, the conclusion no-proofs-of-LB. Corroborates the staged shape.
- Razborov & Rudich, "Natural Proofs", JCSS 55 (1997) 24-35 (read via the
  Toronto mirror text): Theorem 4.1: "There is no lower bound proof which is
  P/poly-natural against P/poly, unless H(G_k) <= 2^(k^o(1)) for every ... PRG";
  "a natural proof that some function [f_n] does not have small circuits must
  ... define a very complicated property C_n"; Theorem 4.3: no AC0-natural
  proof against AC0[2] (via Nisan's generator). PREDICTS here: the toy-scale
  bridge is the natural-property test = the distinguishing test, with LARGENESS
  connecting to the reference distribution — exactly the slot the record names
  "checked PER RUNG, never asserted". Corroborates; no conflict.
- Bydzovsky et al., "Circuit lower bounds in bounded arithmetics", Ann. Pure
  Appl. Logic (2014) (abstract + intro read): confirms the lineage — "Using
  natural proofs [Razborov] showed that theory S_2^2(alpha) cannot prove
  superpolynomial circuit lower bounds on SAT unless strong pseudorandom
  generators do not exist", and Krajicek's T_PV generator-hardness route.
  Corroborates; no conflict.
- Kabanets & Cai, "Circuit computation would unravel natural proofs" (CCC
  2000; the record's banked wall) — cited from the record's own banked form
  (BridgeSpec:521-536); the wall supplies the conditional chain's LINK (the
  efficient-certification exposure).

## VERDICT (the two classifications + the statement's shape + bankability)

### Classification 1 — THE PRG-ANALOG: NONE OF THE FOUR (the slot is a new named assumption)

Each candidate is REJECTED with a banked reason, and the rejections are
themselves the finding:

- (a) genWindow and (c) the padding family: REFUTED AS PRG-ANALOG BY A BANKED
  THEOREM. `padFamD_pt_append` (WFamilyDefs:158-171) proves every output is
  `base-point ++ zeros d` — a one-term all-false-tail test (inside the toy's
  own s-term DNF band) accepts 100% of the outputs. The generator is the
  HARDNESS LAYER — the operand of `kills_spine`, the datum the DNFs fail on —
  never the randomness. Its "pseudorandomness" claim would be provably false.
- (b) the F-free sources: WRONG ARITY. `CovFfree` is a decode-scope condition
  (∃ parse), a boundary of the slot-carrier class (covslot_of_ffree), with no
  reference distribution and no test class — nothing to distinguish FROM.
- (d) the run-194/S2 witness-record generator: REFUTED BY ITS OWN BANKED LAW.
  The record banks the Hamming-1/+1-per-rung expansion as a describable
  structure (run 482) — the antithesis of pseudorandomness; a generator whose
  generation law is banked as a simple local rule is maximally statable.

THE CLASSIFICATION VERDICT: the toy's PRG-analog is the NEW NAMED ASSUMPTION
`ToyIndist(G, Ref, Band)`: no test in the toy's efficient band (the LCirc size
band, or equivalently the s-term DNF band — the toy's own circuit classes)
separates the generator's outputs from a finite reference set Ref with more
than a poly-fraction gap; at toy scale the "probability" is a counting
comparison over finite lists. This Prop is formalizable over landed vocabulary
with small counting defs, but it is INHABITED BY NOTHING in the record — and
the honest mirror is exact: the real program's PRG conjecture is likewise the
unproven assumption; at toy scale it is moreover REFUTED for all four banked
generators. THE BANKABLE NEGATIVE: the record's generators are all
natural-proof-broken at toy scale — each carries a low-complexity
distinguisher or a banked structure law. The wall (no efficient procedure
finds the certificates) and this (no banked generator passes the wall's
pseudorandomness side) are the two faces of the same exposure.

### Classification 2 — THE DEFENDANT: ToyS12 (the record's own precedent decides)

- (a) ToyEF: RULED OUT BY THE RECORD'S OWN BANKED SCOPING RULING.
  ToyS12.lean:11-13: "(a) the toy-EF-as-theory was REJECTED (the toy-EF's
  2-atom language cannot express the mass argument's content; the toy-EF is
  the premise 3's instrument, not the premise 4's)." The toy's hardness
  statements quantify over the s-term DNF family over n-bit points — not
  EForm sequents; encoding them would be new machinery, and the same
  obstruction the record already ruled on. ToyEF remains the PREMISE-3
  instrument: its banked unprovability engine (no_frege_Astar, the forced-cut
  cascade) is the pattern's proof-of-concept, not the defendant.
- (b) ToyS12: THE DEFENDANT. Three reasons: (i) the real program's defendant
  IS bounded arithmetic (S_2^2(α)/S_1^2(α) — Razborov 1995), so the toy's
  bounded-arithmetic theory is the true analog; (ii) the toy's Nat-language
  (ATerm/AForm: +, *, <=, bounded induction) can in principle carry the mass
  argument's arithmetic content (loads, weights, counts — all Nat-expressible),
  the exact content the toy-EF language cannot; (iii) the theory has banked
  soundness (aform_sound) — the unprovability engine's prerequisite.
- (c) the hypothesis-carrying chains: not a defendant but the CARRIER — the
  complement seal is the conditional chain's banked shape, which the Razborov
  statement composes into. It supplies the quantifier discipline (the
  hypothesis enters once, at the left edge; the must-fail three ways).

THE CONCRETE-DEFENDANT GAP (named): unprovability FROM ToyS12 needs either a
nonstandard-semantics construction (a reading where the axioms hold and the
LB statement fails — no such machinery banked) or a size form (no
p-bounded proofs — the seal's route). The LB statements are also not yet
AForm formulas: the transcription of the DNF-evaluation/mass argument into
AForm arithmetic is the named-open encoding question. The record's own
granularity discipline therefore keeps the defendant at the ABSTRACT-SYSTEM
level of the seal's interface (sound + checkable + size-conventional Prv, Sz)
for the bankable version, with the concrete ToyS12 instantiation named not
landed — the same discipline as PremiseEF's abstract parameters.

### THE STATEMENT'S SHAPE (the conditional, staged)

```
ToyIndist(G, Ref, Band)            (the toy's PRG-analog: named, uninhabited)
  +  largeness(Verifier, Ref) >= delta   (per-rung measurement, named not asserted)
      |  [the natural-property bridge: the toy's Razborov-Rudich —
      |   the LB language's constructive verifier, large over Ref and
      |   useful against the toy's circuit class, IS a Band-distinguisher;
      |   a counting inequality at toy scale]
      v
¬ ToyPBounded(LB-language, Prv, Sz)     (for every sound, checkable,
                                         size-conventional Prv, Sz)
      |  [the seal's forward engine, banked: toyNP_of_pbounded]
      v
the LB language is in toy-NP            (the Kabanets-Cai exposure: an
                                         efficient hardness-certifying test)
      ==contrapositive==>
ToyIndist refuted                        (the wall: no efficient certification)
```

i.e. THE TOY'S CONDITIONAL UNPROVABILITY: under the toy's pseudorandomness
analog (plus the per-rung largeness), the defendant has NO p-bounded proofs of
the toy's hardness statements {no_correct_s_dnf at the generator's windows};
contrapositively, short proofs of the LB statements would break the toy's PRG
— the wall's toy form upgraded from a named filter to a conditional theorem
with every hypothesis in a named slot.

### THE BANKABILITY VERDICT: (b) — a NEW formal object, with one (a)-grade sub-object

- (b) for the full statement: the load-bearing new content is the
  natural-property bridge (piece 2) — the toy's Razborov-Rudich theorem,
  currently a named filter (BridgeSpec:521-536) and never a minted object —
  plus the indistinguishability def (piece 1) and the AForm encoding question
  for the concrete defendant. This is precisely the real program's engine
  (proof -> efficient object; the natural-proofs mechanism) at toy scale —
  the record's machinery does not yet carry it, and pretending otherwise
  would be the parked-plausibility error.
- (a)-grade sub-object, BANKABLE NOW at the schema level: (i) the four
  generators' distinguishability refutations (for genWindow/padding it is
  ALREADY banked — padFamD_pt_append; the F-free scope and the Hamming-1 law
  are banked in their own forms); (ii) the schema defs (ToyIndist, the
  largeness slot, the LB-language encoding of the receipt form) as
  hypothesis-complete staged defs in the corpus's signature move (named, not
  assumed), mirroring BridgeSpecConstrGap's discipline. NO BUILD this pass.

### REFUTERS (pre-registered)

1. THE VACUITY REFUTER (fires if unstaged): if the ToyIndist slot were left
   implicit, the conditional would be vacuously true on all banked generators
   and bank nothing — the refutation is pre-empted by BANKING the
   distinguishability theorems themselves (the negative is the object).
2. THE ENCODING REFUTER: the LB statements are not AForm/EForm formulas; any
   claimed ToyS12-instantiation without the transcription is parked
   plausibility. Fires if a later pass mints the defendant without the
   AForm encoding + its soundness under the encoding.
3. THE LARGENESS REFUTER: the bridge needs the largeness side measured per
   rung; asserting it unmeasured would be exactly the error BridgeSpec:544
   names ("checked PER RUNG, never asserted"). Fires on any unmeasured use.
4. THE ENGINE REFUTER: the real program's bridge runs through witnessing/
   interpolation in the weak system; if the toy bridge were claimed as
   EVIDENCE about the real program's feasibility, that would cross the
   honest boundary — the toy's bridge is a counting identity at toy scale,
   never a transfer.

## THE DECIDE-COST MAP (if the main session calls the build)

- PIECE 1 (ToyIndist def + the four generator instances' refutations): small —
  counting defs over List Bool, four small theorems (one already banked as
  padFamD_pt_append's corollary). Zero kernel decides on new data.
- PIECE 2 (the natural-property bridge): the one real content — the counting
  inequality (largeness gap => acceptance gap) over the finite reference set,
  hypothesis-complete in the largeness slot. Structural; compile minutes-scale
  at the corpus's chunk sizes.
- PIECE 3 (the seal composition): the complement seal's shape with L :=
  the LB language — mostly parameter-passing over banked lemmas
  (toyNP_of_pbounded applies verbatim at the abstract-system level).
- PIECE 4 (the wall-link): the contrapositive statement tying piece 2's
  distinguisher to the H-CONSTR gap's form — a def-level identification, with
  the gap's "NEVER claimed" status preserved on the real side.

## THE HONEST BOUNDARY

The toy's statement never evidences about the real Razborov program: the
record's filters remain filters — ToyS12 is never evidence about real S_1^2/
S_2^2; the genWindow windows and the strata receipts are never evidence about
real PRGs or real SAT; the toy's conditional is vacuous on every banked
generator (each refutes its own hypothesis slot) and that vacuity is itself
the banked negative — the toy-scale form of "no banked object passes the
wall". NO P=NP or P!=NP claim enters anywhere; the canary and the PRG-analog
are hypotheses with named slots, never discharged; the kernel remains the
arbiter. Circle.

## Sources

- [Razborov 1995, Izvestiya Math. 59:1 (mirror, Karlin MFF)](https://www.karlin.mff.cuni.cz/~krajicek/razborov95.pdf)
- [Razborov 1995, mathnet.ru record](https://www.mathnet.ru/php/archive.phtml?jrnid=im&option_lang=eng&paperid=9&wshow=paper)
- [Razborov & Rudich, Natural Proofs, JCSS 55 (1997) 24-35](https://www.cs.toronto.edu/tss/files/papers/1-s2.0-S002200009791494X-main.pdf)
- [Bydzovsky et al., Circuit lower bounds in bounded arithmetics, APAL 2014](https://doi.org/10.1016/j.apal.2014.08.004)
- The record's landed modules, read verbatim: WFamilyDefs.lean, WFamilyCoverage.lean,
  WFamilyPadSlotVal.lean, ToyEF.lean, ToyEFSep.lean, ToyEFSizeGap.lean,
  ToyS12.lean, ConditionalComplementSeal.lean, BridgeSpec.lean;
  scripts/corpusB_ffree_search.py; TETHER_VPVNP_TRANSFER_RECORD.md run 482;
  THEOREM_CLASS_CENSUS.md runs 194/210.
