# WATSON OBJECT-KNOWN CHECK: is the SAT_n object already in the literature under another name?

Mode: grounded. Loop: one question (the known-object meta-question). Date: 2026-12-10.
Read-class only: web reads, record greps, no compute, no Lean builds. No P=NP or P!=NP claims. No em-dashes.
Banked to watson_object_known.md only; TETHER_VPVNP_TRANSFER_RECORD.md untouched; no watson_*/posts file edited.

## QUESTION
Does the object, or any of its components, already exist in the literature under another name?

## THE OBJECT (stated from the record, quoted verbatim)
Run 177: "SAT_n over dense padded binary encodings (FALSE=00, a=010, b=011, NOT=10E, AND=110EE, OR=111EE;
failed decodes label 0), DNF proxy class, n in {7,8,10,12}. Method: Quine-McCluskey minimal DNF (upper bound);
antichecker vs s-term DNFs by cover-killing - grow the set A until no s-term DNF is consistent with T on A."
Run 1094: "a length-n string is in SAT_n iff its decoded prefix formula (unique, prefix-free) is satisfiable;
failed decodes label 0 ... the ladder measures minDNF EXACTLY (the LP-dual packing WITNESS rungs + an integer
cover verified over ALL 2^n inputs at COLLAPSE)". Supply = maxI packing units; demand = 2s+1.

## SEARCHED FIRST (the record's own banked ancestry, quoted verbatim)
- Run 797 (novelty.html): "the standard lineage named per component (the DNF pedagogy, Kabanets-Cai, the barrier
  trio, the restriction arguments) + the deltas stated (the window map, the certified dichotomy filter, the
  falsifier architecture, the no-dedup route, the mint, Axis I's transport, the honest-boundary architecture)".
- Run 813 Q10 sweep verdict: "THE GATES OUTCOME: SEARCHED. THE MINT MAY PROCEED WITH THE ANTICHECKER NAME
  PRE-EXISTING - the records novelty claim must SCOPE TO THE DELTAS (explicit kernel-certified DNF-instrument
  constructions, the quantified strata structure, the uniform-generator question), NEVER to the objects
  existence or the term." And: "the toys A_s is an explicit small NO-instance of the NP-hard k-term-DNF
  CONSISTENCY problem (Pitt-Valiant 1988; Kearns-Schapire-Sellie 1994; Alekhnovich-Braverman-Feldman-Klivans-
  Pitassi 2007 - the Q7 bridge)"; "the tau(n)-value question not a named literature problem (nearest:
  Crama-Hammer 2011 ch 3; Wegener 2003)"; "the LP-dual/dual-fitting technique (Chistikov et al STACS 2017) and
  the subcube-cover tradition (Filmus et al 2023; Tarsis lemma) are the mass argument and ON/OFF geometrys
  literature homes; A METHODOLOGICAL SIBLING EXISTS - the TSmin census preprint (2026) KERNEL-VERIFIES ITS
  WITNESSES IN LEAN 4."
- Run 177: "no antichecker was EVER instantiated in the surveyed literature (Lipton-Young 1994 existence-only;
  Mueller-Pich TR17-144 and Pich-Santhanam 2312.08163 feasibility hypotheses provable in S^1_2, explicitly open;
  Atserias-Buss-Mueller use the existence theorem for witnessing)."
- Run 1084 PT-10: "for each published magnification theorem: WRITE ITS HYPOTHESIS AND CHECK WHETHER THE
  CORRIDORS MEASURED INEQUALITY INSTANTIATES IT with SAT_n as target" (Run 1089's negative is theorem-level).

## WORLD LEG, PER AXIS, WITH VERBATIM QUOTES

### Axis 1: prefix-free / Kraft encodings of formulas as strings
1. Mossé, Sha, Tan, "A Generalization of the Satisfiability Coding Lemma and Its Applications", LIPIcs SAT 2022
   (vol 236): "A prefix-free encoding of a set S over an alphabet Σ is a map f : S → Σ∗ such that for no distinct
   x,y ∈ S is f(x) a prefix of f(y)." And Theorem 5 (Paturi, Pudlák, Zane Satisfiability Coding Lemma): "There
   exists a randomized, prefix-free encoding ENC_PPZ(φ,σ) ... such that any j-isolated satisfying assignment σ
   of a k-CNF φ has expected encoding length at most n − j/k."
   MATCH TEST: prefix-free encodings of ASSIGNMENTS (and implicants), used for counting lower bounds. The
   record's object encodes FORMULAS and asks satisfiability of the decode. Different direction. Component-level
   partial match only.
2. Trevisan, "Notes on Kolmogorov Complexity" (Stanford course notes, 2012): "we assume that ⟨M⟩ is encoded in a
   'self-delimiting' way, by representing each zero as 00 and each one as 11, and then using 01 as a marker of
   the end". MATCH TEST: prefix-free program codes, no formula-satisfiability question. No match.
3. Kauranne, "Finitely Unstable Theories and Computational Complexity", arXiv 1410.4925 (2014):
   "The domain of definition of SAT_M is likewise extended to the set of all finite binary strings {y} of length
   at most M", via "y = θ(ϕ)" as a conjunct, with a code table (000 continue index, 010 propositional constant,
   011 new clause, 101 end of input).
   MATCH TEST: SAT extended over all strings where the decode is well-formed CNF; strings failing the syntax
   fall out the satisfiability side (the same effect as label 0) but the construction is a CNF clause-sequence
   code, not prefix-free formula codes, and the paper studies FO model-size lower bounds, not DNF/packing
   instruments. Adjacent, not the object.
   VERDICT Axis 1: no published construction found that decodes a string via a fixed prefix-free code and asks
   the decode's satisfiability as the language definition, with failed decodes labeled 0. GENUINELY-NEW within
   the searched corpus.

### Axis 2 / 5: self-referential SAT objects and the SAT_n family specifically
1. Fang, Li, Liu, Luo, Tong, Xu, "Self-Referential K-SAT and the Finite Analogue of Gödel's Incompleteness
   Theorem", arXiv 2607.01671 v3 (2026): "For every permitted local view of a good uniquely satisfiable formula,
   an unsatisfiable companion preserves that view. Irreducibility defeats deterministic and bounded-error
   evaluators using N^c clause queries, for fixed 0<c<1. It establishes a local information obstruction, not an
   unrestricted time lower bound."
   MATCH TEST: instance-level indistinguishability inside a promise family; no string-language SAT_n over an
   encoding, no DNF instruments. Different object, same neighborhood (self-reference + SAT + evaluator refusal).
2. Yianni, Allahyar, "A (17/7 − o(1))n Circuit Lower Bound for Binary-Encoded 3-SAT", arXiv 2611.30887
   (23 Nov 2026): "For each integer w≥5, we encode 3-CNF formulas with exactly m=2^w−1 clauses over m available
   variables using n=3m(w+1) bits." And: "identifier zero is rejected, while unused variables, repeated
   literals, repeated clauses and tautologies are permitted." And: "We provide Lean proofs of the finite
   inequality and the asymptotic bound for arbitrary acyclic binary circuits."
   MATCH TEST: THE SPECIES MATCHES. A SAT decision function defined on the space of n-bit binary encodings of
   formulas, failed encodings rejected, encoding-sensitivity priced ("If a tt-bit input is reduced to a
   t²-bit formula description, a bound linear in tt is only of square-root order in the description length"),
   Lean-certified. Differences: CNF literal-field encoding, not prefix-free; general circuits by weighted gate
   elimination + F2 degree, not the DNF instruments; a fixed (n,w) family, not the rung ladder; no packing
   numbers, no anticheckers, no census. This preprint predates Run 177 (30 Nov 2026) by six days and is NOT in
   the record's banked lineage. This is the single most important object-level hit.
   VERDICT Axis 5: the species "a Boolean function over a binary encoding of SAT instances, with
   encoding-length bookkeeping, studied for circuit lower bounds" EXISTS in the literature (2026). The record's
   instance (prefix-free padded code, three-class decode provenance) and its instruments are NOT that paper.

### Axis 3: the instruments (exact minDNF by LP-dual packing + verified covers; nu and tau)
1. Allender, Hellerstein, McCabe, Pitassi, Saks, "Minimizing DNF formulas and AC0 circuits given a truth table",
   ECCC 2005/126, journal 2008: "It is well-known that Min-DNF can be viewed as a special case of Set Cover,
   and that the greedy Set Cover algorithm can be applied to Min-DNF to produce a DNF with O(logN) times as
   many terms as the optimal." And: "Masek proved Min-DNF to be NP-complete in the 1970's."
   MATCH TEST: the demand side (exact minDNF) is the named problem TT-MinDNF (Quine 1952; Masek 1979); the
   set-cover/LP reading is standard. The record's ADD: LP-dual packing WITNESS rungs with integer covers
   verified over ALL 2^n inputs, on the SAT_n ladder, plus the nu/tau hypergraph instruments.
2. Oliveira, Pich, Santhanam, "Hardness Magnification Near State-of-the-Art Lower Bounds", Theory of Computing
   2021 (CCC 2019): "Roughly speaking, an anti-checker is a bounded collection S of inputs associated with a
   hard function f such that any small circuit C differs from f on some input in S." And: "it was established in
   [LY94] that any function f : {0,1}n →{0,1} that requires circuits of size s admits a collection Sf
   containing O(s) strings that is an anti-checker against circuits of size roughly s/n."
   MATCH TEST: the antichecker term and its existence theorem pre-exist (Lipton-Young 1994; OPS). The record's
   banked Run 813 verdict already scoped this: the name is pre-existing, the deltas are the explicit certified
   constructions and the strata data. Run 177: "no antichecker was EVER instantiated in the surveyed literature."
3. Hypergraph vocabulary: Gyárfás and Lehel, Combinatorica 1983: "The transversal number, packing number,
   covering number ... of hypergraphs are denoted by r, v, ..." (packing = max pairwise disjoint edges;
   transversal = min hitting set). And a 2026 cousin, "Block Sensitivity and Certificate Complexity of Rotation
   Symmetric Boolean Functions", arXiv 2610.17100: "the sensitive-block hypergraph at a necklace is decomposed
   into cyclic difference families indexed by opposite-value necklaces, so that certificate complexity is its
   transversal number and block sensitivity is its matching number."
   MATCH TEST: tau-as-transversal and nu-as-packing of a per-object hypergraph is a KNOWN READING in other
   function families (necklaces). The record's carrier-level difference-structure hypergraph, its minimal-mask
   structure and the K-pair co-certificate are the specific new composition.
   VERDICT Axis 3: instruments are VARIANT-level: Min-DNF known (set cover, NP-complete, greedy), the
   antichecker known (existence-only), tau/nu-as-transversal/packing vocabulary exists elsewhere; the exact
   certified minDNF-ladder-with-verified-covers and the explicit antichecker construction program are not found
   published.

### Axis 4: the corridor / supply-demand framing
1. The LP primal-dual reading is textbook (Set Cover packing/covering LPs). Gyárfás-Lehel 1983 define exactly
   the tau-vs-nu trade ("r-bound ... f(x) such that r(H) <= f(v(H))") for hypergraph families.
   MATCH TEST: supply-vs-demand as packing-vs-covering is a known general form; the corridor's specific
   objects (the rung ladder keyed at 2s+1, the maxI supply, the 2(s+1) size accounting) are not found as a
   published race. Known form, new instance.
   VERDICT Axis 4: VARIANT (framing known in kind, instance new).

## VERDICT
VARIANT, with one object-level KNOWN-AS component. Scoped honestly to the searched corpus:
- SPECIES LEVEL (Axis 5): the object's species, a SAT decision function over a binary encoding of formulas
  with encoding-length accounting and Lean certification, is PUBLISHED (Yianni-Allahyar, arXiv 2611.30887,
  Nov 2026). The record's novelty claims must scope around it: it is not the same encoding, not the same
  instruments, but it is the same species with a published linear circuit lower bound.
- COMPONENT LEVEL: prefix-free formula-code-as-language with failed-decode classes: not found (Axis 1).
  Exact minDNF demand: named and known (Quine, Masek, Allender et al); the record's certified
  witness-rung ladder: not found. Antichecker: term and existence known (Lipton-Young 1994; OPS 2019/2021);
  explicit certified constructions: not found (consistent with the record's own Run 813 scoping).
  tau/nu hypergraph reading: vocabulary exists elsewhere (Gyárfás-Lehel 1983; the 2026 necklace paper);
  the record's carrier instruments: not found.
- COMPOSITION: the full composition (prefix-free padded encoding + three-class decode provenance + minDNF
  ladder + packing/cover corridor) is not found anywhere.

## COST CONSEQUENCE
1. The species being published (2026, gate elimination, linear bound) lowers the distance on Axis 5: the toy's
   species is no longer unpublishable-per-se; a demand-side theorem ON THE SPECIES exists in a sibling encoding
   via a different technique. Downstream expected cost of everything sat on the species-level claim DROPS
   (the species is workable); the cost of the record's DELTAS claims is UNCHANGED provided each novelty line
   scopes to encoding + instruments + corridor and not to the species.
2. One row must be added to the record's citation map (out of scope here; this file banks it): the
   Yianni-Allahyar preprint is the nearest published object-level sibling and was not in the Run 177 survey,
   Run 797 novelty page, or Run 813 Q10 sweep.
3. Run 1089's theorem-level negative (no published magnification theorem instantiates the corridor's
   inequality) is UNTOUCHED by this check: the new sibling is not a magnification theorem and does not
   instantiate the demand inequality.

## THE FALSIFIER (C2): the shape of a missed hit, and the second pass
- The naming under which the object would hide: "binary-encoded SAT", "SAT decision function", "3-SAT
  function", "encoding-sensitive circuit lower bound", "Lean-certified SAT family", "truth-table census".
- Second-pass queries fired with different vocabulary (both returned the hits above):
  1. "padded binary encoding formulas SAT instance family circuit lower bound toy truth table census"
  2. "subcube cover packing number Boolean function certificate complexity hypergraph transversal"
- A further residual: an exact prefix-free formula-code language could still hide under "universal code for
  Boolean expressions" or "formula strings language" in a venue not indexed by the engines used here. The
  negative stays SEARCHED, not ABSOLUTE (Fig 8 :39).

## QUERIES FIRED (the searched closure, both passes)
Pass 1: (1) prefix-free encoding Boolean formula satisfiability language prefix code SAT strings; (2) exact
DNF minimization LP dual packing covering certificate minimum DNF; (3) anti-checker complexity Pich Santhanam
hardness magnification definition; (4) language of satisfiable formulas encoding Kolmogorov complexity
self-delimiting decode string into formula; (5) Minimizing DNF formulas ECCC 2005/126 authors; (6)
self-referential Boolean formula encodes itself satisfiability diagonal.
Pass 2: (7) padded binary encoding formulas SAT instance family circuit lower bound toy truth table census;
(8) subcube cover packing number Boolean function certificate complexity hypergraph transversal.

## ALL-FIGURES COMPLIANCE TABLE (each referenced this loop, line quoted verbatim before the verdict)
| Figure | Governing line (verbatim) | Application here |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | Each axis is its own slot; per-axis verdicts kept separate, no aggregate score. |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | The object-level hit (Axis 5) is the cheapest and possibly most decisive check; it was aimed exactly where the cost sat. |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | The check was run before any downstream loop inherits an unverified novelty premise. |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What crosses up here is the method of the match test; the sibling's specific bound is not imported as a receipt. |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | The novelty guard on the species is now partial: the mint's delta claims narrow, which is the guard working. |
| Fig 6 | :30 "outward: does another frame already hold it? ... Cast it in effect terms." | This loop IS the outward question, cast in effect terms (species/components/composition). |
| Fig 7 | :36 "A chain of mirrors is one long room." | Two search passes with different vocabulary; the second room differed from the first. |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | The Axis 1 and composition negatives are SEARCHED-scoped, not absolute. |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go." | The Axis 5 hit is the lookup: the frame that holds the species is named. |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | The match tests quote the sibling's own text; nothing here verifies the record's claims, it locates them. |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated: eight queries, five axes, the venues read. |
| Fig 12 | :46 "A bond is the typed relation between two operands." | Species, encoding, instruments, corridor are the bonds; the ingredient list alone is not the claim. |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." | Components known, composition not: exactly the gap this check measured. |
| Operators | :68 "Seven tests separate the eight named here." | The match tests are the named separations; a failed test is a finding, per axis. |
| Symbols | :53 "|φ| ... How much it costs to state φ, under a declared code." | The cost consequence section states each verdict's price in the record's declared currency. |

## RECOMMENDATION
Accept the verdict VARIANT (species known-as since Nov 2026; components variant; composition new, searched).
Route: (i) bank the Yianni-Allahyar sibling into the record's citation map on its own run (not here);
(ii) scope every downstream novelty claim to encoding + instruments + corridor; (iii) the Axis 5 sibling's
technique (weighted gate elimination + F2 degree) is the cheapest next inward probe for the toy's general-circuit
side, to be read under the PT-8 discipline before any further mint consumes the species claim.
Unknowns named: unindexed venues (SEARCHED not ABSOLUTE), the full text of arXiv 2611.30887 beyond the quoted
sections, and whether any Chinese-language venue holds the prefix-free-formula-language object (the Axis 2/5
sibling group is China-based).
