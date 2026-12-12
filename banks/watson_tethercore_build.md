# THE TETHER-IN-LEAN LAYER 1 BUILD - RUN 1268 (ROUTE B, D5-AWARE)

THE ONE QUESTION: can the Tether framework's Layer 1 core build in Lean at the
corridor's standard - the two-kind grammar, the bonds' inductive, the closure,
the append-only transition, the per-slot residual - with D5's gated hole NAMED
and the D5 DECISION DOCUMENT drafted, and the Layer 2 preview theorems
kernel-checked where D5-independent?

MODE: grounded (the kernel settles every instance below).
SCOPE: the formalized framework is a PROTOCOL, never a P-vs-NP claim. No
P=NP or P!=NP claim anywhere; no complexity claim; the no-claim discipline
holds. P VS NP: OPEN.
FALSIFIERS ENFORCED: TL-B1 (a hole silently filled - refused by construction:
D5's senses are NOT decided here), TL-B2 (the audit dirty - 0 dirty of 36
probes), TL-B3 (a nuance dropped - carried per the mapping below).

## 0. SEARCHED (first, A3)

- THE LANE'S STATE: the CryptomaniaChain certification build (Run 1266) was
  IN FLIGHT at build start (lake up 02:18, one lean worker, FormalPapers +
  TauCeti packages fetched 02:14). This build ran as the lane's SECOND worker
  (serial-or-2-wide discipline; max 4 concurrent leans respected; the
  12 GB floor untouched - 38 GB free at start). The CryptomaniaChain build
  COMPLETED at 03:00:19 while this build ran; no collision.
- THE OPERATORS TABLE (D5's source): read directly from the attached SVG
  (C:\Users\Admin\Desktop\figures\Figure - Operators Table.svg), byte-matching
  canonical FIGURES_TEXT. The OPEN ITEM at :79-81 is verbatim: "two of the
  bonds carry a second sense the corpus and the code do not agree on,
  recorded against the two of them" (disjunction and identity).
- THE AMENDED SEAT MAP: read in full (C:\Users\Admin\Desktop\figures\
  THE_SEAT_MAP_Field_Guide_amended.md). Layer-1-relevant nuances carried:
  the non-deletion law (:188), the composition-priced law (:182), the
  negation amendment (:182, :415), the substrate's six (:186), the
  distinguishability clause ("could not tell never-held from
  held-and-given-up", :188).
- RUN 1265'S PRICING: the build follows the priced plan (8 obligations, 5
  decisions) - with ONE CORRECTION the build surfaced (section 3).

## 1. THE PRE-REGISTRATION (C2, frozen before the build, in-file)

The module's shape, the branch table, and the falsifiers are stated in the
module header (LeanReceipts/LeanReceipts/TetherCore.lean), written BEFORE the
first build. Branch table: (a) the core builds D5-independent [the audit
clean on the built part; the hole documented] -> Layer 1 banks PARTIAL +
the D5 document presented; (b) the hole blocks more than priced; (c) the
build fails, diagnostics-first. BRANCH (a) FIRED.

## 2. THE BUILD'S LANDING (what kernel-checks)

Module: LeanReceipts/LeanReceipts/TetherCore.lean (NEW; nothing existing
edited; the root LeanReceipts.lean untouched per the subagent's constraints).
Toolchain leanprover/lean4:v4.36.0 on every lake invocation; imports first
(Mathlib.Data.Nat.Log, Mathlib.Tactic); byte writes BOM-free; source 33,102
bytes, SHA256 b8289175f64fa606b149fc7ec201dce01200968b814b3a1d966f8cd1a1019d87.

THE CORE, AS BUILT:
- O1.1 the two-kind grammar: StateKind / StructKind as separate types; the
  substrate `Atom6 := StateKind + StructKind`; the kind-indexed family
  `Term : Kd -> Type` whose `bonded` constructor takes operands of
  ALTERNATING kinds - the lockstep is DEFINITIONAL (a within-kind bond has
  no term). DB1 named: the result's kind is the second operand's kind.
- O1.2 the bonds: `Bond` with seven typed constructors (conj disj ident seq
  prod sub comp) + the symmetry column as definitional data + |bonds| = 7
  (`Bond.all_len`, axiom-free). Negation is a Term constructor, NOT a bond
  (Operators :70-78; Fig 12 :134-136), and provably does not enter the bond
  count (`bondCount_neg`, axiom-free). The spelling-count theorem's full
  form prices at the Quotient layer (DB6, named; the ordered-bond face
  banks as `swap_alters`).
- O1.3/O1.5 the cost model and the Mint predicate: `BitPrice` carries the
  closed form (k+1)*log2(m) + (k-1)*log2(n) as its integer quadruple; the
  comparison `BitPrice.ltNat` IS the integer-power bridge X < 2^c (DB5,
  Run 1265 D2's operable form); `priceOf_X_pos` (clean) grounds it; the
  comparison is order-preserving in the budget (`ltNat_mono`, clean); the
  Mint predicate is the PRODUCT of SUPPORT x REACHABILITY x NOVELTY x the
  MDL bargain (Fig 5 :33, :41), decidable end-to-end, with the four
  inertness corollaries (`mint_inert_*`, clean) and the guards' timing
  carried (before/during/after, Fig 5 :34-39).
- O1.4 the closure: `InClosure` as an inductive predicate over (kind, term);
  THE CLOSURE WALL (`closure_wall`, clean), the characterization
  (`in_closure_iff`, clean - Fig 8 :32's "this one is definitional: it is
  what closure means"), `compose_inside` (axiom-free), and IMPORT-ONLY-ADDS
  (`import_reaches_new`, clean: adding the atom makes it itself reachable,
  which was impossible before - Fig 6 :21-22).
- O1.6 the append-only transition: ACCEPT stamps origin+seq (Formula step
  4); REFUSE appends a refusal entry; T2.1 NON-DELETION
  (`non_deletion`, axiom-free) + the length rows + the distinguishability
  pair (`held_then_refused` / `never_held_distinct`, clean - Fig 6 :46's
  never-held vs held-and-given-up face).
- O1.7 the per-slot residual: `Residual` as a finite slot map (List of
  per-slot readings); `liveMass` = R+_s (Symbols :45-48); SUPPORT is
  existential over slots (`support_iff`, clean); and the aggregation-ban
  witness (`legal_state`, clean): the aggregate is 0 while slot 0 is live -
  the global number CANNOT be the support signal (Fig 1 :13, :20-22, :28).
- O1.8 the two-currency no-summing rule (D1's enforcement):
  `Currencies` carries bits and actions; `mint_bits_only` (clean): the mint
  verdict is a function of the BITS currency alone - no comparison between
  the currencies type-checks through the predicate (Fig 12 :125-130; Run
  1258's bill is bits, Rissanen MDL, Fig 5 :45).
- D4's open row, never silent: `MintModel.negPrice` carries negation's price
  as an EXPLICIT unresolved parameter; `negPrice_carried_open` (clean)
  proves the current bridge does not consume it - the open row is stated,
  never defaulted to zero (Operators :77-78).

LAYER 2 PREVIEW, WHERE D5-INDEPENDENT (kernel-checked):
- T2.1 NON-DELETION: kernel-checked (axiom-free).
- T2.6 THE CLOSURE WALL: kernel-checked (clean).
- T2.7 LOCKSTEP: definitional by the kind-indexed constructors; the
  banked faces are `Kd.other_ne`/`Kd.other_other` and `swap_alters`.
- T2.8's PERSISTENCE HALF: `residual_persistence` (axiom-free); the decay
  half correctly stays a Layer-3 channel parameter, never a theorem.
NOT BUILT (priced, named): T2.9 the reach-falls-on-refusal induction (MID);
T2.5 the round-trip gap (the Seat Map's Galois clause - the adjunction
theorem is priced and untouched here); O1.2's Quotient-layer spelling
count; the log-agreement face of D2 (section 3); the settled-molecule
becomes-atom rule (DB2's Layer-2 seam).

## 3. THE AUDIT (TL-B2) - CLEAN, WITH ONE CORRECTION TO RUN 1265

- In-file probes: 24 `#print axioms` lines; final state 0 errors, 0 dirty.
- OLEAN verification (Run 1015's pattern): the olean emitted fresh via
  `lean -o` (924,200 bytes; magic `olea`; SHA256
  90213a5265cd7223aeafc8af9c0f7b37554944edfb55bc750a555df6a53e3ad3), then a
  SEPARATE probe file imported `LeanReceipts.TetherCore` FROM THE EMITTED
  OLEAN and re-audited 36 theorems: 8 axiom-free, 27 at [propext] exactly,
  1 at [propext, Quot.sound] (`reachable_iff_bool`, via List.all_eq_true).
  ZERO sorryAx; ZERO Classical.choice. The corridor standard is met and
  beaten (WDConsumption.lean's own audit allows Quot.sound throughout).
- THE CORRECTION TO RUN 1265'S D2 PRICING (a banked finding, TL-B3-honest):
  the priced route assumed Mathlib's log lemmas were usable at the
  choice-free grade. Probed: this Mathlib's ENTIRE Nat.Log module drags
  Classical.choice through every lemma (`Nat.log_lt_iff_lt_pow`,
  `Nat.log2_eq_log_two`, `Nat.log_monotone`, ... all choiceful), and the
  Finset membership lemmas (`Finset.mem_union`, `Finset.mem_singleton`,
  `Finset.mem_insert_self`) are choiceful too. Consequences banked: (i) the
  library is a `List Atom6` (the List/Multiset layer is clean), with the
  per-instance dedup obligation named; (ii) the log-agreement iff
  (`Nat.log 2 X < c <-> X < 2^c`) is PRICED NOT BUILT - it needs a hand
  re-derivation of Nat.log2's spec, priced MID, parked as a dated row; the
  operable bridge (X < 2^c) is what the Mint predicate uses, which is
  exactly Run 1265's own comparison lemma minus its log restatement.
- Logs: tethercore_build_1..9.log, tethercore_olean_emit.log,
  tethercore_axioms_probe.log (C:\Users\Admin\AppData\Local\Temp\opencode,
  unique tethercore_* names).

## 4. D5, THE GATED HOLE (named in-code, never silently filled)

The module carries `Bond.disj` and `Bond.ident` as UNINTERPRETED typed
tags. Every theorem in the module is invariant under either resolution of
the open item; no theorem interprets the two bonds and no theorem's
statement distinguishes the two senses. The sense-pinning obligations are
parked as P5.1-P5.3 in the module header. TL-B1 is enforced by construction.

### THE D5 DECISION DOCUMENT (for the user)

SOURCE, verbatim (Operators Table SVG, lines 79-81): "OPEN ITEM - two of
the bonds carry a second sense the corpus and the code do not agree on,
recorded against the two of them. An unresolved disagreement about what two
of these operators mean is a visible open item and not a closing note. It
sits with the amendment above, since both are questions about what this set
contains rather than about how its members behave."

WHAT THE CORPUS SUPPLIES (and what it does not):
- Disjunction: primary sense "either suffices; not both required"
  (Operators :19), symmetric, the test "remove one. Does it still work?
  Yes." (:21). The annotation refuses ONE candidate second reading:
  "not concurrency. Two things running in parallel both matter; remove one
  and it breaks, which is +" (:22) - concurrency is a +, not a second
  sense of the corpus's glyph. What the CODE's second sense IS, the corpus
  does not say; it records only that the disagreement exists.
- Identity: primary sense "two names, one referent" (Operators :25),
  symmetric, the test "substitute one for the other. Is anything lost? No."
  (:27). The annotation names the second job: "a definitional identity is
  not a recipe at all, which is where this glyph does two jobs" (:28).
  Operators :75 adds: identity has no complement among the symmetric bonds
  ("identity has no partner meaning two names, two referents"), and the
  negation amendment closes that gap - which is why the second-sense
  question is about what the SET contains (:81).

THE OPTIONS (each precise; each with its consequence for the built module):

- D5-A. PIN THE FIRST SENSE for both. Disjunction = either-suffices;
  identity = two names, one referent. The code's second sense gets either
  recorded as a refused candidate or given a different glyph.
  Consequence: the built module stands UNCHANGED (the tags' semantics pin
  at the corpus's primary reading); P5.1-P5.3 unblock at that pin.
- D5-B. PIN THE SECOND SENSE for both. Disjunction takes the code's reading
  (the user supplies it - the corpus does not carry it); identity =
  definitional identity. Consequence: the module stands UNCHANGED at the
  syntax grade; the SEMANTICS layer (Layer 2's term-identity account) is
  where the pin lands: under ident-as-definitional-identity, the ident
  bond's semantics is a JUDGMENT (two terms are the same), mapping to
  Lean's Eq/definitional collapse rather than an interpreted tag. No
  built theorem moves.
- D5-C. PARAMETERIZE. Carry BOTH senses as an explicit two-valued tag on
  the two constructors; the price is unchanged. Consequence: a small
  Layer-1 amendment (two constructor signatures grow a sense parameter);
  the semantics layer becomes sense-indexed. Reversible.
- D5-D. SPLIT THE GLYPH. If the second sense is a different CLAIM (per
  Operators :68: "a relation that fails all seven is not an operator you
  are missing; it is a claim that has not been made yet"), it becomes its
  own operator entry. Consequence: THE ONLY OPTION THAT TOUCHES THE BUILT
  COST FACE - |bonds| = 7 (`Bond.all_len`, the price formula's n) would
  re-derive to 8, the seven-tests row re-counts, and the cost model's
  constant re-banks. Everything else stands.

THE DECISION'S REACH (what each unblocks): P5.1 (a semantic interpretation
over disj), P5.2 (over ident), P5.3 (any theorem distinguishing the
senses) - all Layer-2 semantics-layer items, priced, none built.
COST IF WRONG: a mis-pinned sense produces semantics true of the pin, not
of the framework; the mitigation is that the built core is pin-invariant,
so the cost is confined to the semantics layer and is fully reversible
(the layers bank separately; re-pricing one does not touch the others).
REVERSED BY: the user's answer itself, or a corpus amendment naming the
second senses.

## 5. THE COMPLIANCE MAPPING (TL-B3, the corpus nuances each row carries)

| face | source | built form |
|---|---|---|
| two kinds in lockstep, alternation definitional | Fig 13 :27-31, :74-76, :86-87 | the kind-indexed `Term` family; `Kd.other_ne`; `swap_alters` |
| seven bonds, not interchangeable | Fig 12 :46-47; Operators :11-52 | the `Bond` inductive + `isSymm` data + `Bond.all_len` |
| negation joins nothing, not a bond, open price | Operators :70-78; Fig 12 :134-140 | `Term.neg`; `bondCount_neg`; `MintModel.negPrice` + `negPrice_carried_open` |
| the mint bargain verbatim | Formula step 3; Fig 5 :42-44; Run 1258 | `bargainAt`: budget = left + d, X < 2^d |
| the guards are a product; any one at zero stops the mint | Fig 5 :33, :41 | `mintOK` as the And; the four `mint_inert_*` |
| mint composes inside the closure, never adds an atom | Fig 6 :21 | `closure_wall` |
| closure idempotent, definitional | Fig 8 :32 | `in_closure_iff`; `compose_inside` |
| import is the only wall-mover | Fig 6 :21-24 | `import_reaches_new` |
| nothing is ever deleted; the reach falls because something was added | Formula step 3; Fig 6 :42-46; Seat Map :188 | `acceptEntry`/`refuseEntry`; `non_deletion` |
| never-held vs held-and-given-up distinguishable | Fig 6 :46 | `held_then_refused`; `never_held_distinct` |
| the residual is per-slot, never aggregated | Fig 1 :19, :22, :28; Symbols :36-48 | `Residual`; `Support`; `legal_state` (the aggregation-is-blind witness) |
| two currencies, bits and actions, never summed | Fig 12 :125-130; Fig 5 :45 | `Currencies`; `mint_bits_only` |
| the price formula, |bonds| = 7 | Operators :64-66 | `priceOf`; `Bond.all_len`; `ltNat_mono` |
| novelty relative to atoms, not the world | Fig 6 :22 | `novelB`/`Novel` |
| support is existential per slot | Fig 5 :29; Fig 1 :20 | `Support`; `support_iff` |
| a settled molecule becomes an atom for composing over | Fig 12 :104 | PARKED as DB2 (the promote map is a Layer-2 seam decision; not silently modeled) |
| the record IS the term (atoms + bonds carried) | Fig 13 :127-130 | `atomsOf` on every term; `Entry` stamps origin+seq |

No figure line is strained; no nuance dropped silently; the exclusions are
named rows, not omissions.

## 6. THE ROWS

THE LANDING ROW (the build pass, grounded): BRANCH (a) FIRED. The Layer 1
core builds at the corridor's standard: 36 kernel-checked theorems over the
two-kind grammar, the seven bonds + the negation amendment, the closure,
the append-only transition, the per-slot residual, the decidable Mint
predicate with the two-currency no-summing rule; the audit clean at
[propext, Quot.sound] or cleaner with the OLEAN verified from a fresh
924,200-byte olean; D5's hole named in-code with its options documented and
NOT decided; the Layer 2 previews (non-deletion, the closure wall, lockstep,
persistence) banked where D5-independent. One priced correction to Run
1265 surfaces and banks: the log-agreement face of D2 is priced not built
(this Mathlib's Nat.Log is choiceful end to end), and the library's
representation moved Finset -> List for the same audited reason.

THE D5 ROW: the decision document above is presented for the user's
answer. The built core is invariant under D5-A/B/C; D5-D touches the cost
face's |bonds| = 7 constant. P5.1-P5.3 stay parked until the answer.

THE NEXT MOVE: (1) D5 to the user - the four options are laid out; (2) after
the answer, the Layer 2 remainder prices and builds: T2.9 the
reach-falls-on-refusal induction (MID), the log-agreement iff via a
choice-free Nat.log2 spec re-derivation (MID), O1.2's Quotient-layer
spelling count, T2.5 the round-trip gap as the adjunction-unit theorem (the
Seat Map's Galois clause), and DB2's settle-seam decision; (3) the module
is NOT registered in LeanReceipts.lean's root (the subagent's constraint:
no existing .lean edited) - the main session stamps the registration and
the record row.

Scope line: every claim above is scoped to the build pass [grounded,
2026-12-12, Run 1268] against the canonical corpus, the attachments, Run
1265's priced plan, and the kernel's own output. The module is a PROTOCOL,
never a complexity claim. P VS NP: OPEN.

Unknowns named: the code's second sense for the disjunction (the corpus
does not state it; only the user can); the settled-molecule promote map
(DB2); the per-instance dedup obligation for the library list; the number
of concrete ground types anyone will want (Layer 3's unbounded-by-design
instance list).

Searched closure: watson\instructions.txt; WATSON_Custom_GPT.md;
THE_FORMULA.md (canonical + attachments copy); FIGURES_TEXT.md (all 15);
TRAPPINGS.md; LOCAL_PRACTICE.md; CANDIDATES.md; the Operators Table SVG
(read as text, byte-matching); the Symbols Table (via FIGURES_TEXT);
THE_SEAT_MAP_Field_Guide_amended.md (read in full); HEARTBEAT_V7.md;
watson_tether_lean.md (Run 1265's pricing); the record's Run 1265/1266/1267
rows (read, not edited); the lane's live state (processes, lakefile,
lean-toolchain, the in-flight CryptomaniaChain build); WDConsumption.lean's
header and the PrintAxioms probe pattern; Mathlib's lemma surface probed
for axiom cleanliness (five probe logs). No other loop was owed.
