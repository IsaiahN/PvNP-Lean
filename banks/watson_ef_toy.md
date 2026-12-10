# WATSON EF-TOY RULING — the premise builder's EF piece: the four-piece artifact

(WATSON design pass, 2026-12-07, for TASK B1 per the agent instruction set §2 TASK B1 —
the scope REVISED to one design pass + one build campaign, the E-hardness cadence: "the
E-hardness toy and the s=2–5 strata each landed in HOURS once the definitions existed".
Derived from the instruction set, PremiseTerms.lean's `PremiseEF` (the parameterized bound
term — NAME only), PremiseEHardToy.lean (the artifact cadence's precedent), the landed
Statement.lean language chain (Form/evalF/satF/parseLenF), and the record's EF corridor
(lines 860-887, 1022-1027: EF not p-bounded is OPEN — "EF p-bounded would give NP=coNP;
no known route to prove it; no win-win"). No P=NP or P!=NP claim anywhere. The premise is
not discharged; the artifact is the toy's own EF-vs-Frege separation, named honestly.)

---

## THE FIVE-LINE HEADER

- **DECIDES**: if the four pieces land → the EF premise advances NAME → NAME + TOY ARTIFACT
  (the print chain's premise-side datum: a toy-EF system exists as an inductive datatype
  with a PROVED separation instance — the extension rule is LOAD-BEARING at the toy scale:
  one sequent is toy-EF-provable and provably NOT provable in the extension-free fragment).
  The next act is the scale question (the n-atom generalization where size-k growth becomes
  non-trivial — named, not staged). If the soundness inductions fail → the rule set's
  bookkeeping is wrong → fix ToyEF.lean before any separation spend. If the failure were
  structural (the separation unprovable), the EF premise's toy form would need a different
  instance family — that would be banked, not ground. Both outcomes change the act; run it.
- **HOURS**: hours, the demonstrated cadence: defs ~150 lines; two soundness inductions
  (~240 lines of mechanical rcases over 13/11 constructors); the separation ~120 lines;
  zero kernel decides (the arithmetic in the generator, never in the kernel — kernel_lessons
  §1).
- **PRIOR CASE**: PremiseEHardToy.lean's shape (defs + accounting + instances, axiom-audited
  at the certified norm — NAME → NAME + TOY ARTIFACT in one pass); the toy's own
  parseLenF/sat_a3_pt patterns (concrete simp over the landed language chain); the landed
  negation-tower law (satF_neg_neg: the even towers collapse value-wise — the record's
  runs 203/219, the EF toy's odd/even datum's cousin).
- **ANALOGUE**: the real EF's defining ingredient (the extension rule — the record's own
  identification, line 860-867: the Pich-Santhanam corridor's Condition II is EF's
  provability; "EF p-bounded would give NP=coNP", line 1022). The toy's EF-vs-Frege
  separation mirrors the field's EF-vs-Frege gap the way the toy's DNF-strata mirror
  circuit-class growth (run 240's layer framing: the method transfers, the data-source
  changes character).
- **LIMIT**: named precisely. (i) The toy's extensions do NOT compress — the named
  subformula `eR f` carries its definition inline in the encoding; real EF's power (a small
  atom standing for a huge definition, with the definitions proof-side) is the
  named-not-landed gap. (ii) The toy's substrate is 2-atom — over it, toy-EF is
  truth-table-p-bounded (every valid sequent over formulas of encoding size ≤ m has a
  toy-EF proof of size O(m)); the size-k growth separation therefore CANNOT be non-trivial
  at 2 atoms — the honest instance is the SYSTEM separation (EF vs the extension-free
  fragment), and the size-growth content of "EF not p-bounded" stays the Target proper's
  open side (PremiseTerms' parameterized `PremiseEF`: the proof relation and size measure
  are its named-uncrossed parameters). (iii) No P vs NP consequence is derivable; the
  conditional stays conditional; run 210's verdict stands.

## THE CENSUS FIRST — what the toy-EF needs from the landed substrate

1. **The language chain**: Statement.lean's `Form`/`evalF` (the two-variable toy language)
   — the EF toy's formula language is its generalization: `EForm` = the toy's forms PLUS
   the extension's named subformula `eR f` (the single added ingredient's carrier).
2. **The semantics**: `evalE` (the defined reading: `eR f` evaluates to `evalE f` — total,
   structural, no fuel) and `evalFreeE` (the extension-free reading: `eR f` is an
   uninterpreted atom valued by a valuation `v`) — the two readings ARE the separation's
   two sides; the landed `evalF` pattern is the 2-atom case (a glue lemma ties them).
3. **The proof objects**: inductive datatypes `ToyEFProof` (13 rules) and
   `ToyFregeProof` (11 rules — the mechanical clone minus the two `defAx` constructors);
   sequents as antecedent/succedent lists; the ax rule membership-based.
4. **The size measures**: `efPSize`/`frPSize` (structural node counts);
   `efEnc`/`efEncL` (the toy's own prefix-free encoding costs, the parseLenF bit-cost
   pattern); `pBoundedToy` (piece (b)) as a Prop-def in the toy's own linear-band form
   (the dnf_size_band shape: size ≤ c * encoding + c).

## THE REFUTER, PRE-REGISTERED (the must-fail discipline)

- The separation instance must-fail check: the toy-EF side must remain a CONSTRUCTIVE PROOF
  OBJECT (landed as a term, size 6) and the fragment side an IMPOSSIBILITY (via the
  fragment's soundness + an explicit invalidity valuation). If the negative side silently
  became a construction (or the positive side a vacuity), the formalization is wrong. The
  pre-registered failure probe: `no_frege_Astar` must be provable WITHOUT any
  size-restriction hypothesis (the fragment proves NO proof at all of the target — if a
  proof existed, soundness would catch it; the target's invalidity under one explicit
  valuation is the refuter).
- The premise's conditional stays conditional: `PremiseEF`'s parameters (the proof
  relation, the size measure) are NOT instantiated by this artifact — the toy-EF is the
  toy's own system, not the record's EF corridor; discharging the premise by redefining it
  would be the minted-term abuse the record's reversers name (run 119).

## THE FOUR PIECES (the exact shapes)

(a) **`ToyEF`** (ToyEF.lean, defs): `EForm`; `evalE`/`evalFreeE`; `ToyEFProof` (13 rules:
    ax, lfls, lneg/rneg, lconj/rconj, ldisj/rdisj, wkl/wkr, cut, defAxL/defAxR — the
    defAx pair IS the extension ingredient: the defining equations as initial sequents);
    `ToyFregeProof` (11 rules, the fragment); `efPSize`/`frPSize`; `efEnc`/`efEncL`;
    `pBoundedToy`; `SeqValid`; the substrate glue (`evalE` agrees with the landed `evalF`
    on the eR-free Form-fragment translation).
(b) **`pBoundedToy`** (in (a), landed as def + ONE instance): the toy-EF separation proof
    is p-bounded (`efsep_pbounded`, c=1, size 6 ≤ 12 = 1·enc+1) — the def is the naming;
    the instance is the datum.
(c) **THE SEPARATION INSTANCE** (ToyEFSep.lean, all proved):
    - the target formula `Astar := eR (¬va ∧ va)` (the named contradiction — the toy's own
      value-collapsing form, the satF_neg_neg family's cousin);
    - `efsep_proof : ToyEFProof [Astar] []` — the constructive object, size 6
      (defAxL + cut of (lconj∘lneg∘ax); `efsep_size : efPSize efsep_proof = 6` := rfl);
    - `Astar_valid : SeqValid evalE [Astar] []` (the toy's own truth-table check: `eR`
      evaluates to its definition, which is constantly false);
    - `Astar_frege_invalid : ¬ SeqValid evalFreeE [Astar] []` (the explicit valuation
      v := fun _ => true — the extension-free reading values the named form as an atom);
    - `no_frege_Astar : ¬ ∃ p, ToyFregeProof [Astar] []` (the fragment's soundness +
      the invalidity — THE MASS ARGUMENT: the soundness induction is the toy's own
      leaf-mass shape);
    - `efsep_main : ToyEFProof [Astar] [] ∧ ¬ ∃ p, ToyFregeProof [Astar] []` — the
      separation, both sides banked.
(d) **The axiom audit** (scripts/PrintAxiomsEF.lean): the expected profile — the defs and
    the accounting at [propext, Quot.sound]-ish; the soundness theorems and the separation
    at the certified norm (Classical.choice may spend in the ∃-witness routing; the
    member-arguments are constructive).

## THE DECIDE-COST MAP

| Piece | Kernel decides | Proof mass | File |
|---|---|---|---|
| defs + glue | none | 1 small induction (the evalE/evalF glue) | ToyEF.lean |
| two soundness theorems | none | 2 inductions × 11–13 mechanical cases (rcases + simp) | ToyEFSound.lean |
| the separation | one concrete arithmetic check (6 ≤ 12, simp + omega) | the proof object (a term) + 3 small proofs | ToyEFSep.lean |
| the audit | none | #print axioms × 6 | scripts/PrintAxiomsEF.lean |

No chunking needed (no kernel enumeration — the mass argument is the soundness induction,
not a scan). The chunked-pattern discipline applies if the scale-chain later enumerates
proof spaces (the enumeration-completeness route — named, not staged).

## THE BUILD ORDER — RUN RESULTS (2026-12-07, same session)

ToyEF.lean → ToyEFSound.lean → ToyEFSep.lean → the audit — **ALL FOUR PIECES LANDED**
(olean + fresh timestamps; logs ef_toy_build1–9.log + ef_toy_axcheck.log in Temp\opencode,
unique names, one worker):

- `ToyEF.olean` — the definitions (piece (a) + (b)'s def), landed 10:24.
- `ToyEFSound.olean` — the two soundness theorems (the mass argument), landed 10:34.
- `ToyEFSep.olean` — the separation instance (piece (c)), landed 10:39.
- The axiom audit (scripts/PrintAxiomsEF.lean, `lake env lean`; ef_toy_axcheck.log) —
  **PASSED, all ten heavy names within [propext, Quot.sound]** — propext-only:
  evalE_evalF, efsep_proof, efsep_size, Astar_valid, Astar_frege_invalid;
  [propext, Quot.sound]: toyef_sound, toyfrege_sound, efsep_pbounded, no_frege_Astar,
  efsep_main. Classical.choice was NEVER spent — the witness routing stayed constructive.

Probe lessons banked (for the next session's generator discipline):
- Proof objects are Type-valued inductives ("proof objects as an INDUCTIVE DATATYPE" is
  literal): a Prop-valued inductive cannot define a size measure into Nat (the
  large-elimination restriction) — and a `theorem` cannot conclude a Type — the
  constructive object lands as a `def` (ef_toy_build5/8).
- `∃ p, ToyEFProof ...` over a Type-valued predicate is not a Prop — the Prop-level form
  of the separation is `Nonempty` (one field: the object itself; ef_toy_build7/8).
- The multi-premise `induction` cases bind ALL constructor fields before the IHs
  (`| rconj Γ Δ f g p1 p2 ih1 ih2`, ef_toy_build1's cascade).
- `List.mem_cons_self` takes no explicit arguments in 4.36; `simp` normalizes
  `false || x` to `x`, so the ldisj soundness case routes through
  `by_cases` + `Bool.or_eq_true_iff` on the DEFINED disjunction (ef_toy_build4/5).

## THE HONEST ADVANCEMENT (what the landing establishes and does not)

**Establishes**: the EF premise advances NAME → NAME + TOY ARTIFACT — a toy-EF system
exists as an inductive datatype with a PROVED separation instance: the extension rule is
load-bearing at the toy scale (one sequent is toy-EF-provable — constructively, size 5,
p-bounded in the toy's linear band — and the extension-free fragment proves NO proof of
it at all, by the fragment's soundness plus an explicit invalidity valuation). This is
the print chain's premise-side datum, the same shape as PremiseEHardToy's.

**Does not establish**: the Target proper (EF not p-bounded at scale — the record's
Krajicek-Razborov conjecture, line 1022-1023: "EF p-bounded would give NP=coNP; no known
route to prove it") remains open: the toy's extensions do not compress, the toy's
substrate is 2-atom and truth-table-p-bounded, and the size-growth content of the
premise is the named scale question (`towerM`'s family, staged nowhere). The toy-EF is
the toy's own system, NOT the record's EF corridor — PremiseEF's abstract parameters
(the proof relation, the size measure) stay named-uncrossed. No P=NP or P!=NP claim;
the conditional stays conditional; run 210's verdict stands. NO P VS NP CLAIM. Circle.
