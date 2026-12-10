# WATSON S1₂-TOY RULING — the premise builder's S1₂ piece: the bounded-arithmetic toy

(WATSON design pass, 2026-12-07, for the TERMINAL ITEM: the premise builder's S1₂-
provable-anticheckers artifact — the fourth premise's toy form, the WALKED-BACK TIER
(docs/premise_s12.html: the author's own words, quoted: "here I'll walk the claim back —
this one is derivative. If the general-s generator exists, its S1₂-provability is largely
verification work, not a career... Though if provability failed — if the correctness proof
genuinely couldn't be formalized in bounded arithmetic — that would be a deep fact about
the feasibility of proof itself. But it's contingent, not standalone."). The premise is
DERIVATIVE of the general-s generator: the generator's existence is the load; the
S1₂-provability is the verification. THE MUST-FAIL: the instance never silently discharges
the Target proper. NO P=NP or P!=NP claim anywhere — the walked-back tier stated
precisely: derivative, not career.)

---

## THE DESIGN QUESTION — what is the toy's S1₂? (the theory's definition decision)

The three candidates, priced:

- **(a) The landed toy-EF system AS the theory — REJECTED.** The toy-EF's 2-atom
  language cannot express the mass argument's content (the antichecker's rows' geometry,
  the s-DNF budget's arithmetic); the toy-EF's strength is the propositional-tautology
  derivations, while S1₂'s defining feature is the BOUNDED INDUCTION over arithmetic —
  the toy-EF is the toy's EF (the premise 3's instrument), not the toy's S1₂ (the
  premise 4's). Using it as the theory would conflate two premises — the granularity
  law's violation.
- **(b) A toy bounded-arithmetic theory — CHOSEN.** The toy's own arithmetic theory
  over the toy's Nat with the BOUNDED-INDUCTION schema as its defining rule: the
  induction principle indexed by the fuel budget (the toy's own parseLenF pattern —
  the induction up to the fuel bound, never unbounded). This is the honest S1₂ analog:
  the real S1₂ (Buss 1986) is the bounded arithmetic of poly-time functions whose
  defining feature is Σ₁⁰-bounded induction; the toy's analog keeps exactly that
  feature at the toy's own scale.
- **(c) The formalizability check — folded into (b)'s instance.** The provability
  instance's shape IS the check: the mass argument's arithmetic core (the union-bound's
  inequality chain) derived in the theory's bounded form — the instance's derivation
  demonstrates the bounded mold fits the arithmetic-core's steps.

## THE SUBSTANTIVE QUESTION — which landed correctness proof's S1₂-formalizability?

The landed correctness proofs, priced by their shapes:
- the mass arguments (the packing engine's `no_correctG` — the general-s mass
  contradiction, axiom-audited [propext, Quot.sound]): the ARITHMETIC core (the
  union-bound: covered ≤ s·b < total → the contradiction) + the foldl-arithmetic
  plumbing;
- the strata scans (the s=2–5/12 receipts' decides): the bounded enumeration's decides
  (the scan's verdicts — the certificate's resistance's computational checks);
- the antichecker witnesses' KILLS properties (the certificate's rows' killing
  properties).

**The first candidate: the mass argument's ARITHMETIC CORE** (the union-bound's
inequality chain — the simplest of the correctness proofs' shapes: the arithmetic
s * b < total → the contradiction). The full mass argument's formalizability (the
foldl-arithmetic's plumbing + the scan's load-bound) is the named next piece; the
arithmetic core's derivability in the theory is the first datum.

## THE FIVE-LINE HEADER

- **DECIDES**: if the four pieces land → the fourth premise advances NAME → NAME + TOY
  ARTIFACT (the walked-back tier, stated precisely: the derivative — the theory's
  bounded-induction schema landed + the arithmetic-core's derivation instance + the
  theory's soundness (the derivations are true-arithmetic — the S1₂-provability's
  verification's toy form)); the next piece: the mass argument's FULL derivation-tree
  (named, not staged). If the theory's soundness FAILS (a derivable-but-false
  arithmetic formula — the bounded-induction's overreach) → a deep fact about the
  toy's bounded theory, banked (the contingency's toy shadow: "a deep fact about the
  feasibility of proof itself" — the author's own contingency, at the toy's scale). If
  the instance's derivation fails → the theory's arithmetic-axioms' gaps → the theory
  refined. A ≠ B → run it.
- **HOURS**: hours (the E-hardness cadence — "hours once the theory's definition
  exists"): the language ~50 lines; the derivation-tree ~90; the soundness ~120 (the
  structural induction over the derivation-trees — ~10 cases, the bounded-induction's
  case via the arithmetic-induction over the fuel); the instance ~60 (the bounded-
  induction's concrete derivation + the arithmetic-core's chain); the audit.
- **PRIOR CASE**: the EF toy's landed system (ToyEF.lean — the inductive proof-system
  + the soundness pattern, 13 cases); the E-hardness toy's four-piece shape
  (PremiseEHardToy.lean — NAME → NAME + TOY ARTIFACT in one pass); the packing
  engine's arithmetic core (ApexPacking.lean's no_correctG — the mass argument's
  shape, axiom-audited [propext, Quot.sound]).
- **ANALOGUE**: S1₂ (Buss 1986) — the bounded arithmetic of poly-time functions, whose
  defining feature is Σ₁⁰-bounded induction; the toy's analog keeps exactly that
  feature (the fuel-bounded induction schema) at the toy's own scale. The theory's
  derivation-trees mirror the EF toy's (the inductive proof objects), the arithmetic
  mirror the packing engine's core.
- **LIMIT**: the toy's bounded theory is never evidence about the real S1₂ (the toy's
  Nat-arithmetic vs the real S1₂'s poly-time function-reasoning — the toy's scale and
  language are the toy's own); the derivative tier stated precisely (the premise's
  walked-back form: the generator's existence is the load; the S1₂-provability is the
  verification); the concrete arithmetic instance is the toy's first datum — the mass
  argument's FULL derivation-tree named not staged; the Target is NOT discharged.

## THE REFUTER, PRE-REGISTERED

What would refute the artifact: the theory's SOUNDNESS failing — a derivable-but-false
arithmetic formula (the bounded-induction schema's overreach: the derivation-tree's
axBInd rule deriving a false fuel-instance — the theory's inconsistency's toy shadow).
The discharge: the soundness theorem (the structural induction over the derivation-
trees, the bounded-induction's case via the arithmetic-induction over the fuel). If
the soundness fails, the artifact banks as the negative — the theory refined or the
contingency's toy shadow banked ("a deep fact about the feasibility of proof itself" —
the author's own contingency's toy form). The secondary refuter: the arithmetic-core's
instance's derivation failing (the theory's arithmetic-axioms' gaps — the defining
equations' insufficiency — the theory refined).

## THE FOUR-PIECE ARTIFACT (the exact shapes)

(a) **The theory's definition** (ToyS12.lean, defs):
    - `ATerm`: the toy's arithmetic terms — `aV (i : Nat)` (the variable), `aZ` (zero),
      `aS (t)` (successor), `aP (t u)` (addition), `aM (t u)` (multiplication);
    - `AForm`: the arithmetic formulas — `aFalse`, `aEq (t u)` (the equality atoms),
      `aLe (t u)` (the ≤-atoms), `aAnd (f g)`, `aImp (f g)`;
    - the semantics: `aVal : ATerm → (Nat → Nat) → Nat` (the variable's value by the
      assignment), `aSat : AForm → (Nat → Nat) → Bool` (the standard arithmetic
      semantics: the equalities/≤-atoms by the values, the ∧/→ by the Bool logic);
    - THE THEORY'S RULES as the derivation-tree `ToyS12Proof : AForm → Type` — the
      constructors: the arithmetic-defining axioms (`axAddZero`, `axAddSucc`,
      `axMulZero`, `axMulSucc` — the Nat's defining equations, the bounded
      arithmetic's defining axioms), the reasoning rules (`axLeRefl`, `axLeTrans`,
      `axAddLeAdd`, `axEqTrans`), the propositional rules (`axTrue`, `axAnd`, `axImp`,
      `mp`), and **THE BOUNDED INDUCTION** (`axBInd` — the S1₂'s defining rule: given
      the base instance and the step-instance for EVERY i (the ∀i-premise, the
      bounded-arithmetic's schema), the fuel-th-instance follows — the induction
      bounded by the fuel argument, never unbounded).
(b) **The provability definition**: the derivation-tree IS the provability —
    `ToyS12Proof f` (Type-valued, the EF-toy pattern: the proof objects as inductive
    datatypes so the structural measures are definable) — the derivability of f = the
    derivation-tree's existence.
(c) **ONE provability instance** (the mass argument's arithmetic core's derivability):
    - `s12_bind_instance : ToyS12Proof (the add-succ chain at the fuel budget)` — the
      bounded-induction's concrete derivation: the formula `v + succ fuel = succ
      (v + fuel)` (the add's recursion-chain's form — the mass argument's arithmetic
      chains' shape) derived via `axBInd` with the step-instance `axAddSucc` and the
      base-instance `axAddSucc` at zero — the S1₂'s bounded-induction's first
      concrete derivation;
    - the arithmetic-core's chain: `s12_core_chain : ToyS12Proof (the 2·s < total
      form at the concrete s=12 scale)` — the derivation via the mul/add axioms and
      the reasoning rules — the mass argument's arithmetic-core's first datum (the
      honest note: the chain's CONCRETE form — the full mass argument's general-s
      derivation named not staged);
    - the soundness: `aform_sound : ToyS12Proof f → ∀ v, aSat f v = true` — the
      theory's derivations are TRUE-arithmetic (the S1₂-provability's verification's
      toy form: the bounded-induction's derivations are sound — the refuter's
      discharge);
    - the premise binding: `premise_s12_toy : NAME-form` — the theory + the instance +
      the soundness as the premise's toy layer (the honest note: the mass argument's
      FULL derivation named not staged; the premise NOT discharged).
(d) **The axiom audit** (scripts/PrintAxiomsS12.lean): the expected profile —
    propext-free or [propext] (the arithmetic-defining equations are rfl-computable;
    the structural inductions are axiom-free) — the certified norm or stricter.

## THE DECIDE-COST MAP

| Piece | Kernel decides | Proof mass | File |
|---|---|---|---|
| the language + the semantics | none | trivial defs | ToyS12.lean |
| the derivation-tree | none | trivial def (the constructors) | ToyS12.lean |
| the soundness | none | ~10-case structural induction; the axBInd's case via the arithmetic-induction over the fuel | ToyS12.lean |
| the instances | none | the derivation-tree terms + the arithmetic chains | ToyS12.lean |
| the audit | none | #print axioms × 4-5 | scripts/PrintAxiomsS12.lean |

No chunking required (no kernel decides; the structural inductions are axiom-free).
The eraseDups ban: N/A.

## THE BUILD ORDER

ToyS12.lean (all four Lean pieces in one module — the E-hardness pattern) → the audit.
One worker. Logs `s12toy_*.log` in Temp\opencode; landing = olean + timestamp.

## THE HONEST ADVANCEMENT (what the landing establishes and does not)

**Establishes**: the fourth premise advances NAME → NAME + TOY ARTIFACT (the walked-
back tier, stated precisely): the toy's bounded-arithmetic theory exists as an
inductive derivation system with the BOUNDED-INDUCTION schema as its defining rule;
the theory is PROVEN SOUND (the derivations are true-arithmetic — the S1₂-provability's
verification's toy form); the mass argument's arithmetic-core has its first concrete
derivation instance (the bounded-induction's derivation + the arithmetic chain).

**Does not establish**: the Target proper (the general-s generator's correctness
proof formalizable in the real S1₂) — the toy's bounded theory is the toy's own (the
toy's Nat-arithmetic at the toy's scale, not the real S1₂'s poly-time function-
reasoning); the mass argument's FULL derivation-tree (the union-bound's foldl
plumbing + the scan's load-bound) is named not staged; the Target is NOT discharged
(the generator's existence — one tier up — is the career-bearing load; the
S1₂-provability is the verification that follows). The walked-back tier is honored
precisely: the artifact is the derivative's first datum, never a career claim. NO
P=NP OR P!=NP CLAIM. The filters remain filters. Circle.
