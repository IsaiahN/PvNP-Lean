# WATSON loop 3 — assistance search for the three remaining gaps (after v7, 0b81a773)

QUESTION: For (1) GAP_REAL_PPT existence, (2) GAP_CLAUSE3 residues (simulation
equivalence between the §11 code evaluator and §13 TM2 execution; an RR-constructive
checker machine for a filler), and (3) the §§11-14 axiom grade: does outside assistance
exist, and what work resolves each?
Effect terms: assistance that already exists in a pinned dependency changes the
instruction from build to bridge; assistance that exists only at a mismatched toolchain
changes it to port-with-risk; no assistance at frontier grade leaves existence open.

DOMAIN CENSUS: same partition as loops 1-2. D1 port/equivalence (actors: evaluators,
TM2 machines; currency: compiler-correctness effort; anchor: FormalPapers TM2 and
Mathlib PartrecCode), D2 existence (actors: triple-evading techniques; currency: class
strength; anchor: Williams algorithmic method), D3 axiom grade (actors: equation lemmas
of fuel-recursive evaluators; currency: proof-term dependencies; anchor: Mathlib evaln).

TETHER (primary, verbatim canonical text, read loop 1):
- Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :39 "So a search that finds nothing is never a proof of absence."
- Fig 8 :40-42 underivable vs unreachable-at-budget split (full quote loop 1).
Triangulated across Fig 5 (ordinary term), Fig 6 (import), Fig 8 (budget logic).

WORLD (secondary, opened and read this pass unless named unread):
- FormalPapers pinned checkout (in-tree, read loops 2-3): `BoolOracleFinTM2` oracle
  multi-stack TM with `step`, `BoolOracleTM2OutputsInTime`, polytime oracle combinators
  and relativized classes in `OracleClasses.lean`. Assistance: the TM2 model and its
  clocked-output API already exist at zero dependency cost; §13-§14 bridge to them.
  Remaining D1 work is a compiler-correctness simulation between §11 `OEvalnQ` and TM2
  `step`, plus query counting at whole-machine trace level.
- lean-complexity-theory (mcmorrod-web, README read this pass, repo not built or verified
  here): claims a complete formalized barrier tetrad at Lean v4.33.1 (BGS relativization,
  RR natural proofs, AW algebrization over all finite fields, locality barrier) including
  a Williams algorithmic-method module (`Fast Circuit-SAT implies NEXP not in P/poly`),
  zero sorry by its CI script. Assistance: a design/reference source for barrier
  formalizations and the Williams shape at machine grade. Risks: toolchain mismatch
  (v4.33.1 vs this project's v4.36.0 and module conventions) and unverified-by-us status;
  treat as a lead to audit, not an import.
- cslib-frontier README (read loop 2): machine-first complexity in Lean (Cook-Levin,
  IP = PSPACE listed). Assistance: second TM-grade source; pin risk as before.
- Williams 2025 (SIAM J. Comput., orthogonal vectors / win-win circuit lower bounds):
  searched this pass, publisher page unreachable, NOT opened; no claim rests on it.
  One arXiv guess this pass resolved to an unrelated paper and was discarded unread-for-purpose.

VERDICT (from the figures), per gap:
- Axiom grade: RESOLVED as inherited standard. Verified this pass: Mathlib's own
  `Nat.Partrec.Code.evaln_bound` audits at `[propext, Classical.choice, Quot.sound]`, the
  same trio as §§11-15. The grade is the project norm for evaluator lemmas, disclosed in
  the file header and audit. No further work: any proof unfolding fuel-recursive
  evaluators inherits it.
- Simulation equivalence (D1 residue): BRIDGE work, importable model exists. §15 adds the
  common interface half: intrinsic `OCode.queryFree` with independence for all query-free
  codes (`queryFree_eval_independent`), matching §13's TM2 independence. Remaining: a
  compiler-correctness simulation relating the two evaluations.
- Existence (D2): assistance improves the instrument, not the existence answer. The
  Williams algorithmic method is now available as a formalization lead (above) at ACC0
  grade; at general-circuit grade no triple-evading technique is known. Reversed by:
  a kernel-checked `TMBarrierSlot`, an impossibility proof over codes, or an audited
  port of the Williams module whose shadow test passes at frontier grade.

Closures searched: FormalPapers pinned tree (CountingComplexity), cslib-frontier README,
lean-complexity-theory README and module inventory, 2024-2026 lower-bound bibliography.
No P=NP or P≠NP claim; no circuit lower bound attempted or banked.
