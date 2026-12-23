# Loop settlement_dial_17: M1/M2/M5/M6 first ground tests executed (exact stall/failure terms)

Scope: Tier C frontier link, test-execution round. No P=NP/P!=NP
claim, no TC0 claim; milestone-only labels carried. HEAD at
start: dial_16 `907c13d6`, clean for our files. M7/M8 not
attempted this round (dispositions carried from dial_16 §2,
noted in §5).

## 1. M1 EXPONENT-FIT TEST on dial_13 adversarial family: FAIL by resolution + vacuity terms (both horns recorded)

Test as specified dial_16: candidate speedup forms = banked
survivor composition (meta classes §19) measured against
`O(2^n/n^c)` deciding SAT for depth-d size-n^c circuits on
random-subset Maj instances (m=n gates Maj(S_j), |S_j|=n/2,
top Maj).
- Satisfiable side: all-ones assignment satisfies every gate
  and the top gate ⇒ SAT witness found by one evaluation,
  O(size). Exponent fit is **vacuous** on unplanted instances:
  no speedup algorithm is distinguished there. Exact term:
  witness 1^n, cost Θ(size).
- Acceptance-route decider (survivor composition): an
  o(1)-error acceptance estimator cannot decide SAT in
  general: acceptance of a satisfiable circuit can be as
  small as 2^{−n} (unique witness), below any o(1) resolution.
  Exact term: resolution gap 2^{−n} vs o(1). So dial_13's
  acceptance-cost refusals do not directly give SAT-decision
  refusals, and acceptance survivors do not give M1 either —
  the two problems separate here.
- Planted-UNSAT variant (gates forced to a contradictory
  pattern via thresholds, top AND): DPLL/frontier search
  state count is the dial_13 treewidth term ≥2^{Ω(n)}
  (candidate-internal heuristic for search-based speedup
  forms; no unconditional lower bound against arbitrary
  algorithms claimed — that is M1 itself, open). Form-based
  speedup (meta classes) fails exponent fit on this variant
  by that term; algebraic speedup forms are not in the
  survivor composition and remain M1's open content.
Named field: `MissingLemma_CircuitSATSpeedupHyp` (§23:
decideSAT/runtime/fast/correct). Disposition: **(c) still
open; test executed with the two exact terms above** (vacuity
on SAT side, resolution 2^{−n} for acceptance-route, treewidth
term on planted UNSAT). No speedup form fits.

## 2. M2 BARRIER PRE-TEST: composition stalls at wire grade (exact term)

Executed test: instantiate transfer schema with dial_09
`SepTc0Wire` (estimator on wires ≤ n^{1+δ(d)} class + named
transfer field to `SepTc0Wire` conclusion). Target conclusion
of M2 shape needs the wire-*unbounded* diagonalization:
NEXP language vs P/poly (all poly-size circuits, wires
Θ(n^{c+1})). Stall term (exact): budget ratio
`n^{c+1}/n^{1+δ(d)} = n^{c−δ(d)} → ∞` for every fixed δ(d)<c,
already at c=1 (ratio n^{1−δ(d)}). The §23 field
`MissingLemma_NexpNpTransferHyp.transfer` would have to
strengthen the class in that step; SepTc0Wire's conclusion
predicate (`memTc0Wire`) does not imply the P/poly-grade
statement, and no banked theorem bridges the wire gap —
the composition `nexpNpTransfer_conditional` (§23) is exactly
the named field, uninhabited. Disposition: **(c) still open;
pre-test executed: stall at wire grade, term n^{c−δ(d)}**.
Arteche barrier form (census M2): the composed statement
would first have to yield NEXP⊄P/poly-grade content; at wire
grade it yields only the dial_09 milestone — pre-test FAIL
for any transfer candidate built solely on SepTc0Wire.

## 3. M5 EF WITNESS: acceptance-statement formalization; F_repMaj conjunct (i) dead by poly pairing proof

Formalization (candidate-internal): for circuit C let
AccStmt(C) := "Σ_{x∈{0,1}^n} C(x) = K_C" as an EF tautology/
theorem family; efSize(C) = minimal EF proof size.
Premise shape (Pich–Santhanam form, census M5): (i) w^k(f)
not p-bounded ⇔ efSize not ≤ n^k for any fixed k along the
family; (ii) w^k_n(f) tautological. §23 field
`MissingLemma_EFWitnessHyp` binds exactly this shape
(`premise_not_polybounded`, `premise_tautological`).
Test on F_repMaj^d: acceptance statement is
Σ_x Maj_n(x) = 2^{n−1}. Poly-size EF proof exists by the
pairing symmetry x↔¬x (Maj(¬x)=¬Maj(x) for odd n), formalized
by induction on n with O(n) steps of poly-size inferences
over the counting recursion — candidate-internal proof
sketch, same status as dial_16's PHP term (standard fact:
PHP has poly EF proofs). Hence conjunct (i) is **false** for
F_repMaj, exactly as for PHP: F_repMaj accepted as a worked
refutation family. On the dial_13 adversarial family, no poly
EF proof of the acceptance statement is exhibited (proof
search = counting, dial_08/13 terms), so (i) is plausibly
true there — but conjunct (ii) plus a *found* proof is what
an estimator would need, and proof search has no runtime
bound (named search term = efSize lower bound on that
family, unproved here). Disposition: **(c) still open;
EF route gives an estimator on no family beyond those
already trivial by symmetry/DP (F_repMaj, PHP-shaped) —
exact term: poly pairing proof kills (i) there, proof-search
cost kills utility on adversarial family.**

## 4. M6 COOK–RECKHOW PRE-TEST: no estimator saving from simulation survival (exact terms)

Executed test: suppose proof system P for acceptance
statements with lowerBound(P) (against P). Estimator saving
would require short P-proofs of acceptance statements on the
adversarial family (search over proofs ≤ 2^{O(|proof|)}).
Simulation-survival direction is the wrong way: if P
simulates EF then lower bounds against P are *stronger*
(harder to prove), and short proofs in EF for F_repMaj/PHP
(dial_16/§3 terms: poly EF proofs) transfer to P —
any candidate LB based on PHP/F_repMaj families is dead in
every P simulating EF (exact survival-test failure term:
poly EF proof size). On the adversarial family no short
proof in any banked system is exhibited; proof-search
runtime ≥ proof length with length exponential-scale
conjectured (labelled, same term as §3). Hence simulation
survival yields no estimator saving on any banked family:
saving would need short proofs exactly where counting is
hard. Named field: `MissingLemma_CookReckhowForallHyp`
(§23 `forall_lb`). Disposition: **(c) still open; pre-test
executed with failure terms above** (PHP/F_repMaj poly-proof
transfer kills those candidates; adversarial family gives
no short proofs to search).

## 5. M7/M8 (carried, not attempted this round)

M7 Route A: disposition (c) from dial_16 §2 stands (finite
decide pre-test specified; M7 ⇒ M1 corollary relation noted
in dial_16). Dial_17's M1 test adds: any RouteAObject would
in particular decide planted-UNSAT variants in poly time,
contradicting nothing banked — the treewidth term in §1 is
search-form-specific, not an unconditional barrier to M7.
M8: (c) stands (overhead-exponent test on
tm2_execute_translateCodeExt specified dial_16; not run).

## DOPPLER

Cluster: M-test terms. N_before 4 ESTIMATE (M1 fit, M2 stall,
M5 witness family, M6 survival); N_after 4 ESTIMATE
(resolution/treewidth terms named; wire-ratio stall term;
efSize search term; simulation-transfer term) — count
unchanged, contents sharpened; net 0; zoom +1 (test level);
error_named yes (2^{−n} resolution; n^{c−δ(d)} wire ratio;
poly EF pairing proof; −0.180004-class independence terms
carried). ETA undefined.

## §Receipts

- Build: wrapper (`-Mode Run -Owner settlement-dial`) → BUILD-END
  EXIT=0 for §23 append (third attempt; attempt 1: CircD kind
  error `Nat → Type` vs `Type` in MissingLemma_EFWitnessHyp
  structure params, attempt 2: same binder in its projection
  theorem; both fixed in-file, no content change). Warnings
  linter-only on final build.
- Axioms: all `#print axioms` (114 incl. four new §23 prints)
  subsets of trio or none (`nexpNpTransfer_conditional`,
  `cookReckhowForall_conditional` axiom-free); `sorryAx` none;
  source grep `sorry|admit` no hits (pre-commit check).
- HEAD at start `907c13d6` (dial_16); sister commits landed
  during the loop (finish-check tip `7f85ab41`); our files only.
- Numerics: none new (test terms are analytic/banked:
  all-ones witness, 2^{−n} resolution, wire ratio n^{c−δ(d)},
  poly EF pairing proof sketch for F_repMaj acceptance).
