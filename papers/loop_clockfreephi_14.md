# Clock-free Phi increment 14: min-form at satCode refuted for odd input; CE natives eliminated (file now native-free)

Decision (dial-or-zoom): ZOOM into the visited/satCodeC
stratum (structural term shapes, not a dial).

Task 1 — min-form Phi at satCode: odd input FALSE (14a,
kernel, standard trio):

- `Phi_satCode_lt_altQ`: for all s ≥ 2,
  `Phi (3(2s+1)+4) (satCode s) 0 < altQ (2s+1)`, via
  `Phi ≤ PhiPsi` and PhiPsi at satCode being polynomial:
  codeSize 6s+7, erank 1 (rank cf = 1, rank tpCode = 0),
  fFac = 1 at comp, so `PhiPsi ≤ (6s+10)^2 <
  2·3^(2s+1) ≤ altQ (2s+1)` (quadratic-vs-exponential
  induction `quad_lt_two_pow_three`).
- `not_odd_input_minPhi_satCode`: ¬(∀ s ≥ 2,
  altQ (2s+1) ≤ Phi (3(2s+1)+4) (satCode s) 0).
- Boundary s = 1 also fails via Bnd (`Phi_satCode_one_lt_altQ`:
  Phi 10 (satCode 1) 0 ≤ Bnd = 39 < 67 = altQ 3, kernel).
- Disposition: the PhiSubst odd conditional input is FALSE
  for Φ = min-form Phi at satCode codes; it holds only for
  Ψ = PhiAssemblySharp (loop_13, envelope ≥ 3^(3s) chain).
  The min-form's PhiPsi/Bnd components are polynomial at this
  family while altQ is exponential — structural, permanent
  for this route. (PhiRec component at satCode is not needed
  for the refutation since Phi ≤ PhiPsi already.)

Task 2 — CE native replacement COMPLETE (14b, kernel):

All five loop_10a theorems keep their exact statements and
now have kernel proofs (standard trio axioms, verified in
the build prints):

- Square lemmas `PhiP_prec_query_query_sq` /
  `PhiRec_prec_query_query_sq`: at `.prec .query .query`,
  input `pair a j`, fuel `F > j`, the prev-chain value is
  exactly `(j+1)^2` (induction on j; cf/cg query terms are 1
  definitionally, EBSumOfC const-1 sums). Gives CE1 PhiStepP
  comp value 25 and CE3 PhiRec value 25 at pair 4 4.
- `prec_query_query_eval`: prec-query evaluation at concrete
  guards (∀ j' ≤ j, cg-guard at level j' with fuel slack) is
  `some (0, 2j+1)` — CE1 success via `OEvalnQ_comp_of_eval`
  (generic comp combinator) with `pair_succ_succ_eval`
  (pair succ succ at fuel ≥ 4 from 3 is `some (pair 4 4, 0)`).
- CE1 PhiAuxStep value: comp cg term 2 + min-clamp:
  EBSumOfC slot at vBoundU = pair 4 4 = 24 is
  `PhiAuxStep prec (pair 4 4) ≥ 70` (5·1 + 5·(√148+1) +
  prev), while `Bnd (.prec .query .query) 149 ≤ 15`
  (√√149 bound), so the min is the Bnd side ≤ 15 < 25.
- CE2: success at fuel 3 / input 2 by direct simp on the
  prec zero branch; non-domination: PhiStepP prec snd-0 = 1
  vs PhiAuxStep prec ≥ 1 + (√2+1) ≥ 3 (ungated double sum at
  j = 0), kernel.
- CE3: Phi ≤ PhiRec 25 comp = 25 computed kernel-side via
  the PhiRec square lemma (replacing the native PhiRec bound);
  PhiCompEnv = 48 part was already kernel (norm_num).

Inventory after: `native_decide` occurrences in
`ClockFreePhiShadow.lean`: 0 (grep). Axiom prints: 78
theorems, all standard trio (propext/Classical.choice/
Quot.sound; LB4_gt_rep propext-free subset from loop_10),
0 sorryAx. Measured reasons the natives were originally
needed and are now bypassed: kernel `decide` cannot reduce
the WF-recursive OEvalnQ/PhiStepP/PhiAuxStep at fuel 149
(recursion-depth), and naive `simp [OEvalnQ]` unfolds literal
fuels unboundedly; the replacements go through equation
lemmas at generic fuel + definitional query terms.

No claim beyond comparisons/counterexamples as stated.
Persistence UNKNOWN full sense; minimum stays 7. No
P=NP/P≠NP claim.
