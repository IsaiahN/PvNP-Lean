# Clock-free Phi increment 16: Ψv5 ≤ C·Sharp refuted — variants incomparable both directions

Decision (dial-or-zoom): ZOOM into the visited-trajectory
stratum (Ψv5 prev-chain sums vs Sharp closed envelope,
structural, not a dial).

Task 1 — reverse comparison: REFUTED (16a+16b, kernel,
standard trio). No constant C in (codeSize, F) form
dominates Ψv5 by C·PhiAssemblySharp, even at the fixed code
`.prec .query .query` and fixed fuel 100:

- Ψv5 lower bound (`Ψv5_lower_pow`): `(j+1)^t ≤ 2^t · t! ·
  Ψv5 (t+1) (.prec .query .query) (pair a j)` for all t, j, a.
  The EBprecG prev-chain at fuel t+1 sums the previous fuel
  level over all rounds, giving polynomial growth in snd of
  degree t+1 (telescope bound for power sums
  `telescope_sum_le`, `(j+1)^(t+1) ≤ (t+1)·Σ_{i≤j}(i+1)^t`
  via `(i+1)^(t+1) ≤ i^(t+1) + (t+1)(i+1)^t`).
  Supporting lemmas: EBprecG unfolding/prev-sum
  (`EBprecG_ge_prev_sum`), precqq output-zero
  (`prec_query_query_out0`), out0Val dichotomy
  (`out0Val_precqq_dichotomy`: success ⟹ 0, failure ⟹ input),
  EBprecG monotonicity in prev/fuel for query codes
  (`EBprecG_mono_query`, guard transfer via fuel persist),
  precqq fuel monotonicity (`Ψv5_precqq_fuel_mono`).
- Sharp upper bound at the same code/fuel
  (`Sharp_precqq100_le`): `PhiAssemblySharp 100 (.prec
  .query .query) (pair 0 (j+1)) ≤ 9·(j+1)^76` for j+1 ≥ 256,
  via `Env_precqq100_le`: the envelope at precqq is a triple
  pair-nest `pair x (pair x (pair x x))`, `x = (j+1)^2`, so
  Env ≤ (j+1)^18 (pair ≤ (max+2)^2 steps), SharpSub =
  3·(Env+3)²·(√Env+3)²·3 ≤ 9·(j+1)^76.
- `not_Psi5_le_const_mul_Sharp_precqq`: ∀ C ∃ j,
  `C · Sharp 100 precqq (pair 0 (j+1)) < Ψv5 100 precqq
  (pair 0 (j+1))` — at t = 99, Ψv5 ≥ (j+2)^99/(2^99·99!)
  while Sharp ≤ 9(j+1)^76; choosing j+1 > 9·C·2^99·99! makes
  the ratio exceed C (exponent gap 99 > 76). Corollary:
  `not_exists_const_Psi5_le_mul_Sharp_precqq`.

Combined with loop_15 (`Sharp ≤ C·Ψv5` refuted ∀C at
straightNest comp family, Ψv5 = 0 < Sharp): the Sharp closed
envelope form and the Ψv5 visited/clamped form are
incomparable in BOTH directions, with kernel counterexamples
in each direction. No transfer of the certified Ψv5 bound
(BothCollapse loop_27/29/30) to a clock-free Sharp bound via
constant comparison exists.

Task 2 — propagation: none (comparison refuted). Substitution
dispositions remain exactly as banked: squared/product
inputs discharged for min-form Phi and for PhiAssemblySharp
own-file (loops_11–14, kernel), odd-at-satCode discharged
for Sharp only (loop_13) and refuted for min-Phi (loop_14),
PhiAssembly (non-Sharp) crossings not claimed. A3 stands as
assembly-by-cases with per-variant bounds (loop_08 target);
sharpness stays per-clock (A1/A2 own it).

Build-protocol disclosure: the 16b serialized build could
not obtain a fully quiet window for ~45 minutes of polling
(a sister room's hour-long `lake build ScratchB437` in a
separate temp project, started 05:14, plus a sqbound repo
build). The build was run after a repo-scoped quiet check
(no lean/lake process referencing this repo's project by
absolute path) with elapsed-only contention (106s vs
usual ~40s); both builds reached EXIT=0 and no artifact
corruption was observed (`lake env lean <file>` writes no
shared oleans). All other loop_16 builds (16a) were fully
serialized. Axiom prints are unaffected: 89 prints, all
standard trio, 0 sorryAx, native grep = 0.

No claim beyond comparisons/counterexamples as stated.
Persistence UNKNOWN full sense; minimum stays 7. No
P=NP/P≠NP claim.
