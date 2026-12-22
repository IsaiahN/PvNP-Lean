# Clock-free Phi increment 15: PhiP-tower crossing discharged; Sharp-vs-Ψv5 identification refuted (straight family)

Decision (dial-or-zoom): ZOOM into the visited-trajectory
stratum (Ψv5's guard-clamped visited sums are the target
form; term-shape identification, not a dial).

Task 2 — PhiP-tower-vs-gadget: DECIDED positive (15a,
kernel, standard trio):

- `PhiStepP_precTower_ge`: LB lower bound for PhiStepP at
  precTower d (adaptation of `PhiStep_precTower_ge`; same
  prec term shape, via `PhiStepP_leaf` query component and
  `PhiP_prec_eq`).
- `PhiP_cross_rep2` (m ≥ 4): gadgetSq1-form at
  k = m²+2m+10 and gadgetSq0-form at k0 = m²+2m+9 are below
  `PhiP (k*k) (precTower 4) (pair m m)`, via
  `PhiP ≥ LB 4 m` (PhiP_succ + PhiStepP_precTower_ge) and the
  loop_10b LB chain (`LB4_gt_rep`, `rep2_le_bound`,
  gadget ≤ k*k). Bound-form crossing for the PhiP component
  at rep2; actual side tmCost = (k², 0) is banked separately
  (`sq_cross_precTower4` family, loop_09). The loop_12 named
  PhiP-tower term is closed.

Task 1 — identification PhiAssemblySharp ≤ C·Ψv5: REFUTED
(15b, kernel, trio). `EBprecG`/`Ψv5aux`/`Ψv5` replayed
verbatim from BothCollapseShadow (Ψv4 section EBprecG;
loop_collapse_27 Ψv5aux/Ψv5; read-only sister):

- `Ψv5aux_succ_zero`: Ψv5aux at `.succ` is 0 at every budget.
- `Ψv5aux_straightNest_zero` / `Ψv5_comp_straightNest_zero`:
  Ψv5 at `.comp (straightNest d) .succ` is 0 for all d, F, x
  (induction on budget; comp clause sums the two vanishing
  terms, cf at the clamped visited input).
- `PhiAssemblySharp_pos`: Sharp > 0 everywhere (closed-form
  factors positive).
- `not_PhiAssemblySharp_le_mul_Psi5_comp_straightNest`:
  for EVERY C, d, F, x, `PhiAssemblySharp ≤ C * Ψv5` fails
  at this family — denominator 0, ratio infinite at every
  depth. Hence no identification of the form
  `PhiAssemblySharp ≤ C * Ψv5-form` with any constant exists;
  the Ψv5 visited/clamped form and the Sharp closed
  envelope form are incomparable in this direction (reverse
  Ψv5 ≤ C·Sharp not claimed here).
- Numeric kernel computations of Ψv5 at precTower4 reps /
  satCode s = 1..4 were NOT banked: Ψv5 evaluation goes
  through the WF-recursive OEvalnQ clamp `min (out0Val cg x
  F) (F-1)` (kernel decide stuck, cf. loop_14 measured
  reasons; equation-lemma evaluation at those instances would
  need a Ψv5aux unfolding package). The straight family
  decides the identification direction definitively without
  them; satCode/precTower numeric ratios remain unnamed.

Native inventory: grep `native_decide` = 0 in file (unchanged
from loop_14); final full-file serialized build EXIT=0, all
axiom prints standard trio, 0 sorryAx.

No claim beyond comparisons/crossings as stated. Persistence
UNKNOWN full sense; minimum stays 7. No P=NP/P≠NP claim.
