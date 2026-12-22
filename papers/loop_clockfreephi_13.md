# Clock-free Phi increment 13: satCodeC Sharp input discharged, reverse comp domination refuted at every depth

Decision (dial-or-zoom): ZOOM to the satCodeC-code stratum
(structural lower-bound computation, not a dial).

Task 1 — satCodeC Sharp input DISCHARGED (13a, kernel, trio):

Definitions replayed from BothCollapseShadow loop_23
(read-only): `tpCode` (pair-succ nest), `tpVal`
(pair-1 iteration), `satCode s = .comp (.pair (precChain 1)
.zero) (tpCode (3s))` — same construction as PhiSubst's
`satCodeC`; `precChain` already shared. Shape-match stated;
cross-file instantiation into PhiSubstShadow not performed.

- `rank_satCode = 1`, `codeSize_satCode = 6s+7` (∀s).
- `env_satCode_ge`: `PhiAssemblyEnv F (satCode s) 0 ≥ 3^(3s)`
  for s ≥ 1, any F. Chain: comp envelope charges cf at input
  `max 0 (vBoundU F (tpCode (3s)) 0)`; Env dominates its input
  (`le_PhiAssemblyEnv`); `tpVal t ≤ vBoundU F (tpCode t) 0`
  (pair monotonicity); `tpVal (t+1) ≥ 3^(t+1)` (pair 1 b ≥ b²).
- `sharp_satCode_ge_altQ` / `sharp_satCode_odd_input`:
  `altQ (2s+1) ≤ PhiAssemblySharp (3(2s+1)+4) (satCode s) 0`
  for all s ≥ 1 (hence s ≥ 2 as PhiSubst requires), since
  `altQ d ≤ 3^(d+2)` (from `altQ_eq`) and
  `Sharp ≥ (Env+3)^2 ≥ (3^(3s))^2 = 3^(6s) ≥ 3^(2s+3)`.
  The PhiSubst odd conditional input is therefore TRUE for
  Ψ = PhiAssemblySharp at satCode codes (replayed defs);
  loop_12's "named open" is closed on the Sharp side. It
  remains open for Ψ = min-form Phi at satCode codes (no
  Phi-at-satCode lower bound claimed; Phi ≤ Sharp is the
  wrong direction).

Task 2 — comp general-C domination, reverse direction
REFUTED at every depth, even on successful trajectories
(13b, kernel, trio):

- `straightNest d` (succ, then comp with succ): 
  `PhiStep_straightNest` (0 for any prev/F/x, induction) ⇒
  `Phi_comp_straightNest_succ`: min-form Phi at
  `.comp (straightNest d) .succ` is 0 for all d, F, x, while
  `PhiCompEnv > 0` (`PhiCompEnv_pos`, loop_11).
- `not_PhiCompEnv_le_mul_Phi_straightNest`: for every C, d, F,
  x, `PhiCompEnv ≤ C * Phi` fails — ratio infinite at every
  depth; no explicit C' in (codeSize, F) exists. The
  erank-vs-rank exponent-gap analysis is moot for the reverse
  direction: the obstruction is the PhiRec = 0 stratum of
  straight code against always-positive PsiEnv envelope terms.
- `comp_succ_succ_success` (kernel, `simp [OEvalnQ]`): the
  d = 0 instance succeeds at fuel 3, input 0, some (2, 0);
  `not_PhiCompEnv_le_mul_Phi_of_success` restates loop_11's
  refutation at this successful instance. Success restriction
  does not rescue the reverse.
- Forward direction unchanged from loop_11:
  `Phi ≤ C * PhiCompEnv` with explicit
  `C = codeSize(comp) * (sqrt F + 3)^erank(comp)`.

Native disclosure: exactly the five loop_10a CE theorems
carry `Lean.ofReduceBool` (carried, not subsumed); all
loop_13 theorems kernel/trio. Final full-file serialized
build EXIT=0, 75 axiom prints, 0 sorryAx.

No claim beyond comparisons/crossings as stated. Persistence
UNKNOWN full sense; minimum stays 7. No P=NP/P≠NP claim.
