# ROOM BS pass note — `lean/RandomInjToy.lean` (the sole NAMED-NOT-BUILT item)

Status: LANDED (this writer stamps the artifact facts; the main session stamps
the record). OLEAN built EXIT 0.

Scope at all times: finite/TOY receipt of the Room AA designed band only. NOT
general-grade slot (ii), NOT the audit atom, NOT the BGIRSV12 asymptotic (a
published sketch, Run 1538, not rebuilt here). NO P=NP / P!=NP claim, NO circuit
lower bound (route ceiling), two grades never merged, the kernel is the arbiter.

## The representation fix (Run 1537's obstacle)

Run 1537 failed three ways: `Equiv.Perm (Fin K)`-coe enumeration STALLED kernel
`decide` reduction (K=7 and the K=5 chunk), an if-then-else Nat mismatch, and the
ASCII-exists parse trap. This build CHANGES THE REPRESENTATION: permutations of
`Fin 7` are enumerated by a concrete, computable insertion generator
(`permsAux`) producing a `List (List (Fin 7))`; entries are read with `getD`;
all arithmetic is plain `Nat` mod 7 (no `ZMod` quotient, whose atoms would add
`Quot.sound`; no `Equiv.Perm` Fintype). Kill/admission-style defs are `@[reducible]`
so decidability sees through them. `autoImplicit false`; big heartbeat/depth
limits for decide-heavy reduction.

## The design receipt (offline-verified in Room AA §6 and re-checked this pass)

Ensemble = all 5040 permutations of `Fin 7`. Adversary = a declared finite class
of four affine strategies g_j(v,y) = a_j v + b_j y + c_j (mod 7) with declared
query points; the adversary sees only the query value p(xq_j) and the challenge
VALUE p(x), never x. Bond: every declared strategy succeeds on at most
10080 / 35280 = 2/7 = (q+1)/K of (permutation, challenge) cells. Tightness:
g(v,y) = v + 6y = v - y (mod 7, i.e. the design's "v - 6y" at mod-7 coefficient 6)
at query point 0 attains exactly 10080. Offline Python re-check: over all 5040
permutations, the max affine strategy count is exactly 10080 = 2*7!, achieved at
query point 0; the declared set's counts are all <= 10080.

## Outcome — LANDED

- OLEAN: `lean/RandomInjToy.olean`, 140,200 bytes (source `lean/RandomInjToy.lean`,
  6,302 bytes). Built with
  `lake env lean -o RandomInjToy.olean RandomInjToy.lean` from `lean/`, EXIT 0.
- Axiom profile (7 theorems audited at the file bottom): `ensemble_card` and
  `bond_fraction` depend on NO axioms (fully clean); `bond_all_declared`,
  `tight_strategy`, `tight_isomer`, `below_bond`, `randomInjReceipt` depend on
  `[propext]` ONLY. 0 `sorryAx`, 0 `Classical.choice`, 0 `Quot.sound`,
  0 `native_decide` trusted axiom. Grade: named upstream allowlist (`propext`),
  clean of the forbidden atoms.
- Exact capstone statement:
  `RandomInjToy.randomInjReceipt : (∀ (j : Fin 4), successCount j ≤ 10080) ∧ successCount 0 = 10080`
- Supporting theorems:
  `ensemble_card : allPerms7.length = 5040`;
  `bond_all_declared : ∀ j : Fin 4, successCount j ≤ 10080`;
  `bond_fraction : 10080 * 7 = 2 * trialCount` (trialCount = 7 * 5040 = 35280,
  i.e. 2/7);
  `tight_strategy : successCount 0 = 10080`;
  `tight_isomer : successCount 3 = 10080` (the j=2-scaled isomer);
  `below_bond : successCount 1 = 5040` (non-vacuity of the declared class).

## Wave law / discipline

ONE corrected-representation build (the concrete list generator), no chunking
into repeated attempts. No files written other than `lean/RandomInjToy.lean`,
its `.olean`, and this note; scratch confined to
`C:/Users/Admin/Documents/PvNP-thread/`. No record append, no commit. Two grades
never merged; kernel is the arbiter; P vs NP: OPEN, no claim.
