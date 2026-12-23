# Clock-free Phi increment 18c: SALVAGE GREEN via -M 16384 — R1/R2/R4 verified

Status: GREEN. Loop_18 append committed (`ce56bb92`);
full-file wrapper build EXIT=0 at `-M 16384`, 95 axiom
prints, all standard trio, 0 sorryAx, native grep = 0.
Tier 3 extraction not needed. No loop_19 content.

Priority note (user correction, recorded): literal P=NP
settlement is the critical path; this close-out was
finished only to landed status and stopped.

## Tiered salvage evidence

- Tier 1a `-M 0`: EXIT=1, prints=75 — same deterministic
  GNU MP alloc failure during `Ψv5_lower_pow` elaboration
  (flag accepted, limit not binding / not the cause).
- Tier 1b `-M 16384`: EXIT=1 but prints=94 with a single
  error: `ClockFreePhiShadow.lean:10719:8: error: (kernel)
  excessive memory consumption detected` at
  `sharp_crossCode_d7` (kernel unfolding
  `PhiAssemblyEnv 25 crossCode 0` — triple pair-nest at
  precTower 7 computes ~45k-digit intermediates). All
  append prints already trio except that theorem (its
  failed kernel check left a self-referential print).
- Fix (append-local only): generic symbolic lemma
  `PhiAssemblySharpSub_ge_pow` ((E+3)^(rank+1) ≤
  SharpSub c E, kernel-checked without unfolding Env),
  `sharp_crossCode_d7` reproved through it +
  `rank_crossCode_ge_seven` + `le_PhiAssemblyEnv`.
- Tier 2: `#print axioms Ψv5_lower_pow` restored
  (uncommented, disclosure comment retained) and rebuilt
  with winning flags `-M 16384`: print now completes
  (95 prints total = loop_17's 90 + 5 append prints).

## R1/R2/R4 dispositions — VERIFIED

- R2 CLOSED: `sharp_sq0_cross_rep1` trio —
  sq0form(m*m+m+9) < Sharp((m*m+m+9)²)(precTower4)(pair m m),
  via `sharp_sq0_cross_all` (∀k) from banked
  `sharp_precTower4_crossing` + `gadgetSq0form_le_sq1form`.
- R4 CLOSED: `sharp_crossCode_d7` trio —
  altQ 7 < PhiAssemblySharp 25 crossCode 0
  (Sharp ≥ (Env+3)^(rank+1) ≥ 28^8 > 5467, rank ≥ 7).
  Dial-shaped: banked Sharp machinery decided it.
- R1 VERIFIED in-file (Sharp scope):
  `phisubst_hPhiRecCrossRep_sharp` trio,
  `phisubst_prod_cross_d7_sharp` trio,
  `phisubst_prod_cross_odd_sharp_satCode` trio.
  Remaining boundary (named, unchanged): literal
  application inside read-only PhiSubstShadow (unfolding
  altQP = altQ, gadgetSq1/Sq0, satCodeC = satCode,
  crossCodeC = crossCode there) not performed.
  Min-form satCode shape not resurrected (loop_14 refuted).

Doppler: N (named residuals R1/R2/R4) = 3 before loop_18;
after 18c: R2 closed, R4 closed, R1 discharged in-file
with cross-file literal boundary named = 1 residual
bookkeeping item (no mathematical open term in-file).
Loop_17 residuals R3 (PhiAssembly-nonSharp unclaimed, by
design) untouched.

Build note for future loops on this file: default memory
flags now alloc-fail deterministically at
Ψv5_lower_pow (prints=75); `-M 16384` via wrapper is the
recorded working configuration (also required for kernel
checking sharp_crossCode_d7-scale Env terms).

No claim beyond verified crossings/comparisons as stated.
Persistence UNKNOWN full sense; minimum stays 7. No
P=NP/P≠NP claim.
