# LeanReceipts — our receipt artifact

The tether record's own receipt-generation pipeline, in the VP-VNP artifact discipline:
claims and proofs separated, axiom purity machine-checked, the gap between claimed and
proven visible by design.

## What is claimed vs proven

- **Statement.lean** — definitions (the toy SAT encoding, DNF circuits, antichecker sets)
  and the receipt statements. Imports nothing but Lean core.
- **Solution.lean** — the proofs. What is PROVEN.
- **Rung2.lean** — rung two's proof: the dual certificate (the uniform measure on the 3 ON
  points, M = 1, mass 3 > 2) as `Pointwise3`/`stepSat`/`geo_gen` + the 8-case pigeonhole.
  PROVEN, kernel-certified.
- **Challenge.lean** — the proven statements with `sorry` in their place, mirroring the
  frontier. What is CLAIMED. The gap between Challenge and Solution/Rung2 is the artifact's
  honest frontier (currently: rung three).
- **Chunk12.lean** — the n=12 witness by chunked certification (16 x 2^16 balanced checks).

## The receipts (all kernel-certified, dual grounds agreeing with Python brute force)

1. `receipt7`   — COLLAPSE at n=7: SAT_7 has a 3-term DNF.
2. `receipt8`   — WITNESS at n=8: 3 points kill every 1-term DNF (6,561 patterns).
3. `receipt10`  — COLLAPSE at n=10: 13-term DNF (1,024 inputs).
4. `receipt10w` — WITNESS at n=10: 3 points kill every 1-term DNF (59,049 patterns, balanced).
5. `receipt_s2wall` — the s=2 wall at n=8: the covering pair that kills the 3-point set.
6. `receipt_general` — **WITNESS for every n >= 4**: the canonical 3-point antichecker,
   PROVEN by case analysis (five miss-cases + the covering case). No enumeration.
7. `receipt_rung2` — **WITNESS at n=8, rung two**: no 2-term DNF is correct on the 5-point
   set A5. The dual certificate: every subcube avoiding the OFF points covers at most one ON
   point (M = 1), total mass 3 > 2; a 2-cover would give mass at most 2. Kernel-certified,
   axioms [propext, Quot.sound].
8. `receipt_rung3` — **WITNESS at n=8, rung three**: no 3-term DNF is correct on the 6-point
   set A6 (= A5 plus a3 = '10101000'; the SAME two OFF points). The dual certificate: M = 1
   over all 6,113 admissible subcubes, total mass 4 > 3; the 4-points/3-cubes pigeonhole.
   The extraction: the deterministic restart-0 greedy at s=3 (the 5-point predecessor still
   admitted the 3-cover ['01******', '100*****', '101001**'] - a3 breaks it).
   Kernel-certified, axioms [propext, Quot.sound].

## Scope honesty (the hard rule)

These are toy receipts: a proxy circuit class (DNF terms), explicit small encodings.
They are NOT, and do not bear on, P vs NP. The four premises of the real witness
(EF not p-bounded; S1_2-provable anticheckers; E-hardness; OWFs) remain open, each
priced at the frontier (the record: TETHER_VPVNP_TRANSFER_RECORD.md, runs 171-187).

## Verify

```
lake build
lake env lean scripts/PrintAxioms.lean
```

Expected: the build reports `sorry` warnings from Challenge.lean only; PrintAxioms names
only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — `Quot.sound` appears
only in the general proof (through `List.replicate`'s membership machinery).
