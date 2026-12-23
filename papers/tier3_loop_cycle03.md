# Tier-3 relocation loop — cycle 03 (build-out + TERMINATION)

Date: 2026-12-23. HEAD ~139389dc. Carried-blocker side-investigation (Tier B
governs settlement). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 03 answer consumed

WATSON-3 `papers/watson_tier3_import.md` (commit 139389dc) verdict on the depth-2
CTW / Chen-Jin-Williams COUNTING object: it is `(moment object) ∘ (the wall)`.
- Estimation half (polynomial method / rectangular rank) is the EXACT DUAL of the
  moment/cumulant object at the same degree floor: E[P_D(N)] = sum_k c_k E[N^k];
  Paturi Theta(sqrt m) approx / Theta(m) exact = Alman-Chan-Williams
  Theta(sqrt(n log s)) = the moment order. => adds no atom.
- Decorrelation half (restriction + exact residualization / tensor contraction)
  IS the depth-3 wall: dial_48 depth-3 scalar collapse <= 2.4e-06; dial_49 NULL /
  measure-preserving coupling. => moves no wall.
- Degree blows to Omega(m)=Omega(n^c) for sign/threshold beyond depth 2
  (Paturi; Alman-Chan-Williams FOCS16; Limaye MFCS25 Remark 2 quoted; Wu-Wang
  B=poly(n)). Does not extend.

## Exact effect-term statement of the missing object (named, not exhibited)

  tau = a NON-NATURAL, NON-MOMENT decorrelation functional of the correlated
  middle law. arity m = n^c correlated summands; symmetric (count-vector) top
  gate; scale n -> infinity. tau is non-moment (not the cumulant sequence / LDLR),
  non-low-degree (not a degree-o(sqrt m) polynomial of the sign top), and
  non-natural (Naor-Reingold TC0 PRF => natural-proofs barrier).

Concretely tau = the C8 `MissingLemma_MiddleDecorrelationHyp` (lean/FrontierTC0Shadow.lean:148),
constrained non-natural; the depth-3 instance of the Tether's "reading-transform
with cost OPEN" (Fig 14 :147, R14-2).

## Termination

- Net Doppler across cycles 01 -> 02 -> 03 is ZERO (density floor -> tail floor ->
  counting object; all either the same cumulant object or the wall).
  => stop-condition (c) fires, AND
  => scoped GENUINE-ABSENCE / IMPORT verdict (stop-condition (b)).
- NOT an absence proof: Tether Fig 8 :39 "a search that finds nothing is never a
  proof of absence"; Fig 9 :44. Scoped to the current closure.
- Matches the literature census: no verified depth>=3 PRG/CAPP for unrestricted
  poly-size TC0 (Chen-Tal-Wang STOC26 is depth-2; HHTT wire-bounded).
- ACTION: TERMINATE the depth-3 relocation track as a scoped genuine-absence /
  import result. PAUSE the tier3-relocation-loop automation.
- Single open import direction NAMED (non-natural decorrelation functional), NOT
  exhibited. Reopening requires a genuinely non-natural, non-moment object.

## Files / legs

- cycle 01: watson_tier3_degree_relocated.md (7a445210) + dial_49 (3ac55b59) + build-out c08f0465/c74df64c
- cycle 02: watson_tier3_floor_tails.md (0bc57d39) + build-out 5ded9506
- cycle 03: watson_tier3_import.md (139389dc) + this record
- dial_50 (numeric tail leg) still in flight: folds in as final confirmation of the
  (already-terminal) tail leg; does not gate the termination.
