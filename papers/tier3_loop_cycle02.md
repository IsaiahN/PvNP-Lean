# Tier-3 relocation loop — cycle 02 (build-out)

Date: 2026-12-23. HEAD ~0bc57d39. Carried-blocker side-investigation (Tier B
governs settlement). Records-only; NO kernel evidence; no P=NP/P!=NP claim.

## Cycle 02 answer consumed

WATSON-2 `papers/watson_tier3_floor_tails.md` (commit 0bc57d39) verdict:
FORECAST REFUTED. The tail object IS the c.g.f. object IS the moment object --
the Cramer rate function I = Legendre transform of lambda(k) = sum kappa_j k^j/j!,
so a "bounded-order mgf" is the truncated cumulant sequence; its error is the same
delta_r gap and diverges past the Cramer radius. Hence the tail's required order is
ALSO >= n^{c(d-1)/2}/delta. Genuinely non-moment objects (Littlewood-Offord /
anti-concentration / Stein) return BOUNDS IN THE HARDNESS DIRECTION, never the
value. Import needed; NULL restriction coupling => a restriction-based import
cannot help, so the witness must come from outside the restriction frame (Fig 6:23).

dial_49's three questions answered: (1) the dichotomy predicts the tail split --
same partition (Cramer/saddle-point share Edgeworth's object -> CLT-like families;
LP wins discrete/2-atom; LO native to low-support but returns a bound); (2) no
single object on both regimes; the dichotomy is fundamental -> an IMPORT is needed;
(3) NULL coupling => restriction cannot supply the witness.

## Build-out: the residual IS the import

Structural residual (arity/symmetry/scale): m = n^c correlated summands, symmetric
top gate, n -> infinity. RESIDUAL = { non-moment tau : tau returns P[S>=theta] to
o(1) at sub-exp cost } = EMPTY in the current closure. The figures read this as an
IMPORT statement (Fig 6:23; Fig 8:53 "residual first, frame second"; Fig 9:19 "the
witness is always imported"), not a bounded object.

LIVE IMPORT CANDIDATE (sharpened): the WATSON-2 survey covered
moment/cumulant/large-deviation/saddle-point/Stein/LO objects -- all of which are
the SAME cumulant object or return bounds. It did NOT resolve the one object that
is structurally different: the DEPTH-2 CTW / Chen-Jin-Williams COUNTING object
(multiscale counting + signed rectangular multiplication + polynomial method),
which is an ALGORITHMIC counting object, not a moment object -- and which is
exactly the pipeline in dial_46. The open question is whether that counting object
is (a) genuinely different from the cumulant object and EXTENDS to depth 3 (=> it
IS the import, depth-3 survives), or (b) subject to the same low-degree floor (the
polynomial method needs degree ~n for sign), in which case it too is blocked.

## Stop-condition status

- Track is at/near stop-condition (b): a named GENUINE-ABSENCE / IMPORT statement
  (Fig 6/8/9), matching the literature census (no depth>=3 PRG/CAPP exists).
- NOT an absence proof: Fig 8:39 "a search that finds nothing is never a proof of
  absence"; the verdict is scoped to the current closure.
- Net Doppler shift across cycles 01->02 is shrinking (density floor -> tail floor
  = same object). If cycle 03 is net-zero, stop-condition (c) also fires.

## Cycle 02 disposition

- build-out: counting-object import candidate -> cycle 03 WATSON (import hunt).
- dial_50 still running: numeric tail-object confirmation (final leg of cycle 02).
- If cycle 03 finds no genuinely distinct object -> TERMINATE the depth-3 track as
  a scoped genuine-absence result and pause the tier3-relocation-loop automation.
