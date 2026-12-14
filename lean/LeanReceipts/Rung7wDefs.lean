import LeanReceipts.Statement

/-!
# Rung7wDefs — the s=7 stratum's scan data (n=10, the run-194 pipeline's certificate)

The s=7 stratum's per-s scan receipt's data layer (the landed s=12 receipt's
mechanical shape): the certificate is the run-194 greedy's separated set (the LP's
weight-1 support, 8 points, uniform weight 1) plus its 15 OFF points — the
23-point receipt certificate in ON-then-OFF order.

GROUND TRUTH (n10_strata10_maps.json, the BOOL-semantics re-verification — the Run
804b caveat: the string-literal maps are VOID): the complete 3^10 = 59,049-pattern
scan has scan_fails = 0, max admissible load 1, total
8 > 7 * 1 (the mass-only WCert route). THE SIZE BOUND FAILS: the
23-point certificate exceeds 2*(7+1) = 16 — the record's own
residual (i), run 194: this stratum is a WCert MASS-ONLY member (the s=12 shape), NOT
a PackingCert member.

DECIDE-COST MAP: the only kernel decides live in the chunk files (Rung7wChunks*) —
each chunk-rfl expands 2^11 = 2048 leaf checks, each leaf ~230 litSat evals. No
other decide. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The data (the certificate split: ON-then-OFF) -/

/-- The 8 weighted ON points (the separated set, uniform weight 1). -/
def onPts7 : List (List Bool) :=
  [   false :: true :: false :: false :: false :: true :: List.replicate 4 false,
   true :: List.replicate 9 false,
   true :: false :: true :: false :: false :: true :: List.replicate 4 false,
   true :: false :: true :: false :: true :: false :: false :: false :: false :: true :: [],
   true :: false :: true :: true :: List.replicate 6 false,
   true :: false :: true :: true :: false :: false :: true :: true :: List.replicate 2 false,
   true :: true :: false :: false :: true :: false :: false :: true :: true :: List.replicate 1 false,
   true :: true :: false :: false :: true :: false :: true :: List.replicate 3 false]

/-- The uniform weights (the Stratum-I regime: the dual weights are integral, all 1). -/
def onWts7 : List Nat := [1, 1, 1, 1, 1, 1, 1, 1]

/-- The 15 OFF points. -/
def offPts7 : List (List Bool) :=
  [   List.replicate 10 false,
   true :: false :: true :: List.replicate 7 false,
   false :: false :: false :: false :: false :: true :: List.replicate 4 false,
   false :: false :: false :: false :: true :: List.replicate 5 false,
   false :: false :: false :: true :: List.replicate 6 false,
   true :: false :: true :: true :: false :: false :: true :: false :: false :: true :: [],
   true :: false :: true :: true :: false :: false :: true :: false :: true :: List.replicate 1 false,
   true :: false :: true :: true :: false :: false :: false :: true :: List.replicate 2 false,
   false :: false :: false :: false :: false :: false :: true :: List.replicate 3 false,
   true :: false :: true :: false :: false :: false :: true :: List.replicate 3 false,
   true :: false :: true :: true :: true :: false :: false :: true :: List.replicate 2 false,
   true :: true :: List.replicate 8 false,
   true :: true :: false :: false :: true :: List.replicate 5 false,
   false :: false :: false :: false :: false :: false :: false :: true :: List.replicate 2 false,
   true :: false :: true :: false :: false :: false :: false :: true :: List.replicate 2 false]

/-- The 23-point s=7 receipt certificate (ON-then-OFF). -/
def Cert7w : List (List Bool) := onPts7 ++ offPts7

/-- The load of a pattern over the weighted ON points (the landed load12's shape). -/
def load7 (p : List Lit) : Nat :=
  (onPts7.zip onWts7).foldl (fun acc pr => acc + if termSat p pr.1 then pr.2 else 0) 0

/-- The per-pattern check: the pattern either errs on an OFF point (vacuous — such a
term cannot appear in a correct DNF) or carries load at most 1. -/
def wCheck7 (j : Nat) : Bool :=
  let p := patOf 10 j
  (offPts7.any (fun o => termSat p o)) || decide (load7 p ≤ 1)

/-- The chunked 3-ary scan over all 3^10 patterns (the landed allW12's shape). -/
def allW7 : Nat → Nat → Bool
  | 0, lo => wCheck7 lo
  | fuel + 1, lo => allW7 fuel lo && allW7 fuel (lo + 2 ^ fuel)
