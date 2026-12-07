import LeanReceipts.Statement

/-!
# Rung4wDefs — the s=4 stratum's scan data (n=8, the landed A7 certificate)

The APEX LEDGER's per-s scan receipt #4 (the landed s=2 receipt's mechanical
clone, Run 798's pattern): the s=4 stratum's cert-correct emptiness over its DNF
enumeration. The certificate is the landed A7 (Statement.lean, run {3: '189', 4: '190', 5: '191'}'s
extraction) split into its 5 weighted ON points (uniform weight 1) and its
5 OFF points — the same 10 points, in ON-then-OFF order.

GROUND TRUTH (gen_scan_stratum_map.py 4, the complete 6,561-pattern scan): every
pattern either errs on an OFF point or carries load at most 1; total 5 > 4 * 1;
the 10-point certificate is within the 2*(4+1) = 10 size bound.

DECIDE-COST MAP: the only kernel decides are the 4 chunk-rfl's (Rung4wChunks) —
each expands 2^11 = 2048 leaf checks, each leaf ~82 litSat evals
(0.16x the landed s=12 chunk leaf). No other decide. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-! ### The data (the A7 split: ON-then-OFF) -/

/-- The 5 weighted ON points of A7 (the landed A7's ON members,
in A7 order). -/
def onPts4 : List (List Bool) :=
  [   false :: true :: List.replicate 6 false,
   true :: false :: false :: false :: false :: false :: false :: true :: [],
   true :: false :: true :: false :: false :: true :: List.replicate 2 false,
   true :: false :: true :: false :: true :: List.replicate 3 false,
   true :: true :: true :: false :: false :: false :: true :: List.replicate 1 false]

/-- The uniform weights (the Stratum-I regime: every admissible subcube covers at
most one ON point, so M = 1 — the dual certificate's measure, scaled to integers
by 1). -/
def onWts4 : List Nat := [1, 1, 1, 1, 1]

/-- The 5 OFF points of A7. -/
def offPts4 : List (List Bool) :=
  [   List.replicate 8 false,
   true :: false :: true :: List.replicate 5 false,
   false :: false :: false :: true :: List.replicate 4 false,
   false :: false :: false :: false :: true :: List.replicate 3 false,
   true :: true :: List.replicate 6 false]

/-- The 10-point s=4 certificate: the A7 points in ON-then-OFF
order. -/
def A7w : List (List Bool) := onPts4 ++ offPts4

/-- The load of a pattern over the weighted ON points (the landed load12 at
s=4). -/
def load4 (p : List Lit) : Nat :=
  (onPts4.zip onWts4).foldl (fun acc pr => acc + if termSat p pr.1 then pr.2 else 0) 0

/-- The per-pattern check: the pattern either errs on an OFF point (vacuous — such
a term cannot appear in a correct DNF) or carries load at most 1. -/
def wCheck4 (j : Nat) : Bool :=
  let p := patOf 8 j
  (offPts4.any (fun o => termSat p o)) || decide (load4 p ≤ 1)

/-- The chunked 3-ary scan over all 3^8 patterns (the landed allW12's shape). -/
def allW4 : Nat → Nat → Bool
  | 0, lo => wCheck4 lo
  | fuel + 1, lo => allW4 fuel lo && allW4 fuel (lo + 2 ^ fuel)
