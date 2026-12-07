import LeanReceipts.Statement

/-!
# Rung3wDefs — the s=3 stratum's scan data (n=8, the landed A6 certificate)

The APEX LEDGER's per-s scan receipt #3 (the landed s=2 receipt's mechanical
clone, Run 798's pattern): the s=3 stratum's cert-correct emptiness over its DNF
enumeration. The certificate is the landed A6 (Statement.lean, run {3: '189', 4: '190', 5: '191'}'s
extraction) split into its 4 weighted ON points (uniform weight 1) and its
2 OFF points — the same 6 points, in ON-then-OFF order.

GROUND TRUTH (gen_scan_stratum_map.py 3, the complete 6,561-pattern scan): every
pattern either errs on an OFF point or carries load at most 1; total 4 > 3 * 1;
the 6-point certificate is within the 2*(3+1) = 8 size bound.

DECIDE-COST MAP: the only kernel decides are the 4 chunk-rfl's (Rung3wChunks) —
each expands 2^11 = 2048 leaf checks, each leaf ~50 litSat evals
(0.10x the landed s=12 chunk leaf). No other decide. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-! ### The data (the A6 split: ON-then-OFF) -/

/-- The 4 weighted ON points of A6 (the landed A6's ON members,
in A6 order). -/
def onPts3 : List (List Bool) :=
  [   false :: true :: List.replicate 6 false,
   true :: List.replicate 7 false,
   true :: false :: true :: false :: false :: true :: List.replicate 2 false,
   true :: false :: true :: false :: true :: List.replicate 3 false]

/-- The uniform weights (the Stratum-I regime: every admissible subcube covers at
most one ON point, so M = 1 — the dual certificate's measure, scaled to integers
by 1). -/
def onWts3 : List Nat := [1, 1, 1, 1]

/-- The 2 OFF points of A6. -/
def offPts3 : List (List Bool) :=
  [   List.replicate 8 false,
   true :: false :: true :: List.replicate 5 false]

/-- The 6-point s=3 certificate: the A6 points in ON-then-OFF
order. -/
def A6w : List (List Bool) := onPts3 ++ offPts3

/-- The load of a pattern over the weighted ON points (the landed load12 at
s=3). -/
def load3 (p : List Lit) : Nat :=
  (onPts3.zip onWts3).foldl (fun acc pr => acc + if termSat p pr.1 then pr.2 else 0) 0

/-- The per-pattern check: the pattern either errs on an OFF point (vacuous — such
a term cannot appear in a correct DNF) or carries load at most 1. -/
def wCheck3 (j : Nat) : Bool :=
  let p := patOf 8 j
  (offPts3.any (fun o => termSat p o)) || decide (load3 p ≤ 1)

/-- The chunked 3-ary scan over all 3^8 patterns (the landed allW12's shape). -/
def allW3 : Nat → Nat → Bool
  | 0, lo => wCheck3 lo
  | fuel + 1, lo => allW3 fuel lo && allW3 fuel (lo + 2 ^ fuel)
