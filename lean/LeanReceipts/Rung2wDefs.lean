import LeanReceipts.Statement

/-!
# Rung2wDefs — the s=2 stratum's scan data (n=8, the landed A5 certificate)

The APEX LEDGER's first per-s scan receipt: the s=2 stratum's cert-correct emptiness
over its DNF enumeration. The certificate is the landed A5 (Statement.lean, run 186's
extraction) split into its 3 weighted ON points (uniform weight 1) and its 2 OFF
points — the same five points, in ON-then-OFF order (the kills-shape needs the split).

GROUND TRUTH (gen_scan_s2_map.py, the complete 6,561-pattern scan): every pattern
either errs on an OFF point or carries load at most 1; total 3 > 2 * 1; the 5-point
certificate is within the 2*(2+1) = 6 size bound.

DECIDE-COST MAP: the only kernel decides are the 4 chunk-rfl's (Rung2wChunks) —
each expands 2^11 = 2048 leaf checks, each leaf ~42 litSat evals = 0.08x the landed
s=12 chunk leaf. No other decide. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-! ### The data (the A5 split: ON-then-OFF) -/

/-- The 3 weighted ON points of A5 (a = '01000000', NOT-FALSE = '10000000',
a2 = '10100100' — the landed A5's ON members, in A5 order). -/
def onPts2 : List (List Bool) :=
  [false :: true :: List.replicate 6 false,
   true :: List.replicate 7 false,
   true :: false :: true :: false :: false :: true :: List.replicate 2 false]

/-- The uniform weights (the Stratum-I regime: every admissible subcube covers at
most one ON point, so M = 1 — the rung-two dual certificate's measure, scaled to
integers by 1). -/
def onWts2 : List Nat := [1, 1, 1]

/-- The 2 OFF points of A5 (FALSE = '00000000', OFF2 = '10100000'). -/
def offPts2 : List (List Bool) :=
  [List.replicate 8 false,
   true :: false :: true :: List.replicate 5 false]

/-- The 5-point s=2 certificate: the A5 points in ON-then-OFF order. -/
def A5w : List (List Bool) := onPts2 ++ offPts2

/-- The load of a pattern over the weighted ON points (the landed load12 at s=2). -/
def load2 (p : List Lit) : Nat :=
  (onPts2.zip onWts2).foldl (fun acc pr => acc + if termSat p pr.1 then pr.2 else 0) 0

/-- The per-pattern check: the pattern either errs on an OFF point (vacuous — such a
term cannot appear in a correct DNF) or carries load at most 1. -/
def wCheck2 (j : Nat) : Bool :=
  let p := patOf 8 j
  (offPts2.any (fun o => termSat p o)) || decide (load2 p ≤ 1)

/-- The chunked 3-ary scan over all 3^8 patterns (the landed allW12's shape). -/
def allW2 : Nat → Nat → Bool
  | 0, lo => wCheck2 lo
  | fuel + 1, lo => allW2 fuel lo && allW2 fuel (lo + 2 ^ fuel)
