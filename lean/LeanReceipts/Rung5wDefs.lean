import LeanReceipts.Statement

/-!
# Rung5wDefs — the s=5 stratum's scan data (n=8, the landed Cert5 certificate)

The APEX LEDGER's per-s scan receipt #5 (the landed s=2 receipt's mechanical
clone, Run 798's pattern): the s=5 stratum's cert-correct emptiness over its DNF
enumeration. The certificate is the landed Cert5 (Statement.lean, run {3: '189', 4: '190', 5: '191'}'s
extraction) split into its 6 weighted ON points (uniform weight 1) and its
4 OFF points — the same 10 points, in ON-then-OFF order.

GROUND TRUTH (gen_scan_stratum_map.py 5, the complete 6,561-pattern scan): every
pattern either errs on an OFF point or carries load at most 1; total 6 > 5 * 1;
the 10-point certificate is within the 2*(5+1) = 12 size bound.

DECIDE-COST MAP: the only kernel decides are the 4 chunk-rfl's (Rung5wChunks) —
each expands 2^11 = 2048 leaf checks, each leaf ~82 litSat evals
(0.16x the landed s=12 chunk leaf). No other decide. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-! ### The data (the Cert5 split: ON-then-OFF) -/

/-- The 6 weighted ON points of Cert5 (the landed Cert5's ON members,
in Cert5 order). -/
def onPts5 : List (List Bool) :=
  [   false :: true :: true :: List.replicate 5 false,
   true :: false :: false :: false :: false :: false :: false :: true :: [],
   true :: false :: true :: false :: false :: true :: List.replicate 2 false,
   true :: false :: true :: false :: true :: List.replicate 3 false,
   true :: true :: true :: false :: false :: false :: true :: List.replicate 1 false,
   true :: true :: true :: false :: true :: true :: List.replicate 2 false]

/-- The uniform weights (the Stratum-I regime: every admissible subcube covers at
most one ON point, so M = 1 — the dual certificate's measure, scaled to integers
by 1). -/
def onWts5 : List Nat := [1, 1, 1, 1, 1, 1]

/-- The 4 OFF points of Cert5. -/
def offPts5 : List (List Bool) :=
  [   List.replicate 8 false,
   true :: false :: true :: List.replicate 5 false,
   true :: true :: true :: List.replicate 5 false,
   true :: false :: true :: false :: true :: true :: List.replicate 2 false]

/-- The 10-point s=5 certificate: the Cert5 points in ON-then-OFF
order. -/
def Cert5w : List (List Bool) := onPts5 ++ offPts5

/-- The load of a pattern over the weighted ON points (the landed load12 at
s=5). -/
def load5 (p : List Lit) : Nat :=
  (onPts5.zip onWts5).foldl (fun acc pr => acc + if termSat p pr.1 then pr.2 else 0) 0

/-- The per-pattern check: the pattern either errs on an OFF point (vacuous — such
a term cannot appear in a correct DNF) or carries load at most 1. -/
def wCheck5 (j : Nat) : Bool :=
  let p := patOf 8 j
  (offPts5.any (fun o => termSat p o)) || decide (load5 p ≤ 1)

/-- The chunked 3-ary scan over all 3^8 patterns (the landed allW12's shape). -/
def allW5 : Nat → Nat → Bool
  | 0, lo => wCheck5 lo
  | fuel + 1, lo => allW5 fuel lo && allW5 fuel (lo + 2 ^ fuel)
