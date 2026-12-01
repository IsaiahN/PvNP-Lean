import LeanReceipts.Statement

/-!
# RUNG SIX: the n=8 ceiling - COLLAPSE, proven

The greedy at s=6 rebuilt the 32-point rung-five set and the MILP then found a 6-term DNF
correct on ALL 256 inputs: SAT_8's minimum DNF size is exactly 6. Bounded from both sides:
  - below: ReceiptRung5 - no 5-term DNF is correct on Cert5 (a fully-correct 5-term DNF would
    be one, since it would cover Cert5's ON points while avoiding its OFF points);
  - above: receipt_collapse8 - the explicit 6-term DNF passes the finite check over all inputs.
The fixed-n ladder terminates, exactly as the certified per-k trichotomy predicts: the rungs
are a measurement window, not an ascent. The next WITNESS window opens at larger n.
-/

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- COLLAPSE at n=8: the 6-term DNF computes SAT_8 on every 8-bit input.
Kernel-certified by reduction over all 256 inputs. -/
theorem receipt_collapse8 : ReceiptCollapse8 := by rfl
