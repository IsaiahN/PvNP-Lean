import LeanReceipts.Statement
import LeanReceipts.WeakDual
import LeanReceipts.WeakDualExt
import Mathlib.Tactic

/-!
# ReceiptTau12 — the BR3-c-β window receipts at the n=12 window

## the s=9 rung — data provenance: `record/data/rung_n12_results.jsonl`, row s=9 (the D-checker's (12,9) row).
The harness `PvNP-Lean/runs/instruments/weak_dual_pairs.py` (window `n12`) extracted this certificate and verified, at that rung:
  * THE PARSER CHECK (first, per the honesty rules): the ON/OFF split
    recomputed by the toy satOfBits semantics matches the row's own counts
    (48 ON / 19 OFF).
  * the dual core is Nodup, inside the A-set, and all-ON;
  * the dual weights are all 1 (mass W = 10 > s = 9);
  * the pairwise witness census is COMPLETE: 45/45 = 1.0000 — every admissible cube
    covers at most one core point (WeakDual.lean's verbatim shape).

## the s=10 rung — data provenance: `record/data/rung_n12_results.jsonl`, row s=10 (the D-checker's (12,10) row).
The harness `PvNP-Lean/runs/instruments/weak_dual_pairs.py` (window `n12`) extracted this certificate and verified, at that rung:
  * THE PARSER CHECK (first, per the honesty rules): the ON/OFF split
    recomputed by the toy satOfBits semantics matches the row's own counts
    (51 ON / 22 OFF).
  * the dual core is Nodup, inside the A-set, and all-ON;
  * the dual solution is FRACTIONAL (the row's nu* = 10.5); scaled x2 it is integral, weights 1 and 2,
    scaled mass W' = 21 > 2*s = 20;
  * the pairwise hypothesis is INCOMPLETE over the full core (73/78 = 0.9359 — the F-datum; the
    uncovered pairs are weight-1+weight-1 and their co-cubes are
    exhibited in the harness bank), so the receipt's load bound <= 2 is
    carried by the HEAVY-PAIR witnesses (68/68) and the LIGHT-TRIPLE Btwn3 witnesses (10/10);
  * the brute-force cross-check over all 3^12 cubes agrees:
    max admissible scaled load 2.
  F-datum pair: p=101010000000 q=101010000001 co-cube=10101000000*
  F-datum pair: p=101010000001 q=101100000101 co-cube=101**0000*01
  F-datum pair: p=101100001000 q=101100100100 co-cube=101100*0**00
  F-datum pair: p=101100001000 q=101100000101 co-cube=10110000**0*
  F-datum pair: p=101100100100 q=101100000101 co-cube=101100*0010*

Every fact here is explicit kernel-checked Lean data (the literals below);
zero sorries. Filter-level receipts only — no P vs NP claim and no P != NP
claim anywhere.
-/

namespace ReceiptTau12

-- the A-set, verbatim from the s=9 row (67 points, 12 bits each)
def A_ReceiptTau12 : List (List Bool) := [
  [false, true, false, false, false, false, false, false, false, false, false, false],
  [false, true, false, false, false, false, false, false, false, false, false, true],
  [false, true, false, false, false, false, false, false, false, false, true, false],
  [false, true, false, false, false, false, false, false, false, true, false, false],
  [false, true, false, false, false, false, false, false, true, false, false, false],
  [false, true, false, false, false, false, false, true, false, false, false, false],
  [false, true, false, false, false, false, true, false, false, false, false, false],
  [false, true, false, false, false, true, false, false, false, false, false, false],
  [false, true, false, false, true, false, false, false, false, false, false, false],
  [false, true, false, true, false, false, false, false, false, false, false, false],
  [false, true, true, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, false, true],
  [true, false, false, false, false, false, false, false, false, false, true, false],
  [true, false, false, false, false, false, false, false, false, true, false, false],
  [true, false, false, false, false, false, false, false, true, false, false, false],
  [true, false, false, false, false, false, false, true, false, false, false, false],
  [true, false, false, false, false, false, true, false, false, false, false, false],
  [true, false, false, false, false, true, false, false, false, false, false, false],
  [true, false, false, false, true, false, false, false, false, false, false, false],
  [true, false, false, true, false, false, false, false, false, false, false, false],
  [true, false, true, false, false, true, false, false, false, false, false, false],
  [true, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, true, false, false, false, false, false, false],
  [true, false, true, false, false, true, false, false, false, false, false, true],
  [true, false, true, false, false, true, false, false, false, false, true, false],
  [true, false, true, false, false, true, false, false, false, true, false, false],
  [true, false, true, false, false, true, false, false, true, false, false, false],
  [true, false, true, false, false, true, false, true, false, false, false, false],
  [true, false, true, false, false, true, true, false, false, false, false, false],
  [true, false, true, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false, false, false],
  [true, false, true, false, true, false, false, false, false, false, false, true],
  [true, false, true, false, true, false, false, false, false, false, true, false],
  [true, false, true, false, true, false, false, false, false, true, false, false],
  [true, false, true, false, true, false, false, false, true, false, false, false],
  [true, false, true, false, true, false, false, true, false, false, false, false],
  [true, false, true, false, true, false, true, false, false, true, false, false],
  [true, false, true, false, true, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false],
  [true, false, true, false, false, false, false, false, false, true, false, false],
  [true, false, true, false, true, false, true, false, false, true, false, true],
  [true, false, true, false, true, false, true, false, false, true, true, false],
  [true, false, true, false, true, false, true, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false],
  [true, false, true, false, false, false, false, false, true, false, false, false],
  [true, false, true, false, true, true, true, false, false, false, true, false],
  [true, false, true, false, true, true, false, false, false, false, false, false],
  [true, false, true, false, true, true, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, false],
  [true, false, true, false, false, false, false, false, false, false, true, false],
  [true, false, true, false, true, false, true, false, false, false, true, false],
  [true, false, true, false, true, true, false, false, false, false, true, false],
  [true, false, true, false, true, true, true, false, false, false, true, true],
  [true, false, true, false, true, true, true, false, true, false, false, false],
  [true, false, true, false, true, true, false, false, true, false, false, false],
  [true, false, true, false, true, true, true, false, true, true, false, false],
  [true, false, true, false, true, false, true, false, true, true, false, false],
  [true, false, true, true, false, false, false, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, false, false, false],
  [true, false, true, true, false, false, false, false, false, false, false, true],
  [true, false, true, true, false, false, false, false, false, false, true, false],
  [true, false, true, true, false, false, false, false, false, true, false, false],
  [true, false, true, true, false, false, false, false, true, false, false, false],
  [true, false, true, true, false, false, false, true, false, false, false, false],
  [true, false, true, true, false, false, false, true, false, true, false, false]]


-- the OFF members (the toy split matched the row's counts) (19 points, 12 bits each)
def off_ReceiptTau12 : List (List Bool) := [
  [false, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false, false, false],
  [true, false, true, false, true, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false],
  [true, false, true, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false],
  [true, false, true, false, false, false, false, false, true, false, false, false],
  [true, false, true, false, true, true, false, false, false, false, false, false],
  [true, false, true, false, true, true, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, false],
  [true, false, true, false, false, false, false, false, false, false, true, false],
  [true, false, true, false, true, false, true, false, false, false, true, false],
  [true, false, true, false, true, true, false, false, false, false, true, false],
  [true, false, true, false, true, true, false, false, true, false, false, false],
  [true, false, true, false, true, false, true, false, true, true, false, false],
  [false, false, false, true, false, false, false, false, false, false, false, false],
  [true, false, true, true, false, false, false, true, false, true, false, false]]


-- the dual core (the row's sep/support list) (10 points, 12 bits each)
def core_ReceiptTau12 : List (List Bool) := [
  [false, true, true, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, true, false, false, false, false, false],
  [true, false, true, false, false, true, false, false, true, false, false, false],
  [true, false, true, false, true, false, false, false, false, false, true, false],
  [true, false, true, false, true, false, true, false, false, true, true, false],
  [true, false, true, false, true, false, true, false, true, false, false, false],
  [true, false, true, false, true, true, true, false, false, false, true, true],
  [true, false, true, false, true, true, true, false, true, true, false, false],
  [true, false, true, true, false, false, false, false, false, true, false, false],
  [true, false, true, true, false, false, false, true, false, false, false, false]]


/-- the all-1 dual weights (the row's dual, scaled x2). -/
def wt_ReceiptTau12 (a : List Bool) : Nat :=
  (if a = [false, true, true, false, false, false, false, false, false, false, false, false] then 1 else (if a = [true, false, false, false, false, false, true, false, false, false, false, false] then 1 else (if a = [true, false, true, false, false, true, false, false, true, false, false, false] then 1 else (if a = [true, false, true, false, true, false, false, false, false, false, true, false] then 1 else (if a = [true, false, true, false, true, false, true, false, false, true, true, false] then 1 else (if a = [true, false, true, false, true, false, true, false, true, false, false, false] then 1 else (if a = [true, false, true, false, true, true, true, false, false, false, true, true] then 1 else (if a = [true, false, true, false, true, true, true, false, true, true, false, false] then 1 else (if a = [true, false, true, true, false, false, false, false, false, true, false, false] then 1 else (if a = [true, false, true, true, false, false, false, true, false, false, false, false] then 1 else 0))))))))))

theorem core_ReceiptTau12_nodup : core_ReceiptTau12.Nodup := by decide

theorem core_ReceiptTau12_on : ∀ a ∈ core_ReceiptTau12, satOfBits a = true := by
  intro a ha
  simp only [core_ReceiptTau12] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  simp at ha

theorem off_ReceiptTau12_off : WeakDual.AllOff off_ReceiptTau12 := by
  intro o ho
  simp only [off_ReceiptTau12] at ho
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  simp at ho

theorem off_ReceiptTau12_sub : ∀ o ∈ off_ReceiptTau12, o ∈ A_ReceiptTau12 := by
  intro o ho
  simp only [off_ReceiptTau12] at ho
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  simp at ho

theorem core_ReceiptTau12_sub : ∀ a ∈ core_ReceiptTau12, a ∈ A_ReceiptTau12 := by
  intro a ha
  simp only [core_ReceiptTau12] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  simp at ha

theorem wt_ReceiptTau12_le1 : ∀ a ∈ core_ReceiptTau12, wt_ReceiptTau12 a ≤ 1 := by
  intro a ha
  simp only [core_ReceiptTau12] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  simp at ha

theorem wt_ReceiptTau12_mass : WeakDual.wtMass core_ReceiptTau12 wt_ReceiptTau12 = 10 := by decide

-- the pair witnesses (Btwn), all core pairs, canonical i<j orders
theorem pwit_0_1 : WeakDual.Btwn [false, true, true, false, false, false, false, false, false, false, false, false] [true, false, false, false, false, false, true, false, false, false, false, false] [false, false, false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_0_2 : WeakDual.Btwn [false, true, true, false, false, false, false, false, false, false, false, false] [true, false, true, false, false, true, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_0_3 : WeakDual.Btwn [false, true, true, false, false, false, false, false, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, true, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_0_4 : WeakDual.Btwn [false, true, true, false, false, false, false, false, false, false, false, false] [true, false, true, false, true, false, true, false, false, true, true, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_0_5 : WeakDual.Btwn [false, true, true, false, false, false, false, false, false, false, false, false] [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_0_6 : WeakDual.Btwn [false, true, true, false, false, false, false, false, false, false, false, false] [true, false, true, false, true, true, true, false, false, false, true, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_0_7 : WeakDual.Btwn [false, true, true, false, false, false, false, false, false, false, false, false] [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_0_8 : WeakDual.Btwn [false, true, true, false, false, false, false, false, false, false, false, false] [true, false, true, true, false, false, false, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_0_9 : WeakDual.Btwn [false, true, true, false, false, false, false, false, false, false, false, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_1_2 : WeakDual.Btwn [true, false, false, false, false, false, true, false, false, false, false, false] [true, false, true, false, false, true, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_1_3 : WeakDual.Btwn [true, false, false, false, false, false, true, false, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, true, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_1_4 : WeakDual.Btwn [true, false, false, false, false, false, true, false, false, false, false, false] [true, false, true, false, true, false, true, false, false, true, true, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_1_5 : WeakDual.Btwn [true, false, false, false, false, false, true, false, false, false, false, false] [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_1_6 : WeakDual.Btwn [true, false, false, false, false, false, true, false, false, false, false, false] [true, false, true, false, true, true, true, false, false, false, true, true] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_1_7 : WeakDual.Btwn [true, false, false, false, false, false, true, false, false, false, false, false] [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_1_8 : WeakDual.Btwn [true, false, false, false, false, false, true, false, false, false, false, false] [true, false, true, true, false, false, false, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_1_9 : WeakDual.Btwn [true, false, false, false, false, false, true, false, false, false, false, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_2_3 : WeakDual.Btwn [true, false, true, false, false, true, false, false, true, false, false, false] [true, false, true, false, true, false, false, false, false, false, true, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_2_4 : WeakDual.Btwn [true, false, true, false, false, true, false, false, true, false, false, false] [true, false, true, false, true, false, true, false, false, true, true, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_2_5 : WeakDual.Btwn [true, false, true, false, false, true, false, false, true, false, false, false] [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_2_6 : WeakDual.Btwn [true, false, true, false, false, true, false, false, true, false, false, false] [true, false, true, false, true, true, true, false, false, false, true, true] [true, false, true, false, true, true, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_2_7 : WeakDual.Btwn [true, false, true, false, false, true, false, false, true, false, false, false] [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, true, true, false, false, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_2_8 : WeakDual.Btwn [true, false, true, false, false, true, false, false, true, false, false, false] [true, false, true, true, false, false, false, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_2_9 : WeakDual.Btwn [true, false, true, false, false, true, false, false, true, false, false, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_3_4 : WeakDual.Btwn [true, false, true, false, true, false, false, false, false, false, true, false] [true, false, true, false, true, false, true, false, false, true, true, false] [true, false, true, false, true, false, true, false, false, false, true, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_3_5 : WeakDual.Btwn [true, false, true, false, true, false, false, false, false, false, true, false] [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_3_6 : WeakDual.Btwn [true, false, true, false, true, false, false, false, false, false, true, false] [true, false, true, false, true, true, true, false, false, false, true, true] [true, false, true, false, true, false, true, false, false, false, true, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_3_7 : WeakDual.Btwn [true, false, true, false, true, false, false, false, false, false, true, false] [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_3_8 : WeakDual.Btwn [true, false, true, false, true, false, false, false, false, false, true, false] [true, false, true, true, false, false, false, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_3_9 : WeakDual.Btwn [true, false, true, false, true, false, false, false, false, false, true, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_4_5 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, true, false] [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_4_6 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, true, false] [true, false, true, false, true, true, true, false, false, false, true, true] [true, false, true, false, true, false, true, false, false, false, true, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_4_7 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, true, false] [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, true, false, true, false, true, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_4_8 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, true, false] [true, false, true, true, false, false, false, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_4_9 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, true, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_5_6 : WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, true, true, true, false, false, false, true, true] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_5_7 : WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, true, false, true, false, true, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_5_8 : WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, true, false, false, false, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_5_9 : WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_6_7 : WeakDual.Btwn [true, false, true, false, true, true, true, false, false, false, true, true] [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, true, true, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_6_8 : WeakDual.Btwn [true, false, true, false, true, true, true, false, false, false, true, true] [true, false, true, true, false, false, false, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_6_9 : WeakDual.Btwn [true, false, true, false, true, true, true, false, false, false, true, true] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_7_8 : WeakDual.Btwn [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, true, false, false, false, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_7_9 : WeakDual.Btwn [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem pwit_8_9 : WeakDual.Btwn [true, false, true, true, false, false, false, false, false, true, false, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, true, false, false, false, true, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))

set_option maxHeartbeats 4000000 in
theorem pair_data_0 : ∀ q ∈ core_ReceiptTau12, [false, true, true, false, false, false, false, false, false, false, false, false] ≠ q → ∃ o ∈ off_ReceiptTau12, WeakDual.Btwn [false, true, true, false, false, false, false, false, false, false, false, false] q o := by
  intro q hq hpq
  simp only [core_ReceiptTau12] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, pwit_0_1⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_0_2⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_0_3⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_0_4⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_0_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_0_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_0_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_0_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_0_9⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_1 : ∀ q ∈ core_ReceiptTau12, [true, false, false, false, false, false, true, false, false, false, false, false] ≠ q → ∃ o ∈ off_ReceiptTau12, WeakDual.Btwn [true, false, false, false, false, false, true, false, false, false, false, false] q o := by
  intro q hq hpq
  simp only [core_ReceiptTau12] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_1)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_1_2⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_1_3⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, pwit_1_4⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, pwit_1_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, pwit_1_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, pwit_1_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_1_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_1_9⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_2 : ∀ q ∈ core_ReceiptTau12, [true, false, true, false, false, true, false, false, true, false, false, false] ≠ q → ∃ o ∈ off_ReceiptTau12, WeakDual.Btwn [true, false, true, false, false, true, false, false, true, false, false, false] q o := by
  intro q hq hpq
  simp only [core_ReceiptTau12] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_2)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_2)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_2_3⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_2_4⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false], by decide, pwit_2_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false], by decide, pwit_2_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false], by decide, pwit_2_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_2_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_2_9⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_3 : ∀ q ∈ core_ReceiptTau12, [true, false, true, false, true, false, false, false, false, false, true, false] ≠ q → ∃ o ∈ off_ReceiptTau12, WeakDual.Btwn [true, false, true, false, true, false, false, false, false, false, true, false] q o := by
  intro q hq hpq
  simp only [core_ReceiptTau12] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_3)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_3)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_3)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, true, false], by decide, pwit_3_4⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, pwit_3_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, true, false], by decide, pwit_3_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, pwit_3_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_3_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_3_9⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_4 : ∀ q ∈ core_ReceiptTau12, [true, false, true, false, true, false, true, false, false, true, true, false] ≠ q → ∃ o ∈ off_ReceiptTau12, WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, true, false] q o := by
  intro q hq hpq
  simp only [core_ReceiptTau12] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_4)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_4)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_4)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, true, false], by decide, (WeakDual.Btwn_comm pwit_3_4)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, pwit_4_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, true, false], by decide, pwit_4_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, false], by decide, pwit_4_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false], by decide, pwit_4_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_4_9⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_5 : ∀ q ∈ core_ReceiptTau12, [true, false, true, false, true, false, true, false, true, false, false, false] ≠ q → ∃ o ∈ off_ReceiptTau12, WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] q o := by
  intro q hq hpq
  simp only [core_ReceiptTau12] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_3_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_4_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, pwit_5_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, false], by decide, pwit_5_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_5_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_5_9⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_6 : ∀ q ∈ core_ReceiptTau12, [true, false, true, false, true, true, true, false, false, false, true, true] ≠ q → ∃ o ∈ off_ReceiptTau12, WeakDual.Btwn [true, false, true, false, true, true, true, false, false, false, true, true] q o := by
  intro q hq hpq
  simp only [core_ReceiptTau12] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, true, false], by decide, (WeakDual.Btwn_comm pwit_3_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, true, false], by decide, (WeakDual.Btwn_comm pwit_4_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_5_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false], by decide, pwit_6_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_6_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_6_9⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_7 : ∀ q ∈ core_ReceiptTau12, [true, false, true, false, true, true, true, false, true, true, false, false] ≠ q → ∃ o ∈ off_ReceiptTau12, WeakDual.Btwn [true, false, true, false, true, true, true, false, true, true, false, false] q o := by
  intro q hq hpq
  simp only [core_ReceiptTau12] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_3_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, false], by decide, (WeakDual.Btwn_comm pwit_4_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, false], by decide, (WeakDual.Btwn_comm pwit_5_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false], by decide, pwit_7_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, pwit_7_9⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_8 : ∀ q ∈ core_ReceiptTau12, [true, false, true, true, false, false, false, false, false, true, false, false] ≠ q → ∃ o ∈ off_ReceiptTau12, WeakDual.Btwn [true, false, true, true, false, false, false, false, false, true, false, false] q o := by
  intro q hq hpq
  simp only [core_ReceiptTau12] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_3_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_4_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_5_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_7_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, false], by decide, pwit_8_9⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_9 : ∀ q ∈ core_ReceiptTau12, [true, false, true, true, false, false, false, true, false, false, false, false] ≠ q → ∃ o ∈ off_ReceiptTau12, WeakDual.Btwn [true, false, true, true, false, false, false, true, false, false, false, false] q o := by
  intro q hq hpq
  simp only [core_ReceiptTau12] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_3_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_4_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_5_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_7_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_8_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data : ∀ p ∈ core_ReceiptTau12, ∀ q ∈ core_ReceiptTau12, p ≠ q → ∃ o ∈ off_ReceiptTau12, WeakDual.Btwn p q o := by
  intro p hp q hq hpq
  simp only [core_ReceiptTau12] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_0 q hq hpq
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_1 q hq hpq
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_2 q hq hpq
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_3 q hq hpq
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_4 q hq hpq
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_5 q hq hpq
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_6 q hq hpq
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_7 q hq hpq
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_8 q hq hpq
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_9 q hq hpq
  simp at hp

theorem cert : WeakDual.WeakDualCert off_ReceiptTau12 core_ReceiptTau12 wt_ReceiptTau12 9 :=
  ⟨core_ReceiptTau12_on, core_ReceiptTau12_nodup, wt_ReceiptTau12_le1, pair_data, by decide⟩

/-- THE n=12 WINDOW'S RECEIPT at the s=9 rung: every 9-term DNF errs somewhere on the A-set (the all-1 dual shape: mass 10 > 9, so tau(12) >= 10 at this certificate). -/
theorem receipt_tau12 : ∀ terms : List (List Lit), terms.length = 9 →
    ∃ a ∈ A_ReceiptTau12, dnfVal terms a ≠ satOfBits a :=
  fun terms hlen => by
    obtain ⟨a, ha, hne⟩ :=
      WeakDual.err_unconditional_of off_ReceiptTau12 core_ReceiptTau12 terms off_ReceiptTau12_off
        (fun hadm => WeakDual.weak_dual_err_of_cert off_ReceiptTau12 core_ReceiptTau12 wt_ReceiptTau12 9 cert terms hlen hadm)
    refine ⟨a, ?_, hne⟩
    rcases List.mem_append.mp ha with h | h
    · exact off_ReceiptTau12_sub a h
    · exact core_ReceiptTau12_sub a h


-- the A-set, verbatim from the s=10 row (73 points, 12 bits each)
def A_ReceiptTau12s10_ : List (List Bool) := [
  [false, true, false, false, false, false, false, false, false, false, false, false],
  [false, true, false, false, false, false, false, false, false, false, false, true],
  [false, true, false, false, false, false, false, false, false, false, true, false],
  [false, true, false, false, false, false, false, false, false, true, false, false],
  [false, true, false, false, false, false, false, false, true, false, false, false],
  [false, true, false, false, false, false, false, true, false, false, false, false],
  [false, true, false, false, false, false, true, false, false, false, false, false],
  [false, true, false, false, false, true, false, false, false, false, false, false],
  [false, true, false, false, true, false, false, false, false, false, false, false],
  [false, true, false, true, false, false, false, false, false, false, false, false],
  [false, true, true, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, false, true],
  [true, false, false, false, false, false, false, false, false, false, true, false],
  [true, false, false, false, false, false, false, false, false, true, false, false],
  [true, false, false, false, false, false, false, false, true, false, false, false],
  [true, false, false, false, false, false, false, true, false, false, false, false],
  [true, false, false, false, false, false, true, false, false, false, false, false],
  [true, false, false, false, false, true, false, false, false, false, false, false],
  [true, false, false, false, true, false, false, false, false, false, false, false],
  [true, false, false, true, false, false, false, false, false, false, false, false],
  [true, false, true, false, false, true, false, false, false, false, false, false],
  [true, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, true, false, false, false, false, false, false],
  [true, false, true, false, false, true, false, false, false, false, false, true],
  [true, false, true, false, false, true, false, false, false, false, true, false],
  [true, false, true, false, false, true, false, false, false, true, false, false],
  [true, false, true, false, false, true, false, false, true, false, false, false],
  [true, false, true, false, false, true, false, true, false, false, false, false],
  [true, false, true, false, false, true, true, false, false, false, false, false],
  [true, false, true, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false, false, false],
  [true, false, true, false, true, false, false, false, false, false, false, true],
  [true, false, true, false, true, false, false, false, false, false, true, false],
  [true, false, true, false, true, false, false, false, false, true, false, false],
  [true, false, true, false, true, false, false, false, true, false, false, false],
  [true, false, true, false, true, false, false, true, false, false, false, false],
  [true, false, true, false, true, false, true, false, false, true, false, false],
  [true, false, true, false, true, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false],
  [true, false, true, false, false, false, false, false, false, true, false, false],
  [true, false, true, false, true, false, true, false, false, true, false, true],
  [true, false, true, false, true, false, true, false, false, true, true, false],
  [true, false, true, false, true, false, true, false, true, false, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false],
  [true, false, true, false, false, false, false, false, true, false, false, false],
  [true, false, true, false, true, true, true, false, false, false, true, false],
  [true, false, true, false, true, true, false, false, false, false, false, false],
  [true, false, true, false, true, true, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, false],
  [true, false, true, false, false, false, false, false, false, false, true, false],
  [true, false, true, false, true, false, true, false, false, false, true, false],
  [true, false, true, false, true, true, false, false, false, false, true, false],
  [true, false, true, false, true, true, true, false, false, false, true, true],
  [true, false, true, false, true, true, true, false, true, false, false, false],
  [true, false, true, false, true, true, false, false, true, false, false, false],
  [true, false, true, false, true, true, true, false, true, true, false, false],
  [true, false, true, false, true, false, true, false, true, true, false, false],
  [true, false, true, true, false, false, false, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, false, false, false],
  [true, false, true, true, false, false, false, false, false, false, false, true],
  [true, false, true, true, false, false, false, false, false, false, true, false],
  [true, false, true, true, false, false, false, false, false, true, false, false],
  [true, false, true, true, false, false, false, false, true, false, false, false],
  [true, false, true, true, false, false, false, true, false, false, false, false],
  [true, false, true, true, false, false, false, true, false, true, false, false],
  [true, false, true, true, false, false, false, true, true, false, false, false],
  [true, false, true, true, false, false, true, false, false, false, false, false],
  [true, false, true, true, false, false, true, false, true, false, false, true],
  [true, false, true, true, false, false, true, false, false, true, false, false],
  [true, false, true, false, false, false, true, false, false, true, false, false],
  [true, false, true, true, false, false, false, false, false, true, false, true]]


-- the OFF members (the toy split matched the row's counts) (22 points, 12 bits each)
def off_ReceiptTau12s10_ : List (List Bool) := [
  [false, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, true, false, false, false, false, false, false, false, false, false],
  [false, false, false, false, false, true, false, false, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false, false, false],
  [true, false, true, false, true, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, true, false, false],
  [true, false, true, false, false, false, false, false, false, true, false, false],
  [false, false, false, false, false, false, false, false, true, false, false, false],
  [true, false, true, false, false, false, false, false, true, false, false, false],
  [true, false, true, false, true, true, false, false, false, false, false, false],
  [true, false, true, false, true, true, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, false, false, true, false],
  [true, false, true, false, false, false, false, false, false, false, true, false],
  [true, false, true, false, true, false, true, false, false, false, true, false],
  [true, false, true, false, true, true, false, false, false, false, true, false],
  [true, false, true, false, true, true, false, false, true, false, false, false],
  [true, false, true, false, true, false, true, false, true, true, false, false],
  [false, false, false, true, false, false, false, false, false, false, false, false],
  [true, false, true, true, false, false, false, true, false, true, false, false],
  [true, false, true, true, false, false, false, true, true, false, false, false],
  [true, false, true, true, false, false, true, false, true, false, false, true],
  [true, false, true, false, false, false, true, false, false, true, false, false]]


-- the light (weight-1) dual support (5 points, 12 bits each)
def core1_ReceiptTau12s10_ : List (List Bool) := [
  [true, false, true, false, true, false, false, false, false, false, false, false],
  [true, false, true, false, true, false, false, false, false, false, false, true],
  [true, false, true, true, false, false, false, false, true, false, false, false],
  [true, false, true, true, false, false, true, false, false, true, false, false],
  [true, false, true, true, false, false, false, false, false, true, false, true]]


-- the heavy (weight-2) dual support (8 points, 12 bits each)
def core2_ReceiptTau12s10_ : List (List Bool) := [
  [false, true, false, true, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, true, false, false, true, false, false, false, false, false, false],
  [true, false, true, false, true, false, true, false, false, true, false, false],
  [true, false, true, false, true, false, true, false, true, false, false, false],
  [true, false, true, false, true, true, true, false, false, false, true, false],
  [true, false, true, false, true, true, true, false, true, true, false, false],
  [true, false, true, true, false, false, false, true, false, false, false, false]]


-- the dual core (the row's sep/support list) (13 points, 12 bits each)
def core_ReceiptTau12s10_ : List (List Bool) := [
  [false, true, false, true, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false, false, false],
  [true, false, true, false, false, true, false, false, false, false, false, false],
  [true, false, true, false, true, false, true, false, false, true, false, false],
  [true, false, true, false, true, false, true, false, true, false, false, false],
  [true, false, true, false, true, true, true, false, false, false, true, false],
  [true, false, true, false, true, true, true, false, true, true, false, false],
  [true, false, true, true, false, false, false, true, false, false, false, false],
  [true, false, true, false, true, false, false, false, false, false, false, false],
  [true, false, true, false, true, false, false, false, false, false, false, true],
  [true, false, true, true, false, false, false, false, true, false, false, false],
  [true, false, true, true, false, false, true, false, false, true, false, false],
  [true, false, true, true, false, false, false, false, false, true, false, true]]


/-- the scaled dual weights (the row's dual, scaled x2). -/
def wt_ReceiptTau12s10_ (a : List Bool) : Nat :=
  (if a = [false, true, false, true, false, false, false, false, false, false, false, false] then 2 else (if a = [true, false, false, false, false, false, false, false, false, false, false, false] then 2 else (if a = [true, false, true, false, false, true, false, false, false, false, false, false] then 2 else (if a = [true, false, true, false, true, false, true, false, false, true, false, false] then 2 else (if a = [true, false, true, false, true, false, true, false, true, false, false, false] then 2 else (if a = [true, false, true, false, true, true, true, false, false, false, true, false] then 2 else (if a = [true, false, true, false, true, true, true, false, true, true, false, false] then 2 else (if a = [true, false, true, true, false, false, false, true, false, false, false, false] then 2 else (if a = [true, false, true, false, true, false, false, false, false, false, false, false] then 1 else (if a = [true, false, true, false, true, false, false, false, false, false, false, true] then 1 else (if a = [true, false, true, true, false, false, false, false, true, false, false, false] then 1 else (if a = [true, false, true, true, false, false, true, false, false, true, false, false] then 1 else (if a = [true, false, true, true, false, false, false, false, false, true, false, true] then 1 else 0)))))))))))))

theorem core_ReceiptTau12s10__nodup : core_ReceiptTau12s10_.Nodup := by decide

theorem core_ReceiptTau12s10__on : ∀ a ∈ core_ReceiptTau12s10_, satOfBits a = true := by
  intro a ha
  simp only [core_ReceiptTau12s10_] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  simp at ha

theorem off_ReceiptTau12s10__off : WeakDual.AllOff off_ReceiptTau12s10_ := by
  intro o ho
  simp only [off_ReceiptTau12s10_] at ho
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  simp at ho

theorem off_ReceiptTau12s10__sub : ∀ o ∈ off_ReceiptTau12s10_, o ∈ A_ReceiptTau12s10_ := by
  intro o ho
  simp only [off_ReceiptTau12s10_] at ho
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  rcases List.mem_cons.mp ho with rfl | ho
  · decide
  simp at ho

theorem core_ReceiptTau12s10__sub : ∀ a ∈ core_ReceiptTau12s10_, a ∈ A_ReceiptTau12s10_ := by
  intro a ha
  simp only [core_ReceiptTau12s10_] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  simp at ha

theorem wt_ReceiptTau12s10__le2 : ∀ a ∈ core_ReceiptTau12s10_, wt_ReceiptTau12s10_ a ≤ 2 := by
  intro a ha
  simp only [core_ReceiptTau12s10_] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  simp at ha

theorem wt_ReceiptTau12s10__mass : WeakDual.wtMass core_ReceiptTau12s10_ wt_ReceiptTau12s10_ = 21 := by decide

-- the heavy-pair witnesses (Btwn), canonical i<j orders
theorem s10_pwit_0_1 : WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] [true, false, false, false, false, false, false, false, false, false, false, false] [false, false, false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_0_2 : WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] [true, false, true, false, false, true, false, false, false, false, false, false] [false, false, false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_0_8 : WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, false] [false, false, false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_0_9 : WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, true] [false, false, false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_0_3 : WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] [true, false, true, false, true, false, true, false, false, true, false, false] [false, false, false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_0_4 : WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] [true, false, true, false, true, false, true, false, true, false, false, false] [false, false, false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_0_5 : WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] [true, false, true, false, true, true, true, false, false, false, true, false] [false, false, false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_0_6 : WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] [true, false, true, false, true, true, true, false, true, true, false, false] [false, false, false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_0_10 : WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] [true, false, true, true, false, false, false, false, true, false, false, false] [false, false, false, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_0_7 : WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] [true, false, true, true, false, false, false, true, false, false, false, false] [false, false, false, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_0_11 : WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] [true, false, true, true, false, false, true, false, false, true, false, false] [false, false, false, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_0_12 : WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] [true, false, true, true, false, false, false, false, false, true, false, true] [false, false, false, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_1_2 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false, false, false] [true, false, true, false, false, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_1_8 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_1_9 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_1_3 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false, false, false] [true, false, true, false, true, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_1_4 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false, false, false] [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_1_5 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false, false, false] [true, false, true, false, true, true, true, false, false, false, true, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_1_6 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false, false, false] [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_1_10 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false, false, false] [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_1_7 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false, false, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_1_11 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false, false, false] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_1_12 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false, false, false] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_2_8 : WeakDual.Btwn [true, false, true, false, false, true, false, false, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_2_9 : WeakDual.Btwn [true, false, true, false, false, true, false, false, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_2_3 : WeakDual.Btwn [true, false, true, false, false, true, false, false, false, false, false, false] [true, false, true, false, true, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_2_4 : WeakDual.Btwn [true, false, true, false, false, true, false, false, false, false, false, false] [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_2_5 : WeakDual.Btwn [true, false, true, false, false, true, false, false, false, false, false, false] [true, false, true, false, true, true, true, false, false, false, true, false] [true, false, true, false, true, true, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_2_6 : WeakDual.Btwn [true, false, true, false, false, true, false, false, false, false, false, false] [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, true, true, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_2_10 : WeakDual.Btwn [true, false, true, false, false, true, false, false, false, false, false, false] [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_2_7 : WeakDual.Btwn [true, false, true, false, false, true, false, false, false, false, false, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_2_11 : WeakDual.Btwn [true, false, true, false, false, true, false, false, false, false, false, false] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_2_12 : WeakDual.Btwn [true, false, true, false, false, true, false, false, false, false, false, false] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_3_8 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, false, false] [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_4_8 : WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_5_8 : WeakDual.Btwn [true, false, true, false, true, true, true, false, false, false, true, false] [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_6_8 : WeakDual.Btwn [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_7_8 : WeakDual.Btwn [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_3_9 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, false, false] [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_4_9 : WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_5_9 : WeakDual.Btwn [true, false, true, false, true, true, true, false, false, false, true, false] [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_6_9 : WeakDual.Btwn [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_7_9 : WeakDual.Btwn [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_3_4 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, false, false] [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_3_5 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, false, false] [true, false, true, false, true, true, true, false, false, false, true, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_3_6 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, false, false] [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, true, false, true, false, true, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_3_10 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, false, false] [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_3_7 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, false, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_3_11 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, false, false] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, false, false, false, true, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_3_12 : WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, false, false] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, false, false, false, false, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_4_5 : WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, true, true, true, false, false, false, true, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_4_6 : WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, true, false, true, false, true, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_4_10 : WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_4_7 : WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_4_11 : WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_4_12 : WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_5_6 : WeakDual.Btwn [true, false, true, false, true, true, true, false, false, false, true, false] [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, false, true, true, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_5_10 : WeakDual.Btwn [true, false, true, false, true, true, true, false, false, false, true, false] [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_5_7 : WeakDual.Btwn [true, false, true, false, true, true, true, false, false, false, true, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_5_11 : WeakDual.Btwn [true, false, true, false, true, true, true, false, false, false, true, false] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, false, true, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_5_12 : WeakDual.Btwn [true, false, true, false, true, true, true, false, false, false, true, false] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_6_10 : WeakDual.Btwn [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_6_7 : WeakDual.Btwn [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_6_11 : WeakDual.Btwn [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, false, true, false, true, false, true, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_6_12 : WeakDual.Btwn [true, false, true, false, true, true, true, false, true, true, false, false] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, false, false, false, false, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_7_10 : WeakDual.Btwn [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, true, false, false, false, true, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_7_11 : WeakDual.Btwn [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, true, false, false, false, true, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))
theorem s10_pwit_7_12 : WeakDual.Btwn [true, false, true, true, false, false, false, true, false, false, false, false] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, true, false, false, false, true, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))))

-- the light-triple witnesses (Btwn3), canonical i<j<k orders
theorem s10_twit_0_1_2 : WeakDual.Btwn3 [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))))
theorem s10_twit_0_1_3 : WeakDual.Btwn3 [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))))
theorem s10_twit_0_1_4 : WeakDual.Btwn3 [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))))
theorem s10_twit_0_2_3 : WeakDual.Btwn3 [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))))
theorem s10_twit_0_2_4 : WeakDual.Btwn3 [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))))
theorem s10_twit_0_3_4 : WeakDual.Btwn3 [true, false, true, false, true, false, false, false, false, false, false, false] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))))
theorem s10_twit_1_2_3 : WeakDual.Btwn3 [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))))
theorem s10_twit_1_2_4 : WeakDual.Btwn3 [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))))
theorem s10_twit_1_3_4 : WeakDual.Btwn3 [true, false, true, false, true, false, false, false, false, false, false, true] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))))
theorem s10_twit_2_3_4 : WeakDual.Btwn3 [true, false, true, true, false, false, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true, false, false] [true, false, true, true, false, false, false, false, false, true, false, true] [true, false, true, true, false, false, true, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))))

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_0 : ∀ q ∈ core_ReceiptTau12s10_, [false, true, false, true, false, false, false, false, false, false, false, false] ≠ q → wt_ReceiptTau12s10_ [false, true, false, true, false, false, false, false, false, false, false, false] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [false, true, false, true, false, false, false, false, false, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_0_1⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_0_2⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_0_3⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_0_4⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_0_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_0_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, true, false, false, false, false, false, false, false, false], by decide, s10_pwit_0_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_0_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_0_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, true, false, false, false, false, false, false, false, false], by decide, s10_pwit_0_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, true, false, false, false, false, false, false, false, false], by decide, s10_pwit_0_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, true, false, false, false, false, false, false, false, false], by decide, s10_pwit_0_12⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_1 : ∀ q ∈ core_ReceiptTau12s10_, [true, false, false, false, false, false, false, false, false, false, false, false] ≠ q → wt_ReceiptTau12s10_ [true, false, false, false, false, false, false, false, false, false, false, false] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_0_1)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_1_2⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_1_3⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_1_4⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_1_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_1_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_1_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_1_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_1_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_1_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_1_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_1_12⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_2 : ∀ q ∈ core_ReceiptTau12s10_, [true, false, true, false, false, true, false, false, false, false, false, false] ≠ q → wt_ReceiptTau12s10_ [true, false, true, false, false, true, false, false, false, false, false, false] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [true, false, true, false, false, true, false, false, false, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_0_2)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_1_2)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_2_3⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_2_4⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false], by decide, s10_pwit_2_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false], by decide, s10_pwit_2_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_2_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_2_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_2_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_2_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_2_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_2_12⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_3 : ∀ q ∈ core_ReceiptTau12s10_, [true, false, true, false, true, false, true, false, false, true, false, false] ≠ q → wt_ReceiptTau12s10_ [true, false, true, false, true, false, true, false, false, true, false, false] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [true, false, true, false, true, false, true, false, false, true, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_0_3)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_1_3)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_2_3)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_3_4⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_3_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, false], by decide, s10_pwit_3_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_3_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_3_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_3_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_3_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, true, false, false], by decide, s10_pwit_3_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false], by decide, s10_pwit_3_12⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_4 : ∀ q ∈ core_ReceiptTau12s10_, [true, false, true, false, true, false, true, false, true, false, false, false] ≠ q → wt_ReceiptTau12s10_ [true, false, true, false, true, false, true, false, true, false, false, false] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [true, false, true, false, true, false, true, false, true, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_0_4)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_1_4)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_2_4)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_3_4)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_4_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, false], by decide, s10_pwit_4_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_4_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_4_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_4_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false], by decide, s10_pwit_4_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_4_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_4_12⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_5 : ∀ q ∈ core_ReceiptTau12s10_, [true, false, true, false, true, true, true, false, false, false, true, false] ≠ q → wt_ReceiptTau12s10_ [true, false, true, false, true, true, true, false, false, false, true, false] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [true, false, true, false, true, true, true, false, false, false, true, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_0_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_1_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_2_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_3_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_4_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false], by decide, s10_pwit_5_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_5_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_5_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_5_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_5_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_5_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_5_12⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_6 : ∀ q ∈ core_ReceiptTau12s10_, [true, false, true, false, true, true, true, false, true, true, false, false] ≠ q → wt_ReceiptTau12s10_ [true, false, true, false, true, true, true, false, true, true, false, false] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [true, false, true, false, true, true, true, false, true, true, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_0_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_1_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_2_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_3_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_4_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_5_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_6_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_6_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, s10_pwit_6_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false], by decide, s10_pwit_6_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, false], by decide, s10_pwit_6_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false], by decide, s10_pwit_6_12⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_7 : ∀ q ∈ core_ReceiptTau12s10_, [true, false, true, true, false, false, false, true, false, false, false, false] ≠ q → wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, true, false, false, false, false] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [true, false, true, true, false, false, false, true, false, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_0_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_1_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_2_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_3_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_4_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_5_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_6_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_7_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_pwit_7_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false], by decide, s10_pwit_7_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, false], by decide, s10_pwit_7_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, false], by decide, s10_pwit_7_12⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_8 : ∀ q ∈ core_ReceiptTau12s10_, [true, false, true, false, true, false, false, false, false, false, false, false] ≠ q → wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, false] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [true, false, true, false, true, false, false, false, false, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_0_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_1_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_2_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_3_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_4_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_5_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_6_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_7_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, true, false, false, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, false, true, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_9 : ∀ q ∈ core_ReceiptTau12s10_, [true, false, true, false, true, false, false, false, false, false, false, true] ≠ q → wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, true] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [true, false, true, false, true, false, false, false, false, false, false, true] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_0_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_1_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_2_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_3_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_4_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_5_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_6_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_7_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, true, false, false, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, false, true, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_10 : ∀ q ∈ core_ReceiptTau12s10_, [true, false, true, true, false, false, false, false, true, false, false, false] ≠ q → wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, true, false, false, false] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [true, false, true, true, false, false, false, false, true, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_0_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_1_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_2_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_3_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_4_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_5_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_6_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_7_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, true, false, false, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, false, true, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_11 : ∀ q ∈ core_ReceiptTau12s10_, [true, false, true, true, false, false, true, false, false, true, false, false] ≠ q → wt_ReceiptTau12s10_ [true, false, true, true, false, false, true, false, false, true, false, false] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [true, false, true, true, false, false, true, false, false, true, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_0_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_1_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_2_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, true, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_3_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_4_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_5_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_6_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_7_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, true, false, false, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, true, false, false, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, true, false, false, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, true, false, false, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, false, true, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data_12 : ∀ q ∈ core_ReceiptTau12s10_, [true, false, true, true, false, false, false, false, false, true, false, true] ≠ q → wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, false, true, false, true] + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn [true, false, true, true, false, false, false, false, false, true, false, true] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_0_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_1_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_2_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_3_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_4_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_5_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_6_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, false], by decide, (WeakDual.Btwn_comm s10_pwit_7_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, false, true, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, false, true, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, false, true, false, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, false, true, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, false, false, false, true, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau12s10_ [true, false, true, true, false, false, true, false, false, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_pair_data : ∀ p ∈ core_ReceiptTau12s10_, ∀ q ∈ core_ReceiptTau12s10_, p ≠ q → wt_ReceiptTau12s10_ p + wt_ReceiptTau12s10_ q ≥ 3 → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn p q o := by
  intro p hp q hq hpq hsum
  simp only [core_ReceiptTau12s10_] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_0 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_1 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_2 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_3 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_4 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_5 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_6 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_7 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_8 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_9 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_10 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_11 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_pair_data_12 q hq hpq hsum
  simp at hp

set_option maxHeartbeats 4000000 in
theorem s10_tri_data_0 : ∀ q ∈ core1_ReceiptTau12s10_, ∀ r ∈ core1_ReceiptTau12s10_, [true, false, true, false, true, false, false, false, false, false, false, false] ≠ q → [true, false, true, false, true, false, false, false, false, false, false, false] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn3 [true, false, true, false, true, false, false, false, false, false, false, false] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau12s10_] at hq
  simp only [core1_ReceiptTau12s10_] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_twit_0_1_2⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_twit_0_1_3⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_twit_0_1_4⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 s10_twit_0_1_2)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_twit_0_2_3⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_twit_0_2_4⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 s10_twit_0_1_3)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 s10_twit_0_2_3)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_twit_0_3_4⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 s10_twit_0_1_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 s10_twit_0_2_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 s10_twit_0_3_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_tri_data_1 : ∀ q ∈ core1_ReceiptTau12s10_, ∀ r ∈ core1_ReceiptTau12s10_, [true, false, true, false, true, false, false, false, false, false, false, true] ≠ q → [true, false, true, false, true, false, false, false, false, false, false, true] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn3 [true, false, true, false, true, false, false, false, false, false, false, true] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau12s10_] at hq
  simp only [core1_ReceiptTau12s10_] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 s10_twit_0_1_2)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 s10_twit_0_1_3)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 s10_twit_0_1_4)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_0_1_2))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_twit_1_2_3⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_twit_1_2_4⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_0_1_3))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 s10_twit_1_2_3)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, s10_twit_1_3_4⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_0_1_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 s10_twit_1_2_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 s10_twit_1_3_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_tri_data_2 : ∀ q ∈ core1_ReceiptTau12s10_, ∀ r ∈ core1_ReceiptTau12s10_, [true, false, true, true, false, false, false, false, true, false, false, false] ≠ q → [true, false, true, true, false, false, false, false, true, false, false, false] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn3 [true, false, true, true, false, false, false, false, true, false, false, false] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau12s10_] at hq
  simp only [core1_ReceiptTau12s10_] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 s10_twit_0_1_2))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 s10_twit_0_2_3)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 s10_twit_0_2_4)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_0_1_2)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 s10_twit_1_2_3)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 s10_twit_1_2_4)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_0_2_3))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_1_2_3))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, true, false, false, true], by decide, s10_twit_2_3_4⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_0_2_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_1_2_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 s10_twit_2_3_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_tri_data_3 : ∀ q ∈ core1_ReceiptTau12s10_, ∀ r ∈ core1_ReceiptTau12s10_, [true, false, true, true, false, false, true, false, false, true, false, false] ≠ q → [true, false, true, true, false, false, true, false, false, true, false, false] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn3 [true, false, true, true, false, false, true, false, false, true, false, false] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau12s10_] at hq
  simp only [core1_ReceiptTau12s10_] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 s10_twit_0_1_3))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 s10_twit_0_2_3))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 s10_twit_0_3_4)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_0_1_3)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 s10_twit_1_2_3))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 s10_twit_1_3_4)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_0_2_3)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_1_2_3)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 s10_twit_2_3_4)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_0_3_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_1_3_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_2_3_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_tri_data_4 : ∀ q ∈ core1_ReceiptTau12s10_, ∀ r ∈ core1_ReceiptTau12s10_, [true, false, true, true, false, false, false, false, false, true, false, true] ≠ q → [true, false, true, true, false, false, false, false, false, true, false, true] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn3 [true, false, true, true, false, false, false, false, false, true, false, true] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau12s10_] at hq
  simp only [core1_ReceiptTau12s10_] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 s10_twit_0_1_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 s10_twit_0_2_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 s10_twit_0_3_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_0_1_4)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 s10_twit_1_2_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 s10_twit_1_3_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_0_2_4)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_1_2_4)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 s10_twit_2_3_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_0_3_4)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_1_3_4)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 s10_twit_2_3_4)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem s10_tri_data_full : ∀ p ∈ core1_ReceiptTau12s10_, ∀ q ∈ core1_ReceiptTau12s10_, ∀ r ∈ core1_ReceiptTau12s10_, p ≠ q → p ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn3 p q r o := by
  intro p hp q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau12s10_] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_tri_data_0 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_tri_data_1 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_tri_data_2 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_tri_data_3 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact s10_tri_data_4 q hq r hr hpq hpr hqr
  simp at hp

theorem s10_wt1_mem : ∀ a ∈ core_ReceiptTau12s10_, wt_ReceiptTau12s10_ a = 1 → a ∈ core1_ReceiptTau12s10_ := by
  intro a ha h1
  simp only [core_ReceiptTau12s10_] at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact absurd h1 (by decide)
  rcases List.mem_cons.mp ha with rfl | ha
  · exact absurd h1 (by decide)
  rcases List.mem_cons.mp ha with rfl | ha
  · exact absurd h1 (by decide)
  rcases List.mem_cons.mp ha with rfl | ha
  · exact absurd h1 (by decide)
  rcases List.mem_cons.mp ha with rfl | ha
  · exact absurd h1 (by decide)
  rcases List.mem_cons.mp ha with rfl | ha
  · exact absurd h1 (by decide)
  rcases List.mem_cons.mp ha with rfl | ha
  · exact absurd h1 (by decide)
  rcases List.mem_cons.mp ha with rfl | ha
  · exact absurd h1 (by decide)
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  rcases List.mem_cons.mp ha with rfl | ha
  · decide
  simp at ha

theorem s10_tri_data : ∀ p ∈ core_ReceiptTau12s10_, ∀ q ∈ core_ReceiptTau12s10_, ∀ r ∈ core_ReceiptTau12s10_, p ≠ q → p ≠ r → q ≠ r →
    wt_ReceiptTau12s10_ p + wt_ReceiptTau12s10_ q ≤ 2 → wt_ReceiptTau12s10_ p + wt_ReceiptTau12s10_ r ≤ 2 → wt_ReceiptTau12s10_ q + wt_ReceiptTau12s10_ r ≤ 2 → wt_ReceiptTau12s10_ p + wt_ReceiptTau12s10_ q + wt_ReceiptTau12s10_ r ≥ 3 →
    ∃ o ∈ off_ReceiptTau12s10_, WeakDual.Btwn3 p q r o := by
  intro p hp q hq r hr hpq hpr hqr h12 h13 h23 hsum
  have hw := wt_ReceiptTau12s10__le2
  have w1 : wt_ReceiptTau12s10_ p = 1 := by omega
  have w2 : wt_ReceiptTau12s10_ q = 1 := by omega
  have w3 : wt_ReceiptTau12s10_ r = 1 := by omega
  exact s10_tri_data_full (s10_wt1_mem p hp w1) (s10_wt1_mem q hq w2) (s10_wt1_mem r hr w3) hpq hpr hqr

theorem s10_cert : WeakDual.WeakDualCert2 off_ReceiptTau12s10_ core_ReceiptTau12s10_ wt_ReceiptTau12s10_ 10 :=
  ⟨core_ReceiptTau12s10__on, core_ReceiptTau12s10__nodup, wt_ReceiptTau12s10__le2, s10_pair_data, s10_tri_data, by decide⟩

/-- THE n=12 WINDOW'S RECEIPT at the s=10 rung: every 10-term DNF errs somewhere on the A-set (the scaled-dual shape: mass 21 > 2*10, so tau(12) >= 11 at this certificate). -/
theorem receipt_tau12_scaled : ∀ terms : List (List Lit), terms.length = 10 →
    ∃ a ∈ A_ReceiptTau12s10_, dnfVal terms a ≠ satOfBits a :=
  fun terms hlen => by
    obtain ⟨a, ha, hne⟩ :=
      WeakDual.err_unconditional_of off_ReceiptTau12s10_ core_ReceiptTau12s10_ terms off_ReceiptTau12s10__off
        (fun hadm => WeakDual.weak_dual_err2_of_cert off_ReceiptTau12s10_ core_ReceiptTau12s10_ wt_ReceiptTau12s10_ 10 s10_cert terms hlen hadm)
    refine ⟨a, ?_, hne⟩
    rcases List.mem_append.mp ha with h | h
    · exact off_ReceiptTau12s10__sub a h
    · exact core_ReceiptTau12s10__sub a h


end ReceiptTau12
