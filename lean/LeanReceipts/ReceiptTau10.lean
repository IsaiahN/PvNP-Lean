import LeanReceipts.Statement
import LeanReceipts.WeakDual
import LeanReceipts.WeakDualExt
import Mathlib.Tactic

/-!
# ReceiptTau10 — the BR3-c-β window receipts at the n=10 window

## the s=12 rung — data provenance: `record/data/rung12_certificate.json`, row s=12 (the n=10 ladder's only dual-weights row; rung_n10_results.jsonl does not exist).
The harness `PvNP-Lean/runs/instruments/weak_dual_pairs.py` (window `n10`) extracted this certificate and verified, at that rung:
  * THE PARSER CHECK (first, per the honesty rules): the ON/OFF split
    recomputed by the toy satOfBits semantics matches the row's own counts
    (57 ON / 33 OFF).
  * the dual core is Nodup, inside the A-set, and all-ON;
  * the dual solution is FRACTIONAL (the row's nu* = 12.5); scaled x2 it is integral, weights 1 and 2,
    scaled mass W' = 25 > 2*s = 24;
  * the pairwise hypothesis is INCOMPLETE over the full core (141/153 = 0.9216 — the F-datum; the
    uncovered pairs are weight-1+weight-1 and their co-cubes are
    exhibited in the harness bank), so the receipt's load bound <= 2 is
    carried by the HEAVY-PAIR witnesses (98/98) and the LIGHT-TRIPLE Btwn3 witnesses (165/165);
  * the brute-force cross-check over all 3^10 cubes agrees:
    max admissible scaled load 2.
  F-datum pair: p=1011001100 q=1011101000 co-cube=1011*01*00
  F-datum pair: p=1011001100 q=1110001100 co-cube=1*1*001100
  F-datum pair: p=1011001100 q=1111001000 co-cube=1*11001*00
  F-datum pair: p=1011100000 q=1011100001 co-cube=101110000*
  F-datum pair: p=1011100000 q=1011101000 co-cube=101110*000
  F-datum pair: p=1011100001 q=1111000001 co-cube=1*11*00001
  F-datum pair: p=1100101000 q=1110101000 co-cube=11*0101000
  F-datum pair: p=1110001001 q=1110001100 co-cube=1110001*0*
  F-datum pair: p=1110001100 q=1110101000 co-cube=1110*01*00
  F-datum pair: p=1110001100 q=1111001000 co-cube=111*001*00
  F-datum pair: p=1111000000 q=1111000001 co-cube=111100000*
  F-datum pair: p=1111000000 q=1111001000 co-cube=111100*000

Every fact here is explicit kernel-checked Lean data (the literals below);
zero sorries. Filter-level receipts only — no P vs NP claim and no P != NP
claim anywhere.
-/

namespace ReceiptTau10

-- the A-set, verbatim from the s=12 row (90 points, 10 bits each)
def A_ReceiptTau10 : List (List Bool) := [
  [false, true, false, false, false, false, false, false, false, false],
  [false, true, false, false, false, false, false, false, false, true],
  [false, true, false, false, false, false, false, false, true, false],
  [false, true, false, false, false, false, false, true, false, false],
  [false, true, false, false, false, false, true, false, false, false],
  [false, true, false, false, false, true, false, false, false, false],
  [false, true, false, false, true, false, false, false, false, false],
  [false, true, false, true, false, false, false, false, false, false],
  [false, true, true, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, false],
  [true, false, false, false, false, false, false, false, false, true],
  [true, false, false, false, false, false, false, false, true, false],
  [true, false, false, false, false, false, false, true, false, false],
  [true, false, false, false, false, false, true, false, false, false],
  [true, false, false, false, false, true, false, false, false, false],
  [true, false, false, false, true, false, false, false, false, false],
  [true, false, false, true, false, false, false, false, false, false],
  [true, false, true, false, false, true, false, false, false, false],
  [true, false, true, false, false, true, false, false, false, true],
  [true, false, true, false, false, true, false, false, true, false],
  [true, false, true, false, false, true, false, true, false, false],
  [true, false, true, false, false, true, true, false, false, false],
  [true, false, true, false, true, false, false, false, false, false],
  [true, false, true, false, true, false, false, false, false, true],
  [true, false, true, false, true, false, false, false, true, false],
  [true, false, true, false, true, false, false, true, false, false],
  [true, false, true, true, false, false, false, false, false, false],
  [true, false, true, true, false, false, false, false, false, true],
  [true, false, true, true, false, false, false, false, true, false],
  [true, false, true, true, false, false, true, false, false, false],
  [true, false, true, true, false, false, true, true, false, false],
  [true, false, true, true, true, false, false, false, false, false],
  [true, false, true, true, true, false, true, false, false, false],
  [true, true, false, false, true, false, false, true, false, false],
  [true, true, false, false, true, false, false, true, false, true],
  [true, true, false, false, true, false, false, true, true, false],
  [true, true, false, false, true, false, true, false, false, false],
  [true, true, false, false, true, true, false, true, false, false],
  [true, true, false, false, true, true, true, false, false, false],
  [true, true, false, true, false, false, false, false, true, false],
  [true, true, false, true, false, false, false, false, true, true],
  [true, true, true, false, false, false, true, false, false, false],
  [true, true, true, false, false, false, true, false, false, true],
  [true, true, true, false, false, false, true, false, true, false],
  [true, true, true, false, false, false, true, true, false, false],
  [true, true, true, false, false, true, false, false, false, false],
  [true, true, true, false, true, false, false, false, false, false],
  [true, true, true, false, true, false, true, false, false, false],
  [true, true, true, false, true, true, false, false, false, false],
  [true, true, true, false, false, true, false, false, false, true],
  [true, true, true, false, false, true, false, false, true, false],
  [true, true, true, false, true, true, false, true, false, false],
  [true, true, true, true, false, false, false, false, false, false],
  [true, true, true, true, false, false, true, false, false, false],
  [true, false, true, true, true, false, false, false, false, true],
  [true, true, true, true, false, false, false, false, false, true],
  [true, false, true, true, true, false, false, false, true, false],
  [false, false, false, false, false, false, false, false, false, false],
  [true, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, false],
  [true, false, true, true, false, false, true, false, false, true],
  [true, false, true, true, false, false, true, false, true, false],
  [true, false, true, true, false, false, false, true, false, false],
  [false, false, false, false, false, false, true, false, false, false],
  [true, false, true, false, false, false, true, false, false, false],
  [true, false, true, true, true, false, false, true, false, false],
  [true, true, false, false, false, false, false, false, false, false],
  [true, true, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false],
  [true, false, true, false, false, false, false, true, false, false],
  [true, true, false, false, false, false, true, false, false, false],
  [true, false, true, false, true, false, true, false, false, false],
  [true, false, true, false, true, true, false, false, false, false],
  [true, false, true, false, true, true, false, true, false, false],
  [true, true, false, false, false, false, false, true, false, false],
  [true, true, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false],
  [true, false, true, false, false, false, false, false, true, false],
  [true, true, false, false, false, false, false, false, true, false],
  [true, true, true, false, false, false, false, false, false, false],
  [true, true, false, false, false, true, false, false, false, false],
  [true, true, true, false, false, true, false, true, false, false],
  [true, true, true, false, false, true, true, false, false, false],
  [true, true, true, false, true, false, true, false, false, true],
  [true, true, true, true, false, false, true, false, false, true],
  [true, true, true, true, true, false, false, false, false, false],
  [true, true, true, true, true, false, true, false, false, false],
  [true, false, true, true, true, false, true, false, false, true]]


-- the OFF members (the toy split matched the row's counts) (33 points, 10 bits each)
def off_ReceiptTau10 : List (List Bool) := [
  [false, false, false, false, false, false, false, false, false, false],
  [true, false, true, false, false, false, false, false, false, false],
  [false, false, false, false, false, true, false, false, false, false],
  [false, false, false, false, true, false, false, false, false, false],
  [false, false, false, true, false, false, false, false, false, false],
  [true, false, true, true, false, false, true, false, false, true],
  [true, false, true, true, false, false, true, false, true, false],
  [true, false, true, true, false, false, false, true, false, false],
  [false, false, false, false, false, false, true, false, false, false],
  [true, false, true, false, false, false, true, false, false, false],
  [true, false, true, true, true, false, false, true, false, false],
  [true, true, false, false, false, false, false, false, false, false],
  [true, true, false, false, true, false, false, false, false, false],
  [false, false, false, false, false, false, false, true, false, false],
  [true, false, true, false, false, false, false, true, false, false],
  [true, true, false, false, false, false, true, false, false, false],
  [true, false, true, false, true, false, true, false, false, false],
  [true, false, true, false, true, true, false, false, false, false],
  [true, false, true, false, true, true, false, true, false, false],
  [true, true, false, false, false, false, false, true, false, false],
  [true, true, false, true, false, false, false, false, false, false],
  [false, false, false, false, false, false, false, false, true, false],
  [true, false, true, false, false, false, false, false, true, false],
  [true, true, false, false, false, false, false, false, true, false],
  [true, true, true, false, false, false, false, false, false, false],
  [true, true, false, false, false, true, false, false, false, false],
  [true, true, true, false, false, true, false, true, false, false],
  [true, true, true, false, false, true, true, false, false, false],
  [true, true, true, false, true, false, true, false, false, true],
  [true, true, true, true, false, false, true, false, false, true],
  [true, true, true, true, true, false, false, false, false, false],
  [true, true, true, true, true, false, true, false, false, false],
  [true, false, true, true, true, false, true, false, false, true]]


-- the light (weight-1) dual support (11 points, 10 bits each)
def core1_ReceiptTau10 : List (List Bool) := [
  [true, false, true, true, false, false, true, true, false, false],
  [true, false, true, true, true, false, false, false, false, false],
  [true, false, true, true, true, false, false, false, false, true],
  [true, false, true, true, true, false, true, false, false, false],
  [true, true, false, false, true, false, true, false, false, false],
  [true, true, true, false, false, false, true, false, false, true],
  [true, true, true, false, false, false, true, true, false, false],
  [true, true, true, false, true, false, true, false, false, false],
  [true, true, true, true, false, false, false, false, false, false],
  [true, true, true, true, false, false, false, false, false, true],
  [true, true, true, true, false, false, true, false, false, false]]


-- the heavy (weight-2) dual support (7 points, 10 bits each)
def core2_ReceiptTau10 : List (List Bool) := [
  [false, true, false, false, false, false, false, true, false, false],
  [true, false, false, false, false, false, false, false, false, false],
  [true, false, true, false, false, true, true, false, false, false],
  [true, false, true, false, true, false, false, true, false, false],
  [true, true, false, false, true, true, false, true, false, false],
  [true, true, false, true, false, false, false, false, true, false],
  [true, true, true, false, false, true, false, false, true, false]]


-- the dual core (the row's sep/support list) (18 points, 10 bits each)
def core_ReceiptTau10 : List (List Bool) := [
  [false, true, false, false, false, false, false, true, false, false],
  [true, false, false, false, false, false, false, false, false, false],
  [true, false, true, false, false, true, true, false, false, false],
  [true, false, true, false, true, false, false, true, false, false],
  [true, true, false, false, true, true, false, true, false, false],
  [true, true, false, true, false, false, false, false, true, false],
  [true, true, true, false, false, true, false, false, true, false],
  [true, false, true, true, false, false, true, true, false, false],
  [true, false, true, true, true, false, false, false, false, false],
  [true, false, true, true, true, false, false, false, false, true],
  [true, false, true, true, true, false, true, false, false, false],
  [true, true, false, false, true, false, true, false, false, false],
  [true, true, true, false, false, false, true, false, false, true],
  [true, true, true, false, false, false, true, true, false, false],
  [true, true, true, false, true, false, true, false, false, false],
  [true, true, true, true, false, false, false, false, false, false],
  [true, true, true, true, false, false, false, false, false, true],
  [true, true, true, true, false, false, true, false, false, false]]


/-- the scaled dual weights (the row's dual, scaled x2). -/
def wt_ReceiptTau10 (a : List Bool) : Nat :=
  (if a = [false, true, false, false, false, false, false, true, false, false] then 2 else (if a = [true, false, false, false, false, false, false, false, false, false] then 2 else (if a = [true, false, true, false, false, true, true, false, false, false] then 2 else (if a = [true, false, true, false, true, false, false, true, false, false] then 2 else (if a = [true, true, false, false, true, true, false, true, false, false] then 2 else (if a = [true, true, false, true, false, false, false, false, true, false] then 2 else (if a = [true, true, true, false, false, true, false, false, true, false] then 2 else (if a = [true, false, true, true, false, false, true, true, false, false] then 1 else (if a = [true, false, true, true, true, false, false, false, false, false] then 1 else (if a = [true, false, true, true, true, false, false, false, false, true] then 1 else (if a = [true, false, true, true, true, false, true, false, false, false] then 1 else (if a = [true, true, false, false, true, false, true, false, false, false] then 1 else (if a = [true, true, true, false, false, false, true, false, false, true] then 1 else (if a = [true, true, true, false, false, false, true, true, false, false] then 1 else (if a = [true, true, true, false, true, false, true, false, false, false] then 1 else (if a = [true, true, true, true, false, false, false, false, false, false] then 1 else (if a = [true, true, true, true, false, false, false, false, false, true] then 1 else (if a = [true, true, true, true, false, false, true, false, false, false] then 1 else 0))))))))))))))))))

theorem core_ReceiptTau10_nodup : core_ReceiptTau10.Nodup := by decide

theorem core_ReceiptTau10_on : ∀ a ∈ core_ReceiptTau10, satOfBits a = true := by
  intro a ha
  simp only [core_ReceiptTau10] at ha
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

theorem off_ReceiptTau10_off : WeakDual.AllOff off_ReceiptTau10 := by
  intro o ho
  simp only [off_ReceiptTau10] at ho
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

theorem off_ReceiptTau10_sub : ∀ o ∈ off_ReceiptTau10, o ∈ A_ReceiptTau10 := by
  intro o ho
  simp only [off_ReceiptTau10] at ho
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

theorem core_ReceiptTau10_sub : ∀ a ∈ core_ReceiptTau10, a ∈ A_ReceiptTau10 := by
  intro a ha
  simp only [core_ReceiptTau10] at ha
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

theorem wt_ReceiptTau10_le2 : ∀ a ∈ core_ReceiptTau10, wt_ReceiptTau10 a ≤ 2 := by
  intro a ha
  simp only [core_ReceiptTau10] at ha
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

theorem wt_ReceiptTau10_mass : WeakDual.wtMass core_ReceiptTau10 wt_ReceiptTau10 = 25 := by decide

-- the heavy-pair witnesses (Btwn), canonical i<j orders
theorem pwit_0_1 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, false, false, false, false, false, false, false, false, false] [false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_2 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, false, true, false, false, true, true, false, false, false] [false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_3 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, false, true, false, true, false, false, true, false, false] [false, false, false, false, false, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_7 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, false, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_8 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, false, true, true, true, false, false, false, false, false] [false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_9 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, false, true, true, true, false, false, false, false, true] [false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_10 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, false, true, true, true, false, true, false, false, false] [false, false, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_11 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_4 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, true, false, false, true, true, false, true, false, false] [true, true, false, false, false, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_5 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, true, false, true, false, false, false, false, true, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_12 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_13 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, false, false, false, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_6 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, true, true, false, false, true, false, false, true, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_14 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_15 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_16 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_0_17 : WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_2 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, false, true, false, false, true, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_3 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, false, true, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_7 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, false, true, true, false, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_8 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, false, true, true, true, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_9 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, false, true, true, true, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_10 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, false, true, true, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_11 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_4 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, true, false, false, true, true, false, true, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_5 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, true, false, true, false, false, false, false, true, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_12 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_13 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_6 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, true, true, false, false, true, false, false, true, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_14 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_15 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_16 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_1_17 : WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_3 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, false, true, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_7 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, false, true, true, false, false, true, true, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_8 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, false, true, true, true, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_9 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, false, true, true, true, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_10 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, false, true, true, true, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_11 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_4 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, true, false, false, true, true, false, true, false, false] [true, false, true, false, true, true, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_5 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, true, false, true, false, false, false, false, true, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_12 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_13 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_6 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, true, true, false, false, true, false, false, true, false] [true, true, true, false, false, true, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_14 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_15 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_16 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_2_17 : WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_7 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, false, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_8 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_9 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, false, true, true, true, false, false, false, false, true] [true, false, true, true, true, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_10 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, false, true, true, true, false, true, false, false, false] [true, false, true, true, true, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_11 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, false, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_4 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, true, false, false, true, true, false, true, false, false] [true, false, true, false, true, true, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_5 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, true, false, true, false, false, false, false, true, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_12 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, true, true, false, false, false, true, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_13 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_6 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, true, true, false, false, true, false, false, true, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_14 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, true, false, true, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_15 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_16 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_3_17 : WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_7 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, false, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_5_7 : WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, false, false, true, false, true, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_6_7 : WeakDual.Btwn [true, true, true, false, false, true, false, false, true, false] [true, false, true, true, false, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_8 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_5_8 : WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] [true, false, true, true, true, false, false, false, false, false] [true, true, false, true, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_6_8 : WeakDual.Btwn [true, true, true, false, false, true, false, false, true, false] [true, false, true, true, true, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_9 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, false, true, true, true, false, false, false, false, true] [true, false, true, true, true, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_5_9 : WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] [true, false, true, true, true, false, false, false, false, true] [true, true, false, true, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_6_9 : WeakDual.Btwn [true, true, true, false, false, true, false, false, true, false] [true, false, true, true, true, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_10 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, false, true, true, true, false, true, false, false, false] [true, false, true, true, true, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_5_10 : WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] [true, false, true, true, true, false, true, false, false, false] [true, false, true, true, false, false, true, false, true, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_6_10 : WeakDual.Btwn [true, true, true, false, false, true, false, false, true, false] [true, false, true, true, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_11 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, false, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_5_11 : WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] [true, true, false, false, true, false, true, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_6_11 : WeakDual.Btwn [true, true, true, false, false, true, false, false, true, false] [true, true, false, false, true, false, true, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_5 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, true, false, true, false, false, false, false, true, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_12 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_13 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, false, false, false, false, false, true, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_6 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, true, true, false, false, true, false, false, true, false] [true, true, false, false, false, true, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_14 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, false, false, true, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_15 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_16 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_4_17 : WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_5_12 : WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] [true, true, true, false, false, false, true, false, false, true] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_5_13 : WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] [true, true, true, false, false, false, true, true, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_5_6 : WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] [true, true, true, false, false, true, false, false, true, false] [true, true, false, false, false, false, false, false, true, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_5_14 : WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] [true, true, true, false, true, false, true, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_5_15 : WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] [true, true, true, true, false, false, false, false, false, false] [true, true, false, true, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_5_16 : WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] [true, true, true, true, false, false, false, false, false, true] [true, true, false, true, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_5_17 : WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] [true, true, true, true, false, false, true, false, false, false] [true, true, false, true, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_6_12 : WeakDual.Btwn [true, true, true, false, false, true, false, false, true, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_6_13 : WeakDual.Btwn [true, true, true, false, false, true, false, false, true, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_6_14 : WeakDual.Btwn [true, true, true, false, false, true, false, false, true, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_6_15 : WeakDual.Btwn [true, true, true, false, false, true, false, false, true, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_6_16 : WeakDual.Btwn [true, true, true, false, false, true, false, false, true, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))
theorem pwit_6_17 : WeakDual.Btwn [true, true, true, false, false, true, false, false, true, false] [true, true, true, true, false, false, true, false, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.cons (by decide) (WeakDual.Btwn.nil))))))))))

-- the light-triple witnesses (Btwn3), canonical i<j<k orders
theorem twit_0_1_2 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, false, false, false, true] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_1_3 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, true, false, false, false] [true, false, true, true, false, false, false, true, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_1_4 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_1_5 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_1_6 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_1_7 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_1_8 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, true, false, false, false, true, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_1_9 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_1_10 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, true, false, false, false, true, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_2_3 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, true] [true, false, true, true, true, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_2_4 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, false, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_2_5 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_2_6 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_2_7 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_2_8 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, true, true, false, false, false, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_2_9 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, true, true, false, false, false, false, false, true] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_2_10 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_3_4 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_3_5 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_3_6 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_3_7 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_3_8 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, true, false, false, false, true, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_3_9 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_3_10 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, true, true, true, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_4_5 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_4_6 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_4_7 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_4_8 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_4_9 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_4_10 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_5_6 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_5_7 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_5_8 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_5_9 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_5_10 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_6_7 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_6_8 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_6_9 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_6_10 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_7_8 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_7_9 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_7_10 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_8_9 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_8_10 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, true, false, false, false, true, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_0_9_10 : WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_2_3 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, false, false, false, true] [true, false, true, true, true, false, true, false, false, false] [true, false, true, true, true, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_2_4 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, false, false, true, false, true, false, false, false] [true, true, false, false, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_2_5 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_2_6 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_2_7 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, true, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_2_8 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_2_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, true, true, false, false, false, false, false, true] [true, true, true, true, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_2_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, false, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_3_4 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, false, false, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_3_5 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_3_6 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_3_7 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, true, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_3_8 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_3_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_3_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, false, true, true, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, true, true, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_4_5 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_4_6 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_4_7 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, false, false, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_4_8 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_4_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_4_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_5_6 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_5_7 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_5_8 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_5_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_5_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_6_7 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_6_8 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_6_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_6_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_7_8 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_7_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_7_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_8_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, true, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_8_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, true, true, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_1_9_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_3_4 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, false, true, true, true, false, true, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, false, false, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_3_5 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_3_6 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_3_7 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, true, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_3_8 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, false, true, true, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_3_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, false, true, true, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_3_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, false, true, true, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_4_5 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_4_6 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_4_7 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, false, false, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_4_8 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_4_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_4_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_5_6 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_5_7 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_5_8 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_5_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, true] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_5_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_6_7 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_6_8 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_6_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_6_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_7_8 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_7_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_7_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_8_9 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, true, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_8_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_2_9_10 : WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] [true, true, true, true, false, false, false, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_4_5 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_4_6 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_4_7 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, true, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_4_8 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_4_9 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_4_10 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_5_6 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_5_7 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_5_8 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_5_9 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_5_10 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_6_7 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_6_8 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_6_9 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_6_10 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_7_8 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_7_9 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_7_10 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, false, true, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_8_9 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_8_10 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, true, true, true, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_3_9_10 : WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, false, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_5_6 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, true, false, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_5_7 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, true, false, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_5_8 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_5_9 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, true] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_5_10 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, true, false, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_6_7 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, false, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_6_8 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_6_9 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_6_10 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, false, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_7_8 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_7_9 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_7_10 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, false, false, false, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_8_9 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_8_10 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_4_9_10 : WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, true, false, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_5_6_7 : WeakDual.Btwn3 [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_5_6_8 : WeakDual.Btwn3 [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_5_6_9 : WeakDual.Btwn3 [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_5_6_10 : WeakDual.Btwn3 [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_5_7_8 : WeakDual.Btwn3 [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_5_7_9 : WeakDual.Btwn3 [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_5_7_10 : WeakDual.Btwn3 [true, true, true, false, false, false, true, false, false, true] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, true, false, true, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_5_8_9 : WeakDual.Btwn3 [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_5_8_10 : WeakDual.Btwn3 [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_5_9_10 : WeakDual.Btwn3 [true, true, true, false, false, false, true, false, false, true] [true, true, true, true, false, false, false, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_6_7_8 : WeakDual.Btwn3 [true, true, true, false, false, false, true, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_6_7_9 : WeakDual.Btwn3 [true, true, true, false, false, false, true, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_6_7_10 : WeakDual.Btwn3 [true, true, true, false, false, false, true, true, false, false] [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, true, true, true, false, true, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_6_8_9 : WeakDual.Btwn3 [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_6_8_10 : WeakDual.Btwn3 [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_6_9_10 : WeakDual.Btwn3 [true, true, true, false, false, false, true, true, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_7_8_9 : WeakDual.Btwn3 [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_7_8_10 : WeakDual.Btwn3 [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, true, false, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_7_9_10 : WeakDual.Btwn3 [true, true, true, false, true, false, true, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, true, true, false, false, false, false, false, false, false] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))
theorem twit_8_9_10 : WeakDual.Btwn3 [true, true, true, true, false, false, false, false, false, false] [true, true, true, true, false, false, false, false, false, true] [true, true, true, true, false, false, true, false, false, false] [true, true, true, true, false, false, true, false, false, true] := WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.cons (by decide) (WeakDual.Btwn3.nil))))))))))

set_option maxHeartbeats 4000000 in
theorem pair_data_0 : ∀ q ∈ core_ReceiptTau10, [false, true, false, false, false, false, false, true, false, false] ≠ q → wt_ReceiptTau10 [false, true, false, false, false, false, false, true, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [false, true, false, false, false, false, false, true, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false], by decide, pwit_0_1⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false], by decide, pwit_0_2⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, true, false, false], by decide, pwit_0_3⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, true, false, false], by decide, pwit_0_4⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_0_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_0_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, pwit_0_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false], by decide, pwit_0_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false], by decide, pwit_0_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false], by decide, pwit_0_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_0_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_0_12⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, true, false, false], by decide, pwit_0_13⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_0_14⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_0_15⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_0_16⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_0_17⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_1 : ∀ q ∈ core_ReceiptTau10, [true, false, false, false, false, false, false, false, false, false] ≠ q → wt_ReceiptTau10 [true, false, false, false, false, false, false, false, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, false, false, false, false, false, false, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_1)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_2⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_3⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_1_4⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_1_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_1_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_12⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_13⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_14⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_15⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_16⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_1_17⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_2 : ∀ q ∈ core_ReceiptTau10, [true, false, true, false, false, true, true, false, false, false] ≠ q → wt_ReceiptTau10 [true, false, true, false, false, true, true, false, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, false, true, false, false, true, true, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_2)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_2)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_2_3⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, false, false, false, false], by decide, pwit_2_4⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_2_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, true, true, false, false, false], by decide, pwit_2_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, pwit_2_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_2_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_2_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, pwit_2_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, pwit_2_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, pwit_2_12⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, pwit_2_13⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, pwit_2_14⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_2_15⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_2_16⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, pwit_2_17⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_3 : ∀ q ∈ core_ReceiptTau10, [true, false, true, false, true, false, false, true, false, false] ≠ q → wt_ReceiptTau10 [true, false, true, false, true, false, false, true, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, false, true, false, true, false, false, true, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_0_3)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_3)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_3)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, false, true, false, false], by decide, pwit_3_4⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_3_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_3_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, pwit_3_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, true, false, false, true, false, false], by decide, pwit_3_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, true, false, false, true, false, false], by decide, pwit_3_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, true, false, false, true, false, false], by decide, pwit_3_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, pwit_3_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_3_12⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, true, false, false], by decide, pwit_3_13⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, pwit_3_14⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_3_15⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_3_16⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_3_17⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_4 : ∀ q ∈ core_ReceiptTau10, [true, true, false, false, true, true, false, true, false, false] ≠ q → wt_ReceiptTau10 [true, true, false, false, true, true, false, true, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, true, false, false, true, true, false, true, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_0_4)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_4)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_4)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, true, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_3_4)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_4_5⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, true, false, false, false, false], by decide, pwit_4_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, pwit_4_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, true, false, false, true, false, false], by decide, pwit_4_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, true, false, false, true, false, false], by decide, pwit_4_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, true, false, false, true, false, false], by decide, pwit_4_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, pwit_4_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_4_12⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, true, false, false], by decide, pwit_4_13⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, pwit_4_14⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_4_15⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_4_16⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_4_17⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_5 : ∀ q ∈ core_ReceiptTau10, [true, true, false, true, false, false, false, false, true, false] ≠ q → wt_ReceiptTau10 [true, true, false, true, false, false, false, false, true, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, true, false, true, false, false, false, false, true, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_3_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_4_5)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, true, false], by decide, pwit_5_6⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, true, false, true, false], by decide, pwit_5_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, true, false, false, false, false, false, false], by decide, pwit_5_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, true, false, false, false, false, false, false], by decide, pwit_5_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, true, false, true, false], by decide, pwit_5_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_5_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_5_12⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_5_13⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_5_14⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, true, false, false, false, false, false, false], by decide, pwit_5_15⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, true, false, false, false, false, false, false], by decide, pwit_5_16⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, true, false, false, false, false, false, false], by decide, pwit_5_17⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_6 : ∀ q ∈ core_ReceiptTau10, [true, true, true, false, false, true, false, false, true, false] ≠ q → wt_ReceiptTau10 [true, true, true, false, false, true, false, false, true, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, true, true, false, false, true, false, false, true, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, true, true, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_3_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, true, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_4_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, true, false], by decide, (WeakDual.Btwn_comm pwit_5_6)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_6_7⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_6_8⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_6_9⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, pwit_6_10⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, pwit_6_11⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, pwit_6_12⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, pwit_6_13⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, pwit_6_14⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, pwit_6_15⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, pwit_6_16⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, pwit_6_17⟩
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_7 : ∀ q ∈ core_ReceiptTau10, [true, false, true, true, false, false, true, true, false, false] ≠ q → wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, false, true, true, false, false, true, true, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_0_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_3_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_4_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, true, false, true, false], by decide, (WeakDual.Btwn_comm pwit_5_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_7)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_8 : ∀ q ∈ core_ReceiptTau10, [true, false, true, true, true, false, false, false, false, false] ≠ q → wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, false, true, true, true, false, false, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, true, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_3_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, true, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_4_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, true, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_5_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_8)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_9 : ∀ q ∈ core_ReceiptTau10, [true, false, true, true, true, false, false, false, false, true] ≠ q → wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, false, true, true, true, false, false, false, false, true] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, true, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_3_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, true, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_4_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, true, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_5_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_9)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_10 : ∀ q ∈ core_ReceiptTau10, [true, false, true, true, true, false, true, false, false, false] ≠ q → wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, false, true, true, true, false, true, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[false, false, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, true, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_3_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, true, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_4_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, true, false, false, true, false, true, false], by decide, (WeakDual.Btwn_comm pwit_5_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_10)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_11 : ∀ q ∈ core_ReceiptTau10, [true, true, false, false, true, false, true, false, false, false] ≠ q → wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, true, false, false, true, false, true, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_3_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_4_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_5_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_11)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_12 : ∀ q ∈ core_ReceiptTau10, [true, true, true, false, false, false, true, false, false, true] ≠ q → wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, true, true, false, false, false, true, false, false, true] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_3_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_4_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_5_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_12)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_13 : ∀ q ∈ core_ReceiptTau10, [true, true, true, false, false, false, true, true, false, false] ≠ q → wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, true, true, false, false, false, true, true, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_0_13)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_13)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_13)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_3_13)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, true, false, false], by decide, (WeakDual.Btwn_comm pwit_4_13)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_5_13)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_13)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_14 : ∀ q ∈ core_ReceiptTau10, [true, true, true, false, true, false, true, false, false, false] ≠ q → wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, true, true, false, true, false, true, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_14)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_14)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_14)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn_comm pwit_3_14)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_4_14)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_5_14)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_14)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_15 : ∀ q ∈ core_ReceiptTau10, [true, true, true, true, false, false, false, false, false, false] ≠ q → wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, true, true, true, false, false, false, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_15)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_15)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_15)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_3_15)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_4_15)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, true, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_5_15)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_15)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_16 : ∀ q ∈ core_ReceiptTau10, [true, true, true, true, false, false, false, false, false, true] ≠ q → wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, true, true, true, false, false, false, false, false, true] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_16)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_16)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_16)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_3_16)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_4_16)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, true, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_5_16)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_16)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data_17 : ∀ q ∈ core_ReceiptTau10, [true, true, true, true, false, false, true, false, false, false] ≠ q → wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn [true, true, true, true, false, false, true, false, false, false] q o := by
  intro q hq hpq hsum
  simp only [core_ReceiptTau10] at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_0_17)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_1_17)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn_comm pwit_2_17)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_3_17)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_4_17)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, false, true, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_5_17)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn_comm pwit_6_17)⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, false, true, true, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, false, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, false, false, true, true, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, false, true, false, true, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, false] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · have hw1 : wt_ReceiptTau10 [true, true, true, true, false, false, true, false, false, false] = 1 := by decide
    have hw2 : wt_ReceiptTau10 [true, true, true, true, false, false, false, false, false, true] = 1 := by decide
    rw [hw1, hw2] at hsum
    omega
  rcases List.mem_cons.mp hq with rfl | hq
  · exact absurd rfl hpq
  simp at hq

set_option maxHeartbeats 4000000 in
theorem pair_data : ∀ p ∈ core_ReceiptTau10, ∀ q ∈ core_ReceiptTau10, p ≠ q → wt_ReceiptTau10 p + wt_ReceiptTau10 q ≥ 3 → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn p q o := by
  intro p hp q hq hpq hsum
  simp only [core_ReceiptTau10] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_0 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_1 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_2 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_3 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_4 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_5 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_6 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_7 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_8 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_9 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_10 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_11 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_12 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_13 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_14 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_15 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_16 q hq hpq hsum
  rcases List.mem_cons.mp hp with rfl | hp
  · exact pair_data_17 q hq hpq hsum
  simp at hp

set_option maxHeartbeats 4000000 in
theorem tri_data_0 : ∀ q ∈ core1_ReceiptTau10, ∀ r ∈ core1_ReceiptTau10, [true, false, true, true, false, false, true, true, false, false] ≠ q → [true, false, true, true, false, false, true, true, false, false] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 [true, false, true, true, false, false, true, true, false, false] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau10] at hq
  simp only [core1_ReceiptTau10] at hr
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
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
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
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_1_2⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, twit_0_1_3⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_1_4⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_1_5⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_1_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_1_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, twit_0_1_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_1_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, twit_0_1_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_1_2)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_2_3⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_2_4⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_2_5⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_2_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_2_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_2_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_2_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_2_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_1_3)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_2_3)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_0_3_4⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_3_5⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_0_3_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_0_3_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, twit_0_3_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_3_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, true, false, false, false], by decide, twit_0_3_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_1_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_2_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_3_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_4_5⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_0_4_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_0_4_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_4_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_4_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_0_4_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_1_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_2_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_3_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_4_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_5_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_5_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_5_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_5_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_5_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_1_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_2_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_3_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_4_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_5_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_0_6_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_6_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_6_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_0_6_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_1_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_2_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_3_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_4_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_5_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_6_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_7_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_0_7_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_0_7_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_1_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_2_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_3_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_4_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_5_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_6_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_8_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, twit_0_8_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_1_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_2_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_3_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_4_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_5_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_6_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_0_9_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_1_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_2_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_3_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_4_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_5_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_6_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_7_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm23 twit_0_8_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_0_9_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem tri_data_1 : ∀ q ∈ core1_ReceiptTau10, ∀ r ∈ core1_ReceiptTau10, [true, false, true, true, true, false, false, false, false, false] ≠ q → [true, false, true, true, true, false, false, false, false, false] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, false] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau10] at hq
  simp only [core1_ReceiptTau10] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_1_2)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_1_3)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_1_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_1_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_1_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_1_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_1_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_1_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_1_10)⟩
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
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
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
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_2))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, true, false, true, false, false, true], by decide, twit_1_2_3⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, twit_1_2_4⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_2_5⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_2_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, twit_1_2_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, twit_1_2_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, twit_1_2_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_1_2_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_3))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_1_2_3)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, twit_1_3_4⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_3_5⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_3_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, twit_1_3_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, twit_1_3_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_1_3_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, twit_1_3_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_2_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_3_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_4_5⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_4_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, twit_1_4_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_4_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_4_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_4_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_2_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_3_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_4_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_5_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_5_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_5_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_5_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_5_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_2_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_3_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_4_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_5_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_6_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_6_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_6_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_6_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_2_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_3_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_4_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_5_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_6_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_7_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_7_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_1_7_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_2_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_3_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_4_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_5_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_6_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, twit_1_8_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, twit_1_8_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_2_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_1_3_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_4_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_5_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_6_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_1_9_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_1_2_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_3_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_4_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_5_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_6_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_7_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_1_8_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_1_9_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem tri_data_2 : ∀ q ∈ core1_ReceiptTau10, ∀ r ∈ core1_ReceiptTau10, [true, false, true, true, true, false, false, false, false, true] ≠ q → [true, false, true, true, true, false, false, false, false, true] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 [true, false, true, true, true, false, false, false, false, true] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau10] at hq
  simp only [core1_ReceiptTau10] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_1_2))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_2_3)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_2_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_2_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_2_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_2_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_2_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_2_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_2_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_2)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_1_2_3)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_2_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_2_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_2_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_2_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_2_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_2_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_1_2_10)⟩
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
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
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
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_3))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_3))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, twit_2_3_4⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_3_5⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_3_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, twit_2_3_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_2_3_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_2_3_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_2_3_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_3_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_4_5⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_4_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, twit_2_4_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_4_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_4_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_4_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_3_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_4_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_5_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_5_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_5_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_2_5_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_5_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_3_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_4_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_5_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_6_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_6_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_6_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_6_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_3_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_4_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_5_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_6_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_7_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_7_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_2_7_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_2_3_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_4_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_5_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_6_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, twit_2_8_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_2_8_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_2_3_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_4_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_2_5_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_6_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_2_9_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_2_3_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_4_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_5_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_6_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_2_7_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_2_8_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_2_9_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem tri_data_3 : ∀ q ∈ core1_ReceiptTau10, ∀ r ∈ core1_ReceiptTau10, [true, false, true, true, true, false, true, false, false, false] ≠ q → [true, false, true, true, true, false, true, false, false, false] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 [true, false, true, true, true, false, true, false, false, false] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau10] at hq
  simp only [core1_ReceiptTau10] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_1_3))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_2_3))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_3_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_3_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_3_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_3_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_3_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_3_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_3_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_3)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_2_3))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_3_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_3_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_3_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_3_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_3_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_1_3_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_3_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_3)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_3)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_3_4)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_3_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_3_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_3_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_2_3_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_2_3_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_2_3_10)⟩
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
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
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
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_3_4_5⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_3_4_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, twit_3_4_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_3_4_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_3_4_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_3_4_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_3_4_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_3_5_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_3_5_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_3_5_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_3_5_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_3_5_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_4_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_3_5_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_3_6_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_3_6_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_3_6_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_3_6_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_4_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_3_5_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_6_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_3_7_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, twit_3_7_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, twit_3_7_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_4_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_5_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_6_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_3_8_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, twit_3_8_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_4_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_5_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_6_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_3_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, twit_3_9_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_4_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_3_5_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_6_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_7_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_3_8_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_3_9_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem tri_data_4 : ∀ q ∈ core1_ReceiptTau10, ∀ r ∈ core1_ReceiptTau10, [true, true, false, false, true, false, true, false, false, false] ≠ q → [true, true, false, false, true, false, true, false, false, false] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 [true, true, false, false, true, false, true, false, false, false] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau10] at hq
  simp only [core1_ReceiptTau10] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_1_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_2_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_3_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_4_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_4_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_4_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_4_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_4_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_4_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_4)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_2_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_3_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_4_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_4_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_4_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_4_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_4_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_4_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_4)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_4)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_3_4))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_4_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_4_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_4_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_4_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_4_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_4_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_4)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_4)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_4)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_3_4_5)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_4_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_4_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_4_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_4_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_4_10)⟩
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
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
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
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_4_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_4_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_4_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_4_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, twit_4_5_6⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, twit_4_5_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, twit_4_5_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, twit_4_5_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, twit_4_5_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_4_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_4_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_4_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_4_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_5_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, twit_4_6_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, twit_4_6_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, twit_4_6_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, twit_4_6_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_4_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_4_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_4_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_4_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_5_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_6_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, twit_4_7_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, twit_4_7_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, twit_4_7_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_4_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_4_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_4_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_4_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_5_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_6_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, twit_4_8_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, twit_4_8_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_4_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_4_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_4_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_4_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_5_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_6_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, twit_4_9_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_4_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_4_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_4_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_4_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_5_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_6_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_7_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_8_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_4_9_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem tri_data_5 : ∀ q ∈ core1_ReceiptTau10, ∀ r ∈ core1_ReceiptTau10, [true, true, true, false, false, false, true, false, false, true] ≠ q → [true, true, true, false, false, false, true, false, false, true] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 [true, true, true, false, false, false, true, false, false, true] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau10] at hq
  simp only [core1_ReceiptTau10] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_1_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_2_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_3_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_4_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_5_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_5_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_5_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_5_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_5_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_5)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_2_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_3_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_4_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_5_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_5_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_5_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_5_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_5_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_5)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_5)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_3_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_4_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_5_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_5_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_5_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_2_5_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_5_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_5)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_5)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_5)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_4_5))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_3_5_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_3_5_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_5_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_5_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_3_5_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_4_5)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_4_5)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_4_5)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_4_5)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_5_6)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_5_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_5_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_5_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_5_10)⟩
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
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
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
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_5_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_5_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_5_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_5_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_5_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, true, false, true, false, false, true], by decide, twit_5_6_7⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_5_6_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_5_6_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, false, false, true, false, false, true], by decide, twit_5_6_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_5_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_5_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_5_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_5_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_5_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_5_6_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_5_7_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_5_7_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, true, false, true, false, false, true], by decide, twit_5_7_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_5_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_5_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_5_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_5_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_5_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_5_6_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_5_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_5_8_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_5_8_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_5_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_5_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_5_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_5_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_5_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_5_6_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_5_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_5_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_5_9_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_5_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_5_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_5_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_5_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_5_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_5_6_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_5_7_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_5_8_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_5_9_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem tri_data_6 : ∀ q ∈ core1_ReceiptTau10, ∀ r ∈ core1_ReceiptTau10, [true, true, true, false, false, false, true, true, false, false] ≠ q → [true, true, true, false, false, false, true, true, false, false] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 [true, true, true, false, false, false, true, true, false, false] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau10] at hq
  simp only [core1_ReceiptTau10] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_1_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_2_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_3_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_4_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_5_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_6_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_6_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_6_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_6_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_2_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_3_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_4_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_5_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_6_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_6_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_6_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_6_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_3_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_4_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_5_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_6_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_6_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_6_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_6_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_4_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_5_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_6_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_6_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_6_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_6_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_4_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_4_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_4_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_4_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_5_6))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_6_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_6_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_6_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_6_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_5_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_5_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_5_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_5_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_5_6)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_5_6_7)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_5_6_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_5_6_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_5_6_10)⟩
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
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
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
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_6_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_6_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_6_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_6_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_6_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_6_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_6_7_8⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_6_7_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, true, false, false, false], by decide, twit_6_7_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_6_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_6_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_6_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_6_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_6_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_6_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_6_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_6_8_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_6_8_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_6_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_6_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_6_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_6_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_6_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_6_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_6_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_6_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_6_9_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_6_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_6_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_6_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_6_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_6_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_6_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_6_7_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_6_8_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_6_9_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem tri_data_7 : ∀ q ∈ core1_ReceiptTau10, ∀ r ∈ core1_ReceiptTau10, [true, true, true, false, true, false, true, false, false, false] ≠ q → [true, true, true, false, true, false, true, false, false, false] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 [true, true, true, false, true, false, true, false, false, false] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau10] at hq
  simp only [core1_ReceiptTau10] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_1_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_2_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_3_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_4_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_5_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_6_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_7_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_2_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_3_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_4_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_5_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_6_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_7_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_3_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_4_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_5_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_6_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_7_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_4_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_5_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_6_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_7_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_4_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_4_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_4_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_4_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_5_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_6_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_7_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_5_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_5_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_5_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_5_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_5_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_5_6_7))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_5_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_5_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_5_7_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_6_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_6_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_6_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_6_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_6_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_6_7)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_6_7_8)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_6_7_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_6_7_10)⟩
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
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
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
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_6_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_7_8_9⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_7_8_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_6_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_7_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, twit_7_9_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_6_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_7_8_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 twit_7_9_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem tri_data_8 : ∀ q ∈ core1_ReceiptTau10, ∀ r ∈ core1_ReceiptTau10, [true, true, true, true, false, false, false, false, false, false] ≠ q → [true, true, true, true, false, false, false, false, false, false] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 [true, true, true, true, false, false, false, false, false, false] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau10] at hq
  simp only [core1_ReceiptTau10] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_1_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_2_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_3_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_4_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_5_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_6_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 twit_0_8_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_2_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_3_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_4_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_5_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_6_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_1_8_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_3_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_4_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_5_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_6_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_2_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_2_8_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_4_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_5_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_6_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_3_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_3_8_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_4_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_4_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_4_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_4_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_5_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_6_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_8_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_5_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_5_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_5_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_5_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_5_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_5_6_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_5_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_5_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_5_8_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_6_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_6_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_6_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_6_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_6_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_6_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_6_7_8))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_6_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_6_8_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_7_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_7_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_7_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_7_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_7_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_7_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_6_7_8)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_7_8_9)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_7_8_10)⟩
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
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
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
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_6_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_7_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, false, false, true, false, false, true], by decide, twit_8_9_10⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_6_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_7_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 twit_8_9_10)⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem tri_data_9 : ∀ q ∈ core1_ReceiptTau10, ∀ r ∈ core1_ReceiptTau10, [true, true, true, true, false, false, false, false, false, true] ≠ q → [true, true, true, true, false, false, false, false, false, true] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 [true, true, true, true, false, false, false, false, false, true] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau10] at hq
  simp only [core1_ReceiptTau10] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_1_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_2_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_3_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_4_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_5_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_6_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_0_9_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_2_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_3_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_4_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_5_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_6_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_1_9_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_3_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_4_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_5_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_6_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_2_9_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_4_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_5_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_6_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_3_9_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_4_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_4_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_4_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_4_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_5_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_6_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_4_9_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_5_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_5_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_5_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_5_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_5_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_5_6_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_5_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_5_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_5_9_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_6_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_6_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_6_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_6_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_6_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_6_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_6_7_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_6_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_6_9_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_7_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_7_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_7_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_7_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_7_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_7_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_6_7_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_7_8_9))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 twit_7_9_10)⟩
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_8_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_8_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_8_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_8_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_8_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_8_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_6_8_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_7_8_9)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 twit_8_9_10)⟩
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
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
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
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_6_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_7_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_8_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        simp at hr
    simp at hq

set_option maxHeartbeats 4000000 in
theorem tri_data_10 : ∀ q ∈ core1_ReceiptTau10, ∀ r ∈ core1_ReceiptTau10, [true, true, true, true, false, false, true, false, false, false] ≠ q → [true, true, true, true, false, false, true, false, false, false] ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 [true, true, true, true, false, false, true, false, false, false] q r o := by
  intro q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau10] at hq
  simp only [core1_ReceiptTau10] at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_1_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_2_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_3_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_4_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_5_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_6_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_0_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_1_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_2_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_3_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_4_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_5_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_6_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_1_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_2_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_2_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_3_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_4_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_5_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_6_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_2_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_3_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_3_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_3_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_4_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_5_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_6_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_3_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_4_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_4_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_4_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_4_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_5_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_6_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_4_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_5_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_5_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_5_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_5_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_5_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_5_6_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_5_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_5_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_5_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_6_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_6_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_6_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_6_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_6_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_6_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_6_7_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_6_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_6_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_7_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_7_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_7_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_7_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_7_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, true, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_7_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, true, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_6_7_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_7_8_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_7_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, false, true, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_8_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_8_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_8_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, true, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_8_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_8_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_8_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_6_8_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_7_8_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hqr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 twit_8_9_10))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpr
        simp at hr
    rcases List.mem_cons.mp hq with rfl | hq
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_0_9_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_1_9_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_2_9_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, false, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_3_9_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, false, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_4_9_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_5_9_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_6_9_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, false, false, false, false, false, false, false], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_7_9_10)))⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨[true, true, true, true, false, false, true, false, false, true], by decide, (WeakDual.Btwn3_comm12 (WeakDual.Btwn3_comm23 (WeakDual.Btwn3_comm12 twit_8_9_10)))⟩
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
        rcases List.mem_cons.mp hr with rfl | hr
        · exact absurd rfl hpq
        rcases List.mem_cons.mp hr with rfl | hr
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
theorem tri_data_full : ∀ p ∈ core1_ReceiptTau10, ∀ q ∈ core1_ReceiptTau10, ∀ r ∈ core1_ReceiptTau10, p ≠ q → p ≠ r → q ≠ r → ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 p q r o := by
  intro p hp q hq r hr hpq hpr hqr
  simp only [core1_ReceiptTau10] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact tri_data_0 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact tri_data_1 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact tri_data_2 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact tri_data_3 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact tri_data_4 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact tri_data_5 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact tri_data_6 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact tri_data_7 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact tri_data_8 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact tri_data_9 q hq r hr hpq hpr hqr
  rcases List.mem_cons.mp hp with rfl | hp
  · exact tri_data_10 q hq r hr hpq hpr hqr
  simp at hp

theorem wt1_mem : ∀ a ∈ core_ReceiptTau10, wt_ReceiptTau10 a = 1 → a ∈ core1_ReceiptTau10 := by
  intro a ha h1
  simp only [core_ReceiptTau10] at ha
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

theorem tri_data : ∀ p ∈ core_ReceiptTau10, ∀ q ∈ core_ReceiptTau10, ∀ r ∈ core_ReceiptTau10, p ≠ q → p ≠ r → q ≠ r →
    wt_ReceiptTau10 p + wt_ReceiptTau10 q ≤ 2 → wt_ReceiptTau10 p + wt_ReceiptTau10 r ≤ 2 → wt_ReceiptTau10 q + wt_ReceiptTau10 r ≤ 2 → wt_ReceiptTau10 p + wt_ReceiptTau10 q + wt_ReceiptTau10 r ≥ 3 →
    ∃ o ∈ off_ReceiptTau10, WeakDual.Btwn3 p q r o := by
  intro p hp q hq r hr hpq hpr hqr h12 h13 h23 hsum
  have hw := wt_ReceiptTau10_le2
  have w1 : wt_ReceiptTau10 p = 1 := by omega
  have w2 : wt_ReceiptTau10 q = 1 := by omega
  have w3 : wt_ReceiptTau10 r = 1 := by omega
  exact tri_data_full (wt1_mem p hp w1) (wt1_mem q hq w2) (wt1_mem r hr w3) hpq hpr hqr

theorem cert : WeakDual.WeakDualCert2 off_ReceiptTau10 core_ReceiptTau10 wt_ReceiptTau10 12 :=
  ⟨core_ReceiptTau10_on, core_ReceiptTau10_nodup, wt_ReceiptTau10_le2, pair_data, tri_data, by decide⟩

/-- THE n=10 WINDOW'S RECEIPT at the s=12 rung: every 12-term DNF errs somewhere on the A-set (the scaled-dual shape: mass 25 > 2*12, so tau(10) >= 13 at this certificate). -/
theorem receipt_tau10 : ∀ terms : List (List Lit), terms.length = 12 →
    ∃ a ∈ A_ReceiptTau10, dnfVal terms a ≠ satOfBits a :=
  fun terms hlen => by
    obtain ⟨a, ha, hne⟩ :=
      WeakDual.err_unconditional_of off_ReceiptTau10 core_ReceiptTau10 terms off_ReceiptTau10_off
        (fun hadm => WeakDual.weak_dual_err2_of_cert off_ReceiptTau10 core_ReceiptTau10 wt_ReceiptTau10 12 cert terms hlen hadm)
    refine ⟨a, ?_, hne⟩
    rcases List.mem_append.mp ha with h | h
    · exact off_ReceiptTau10_sub a h
    · exact core_ReceiptTau10_sub a h


end ReceiptTau10
