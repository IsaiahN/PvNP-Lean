import LeanReceipts.Statement

set_option maxHeartbeats 10000000 in
/-- COLLAPSE at n=7: the 3-term DNF computes SAT_7 on every 7-bit input.
Kernel-certified by reduction over all 128 inputs. -/
theorem receipt7 : Receipt7 := by rfl

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
/-- WITNESS at n=8: every 1-term DNF errs on some point of A8. Geometric proof:
any subcube covering both ON points must leave bit 1 free, and then contains the OFF point.
Kernel-certified by reduction over all 3^8 = 6561 patterns. -/
theorem receipt8 : Receipt8 := by rfl

set_option maxHeartbeats 10000000 in
/-- The s=2 wall: the covering pair is correct on A8 (certified positively). -/
theorem receipt_s2wall : ReceiptS2Wall := by rfl

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 200000 in
/-- COLLAPSE at n=10: the 13-term DNF computes SAT_10 on every 10-bit input. -/
theorem receipt10 : Receipt10 := by rfl

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 3000000 in
/-- WITNESS at n=10: the balanced check (depth = fuel = 16, not the 65,536-count). -/
theorem receipt10w : Receipt10w := by rfl

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 100000 in
/-- THE GENERAL RECEIPT: for every k, every 1-term DNF pattern of length k+4 errs on one of
the three canonical points. PROVEN by case analysis - five miss-cases (each arm's first matching
literal contradicts one point's bit) plus the covering case (any/any: if the rest misses a's
tail - two falses + the replicate - p errs on a; otherwise p's tail matches FALSE's bits and p
errs on the OFF point). The parser arms fire on the concrete heads; the fuel stays a +1-chain.
Axioms: propext + Quot.sound. NO ENUMERATION. -/
theorem receipt_general : ReceiptGeneral := by
  intro k p hp
  cases p with
  | nil => simp only [List.length_nil] at hp; omega
  | cons l0 tl =>
    cases l0 with
    | zero =>
      refine ⟨true :: false :: false :: false :: List.replicate k false, by simp [A3set], ?_⟩
      simp [termSat, litSat, satOfBits, parseLen, parseLenF, satF, evalF]
    | one =>
      refine ⟨false :: true :: false :: false :: List.replicate k false, by simp [A3set], ?_⟩
      simp [termSat, litSat, satOfBits, parseLen, parseLenF, satF, evalF]
    | any =>
      cases tl with
      | nil => simp only [List.length_cons, List.length_nil] at hp; omega
      | cons l1 rest =>
        cases l1 with
        | zero =>
          refine ⟨false :: true :: false :: false :: List.replicate k false, by simp [A3set], ?_⟩
          simp [termSat, litSat, satOfBits, parseLen, parseLenF, satF, evalF]
        | one =>
          refine ⟨true :: false :: false :: false :: List.replicate k false, by simp [A3set], ?_⟩
          simp [termSat, litSat, satOfBits, parseLen, parseLenF, satF, evalF]
        | any =>
          cases h : termSat rest (false :: false :: List.replicate k false) with
          | false =>
            refine ⟨false :: true :: false :: false :: List.replicate k false, by simp [A3set], ?_⟩
            simp [termSat, litSat, h, satOfBits, parseLen, parseLenF, satF, evalF]
          | true =>
            refine ⟨false :: false :: false :: false :: List.replicate k false, by simp [A3set], ?_⟩
            simp [termSat, litSat, h, satOfBits, parseLen, parseLenF, satF, evalF]
