import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed

/- B5QProbe82Tauto: the DECISIVE PROBE on the landed 8s2 chunked scan's
predicate (B5QS2Scan8s2Fixed's compatS8/pFireS8/scanPred8s2). The flag:
pFireS8 reads SLOT 8 while compatS8 checks slots 0..14 (the 15 cert
points), so if slot 8 is among the checked slots with label true, the
p-fire conjunct is forced and the predicate is a tautology - the landed
scan's TRUE verdict vacuous. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! #### the slot arithmetic (the #eval report) -/

-- the certificate's shape: 15 cert points, 15 labels
#eval cert8s2.length        -- 15
#eval certLab8s2.length     -- 15
#eval atB certLab8s2 8      -- the slot-8 label
#eval atB certLab8s2 15     -- out of range: false (slot 15 is NOT a cert slot)

-- the landed pFireS8's slot: (drop 8).getD 0 = slot 8 = the NINTH cert slot
#eval cert8s2.idxOf pt8_8   -- the cert point whose label lands at slot 8

-- the pairwise-distinctness probe: the 15 cert points as rows
#eval cert8s2.eraseDups.length  -- 15 => pairwise distinct at EVERY slot
-- per-slot projection distinctness (the 8-bit cert rows, slots 0..7)
#eval (List.range 8).map (fun k => ((cert8s2.map (fun r => r.getD k false)).eraseDups).length)

-- the landed groups' shapes
#eval headGroups8s2.length
#eval restGroups8s2.length
-- the head rows' slot-8 values (the slot the landed pFire reads)
#eval (headGroups8s2.all (fun r => r.getD 8 false))
#eval (headGroups8s2.filter (fun r => r.getD 8 false)).length

-- the tautology spot-checks on concrete pairs
#eval scanPred8s2 (List.replicate 16 true) (List.replicate 16 false)
#eval scanPred8s2 (List.replicate 16 false) (List.replicate 16 false)
#eval scanPred8s2 (List.replicate 16 true) (List.replicate 16 true)

-- the corrected reading (slot 15 = the p8 bit's actual slot) native check:
-- count the cert-compatible, jointly-slot-15-silent pairs
#eval (headGroups8s2.flatMap (fun hs =>
  (restGroups8s2.filter (fun rs =>
    (cert8s2.all (fun a =>
      let k := cert8s2.idxOf a
      ((hs.getD k false || rs.getD k false) == atB certLab8s2 k))) &&
    hs.length == rs.length &&
    !((hs.drop 15).getD 0 false || (rs.drop 15).getD 0 false))))).length

/-! #### the tautology theorem (the kernel's verdict) -/

/-- The drop-8/getD-8 bridge: the landed pFire's first slot is slot 8. -/
theorem getD_drop8 (l : List Bool) : (l.drop 8).getD 0 false = l.getD 8 false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  simp

/-- THE TAUTOLOGY: the landed 8s2 scan's predicate is TRUE for every pair
of rows whatsoever - slot 8 is checked by compatS8 (the cert points are
pairwise distinct, so idxOf covers slot 8) against the label
certLab8s2[8] = true, and pFireS8 reads exactly that same slot 8. So the
p-fire disjunct is satisfied whenever the compatibility holds, and the
compatibility fails otherwise: the predicate never rejects a pair. -/
theorem scanPred8s2_tauto (hs rs : List Bool) : scanPred8s2 hs rs = true := by
  unfold scanPred8s2 pFireS8
  cases hb1 : (hs.drop 8).getD 0 false with
  | true => simp
  | false =>
    cases hb2 : (rs.drop 8).getD 0 false with
    | true => simp
    | false =>
      have h1 : hs.getD 8 false = false := by rw [← getD_drop8]; exact hb1
      have h2 : rs.getD 8 false = false := by rw [← getD_drop8]; exact hb2
      have hidx : cert8s2.idxOf pt8_8 = 8 := by decide
      have hmem : pt8_8 ∈ cert8s2 := by decide
      have hlab : atB certLab8s2 8 = true := by decide
      have hF : ((hs.getD (cert8s2.idxOf pt8_8) false || rs.getD (cert8s2.idxOf pt8_8) false) ==
          atB certLab8s2 (cert8s2.idxOf pt8_8)) = false := by
        simp [hidx, h1, h2, hlab]
      have hall : (cert8s2.all (fun a =>
          let k := cert8s2.idxOf a
          ((hs.getD k false || rs.getD k false) == atB certLab8s2 k))) = false := by
        cases hc : (cert8s2.all (fun a =>
            let k := cert8s2.idxOf a
            ((hs.getD k false || rs.getD k false) == atB certLab8s2 k))) with
        | true =>
          rw [List.all_eq_true] at hc
          have hcon := hc pt8_8 hmem
          rw [hF] at hcon
          exact absurd hcon (by decide)
        | false => rfl
      unfold compatS8
      simp [hall]

/-- The landed scan's TRUE verdict is VACUOUS: the scan's value follows
from the tautology alone, with no data. -/
theorem grpScan8s2_fixed_vacuous : grpScan8s2_fixed = true := by
  unfold grpScan8s2_fixed
  apply List.all_eq_true.mpr
  intro hs _
  apply List.all_eq_true.mpr
  intro rs _
  exact scanPred8s2_tauto hs rs

/-- The distinctness bank: the 15 cert points are pairwise distinct as
rows (so compatS8's idxOf covers every slot 0..14 exactly once). -/
theorem cert8s2_rows_distinct : cert8s2.eraseDups.length = 15 := by
  decide

/-- Slot 8 is among the checked slots. -/
theorem cert8s2_idxOf_pt8_8 : cert8s2.idxOf pt8_8 = 8 := by
  decide

#check @scanPred8s2_tauto
#check @grpScan8s2_fixed_vacuous
#print axioms scanPred8s2_tauto
#print axioms grpScan8s2_fixed_vacuous
#print axioms cert8s2_rows_distinct

end B5Q
