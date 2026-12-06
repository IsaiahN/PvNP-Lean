import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit
import LeanReceipts.B5QS2Datum8s2BaseC0

/- B5QS2Datum8s2BaseC: the 8s2 window's corrected 15-point scan - the defs,
the banked deduped rest rows, and the bank's kernel check, landed by the
CHUNKED route (the recovery of the killed B5QS2Datum8s2Base.lean: the
one fused decide over the 88804-row construction + its dedup + the
1720-row bank comparison ballooned past the machine's memory floor; the
chunked route banks the two halves separately in
B5QS2Datum8s2BaseC0.lean - the construction-vs-literal tie-in and the
dedup-vs-bank tie-in - and the bank's kernel check here composes them
by rewriting, NO decide at this level). The pair compatibility at the
row level: the pair (head row, OR-row) matches the certificate's labels
at ALL FIFTEEN cert points (defeats3's row-level mirror). The p8-fire:
the sixteenth slot (the entering point). The banked deduped rest rows
(the OR-closure's 1720 distinct rows, kernel-checked via the tie-ins)
make the per-head scans LIGHT (1720 rows per decide, not 88804). NO P
VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The 15-point pair compatibility at the 8s2 window (the fast form - the
cert points' slots hardcoded, no idxOf searches per pair). -/
def compat15fast (hs rs : List Bool) : Bool :=
  ((hs.getD 0 false || rs.getD 0 false) == atB certLab8s2 0) &&
  ((hs.getD 1 false || rs.getD 1 false) == atB certLab8s2 1) &&
  ((hs.getD 2 false || rs.getD 2 false) == atB certLab8s2 2) &&
  ((hs.getD 3 false || rs.getD 3 false) == atB certLab8s2 3) &&
  ((hs.getD 4 false || rs.getD 4 false) == atB certLab8s2 4) &&
  ((hs.getD 5 false || rs.getD 5 false) == atB certLab8s2 5) &&
  ((hs.getD 6 false || rs.getD 6 false) == atB certLab8s2 6) &&
  ((hs.getD 7 false || rs.getD 7 false) == atB certLab8s2 7) &&
  ((hs.getD 8 false || rs.getD 8 false) == atB certLab8s2 8) &&
  ((hs.getD 9 false || rs.getD 9 false) == atB certLab8s2 9) &&
  ((hs.getD 10 false || rs.getD 10 false) == atB certLab8s2 10) &&
  ((hs.getD 11 false || rs.getD 11 false) == atB certLab8s2 11) &&
  ((hs.getD 12 false || rs.getD 12 false) == atB certLab8s2 12) &&
  ((hs.getD 13 false || rs.getD 13 false) == atB certLab8s2 13) &&
  ((hs.getD 14 false || rs.getD 14 false) == atB certLab8s2 14)

/-- The p8-fire at the 8s2 window: the sixteenth slot (the entering
point's OR-slot). -/
def pFire15 (hs rs : List Bool) : Bool :=
  hs.getD 15 false || rs.getD 15 false

/-- The scan's predicate per group pair. -/
def scanPred8s2p (hs : List Bool) : List Bool -> Bool :=
  fun rs => !(compat15fast hs rs) || pFire15 hs rs

/-- THE BANK'S KERNEL CHECK (the chunked route's composition: the
definition = the banked literal (BaseC0's tie-in 1), the literal's
dedup = the banked 1720-row rest bank (BaseC0's tie-in 2) - rewritten
together, NO decide in this theorem's own proof). -/
theorem restRows8s2D_eq : orPairs8s2.eraseDups = restRows8s2D := by
  rw [orPairs8s2_eq_lit]
  exact orPairs8s2Lit_eraseDups_eq_restRows8s2D

/-- The all-fold lifts over the value-dedup: an all over the deduped list
is an all over the original (the membership's eraseDups lift). -/
theorem all_eraseDups {alpha : Type} [BEq alpha] [LawfulBEq alpha]
    (f : alpha -> Bool) (l : List alpha)
    (h : l.eraseDups.all f = true) : l.all f = true := by
  apply List.all_eq_true.mpr
  intro x hx
  exact List.all_eq_true.mp h x (List.mem_eraseDups.mpr hx)

end B5Q
