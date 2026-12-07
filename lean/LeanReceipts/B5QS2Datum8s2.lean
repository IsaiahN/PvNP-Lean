import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Datum8s2Prep
import LeanReceipts.B5QS2Datum8s2BaseC
import LeanReceipts.Block5q

/- B5QS2Datum8s2: THE 8s2 WINDOW'S DATUM, THE VACUITY ROUTE LANDED (the
recovered mint: the decide apparatus lives in B5QS2Datum8s2Prep - the
298 per-head decides over the banked deduped rest rows as the local
literal restRows8s2DL - and the bank's kernel check
restRows8s2D_eq lives in B5QS2Datum8s2BaseC's chunked LADDER; this
module carries the two bridge theorems and the final composition).
The datum: ProdDodgeFree8s2 = every cert-correct census-product pair
errs at the entering point p8. The kernel is the arbiter. NO P VS NP
CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The two banks are the same rows (literal-vs-literal, one cheap
decide: the BaseC-composed bank vs the Prep's local literal). -/
theorem restRows8s2D_eq_bridge : restRows8s2D = restRows8s2DL := by decide

/-- The rest row's membership in the banked deduped domain: the member's
row IS the orPairs element at its indices (the certified row-algebra
lemma) and the banked list is orPairs8s2's dedup (the bank's kernel
check). -/
theorem restRow_mem {i j : Nat} (hi : i < censusClass8.length)
    (hj : j < censusClass8.length) :
    sigRow8s2 (restOf8s2 (i, j)) ∈ restRows8s2D := by
  rw [sigRow8s2_restOf]
  -- the banked route: the rest row's membership reads the bank through
  -- the bank's kernel check (the chunked BaseC's tie-ins composed).
  rw [← restRows8s2D_eq]
  apply List.mem_eraseDups.mpr
  rw [orPairs8s2]
  exact List.mem_flatMap_of_mem (List.mem_range.mpr hi)
    (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-- **THE PRODUCT DATUM AT n = 8 s = 2, THE EVAL LEVEL (the vacuity
route's landing):** every cert-correct census-product pair errs at the
entering point. The proof: the sig bridge (the cert-correctness's row
form) + the per-head scan's p8-fire extraction + the slot lemmas (the
rows ARE the evals). NO P VS NP CLAIM. -/
theorem ProdDodgeFree8s2_proof : ProdDodgeFree8s2 := by
  unfold ProdDodgeFree8s2 ProdDodgeFree
  intro g rest hgmem hrestmem _hsize hcorr
  obtain ⟨i, hi, hj, hrest⟩ := mem_restClass8s2 hrestmem
  subst hrest
  have hscan := scanInner_of_mem g hgmem
  have hmem : sigRow8s2 (restOf8s2 (i, j)) ∈ restRows8s2D := restRow_mem hi hj
  rw [restRows8s2D_eq_bridge] at hmem
  have hcomp : compat15fast (censusRow8s2 g) (sigRow8s2 (restOf8s2 (i, j))) = true :=
    compat15_bridge hcorr
  have hfire := pFire_of_compat hscan hmem hcomp
  unfold pFire15 at hfire
  rw [censusRow_getD_p8, sigRow_getD_p8] at hfire
  rw [p8_off]
  rw [B5F.evalRich_pairCirc, hfire]
  exact fun hcon => Bool.noConfusion hcon

end B5Q
