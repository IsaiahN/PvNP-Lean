import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Datum8s2Prep
import LeanReceipts.B5QFlat8s2
import LeanReceipts.B5QFlatOuter
import LeanReceipts.Block5q

/- B5QS2Datum8s2: THE 8s2 WINDOW'S DATUM, THE VACUITY ROUTE LANDED (the
recovered mint, the flat-product route - NO eraseDups anywhere). The
key insight banked: List.all over a list with duplicates = all over its
dedup, the duplicates are harmless - so the scan runs over the FULL
88,804-row flatMap product (the landed orPairs8s2 def), the per-head
decides live in the B5QFlat* tables, the membership bridge is the
landed coverage's structural index decomposition (B5QFlat8s2's
restRow_flat_mem), and the p-fire extraction is pFire_of_compat_flat.
The datum: ProdDodgeFree8s2 = every cert-correct census-product pair
errs at the entering point p8. The kernel is the arbiter. NO P VS NP
CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- **THE PRODUCT DATUM AT n = 8 s = 2, THE EVAL LEVEL (the vacuity
route's landing):** every cert-correct census-product pair errs at the
entering point. The proof: the sig bridge (the cert-correctness's row
form) + the per-head scan's p8-fire extraction over the flat product +
the slot lemmas (the rows ARE the evals). NO P VS NP CLAIM. -/
theorem ProdDodgeFree8s2_proof : ProdDodgeFree8s2 := by
  unfold ProdDodgeFree8s2 ProdDodgeFree
  intro g rest hgmem hrestmem _hsize hcorr
  obtain ⟨i, j, hi, hj, hrest⟩ := mem_restClass8s2 hrestmem
  subst hrest
  have hscan := scanFlat_of_mem g hgmem
  have hmem : sigRow8s2 (restOf8s2 (i, j)) ∈ orPairs8s2 := restRow_flat_mem i j hi hj
  have hcomp : compat15fast (censusRow8s2 g) (sigRow8s2 (restOf8s2 (i, j))) = true :=
    compat15_bridge hcorr
  have hfire := pFire_of_compat_flat hscan hmem hcomp
  unfold pFire15 at hfire
  rw [censusRow_getD_p8, sigRow_getD_p8] at hfire
  rw [p8_off]
  rw [B5F.evalRich_pairCirc, hfire]
  exact fun hcon => Bool.noConfusion hcon

end B5Q
