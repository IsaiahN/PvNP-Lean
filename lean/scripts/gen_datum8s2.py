import io

header = '''import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Datum8s2Base
import LeanReceipts.Block5q

/- B5QS2Datum8s2: THE 8s2 WINDOW'S DATUM, THE VACUITY ROUTE LANDED. The
datum: ProdDodgeFree8s2 = every cert-correct census-product pair errs at
the entering point p8. THE ROUTE: the corrected 15-point row-level scan
(the pair-compatibility = defeats3's row mirror at all FIFTEEN cert
points; the p8-fire = the sixteenth slot), decided per head over the
banked deduped rest rows (the kernel-checked 1720-row OR-closure), then
the semantic bridges (the rows ARE the evals: the row-algebra's
componentwise-OR + the slot-extraction lemmas). The scan's truth makes
the datum hold - vacuously where no pair is 15-compatible (the banked
F8s2idx = [] reading: the empty cert-correct class), non-vacuously
where a cert-correct pair fires at p8. The kernel is the arbiter. NO P
VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- cert8s2's point count (the 15-point entering certificate). -/
theorem cert8s2_len15 : cert8s2.length = 15 := by decide

/-- The getD-at-bounds helper (the slot extraction's base). -/
theorem getD_eq_getElemprime {alpha : Type} {l : List alpha} {i : Nat} {d : alpha}
    (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp

/-- The census row's length (the 15 cert points + the entering point). -/
theorem censusRow_len (g : MidRich) : (censusRow8s2 g).length = 16 := by
  unfold censusRow8s2
  simp [cert8s2_len15]

/-- The sig row's length. -/
theorem sigRow_len (r : Ac0Rich) : (sigRow8s2 r).length = 16 := by
  unfold sigRow8s2
  simp [cert8s2_len15]

/-- The census row's cert-point slot (the map's slot k). -/
theorem censusRow_getD (g : MidRich) (k : Nat) (hk : k < 15) :
    (censusRow8s2 g).getD k false = midEvalR g (cert8s2.getD k []) := by
  unfold censusRow8s2
  rw [getD_eq_getElemprime (by rw [censusRow_len]; omega)]
  simp [List.getElem_append, List.getElem_map, hk, cert8s2_len15, getD_eq_getElemprime]

/-- The census row's entering-point slot (the appended one). -/
theorem censusRow_getD_p8 (g : MidRich) :
    (censusRow8s2 g).getD 15 false = midEvalR g p8 := by
  unfold censusRow8s2
  rw [getD_eq_getElemprime (by rw [censusRow_len]; omega)]
  simp [List.getElem_append, cert8s2_len15]

/-- The sig row's cert-point slot. -/
theorem sigRow_getD (r : Ac0Rich) (k : Nat) (hk : k < 15) :
    (sigRow8s2 r).getD k false = evalRich r (cert8s2.getD k []) := by
  unfold sigRow8s2
  rw [getD_eq_getElemprime (by rw [sigRow_len]; omega)]
  simp [List.getElem_append, List.getElem_map, hk, cert8s2_len15, getD_eq_getElemprime]

/-- The sig row's entering-point slot. -/
theorem sigRow_getD_p8 (r : Ac0Rich) :
    (sigRow8s2 r).getD 15 false = evalRich r p8 := by
  unfold sigRow8s2
  rw [getD_eq_getElemprime (by rw [sigRow_len]; omega)]
  simp [List.getElem_append, cert8s2_len15]

/-- **THE SIG BRIDGE (the cert-correctness's row-level form):** a
cert-correct census-product pair's rows are 15-point compatible - the
slot-wise reading of defeats3 via the rows-are-the-evals lemmas. -/
theorem compat15_bridge {g : MidRich} {rest : Ac0Rich}
    (hcorr : B5F.defeats3 cert8s2 (pairCirc g rest)) :
    compat15fast (censusRow8s2 g) (sigRow8s2 rest) = true := by
  unfold compat15fast
  have hslot : forall k : Nat, k < 15 ->
      (((censusRow8s2 g).getD k false || (sigRow8s2 rest).getD k false) == atB certLab8s2 k) = true := by
    intro k hk
    rw [censusRow_getD g k hk, sigRow_getD rest k hk, certLab8s2_at k hk]
    have hpt : cert8s2.getD k [] \u2208 cert8s2 := getD_mem cert8s2 [] k hk
    have hc := hcorr (cert8s2.getD k []) hpt
    rw [B5F.evalRich_pairCirc] at hc
    exact beq_iff_eq.mpr hc
  rw [hslot 0 (by decide), hslot 1 (by decide), hslot 2 (by decide), hslot 3 (by decide),
      hslot 4 (by decide), hslot 5 (by decide), hslot 6 (by decide), hslot 7 (by decide),
      hslot 8 (by decide), hslot 9 (by decide), hslot 10 (by decide), hslot 11 (by decide),
      hslot 12 (by decide), hslot 13 (by decide), hslot 14 (by decide)]
  simp

/-- The rest class's member's index decomposition (the flatMap+map
construction's completeness). -/
theorem mem_restClass8s2 {rest : Ac0Rich} (h : rest \u2208 restClass8s2) :
    \u2203 i j, i < censusClass8.length \u2227 j < censusClass8.length \u2227 restOf8s2 (i, j) = rest := by
  rw [restClass8s2] at h
  rw [List.mem_flatMap] at h
  obtain \u27e8i, hi, hrx\u27e9 := h
  rw [List.mem_map] at hrx
  obtain \u27e8j, hj, hrk\u27e9 := hrx
  exact \u27e8i, List.mem_range.mp hi, j, List.mem_range.mp hj, hrk\u27e9

/-- The rest row's membership in the banked deduped domain: the member's
row IS the orPairs element at its indices (the certified row-algebra
lemma) and the banked list is orPairs8s2's dedup (the bank's kernel
check). -/
theorem restRow_mem {i j : Nat} (hi : i < censusClass8.length)
    (hj : j < censusClass8.length) :
    sigRow8s2 (restOf8s2 (i, j)) \u2208 restRows8s2D := by
  rw [sigRow8s2_restOf]
  apply List.mem_eraseDups.mpr
  rw [orPairs8s2]
  exact List.mem_flatMap_of_mem (List.mem_range.mpr hi)
    (List.mem_map.mpr \u27e8j, List.mem_range.mpr hj, rfl\u27e9)

/-- The scan's per-pair extraction: a compatible pair's predicate is the
p8-fire. -/
theorem pFire_of_compat {hs rs : List Bool}
    (h1 : restRows8s2D.all (scanPred8s2p hs) = true)
    (hr : rs \u2208 restRows8s2D)
    (hcomp : compat15fast hs rs = true) :
    pFire15 hs rs = true := by
  have h2 := List.all_eq_true.mp h1 rs hr
  unfold scanPred8s2p at h2
  rw [hcomp] at h2
  simpa using h2

'''

perks = []
for k in range(298):
    perks.append('/-- The per-index-head scan (the %d-th census gate\'s row against the banked rest rows). -/' % k)
    perks.append('theorem scanInner8s2p_per_%d : (restRows8s2D.all (scanPred8s2p (censusRow8s2 (atG censusClass8 %d)))) = true := by' % (k, k))
    perks.append('  decide')
body = '\n\n'.join(perks) + '\n\n'

tail = '''/-- The scan's per-head form at a census member: the member's index gives
the per-index-head theorem (the 298-way dispatch). -/
theorem scanInner_of_mem (g : MidRich) (hg : g \u2208 censusClass8) :
    restRows8s2D.all (scanPred8s2p (censusRow8s2 g)) = true := by
  obtain \u27e8i, hi, hgi\u27e9 := mem_atG hg
  rw [\u2190 hgi]
  have h298 : i < 298 := by rw [census8_len] at hi; exact hi
  interval_cases i
'''
bullets = []
for k in range(298):
    bullets.append('  \u00b7 exact scanInner8s2p_per_%d' % k)
tail += '\n'.join(bullets) + '\n\n'

tail += '''/-- **THE PRODUCT DATUM AT n = 8 s = 2, THE EVAL LEVEL (the vacuity
route's landing):** every cert-correct census-product pair errs at the
entering point. The proof: the sig bridge (the cert-correctness's row
form) + the per-head scan's p8-fire extraction + the slot lemmas (the
rows ARE the evals). NO P VS NP CLAIM. -/
theorem ProdDodgeFree8s2_proof : ProdDodgeFree8s2 := by
  unfold ProdDodgeFree8s2 ProdDodgeFree
  intro g rest hgmem hrestmem _hsize hcorr
  obtain \u27e8i, hi, hj, hrest\u27e9 := mem_restClass8s2 hrestmem
  subst hrest
  have hscan := scanInner_of_mem g hgmem
  have hmem : sigRow8s2 (restOf8s2 (i, j)) \u2208 restRows8s2D := restRow_mem hi hj
  have hcomp : compat15fast (censusRow8s2 g) (sigRow8s2 (restOf8s2 (i, j))) = true :=
    compat15_bridge hcorr
  have hfire := pFire_of_compat hscan hmem hcomp
  unfold pFire15 at hfire
  rw [censusRow_getD_p8, sigRow_getD_p8] at hfire
  rw [p8_off]
  rw [B5F.evalRich_pairCirc, hfire]
  exact fun hcon => Bool.noConfusion hcon

end B5Q
'''

with io.open(r'C:\Users\Admin\Desktop\decode\LeanReceipts\LeanReceipts\B5QS2Datum8s2.lean', 'w', encoding='utf-8', newline='\n') as f:
    f.write(header + body + tail)
print('datum module written')
