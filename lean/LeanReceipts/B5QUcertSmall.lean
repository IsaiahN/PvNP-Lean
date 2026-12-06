import LeanReceipts.B5QUcertSplit
import LeanReceipts.B5QS2Scan6s3Full
import LeanReceipts.B5QUcertLarge

/- B5QUcertSmall: the U_CERT SPLIT's SMALL BRANCH, certified (the UCert_small
target). At a boundary-holding window (CensusBoundaryRef = the landed
B5QCensusBoundary.CensusBoundary term, definitional), the err-dichotomy
resolves via the all-err form: every census-product pair satisfying the
certificate errs at the entering point.

THE SHAPE ADAPTATION (named, diagnostics-first): B5QUcertPrep's AllErrAtP
concludes `Eq (evalRich (pairCirc g rest) p) (satOfBits p)` - the SILENT
reading. The certified supplies (B5QS2PortE.prodDodgeFree6s2_eval,
B5QS2Scan6s3Full.prodDodgeFree6s3_eval) and the corpus's ProdDodgeFree /
MisclassAtPF reading of "errs at the entering point" is the OPPOSITE sign:
`evalRich (pairCirc g rest) p ≠ satOfBits p` (the entering point's label is
satOfBits p = false - the banked p6_off; an erring circuit misclassifies it).
The banked Eq-sign form is NOT derivable from the boundary (it states the
dichotomy's other side) and is discharged VACUOUSLY at rung-mismatched
windows (B5QUcertLarge.allErrAtP_of_rung_mismatch's shape-law pattern,
reused below at the 6s3 window). So the small branch is stated at the
refined err-sign (AllErrAtPErr), rung-parameterized (the banked form
hardcodes rung 2; the 6s3 window's genuine datum sits at rung 3).

THE CORE BRIDGE (the shape law): B5F.defPairF3 cert s g rest carries
`richSize rest = s` (Block5f's def, read first), so ProdDodgeFree's per-pair
form packages into AllErrAtPErr's defPairF3-hypothesis form exactly - no
richSize pass-through needed.

THE HONEST LOAD: NONE - the small branch lives entirely at the census-
product level: AllErrAtPErr quantifies over `g ∈ heads, rest ∈ restClass`,
exactly ProdDodgeFree's domain, and the instantiated windows (6s2, 6s3) are
exactly where the certified scans close (prodDodgeFree6s2_eval /
prodDodgeFree6s3_eval are census-product-level datums). The window-lift
transfer (the census-product → fragment quantifier move) is consumed
NOWHERE in this file. The hyps of the banked UCertSmall shape (the cert
widths, the entering point's length and falsity) are carried for the shape
match; the boundary datum is self-sufficient at this level.

THE BANKED EQ-SIGN'S RESIDUE, NAMED NOT CLAIMED: at the genuine 6s2 window
the boundary datum forces every (F)-pair to ERR (≠), so the banked Eq-sign
AllErrAtP is refutable there PENDING a banked cert-correct census-product
pair at rung 2 (the W3 falsifier's witness condition, B5QFalsifierW3 -
banked as hypothesis-form, unwired). No refutation is claimed here; the
vacuous banked-form instance at the 6s3 window is banked instead.

NO P VS NP CLAIM. The kernel is the arbiter. -/

namespace B5Q

open B5F B5J B5L Step

/-- THE REFINED ALL-ERR FORM (the named adaptation of B5QUcertPrep's
AllErrAtP: the err-sign, rung-parameterized). Every census-product pair
satisfying the certificate errs at the entering point - `evalRich
(pairCirc g rest) p ≠ satOfBits p`, the corpus's ProdDodgeFree /
MisclassAtPF err-reading. -/
def AllErrAtPErr (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool) : Prop :=
  forall (g : MidRich) (rest : Ac0Rich),
    List.Mem g heads -> List.Mem rest restClass ->
    B5F.defPairF3 cert s g rest ->
    Ne (evalRich (B5F.pairCirc g rest) p) (satOfBits p)

/-- THE CORE BRIDGE (PROVEN): the boundary datum IS the refined all-err
form at the boundary's own rung - `defPairF3 cert s g rest` carries
`richSize rest = s` (Block5f's shape law), so the packaging is exact. -/
theorem allErrAtPErr_of_censusBoundaryRef
    (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool)
    (h : CensusBoundaryRef cert n s heads restClass p) :
    AllErrAtPErr cert n s heads restClass p := by
  intro g rest hg hrest hF
  obtain ⟨hsize, hcorr⟩ := hF
  exact h g rest hg hrest hsize hcorr

/-- **THE SMALL BRANCH (PROVEN - UCertSmall's refined err-form, the
parameterized method):** at a boundary-holding window, the err-dichotomy
resolves via the refined all-err form. The hyps are carried for the banked
UCertSmall shape match (see the header: they are unused here - the boundary
is self-sufficient at the census-product level). -/
theorem ucertSmallErr :
    forall (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
      (restClass : List Ac0Rich) (p : List Bool),
      (forall a, List.Mem a cert -> Eq a.length n) ->
      Eq p.length n ->
      Eq (satOfBits p) false ->
      CensusBoundaryRef cert n s heads restClass p ->
      AllErrAtPErr cert n s heads restClass p := by
  intro cert n s heads restClass p _hunif _hlen _hoff hbound
  exact allErrAtPErr_of_censusBoundaryRef cert n s heads restClass p hbound

/-! ### The window instances (the certified supply's reach) -/

/-- THE BOUNDARY REFERENCE AT (6,2): the landed boundary term
instantiated at the 6s2 window. CensusBoundaryRef (B5QUcertSplit) and
B5QCensusBoundary.CensusBoundary are DEFINITIONALLY IDENTICAL (both unfold
to `ProdDodgeFree cert s p heads restClass`); the term-level equality is
banked separately in B5QUcertSmallBridge (the two files cannot share an
import closure - see the hazard note in B5QUcertSmallBridge). Here the
definitional form carries the instance: the port's kernel-checked product
datum (`prodDodgeFree6s2_eval`). -/
theorem censusBoundary6s2 :
    CensusBoundaryRef cert6s2 6 2 censusClass6 restClass6s2 p6 :=
  prodDodgeFree6s2_eval

/-- THE BOUNDARY REFERENCE AT (6,3): the 6s3 window's instance - the scan
truth's kernel-checked product datum (`prodDodgeFree6s3_eval`). -/
theorem censusBoundary6s3 :
    CensusBoundaryRef cert6s2 6 3 censusClass6 restClass6s3 p6 :=
  prodDodgeFree6s3_eval

/-- **THE SMALL BRANCH AT (6,2) (PROVEN, genuine):** every cert-correct
census-product pair at the 6s2 window errs at p6 - the parameterized
method instantiated at the port's kernel-checked datum. -/
theorem ucertSmall_win6s2 :
    AllErrAtPErr cert6s2 6 2 censusClass6 restClass6s2 p6 :=
  ucertSmallErr cert6s2 6 2 censusClass6 restClass6s2 p6
    cert6s2_len p6_len p6_off censusBoundary6s2

/-- **THE SMALL BRANCH AT (6,3) (PROVEN, genuine):** every cert-correct
census-product pair at the 6s3 window errs at p6 - the parameterized
method instantiated at the 6s3 scan's kernel-checked datum. -/
theorem ucertSmall_win6s3 :
    AllErrAtPErr cert6s2 6 3 censusClass6 restClass6s3 p6 :=
  ucertSmallErr cert6s2 6 3 censusClass6 restClass6s3 p6
    cert6s2_len p6_len p6_off censusBoundary6s3

/-- **THE BOUNDED SMALL BRANCH (PROVEN - the UCertBounded mirror at the
small windows):** both 6-windows' refined all-err forms, banked together. -/
theorem ucertSmallBounded6 :
    And (AllErrAtPErr cert6s2 6 2 censusClass6 restClass6s2 p6)
        (AllErrAtPErr cert6s2 6 3 censusClass6 restClass6s3 p6) :=
  ⟨ucertSmall_win6s2, ucertSmall_win6s3⟩

/-! ### The banked Eq-sign's honest disposition (the shape-law discharge) -/

/-- The 6s3 rest triple's rung: 3 (the family's own member-shape; the
probe's proven simp route, B5QProbeW3Run). -/
theorem richSize_restOf6s3 (i j k : Nat) : Eq (richSize (restOf6s3 (i, j, k))) 3 := by
  simp [restOf6s3, richSize, Ac0Rich.gates]

/-- The 6s3 rest class's own member-shape: every member sits at rung 3. -/
theorem restClass6s3_rung3 (rest : Ac0Rich) (h : List.Mem rest restClass6s3) :
    Eq (richSize rest) 3 := by
  obtain ⟨i, j, k, _hi, _hj, _hk, hrst⟩ := mem_restClass6s3 h
  rw [← hrst]
  exact richSize_restOf6s3 i j k

/-- **THE BANKED-SHAPE DISCHARGE AT (6,3) (PROVEN, vacuous):** the Prep's
all-err form (the Eq sign, rung 2 hardcoded) at the 6s3 window holds
WITHOUT CONTENT - the class's own rung 3 ≠ 2 makes the rung-2 (F)-class
empty (allErrAtP_of_rung_mismatch's shape-law discharge, reused). -/
theorem allErrAtP_win6s3_vacuous :
    AllErrAtP cert6s2 6 censusClass6 restClass6s3 p6 :=
  allErrAtP_of_rung_mismatch cert6s2 6 3 censusClass6 restClass6s3 p6
    restClass6s3_rung3 (by omega)

/-- **THE BANKED-SHAPE DICHOTOMY AT (6,3) (PROVEN, the shape-law
discharge - the large branch's 8s3 pattern mirrored at a small window):**
the Prep's ErrDichotomy at the 6s3 window closes on the vacuous all-err
side. NOT the genuine err-side datum (that is `ucertSmall_win6s3`'s
refined form); this instance exercises the banked split's shape end-to-end
at a small window. -/
theorem errDichotomy_win6s3 :
    ErrDichotomy cert6s2 6 censusClass6 restClass6s3 p6 :=
  Or.inl allErrAtP_win6s3_vacuous

end B5Q

/- The axiom audit (the discipline: every new theorem audited). -/

#print axioms B5Q.allErrAtPErr_of_censusBoundaryRef
#print axioms B5Q.ucertSmallErr
#print axioms B5Q.censusBoundary6s2
#print axioms B5Q.censusBoundary6s3
#print axioms B5Q.ucertSmall_win6s2
#print axioms B5Q.ucertSmall_win6s3
#print axioms B5Q.ucertSmallBounded6
#print axioms B5Q.richSize_restOf6s3
#print axioms B5Q.restClass6s3_rung3
#print axioms B5Q.allErrAtP_win6s3_vacuous
#print axioms B5Q.errDichotomy_win6s3
