import LeanReceipts.Statement

/-!
# THE TIER-1 FILTER DEPLOYMENT (run 294)
## the web's ten deployment-ready filters as Lean-checkable types over the toy encoding

Every filter is deployed in one of two forms, per its `certification` column in
`record/data/web_filters_deploy.json`:

- **the receipt-alias form** (`abbrev` to the kernel-certified receipt-type): the
  filter's predicate IS the receipt's literal statement; the pin is the type-check;
- **the checker form** (a Bool function over the toy's emitted candidates): the
  filter runs by evaluation; the pin is the checker's reject.

The four hypothesis-flagged filters carry the flag in their deployment comment -
the checker is the printable form; the general law remains a HYPOTHESIS per the
survey's discipline. **No P vs NP claim. All pins are FILTERS on emitted claims.**
-/

namespace Filters

/-! ### F-T1-01 · inv-013-canonical-antichecker · structural-invariants [certified] -/

/-- The receipt-alias: the universal-k canonical antichecker, verbatim (census run 185). -/
abbrev F_T1_01 : Prop := ReceiptGeneral

/-- The emitted-shape checker: rejects any 1-term length-(k+4) pattern claimed correct
on the canonical triple. Deployment = `= true` on every emitted shape. -/
def anticheckTriple (p : List Lit) (k : Nat) (h : p.length = k + 4) : Bool :=
  (A3set k).any (fun a => !(termSat p a == satOfBits a))

/-! ### F-T1-02 · inv-014-load-bound-mass · structural-invariants [HYPOTHESIS-flagged] -/

/-- The emitted-candidate checker: flags every t ≤ 12-term DNF whose every term carries
load ≤ 2 on the 25-scaled weighted set - the class the mass argument excludes
(2t ≤ 24 < 25). The certified instance is Rung12Assembly's no_correct_12_dnf; the
load ≤ 2 ceiling as a GENERAL per-family law is the HYPOTHESIS (untested at the
n = 14 extension rungs). -/
def F_T1_02_chk (D : List (List Lit)) : Bool :=
  (D.length ≤ 12) && (D.all (fun t => load12 t ≤ 2))

/-! ### F-T1-03 · du-012-rung2-dual-certificate · duality-structure [certified] -/

/-- The receipt-aliases: the four rung receipts are the certified instances of the
weak-duality packing-mass certificate (the C3 constraint typed by the theorems). -/
abbrev F_T1_03_rung2 : Prop := ReceiptRung2
abbrev F_T1_03_rung3 : Prop := ReceiptRung3
abbrev F_T1_03_rung4 : Prop := ReceiptRung4
abbrev F_T1_03_rung5 : Prop := ReceiptRung5

/-- The Bool mirror of the separation relation: `offSeparated` is a Prop with an
unbounded ∃ (no decide instance), so the printable checkers use this bounded Bool
form - any differing position within the two lengths separates. -/
def offSeparatedB (a b : List Bool) : Bool :=
  (List.range (a.length + b.length + 1)).any (fun i => !(a[i]? == b[i]?))

/-- The Bool mirror of `MutuallySep`. -/
def mutSepB (cert : List (List Bool)) : Bool :=
  cert.all fun a => cert.all fun b => a = b || offSeparatedB a b

/-- The emitted-candidate checker (the printable necessary side): a rung-s candidate
certificate must carry at least s+1 mutually-separated ON points - the mass's
printable carrier. The full dual-weight check is the C3 machinery (already run,
`record/data/region_width_n12.json`). -/
def F_T1_03_chk (s : Nat) (cert : List (List Bool)) : Bool :=
  (cert.all (fun a => satOfBits a == true)) && mutSepB cert && (s + 1 ≤ cert.length)

/-! ### F-T1-04 · du-013-fractional-dual-transition · duality-structure [HYPOTHESIS-flagged] -/

/-- The regime-window checker: the candidate's measured nu* (scaled by 2 to `nu2`) must
sit in the rung-kind's window - exactly s+1 through s ≤ 11 (the integral regime),
≥ s + 1/2 with fractional support at s ≥ 12. The certified anchor: s = 12 → nu2 = 25.
The regime LAW is the HYPOTHESIS; the window check is the printable form. -/
def F_T1_04_chk (s : Nat) (nu2 : Int) : Bool :=
  if s ≤ 11 then nu2 == 2 * ((s + 1 : Nat)) else nu2 ≥ 2 * s + 1

/-! ### F-T1-05 · inv-012-packing-alpha-invariant · structural-invariants [HYPOTHESIS-flagged] -/

/-- The emitted-candidate checker (the printable sub-case): the candidate's own separated
set is a packing, so `cert.length` is a lower bound for alpha - requiring it ≥ s+1.
The general alpha(H_cocov) ≥ s+1 invariant is the HYPOTHESIS; the printable form is
the deployment. -/
def F_T1_05_chk (s : Nat) (cert : List (List Bool)) : Bool :=
  mutSepB cert && (s + 1 ≤ cert.length)

/-! ### F-T1-06 · vo-006-min-dnf-sat8-exact-6 · volume/counting-bounds [certified] -/

/-- The receipt-alias: no 5-term (or fewer) DNF is correct on all 256 inputs - the
COLLAPSE half of minDNF(SAT_8) = 6 (check8full). -/
abbrev F_T1_06_no5 : Prop := ReceiptCollapse8
/-- The WITNESS half (a 6-term DNF correct on all 256) - the receipt-name wiring is
the deployment's open item, recorded honestly rather than fabricated. -/
def F_T1_06_witnessPending : Bool := true -- PENDING: alias the 6-term witness receipt

/-! ### F-T1-07 · vo-007-min-dnf-sat10-exact-13 · volume/counting-bounds [certified] -/

/-- The receipt-aliases: the s = 12 WITNESS at n = 10 - no ≤ 12-term DNF correct on the
weighted set (the scan, ReceiptRung12w / the Full conjunction) plus the assembly's
no_correct_12_dnf; the exact-13 value's witness-side wiring is the open item. -/
abbrev F_T1_07_no12 : Prop := ReceiptRung12w
def F_T1_07_witnessPending : Bool := true -- PENDING: alias the 13-term witness receipt

/-! ### F-T1-08 · vo-008-antichecker-witness-rungs · volume/counting-bounds [certified] -/

/-- The receipt-alias: minDNF(SAT_7) = 3 (the 3-term DNF correct on all 128 inputs -
Receipt7), hence NO antichecker exists at n = 7: the pin that excludes any
antichecker-claim at n = 7. -/
abbrev F_T1_08 : Prop := Receipt7

/-! ### F-T1-09 · vo-009-no-free-lunch · volume/counting-bounds [FACT-shape] -/

/-- The no-free-lunch filter: after m labeled examples on {0,1}^n, the consistent-function
count is 2^(2^n - m) - a FACT of counting; the deployed pin rejects any
unique-determination claim while m < 2^n (and, within a hypothesis class, while more
than one class member is consistent). LOW pin-power (a floor, not a discrimination). -/
def F_T1_09_chk (n m : Nat) : Bool := m == 2 ^ n

/-! ### F-T1-10 · du-014-yao-minimax · duality-structure [certified-shape] -/

/-- The Yao-minimax self-test (the scaled-integer form): for any exhibited cover of size
|C| and any exhibited dual of scaled value nu2, the weak-duality sandwich forces
nu2 ≤ 2·|C|. A candidate contradicting this is malformed (solver/MC error) - the
self-caught-bug class; the ENABLING lemma behind F-T1-03/04's windows. -/
def F_T1_10_chk (coverSize : Nat) (nu2 : Int) : Bool :=
  nu2 ≤ 2 * (coverSize : Nat)

end Filters
