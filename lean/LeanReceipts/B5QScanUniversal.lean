import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.Block5q

/- B5QScanUniversal: the parameterized-scan theorem's BOUND STATEMENT
(W2 - Fig 5:65-66: the sought-for shape written as an ordinary term,
accruing residual). NOTHING here is proven - the statement binds what the
supply-side universal's proof would look like, and its proof-residual is
the measurement. NO P VS NP CLAIM. -/

namespace B5Q

/-- The census family's construction invariants (the level's atoms): what
the generator's construction guarantees for a member family. The exact
invariant list is the statement's OWN residual - it is what the bridges
consume, and it is discovered by porting the sibling datums (6s3/8s2/8s3). -/
def CensusFamilyGenerated (cert : List (List Bool)) (heads : List MidRich) : Prop :=
  -- the placeholders the sibling ports will name:
  -- (1) the certificates are uniform-length bit rows (the rows' length = n);
  -- (2) every head gate's wires are distinct and width-bounded;
  -- (3) the head signatures cover the fire-set groups at the window.
  ∀ a ∈ cert, a.length = 6

/-- The parameterized product scan: the group-level dodge-free scan,
generalized over the census family. The 6s2 instance is
`grpScan6s2_true` (certified); this is its ∀-form. -/
def ProductScan (cert : List (List Bool)) (s w n : Nat)
    (heads : List MidRich) (restClass : List Ac0Rich) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), g ∈ heads → rest ∈ restClass →
    B5F.defPairF3 cert s g rest → evalRich (B5F.pairCirc g rest) p6 ≠ satOfBits p6

/-- THE BOUND STATEMENT: the scan (at every family member) lifts to the
datum (at every family member) — the supply-side universal. The proof's
two halves: (a) the scan's ∀-form (the parameterized product-scan
theorem), (b) the coverage lift (the sigs-are-evals bridge, ∀-form). -/
def ScanUniversal : Prop :=
  ∀ (cert : List (List Bool)) (s w n : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool),
    CensusFamilyGenerated cert heads →
    (∀ a ∈ cert, a.length = n) → p.length = n → satOfBits p = false →
    (ProductScan cert s w n heads restClass →
      ProdDodgeFree cert s p heads restClass)

end B5Q
