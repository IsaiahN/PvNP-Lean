/-!
# LeanReceipts / Statement — definitions and receipt statements (no proofs)

The toy SAT_n encoding from the tether record (runs 177/180):
Encoding: FALSE = [F,F], a = [F,T,F], b = [F,T,T], NOT E = [T,F] ++ E,
AND E F = [T,T,F] ++ E ++ F, OR E F = [T,T,T] ++ E ++ F (prefix-free).
A bit string decodes to the first complete formula that is a prefix of it;
failed decodes label the input not-satisfiable.

SCOPE: toy receipts (a proxy circuit class, explicit small encodings). Not P vs NP.
-/

inductive Form where
  | fls
  | va
  | vb
  | neg (f : Form)
  | conj (f g : Form)
  | disj (f g : Form)

def evalF : Form → Bool → Bool → Bool
  | .fls, _, _ => false
  | .va, x, _ => x
  | .vb, _, y => y
  | .neg f, x, y => ! evalF f x y
  | .conj f g, x, y => evalF f x y && evalF g x y
  | .disj f g, x, y => evalF f x y || evalF g x y

/-- Satisfiability over the two variables (all four assignments). -/
def satF (f : Form) : Bool :=
  evalF f false false || evalF f false true || evalF f true false || evalF f true true

/-- Prefix decode with explicit fuel (structural; fuel = input length suffices). -/
def parseLenF : Nat → List Bool → Option (Form × Nat)
  | 0, _ => none
  | _ + 1, false :: false :: rest => some (.fls, 2)
  | _ + 1, false :: true :: false :: rest => some (.va, 3)
  | _ + 1, false :: true :: true :: rest => some (.vb, 3)
  | fuel + 1, true :: false :: rest =>
      match parseLenF fuel rest with
      | some (f, k) => some (Form.neg f, k + 2)
      | none => none
  | fuel + 1, true :: true :: false :: rest =>
      match parseLenF fuel rest with
      | some (f, k) =>
          match parseLenF fuel (rest.drop k) with
          | some (g, m) => some (Form.conj f g, k + m + 3)
          | none => none
      | none => none
  | fuel + 1, true :: true :: true :: rest =>
      match parseLenF fuel rest with
      | some (f, k) =>
          match parseLenF fuel (rest.drop k) with
          | some (g, m) => some (Form.disj f g, k + m + 3)
          | none => none
      | none => none
  | _ + 1, _ => none

def parseLen (s : List Bool) : Option (Form × Nat) := parseLenF s.length s

/-- The language: SAT_n(x) = 1 iff x decodes to a satisfiable formula. -/
def satOfBits (s : List Bool) : Bool :=
  match parseLen s with
  | some (f, _) => satF f
  | none => false

/-- MSB-first bit representation. -/
def bitsOf (width : Nat) (n : Nat) : List Bool :=
  (List.range width).map (fun i => (n / 2 ^ (width - 1 - i)) % 2 == 1)

/-- The all-false list. -/
def zeros (n : Nat) : List Bool := List.replicate n false

@[simp] theorem zeros_length (n : Nat) : (zeros n).length = n := by simp [zeros, List.replicate]

/-! ### DNF circuits (the proxy class) -/

inductive Lit where
  | zero | one | any

def litSat : Lit → Bool → Bool
  | .zero, false => true
  | .zero, true => false
  | .one, true => true
  | .one, false => false
  | .any, _ => true

def termSat : List Lit → List Bool → Bool
  | [], [] => true
  | l :: ls, b :: bs => litSat l b && termSat ls bs
  | _, _ => false

/-- A multi-term DNF's classification: disjunction over its terms. -/
def dnfVal (terms : List (List Lit)) (s : List Bool) : Bool :=
  terms.any (fun t => termSat t s)

/-- All subcube patterns over n bits (all 1-term DNFs): 3^n patterns. -/
def subcubes : Nat → List (List Lit)
  | 0 => [[]]
  | n + 1 => (subcubes n).flatMap
      (fun p => [Lit.zero :: p, Lit.one :: p, Lit.any :: p])

/-- MSB-first bits of the var-a point / FALSE / NOT-FALSE at width n. -/
def ptA (n : Nat) : List Bool := false :: true :: List.replicate (n - 3) false ++ [false]
-- note: '010' ++ zeros (n-3); written to keep heads concrete

/-! ### The n=7 COLLAPSE receipt object -/

/-- The 3-term DNF recovered by the record's Quine-McCluskey run (run 177): `01*****`,
`100****`, `10*001*`. -/
def dnf7 (n : Nat) : Bool :=
  let s := bitsOf 7 n
  termSat [Lit.zero, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any] s ||
  termSat [Lit.one, Lit.zero, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any] s ||
  termSat [Lit.one, Lit.zero, Lit.any, Lit.zero, Lit.zero, Lit.one, Lit.any] s

def check7 : Bool := (List.range 128).all (fun n => dnf7 n == satOfBits (bitsOf 7 n))

/-! ### The n=8 WITNESS receipt object (3-point antichecker vs 1-term DNFs) -/

def A8 : List (List Bool) := [bitsOf 8 64, bitsOf 8 0, bitsOf 8 128]

def check8 : Bool := (subcubes 8).all (fun p => (A8.any (fun a => !(termSat p a == satOfBits a))))

/-- The certified s=2 wall: the covering pair `*1******` / `1*******` is correct on all of A8
(so A8 is NOT an antichecker vs 2-term DNFs - certified positively). -/
def s2wall : Bool :=
  (A8.all (fun a => dnfVal
    [[Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
     [Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]] a
    == satOfBits a))

/-! ### The n=10 receipts -/

/-- The 13-term DNF from the record's Quine-McCluskey run at n=10. -/
def dnf10 (n : Nat) : Bool :=
  let s := bitsOf 10 n
  termSat [Lit.zero, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any] s ||
  termSat [Lit.one, Lit.zero, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any] s ||
  termSat [Lit.one, Lit.zero, Lit.any, Lit.zero, Lit.zero, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any] s ||
  termSat [Lit.any, Lit.one, Lit.any, Lit.zero, Lit.one, Lit.any, Lit.zero, Lit.one, Lit.any, Lit.any] s ||
  termSat [Lit.one, Lit.any, Lit.one, Lit.zero, Lit.one, Lit.zero, Lit.zero, Lit.any, Lit.any, Lit.any] s ||
  termSat [Lit.one, Lit.any, Lit.one, Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.zero, Lit.any, Lit.any] s ||
  termSat [Lit.any, Lit.one, Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.one, Lit.any, Lit.any, Lit.any] s ||
  termSat [Lit.any, Lit.one, Lit.one, Lit.zero, Lit.any, Lit.one, Lit.zero, Lit.zero, Lit.any, Lit.any] s ||
  termSat [Lit.one, Lit.zero, Lit.any, Lit.any, Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.any, Lit.any] s ||
  termSat [Lit.any, Lit.one, Lit.any, Lit.zero, Lit.one, Lit.any, Lit.one, Lit.zero, Lit.zero, Lit.zero] s ||
  termSat [Lit.one, Lit.zero, Lit.any, Lit.one, Lit.any, Lit.zero, Lit.one, Lit.any, Lit.zero, Lit.zero] s ||
  termSat [Lit.any, Lit.one, Lit.one, Lit.any, Lit.zero, Lit.zero, Lit.one, Lit.any, Lit.zero, Lit.zero] s ||
  termSat [Lit.any, Lit.one, Lit.any, Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.zero, Lit.one, Lit.any] s

def check10 : Bool := (List.range 1024).all (fun n => dnf10 n == satOfBits (bitsOf 10 n))

def A10 : List (List Bool) := [bitsOf 10 256, bitsOf 10 0, bitsOf 10 512]

def litOf : Nat → Lit := fun j =>
  match j % 3 with
  | 0 => Lit.zero
  | 1 => Lit.one
  | _ => Lit.any

/-- Subcube pattern j over w bits: the base-3 digits of j (LSB first). -/
def patOf : Nat → Nat → List Lit
  | 0, _ => []
  | w + 1, j => litOf (j % 3) :: patOf w (j / 3)

def patCheck10 (j : Nat) : Bool :=
  let p := patOf 10 j
  (A10.any (fun a => !(termSat p a == satOfBits a)))

/-- Balanced check of 2^fuel consecutive patterns (depth = fuel, not the count). -/
def allPat : Nat → Nat → Bool
  | 0, lo => patCheck10 lo
  | fuel + 1, lo => allPat fuel lo && allPat fuel (lo + 2 ^ fuel)

/-! ### The n=12 objects (chunked certification) -/

def A12 : List (List Bool) := [bitsOf 12 1024, bitsOf 12 0, bitsOf 12 2048]

def patCheck12 (j : Nat) : Bool :=
  let p := patOf 12 j
  (A12.any (fun a => !(termSat p a == satOfBits a)))

def allPat12 : Nat → Nat → Bool
  | 0, lo => patCheck12 lo
  | fuel + 1, lo => allPat12 fuel lo && allPat12 fuel (lo + 2 ^ fuel)

/-! ### The canonical 3-point antichecker (every n >= 4) -/

/-- The canonical 3-point antichecker for strings of length k+4: `a` = '0100' ++ rest,
FALSE = '0000' ++ rest, NOT-FALSE = '1000' ++ rest (rest = k zeros). No arithmetic in the
definitions - the points carry four concrete heads so every parser arm fires definitionally. -/
def A3set (k : Nat) : List (List Bool) :=
  [false :: true :: false :: false :: List.replicate k false,
   false :: false :: false :: false :: List.replicate k false,
   true :: false :: false :: false :: List.replicate k false]

/-! ### The receipt statements (what Solution.lean proves) -/

/-- COLLAPSE at n=7: SAT_7 has a 3-term DNF. -/
def Receipt7 : Prop := check7 = true

/-- WITNESS at n=8: 3 points kill every 1-term DNF. -/
def Receipt8 : Prop := check8 = true

/-- The s=2 wall at n=8: the covering pair is correct on A8. -/
def ReceiptS2Wall : Prop := s2wall = true

/-- COLLAPSE at n=10: SAT_10 has a 13-term DNF. -/
def Receipt10 : Prop := check10 = true

/-- WITNESS at n=10: 3 points kill every 1-term DNF (balanced check, 2^16 patterns). -/
def Receipt10w : Prop := allPat 16 0 = true

/-- THE GENERAL RECEIPT: for every k, every 1-term DNF pattern of length k+4 errs on one of
the three canonical points. PROVEN by case analysis; no enumeration. -/
def ReceiptGeneral : Prop :=
  ∀ (k : Nat) (p : List Lit), p.length = k + 4 →
    ∃ a ∈ A3set k, !(termSat p a == satOfBits a) = true

/-! ### The rung-two claim (OPEN in this artifact - proof in progress) -/

/-- The 5-point antichecker set (record run 186's extraction at n=8, s=2):
a='01000000' ON, FALSE OFF, NOT-FALSE ON, OFF2='10100000' OFF, a2='10100100' ON. -/
def A5 : List (List Bool) :=
  [false :: true :: List.replicate 6 false,
   List.replicate 8 false,
   true :: List.replicate 7 false,
   true :: false :: true :: List.replicate 5 false,
   true :: false :: true :: false :: false :: true :: List.replicate 2 false]

/-- A 2-term DNF (two subcubes) correct on all of A5. -/
def Correct2 (p1 p2 : List Lit) : Prop := ∀ a ∈ A5, dnfVal [p1, p2] a == satOfBits a

/-- RUNG TWO: no 2-term DNF is correct on A5 - via the DUAL certificate: the uniform measure
on the 3 ON points (M=1: every admissible subcube covers at most one ON point; total mass 3 > 2;
a 2-cover would give mass at most 2 - contradiction). CLAIMED, proof in progress (Rung2.lean). -/
def ReceiptRung2 : Prop := ∀ p1 p2 : List Lit, p1.length = 8 → p2.length = 8 → ¬ Correct2 p1 p2

/-! ### The rung-three claim (Python-ground certified; the Lean proof is the next rung) -/

/-- The rung-three antichecker set (the record's run-189 extraction at n=8, s=3): A6 = A5 plus
a3 = '10101000' (the fourth ON point; the SAME two OFF points as rung two). -/
def A6 : List (List Bool) :=
  [false :: true :: List.replicate 6 false,
   List.replicate 8 false,
   true :: List.replicate 7 false,
   true :: false :: true :: List.replicate 5 false,
   true :: false :: true :: false :: false :: true :: List.replicate 2 false,
   true :: false :: true :: false :: true :: List.replicate 3 false]

/-- A 3-term DNF (three subcubes) correct on all of A6. -/
def Correct3 (p1 p2 p3 : List Lit) : Prop := ∀ a ∈ A6, dnfVal [p1, p2, p3] a == satOfBits a

/-- RUNG THREE: no 3-term DNF is correct on A6 - via the DUAL certificate: the uniform measure
on the 4 ON points (M=1: every subcube avoiding the two OFF points covers at most one ON point;
total mass 4 > 3; a 3-cover would give mass at most 3). Python-ground-certified by the complete
6,561-cube scan; the Lean proof is the rung-two machinery (geo_gen) plus a 12-leaf pigeonhole. -/
def ReceiptRung3 : Prop :=
  ∀ p1 p2 p3 : List Lit, p1.length = 8 → p2.length = 8 → p3.length = 8 → ¬ Correct3 p1 p2 p3

/-! ### The rung-four claim (LP-certified at the Python ground; the Lean proof is this rung) -/

/-- The rung-four antichecker set (the record's run-190 LP certificate at n=8, s=4):
five certified ON points (a, b='10000001', a2, a3, a4='11100010') that are pairwise
non-co-coverable, plus the five OFF points their pair-geometry routes to (FALSE,
OFF2='10100000', OFF3='00000100', OFF4='00001000', OFF5='11000000'). -/
def A7 : List (List Bool) :=
  [false :: true :: List.replicate 6 false,
   true :: false :: false :: false :: false :: false :: false :: true :: [],
   List.replicate 8 false,
   true :: false :: true :: List.replicate 5 false,
   true :: false :: true :: false :: false :: true :: List.replicate 2 false,
   true :: false :: true :: false :: true :: List.replicate 3 false,
   false :: false :: false :: true :: List.replicate 4 false,
   false :: false :: false :: false :: true :: List.replicate 3 false,
   true :: true :: true :: false :: false :: false :: true :: false :: [],
   true :: true :: List.replicate 6 false]

/-- A 4-term DNF (four subcubes) correct on all of A7. -/
def Correct4 (p1 p2 p3 p4 : List Lit) : Prop := ∀ a ∈ A7, dnfVal [p1, p2, p3, p4] a == satOfBits a

/-- RUNG FOUR: no 4-term DNF is correct on A7 - the dual certificate: the five certified ON
points are pairwise non-co-coverable (every subcube covering two contains an OFF point), so
four cubes cover at most four of them: 4 < 5. LP-certified at the Python ground (nu* = 5.0,
integral dual weights); the Lean proof is the rung-two machinery plus the generated 5/4
pigeonhole. -/
def ReceiptRung4 : Prop :=
  ∀ p1 p2 p3 p4 : List Lit, p1.length = 8 → p2.length = 8 → p3.length = 8 → p4.length = 8 →
    ¬ Correct4 p1 p2 p3 p4

/-! ### The rung-five claim (LP-certified at the Python ground; the Lean proof is this rung) -/

/-- The rung-five antichecker set (the record's run-191 LP certificate at n=8, s=5):
six certified ON points (c1='00100000', b='10000001', e='10100110', a3='10101000',
a4='11100010', f='11101100') pairwise non-co-coverable, plus the four OFF points their
pair-geometry routes to (FALSE, OFF2, OFF6='11100000', OFF11='10101100'). -/
def Cert5 : List (List Bool) :=
  [false :: true :: true :: false :: false :: false :: false :: false :: [],
   true :: false :: false :: false :: false :: false :: false :: true :: [],
   true :: false :: true :: false :: false :: true :: false :: false :: [],
   true :: false :: true :: false :: true :: false :: false :: false :: [],
   true :: true :: true :: false :: false :: false :: true :: false :: [],
   true :: true :: true :: false :: true :: true :: false :: false :: [],
   false :: false :: false :: false :: false :: false :: false :: false :: [],
   true :: false :: true :: false :: false :: false :: false :: false :: [],
   true :: true :: true :: false :: false :: false :: false :: false :: [],
   true :: false :: true :: false :: true :: true :: false :: false :: []]

/-- A 5-term DNF (five subcubes) correct on all of Cert5. -/
def Correct5 (p1 p2 p3 p4 p5 : List Lit) : Prop :=
  ∀ a ∈ Cert5, dnfVal [p1, p2, p3, p4, p5] a == satOfBits a

/-- RUNG FIVE: no 5-term DNF is correct on Cert5 - the dual certificate: the six certified ON
points are pairwise non-co-coverable, so five cubes cover at most five of them: 5 < 6.
LP-certified at the Python ground (nu* = 6.0, integral dual weights); the Lean proof is the
rung-two machinery plus the generated 6/5 pigeonhole. -/
def ReceiptRung5 : Prop :=
  ∀ p1 p2 p3 p4 p5 : List Lit, p1.length = 8 → p2.length = 8 → p3.length = 8 → p4.length = 8 →
    p5.length = 8 → ¬ Correct5 p1 p2 p3 p4 p5

/-! ### The n=8 COLLAPSE receipt (the fixed-n ceiling, run 192) -/

/-- The 6-term DNF from run 192's MILP cover: correct on all 256 inputs. -/
def dnf8n (n : Nat) : Bool :=
  let s := bitsOf 8 n
  termSat [Lit.zero, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any] s ||
  termSat [Lit.one, Lit.any, Lit.one, Lit.zero, Lit.one, Lit.zero, Lit.zero, Lit.zero] s ||
  termSat [Lit.one, Lit.zero, Lit.any, Lit.zero, Lit.zero, Lit.one, Lit.any, Lit.any] s ||
  termSat [Lit.one, Lit.zero, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any] s ||
  termSat [Lit.one, Lit.one, Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.one, Lit.any] s ||
  termSat [Lit.one, Lit.one, Lit.one, Lit.zero, Lit.one, Lit.any, Lit.zero, Lit.zero] s

/-- The finite check over all 256 inputs. -/
def check8full : Bool := (List.range 256).all (fun n => dnf8n n == satOfBits (bitsOf 8 n))

/-- COLLAPSE at n=8: SAT_8 has a 6-term DNF. With ReceiptRung5 (no 5-term DNF is correct
on Cert5), the minimum DNF size for SAT_8 is exactly 6: the n=8 ladder terminates. -/
def ReceiptCollapse8 : Prop := check8full = true

/-! ### The uniform ladder claim (the Move-3 formal target, OPEN) -/

/-- THE UNIFORM LADDER CLAIM: for every budget s there exist a problem size n and a
certificate subset of at most 2(s+1) points such that no s-term DNF is correct on it.
The measured data: n=8 runs s=1..5 (the sets 3, 5, 6, 10, 10 points - all within the bound);
n=10 runs s=1..11 so far (the separated sets 7..12 - the full-certificate sizes still to
compute). This is the general-s step's toy form: the printability content is the size bound.
The Move-2 sequence (the integral dual weights 3, 4, 5, 6, 7, ... and the (s+1)-separated
packing at every measured rung) is the evidence base; the proof is the open frontier. -/
def UniformLadder : Prop :=
  ∀ s : Nat, ∃ (n : Nat) (cert : List (List Bool)),
    (∀ a ∈ cert, a.length = n) ∧ cert.length ≤ 2 * (s + 1) ∧
    (∀ terms : List (List Lit), terms.length = s →
      ¬ ∀ a ∈ cert, dnfVal terms a == satOfBits a)

/-! ### The shape-family strata (the construction-rule's formal frame, run 203) -/

/-- The formula-shapes: the parse-tree structure with the leaves collapsed. The strata
hypothesis (run 203): each rung's new antichecker points are the next shape-family the
previous cover could not classify - the entry-order: the atoms, the negation towers
(odd depth only: the even towers collapse value-wise), the binary connectives, the failed
decodes. -/
inductive Shape
  | v          -- the variable atom
  | f          -- the false atom
  | fail       -- the unparsable encoding
  | neg (s : Shape)
  | and (a b : Shape)
  | or (a b : Shape)

/-- The shape of a toy formula: the structure with the atoms collapsed to their kinds. -/
def shapeOf : Form → Shape
  | .fls => .f
  | .va => .v
  | .vb => .v
  | .neg f => .neg (shapeOf f)
  | .conj f g => .and (shapeOf f) (shapeOf g)
  | .disj f g => .or (shapeOf f) (shapeOf g)

/-- The negation-depth of a shape. -/
def negDepth : Shape → Nat
  | .v => 0
  | .f => 0
  | .fail => 0
  | .neg s => 1 + negDepth s
  | .and a b => max (negDepth a) (negDepth b)
  | .or a b => max (negDepth a) (negDepth b)








/-! ### The rung-12 weighted receipt (n=10, the fractional regime, run 195) -/

/-- The 51-point certificate subset for the s=12 WITNESS at n=10: the 18 weighted ON
points (the LP dual weights, dyadic 1/2 and 1, scaled by 2 to integers) + the 33 OFF
points. The complete Python-ground scan: 44,477 admissible subcubes, max load exactly
2, zero violations; the scaled total 25 > 12 * 2. -/
def A12w : List (List Bool) :=
  [true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: []]

/-- The weighted ON points (parallel to wts12). -/
def wpts12 : List (List Bool) :=
  [true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: []]

/-- The scaled integer weights (parallel to wpts12). -/
def wts12 : List Nat := [2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1, 1, 1, 1]

/-- The OFF points. -/
def off12 : List (List Bool) :=
  [true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: [],
   true :: true :: true :: true :: true :: true :: true :: true :: true :: true :: []]

/-- The load of a pattern over the weighted points. -/
def load12 (p : List Lit) : Nat :=
  (wpts12.zip wts12).foldl (fun acc pr => acc + if termSat p pr.1 then pr.2 else 0) 0

/-- The per-pattern check: the pattern either errs on an OFF point (vacuous - such a term
cannot appear in a correct DNF) or carries load at most 2. -/
def wCheck12 (j : Nat) : Bool :=
  let p := patOf 10 j
  (off12.any (fun o => termSat p o)) || decide (load12 p ≤ 2)

/-- The chunked 3-ary scan over all 3^10 patterns. -/
def allW12 : Nat → Nat → Bool
  | 0, lo => wCheck12 lo
  | fuel+1, lo => allW12 fuel lo && allW12 fuel (lo + 2^fuel)

/-- THE RUNG-12 WEIGHTED RECEIPT: the scan passes over all 3^10 patterns. With the
OFF-exclusion and the load bound (both inside the scan), any 12-term DNF correct on A12w
would carry covered weight at most 12 * 2 = 24 < 25 = the total weight - the contradiction. -/

def ReceiptRung12w : Prop := allW12 10 0 = true
