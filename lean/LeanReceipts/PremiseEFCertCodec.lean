import LeanReceipts.ToyEF
import LeanReceipts.PremiseEFCert

/-!
# PremiseEFCertCodec — the EF continuation's concrete certificate codec

The bit-level layer of the mint (the B1–A overlap's concrete instantiation): the
toy's own prefix-free code over `EForm` (the parseLenF bit-cost pattern, extended
with the extension's self-delimiting tag), the proof-object-to-certificate erasure,
the certificate encoding, and the checker's decode.

DECIDE-COST MAP: no kernel decides; all definitions are structural. The codec's
round-trip lemma (`certDec_enc` skeleton note below) is staged as the codec's
honest boundary: the checker consumes certificates in the `certDec` form, and the
concrete instances carry their certificates structurally (the erasure `certOf`
applied to the landed proof objects — the sample in PremiseEFCompose).

NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-- The toy's own prefix-free code over `EForm` (the parseLenF bit-cost pattern,
extended with the extension's self-delimiting tag: the unary-length-prefixed body,
so the eR instances cannot collide with the structural tags). -/
def eCode : EForm → List Bool
  | .eF => [false, false]
  | .eA i => [false, true] ++ (if i = 0 then [false] else [true, false])
  | .eN f => [true, false] ++ eCode f
  | .eC f g => [true, true, false] ++ eCode f ++ eCode g
  | .eO f g => [true, true, true] ++ eCode f ++ eCode g
  | .eR f =>
      let b := eCode f
      [true, true, true, true] ++ (List.replicate b.length true ++ [false]) ++ b

/-- The unary-length reader for the extension tag. -/
def unaryLen : List Bool → Nat × List Bool
  | true :: rest => let (k, r) := unaryLen rest; (k + 1, r)
  | false :: rest => (0, rest)
  | [] => (0, [])

/-- The code decode (fuel-indexed, the toy's own parseLenF pattern). -/
def eDec : Nat → List Bool → Option EForm
  | _, [] => none
  | fuel + 1, false :: false :: rest => some .eF
  | fuel + 1, false :: true :: false :: rest => some (.eA 0)
  | fuel + 1, false :: true :: true :: false :: rest => some (.eA 1)
  | fuel + 1, false :: true :: true :: true :: rest => none
  | fuel + 1, true :: false :: rest =>
      match eDec fuel rest with
      | some f => some (.eN f)
      | none => none
  | fuel + 1, true :: true :: false :: rest =>
      match eDec fuel rest with
      | none => none
      | some f =>
          match eDec fuel (rest.drop (eCode f).length) with
          | none => none
          | some g => some (.eC f g)
  | fuel + 1, true :: true :: true :: false :: rest =>
      match eDec fuel rest with
      | none => none
      | some f =>
          match eDec fuel (rest.drop (eCode f).length) with
          | none => none
          | some g => some (.eO f g)
  | fuel + 1, true :: true :: true :: true :: rest =>
      match unaryLen rest with
      | (k, false :: r2) =>
          if h : k ≤ r2.length then
            match eDec fuel (r2.take k) with
            | some f => if (eCode f).length = k then some (.eR f) else none
            | none => none
          else none
      | _ => none
  | _, _ => none

/-- THE PROOF OBJECT'S CERTIFICATE (the skeleton erasure): every toy-EF proof
object has a certificate tree (the rule skeleton without the membership proofs). -/
def certOf : {Γ : List EForm} → {Δ : List EForm} → ToyEFProof Γ Δ → EFCert
  | _, _, ToyEFProof.ax _ _ f _ _ => EFCert.cax f
  | _, _, ToyEFProof.lfls _ _ => EFCert.clfls
  | _, _, ToyEFProof.lneg _ _ _ p => EFCert.clneg (certOf p)
  | _, _, ToyEFProof.rneg _ _ _ p => EFCert.crneg (certOf p)
  | _, _, ToyEFProof.lconj _ _ _ _ p => EFCert.clconj (certOf p)
  | _, _, ToyEFProof.rconj _ _ _ _ p1 p2 => EFCert.crconj (certOf p1) (certOf p2)
  | _, _, ToyEFProof.ldisj _ _ _ _ p1 p2 => EFCert.cldisj (certOf p1) (certOf p2)
  | _, _, ToyEFProof.rdisj _ _ _ _ p => EFCert.crdisj (certOf p)
  | _, _, ToyEFProof.wkl _ _ _ p => EFCert.cwkl (certOf p)
  | _, _, ToyEFProof.wkr _ _ _ p => EFCert.cwkr (certOf p)
  | _, _, ToyEFProof.cut _ _ f p1 p2 => EFCert.ccut f (certOf p1) (certOf p2)
  | _, _, ToyEFProof.defAxL _ _ _ => EFCert.cdefAxL
  | _, _, ToyEFProof.defAxR _ _ _ => EFCert.cdefAxR

/-- The unary index encoding. -/
def encNat : Nat → List Bool
  | 0 => [false]
  | k + 1 => true :: encNat k

/-- THE CERTIFICATE ENCODING (the 4-bit rule tags; the formulas by `eCode`). -/
def certEnc : EFCert → List Bool
  | .cax f => [false, false, false, false] ++ eCode f
  | .clfls => [false, false, false, true]
  | .clneg c => [false, false, true, false] ++ certEnc c
  | .crneg c => [false, false, true, true] ++ certEnc c
  | .clconj c => [false, true, false, false] ++ certEnc c
  | .crconj c1 c2 => [false, true, false, true] ++ certEnc c1 ++ certEnc c2
  | .cldisj c1 c2 => [false, true, true, false] ++ certEnc c1 ++ certEnc c2
  | .crdisj c => [false, true, true, true] ++ certEnc c
  | .cwkl c => [true, false, false, false] ++ certEnc c
  | .cwkr c => [true, false, false, true] ++ certEnc c
  | .ccut f c1 c2 =>
      [true, false, true, false] ++ eCode f ++ certEnc c1 ++ certEnc c2
  | .cdefAxL => [true, false, true, true]
  | .cdefAxR => [true, true, false, false]


/-- THE CERTIFICATE DECODE (the checker's bit-level entry): the 4-bit rule tags,
the formulas by the toy's own eCode, the exact-consumption convention (the
remainder is returned; the top-level checker requires the empty remainder). -/
def certDec : Nat → List Bool → Option (EFCert × List Bool)
  | 0, _ => none
  | _, [] => none
  | fuel + 1, b =>
      let t4 := b.take 4
      if t4 = [false, false, false, false] then
        match eDec fuel (b.drop 4) with
        | some f => some (EFCert.cax f, (b.drop 4).drop (eCode f).length)
        | none => none
      else if t4 = [false, false, false, true] then
        some (EFCert.clfls, b.drop 4)
      else if t4 = [false, false, true, false] then
        match certDec fuel (b.drop 4) with
        | some (c, rest) => some (EFCert.clneg c, rest)
        | none => none
      else if t4 = [false, false, true, true] then
        match certDec fuel (b.drop 4) with
        | some (c, rest) => some (EFCert.crneg c, rest)
        | none => none
      else if t4 = [false, true, false, false] then
        match certDec fuel (b.drop 4) with
        | some (c, rest) => some (EFCert.clconj c, rest)
        | none => none
      else if t4 = [false, true, false, true] then
        match certDec fuel (b.drop 4) with
        | none => none
        | some (c1, r1) =>
            match certDec fuel r1 with
            | some (c2, rest) => some (EFCert.crconj c1 c2, rest)
            | none => none
      else if t4 = [false, true, true, false] then
        match certDec fuel (b.drop 4) with
        | none => none
        | some (c1, r1) =>
            match certDec fuel r1 with
            | some (c2, rest) => some (EFCert.cldisj c1 c2, rest)
            | none => none
      else if t4 = [false, true, true, true] then
        match certDec fuel (b.drop 4) with
        | some (c, rest) => some (EFCert.crdisj c, rest)
        | none => none
      else if t4 = [true, false, false, false] then
        match certDec fuel (b.drop 4) with
        | some (c, rest) => some (EFCert.cwkl c, rest)
        | none => none
      else if t4 = [true, false, false, true] then
        match certDec fuel (b.drop 4) with
        | some (c, rest) => some (EFCert.cwkr c, rest)
        | none => none
      else if t4 = [true, false, true, false] then
        match eDec fuel (b.drop 4) with
        | none => none
        | some f =>
            match certDec fuel ((b.drop 4).drop (eCode f).length) with
            | none => none
            | some (c1, r1) =>
                match certDec fuel r1 with
                | some (c2, rest) => some (EFCert.ccut f c1 c2, rest)
                | none => none
      else if t4 = [true, false, true, true] then
        some (EFCert.cdefAxL, b.drop 4)
      else if t4 = [true, true, false, false] then
        some (EFCert.cdefAxR, b.drop 4)
      else none
