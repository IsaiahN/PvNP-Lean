-- Self-contained scratch: find where kernel reduction sticks
inductive Form where
  | fls | va | vb | neg (f : Form) | conj (f g : Form) | disj (f g : Form)

def evalF : Form → Bool → Bool → Bool
  | .fls, _, _ => false
  | .va, x, _ => x
  | .vb, _, y => y
  | .neg f, x, y => ! evalF f x y
  | .conj f g, x, y => evalF f x y && evalF g x y
  | .disj f g, x, y => evalF f x y || evalF g x y

def satF (f : Form) : Bool :=
  evalF f false false || evalF f false true || evalF f true false || evalF f true true

def parseLen : List Bool → Option (Form × Nat)
  | false :: false :: _ => some (.fls, 2)
  | false :: true :: false :: _ => some (.va, 3)
  | false :: true :: true :: _ => some (.vb, 3)
  | true :: false :: rest => (parseLen rest).map (fun p => (Form.neg p.1, p.2 + 2))
  | true :: true :: false :: rest =>
      match parseLen rest with
      | none => none
      | some (f, k) => match parseLen (rest.drop k) with
        | none => none
        | some (g, m) => some (Form.conj f g, k + m + 3)
  | true :: true :: true :: rest =>
      match parseLen rest with
      | none => none
      | some (f, k) => match parseLen (rest.drop k) with
        | none => none
        | some (g, m) => some (Form.disj f g, k + m + 3)
  | _ => none

def satOfBits (s : List Bool) : Bool :=
  match parseLen s with | some (f, _) => satF f | none => false

def bitsOf (width : Nat) (n : Nat) : List Bool :=
  (List.range width).map (fun i => (n / 2 ^ (width - 1 - i)) % 2 == 1)

#eval satOfBits (bitsOf 7 64)   -- '0100000' -> var a -> true
#reduce satOfBits (bitsOf 7 64) -- kernel reduction of one case
#reduce bitsOf 7 5              -- does bitsOf reduce?
#reduce (List.range 5)          -- does range reduce?
#reduce ((List.range 5).map (fun i => i % 2 == 1))  -- does map over range reduce?
