# B5 — THE LOOP CLOSURE: the paper-form (run 359)
## the induction closes → TrackInv for all s — the general case's landing

**Provenance:** the body draft's loop-closure item; B4's paper-form (the
step-case assembly, run 358); the base cases (the s=1 receipts,
kernel-certified); TrackInv's formal shape (Statement.lean, run 227).
**No P vs NP claim.**

---

## 1. THE CLOSURE'S STATEMENT

> **The loop-closure theorem:** given (i) the base cases (TrackInv at the
> s=1 rungs — the kernel-certified receipts) and (ii) the step-case theorem
> (B4: the P1–P3 certificates extend to C1–C3 certificates at s+1), then
> **TrackInv(s) holds for all s ∈ ℕ** — the track law is a THEOREM over the
> toy's objects, zero further sweeps.

The TrackInv shape (Statement.lean's formalization, run 227):
`TrackInv(s) := ∃ (n : Nat) (cert : List (List Bool)), (∀ a ∈ cert,
a.length = n) ∧ MutuallySep cert ∧ (∀ a ∈ cert, satOfBits a = true) ∧
(∀ terms, terms.length = s → ∃ a ∈ cert, dnfVal terms a ≠ satOfBits a)` —
the existence over n keeps the induction at the fixed-n level (the step
preserves the same n's cert).

## 2. THE INDUCTION'S SHAPE (the wiring)

- **The base case:** the s=1 receipts — the kernel-certified
  certificates at the toy's ground (the receipts' A-sets: mutually
  separated, ON-labeled, the 1-term defeat) — TrackInv(1) holds by the
  receipts' types;
- **The step case:** B4's one-step theorem — the P1–P3 certificates at s
  extend to the C1–C3 certificates at s+1, THE SAME n (the extension
  A_{s+1} = A_s ∪ {p} keeps the length-n structure);
- **The closure:** TrackInv(s) → TrackInv(s+1) for all s, composed with
  the base → TrackInv(s) ∀s by the standard induction.

**The Lean shape:** `theorem trackInv_all : ∀ s, TrackInv s := fun s =>
Nat.rec ...` — the induction's body IS B4's theorem (the paper-complete
assembly); the base IS the receipts' types.

## 3. WHAT THE CLOSURE CERTIFIES (the honest scope)

- **Certified:** the track law for all s over the toy's objects — the
  certificate-structure's existence (the mutually-separated ON-set
  defeating every s-term DNF) at every rung, in every window — the
  general case of the toy ground;
- **NOT certified:** the circuit-substrate transfer (Step 3, the Song's
  live test), the scaling beyond the toy's windows (the come-back list),
  any P vs NP claim (the discipline's hard rule).

## 4. THE FALSIFIER (pre-registered)

The step-case theorem's failure at any s (the composition's gap — B4's
wiring's bug class); the base cases' mismatch with TrackInv's formal shape
(the wiring's type-error class). The empirical shadow: the record's zero
track-law violations across 45+ rungs.

## 5. THE LEAN ROUTE

Block5: the closure theorem (the induction's wiring, ~1 session AFTER
B4's Lean form) — the base-case instantiation (the receipts' types) +
the step-composition (B4's theorem applied) + the Nat.rec closure. The
body's LAST block — the general case's landing.

*Circle unchanged. No P vs NP claim.*
