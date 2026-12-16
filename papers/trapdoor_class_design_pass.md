# THE TRAPDOOR-CLASS DESIGN PASS — the hiding face at TDP arity

```
DECIDES:     this pass DESIGNS the trapdoor-class kill language for
             TdpAcceptSpec's hiding face; it registers no verdict and
             attempts no lower bound. If the pass finds the toy's trapdoor
             recoverable from the public function, the hiding face is named
             as a CONVENTION at toy scale with its price; a two-parameter
             redesign is the alternative, priced.
HOURS:       one document pass; one optional Lean follow-up (the
             recoverability theorem is a two-line decide).
PRIOR CASE:  Run 1505/1506/1507 (the TDP arity: correctness faces proved,
             the hiding face priced); OwfAcceptSpec's priced remark (b);
             Run 1446's KeyedEscape (the keyed-inverter face at PRF arity).
ANALOGUE:    a trapdoor is a key whose secrecy is the hiding face's whole
             content (actors / currency / anchor = the family / the
             adversary's access / the public-trapdoor split).
LIMIT:       at toy scale everything is computable, so "hiding" can only be
             a DECLARED ACCESS CONVENTION, never an information fact; the
             design names the convention and its price rather than faking
             an information-theoretic face at seven elements.
```

Scope line: NO P=NP OR P!=NP CLAIM; no lower bound against any circuit class
attempted or banked; the two grades never merged; the kernel is the arbiter.
The record is cited, not touched by this pass except its own stamp row.

## 1. THE STRUCTURAL FACT (the pass's finding)

The current toy's trapdoor is **recoverable from the public function**. With
`F k x = pow5 (x + k)` and `pow5` an involution on `ZMod 7`:

- `F k 0 = pow5 (0 + k) = pow5 k`, and `pow5 (pow5 k) = k`, so
  **`k = pow5 (F k 0)`** — one evaluation of the public function at the fixed
  point `0`, followed by one public evaluation of `pow5`, recovers the key.
- The trapdoor `D k y = pow5 y - k` is then recoverable as well: it is a
  public function of the recovered `k`.

**Provable in Lean** (`theorem toy_key_recoverable : ∀ k, pow5 (F k 0) = k` —
`fin_cases` + `decide`, or algebraically via `pow5_involution`). The hiding
face, as currently built, is **empty**: the "public key" reveals the
"trapdoor." This is not a bug in the correctness faces — it is the honest
statement that the toy models `TDP-correctness` but not `TDP-hiding`.

## 2. WHY THIS IS FORCED AT TOY SCALE (the limit clause)

At seven elements, every function is computable and every secret is
recoverable from any description that determines it. There is no
information-theoretic hiding face at toy scale — ever. The design choice is
therefore between two honest options:

**OPTION A — the declared-access convention (cheap, honest).** The hiding
face is a DEFINITIONAL convention: the adversary's language is the unkeyed
base forms (`invLang`, the 8 affine forms) plus keyed forms computable from
the PUBLIC function table WITHOUT the key-recovery program — and the
key-recovery program is excluded by name. The kill then reads: no public-language
inverter inverts every section (already true — `F_kill1`), and the trapdoor
inverts (already true — `tdp_correct`). **Price**: the convention is
asserted, not enforced — the hiding face is a DECLARATION, its falsifier is
any adversary outside the declared language; at real scale the declaration
becomes a theorem only if the family is genuinely hard. This is exactly the
corridor's "the toy models the shape, never the content" discipline.

**OPTION B — the two-parameter redesign (the real shape, priced).** Split
the key: a public index `pk` and a secret `td`, with
`F pk x = pow5 (x + t td)` for a map `t : TD → PK`-ish structure, where the
adversary sees `pk` but not `td`. At toy scale this is **vacuous by the
limit clause**: with seven elements, `td` is recoverable from `pk` for ANY
efficient `t` (count all pairs). The redesign only becomes contentful at a
scale where `t` can be one-way — which is the premise again. **Price**: the
redesign is the real shape and its cost is the premise itself; it cannot be
built at toy scale without circularity. NOT BUILT; named.

## 3. THE DESIGN DECISION (recommended)

**Take Option A now**: declare the access convention, add the
key-recoverability theorem as an HONESTY row in the file's gap block (the
toy's trapdoor is recoverable — the hiding face is a convention), and add
the `KeyedEscape`-analogue kill face **relative to the declared language**:

- `TdpKeyedEscape Ff := ∀ sigma : (ZMod 7 → ZMod 7), ∃ k x, sigma k (Ff k x) ≠ x`
  — the keyed face at TDP arity, mirroring Run 1446's `KeyedEscape`, with
  the convention that `sigma` ranges over the DECLARED public language
  (excluding the trapdoor by the convention, not by information).
- The genuine toy satisfies it (the trapdoor `D` is the only inverting
  family, and it is excluded by the convention); the identity/affine/constant
  fakes fail it or already fail earlier faces.

**What this buys**: the TDP admission gains its keyed face at the declared
grade, the honesty row kills the "hidden trapdoor" misreading of the toy,
and the price (the convention) is carried in the file rather than hidden.

**What would reverse the design**: a toy-scale two-parameter construction
where `td` is not recoverable from `pk` (impossible at seven elements — the
pigeonhole is the proof), or a real-scale instantiation of Option B (which
IS the premise).

## 4. THE FALSIFIERS

- F-1: a two-parameter toy family at finite scale with `td` not recoverable
  from `pk` by ANY function — impossible by counting; would refute the
  limit clause.
- F-2: an adversary IN the declared language inverting every section of the
  genuine toy — refuted by `F_kill1` (already proved).
- F-3: a source modeling TDP hiding at toy scale information-theoretically —
  none known; NOT SEARCHED this pass for toy-scale TDP access models.

NO P=NP OR P!=NP CLAIM. NO LOWER BOUND AGAINST ANY CIRCUIT CLASS IS
ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER. P VS NP: OPEN.
