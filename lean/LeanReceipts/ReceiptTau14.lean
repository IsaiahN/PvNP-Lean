import LeanReceipts.Statement
import LeanReceipts.WeakDual
import LeanReceipts.BridgeAc0R
import Mathlib.Tactic

/-!
# ReceiptTau14 — BR3-c-β's first instance: the window-widening receipt at the τ(14) edge

**THE RUNG** (n = 14, s = 32): the harness's bank `record/data/weak_dual_pairs_n14.json`,
rung `"32"`, whose verdict is

> WITNESS (nu* = 33.0 > 32)

> LOAD-LEMMA DATA VERIFIED: every admissible cube covers <= 1 core point

The certificate's data (this file's `tau14core`, `tau14off`, `tau14onExtra`, the 528
pair-witness triples, keyed to `78` distinct OFF witnesses) is machine-generated from
that bank by the generator `LeanReceipts/scripts/gen_tau14.py` (this file's provenance).
The bank's per-field content:

- `core`: the 33 distinct weight-1 ON core points (the row's `sep` list; the JSON's `weights`
  are uniformly 1 — `tau14wt` is the constant-1 weight function, the mass is their foldl sum).
- `off_points`: the 248 OFF members; `on_points`: the 91 ON members (the core is a subset;
  the 58 non-core ON members are `tau14onExtra`). The A-set `tau14A` = the union: 339 points.
- `triples`: 528 pair-witness triples `(p, q, o)` — one per unordered pair of distinct core
  points (528 = 33 · 32 / 2, COMPLETE coverage), `78` distinct `o`'s, every `o` an OFF member.

**THE HONESTY (no solver-trusted numbers; no P vs NP claim anywhere):** every generated
fact is re-checked here by the kernel:
- the ON/OFF classification: `satOfBits` (Statement's parser) on every core/OFF member,
  via the `decide`d `.all` checks `tau14_core_on_check` / `tau14_off_check`;
- the betweenness: each triple's `(o == p || o == q)` per-wire check via `btwnOk` computation
  (rfl per pair) + the once-proven `btwn_of_ok` induction into `WeakDual.Btwn`;
- the mass 33: the foldl sum `tau14_mass_eq` (33 weight-1 entries, `decide`d);
- the Nodup of the core, the distinctness, and the OFF-witness membership: `decide`.

The weak-duality pipeline's pieces 1–4 (BETA-PREP's bank, `WeakDual.lean`) are assembled
into `tau14_cert : WeakDualCert tau14off tau14core tau14wt 32` and then, via
`WeakDual.weak_dual_err_of_cert`, into the S0 receipt `receipt_tau14` (every 32-term DNF errs
on some A-set member — the admissible case through the counting lemma, the non-admissible
case directly on the OFF member it covers). The receipt then rides BR3-b's transport
(`BridgeAc0R.resistsRich_of_resistsC`) to the S2 side: `tau14A` resists every rich AC0
circuit of richSize s on the support-w full-width fragment whenever `s · 2^w = 32` —
the corners `(16,1)`, `(8,2)`, `(4,3)`, `(2,4)`, `(1,5)`. **Filter-level receipts only;
this is a statement about DNFs and circuits on a finite point set, NOT about SAT or
circuits in general — no P = NP claim and no P != NP claim of any kind.**
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000
set_option linter.unusedVariables false

/-! ### §0 — the certificate's data (generated from the harness's bank) -/
/-- The 33-point ON core (the JSON rung's `core` field, MSB-first bit order — the row's sep list; every entry carries weight 1 in the bank's `weights`). -/
def tau14core : List (List Bool) :=
    [[false, true, false, false, false, false, false, false, false, false, false, false, false, false],
    [true, false, false, false, false, false, false, false, false, false, false, false, false, false],
    [true, false, true, false, true, false, false, false, false, false, false, false, false, false],
    [true, false, true, false, true, true, false, true, false, false, false, false, true, false],
    [true, false, true, false, true, true, true, false, false, true, false, false, false, false],
    [true, false, true, false, true, false, true, false, false, true, false, true, false, false],
    [true, false, true, false, true, true, true, true, false, false, true, false, false, false],
    [true, false, true, false, true, true, true, false, false, false, true, false, false, true],
    [true, false, true, false, true, false, true, true, true, false, true, false, false, false],
    [true, false, true, false, true, true, true, true, false, false, false, false, false, true],
    [true, false, true, false, true, false, true, true, true, false, false, false, true, false],
    [true, false, true, true, false, false, false, true, false, false, false, true, false, false],
    [true, false, true, true, false, false, false, true, true, false, false, false, false, false],
    [true, false, true, true, false, false, false, false, false, true, true, false, false, false],
    [true, false, true, true, false, false, true, false, true, false, true, false, false, false],
    [true, false, true, true, false, false, true, true, false, true, false, true, false, false],
    [true, false, true, true, false, true, false, false, false, true, false, false, true, false],
    [true, false, true, false, false, true, false, false, false, true, false, false, false, false],
    [true, false, true, true, false, false, true, false, true, false, false, false, true, false],
    [true, false, true, true, false, true, false, false, false, false, true, false, false, true],
    [true, false, true, true, false, true, false, true, false, false, true, true, false, false],
    [true, false, true, true, false, true, true, false, false, false, false, false, false, false],
    [true, false, true, true, false, true, false, true, false, false, false, false, false, true],
    [true, false, true, true, false, true, false, false, true, false, true, false, false, false],
    [true, false, true, false, true, true, true, false, true, false, true, false, false, false],
    [true, false, true, false, true, false, true, false, true, false, false, true, false, false],
    [true, false, true, false, true, true, false, false, true, true, false, true, false, false],
    [true, false, true, true, true, false, false, true, false, false, true, false, false, true],
    [true, false, true, true, true, false, false, true, false, true, false, false, false, false],
    [true, false, true, true, false, true, false, false, true, false, false, true, false, false],
    [true, false, true, true, true, false, true, false, true, false, false, true, true, false],
    [true, false, true, true, true, false, true, true, true, false, false, true, false, false],
    [true, false, true, true, true, true, false, false, true, false, false, false, false, true]]

/-- The 248 OFF members (the JSON rung's `off_points`). -/
def tau14off : List (List Bool) :=
    [[false, false, false, false, false, false, false, false, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, false, false, false, false, false, false, false],
    [false, false, false, false, false, true, false, false, false, false, false, false, false, false],
    [false, false, false, false, true, false, false, false, false, false, false, false, false, false],
    [true, false, true, false, true, false, true, false, false, false, false, false, false, false],
    [false, false, false, false, false, false, false, false, false, true, false, false, false, false],
    [true, false, true, false, false, false, false, false, false, true, false, false, false, false],
    [false, false, false, false, true, false, false, false, false, true, false, false, false, false],
    [false, false, false, false, false, false, false, false, true, false, false, false, false, false],
    [true, false, true, false, false, false, false, false, true, false, false, false, false, false],
    [false, false, false, false, true, false, false, false, true, false, false, false, false, false],
    [true, false, true, false, true, false, true, false, true, false, true, false, false, false],
    [true, false, true, false, true, false, true, false, true, true, false, false, false, false],
    [false, false, false, false, false, false, false, true, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, true, false, false, false, false, false, false],
    [false, false, false, false, true, false, false, true, false, false, false, false, false, false],
    [true, false, true, false, true, false, true, true, false, false, false, true, false, false],
    [true, false, true, false, true, false, true, true, false, false, true, false, false, true],
    [true, false, true, false, true, false, true, true, false, false, true, false, true, false],
    [false, false, false, false, false, false, false, true, false, false, true, false, false, false],
    [true, false, true, false, false, false, false, true, false, false, true, false, false, false],
    [false, false, false, false, true, false, false, true, false, false, true, false, false, false],
    [true, false, true, false, true, false, true, true, false, true, false, false, false, false],
    [true, false, true, false, true, false, true, true, false, true, true, false, false, false],
    [true, false, true, false, true, false, true, true, true, false, false, true, false, false],
    [true, false, true, false, true, true, false, false, false, false, false, false, false, false],
    [true, false, true, false, true, true, false, false, false, true, false, false, false, false],
    [true, false, true, false, true, true, false, false, true, false, false, false, false, false],
    [false, false, false, false, false, true, false, false, false, false, false, true, false, false],
    [true, false, true, false, true, true, false, false, false, false, false, true, false, false],
    [false, false, false, false, false, true, false, false, true, false, false, true, false, false],
    [false, false, false, false, false, true, false, false, false, false, true, false, false, false],
    [true, false, true, false, true, true, false, false, false, false, true, false, false, false],
    [false, false, false, false, false, true, false, false, true, false, true, false, false, false],
    [true, false, true, false, true, true, false, false, true, false, true, false, false, true],
    [true, false, true, false, true, true, false, false, true, false, true, false, true, false],
    [true, false, true, false, true, true, false, false, true, false, true, true, false, false],
    [true, false, true, false, true, true, false, true, false, false, false, false, false, false],
    [false, false, false, false, false, true, false, true, false, false, false, false, true, false],
    [true, false, true, false, true, true, false, true, false, false, false, true, true, false],
    [true, false, true, false, true, true, false, true, false, false, true, false, false, false],
    [true, false, true, false, true, true, false, true, false, false, true, false, true, false],
    [true, false, true, false, false, false, false, false, false, false, false, false, true, false],
    [false, false, false, false, true, false, false, false, false, false, false, false, true, false],
    [true, false, true, false, true, false, true, false, false, false, false, false, true, false],
    [true, false, true, false, true, true, false, false, false, false, false, false, true, false],
    [true, false, true, false, false, false, false, true, false, false, false, false, true, false],
    [false, false, false, false, true, false, false, true, false, false, false, false, true, false],
    [true, false, true, false, true, false, true, true, false, true, false, false, true, false],
    [true, false, true, false, true, true, false, true, false, true, false, false, true, false],
    [true, false, true, false, true, true, false, true, true, false, false, false, true, false],
    [true, false, true, false, true, true, false, true, true, false, false, true, false, false],
    [true, false, true, false, false, false, false, false, true, false, false, true, false, false],
    [false, false, false, false, true, false, false, false, true, false, false, true, false, false],
    [true, false, true, false, true, false, true, false, true, true, false, true, false, false],
    [true, false, true, false, true, true, false, true, true, false, true, false, false, false],
    [false, false, false, false, false, false, true, false, false, false, true, false, false, false],
    [true, false, true, false, false, false, true, false, false, false, true, false, false, false],
    [false, false, false, false, true, false, true, false, false, false, true, false, false, false],
    [true, false, true, false, true, false, true, false, false, false, true, false, false, false],
    [false, false, false, false, false, true, true, false, false, false, false, false, false, false],
    [true, false, true, false, true, true, true, false, false, false, false, false, false, false],
    [false, false, false, false, false, true, true, false, false, false, true, false, false, false],
    [false, false, false, false, false, false, true, false, false, true, false, false, false, false],
    [true, false, true, false, false, false, true, false, false, true, false, false, false, false],
    [false, false, false, false, true, false, true, false, false, true, false, false, false, false],
    [true, false, true, false, true, true, true, false, false, true, false, true, false, false],
    [true, false, true, false, true, true, true, false, false, true, true, false, false, false],
    [false, false, false, false, false, false, true, false, true, false, false, false, false, false],
    [true, false, true, false, false, false, true, false, true, false, false, false, false, false],
    [false, false, false, false, true, false, true, false, true, false, false, false, false, false],
    [true, false, true, false, true, true, true, false, true, false, true, false, false, true],
    [false, false, false, false, false, true, true, false, false, true, false, false, false, false],
    [false, false, false, false, false, false, true, true, false, false, false, false, false, false],
    [true, false, true, false, false, false, true, true, false, false, false, false, false, false],
    [false, false, false, false, true, false, true, true, false, false, false, false, false, false],
    [true, false, true, false, true, true, true, true, false, false, true, false, false, true],
    [false, false, false, false, false, false, true, true, false, false, true, false, false, false],
    [true, false, true, false, false, false, true, true, false, false, true, false, false, false],
    [false, false, false, false, true, false, true, true, false, false, true, false, false, false],
    [true, false, true, false, true, true, true, true, false, true, false, false, false, false],
    [true, false, true, false, true, true, true, true, true, false, false, false, false, false],
    [true, false, true, false, true, true, true, true, true, false, true, false, false, false],
    [false, false, false, false, false, false, false, true, true, false, false, false, false, false],
    [true, false, true, false, false, false, false, true, true, false, false, false, false, false],
    [false, false, false, false, true, false, false, true, true, false, false, false, false, false],
    [true, false, true, false, true, false, true, true, true, false, true, false, false, true],
    [false, false, false, false, false, false, false, false, false, false, false, false, false, true],
    [false, false, false, false, false, true, true, true, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, false, false, false, false, false, false, true],
    [false, false, false, false, true, false, false, false, false, false, false, false, false, true],
    [true, false, true, false, true, false, true, false, false, false, false, false, false, true],
    [false, false, false, false, false, false, false, true, false, false, false, false, false, true],
    [true, false, true, false, false, false, false, true, false, false, false, false, false, true],
    [false, false, false, false, true, false, false, true, false, false, false, false, false, true],
    [true, false, true, false, true, false, true, true, false, false, false, true, false, true],
    [true, false, true, false, true, false, true, true, false, true, false, false, false, true],
    [true, false, true, false, true, true, false, true, false, false, false, false, false, true],
    [false, false, false, false, false, false, true, true, false, false, false, false, false, true],
    [true, false, true, false, false, false, true, true, false, false, false, false, false, true],
    [false, false, false, false, true, false, true, true, false, false, false, false, false, true],
    [true, false, true, false, true, true, true, true, false, false, false, true, false, false],
    [false, false, false, true, false, false, false, false, false, false, false, false, false, false],
    [true, false, true, true, false, false, false, true, false, true, false, true, false, false],
    [false, false, false, false, false, false, false, false, false, false, false, true, false, false],
    [false, false, false, false, false, true, true, false, true, false, false, false, false, false],
    [true, false, true, false, false, false, false, false, false, false, false, true, false, false],
    [false, false, false, false, false, false, false, false, false, true, false, true, false, false],
    [true, false, true, false, false, false, false, false, false, true, false, true, false, false],
    [true, false, true, true, false, false, false, true, false, true, true, false, false, false],
    [true, false, true, true, false, false, false, true, true, false, false, false, false, true],
    [false, false, false, false, false, false, true, false, false, false, true, true, false, false],
    [true, false, true, false, false, false, true, false, false, false, true, true, false, false],
    [false, false, false, false, true, false, true, false, false, false, true, true, false, false],
    [true, false, true, false, true, false, true, false, false, false, true, true, false, false],
    [false, false, false, false, false, false, false, true, false, false, true, true, false, false],
    [true, false, true, false, false, false, false, true, false, false, true, true, false, false],
    [false, false, false, false, true, false, false, true, false, false, true, true, false, false],
    [true, false, true, false, true, false, true, true, false, false, true, true, false, true],
    [true, false, true, false, true, false, true, true, false, false, true, true, true, false],
    [true, false, true, false, true, false, true, true, false, true, true, true, false, false],
    [true, false, true, false, true, false, true, true, true, false, true, false, true, false],
    [false, false, false, true, false, false, false, false, false, false, false, false, false, true],
    [true, false, true, true, false, false, false, true, false, true, false, true, false, true],
    [true, false, true, true, false, false, false, true, true, false, false, false, true, false],
    [true, false, true, true, false, false, false, true, true, false, false, true, false, false],
    [true, false, true, true, false, false, true, false, true, false, true, false, false, true],
    [false, false, false, false, false, false, true, false, false, true, false, true, false, false],
    [true, false, true, false, false, false, true, false, false, true, false, true, false, false],
    [true, false, true, false, false, false, false, false, true, false, true, false, false, false],
    [false, false, false, false, false, false, false, false, false, false, true, false, false, true],
    [true, false, true, false, false, false, false, false, false, false, true, false, false, true],
    [false, false, false, false, false, false, true, false, true, false, false, false, false, true],
    [true, false, true, false, false, false, true, false, true, false, false, false, false, true],
    [true, false, true, true, false, false, false, true, true, false, true, false, false, false],
    [false, false, false, false, false, false, true, false, false, false, true, false, false, true],
    [true, false, true, false, false, false, true, false, false, false, true, false, false, true],
    [true, false, true, true, false, false, true, false, true, false, true, false, true, false],
    [true, false, true, true, false, false, true, false, true, false, true, true, false, false],
    [true, false, true, true, false, false, true, false, true, true, false, false, false, false],
    [false, false, false, true, false, false, true, false, false, false, false, false, false, false],
    [false, false, false, true, false, false, false, true, false, false, false, false, false, false],
    [true, false, true, true, false, false, true, true, true, true, false, false, false, false],
    [false, false, false, true, false, false, false, false, false, true, false, false, false, false],
    [true, false, true, true, false, false, false, true, true, true, false, false, false, true],
    [true, false, true, true, false, true, false, false, false, true, false, false, false, false],
    [false, false, false, true, false, false, false, false, false, false, false, false, true, false],
    [true, false, true, true, false, false, false, true, false, true, false, true, true, false],
    [true, false, true, true, false, false, false, true, false, true, true, false, true, false],
    [false, false, false, false, false, false, true, true, true, false, false, false, false, false],
    [true, false, true, false, false, false, true, true, true, false, false, false, false, false],
    [false, false, false, true, false, false, false, false, true, false, false, false, false, false],
    [false, false, false, false, false, false, true, true, true, false, true, false, false, false],
    [true, false, true, false, false, false, true, true, true, false, true, false, false, false],
    [false, false, false, false, false, false, true, true, true, false, false, false, false, true],
    [true, false, true, false, false, false, true, true, true, false, false, false, false, true],
    [false, false, false, true, false, false, false, false, false, false, true, false, false, false],
    [false, false, false, true, false, false, true, true, false, false, false, false, false, false],
    [true, false, true, true, false, false, true, false, true, true, false, false, true, false],
    [true, false, true, true, false, true, false, false, true, false, true, false, false, true],
    [true, false, true, true, false, true, false, true, false, false, false, true, false, false],
    [false, false, false, false, false, true, false, false, false, false, false, false, false, true],
    [true, false, true, false, true, true, false, false, false, false, false, false, false, true],
    [false, false, false, false, false, false, true, false, true, false, false, false, true, false],
    [true, false, true, false, false, false, true, false, true, false, false, false, true, false],
    [true, false, true, true, false, false, true, true, true, false, true, false, false, true],
    [true, false, true, true, false, false, true, false, true, true, false, false, false, true],
    [false, false, false, false, false, true, false, false, false, false, true, false, false, true],
    [true, false, true, false, true, true, false, false, false, false, true, false, false, true],
    [true, false, true, true, false, false, false, true, false, true, true, false, false, true],
    [true, false, true, true, false, true, false, false, false, true, false, false, false, true],
    [true, false, true, true, false, true, false, true, false, false, true, false, false, true],
    [true, false, true, true, false, true, false, false, true, false, true, false, true, false],
    [false, false, false, true, false, true, false, false, false, false, true, false, false, false],
    [true, false, true, true, false, true, false, false, false, true, true, false, false, false],
    [true, false, true, true, false, true, false, true, false, false, true, false, true, false],
    [true, false, true, true, false, true, false, false, true, false, true, true, false, false],
    [true, false, true, true, false, true, false, true, false, true, false, false, false, false],
    [false, false, false, false, false, true, false, true, false, false, true, true, false, false],
    [true, false, true, false, true, true, false, true, false, false, true, true, false, false],
    [true, false, true, true, false, true, false, true, false, true, false, false, true, false],
    [true, false, true, true, false, true, false, false, false, true, false, true, true, false],
    [true, false, true, true, false, true, false, false, false, true, true, false, true, false],
    [false, false, false, true, false, true, false, false, false, false, false, false, true, false],
    [true, false, true, true, false, true, false, true, true, false, false, false, false, false],
    [true, false, true, true, false, true, true, false, false, false, false, false, false, true],
    [true, false, true, true, false, true, true, false, false, false, false, false, true, false],
    [true, false, true, true, false, true, true, false, false, false, true, false, false, false],
    [false, false, false, true, false, false, true, false, false, false, true, false, false, false],
    [true, false, true, true, false, false, true, false, true, true, true, false, false, false],
    [true, false, true, true, false, true, true, false, false, true, false, false, false, false],
    [true, false, true, true, false, true, true, false, true, false, false, true, false, false],
    [true, false, true, true, false, true, true, false, true, false, true, false, false, false],
    [false, false, false, true, false, false, false, true, false, false, false, false, false, true],
    [true, false, true, false, true, true, true, false, true, false, true, false, true, false],
    [true, false, true, false, true, true, true, false, true, false, true, true, false, false],
    [false, false, false, false, false, true, false, false, true, true, false, false, false, false],
    [true, false, true, false, true, true, false, false, true, true, false, false, false, false],
    [true, false, true, true, false, true, false, true, false, true, false, false, false, true],
    [true, false, true, true, false, true, true, true, false, false, false, false, true, false],
    [true, false, true, true, true, false, false, true, false, false, false, false, false, false],
    [false, false, false, true, false, false, false, false, false, false, true, false, false, true],
    [true, false, true, true, false, false, false, true, true, false, true, false, false, true],
    [true, false, true, true, true, false, false, true, false, false, false, false, false, true],
    [false, false, false, true, true, false, false, false, false, false, true, false, false, false],
    [true, false, true, true, true, false, false, true, false, true, true, false, false, false],
    [true, false, true, true, false, true, true, false, false, false, false, true, false, false],
    [false, false, false, true, false, true, false, false, false, false, false, false, false, true],
    [false, false, false, true, false, true, false, false, true, true, false, false, false, false],
    [true, false, true, true, false, true, false, true, false, false, false, true, false, true],
    [true, false, true, true, false, true, false, true, true, false, false, false, false, true],
    [true, false, true, true, false, true, true, false, true, false, false, false, false, false],
    [true, false, true, true, true, false, false, true, true, false, false, false, false, true],
    [true, false, true, true, true, false, false, true, true, false, true, false, false, false],
    [true, false, true, true, true, false, true, false, true, false, false, false, false, false],
    [true, false, true, true, true, false, true, false, true, false, false, true, false, false],
    [false, false, false, false, true, false, false, false, true, false, false, false, true, false],
    [true, false, true, false, true, false, true, false, true, true, false, false, true, false],
    [true, false, true, false, true, false, true, true, true, false, false, true, true, false],
    [false, false, false, true, false, false, true, false, false, false, false, false, true, false],
    [true, false, true, true, true, false, true, false, true, false, false, false, true, false],
    [false, false, false, true, true, false, false, false, false, false, false, true, true, false],
    [true, false, true, true, true, false, false, true, false, false, false, true, true, false],
    [false, false, false, true, false, false, true, false, false, false, false, true, true, false],
    [true, false, true, true, false, false, true, false, true, false, true, true, true, false],
    [false, false, false, true, true, false, true, false, false, false, false, true, true, false],
    [true, false, true, true, true, false, true, false, true, false, true, true, true, false],
    [true, false, true, true, false, false, true, false, true, true, false, true, true, false],
    [true, false, true, true, true, false, true, false, true, true, false, true, true, false],
    [true, false, true, true, false, true, true, false, false, false, false, true, true, false],
    [false, false, false, true, true, false, false, true, true, false, false, false, false, false],
    [true, false, true, true, true, false, false, true, true, false, false, false, true, false],
    [true, false, true, true, true, false, false, true, true, false, false, true, false, false],
    [true, false, true, true, true, false, true, true, true, false, false, false, false, false],
    [false, false, false, true, false, false, true, true, false, false, false, true, false, false],
    [true, false, true, true, false, false, true, true, true, false, true, true, false, false],
    [true, false, true, true, false, false, true, true, true, true, false, true, false, false],
    [false, false, false, true, true, false, true, true, false, false, false, true, false, false],
    [true, false, true, true, true, false, true, true, true, false, false, true, true, false],
    [true, false, true, false, true, false, true, false, false, false, false, true, true, false],
    [true, false, true, true, true, false, true, true, true, false, true, true, false, false],
    [true, false, true, true, true, false, true, true, true, true, false, true, false, false],
    [true, false, true, true, false, true, true, true, false, false, false, true, false, false],
    [true, false, true, true, true, true, false, false, false, false, false, false, false, false],
    [true, false, true, true, true, true, false, false, false, false, false, false, true, false],
    [true, false, true, true, true, true, false, false, false, false, false, true, true, false],
    [true, false, true, true, true, true, false, false, false, false, true, false, false, false],
    [true, false, true, true, true, true, false, false, true, false, false, true, false, false]]

/-- The non-core ON members (the JSON rung's `on_points` minus the core). -/
def tau14onExtra : List (List Bool) :=
    [[true, false, true, false, false, true, false, false, false, false, false, false, false, false],
    [true, false, true, false, true, false, true, false, false, true, false, false, false, false],
    [true, false, true, false, true, false, true, false, true, false, false, false, false, false],
    [true, false, true, false, true, false, true, true, false, false, false, false, false, false],
    [true, false, true, false, true, false, true, true, false, false, true, false, false, false],
    [true, false, true, false, true, false, true, true, false, false, false, false, false, true],
    [true, false, true, false, true, false, true, true, false, false, true, true, false, false],
    [true, false, true, false, true, true, false, false, true, false, false, true, false, false],
    [true, false, true, false, true, true, false, false, true, false, true, false, false, false],
    [true, false, true, false, true, true, true, false, false, false, true, false, false, false],
    [true, false, true, false, true, true, true, false, true, false, false, false, false, false],
    [true, false, true, false, true, true, true, false, true, true, false, false, false, false],
    [true, false, true, false, true, true, true, true, false, false, false, false, false, false],
    [true, false, true, false, true, false, true, true, true, false, false, false, false, false],
    [true, false, true, false, true, false, true, true, true, false, false, false, false, true],
    [true, false, true, false, true, false, true, true, true, false, true, true, false, false],
    [true, false, true, false, true, true, true, true, false, false, true, true, false, false],
    [true, false, true, true, false, false, false, false, false, false, false, false, false, false],
    [true, false, true, true, false, false, false, true, false, false, false, false, false, false],
    [true, false, true, true, false, false, false, false, false, true, false, false, false, false],
    [true, false, true, true, false, false, false, false, false, false, false, true, false, false],
    [true, false, true, true, false, false, false, true, false, true, false, false, false, false],
    [true, false, true, true, false, false, false, false, false, true, false, true, false, false],
    [true, false, true, true, false, false, false, true, false, false, false, false, false, true],
    [true, false, true, true, false, false, false, true, false, true, false, false, false, true],
    [true, false, true, true, false, false, false, true, false, false, false, true, false, true],
    [true, false, true, true, false, false, true, false, false, true, false, true, false, false],
    [true, false, true, true, false, false, false, false, true, false, false, false, false, true],
    [true, false, true, true, false, false, true, false, true, false, false, false, false, true],
    [true, false, true, true, false, false, true, false, false, true, true, false, false, false],
    [true, false, true, true, false, false, false, false, true, false, true, false, false, false],
    [true, false, true, true, false, false, false, false, false, true, true, false, false, true],
    [true, false, true, true, false, false, false, false, false, true, true, true, false, true],
    [true, false, true, true, false, false, false, false, true, false, true, false, false, true],
    [true, false, true, true, false, false, true, false, false, true, true, false, false, true],
    [true, false, true, true, false, false, false, true, false, true, false, false, true, false],
    [true, false, true, true, false, false, true, true, true, false, false, false, false, false],
    [true, false, true, true, false, false, false, true, true, true, false, false, false, false],
    [true, false, true, true, false, true, false, false, true, false, false, false, false, false],
    [true, false, true, true, false, false, true, true, true, false, true, false, false, false],
    [true, false, true, true, false, false, true, true, true, false, false, false, false, true],
    [true, false, true, true, false, true, false, false, true, false, false, false, false, true],
    [true, false, true, true, false, true, false, false, true, true, false, false, false, true],
    [true, false, true, true, false, false, true, false, true, false, false, false, false, false],
    [true, false, true, true, false, true, false, false, false, false, false, false, false, false],
    [true, false, true, true, false, true, false, false, false, false, false, false, false, true],
    [true, false, true, true, false, true, false, false, false, false, false, true, false, false],
    [true, false, true, true, false, true, false, false, false, false, true, false, false, false],
    [true, false, true, true, false, true, false, true, false, false, false, false, false, false],
    [true, false, true, true, false, true, false, true, false, false, true, false, false, false],
    [true, false, true, true, false, true, false, false, false, false, false, true, false, true],
    [true, false, true, true, false, true, false, false, true, true, true, false, false, false],
    [true, false, true, true, false, true, false, true, false, false, false, false, true, false],
    [true, false, true, true, true, false, false, true, true, false, false, false, false, false],
    [true, false, true, false, true, true, true, false, true, true, false, true, false, false],
    [true, false, true, false, true, true, true, false, true, false, false, false, false, true],
    [true, false, true, true, true, false, true, false, true, false, true, false, false, false],
    [true, false, true, true, false, false, true, true, false, true, true, false, false, false]]

/-- The certificate's A-set: the full 339-point antichecker (the JSON rung's `a_set`). -/
def tau14A : List (List Bool) := tau14core ++ tau14off ++ tau14onExtra

/-- The weight function: the bank's dual weights are uniformly 1 on the core (the row's
sep list), so the certificate's weight is the constant-1 function — the mass is the core's
cardinality, 33. -/
def tau14wt : List Bool → Nat := fun _ => 1

/-! ### §1 — the certificate's facts, each kernel-checked (`decide` over the generated data) -/

/-- The core's ON-side check: the parser `satOfBits` is true on all 33 core points -/
def tau14_core_on_check : Bool := tau14core.all (fun a => satOfBits a)

theorem tau14_core_on_check_true : tau14_core_on_check = true := by decide

/-- The core is all ON. -/
theorem tau14_core_on : ∀ a ∈ tau14core, satOfBits a = true :=
  fun a ha => List.all_eq_true.mp tau14_core_on_check_true a ha

/-- The OFF-side check: the parser `satOfBits` is false on all 248 OFF members -/
def tau14_off_check : Bool := tau14off.all (fun o => !satOfBits o)

theorem tau14_off_check_true : tau14_off_check = true := by decide

/-- The OFF-side consistency datum. -/
theorem tau14_AllOff : WeakDual.AllOff tau14off := by
  intro o ho
  have h := List.all_eq_true.mp tau14_off_check_true o ho
  cases hb : satOfBits o with
  | false => rfl
  | true => rw [hb] at h; simp at h

/-- The A-set's uniform width: every member is a 14-bit point. -/
def tau14_unif_check : Bool := tau14A.all (fun a => a.length == 14)

theorem tau14_unif_check_true : tau14_unif_check = true := by decide

theorem tau14_unif : ∀ a ∈ tau14A, a.length = 14 := by
  intro a ha
  exact beq_iff_eq.mp (List.all_eq_true.mp tau14_unif_check_true a ha)

/-- The core carries no duplicate point (decide: 33 distinct 14-bit lists). -/
theorem tau14_core_nodup : tau14core.Nodup := by decide

/-- The data's cardinalities. -/
theorem tau14_core_length : tau14core.length = 33 := by decide

theorem tau14_off_length : tau14off.length = 248 := by decide

theorem tau14_A_length : tau14A.length = 339 := by decide

/-- The mass: the foldl sum of 33 weight-1 entries — 33 > 32, the rung's edge. -/
theorem tau14_mass_eq : WeakDual.wtMass tau14core tau14wt = 33 := by decide

/-- The A-set's membership: the core and the OFF side are members by construction -/
theorem tau14_core_mem_A : ∀ a ∈ tau14core, a ∈ tau14A :=
  fun a ha => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ha)))

theorem tau14_off_mem_A : ∀ o ∈ tau14off, o ∈ tau14A :=
  fun o ho => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr ho)))

/-! ### §2 — the betweenness machinery: `btwnOk` (the per-wire Bool check) and its induction -/

/-- The per-wire betweenness check: at each wire, `o` agrees with `p` or with `q`; the
junk arms return `false` (length mismatch — guarded by construction at the instances). -/
def btwnOk : List Bool → List Bool → List Bool → Bool
  | [], [], [] => true
  | p :: ps, q :: qs, o :: os => ((o == p || o == q) && btwnOk ps qs os)
  | _, _, _ => false

/-- THE BETWEENNESS INDUCTION: a passing `btwnOk` check builds the `WeakDual.Btwn` proof
(each level's `c = a ∨ c = b` from the check's disjunction; proven once, reused at every
pair). -/
theorem btwn_of_ok : ∀ (p q o : List Bool), btwnOk p q o = true → WeakDual.Btwn p q o := by
  intro p
  induction p with
  | nil =>
    intro q o h
    cases q with
    | nil =>
      cases o with
      | nil => exact .nil
      | cons c cs => simp [btwnOk] at h
    | cons b bs =>
      cases o with
      | nil => simp [btwnOk] at h
      | cons c cs => simp [btwnOk] at h
  | cons a as ih =>
    intro q o h
    cases q with
    | nil => simp [btwnOk] at h
    | cons b bs =>
      cases o with
      | nil => simp [btwnOk] at h
      | cons c cs =>
        simp only [btwnOk, Bool.and_eq_true_iff, Bool.or_eq_true_iff, beq_iff_eq] at h
        obtain ⟨hve, hrest⟩ := h
        rcases hve with he | he
        · exact .cons (Or.inl he) (ih _ _ hrest)
        · exact .cons (Or.inr he) (ih _ _ hrest)

/-! ### §3 — the 78 distinct OFF witnesses, each a member of `tau14off` (`decide`) -/

theorem tau14_wit_mem_0 : [false, false, false, false, false, false, false, false, false, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_1 : [true, false, true, false, false, false, false, false, false, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_2 : [true, false, true, false, true, true, false, false, false, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_3 : [true, false, true, false, true, false, true, false, false, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_4 : [true, false, true, true, true, false, false, true, false, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_5 : [true, false, true, false, true, true, false, true, false, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_6 : [true, false, true, false, true, false, true, true, false, false, true, false, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_7 : [true, false, true, false, true, true, false, true, true, false, false, false, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_8 : [true, false, true, false, false, false, false, true, false, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_9 : [true, false, true, false, true, true, false, false, false, false, false, false, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_10 : [true, false, true, false, false, false, false, false, false, false, false, false, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_11 : [true, false, true, false, true, true, false, true, false, false, false, true, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_12 : [true, false, true, false, true, false, true, true, false, false, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_13 : [true, false, true, false, true, true, true, false, false, true, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_14 : [true, false, true, false, true, true, true, false, false, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_15 : [true, false, true, false, false, false, false, false, false, true, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_16 : [true, false, true, false, true, false, true, true, false, true, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_17 : [true, false, true, false, true, true, false, false, false, true, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_18 : [true, false, true, false, false, false, true, false, false, true, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_19 : [true, false, true, false, true, false, true, false, true, true, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_20 : [true, false, true, false, true, true, false, false, false, false, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_21 : [true, false, true, false, true, true, true, true, false, false, true, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_22 : [true, false, true, false, true, true, true, true, true, false, true, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_23 : [true, false, true, false, false, false, false, true, false, false, true, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_24 : [true, false, true, false, true, false, true, false, true, false, true, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_25 : [true, false, true, false, true, true, false, false, false, false, true, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_26 : [true, false, true, false, true, true, false, true, false, false, true, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_27 : [true, false, true, false, true, false, true, true, false, false, true, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_28 : [true, false, true, false, true, true, false, false, false, false, true, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_29 : [true, false, true, false, true, true, true, false, true, false, true, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_30 : [true, false, true, false, true, true, false, false, true, false, true, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_31 : [true, false, true, false, true, false, true, true, true, false, true, false, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_32 : [true, false, true, false, false, false, false, true, true, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_33 : [true, false, true, false, false, false, false, false, true, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_34 : [true, false, true, false, true, false, true, true, true, false, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_35 : [true, false, true, false, true, true, true, true, true, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_36 : [true, false, true, false, true, true, false, true, false, false, false, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_37 : [true, false, true, false, false, false, true, false, true, false, false, false, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_38 : [true, false, true, false, true, false, true, false, true, true, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_39 : [true, false, true, false, true, false, true, true, true, false, false, true, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_40 : [true, false, true, false, true, true, false, false, true, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_41 : [true, false, true, true, false, false, false, true, true, false, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_42 : [true, false, true, true, false, false, false, true, false, true, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_43 : [true, false, true, true, false, false, false, true, true, false, false, false, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_44 : [true, false, true, true, false, true, false, true, false, false, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_45 : [true, false, true, true, false, false, false, true, true, false, false, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_46 : [true, false, true, true, false, false, false, true, false, true, true, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_47 : [true, false, true, true, false, false, false, true, true, false, true, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_48 : [true, false, true, true, false, true, false, true, true, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_49 : [true, false, true, true, false, false, true, false, true, true, true, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_50 : [true, false, true, true, false, true, false, false, false, true, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_51 : [true, false, true, true, false, false, true, false, true, false, true, false, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_52 : [true, false, true, true, false, true, false, false, false, true, true, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_53 : [true, false, true, true, false, false, true, false, true, false, true, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_54 : [true, false, true, true, false, false, true, false, true, false, true, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_55 : [true, false, true, true, false, true, true, false, false, false, true, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_56 : [true, false, true, true, false, true, true, false, true, false, true, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_57 : [true, false, true, true, false, false, true, false, true, true, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_58 : [true, false, true, true, false, true, true, false, false, true, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_59 : [true, false, true, true, true, false, true, false, true, false, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_60 : [true, false, true, true, false, false, true, true, true, true, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_61 : [true, false, true, true, false, false, true, false, true, true, false, false, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_62 : [true, false, true, true, false, true, true, false, false, false, false, false, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_63 : [true, false, true, false, false, false, true, false, true, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_64 : [true, false, true, true, false, true, true, false, true, false, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_65 : [true, false, true, true, true, false, true, false, true, false, false, false, true, false] ∈ tau14off := by decide
theorem tau14_wit_mem_66 : [true, false, true, true, true, false, true, false, true, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_67 : [true, false, true, true, false, true, true, false, true, false, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_68 : [true, false, true, true, false, true, false, true, false, false, true, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_69 : [true, false, true, true, false, true, true, false, false, false, false, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_70 : [true, false, true, true, false, true, false, false, true, false, true, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_71 : [true, false, true, true, false, true, false, false, true, false, true, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_72 : [true, false, true, true, false, true, false, true, false, true, false, false, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_73 : [true, false, true, true, false, true, false, true, true, false, false, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_74 : [true, false, true, false, false, false, false, false, true, false, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_75 : [true, false, true, true, true, true, false, false, true, false, false, true, false, false] ∈ tau14off := by decide
theorem tau14_wit_mem_76 : [true, false, true, true, true, false, false, true, false, false, false, false, false, true] ∈ tau14off := by decide
theorem tau14_wit_mem_77 : [true, false, true, true, true, false, false, true, true, false, false, false, false, true] ∈ tau14off := by decide

/-! ### §4 — THE PAIRWISE-WITNESS LEMMA (piece 3's data, kernel-checked here): every distinct
core pair carries its OFF witness inside the co-cube — the 528-triple coverage, peeled by
case analysis over the 33-point core (33 × 33 branches; the diagonal is `p ≠ q`'s absurd,
each off-diagonal leaf is its triple: the `rfl` computes `btwnOk` on the concrete lists) -/

theorem tau14_pairwise : ∀ p ∈ tau14core, ∀ q ∈ tau14core, p ≠ q → ∃ o ∈ tau14off, WeakDual.Btwn p q o :=
  by
  intro p hp
  simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hpne
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, true, false], tau14_wit_mem_6, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, true, false, false, false, true, false], tau14_wit_mem_7, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, true, false], tau14_wit_mem_9, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, true, false], tau14_wit_mem_10, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, true, true, false], tau14_wit_mem_11, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, true, true, true, false, false, true, false, true, false, false], tau14_wit_mem_13, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, true, false, false, false, false], tau14_wit_mem_17, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, true, false, false, false, false], tau14_wit_mem_17, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, true, false, false, false, false], tau14_wit_mem_17, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, true, false, true, false, false], tau14_wit_mem_13, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, true, false, false, true, false, true, false, false], tau14_wit_mem_18, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, true, false, false], tau14_wit_mem_19, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, true, false, false], tau14_wit_mem_19, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, true, false, false], tau14_wit_mem_20, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, true, false, false], tau14_wit_mem_19, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, true, true, true, true, false, false, true, false, false, true], tau14_wit_mem_21, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, true, false, true, false, false, false], tau14_wit_mem_22, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, false, false, true, false, false, true], tau14_wit_mem_21, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, true, false], tau14_wit_mem_6, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, true, false, false, false], tau14_wit_mem_23, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, true, false, false, false], tau14_wit_mem_26, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, true, false, true, false, false, false], tau14_wit_mem_22, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, false, true], tau14_wit_mem_27, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, false, false, true, false, false, true], tau14_wit_mem_21, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, false, false, true, false, false, true], tau14_wit_mem_21, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, true], tau14_wit_mem_28, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, false, false, true, false, false, true], tau14_wit_mem_21, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, true, false, true, false, false, true], tau14_wit_mem_29, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, false, true], tau14_wit_mem_27, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, true, false, false, true], tau14_wit_mem_30, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, true, false], tau14_wit_mem_6, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, true, false, true, false, false, false], tau14_wit_mem_22, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, false, true], tau14_wit_mem_27, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, true, false, true, false], tau14_wit_mem_31, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, true, false, false, false, false, false], tau14_wit_mem_32, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, true, false, false, false], tau14_wit_mem_23, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, false, true], tau14_wit_mem_27, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, false, true, false, false], tau14_wit_mem_34, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, false, false, true, false, false, true], tau14_wit_mem_21, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, false, false, true, false, false, true], tau14_wit_mem_21, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, false, true], tau14_wit_mem_27, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, true, true, true, true, true, false, false, false, false, false], tau14_wit_mem_35, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, false, false, true, false, false, true], tau14_wit_mem_21, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, true], tau14_wit_mem_36, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, false, true], tau14_wit_mem_27, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, true], tau14_wit_mem_36, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, true, false, false, false, true, false], tau14_wit_mem_7, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, true, false], tau14_wit_mem_6, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, true, false, true, false], tau14_wit_mem_31, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, true, false, false, false, false, false], tau14_wit_mem_35, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, true, false, false, false, false, false], tau14_wit_mem_32, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, true, false], tau14_wit_mem_10, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, true, false, true, false, false, false, true, false], tau14_wit_mem_37, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, false, true, false, false], tau14_wit_mem_34, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, false, false, false], tau14_wit_mem_38, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, false, true], tau14_wit_mem_27, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, false, true, true, false], tau14_wit_mem_39, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, false, true, false, false], tau14_wit_mem_34, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, true, false], tau14_wit_mem_43, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, true, false, false], tau14_wit_mem_20, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, true, false, false, false, false, false], tau14_wit_mem_32, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, true, false, false, false, false, false], tau14_wit_mem_32, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, true, false, false, false], tau14_wit_mem_47, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, true, false], tau14_wit_mem_43, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, true, false], tau14_wit_mem_43, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, true, false, false, false, false, false], tau14_wit_mem_48, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, true, false, false, false], tau14_wit_mem_47, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, true, false], tau14_wit_mem_43, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, true, false, false, false], tau14_wit_mem_23, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, false, true, false, true, true, true, false, false, false], tau14_wit_mem_49, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, true, false, false, false], tau14_wit_mem_52, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, true, false, false, false], tau14_wit_mem_52, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, true, false, false, false], tau14_wit_mem_47, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, true, true, false, false, false], tau14_wit_mem_49, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, true, false, false], tau14_wit_mem_53, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, false, true], tau14_wit_mem_54, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, true, false, false, false], tau14_wit_mem_47, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, true, false, false, false], tau14_wit_mem_55, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, true, false, false, false], tau14_wit_mem_56, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, false, true], tau14_wit_mem_54, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, true, false, false], tau14_wit_mem_53, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, true, false, false], tau14_wit_mem_53, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, false, true], tau14_wit_mem_54, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, true, false, false, true, false, true, false, false], tau14_wit_mem_18, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, true, false, false], tau14_wit_mem_53, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, true, false, false, false, false], tau14_wit_mem_57, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, true, false, false, false, false], tau14_wit_mem_58, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, true, false, false], tau14_wit_mem_19, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, true, false, true, false, false, true, false, false], tau14_wit_mem_59, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, true, true, true, false, true, false, false], tau14_wit_mem_60, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, true, false], tau14_wit_mem_9, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, true, false, false, false, false], tau14_wit_mem_17, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, true, false], tau14_wit_mem_10, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, true, false], tau14_wit_mem_43, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, true, false, false, true, false], tau14_wit_mem_61, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, true, false, false, false, false], tau14_wit_mem_17, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, true, false, false, true, false], tau14_wit_mem_61, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, true, false, false, false, false], tau14_wit_mem_17, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, true, false, false, false, false], tau14_wit_mem_17, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, true, false], tau14_wit_mem_10, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, true, false, true, false, false, false, true, false], tau14_wit_mem_37, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, true, false], tau14_wit_mem_43, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, true, false], tau14_wit_mem_43, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, true, false, false, false, false], tau14_wit_mem_57, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, true, false, false, true, false], tau14_wit_mem_61, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, false, true], tau14_wit_mem_54, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, true, false], tau14_wit_mem_43, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, false, false, true, false], tau14_wit_mem_62, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, true, false, true, false, false, false, false, false], tau14_wit_mem_63, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, true, false], tau14_wit_mem_43, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, false, true, false, false], tau14_wit_mem_64, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, true, false, true, false, false, false, true, false], tau14_wit_mem_65, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, true, false, true, false, false, false, false, false], tau14_wit_mem_66, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, false, false, false, false], tau14_wit_mem_67, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, true], tau14_wit_mem_28, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, false, false, true, false, false, true], tau14_wit_mem_21, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, true, false, false, false], tau14_wit_mem_52, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, false, true], tau14_wit_mem_54, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, false, true], tau14_wit_mem_54, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, true, false, false, true], tau14_wit_mem_68, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, false, false, false, true], tau14_wit_mem_69, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, true, false, false, true], tau14_wit_mem_68, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, false, false, true], tau14_wit_mem_70, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, true, false, false, true], tau14_wit_mem_68, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, false, false, true], tau14_wit_mem_70, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, false, true], tau14_wit_mem_54, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, false, false, true], tau14_wit_mem_70, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, true, false, false, false], tau14_wit_mem_26, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, true, false, false, false], tau14_wit_mem_23, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, true, false, false, false], tau14_wit_mem_47, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, true, false], tau14_wit_mem_43, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, true, false, false, true], tau14_wit_mem_68, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, true, false, false], tau14_wit_mem_71, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, true, false, false], tau14_wit_mem_20, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, true, false, false, true], tau14_wit_mem_68, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, false, false, true], tau14_wit_mem_70, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, true, false, false, false, false, false], tau14_wit_mem_48, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, true, false, false, false], tau14_wit_mem_55, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, true, false, false, false, false], tau14_wit_mem_58, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, false, false, true, false], tau14_wit_mem_62, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, false, false, false, true], tau14_wit_mem_69, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, false, false, false, true], tau14_wit_mem_69, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, true, false, false, false], tau14_wit_mem_55, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, true, false, false, true], tau14_wit_mem_68, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, false, true, false, false], tau14_wit_mem_64, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, false, false, true, false], tau14_wit_mem_62, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, false, true, false, false], tau14_wit_mem_64, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, false, false, false, true], tau14_wit_mem_69, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, false, false, true, false, false, true], tau14_wit_mem_21, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, true], tau14_wit_mem_36, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, true, false, false, false, false, false, false], tau14_wit_mem_8, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, true, false, false, true], tau14_wit_mem_68, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, false, false, false, true], tau14_wit_mem_69, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, false, false, true], tau14_wit_mem_70, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, true, false, false, true], tau14_wit_mem_68, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, true, false, false, false, false], tau14_wit_mem_72, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, true, false, false, false, false, true], tau14_wit_mem_73, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, true, false, false, false], tau14_wit_mem_47, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, true, false, false, false], tau14_wit_mem_52, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, true, false, false, false], tau14_wit_mem_56, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, false, false, true], tau14_wit_mem_70, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, true, false, false], tau14_wit_mem_71, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, true, false, false, false], tau14_wit_mem_55, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, false, false, true], tau14_wit_mem_70, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, true, false, false, false], tau14_wit_mem_56, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, true, false, false, false], tau14_wit_mem_47, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, true, false, false], tau14_wit_mem_71, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, false, false, true], tau14_wit_mem_70, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, true, true, false, true, false, false, false], tau14_wit_mem_22, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, true, false, true, false, false, true], tau14_wit_mem_29, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, true, false, false, false], tau14_wit_mem_25, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, true, false, false, false, false, false, false, false], tau14_wit_mem_14, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, true, false, false, false], tau14_wit_mem_56, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, true, false, false], tau14_wit_mem_19, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, false, true, false, false], tau14_wit_mem_34, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, true, false, true, false, false, false, false, false], tau14_wit_mem_63, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, true, false, false], tau14_wit_mem_19, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, true, false, false], tau14_wit_mem_74, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, true, false, true, false, false, true, false, false], tau14_wit_mem_59, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, false, true, false, false], tau14_wit_mem_34, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, true, false, false, false, false], tau14_wit_mem_17, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, true, false, false], tau14_wit_mem_19, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, false, false, false], tau14_wit_mem_38, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, true, false, false], tau14_wit_mem_20, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, true, false, false], tau14_wit_mem_19, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, true, false, false, false, false], tau14_wit_mem_17, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, true, false, false, false, false], tau14_wit_mem_17, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, true, false, false], tau14_wit_mem_20, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, true, false, false], tau14_wit_mem_19, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, true, false, false, false, false], tau14_wit_mem_17, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, true, false, false, true, false, false, true, false, false], tau14_wit_mem_75, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, true, false, false], tau14_wit_mem_19, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, false, true, false, false], tau14_wit_mem_34, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, false, true], tau14_wit_mem_27, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, false, true], tau14_wit_mem_27, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, false, true], tau14_wit_mem_27, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, false, true], tau14_wit_mem_27, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, true, false, false, true], tau14_wit_mem_27, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, false, true], tau14_wit_mem_54, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, true, false, false, true], tau14_wit_mem_68, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, true, false, false, true], tau14_wit_mem_68, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, true, false, false, true], tau14_wit_mem_68, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, true, false, false, true], tau14_wit_mem_68, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, true, false, false, false], tau14_wit_mem_47, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, true], tau14_wit_mem_76, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, false], tau14_wit_mem_5, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, true, false, false, false, false], tau14_wit_mem_16, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, true, false, false, false, false], tau14_wit_mem_15, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, true, false], tau14_wit_mem_43, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, true, false, false, false, false], tau14_wit_mem_72, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, true, false, false, false], tau14_wit_mem_46, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, true, false, false, false, false], tau14_wit_mem_17, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, true, false, false], tau14_wit_mem_20, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, false, false, false], tau14_wit_mem_33, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, true, false, false], tau14_wit_mem_53, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, false, true, false, false], tau14_wit_mem_64, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, false, false, true], tau14_wit_mem_70, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, false, true, false, false], tau14_wit_mem_64, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, false, false, false, true, false, false], tau14_wit_mem_44, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, true, false, false], tau14_wit_mem_71, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, true, false, false, true, false, false], tau14_wit_mem_74, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, true, false, false, true, false, false, true, false, false], tau14_wit_mem_75, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, false, true, false, false], tau14_wit_mem_64, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, true, false, false, true, false, false, true, false, false], tau14_wit_mem_75, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, true, true, false], tau14_wit_mem_11, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, true, false, false], tau14_wit_mem_19, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, false, true, true, false], tau14_wit_mem_39, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, true, false], tau14_wit_mem_43, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, true, false, true, false, false, true, false, false], tau14_wit_mem_59, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, true, false, false, true, false], tau14_wit_mem_61, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, true, false, true, false, false, false, true, false], tau14_wit_mem_65, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, false, true], tau14_wit_mem_54, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, false, false, true, false], tau14_wit_mem_62, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, true, false], tau14_wit_mem_51, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, true, false, true, false, false, true, false, false], tau14_wit_mem_59, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, true, false, true, false, false], tau14_wit_mem_19, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, false, true, false, false], tau14_wit_mem_64, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, true, false, true, false, true, false, false, true, false, false], tau14_wit_mem_59, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, true, false, true, false, false, false, false, false], tau14_wit_mem_66, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, false, true, false, false], tau14_wit_mem_34, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, false, false, false, true, false, false], tau14_wit_mem_12, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, false, true, false, false], tau14_wit_mem_34, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, true, false, false], tau14_wit_mem_53, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, true, true, true, false, true, false, false], tau14_wit_mem_60, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, true, false, true, false, false, false, false, false], tau14_wit_mem_66, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, false, true, false, false], tau14_wit_mem_64, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, false, true, false, false], tau14_wit_mem_34, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, true, true, false, false, true, false, false], tau14_wit_mem_34, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, true, false, false], tau14_wit_mem_41, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, true, false, true, false, false, true, false, false], tau14_wit_mem_59, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne
    · exact ⟨[true, false, true, true, true, false, false, true, true, false, false, false, false, true], tau14_wit_mem_77, btwn_of_ok _ _ _ rfl⟩
  · intro q hq hpne
    simp only [tau14core, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[false, false, false, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_0, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, false, false, false, false, false, false, false, false, false, false], tau14_wit_mem_1, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, false, false, false, false, false, false], tau14_wit_mem_3, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, true, false, false, true], tau14_wit_mem_30, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, false, true, false, true, false, true, false, false, false], tau14_wit_mem_24, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, true, false, false, false, false, false, true], tau14_wit_mem_36, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, true, false, false, false, false, true], tau14_wit_mem_45, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, true, false, true, false, true, false, false, true], tau14_wit_mem_54, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, false, false, true, false, true, false, true, false, false], tau14_wit_mem_42, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, false, true, false, false, false, false], tau14_wit_mem_50, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, false, false, false, false, false, false], tau14_wit_mem_2, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, true, false, false, false, false, false], tau14_wit_mem_67, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, false, false, true], tau14_wit_mem_70, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, false, false, true], tau14_wit_mem_70, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, true, false, false, false, false, false, false, true], tau14_wit_mem_69, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, true, true, false, false, false, false, true], tau14_wit_mem_73, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, false, true, false, false, true, false, true, false, false, true], tau14_wit_mem_70, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, false, true, true, false, false, true, false, false, false, false, false], tau14_wit_mem_40, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, true], tau14_wit_mem_76, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, false, false, false, false, false, false], tau14_wit_mem_4, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, true, false, false, true, false, false, true, false, false], tau14_wit_mem_75, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, true, false, true, false, false, false, false, false], tau14_wit_mem_66, btwn_of_ok _ _ _ rfl⟩
    · exact ⟨[true, false, true, true, true, false, false, true, true, false, false, false, false, true], tau14_wit_mem_77, btwn_of_ok _ _ _ rfl⟩
    · exact absurd rfl hpne

/-! ### §5 — THE CERTIFICATE and THE S0 RECEIPT -/

/-- The assembled weak-duality certificate (the pipeline's pieces 1–4, all kernel-checked). -/
theorem tau14_cert : WeakDual.WeakDualCert tau14off tau14core tau14wt 32 :=
  ⟨tau14_core_on, tau14_core_nodup, fun a _ => Nat.le_refl 1, tau14_pairwise, by
    rw [tau14_mass_eq]
    omega⟩

/-- **THE τ(14) WINDOW-WIDENING RECEIPT** (the S0 form, at the s = 32 edge): every 32-term
DNF errs on some member of the 339-point A-set. The admissible case rides
`WeakDual.weak_dual_err_of_cert` (the core's mass 33 exceeds the 32-term budget); the
non-admissible case errs directly on the OFF member the offending term covers. -/
theorem receipt_tau14 : ∀ terms : List (List Lit), terms.length = 32 →
    ∃ a ∈ tau14A, dnfVal terms a ≠ satOfBits a :=
  by
  intro terms hlen
  by_cases hadm : ∀ t ∈ terms, WeakDual.admissible t tau14off = true
  · obtain ⟨a, ha, hne⟩ :=
      WeakDual.weak_dual_err_of_cert tau14off tau14core tau14wt 32 tau14_cert terms hlen hadm
    exact ⟨a, tau14_core_mem_A a ha, hne⟩
  · push_neg at hadm
    obtain ⟨t, ht, hnot⟩ := hadm
    simp only [WeakDual.admissible] at hnot
    have hany : tau14off.any (fun o => WeakDual.covers t o) = true := by
      cases hb : tau14off.any (fun o => WeakDual.covers t o) with
      | true => rfl
      | false => rw [hb] at hnot; simp at hnot
    obtain ⟨o, ho, hcov⟩ := List.any_eq_true.mp hany
    have hoff : satOfBits o = false := tau14_AllOff o ho
    refine ⟨o, tau14_off_mem_A o ho, ?_⟩
    have hfire : termSat t o = true := hcov
    have hf : dnfVal terms o = true := List.any_eq_true.mpr ⟨t, ht, hfire⟩
    rw [hf, hoff]
    simp

/-- The receipt at the banked resistance-clause form (`B5C.ResistsC`, Block5c's third
conjunct — the same shape the transports consume). -/
theorem tau14_resistsC32 : B5C.ResistsC tau14A 32 := receipt_tau14

/-! ### §6 — THE S2 SIDE: the receipt rides BR3-b's transport -/

/-- The five exact corners `s · 2^w = 32` (`BridgeAc0R.resistsRich_of_resistsC`): `tau14A`
resists every rich AC0 circuit of richSize `s` on the support-`w` full-width fragment at
width 14. The flattening's price `s · 2^w` hits the receipt's 32 exactly at each corner
— no down-monotonicity needed. -/
theorem tau14_rich_16_1 : ResistsRich tau14A 16 1 14 :=
  resistsRich_of_resistsC 14 tau14A 16 1 tau14_unif tau14_resistsC32

theorem tau14_rich_8_2 : ResistsRich tau14A 8 2 14 :=
  resistsRich_of_resistsC 14 tau14A 8 2 tau14_unif tau14_resistsC32

theorem tau14_rich_4_3 : ResistsRich tau14A 4 3 14 :=
  resistsRich_of_resistsC 14 tau14A 4 3 tau14_unif tau14_resistsC32

theorem tau14_rich_2_4 : ResistsRich tau14A 2 4 14 :=
  resistsRich_of_resistsC 14 tau14A 2 4 tau14_unif tau14_resistsC32

theorem tau14_rich_1_5 : ResistsRich tau14A 1 5 14 :=
  resistsRich_of_resistsC 14 tau14A 1 5 tau14_unif tau14_resistsC32

